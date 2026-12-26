#!/bin/bash
# SPDX-License-Identifier: Apache-2.0

# vspa-mir.sh WORK OUTPUT [AXIOMS]: writes the MIR of the functions that `main` reaches, for the VSPA backend
# driver (vspa-model, docs/BACKEND.md). UNPROVED: a testing route only.
#
# WORK is a stage0 folder that ran with FRONT_END_ONLY=1, so it has the module Whole. OUTPUT gets one
# file `<id>.mir` per function, with the term that `antt nf` prints for `Whole.functions id`, and a
# list `functions` whose lines are `id path`. The roots, which main calls, are in `roots`. A call of a
# method through a known impl names the impl (`impl_term id`): each such impl goes to `<id>.impl`, the
# term that `antt nf` prints for `Whole.declarations.impls id`, listed in `impls`, and its methods are
# walked as callees. Each static it points to (`static_pointer id`), and each that such a static points to, goes to `<id>.static`, the term for
# `Whole.statics id`, listed in `statics` (no such file if there are none). Each struct type it names (`named_term id`) goes to `<id>.type`, the term for
# `Whole.declarations.types id`, listed in `types`. A foreign function (`extern "C"`) has no MIR (its
# `.mir` is `none`): `<id>.foreign` and the list `foreign` say what it is. The target the front end ran for (`WORK/target`,
# which stage0 writes; `x86_64` for a folder from before it did) goes to `target`: the backend takes
# `usize` as 32 bits exactly only for `vspa2`. If the MIR calls foreign functions, they must be
# exactly the axioms of the program's verdict: AXIOMS is its `.axioms`
# file, checked by check-axioms.sh. Without it the run stops, unless AXIOMS_UNCHECKED=1 (a test of
# the backend alone, whose cases are then marked as such: the file `axioms-unchecked`). Whether a function is in the subset that the VSPA
# backend takes is decided there, not here.

set -euo pipefail
shopt -s inherit_errexit

here=$(dirname "$(realpath "$0")") work=$(realpath "$1")
mkdir -p "$2" && output=$(realpath "$2")
axioms=${3:+$(realpath "$3")}
cd "$work"
{ cat "$here/../../reference/stage0/imports"; echo 'from RattleReference.Prelude use Option, Text'; } > vspa-imports
export imports=$work/vspa-imports
source "$here/../modules.sh"
[ -e src/Whole.antt ] && [ -e Main ] || { echo "error: $work has no Whole; run stage0.sh with FRONT_END_ONLY=1" >&2; exit 1; }

# fetch ID: the function's MIR, as a file.
fetch() {
  echo "Whole.functions $1" | evaluate "VspaMir$1" 'Option M.Function' Whole
  cp "VspaMir$1" "$output/$1.mir"
}
# The ids that a term calls: `function ID`, as a callee or a function pointer; and the methods of the
# impls it names, whose terms are fetched on the way.
callees() {
  local type
  for type in $(grep -oE 'named_term [0-9]+' "$1" | grep -oE '[0-9]+$' | sort -u || [ $? = 1 ]); do
    if [ ! -e "$output/$type.type" ]; then
      echo "Whole.declarations.types $type" | evaluate "VspaType$type" 'Option M.TypeDefinition' Whole
      cp "VspaType$type" "$output/$type.type"
      echo "$type" >> "$output/types"
    fi
  done
  local static
  for static in $(grep -oE '(static_pointer|static_constant) [0-9]+' "$1" | grep -oE '[0-9]+$' | sort -u || [ $? = 1 ]); do
    if [ ! -e "$output/$static.static" ]; then
      echo "Whole.statics $static" | evaluate "VspaStatic$static" 'Option M.Static' Whole
      cp "VspaStatic$static" "$output/$static.static"
      echo "$static" >> "$output/statics"
      callees "$output/$static.static"
    fi
  done
  grep -oE '(^|[^_A-Za-z0-9])function(_constant)? [0-9]+' "$1" | grep -oE '[0-9]+$' | sort -u || [ $? = 1 ]
  local impl
  for impl in $(grep -oE 'impl_term [0-9]+' "$1" | grep -oE '[0-9]+$' | sort -u || [ $? = 1 ]); do
    if [ ! -e "$output/$impl.impl" ]; then
      echo "Whole.declarations.impls $impl" | evaluate "VspaImpl$impl" 'Option M.Impl' Whole
      cp "VspaImpl$impl" "$output/$impl.impl"
      echo "$impl" >> "$output/impls"
    fi
    # `methods = (function, terms) ∷ …`: the functions
    sed -n 's/.*methods = //p' "$output/$impl.impl" | grep -oE '\(([0-9]+),' | grep -oE '[0-9]+' || [ $? = 1 ]
  done
}

# the target the MIR is for
if [ -e target ]; then tr -d '[:space:]' < target; else printf x86_64; fi > "$output/target"
echo >> "$output/target"
: > "$output/impls"
: > "$output/types"
main=$(grep -oE '^[0-9]+$' Main)
fetch "$main"
# the roots are the functions main calls by name; the walk also takes the methods
grep -oE '(^|[^_A-Za-z0-9])function [0-9]+' "$output/$main.mir" | grep -oE '[0-9]+$' | sort -u > "$output/roots"
: > seen
callees "$output/$main.mir" > todo
while [ -s todo ]; do
  sort -u todo | comm -23 - seen > new
  [ -s new ] || break
  sort -o seen seen new
  : > todo
  while read -r id; do fetch "$id"; callees "$output/$id.mir" >> todo; done < new
done

# Foreign code: a function without MIR that the stage-0 step
# CFunctions lists gets `<id>.foreign`, the term for `foreign_of CFunctions id`, and a line `id symbol`
# in `foreign`. A function without MIR that it does not list is an error.
: > "$output/foreign"
for id in $(cat seen); do
  if [ "$(cat "$output/$id.mir")" != none ]; then continue; fi
  if [ -e src/CFunctions.antt ]; then
    echo "foreign_of CFunctions $id" | evaluate "VspaForeign$id" 'Option Foreign' CFunctions
    if [ "$(cat "VspaForeign$id")" != none ]; then
      cp "VspaForeign$id" "$output/$id.foreign"
      symbol=$(grep -oE 'symbol = [0-9 ∷]*\[\]' "VspaForeign$id" | grep -oE '[0-9]+' | awk '{ printf "%c", $1 + 0 }')
      echo "$id $symbol" >> "$output/foreign"
      continue
    fi
  fi
  echo "error: function $id has no MIR and is no foreign function" >&2; exit 1
done
sort -n -o "$output/foreign" "$output/foreign"

# The paths, for names and errors: Text is a list of character codes.
rm -f VspaPaths  # `evaluate` keeps an earlier result, which may be of other functions
echo "paths_of Every ($(list $(cat seen)))" | evaluate VspaPaths 'List Text' Every
tr -d '\n' < VspaPaths | awk -v RS='[]]' '{ path = ""; for (i = 1; i <= NF; i++) if (sub(/^\(*/, "", $i) && $i ~ /^[0-9]+$/) path = path sprintf("%c", $i + 0)
  if (path != "") print path }' > paths
[ "$(wc -l < paths)" = "$(wc -l < seen)" ] || { echo "error: $(wc -l < seen) functions, $(wc -l < paths) paths" >&2; exit 1; }
paste -d' ' seen paths > "$output/functions"
# The foreign calls against the verdict's axioms.
rm -f "$output/axioms-unchecked"
if [ -s "$output/foreign" ]; then
  if [ -n "$axioms" ]; then
    "$here/check-axioms.sh" "$output/foreign" "$axioms"
  elif [ "${AXIOMS_UNCHECKED:-}" = 1 ]; then
    echo "warning: foreign calls not checked against a verdict's axioms (AXIOMS_UNCHECKED=1)" >&2
    : > "$output/axioms-unchecked"
  else
    echo "error: the MIR calls foreign functions; give the verdict's .axioms file (or AXIOMS_UNCHECKED=1)" >&2
    exit 1
  fi
fi
echo "vspa-mir: $(cat "$output/target"), $(wc -l < seen) functions, roots: $(tr '\n' ' ' < "$output/roots")" >&2
