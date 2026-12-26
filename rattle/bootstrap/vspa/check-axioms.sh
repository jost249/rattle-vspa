#!/bin/bash
# SPDX-License-Identifier: Apache-2.0

# check-axioms.sh FOREIGN_LIST AXIOMS_FILE: the foreign functions that a program's MIR calls are
# exactly the axioms that its verdict lists.
#
# FOREIGN_LIST is the `foreign` file of `vspa-mir.sh` (lines `ID SYMBOL`). Each ID's path comes
# from the `functions` file beside it (lines `ID PATH`). AXIOMS_FILE is the `.axioms` file that the
# program's verdict writes beside its executable, whose lines `axiom PATH, of the symbol `SYMBOL``
# name the imports.
#
# A function and an axiom agree if their symbols are equal and their paths are equal after the
# crate's name, since stage 0 may name the crate otherwise than the build (`app::k` and `demo::k`).
# It fails if the MIR calls a foreign function that no axiom names, or an axiom names a function that
# the MIR never calls. Each line that it prints starts with `error:` or `ok:`.

set -euo pipefail
export LC_ALL=C
[ $# = 2 ] || { echo "usage: check-axioms.sh FOREIGN_LIST AXIOMS_FILE" >&2; exit 2; }
foreign=$1 axioms=$2 functions=$(dirname "$1")/functions
for file in "$foreign" "$axioms" "$functions"; do
  [ -f "$file" ] || { echo "error: there is no file $file" >&2; exit 2; }
done

# `SYMBOL PATH-AFTER-THE-CRATE`, one per line, sorted.
called=$(awk 'NR == FNR { path[$1] = $2; next }
  NF {
    if (!($1 in path)) { print "error: foreign function " $1 " has no line in functions" > "/dev/stderr"; exit 1 }
    rest = path[$1]; sub(/^[^:]*::/, "", rest); print $2, rest
  }' "$functions" "$foreign" | sort -u)
listed=$(sed -nE 's/^axiom ([^ ,]+), of the symbol `([^`]*)`$/\2 \1/p' "$axioms" |
  awk '{ rest = $2; sub(/^[^:]*::/, "", rest); print $1, rest }' | sort -u)

failures=0
while read -r symbol path; do
  [ -n "$symbol" ] || continue
  echo "error: the MIR calls $path (\`$symbol\`), and no axiom names it"
  failures=$((failures + 1))
done < <(comm -23 <(echo "$called") <(echo "$listed"))
while read -r symbol path; do
  [ -n "$symbol" ] || continue
  echo "error: the axiom $path (\`$symbol\`) names no foreign function that the MIR calls"
  failures=$((failures + 1))
done < <(comm -13 <(echo "$called") <(echo "$listed"))

[ $failures = 0 ] || exit 1
echo "ok: $(grep -c . <<< "$called" || :) foreign functions, each an axiom of the verdict"
