#!/bin/bash
# SPDX-License-Identifier: Apache-2.0

# run.sh WORK [CASE...]: the reference's verdict on each case, under each target that the case names.
#
# WORK is a stage0 folder whose crates are core and app (any target, FRONT_END_ONLY is enough), as
# `vspa-model/rattle/milestone` makes it. A case is a crate that uses core, with lines
# `//= TARGET: VERDICT`, such as `//= vspa2: invalid: a literal doesn't fit`. Unlike stage 0, this
# runs `define`, so the checks that only refuse run too (Checks/Constants, Checks/Impls). A line
# `//= TARGET checks: VERDICT` is the verdict of those checks alone, without the translation. A case
# `NAME.rt` with a `NAME.lib.rt` beside it is two crates: `lib`, then the case, which uses it.

set -euo pipefail
export LC_ALL=C ANTT=${ANTT:-antt}
here=$(dirname "$(realpath "$0")")
work=$(realpath "$1")
shift
[ $# -gt 0 ] || set -- $(ls "$here"/*.rt | grep -v '\.lib\.rt$')
[ -e "$work/src/Every.antt" ] && [ -e "$work/src/Crate_app.antt" ] ||
  { echo "error: $work has no stage0 modules Every and Crate_app" >&2; exit 2; }

# The bytes of a file as an AnTT list.
bytes() { if [ -s "$1" ]; then echo "[ $(od -An -v -tu1 "$1" | xargs printf '%s, ')]"; else echo '[]'; fi; }

failures=0
for case in "$@"; do
  while read -r target mode expected; do
    only_checks=false label=$target
    if [ "$mode" = checks ]; then only_checks=true label="$target checks"; fi
    lib=${case%.rt}.lib.rt
    [ -e "$lib" ] || lib=/dev/null
    name=VspaCase$(md5sum <<< "$target $only_checks $(cat "$lib" "$case")" | cut -c -16)
    {
      cat "$here/Verdict.antt.in"
      echo "value = verdict $only_checks $target $(bytes "$lib") $(bytes "$case")"
    } > "$work/src/$name.antt"
    grep -qx "pub mod $name" "$work/src/Lib.antt" || echo "pub mod $name" >> "$work/src/Lib.antt"
    found=$({ "$ANTT" nf --step-limit 10000000000 --memory-limit 256GiB "$work/src/$name.antt" value \
      2> "$work/$name.log" || :; } | tr -d '"')
    if [ "$found" = "$expected" ]; then
      echo "ok   ${case##*/} $label: $found"
    else
      echo "FAIL ${case##*/} $label: ${found:-(no value, see $work/$name.log)}, not $expected"
      failures=$((failures + 1))
    fi
  done < <(sed -nE 's|^//= ([a-z0-9_]+): (.*)$|\1 all \2|p; s|^//= ([a-z0-9_]+) checks: (.*)$|\1 checks \2|p' "$case")
done
echo "$failures failures"
[ $failures = 0 ]
