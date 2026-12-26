#!/bin/bash
# SPDX-License-Identifier: Apache-2.0

# kernels.sh TOOL: compares what the folder says of C functions with kernels.txt, for a whole
# program at vspa2, and for what the front end wrote at x86_64. With UPDATE=1 it writes that file. Run it from the folder `rattle`.
set -euo pipefail
tests=compiler/cli/dump/tests out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

! bootstrap/vspa/specialized-mir.sh "$1" vspa2 "$tests/kernels" "$out/refused" 2> "$out/errors" ||
  { echo "error: no axioms were asked for" >&2; exit 1; }
grep -q "set AXIOMS" "$out/errors" || { cat "$out/errors" >&2; exit 1; }

for form in "vspa2 program" "x86_64 written"; do
  read -r target which <<< "$form"
  folder=$out/$target
  AXIOMS_UNCHECKED=1 bootstrap/vspa/specialized-mir.sh "$1" $target "$tests/kernels" "$folder" $which
  while read -r id symbol; do
    [ "$(cat "$folder/$id.mir")" = none ] || { echo "error: $symbol has MIR" >&2; exit 1; }
    grep -q "M.function $id " "$folder"/*.mir || { echo "error: nothing calls $symbol" >&2; exit 1; }
    echo "$form $symbol: $(cat "$folder/$id.foreign")"
  done < "$folder/foreign"
done > "$out/kernels.txt"
[ "$(cat "$out/vspa2/roots")" = 1 ] && grep -qx '1 app::main' "$out/vspa2/functions" ||
  { echo "error: \`main\` isn't the root" >&2; exit 1; }

if [ "${UPDATE:-}" = 1 ]; then cp "$out/kernels.txt" "$tests/kernels.txt"; fi
diff "$tests/kernels.txt" "$out/kernels.txt"
