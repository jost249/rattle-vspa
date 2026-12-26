#!/bin/bash
# SPDX-License-Identifier: Apache-2.0

# loops.sh TOOL: compares the MIR of the loops with loops.txt. With UPDATE=1 it writes that file.
# Run it from the folder `rattle`.
set -euo pipefail
tests=compiler/cli/dump/tests out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

bootstrap/vspa/specialized-mir.sh "$1" vspa2 "$tests/loops" "$out/mir"
# A statement to a line, so that a difference is readable.
for file in "$out"/mir/*; do
  echo "== $(basename "$file")"
  sed 's/(M\.seq /\n&/g' "$file"
done > "$out/loops.txt"

! grep -E 'M\.(call|method|function) ' "$out/loops.txt" || { echo "error: a call is left" >&2; exit 1; }
if [ "${UPDATE:-}" = 1 ]; then cp "$out/loops.txt" "$tests/loops.txt"; fi
diff "$tests/loops.txt" "$out/loops.txt"
