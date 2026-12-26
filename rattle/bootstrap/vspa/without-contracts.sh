#!/bin/bash
# SPDX-License-Identifier: Apache-2.0

# without-contracts.sh FILE NAME...: prints the functions NAME of a Rattle file without their
# contracts and attributes (`#[total]`, `requires`, `ensures`, `decreases`), which stage0's front
# end does not read. The bodies are copied unchanged, so the code is that of the proved source.

set -euo pipefail
file=$1
shift
for name; do
  awk -v name="$name" '
    $0 ~ "^(pub )?fn " name "[(<]" { on = 1 }
    on && /^[[:space:]]*(requires|ensures|decreases)([[:space:]]|$)/ { next }
    on { print }
    on && /^}/ { on = 0; print "" }' "$file" | grep . > /dev/null || { echo "error: no fn $name in $file" >&2; exit 1; }
  awk -v name="$name" '
    $0 ~ "^(pub )?fn " name "[(<]" { on = 1 }
    on && /^[[:space:]]*(requires|ensures|decreases)([[:space:]]|$)/ { next }
    on { print }
    on && /^}/ { on = 0; print "" }' "$file"
done
