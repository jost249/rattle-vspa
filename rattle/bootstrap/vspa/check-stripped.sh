#!/bin/bash
# SPDX-License-Identifier: Apache-2.0

# check-stripped.sh SOURCE STRIPPED NAME...: checks that STRIPPED (from without-contracts.sh) holds
# the functions NAME of SOURCE and differs from them only by whole removed lines, each a complete
# one-line `requires`, `ensures` or `decreases` clause (its braces balanced). So a body is copied,
# not claimed to be: a contract over several lines, which without-contracts.sh would leak or cut,
# makes this fail. Exit 0: verified.

set -euo pipefail
source=$1 stripped=$2
shift 2

# span FILE NAME: the lines of `fn NAME` from its first line to the `}` in column 0.
span() {
  awk -v name="$2" '$0 ~ "^(pub )?fn " name "[(<]" { on = 1 } on { print } on && /^}/ { exit }' "$1"
}

status=0
for name; do
  original=$(span "$source" "$name")
  copy=$(span "$stripped" "$name")
  if [ -z "$original" ] || [ -z "$copy" ]; then
    echo "error: fn $name is missing in $source or $stripped" >&2; status=1; continue
  fi
  # The copy must be the original with some lines left out: diff may only report removals.
  removed=$(diff <(echo "$original") <(echo "$copy") | grep -v '^[0-9,]*d[0-9]*$' || true)
  if echo "$removed" | grep -qv '^< '; then
    echo "error: fn $name: the copy differs by more than removed lines:" >&2
    echo "$removed" >&2; status=1; continue
  fi
  bad=0
  while IFS= read -r line; do
    [ -n "$line" ] || continue
    clause=${line#< }
    open=${clause//[^\{]/} close=${clause//[^\}]/}
    if ! [[ $clause =~ ^[[:space:]]*(requires|ensures|decreases)([[:space:]]|$) ]] ||
        [ ${#open} != ${#close} ]; then
      echo "error: fn $name: a removed line is no complete one-line clause: $clause" >&2
      status=1 bad=1
    fi
  done <<< "$removed"
  [ $bad = 0 ] || continue
  echo "fn $name: the same as in $source, without $(echo "$removed" | grep -c '^< ') clause line(s)"
done
exit $status
