#!/bin/bash
# SPDX-License-Identifier: Apache-2.0

# run.sh: runs ../check-axioms.sh on each case folder, whose `expected` holds its exit status.
# The `foreign` and `functions` files have the form that `specialized-mir.sh` writes, `verdict.axioms` that of
# the `.axioms` file of a verdict. The cases other than `pass` and `pipeline` are edits of `pass`:
#   pass     all three foreign calls are axioms
#   missing  the block of `bitrev_kernel` removed; the build with that axiom left out of the target
#            writes no file, since its verdict refuses ("no `--axiom` allows that")
#   extra    one more block, of a function `scaled` that the MIR never calls
#   symbol   the axiom of `bitrev_kernel` names the symbol `pf_bitrev2_sx`
#   pipeline two kernels, with the ids and the types of a second program

set -uo pipefail
here=$(dirname "$(realpath "$0")")
failures=0
for case in "$here"/*/; do
  name=$(basename "$case")
  output=$("$here/../check-axioms.sh" "$case/foreign" "$case/verdict.axioms" 2>&1)
  status=$?
  if [ "$status" = "$(cat "$case/expected")" ]; then echo "ok   $name: exit $status"
  else echo "FAIL $name: exit $status, not $(cat "$case/expected")"; failures=$((failures + 1)); fi
  sed 's/^/       /' <<< "$output"
done
echo "$failures failures"
[ $failures = 0 ]
