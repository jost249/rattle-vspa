#!/bin/bash
# Checks the theorems once more beside a semantics in which a checked operator, cast or index (also one of a load or a store) without a value aborts (docs/TRANSLATION.md):
#   ANTT=/path/to/antt tools/panicking.sh
# Lays the project out in a temporary folder (panicking/make.py), checks `translation_sound`, `not_stuck`, `some_result`, `panics_too`, `panics_at_last`,
# `faults_too` and `faults_at_last` (the last two of a run that faults by Rattle's own rules, of which make.py keeps a copy) there from nothing,
# `function_inks` and `arrives` with its two instances, prints their axioms, and wants the proof refused for a translation without the checks (`Decls.bare`).
# Not checked there: the modules on code without checks and on what faults in Rattle (BareKernels, Message, Calm, MainRuns).
set -euo pipefail
cd "$(dirname "$0")/.."
: "${ANTT:?set ANTT to the antt binary}"
WORK=$(mktemp -d)
trap 'rc=$?; [ $rc = 0 ] || echo "panicking.sh: FAILED (rc $rc)"; rm -rf "${WORK:?}"' EXIT
mkdir "$WORK/cache"
export ANTT_CACHE_DIR=$WORK/cache

errors() { grep -E '^(src|\.\.)[^:]*:[0-9]+:[0-9]+: ' "$1" | grep -v ' warning: \| note: ' | cut -c1-400 | awk '!s[$0]++' | head -20; }

echo "== the theorems beside the changed semantics"
python3 -I panicking/make.py "$WORK/checked"
cd "$WORK/checked/vspa-model/translation"
for module in Rule WholeRun NotStuckU FaultRuns Inked Arrives NarrowReturns; do
  rc=0
  "$ANTT" check "src/$module.antt" > "$WORK/$module.log" 2>&1 || rc=$?
  if [ $rc != 0 ]; then echo "$module: antt check ends with $rc:"; errors "$WORK/$module.log"; exit 1; fi
  echo "$module: $(grep -o '[0-9]* declaration(s) admitted, 0 rejected, 0 with holes' "$WORK/$module.log" | tail -1)"
done
for theorem in Rule:aborts_there Rule:same_elsewhere Rule:store_aborts_there Rule:store_same_elsewhere Sound:translation_sound Sound:translation_aborts NotStuck:not_stuck Total:some_result WholeRun:panics_too WholeRun:panics_at_last Inked:function_inks Arrives:arrives NarrowReturns:fir_arrives NarrowReturns:header_arrives Bodies:denotation_like Reading:run_there FaultRuns:faulted_there FaultRuns:faults_too FaultRuns:faults_at_last; do
  "$ANTT" print --standalone "src/${theorem%%:*}.antt" "${theorem#*:}" > "$WORK/core" 2> "$WORK/err" || { tail -5 "$WORK/err" | cut -c1-400; exit 1; }
  python3 -I - "${theorem#*:}" "$WORK/core" <<'PY'
import re, sys
declared, defined = set(), set()
for line in open(sys.argv[2]):
    m = re.match(r'^(sealed )?"([^"]+)" (:|=)', line)
    if m:
        (declared if m.group(3) == ":" and not m.group(1) else defined).add(m.group(2))
loose = sorted(declared - defined)
print(f"{sys.argv[1]}: {len(defined)} definitions in its standalone core, axioms: {loose or 'none'}")
sys.exit(1 if loose or not defined else 0)
PY
done
cd - > /dev/null

echo "== refused: code without checks"
python3 -I panicking/make.py "$WORK/bare" --bare
cd "$WORK/bare/vspa-model/translation"
rc=0
"$ANTT" check src/Assigned.antt > "$WORK/bare.log" 2>&1 || rc=$?
errors "$WORK/bare.log"
if [ $rc = 0 ] || ! grep -q 'src/Assigned.antt:[0-9:]* TypeMismatch: in `entry_suits`' "$WORK/bare.log"; then echo "the proof takes code without checks"; exit 1; fi
echo "panicking.sh: passed"
