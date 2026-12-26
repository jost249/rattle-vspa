#!/bin/bash
# Mirror test of src/Mir.antt against VspaModel/Backend/Mir.lean, and of `exec_told` (src/Told.antt) against `execG`
# (VspaModel/Backend/TranslationExecG.lean), and of `exec_u` (src/ExecU.antt) against `execU` (VspaModel/Backend/ExecU.lean) (docs/TRANSLATION.md).
#   run.sh ANTT LEAN_LIB [SEED] [COUNT]
# ANTT: the antt binary; $LEAN, if set, the lean to run (default: lean). LEAN_LIB: a built vspa-model's .lake/build/lib/lean (for ExecU.olean and ForeignCall.olean and what they import).
# Runs from a temporary directory; exits 1 on any difference.
set -euo pipefail
ANTT=$1; LEAN_LIB=$2; SEED=${3:-1}; COUNT=${4:-200}
HERE=$(cd "$(dirname "$0")" && pwd)
PROJECT=$(cd "$HERE/../.." && pwd)
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT
mkdir -p "$WORK/src"
python3 "$HERE/gen.py" "$SEED" "$COUNT" "$WORK" >/dev/null
mv "$WORK/Mirror.antt" "$WORK/src/Mirror.antt"
printf 'pub mod Mirror\n' > "$WORK/src/Lib.antt"
python3 - "$PROJECT" "$WORK" <<'PY'
import json, os, sys
project, work = sys.argv[1], sys.argv[2]
spec = json.load(open(os.path.join(project, "antt-project.json")))
mounts = {k: os.path.normpath(os.path.join(project, v)) for k, v in spec["mounts"].items()}
mounts["VspaTranslation"] = project
json.dump({"name": "VspaMirror", "mounts": mounts, "native-extensions": spec["native-extensions"]},
          open(os.path.join(work, "antt-project.json"), "w"), indent=2)
PY
if ! (cd "$WORK" && "$ANTT" nf --whole src/Mirror.antt all) > "$WORK/antt.out" 2> "$WORK/antt.err"; then
  echo "antt nf failed:"; head -40 "$WORK/antt.err" "$WORK/antt.out"; exit 1
fi
# lean prints its errors on stdout: show both on a failure.
if ! (cd "$WORK" && LEAN_PATH="$LEAN_LIB" "${LEAN:-lean}" --run Mirror.lean) > "$WORK/lean.out" 2> "$WORK/lean.err"; then
  echo "lean --run Mirror.lean failed (LEAN=${LEAN:-lean}, LEAN_LIB=$LEAN_LIB):"
  head -40 "$WORK/lean.err" "$WORK/lean.out"; exit 1
fi
python3 - "$WORK/antt.out" "$WORK/lean.out" "$COUNT" <<'PY'
import re, sys
MARK = 99999999999
def cases(path):
    nums = [int(x) for x in re.findall(r"\d+", open(path).read())]
    out, cur = [], None
    for n in nums:
        if n == MARK:
            cur = []
            out.append(cur)
        elif cur is not None:
            cur.append(n)
    return out
a, l = cases(sys.argv[1]), cases(sys.argv[2])
first = int(sys.argv[3]) + 1  # the random programs and the one of the kernel part; then the guarded runs, then those with bytes that may be read, then five lists
written = first + int(sys.argv[3])
told = {8: 0, 9: 0, "result": 0}
wrong = []
for i in range(first, written):
    x, y = a[i], l[i] if i < len(l) else []
    if x[0] in (8, 9) and len(x) == 1:
        told[x[0]] += 1
        # `stuck`: `execG` has no result for more fuel either; `out_of_fuel`: none for this fuel.
        if y[0] != 9 or (x[0] == 9 and y[1] != 0):
            wrong.append(i)
    else:
        told["result"] += 1
        if x != y:
            wrong.append(i)
u = {8: 0, 9: 0, "result": 0, "unwritten": 0}
for i in range(written, len(a) - 5):
    x, y = a[i], l[i] if i < len(l) else [0]
    if x[0] == 8 or x[0] == 9:
        u[x[0]] += 1
        u["unwritten"] += x == [9, 1]
        if y[0] != 9 or (x[0] == 9 and y[1] != 0):
            wrong.append(i)
    else:
        u["result"] += 1
        if x != y:
            wrong.append(i)
if not u["unwritten"]:
    print("no program reads before it writes: this part tests nothing"); sys.exit(1)
tags = {}
for c in l[:first]:
    tags[c[0]] = tags.get(c[0], 0) + 1
names = {0: "done", 1: "exit", 2: "ret", 3: "abort", 9: "none"}
pre = l[-2] if len(l) > 1 else []
sem = l[-3] if len(l) > 2 else []
print("random programs:", first, "| edge runs:", len(l[-1]) // 6 if l else 0, "| outcomes of the random programs:", ", ".join(f"{names[k]} {v}" for k, v in sorted(tags.items())))
print("kernel meanings compared whole: 14 calls (6 copy, 6 sum_lo2, 2 bitrev),", len(sem), "numbers")
own = l[-5] if len(l) > 4 else []
print("array words of 40 functions, Fn.arrAt and own_half:", len(own), "half-words |", sum(own), "are")
print("half-words that the kernels read, 16 calls:", len(l[-4]) if len(l) > 3 else 0)
print("preconditions decided:", len(pre), "| met:", ", ".join(f"{k} {sum(pre[i::3])}/{len(pre[i::3])}" for i, k in enumerate(["sum_lo2", "copy", "bitrev"])))
print("guarded programs, exec_told and execG:", sum(told.values()), "| stuck", told[9], "| out of fuel", told[8], "| a result", told["result"])
print("programs with arrays, exec_u and execU:", written - first, "| stuck", u[9], f"(exec_told has a result in {u['unwritten']} of them)", "| out of fuel", u[8], "| a result", u["result"])
bad = [i for i, (x, y) in enumerate(zip(a, l)) if x != y and not first <= i < len(a) - 5] + wrong
if len(a) != len(l) or bad:
    print(f"MISMATCH: {len(a)} AnTT cases, {len(l)} Lean cases; differing: {bad[:20]}")
    for i in bad[:3]:
        print(" antt", a[i]); print(" lean", l[i])
    sys.exit(1)
print("all equal")
PY
