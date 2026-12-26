#!/bin/bash
# The seam between the two systems for every program of the form of src/LinesProgram.antt, made as tests/message/statement.sh makes it for the message program (docs/MESSAGE_CLOSED.md, step 7): what AnTT
# states (`verdict_lines_gives`), and `SourceGives` in Lean, which is that statement written down once more. That they say the same is not proved; somebody read it. This prints both, as each system
# holds them, and compares them with the text that was read, seam.txt. So whoever changes one side gets an error here and has to read again. Neither names a program: `p` stands for it in AnTT, and
# the contract is the `ensures` of its `main`, whatever that says.
#   statement.sh ANTT LEAN_LIB           ($LEAN, if set: the lean to run)
#   statement.sh ANTT LEAN_LIB --print   prints the text as it is now
# Then the controls: with one number changed in AnTT's `WordImageHas`, in `Gives` or in Lean's `ImageHas`, the comparison has to fail, by that number alone.
# After reading: write the new text to seam.txt, and who read it, and when, into docs/MESSAGE_CLOSED.md.
set -euo pipefail
ANTT=$1; LEAN_LIB=$2
HERE=$(cd "$(dirname "$0")" && pwd)
PROJECT=$(cd "$HERE/../.." && pwd)
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT
count=0
one() {   # DIR COMMAND FILE NAME: into a file of its own
  count=$((count + 1))
  (cd "$1" && "$ANTT" "$2" "$3" "$4") > "$WORK/one" 2> "$WORK/err" || { echo "error: no $2 of $4 ($3):" >&2; grep -v 'warning:\|note:' "$WORK/err" | cut -c1-300 | tail -5 >&2; exit 1; }
  { printf '\n@ %s %s\n' "$3" "$4"; cat "$WORK/one"; } > "$WORK/antt/$(printf %02d "$count")-$4"
}
antt_side() {
  mkdir -p "$WORK/antt"
  one "$PROJECT/verdict" type src/Lines.antt verdict_lines_gives
  for n in Gives Shown; do one "$PROJECT/verdict" print src/Lines.antt $n; done
  for n in WordImageHas kernels named; do one "$PROJECT" print src/LinesWords.antt $n; done
  for n in cut to_word to_halves; do one "$PROJECT" print src/WordRoutine.antt $n; done
  for n in image entering main_fn; do one "$PROJECT" print src/LinesTwin.antt $n; done
  for n in line_prog callee_fn callee_need; do one "$PROJECT" print src/LinesCallee.antt $n; done
  one "$PROJECT" print src/LineRoutines.antt Routine
  one "$PROJECT" print src/KernelsOk.antt IsKernel
  for n in Kernel Each AllWork InTable AreThere ids reads_of code_of; do one "$PROJECT" print src/KernelList.antt $n; done
  for n in exec_told or_stuck told_call; do one "$PROJECT" print src/Told.antt $n; done
  one "$PROJECT" print src/Own.antt own_of
  one "$PROJECT" print src/Marks.antt takes_addr
  for n in LineProgram size main_call line_program Fits IsLines; do one "$PROJECT" print src/LinesProgram.antt $n; done
  # The constant tables: Lean's side has none, so this is about programs with `tables = []`, where each of these is `Unit`.
  for n in Table table_end Among PlacedAs; do one "$PROJECT" print src/TableList.antt $n; done
  for n in HasOne HasAll Beside; do one "$PROJECT" print src/TwinTables.antt $n; done
  one "$PROJECT" print src/MainTwin.antt nth
  one "$PROJECT" print src/Sent.antt IsSent
  for n in letter Message received_log answered answers_with asks reply_to; do one "$PROJECT" print src/MainWalk.antt $n; done
  one "$PROJECT" print src/MainRuns.antt letter
}
antt_side
cat > "$WORK/prints" <<'LEAN'
open Vspa.Backend
#print Vspa.Backend.SourceGives
#print Vspa.Backend.ImageHas
#print Vspa.Backend.HoldsBytes
#print Vspa.Backend.Mir.Foreign
#print equations Vspa.Backend.Mir.execG
#print Vspa.Backend.Mir.called
#print Vspa.Backend.Mir.Settled
#print Vspa.Backend.Mir.Fn.arrAt
#print equations Vspa.Backend.Mir.Stmt.takesAddr
#print equations Vspa.Backend.Mir.Stmt.takesAddrL
#print Vspa.Backend.putC
#print Vspa.Backend.Mir.Program.asks
#print Vspa.Backend.Mir.Fn.asks
#print equations Vspa.Backend.Mir.Stmt.asks
#print Vspa.Backend.Mir.Foreign.asks
LEAN
lean_side() {   # FILE.lean OUT
  (cd "$WORK" && LEAN_PATH="$LEAN_LIB" "${LEAN:-lean}" "$1" > "$2" 2>&1) || { echo "error: Lean doesn't print its side:"; cut -c1-300 "$WORK/$2" | head -8; exit 1; }
}
{ echo "import VspaModel.Pack.SourceTwin"; cat "$WORK/prints"; } > "$WORK/Seam.lean"
lean_side Seam.lean lean.txt
cat > "$WORK/text.py" <<'PY'
import os, re, sys
antt, lean = sys.argv[1:3]
text = "".join(open(os.path.join(antt, f)).read() for f in sorted(os.listdir(antt)))
# Names without their modules, which stand once at the end. Two things of one name keep theirs.
full = sorted(set(re.findall(r'"([^"\s]+)"', text)))
def last(n):
    m = re.search(r"([^.]+(?:\.@[a-z.]+)?)$", n)
    return m.group(1)
by = {}
for n in full:
    by.setdefault(last(n), []).append(n)
short = {n: s for s, ns in by.items() if len(ns) == 1 for n in ns}
text = re.sub(r'(\\string )?"([^"\s]+)"', lambda m: m.group(0) if m.group(1) else short.get(m.group(2), m.group(2)), text)
print("# Read and found to say the same: see docs/MESSAGE_CLOSED.md. Made by statement.sh, not by hand.\n\n## AnTT")
print("\n".join(l.rstrip() for l in text.strip("\n").split("\n")))
print("\n## Lean\n\n" + open(lean).read().strip())
print("\n## The names of the first part, in full\n")
for n in full:
    if n in short and short[n] != n:
        print(f"{short[n]} = {n}")
PY
python3 -I "$WORK/text.py" "$WORK/antt" "$WORK/lean.txt" > "$WORK/now.txt"
if [ "${3:-}" = --print ]; then cat "$WORK/now.txt"; exit 0; fi
diff "$HERE/seam.txt" "$WORK/now.txt" > "$WORK/diff" || {
  echo "error: the statement in AnTT or the one in Lean is not the one that was read (docs/MESSAGE_CLOSED.md, step 7). Read both sides again:"; cut -c1-300 "$WORK/diff" | head -20; exit 1; }

# the controls
turn() {   # FILE FROM TO: one number of it
  [ "$(grep -cF "$2" "$1")" = 1 ] || { echo "error: \`$2\` is not once in $(basename "$1"), for the control"; exit 1; }
  python3 -I -c 'import sys; f, a, b = sys.argv[1:]; s = open(f).read(); open(f, "w").write(s.replace(a, b))' "$1" "$2" "$3"
}
refused() {   # NAME ANTT LEAN FROM TO: the text differs, and only by TO in the place of FROM
  python3 -I "$WORK/text.py" "$2" "$3" > "$WORK/turned.txt"
  if diff "$HERE/seam.txt" "$WORK/turned.txt" > "$WORK/diff"; then echo "error: the control $1 passes"; exit 1; fi
  python3 -I -c 'import sys
d, a, b = sys.argv[1:]
was, now = ([l[2:] for l in open(d) if l[0] == c] for c in "<>")
sys.exit([l.replace(a, b) for l in was] != now or not all(a in l for l in was))' "$WORK/diff" "$4" "$5" || { echo "error: the control $1 changes something else:"; cut -c1-300 "$WORK/diff" | head -20; exit 1; }
}
# Lean's text up to the statement, once as it is, which has to print the same, and once changed
sed '/^\/-- \*\*The state at the wake-up has that form/,$d' "$PROJECT/../VspaModel/Pack/SourceTwin.lean" > "$WORK/Own.lean"
{ echo "end Vspa.Backend"; cat "$WORK/prints"; } >> "$WORK/Own.lean"; cp "$WORK/Own.lean" "$WORK/Turned.lean"
lean_side Own.lean own.txt
cmp -s "$WORK/lean.txt" "$WORK/own.txt" || { echo "error: SourceTwin.lean is not the text that the library was made of:"; diff "$WORK/lean.txt" "$WORK/own.txt" | cut -c1-300 | head -10; exit 1; }
turn "$WORK/Turned.lean" 'above : lo ≤ top + 64' 'above : lo ≤ top + 60'
lean_side Turned.lean turned.lean.txt
refused Lean "$WORK/antt" "$WORK/turned.lean.txt" 'above : lo ≤ top + 64' 'above : lo ≤ top + 60'

mkdir "$WORK/project"; cp -rL "$PROJECT/src" "$PROJECT/verdict" "$WORK/project/"
python3 -I - "$PROJECT" "$WORK/project" <<'PY'
import json, os, sys
project, out = sys.argv[1:3]
for at in ("", "verdict"):
    spec = json.load(open(os.path.join(project, at, "antt-project.json")))
    spec["mounts"] = {k: os.path.normpath(os.path.join(project, at, v)) for k, v in spec["mounts"].items()}
    json.dump(spec, open(os.path.join(out, at, "antt-project.json"), "w"), indent=2)
PY
changed() {   # NAME DIR FILE PRINTED FROM TO OLD NEW: FROM turned into TO in FILE of the copy, and OLD into NEW in what is printed of PRINTED
  rm -rf "$WORK/kept"; cp -r "$WORK/antt" "$WORK/kept"
  local its; its=$(basename "$WORK"/antt/*-"$4"); rm "$WORK/kept/$its"
  turn "$WORK/project/$2/$3" "$5" "$6"
  one "$WORK/project/$2" print "$3" "$4"
  mv "$WORK/antt/$(printf %02d "$count")-$4" "$WORK/kept/$its"
  refused "$1" "$WORK/kept" "$WORK/lean.txt" "$7" "$8"
}
changed WordImageHas . src/LinesWords.antt WordImageHas 'above : lo ≤ top + 64' 'above : lo ≤ top + 60' '(\nat 64)' '(\nat 60)'
changed Gives verdict src/Lines.antt Gives 'pub meets : ∥ (claim input).ensures 0' 'pub meets : ∥ (claim input).ensures 1' 'ensures (\nat 0)' 'ensures (\nat 1)'
echo "the statement in AnTT and the one in Lean are those that were read; a number changed in each of them is refused"
