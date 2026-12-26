#!/bin/bash
# The seam between the two systems (docs/MESSAGE_CLOSED.md, step 7): what AnTT states about the message program, and `SourceGives` in Lean, which is that statement
# written down once more. That they say the same is not proved; somebody read it. This prints both, as each system holds them, and compares them with the text that was read,
# seam.txt. So whoever changes one side gets an error here and has to read again.
#   statement.sh ANTT LEAN_LIB           ($LEAN, if set: the lean to run)
#   statement.sh ANTT LEAN_LIB --print   prints the text as it is now
# Then the controls: with one number changed in AnTT's `ImageHas`, in Lean's or in the contract, the comparison has to fail, by that number alone.
# After reading: write the new text to seam.txt, and who read it, and when, into docs/MESSAGE_CLOSED.md.
set -euo pipefail
ANTT=$1; LEAN_LIB=$2
HERE=$(cd "$(dirname "$0")" && pwd)
PROJECT=$(cd "$HERE/../.." && pwd)
SPEC=$PROJECT/../../rattle/tests/target/message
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
  one "$PROJECT/verdict" type src/Message.antt verdict_main_twin
  one "$PROJECT/verdict" type src/Message.antt verdict_main_meets
  one "$PROJECT" type src/TwinMain.antt main_twin
  for n in ImageHas Answers request entering; do one "$PROJECT" print src/TwinMain.antt $n; done
  one "$PROJECT" print src/MainTwin.antt nth
  one "$PROJECT" print src/Sent.antt IsSent
  for n in letter Message asks received_log answers_with reply_to answered; do one "$PROJECT" print src/MainRuns.antt $n; done
  one "$PROJECT" print src/MessageAnswers.antt Fits
  for n in cut WordImageHas; do one "$PROJECT" print src/WordRoutine.antt $n; done
  for n in cut_image words_twin; do one "$PROJECT" type src/WordRoutine.antt $n; done
}
antt_side
cat > "$WORK/prints" <<'LEAN'
open Vspa.Backend
#print Vspa.Backend.SourceGives
#print Vspa.Backend.ImageHas
#print Vspa.Backend.HoldsBytes
#print Vspa.Backend.Mir.Foreign
LEAN
lean_side() {   # FILE.lean OUT
  (cd "$WORK" && LEAN_PATH="$LEAN_LIB" "${LEAN:-lean}" "$1" > "$2" 2>&1) || { echo "error: Lean doesn't print its side:"; cut -c1-300 "$WORK/$2" | head -8; exit 1; }
}
{ echo "import VspaModel.Pack.SourceTwin"; cat "$WORK/prints"; } > "$WORK/Seam.lean"
lean_side Seam.lean lean.txt
cat > "$WORK/text.py" <<'PY'
import os, re, sys
antt, lean, spec = sys.argv[1:4]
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
print("\n## The contract, for `Contract` in Lean\n")
source = open(spec + "/src/main.rt").read()
print(source[source.index("fn main() -> u8"):source.index("{\n    let mut room")].strip() + "\n")
lib = open(spec + "/specs/Lib.antt").read()
print(lib[lib.index("abbrev pub word"):].strip())
print("\n## The names of the first part, in full\n")
for n in full:
    if n in short and short[n] != n:
        print(f"{short[n]} = {n}")
PY
python3 -I "$WORK/text.py" "$WORK/antt" "$WORK/lean.txt" "$SPEC" > "$WORK/now.txt"
if [ "${3:-}" = --print ]; then cat "$WORK/now.txt"; exit 0; fi
diff "$HERE/seam.txt" "$WORK/now.txt" > "$WORK/diff" || {
  echo "error: the statement in AnTT, the one in Lean or the contract is not the one that was read (docs/MESSAGE_CLOSED.md, step 7). Read both sides again:"; cut -c1-300 "$WORK/diff" | head -20; exit 1; }

# the controls
turn() {   # FILE FROM TO: one number of it
  [ "$(grep -cF "$2" "$1")" = 1 ] || { echo "error: \`$2\` is not once in $(basename "$1"), for the control"; exit 1; }
  python3 -I -c 'import sys; f, a, b = sys.argv[1:]; s = open(f).read(); open(f, "w").write(s.replace(a, b))' "$1" "$2" "$3"
}
refused() {   # NAME ANTT LEAN SPEC FROM TO: the text differs, and only by TO in the place of FROM
  python3 -I "$WORK/text.py" "$2" "$3" "$4" > "$WORK/turned.txt"
  if diff "$HERE/seam.txt" "$WORK/turned.txt" > "$WORK/diff"; then echo "error: the control $1 passes"; exit 1; fi
  python3 -I -c 'import sys
d, a, b = sys.argv[1:]
was, now = ([l[2:] for l in open(d) if l[0] == c] for c in "<>")
sys.exit([l.replace(a, b) for l in was] != now or not all(a in l for l in was))' "$WORK/diff" "$5" "$6" || { echo "error: the control $1 changes something else:"; cut -c1-300 "$WORK/diff" | head -20; exit 1; }
}
cp -r "$SPEC" "$WORK/spec"
turn "$WORK/spec/specs/Lib.antt" 'leb (line + n) 65' 'leb (line + n) 66'
refused contract "$WORK/antt" "$WORK/lean.txt" "$WORK/spec" 'leb (line + n) 65' 'leb (line + n) 66'

# Lean's text up to the statement, once as it is, which has to print the same, and once changed
sed '/^\/-- \*\*The state at the wake-up has that form/,$d' "$PROJECT/../VspaModel/Pack/SourceTwin.lean" > "$WORK/Own.lean"
{ echo "end Vspa.Backend"; cat "$WORK/prints"; } >> "$WORK/Own.lean"; cp "$WORK/Own.lean" "$WORK/Turned.lean"
lean_side Own.lean own.txt
cmp -s "$WORK/lean.txt" "$WORK/own.txt" || { echo "error: SourceTwin.lean is not the text that the library was made of:"; diff "$WORK/lean.txt" "$WORK/own.txt" | cut -c1-300 | head -10; exit 1; }
turn "$WORK/Turned.lean" 'above : lo ≤ top + 64' 'above : lo ≤ top + 60'
lean_side Turned.lean turned.lean.txt
refused Lean "$WORK/antt" "$WORK/turned.lean.txt" "$SPEC" 'above : lo ≤ top + 64' 'above : lo ≤ top + 60'

mkdir "$WORK/project"; cp -rL "$PROJECT/src" "$WORK/project/"; cp -r "$WORK/antt" "$WORK/kept"
python3 -I - "$PROJECT" "$WORK/project" <<'PY'
import json, os, sys
project, out = sys.argv[1:3]
spec = json.load(open(os.path.join(project, "antt-project.json")))
spec["mounts"] = {k: os.path.normpath(os.path.join(project, v)) for k, v in spec["mounts"].items()}
json.dump(spec, open(os.path.join(out, "antt-project.json"), "w"), indent=2)
PY
turn "$WORK/project/src/TwinMain.antt" 'above : lo ≤ top + 64' 'above : lo ≤ top + 60'
its=$(basename "$WORK"/antt/*-ImageHas); rm "$WORK/kept/$its"
one "$WORK/project" print src/TwinMain.antt ImageHas
mv "$WORK/antt/$(printf %02d "$count")-ImageHas" "$WORK/kept/$its"
refused AnTT "$WORK/kept" "$WORK/lean.txt" "$SPEC" 'top (\nat 64)' 'top (\nat 60)'
echo "the statement in AnTT, the one in Lean and the contract are those that were read; a number changed in each of them is refused"
