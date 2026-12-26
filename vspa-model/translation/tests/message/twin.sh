#!/bin/bash
# The program of src/TwinMain.antt is the one that the end-to-end theorem is about (docs/TRANSLATION.md): from the MIR folder of the
# message program, the driver's `main` (with the two platform calls as code) and `run` are, by `refl`, `main_fn` at the addresses of the message
# and of the reply, for the routine `rattle_complete` as a variable, and `message_run_fn`. Here with two pairs of addresses.
#   twin.sh ANTT LEAN_LIB [MIR_DIR]      (default: vspa-model/tests/entry/mir; $LEAN, if set: the lean to run)
# Then the controls: with one address or one number of `main` or `run` changed, that comparison and no other must fail.
set -euo pipefail
ANTT=$1; LEAN_LIB=$2
HERE=$(cd "$(dirname "$0")" && pwd)
PROJECT=$(cd "$HERE/../.." && pwd)
MIR=$(cd "${3:-$PROJECT/../tests/entry/mir}" && pwd)
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT
mkdir -p "$WORK/src"
fn() { (cd "$WORK" && LEAN_PATH="$LEAN_LIB" "${LEAN:-lean}" --run "$PROJECT/tests/agree/PrintFn.lean" "$MIR" - "$@"); }
fn main 3840,8320,12160 > "$WORK/main.one"
fn main/run 3840,8320,12160 > "$WORK/run.one"
fn main 4096,8320,12416 > "$WORK/main.two"
python3 -I - "$PROJECT" "$WORK" <<'PY'
import json, os, sys
project, work = sys.argv[1:3]
spec = json.load(open(os.path.join(project, "antt-project.json")))
mounts = {k: os.path.normpath(os.path.join(project, v)) for k, v in spec["mounts"].items()}
mounts["VspaTranslation"] = project
json.dump({"name": "VspaTwin", "mounts": mounts, "native-extensions": spec["native-extensions"]},
          open(os.path.join(work, "antt-project.json"), "w"), indent=2)
read = lambda name: open(os.path.join(work, name)).read().strip()
main, run, two = read("main.one"), read("run.one"), read("main.two")
HEAD = """from VspaTranslation.Message use message_run_fn
use VspaTranslation.Mir as V
from VspaTranslation.TwinMain use main_fn
from std.List use [], ◌∷◌
from std.Path use refl, ◌≡◌

"""
def module(at, reply, main, run, two):
    return HEAD + "\n".join([
        f"pub same_main : (complete : V.Foreign) → main_fn {at} {reply} complete ≡ {main}", "same_main _ = refl", "",
        f"pub same_run : message_run_fn ≡ {run}", "same_run = refl", "",
        f"pub same_other : (complete : V.Foreign) → main_fn 4096 12416 complete ≡ {two}", "same_other _ = refl", ""])
def changed(text, old, new):
    if text.count(old) != 1:
        print(f"error: `{old}` is not once in the text of the control"); sys.exit(1)
    return text.replace(old, new)
cases = {"Same": module(3840, 12160, main, run, two), "At": module(3844, 12160, main, run, two), "Reply": module(3840, 12164, main, run, two),
         "Number": module(3840, 12160, changed(main, "V.shift_left (V.const 0)", "V.shift_left (V.const 1)"), run, two),
         "Run": module(3840, 12160, main, changed(run, "locals = 58", "locals = 59"), two)}
for name, text in cases.items():
    open(os.path.join(work, "src", name + ".antt"), "w").write(text)
open(os.path.join(work, "src/Lib.antt"), "w").write("".join(f"pub mod {n}\n" for n in cases))
PY
cd "$WORK"
"$ANTT" check src/Same.antt > same.out 2>&1 || {
  echo "error: the program of TwinMain.antt is not the driver's:"; grep -E '^src/Same' same.out | grep -v 'warning:\|note:' | cut -c1-300 | head -8; exit 1; }
for name in At Reply Number Run; do
  case $name in Run) test=same_run ;; *) test=same_main ;; esac
  if "$ANTT" check src/$name.antt > control.out 2>&1; then echo "error: a changed ${name,,} passes"; exit 1; fi
  failed=$(sed -nE "s/^src\/$name\.antt:[0-9]+:[0-9]+: [A-Za-z]+: in \`([a-z_]+)\`.*/\1/p" control.out | sort -u | tr '\n' ' ')
  [ "$failed" = "$test " ] || { echo "error: the control $name fails elsewhere: ${failed:-no declaration}"; grep '^src' control.out | cut -c1-300 | head -5; exit 1; }
done
echo "\`main\` and \`run\` of TwinMain.antt are the driver's, with the message at 3840 and at 4096; four changed ones are refused"
