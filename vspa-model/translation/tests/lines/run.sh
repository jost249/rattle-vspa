#!/bin/bash
# The module of a `LineProgram` (src/FirMessage.antt) is what instance.py makes of the program's MIR folder, and `main` and the types of src/LinesProgram.antt are, by
# `refl`, the terms in that folder.
#   run.sh ANTT [LEAN_LIB]                       the programs of src/ ($LEAN, if set: the lean to run)
#   run.sh ANTT LEAN_LIB CRATE MIR WORK          any other program of this form: WORK, a new folder, gets the module that instance.py makes of the folder MIR (src/Its.antt, with the
#                                                program as `its`), and it is checked there. closed.sh goes on in WORK
# With LEAN_LIB also the driver's code of the function, and the twin: the driver's `main`, with the two platform calls as code, is `main_fn` of src/LinesTwin.antt, for two
# pairs of addresses and for any routine in the place of `rattle_complete`.
# Then the controls: with one thing changed, that comparison and no other must fail; and a program whose `main` calls no function, or whose function
# keeps an array in its frame, is refused with the reason.
set -euo pipefail
ANTT=$1; LEAN_LIB=${2:-}
HERE=$(cd "$(dirname "$0")" && pwd)
PROJECT=$(cd "$HERE/../.." && pwd)
one() {   # CRATE MIR WORK MODULE: MODULE is that of src/ or, for a program that has none there, `Its`
  local crate=$1 mir=$2 work=$3 module=$4 said name fun size kernels
  mkdir -p "$work/src"
  said=$(python3 -I -c 'import sys; sys.dont_write_bytecode = True; sys.path.insert(0, sys.argv[1]); import instance; p = instance.program(*sys.argv[2:]); print(p["callee"], p["size"], *(f"{sym}:{instance.ARGUMENTS[instance.KERNELS[sym][1]]}" for sym, _ in p["kernels"]))' "$HERE" "$crate" "$mir") || exit 1
  read -r fun size kernels <<< "$said"
  if [ "$module" = Its ]; then cp -r "$mir" "$work/mir"; mir=$work/mir; for it in $kernels; do echo "${it%:*} ${it#*:} 0"; done > "$mir/own"; fi
  name=${crate%_message}; [ "$module" != Its ] || name=its
  fn() { (cd "$work" && LEAN_PATH="$LEAN_LIB" "${LEAN:-lean}" --run "$PROJECT/tests/agree/PrintFn.lean" "$mir" - "$@"); }
  if [ -n "$LEAN_LIB" ]; then
    fn "main/$fun" "3840,$size,$((3840 + size))" > "$work/fn"
    fn main "3840,$size,$((3840 + size))" > "$work/main.one"
    fn main "4096,$size,$((4096 + size + 64))" > "$work/main.two"
    python3 -I "$HERE/instance.py" "$crate" "$mir" "$work/fn" "$name" > "$work/module" || exit 1
    if [ "$module" = Its ]; then cp "$work/module" "$work/src/Its.antt"; else diff "$PROJECT/src/$module.antt" "$work/module" > "$work/diff" || { echo "error: src/$module.antt is not what instance.py makes of $2:"; cut -c1-300 "$work/diff" | head -8; exit 1; }; fi
    # The same function, but taking the address of something in its own frame: Lean's `execG` asks more of a call of it (`Settled`) than the theorem says.
    sed 's/body = (V.scons/body = (V.scons (V.assign 1 (V.addr_of 0)) (V.scons/; s/ }$/) }/' "$work/fn" > "$work/array.fn"
    if python3 -I "$HERE/instance.py" "$crate" "$mir" "$work/array.fn" "$name" > /dev/null 2> "$work/array.err"; then echo "error: a function with an array passes"; exit 1; fi
    grep -qF 'keeps an array' "$work/array.err" || { echo "error: a function with an array is refused for another reason:"; head -3 "$work/array.err"; exit 1; }
  fi
  python3 -I - "$PROJECT" "$HERE" "$work" "$crate" "$mir" "$module" "$name" "$size" <<'PY'
import json, os, re, sys
project, here, work, crate, mir, module, name, size = sys.argv[1:]
sys.path.insert(0, here)
sys.dont_write_bytecode = True
import instance
p = instance.program(crate, mir)
read = lambda file: open(os.path.join(mir, file)).read().strip()
spec = json.load(open(os.path.join(project, "antt-project.json")))
mounts = {k: os.path.normpath(os.path.join(project, v)) for k, v in spec["mounts"].items()}
mounts["VspaTranslation"] = project
json.dump({"name": "VspaLines", "mounts": mounts, "native-extensions": spec["native-extensions"]}, open(os.path.join(work, "antt-project.json"), "w"), indent=2)
ids = p["names"]
with_ids = lambda text: re.sub(r"M\.(function|named_term) (\d+) ", lambda it: f"M.{it[1]} {ids[it[2]]} ", text)
def other(text):
    """The text with its last number changed."""
    at = list(re.finditer(r"(?<![\w.])\d+(?!\w)", text))[-1]
    return text[:at.start()] + str(int(at.group()) + 1) + text[at.end():]
run = open(os.path.join(project, "tests/message/run.sh")).read()
codes = run[run.index("-- The name of a system call"):run.index('"""\ndef module(')]      # `string_of`, for the names that the driver writes as codes
HEAD = f"""from Prim.Native.Char use Char, char
from Prim.Native.Nat use compare, lt, ℕ
from Prim.Native.String use String
from RattleLanguage.Syntax use Function, TypeDefinition, TypeId
use RattleLanguage.Syntax as M
use VspaTranslation.LinesProgram as L
use VspaTranslation.LinesTwin as T
from VspaTranslation.MessageIds use pair_id, slice_id, uninit_id
use VspaTranslation.Mir as V
from {'VspaLines' if module == 'Its' else 'VspaTranslation'}.{module} use callee_id, {name}, line_id, main_id, room_id
from native.Bool use eqb
from std.Bool use cond as pick, false, true
from std.List use List, [], ◌∷◌
from std.Option use Option, none, some
from std.Path use refl, ◌≡◌

""" + codes
table = "none"
for i in reversed(read("types").split()):
    table = f"pick (eqb id {ids[i]}) ({with_ids(read(i + '.type'))}) ({table})"
facts = {"same_main": (f"L.main_mir {name} ≡ {{}}", with_ids(read("1.mir")[5:]), "refl"),
         "same_types": (f"(id : TypeId) → L.defs {name} id ≡ {{}}", table, "λ _. refl")}
if os.path.exists(os.path.join(work, "main.one")):
    printed = lambda file: open(os.path.join(work, file)).read().strip()
    n = int(size)
    facts |= {"twin_main": (f"(complete : V.Foreign) → T.main_fn {name} 3840 {3840 + n} complete ≡ {{}}", printed("main.one"), "λ _. refl"),
              "twin_other": (f"(complete : V.Foreign) → T.main_fn {name} 4096 {4096 + n + 64} complete ≡ {{}}", printed("main.two"), "λ _. refl")}
def module_of(changed):
    return HEAD + "\n".join(f"pub {fact} : {type_.format(other(text) if fact == changed else text)}\n{fact} = {proof}\n" for fact, (type_, text, proof) in facts.items())
for fact in ["Same"] + list(facts):
    open(os.path.join(work, "src", fact.replace("_", "").capitalize() + ".antt"), "w").write(module_of(fact))
open(os.path.join(work, "src/Lib.antt"), "w").write("".join(f"pub mod {n.replace('_', '').capitalize()}\n" for n in ["Its"] * (module == "Its") + ["Same"] + list(facts)))
open(os.path.join(work, "facts"), "w").write("\n".join(facts) + "\n")
PY
  cd "$work"
  if [ "$module" = Its ] && ! "$ANTT" check src/Its.antt > its.out 2>&1; then
    echo "error: the proof about programs of this form doesn't take $crate:"; grep -E '^src/Its' its.out | grep -v 'warning:\|note:' | cut -c1-300 | head -8; exit 1; fi
  "$ANTT" check src/Same.antt > same.out 2>&1 || {
    echo "error: LinesProgram.antt or LinesTwin.antt at $name is not the program of the folder:"; grep -E '^src/Same' same.out | grep -v 'warning:\|note:' | cut -c1-300 | head -8; exit 1; }
  while read -r fact; do
    local at; at=$(printf '%s' "$fact" | tr -d _); at=${at^}
    if "$ANTT" check "src/$at.antt" > control.out 2>&1; then echo "error: the control $fact passes"; exit 1; fi
    failed=$(sed -nE "s/^src\/$at\.antt:[0-9]+:[0-9]+: [A-Za-z]+: in \`([a-z_]+)\`.*/\1/p" control.out | sort -u | tr '\n' ' ')
    [ "$failed" = "$fact " ] || { echo "error: the control $fact fails elsewhere: ${failed:-no declaration}"; grep '^src' control.out | cut -c1-300 | head -5; exit 1; }
  done < facts
  echo "$crate: main, the types and the ids are those of the MIR$([ -z "$LEAN_LIB" ] || echo ", $([ "$module" = Its ] && echo "its module" || echo "src/$module.antt") is made of it, main of the twin is the driver's; with an array in the function's frame it is refused"); $(wc -l < facts) changed ones are refused"
}
if [ $# -gt 2 ]; then
  [ $# = 5 ] && [ ! -e "$5" ] || { echo "error: run.sh ANTT LEAN_LIB CRATE MIR WORK, and WORK must not be there" >&2; exit 1; }
  mkdir "$5"
  one "$3" "$(cd "$4" && pwd)" "$(cd "$5" && pwd)" Its
  exit 0
fi
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT
for it in fir symbol dot taps corr detect ofdm spectrum; do one ${it}_message "$PROJECT/tests/agree/fixtures/$it" "$WORK/$it" "${it^}Message"; done

# `main` without the call, as the optimizer leaves it if the function has no `#[inline(never)]`.
cp -r "$PROJECT/tests/agree/fixtures/fir" "$WORK/inlined"
sed -i '/app::filter/d' "$WORK/inlined/functions"
if python3 -I "$HERE/instance.py" fir_message "$WORK/inlined" /dev/null > /dev/null 2> "$WORK/inlined.err"; then echo "error: a main without a call passes"; exit 1; fi
grep -qF '#[inline(never)]' "$WORK/inlined.err" || { echo "error: a main without a call is refused for another reason:"; head -3 "$WORK/inlined.err"; exit 1; }
echo "a main without a call is refused, with the hint to \`#[inline(never)]\`"

# Two kernels with one symbol, and two with one id (the second function gets the path of the first too, else another check refuses it before).
twice() { # what, a sed script for `foreign`, one for `ids`, one for `functions`
  cp -r "$PROJECT/tests/agree/fixtures/detect" "$WORK/twice-$1"
  sed -i "$2" "$WORK/twice-$1/foreign"; sed -i "$3" "$WORK/twice-$1/ids"; sed -i "$4" "$WORK/twice-$1/functions"
  if python3 -I "$HERE/instance.py" detect_message "$WORK/twice-$1" /dev/null > /dev/null 2> "$WORK/twice.err"; then echo "error: two kernels with the same $1 pass"; exit 1; fi
  grep -qF "two kernels have the same $1" "$WORK/twice.err" || { echo "error: two kernels with the same $1 are refused for another reason:"; head -3 "$WORK/twice.err"; exit 1; }
}
twice symbol 's/own_corr32/own_fir16/' '' ''
twice id '' "s/^9 .*/9 $(sed -n 's/^8 //p' "$PROJECT/tests/agree/fixtures/detect/ids")/" 's/^9 .*/9 kernel_fir16::fir16_kernel/'
echo "two kernels with the same symbol or the same id are refused"
