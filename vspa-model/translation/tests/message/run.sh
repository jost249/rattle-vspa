#!/bin/bash
# The program of src/MessageRoom.antt is the one that the verdict's step dumped and the backend compiled (docs/TRANSLATION.md):
# `main`, `run` and the types there are, by `refl`, the terms in the files of the MIR folder, the depth of types is the compiler's default
# (`DEFAULT_TYPE_DEPTH`), and the folder is for the target vspa2, whose record MessageRoom.antt imports from the platform's library.
#   run.sh ANTT [MIR_DIR]      (default: vspa-model/tests/entry/mir)
# Then the controls: with one number of `main`, of `run`, of a type or the depth changed, that comparison and no other must fail.
set -euo pipefail
ANTT=$1
HERE=$(cd "$(dirname "$0")" && pwd)
PROJECT=$(cd "$HERE/../.." && pwd)
MIR=$(cd "${2:-$PROJECT/../tests/entry/mir}" && pwd)
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT
mkdir -p "$WORK/src"
python3 -I - "$PROJECT" "$MIR" "$WORK" <<'PY'
import json, os, re, sys
project, mir, work = sys.argv[1:4]
def read(name):
    return open(os.path.join(mir, name)).read().strip()
def refuse(why):
    print("error: " + why)
    sys.exit(1)

spec = json.load(open(os.path.join(project, "antt-project.json")))
mounts = {k: os.path.normpath(os.path.join(project, v)) for k, v in spec["mounts"].items()}
mounts["VspaTranslation"] = project
json.dump({"name": "VspaMessage", "mounts": mounts, "native-extensions": spec["native-extensions"]},
          open(os.path.join(work, "antt-project.json"), "w"), indent=2)

if read("target") != "vspa2":
    refuse("the MIR is not for vspa2")
functions = {n.split("::")[-1]: int(i) for i, n in (l.split() for l in read("functions").splitlines())}
if functions != {"main": 1, "run": 3} or read("roots").split() != ["1"]:
    refuse(f"the program is not `main` (1) and `run` (3) with the root `main`: {functions}, roots {read('roots').split()}")
types = [int(i) for i in read("types").split()]
source = open(os.path.join(project, "../../rattle/compiler/limits/src/lib.rt")).read()
depth = re.findall(r"\bDEFAULT_TYPE_DEPTH: u32 = ([0-9_]+);", source)
if len(depth) != 1:
    refuse("no DEFAULT_TYPE_DEPTH in the crate `limits`")
depth = int(depth[0].replace("_", ""))

# The folder numbers the items, and the module has the ids that the compiler gives them. What follows is all that the numbers stand for.
if types != [2, 4, 5]:
    refuse(f"the folder has other types than 2, 4 and 5: {types}")
ids = {"1": "main_id", "2": "uninit_id", "3": "run_id", "4": "slice_id", "5": "pair_id"}
def with_ids(text):
    return re.sub(r"M\.(function|named_term) (\d+) ", lambda it: f"M.{it[1]} {ids[it[2]]} ", text)

# The folder's file `ids` has what the numbers stand for. Only the types are compared: the crate with `main` is `app` there, so the ids of its functions are others
# than in the verdict. Those of the functions are looked for in the verdict's own program (applied/Applied.antt, `functions_there`).
if not os.path.exists(os.path.join(mir, "ids")):
    refuse("the folder has no file `ids`, so nothing says which types its numbers are")
values = dict(re.findall(r"^(\w+_id) = 0x([0-9a-f]+)$", open(os.path.join(project, "src/MessageIds.antt")).read(), re.M))
given = {int(number): int(value) for number, value in (l.split() for l in read("ids").splitlines())}
for number in types:
    if number not in given:
        refuse(f"the file `ids` has no line for the type {number}")
    if given[number] != int(values[ids[str(number)]], 16):
        refuse(f"{ids[str(number)]} is not the id of the type {number}")

def function(id_):
    text = read(f"{id_}.mir")
    if not text.startswith("some "):
        refuse(f"function {id_} has no MIR")
    return text[5:]

HEAD = """from Prim.Native.Char use Char, char
from Prim.Native.Nat use compare, lt, ℕ
from Prim.Native.String use String
from RattleLanguage.Syntax use Function, TypeDefinition, TypeId
use RattleLanguage.Syntax as M
from VspaTranslation.Message use defs, message_run_mir
from VspaTranslation.MessageIds use main_id, pair_id, run_id, slice_id, uninit_id
from VspaTranslation.MessageRoom use depth, message_main_mir
from native.Bool use eqb
from std.Bool use cond as pick, false, true
from std.List use List, [], ◌∷◌
from std.Option use Option, none, some
from std.Path use refl, ◌≡◌

-- The name of a system call, which the driver writes as a list of codes.
abbrev char_of : ℕ → Char
char_of n = (elim (compare n 0xd800) as (λ order. compare n 0xd800 ≡ order → Char) [
  | lt ↦ λ is_small. char n (rw is_small tt)
  | _ ↦ λ _. "?"
]) refl

abbrev string_of : List ℕ → String
string_of [] = ""
string_of (code ∷ rest) = String.◌∷◌ (char_of code) (string_of rest)

"""
def module(main, run, defs, limit):
    table = "none"
    for i in reversed(types):
        table = f"pick (eqb id {ids[str(i)]}) ({defs[i]}) ({table})"
    return HEAD + "\n".join([
        "pub same_main : message_main_mir ≡ " + main, "same_main = refl", "",
        "pub same_run : message_run_mir ≡ " + run, "same_run = refl", "",
        "pub same_types : (id : TypeId) → defs id ≡ " + table, "same_types _ = refl", "",
        "pub same_depth : depth ≡ " + str(limit), "same_depth = refl", ""])

def other(text):
    """The text with its last number changed."""
    at = list(re.finditer(r"(?<![\w.])\d+(?!\w)", text))[-1]
    return text[:at.start()] + str(int(at.group()) + 1) + text[at.end():]

main, run, defs = with_ids(function(1)), with_ids(function(3)), {i: with_ids(read(f"{i}.type")) for i in types}
changed = dict(defs)
changed[types[-1]] = other(changed[types[-1]])
for name, text in [("Same", module(main, run, defs, depth)), ("Main", module(other(main), run, defs, depth)),
                   ("Run", module(main, other(run), defs, depth)), ("Types", module(main, run, changed, depth)),
                   ("Depth", module(main, run, defs, depth + 1))]:
    open(os.path.join(work, "src", name + ".antt"), "w").write(text)

names = ["Same", "Main", "Run", "Types", "Depth"]
open(os.path.join(work, "src/Lib.antt"), "w").write("".join(f"pub mod {n}\n" for n in names))
PY
cd "$WORK"
"$ANTT" check src/Same.antt > same.out 2>&1 || {
  echo "error: MessageRoom.antt is not the program of the MIR folder:"; grep -E '^src/Same' same.out | grep -v 'warning:\|note:' | cut -c1-300 | head -8; exit 1; }
for name in Main Run Types Depth; do
  case $name in Main) test=same_main ;; Run) test=same_run ;; Types) test=same_types ;; Depth) test=same_depth ;; esac
  if "$ANTT" check src/$name.antt > control.out 2>&1; then echo "error: a changed ${name,,} passes"; exit 1; fi
  failed=$(sed -nE "s/^src\/$name\.antt:[0-9]+:[0-9]+: [A-Za-z]+: in \`([a-z_]+)\`.*/\1/p" control.out | sort -u | tr '\n' ' ')
  [ "$failed" = "$test " ] || { echo "error: the control $name fails elsewhere: ${failed:-no declaration}"; grep '^src' control.out | cut -c1-300 | head -5; exit 1; }
done
echo "main, run, the types and the depth of MessageRoom.antt are those of the MIR and of the compiler; four changed ones are refused"
