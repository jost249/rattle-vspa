#!/bin/bash
# The program of a theorem file from `make prog … PLACE=…` (`prgSrc` of `prg_answered`, docs/MESSAGE_CLOSED.md) is the one that the source's proof is about
# (`TwinMain.image`, `verdict_main_meets`): by `refl`, for the addresses of the file, with the routine `rattle_complete` as a variable. The stack that the file
# asks for (`prgNeed`) is the one of `ImageHas.fits`, and the message has the size there.
#   closed.sh ANTT LEAN_LIB THEOREM.lean      ($LEAN, if set: the lean to run)
# The program is printed by Lean from the theorem file itself, whose proofs are checked in the same run. LEAN_LIB is the whole library then (`lake build`).
# Then the controls: with one thing changed in what was printed, that comparison and no other must fail.
# Before all that, statement.sh: the statements on both sides are still those that somebody read and found to be the same.
set -euo pipefail
ANTT=$1; LEAN_LIB=$2
HERE=$(cd "$(dirname "$0")" && pwd)
PROJECT=$(cd "$HERE/../.." && pwd)
THEOREM=$(cd "$(dirname "$3")" && pwd)/$(basename "$3")
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT
"$HERE/statement.sh" "$ANTT" "$LEAN_LIB"
mkdir -p "$WORK/src"
python3 -I - "$PROJECT" "$THEOREM" "$WORK/Print.lean" <<'PY'
import sys
project, theorem, out = sys.argv[1:4]
text, tool = open(theorem).read(), open(project + "/tests/agree/PrintFn.lean").read()
for needed in ["def prgSrc : Program", "def prgPlace : EntryCalls.Place", "def prgNeed : Nat", "#guard_msgs in #print axioms prg_answered\n", "(Q := putC prgSrc)"]:
    if needed not in text:
        sys.exit(f"error: {theorem} has no `{needed.strip()}`: it is not the theorem of a program that gets a message, or it stops before `prg_answered`")
start, end = "open Vspa Vspa.Backend Vspa.Backend.Mir", "/-- The ids that a dump's"
if tool.count(start) != 1 or tool.count(end) != 1:
    sys.exit("error: PrintFn.lean has another form")
open(out, "w").write(text + "\nnamespace Vspa.TheoremText\n" + tool[tool.index(start):tool.index(end)] + """
end Vspa.TheoremText
open Vspa.Pack.ProgPacked.Gen Vspa.TheoremText Vspa.Backend in
def main : IO UInt32 := do
  IO.println s!"{prgPlace.message} {prgPlace.size} {prgPlace.reply} {prgNeed} {prg.entry.name}"
  for f in prgSrc do
    match stmts [] f.body with  -- []: `main` calls no kernel of its own
    | .error e => IO.eprintln e; return 3
    | .ok body => IO.println s!"record \\{ name = \\"{f.name}\\"; params = {f.params}; locals = {f.locals}; body = {body} }"
  return 0
""")
PY
(cd "$WORK" && LEAN_PATH="$LEAN_LIB" "${LEAN:-lean}" --run Print.lean > printed 2> lean.err) || { echo "error: the theorem file does not check, or its program is outside the printer:"; { cat "$WORK/lean.err" "$WORK/printed"; } | cut -c1-300 | head -8; exit 1; }
python3 -I - "$PROJECT" "$WORK" <<'PY'
import json, os, sys
project, work = sys.argv[1:3]
spec = json.load(open(os.path.join(project, "antt-project.json")))
mounts = {k: os.path.normpath(os.path.join(project, v)) for k, v in spec["mounts"].items()}
mounts["VspaTranslation"] = project
json.dump({"name": "VspaClosed", "mounts": mounts, "native-extensions": spec["native-extensions"]}, open(os.path.join(work, "antt-project.json"), "w"), indent=2)
head, *fns = open(os.path.join(work, "printed")).read().strip().split("\n")
at, size, reply, need, entry = head.split()
if (entry, size) != ("main", "8320"):
    sys.exit(f"error: the source's proof is about `main` and a message of 8320 bytes, the theorem about `{entry}` and {size}")
def module(at, reply, need, fns):
    return "\n".join(["from Prim.Native.Nat use ◌+◌", "from VspaTranslation.Message use message_run_need", "use VspaTranslation.Mir as V", "from VspaTranslation.TwinMain use entering, image",
        "from std.List use [], ◌∷◌", "from std.Path use refl, ◌≡◌", "",
        f"pub same_program : (complete : V.Foreign) → image {at} {reply} complete ≡ {''.join(f'({f}) ∷ ' for f in fns)}[]", "same_program _ = refl", "",
        f"pub same_call : (complete : V.Foreign) → entering {at} {reply} complete ≡ V.scons (V.call 0 (V.fn \"{entry}\") []) V.snil", "same_call _ = refl", "",
        f"pub same_need : 56 + message_run_need \"run\" ≡ {need}", "same_need = refl", ""])
def changed(old, new):
    text = "\n".join(fns)
    if text.count(old) != 1:
        sys.exit(f"error: `{old}` is not once in the program, for the control")
    return text.replace(old, new).split("\n")
cases = {"Same": module(at, reply, need, fns), "At": module(int(at) + 4, reply, need, fns), "Reply": module(at, int(reply) + 4, need, fns),
         "Order": module(at, reply, need, changed("(V.loc 6) ∷ (V.loc 7)", "(V.loc 7) ∷ (V.loc 6)")), "Locals": module(at, reply, need, changed("locals = 58", "locals = 59")),
         "Missing": module(at, reply, need, fns[:1]), "Need": module(at, reply, int(need) + 4, fns)}
for name, text in cases.items():
    open(os.path.join(work, "src", name + ".antt"), "w").write(text)
open(os.path.join(work, "src/Lib.antt"), "w").write("".join(f"pub mod {n}\n" for n in cases))
PY
cd "$WORK"
"$ANTT" check src/Same.antt > same.out 2>&1 || {
  echo "error: the program of the theorem is not the one of the source's proof:"; grep -E '^src/Same' same.out | grep -v 'warning:\|note:' | cut -c1-300 | head -8; exit 1; }
for name in At Reply Order Locals Missing Need; do
  case $name in Need) test=same_need ;; *) test=same_program ;; esac
  if "$ANTT" check src/$name.antt > control.out 2>&1; then echo "error: the control $name passes"; exit 1; fi
  failed=$(sed -nE "s/^src\/$name\.antt:[0-9]+:[0-9]+: [A-Za-z]+: in \`([a-z_]+)\`.*/\1/p" control.out | sort -u | tr '\n' ' ')
  [ "$failed" = "$test " ] || { echo "error: the control $name fails elsewhere: ${failed:-no declaration}"; grep '^src' control.out | cut -c1-300 | head -5; exit 1; }
done
read -r at size reply need _ < printed
echo "the program of $(basename "$THEOREM") is \`TwinMain.image\`, message at $at, reply at $reply, $need bytes of stack; six changed ones are refused"
