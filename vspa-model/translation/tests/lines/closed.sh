#!/bin/bash
# For a program of the form of src/LinesProgram.antt (a message, one function with one or more kernels over lines, an answer): the program of its theorem file (tests/program, `prgSrc` of `prg_answeredAt`) is
# the one that the source's proof is about (`LinesTwin.image`, `verdict_lines_gives`): by `refl`, for the addresses of the file, with the routine `rattle_complete` as a variable. The stack
# that the file asks for (`prgNeed`) is the one of `WordImageHas.fits`, the message has the size there, and its address is a multiple of 128.
#   closed.sh CRATE ANTT LEAN_LIB THEOREM.lean MIR      ($LEAN, if set: the lean to run)
# CRATE is the program's crate. LEAN_LIB is the whole library (`lake build`) and, behind a colon, the folder of the project's own kernels (kernels/build). MIR is the folder that the program was
# compiled from. Nothing about the program has to be there before: instance.py makes its module from MIR, and run.sh checks that module and compares it with MIR.
# The program is printed by Lean from the theorem file itself, whose proofs are checked in the same run.
# Then the controls: with one thing changed in what was printed, that comparison and no other must fail.
# Before all that, statement.sh: the statements on both sides are still those that somebody read and found to be the same.
set -euo pipefail
CRATE=$1; ANTT=$2; LEAN_LIB=$3
HERE=$(cd "$(dirname "$0")" && pwd)
PROJECT=$(cd "$HERE/../.." && pwd)
THEOREM=$(cd "$(dirname "$4")" && pwd)/$(basename "$4"); MIR=$(cd "$5" && pwd)
TOP=$(mktemp -d); WORK=$TOP/work
trap 'rm -rf "$TOP"' EXIT
"$HERE/statement.sh" "$ANTT" "$LEAN_LIB"
"$HERE/run.sh" "$ANTT" "$LEAN_LIB" "$CRATE" "$MIR" "$WORK"
python3 -I - "$PROJECT" "$THEOREM" "$WORK/Print.lean" <<'PY'
import sys
project, theorem, out = sys.argv[1:4]
text, tool = open(theorem).read(), open(project + "/tests/agree/PrintFn.lean").read()
for needed in ["def prgSrc : Program", "def prgPlace : EntryCalls.Place", "def prgNeed : Nat", "#guard_msgs in #print axioms prg_answeredAt\n",
               "(hS : SourceGives (fun c => (putC prgSrc c).asks prgSyms .nothing) prg.entry.name prgPlace prgNeed Contract)"]:
    if needed not in text:
        sys.exit(f"error: {theorem} has no `{needed.strip()}`: it is not the theorem of a program that gets a message and calls own kernels, or it stops before `prg_answeredAt`")
start, end = "open Vspa Vspa.Backend Vspa.Backend.Mir", "/-- The ids that a dump's"
if tool.count(start) != 1 or tool.count(end) != 1:
    sys.exit("error: PrintFn.lean has another form")
open(out, "w").write(text + "\nnamespace Vspa.TheoremText\n" + tool[tool.index(start):tool.index(end)] + """
end Vspa.TheoremText
open Vspa.Pack.ProgPacked.Gen Vspa.TheoremText Vspa.Backend in
def main : IO UInt32 := do
  IO.println s!"{prgPlace.message} {prgPlace.size} {prgPlace.reply} {prgNeed} {prg.entry.name}"
  for f in prgSrc do
    match stmts prgSyms f.body with
    | .error e => IO.eprintln e; return 3
    | .ok body => IO.println s!"record \\{ name = \\"{f.name}\\"; params = {f.params}; locals = {f.locals}; body = {body} }"
  return 0
""")
PY
(cd "$WORK" && LEAN_PATH="$LEAN_LIB" "${LEAN:-lean}" --run Print.lean > printed 2> lean.err) || { echo "error: the theorem file does not check, or its program is outside the printer:"; { cat "$WORK/lean.err" "$WORK/printed"; } | cut -c1-300 | head -8; exit 1; }
python3 -I - "$HERE" "$WORK" "$CRATE" "$MIR" <<'PY'
import os, re, sys
here, work, crate, mir = sys.argv[1:5]
sys.path.insert(0, here)
sys.dont_write_bytecode = True
import instance
p = instance.program(crate, mir)
head, *fns = open(os.path.join(work, "printed")).read().strip().split("\n")
twins = {sym: short + "_twin" for sym, short in p["kernels"]}
fns = [re.sub(r"V\.foreign own_(own_\w+)", lambda it: "V.foreign " + twins[it[1]] if it[1] in twins else it[0], f) for f in fns]
at, size, reply, need, entry = head.split()
if (entry, size) != ("main", str(p["size"])):
    sys.exit(f"error: the source's proof is about `main` and a message of {p['size']} bytes, the theorem about `{entry}` and {size}")
if len(fns) != 2:
    sys.exit(f"error: the program of the theorem has {len(fns)} functions")
for sym, twin in twins.items():
    if twin not in fns[1]:
        sys.exit(f"error: the program of the theorem doesn't call {sym}, a kernel of the MIR")
one = p["kernels"][0]
# The control `Kernel`: another kernel in the place of the first, the next one of the program if it has two.
other = next((sym for sym in [*list(twins)[1:], "own_dot_conj", "own_cmul_conj"] if sym != one[0]))
def module(at, reply, need, fns, aligned=at):
    return "\n".join(["from Prim.Native.Nat use ◌%◌, ◌+◌", f"from VspaLines.Its use {', '.join(['its', *twins.values()])}", "from VspaTranslation.Kernels use line_k", f"from VspaTranslation.{'FftKernels' if other.startswith('own_fft') else 'LineKernels'} use {other}",
        "use VspaTranslation.LinesCallee as C", "use VspaTranslation.LinesTwin as T", "use VspaTranslation.Mir as V", "from std.List use [], ◌∷◌", "from std.Path use refl, ◌≡◌", "",
        f"pub same_program : (complete : V.Foreign) → T.image its {at} {reply} complete ≡ {''.join(f'({f}) ∷ ' for f in fns)}[]", "same_program _ = refl", "",
        f"pub same_call : (complete : V.Foreign) → T.entering its {at} {reply} complete ≡ V.scons (V.call 0 (V.fn \"{entry}\") []) V.snil", "same_call _ = refl", "",
        f"pub same_need : 80 + C.callee_need its its.callee ≡ {need}", "same_need = refl", "",
        f"pub aligned : {aligned} % 128 ≡ 0", "aligned = refl", ""])
def changed(old, new):
    text = "\n".join(fns)
    if old not in text:
        sys.exit(f"error: `{old}` is not in the program, for the control")
    return text.replace(old, new, 1).split("\n")
locals_ = re.search(r"locals = (\d+)", fns[1])[0]
cases = {"Same": module(at, reply, need, fns), "At": module(int(at) + 128, reply, need, fns), "Reply": module(at, int(reply) + 4, need, fns),
         "Kernel": module(at, reply, need, changed(twins[one[0]], f'(line_k "{other}" {other})')), "Locals": module(at, reply, need, changed(locals_, locals_ + "1")),
         "Missing": module(at, reply, need, fns[:1]), "Need": module(at, reply, int(need) + 4, fns), "Aligned": module(at, reply, need, fns, int(at) + 64)}
for name, text in cases.items():
    open(os.path.join(work, "src", name + ".antt"), "w").write(text)
open(os.path.join(work, "src/Lib.antt"), "w").write("".join(f"pub mod {n}\n" for n in ["Its", *cases]))
PY
cd "$WORK"
"$ANTT" check src/Same.antt > same.out 2>&1 || {
  echo "error: the program of the theorem is not the one of the source's proof:"; grep -E '^src/Same' same.out | grep -v 'warning:\|note:' | cut -c1-300 | head -8; exit 1; }
for name in At Reply Kernel Locals Missing Need Aligned; do
  case $name in Need) test=same_need ;; Aligned) test=aligned ;; *) test=same_program ;; esac
  if "$ANTT" check src/$name.antt > control.out 2>&1; then echo "error: the control $name passes"; exit 1; fi
  failed=$(sed -nE "s/^src\/$name\.antt:[0-9]+:[0-9]+: [A-Za-z]+: in \`([a-z_]+)\`.*/\1/p" control.out | sort -u | tr '\n' ' ')
  [ "$failed" = "$test " ] || { echo "error: the control $name fails elsewhere: ${failed:-no declaration}"; grep '^src' control.out | cut -c1-300 | head -5; exit 1; }
done
read -r at size reply need _ < printed
echo "the program of $(basename "$THEOREM") is \`LinesTwin.image\` of $CRATE, message at $at, reply at $reply, $need bytes of stack; seven changed ones are refused"
others="NOT SHOWN for ${CRATE}, a program that translation/tests/lines/applied.py doesn't know: a premise that the verdict doesn't meet would make the theorem say nothing (docs/MESSAGE_CLOSED.md)"
if python3 -I "$HERE/applied.py" "${CRATE%_message}" crates > /dev/null 2>&1; then others="which translation/tests/lines/applied.sh proves for this program; it was not run here"; fi
cat <<END   # docs/MESSAGE_CLOSED.md
still supposed: that the statement in AnTT and the premise in Lean say the same. That was read, not proved; statement.sh only finds that the text is the one that was read
still to be read for each program: its contract. The theorem holds for whatever contract the program has, also for an empty one
still supposed: that this MIR is a specialized version of the MIR in the verdict, and that the verdict meets the other premises of \`verdict_lines_gives\`: $others
still supposed: that the kernel in Lean and the one in AnTT do the same, which tests/clauses/records.py and translation/tests/mirror/lines.sh compare
END
