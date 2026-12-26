"""A changed packed text has to be refused (target `text-neg` of the Makefile), for `line_calls` (mir/lines). Changed certificates are
cases of prog_neg.py.

    python3 -I tests/translation/text_neg.py WORKDIR      (run from the top of vspa-model)

1. `ProgFile.lean` makes the theorem file and the text. Given that text back (`PACKED.sx NAME`) it has to take it.
2. Texts with one thing changed, given to it in the same way: each has to be refused, and no theorem file may be left.
3. Single changes of single lines, put to `FullRun.checkText`, which reads a text as Machine/Full.lean does: it has to refuse each."""
import re
import subprocess
import sys
from pathlib import Path

work = Path(sys.argv[1]).resolve()
work.mkdir(parents=True, exist_ok=True)
NAME, LIMIT = "line_calls", "0x1e00"
good, sx, bad_sx, out = work / "TextTheorem.lean", work / "good.sx", work / "changed.sx", work / "changed.lean"


def prog(lean_out, *more):
    r = subprocess.run(["lake", "env", "lean", "--run", "tests/translation/ProgFile.lean", "tests/translation/mir/lines", NAME, "ii",
                        LIMIT, str(lean_out), *more], capture_output=True, text=True)
    return r.returncode, (r.stdout + r.stderr).strip()


code, said = prog(good, f"--sx={sx}")
if code:
    sys.exit("no theorem file and text:\n" + said[-1500:])
text = sx.read_text()
lines = text.split("\n")
start = lines.index(f"_{NAME}:") + 1
ops = [i for i in range(start, len(lines)) if lines[i].strip().endswith(";") and lines[i].strip() != "nop;"]
labels = [m.group(1) for l in lines if (m := re.match(rf"\s*(L_{NAME}_\d+):$", l))]


def first(pattern):
    return next(i for i in ops if re.search(pattern, lines[i]))


def edit(i, *new):
    return lines[:i] + list(new) + lines[i + 1:]


def short_wait():
    """A load, `nop`s, then an op that reads the loaded register: one `nop` less."""
    for i in ops:
        m = re.match(r"\s*ld\S* (g\d+), ", lines[i])
        if not m:
            continue
        j = i + 1
        while lines[j].strip() == "nop;":
            j += 1
        if j > i + 1 and re.search(rf"\b{m.group(1)}\b", lines[j].split(",", 1)[-1]):
            return lines[:i + 1] + lines[i + 2:]
    sys.exit("no load with a wait before its reader in this text")


bad = 0
code, said = prog(out, str(sx), NAME)
ok = code == 0 and out.exists()
bad += not ok
print(f"the untouched text: {'taken' if ok else 'WRONG'}")
if not ok:
    print(said[-1500:])

i = first(r"^\s*add ")
swap = next(i for i, j in zip(ops, ops[1:]) if j == i + 1 and lines[i] != lines[j])
jump = first(rf"\bjmp\S* L_{NAME}_\d+;")
old = re.search(rf"L_{NAME}_\d+", lines[jump]).group(0)
TAMPERED = {
    "an op changed": edit(i, lines[i].replace("add ", "sub ", 1)),
    "two ops exchanged": lines[:swap] + [lines[swap + 1], lines[swap]] + lines[swap + 2:],
    "a jump to another label": edit(jump, lines[jump].replace(old, next(l for l in labels if l != old))),
    "a wait after a load one bundle short": short_wait(),
    "a bundle dropped": edit(ops[len(ops) // 2]),
    "the text cut off": lines[:start + (len(lines) - start) // 2],
}
for what, new in TAMPERED.items():
    bad_sx.write_text("\n".join(new))
    out.write_text("-- of an earlier run\n")
    code, said = prog(out, str(bad_sx), NAME)
    ok = code != 0 and not out.exists() and new != lines
    bad += not ok
    print(f"{what}: {'refused: ' + said.splitlines()[-1][:160] if ok else 'ACCEPTED'}")

MUTANTS = r'''
open Vspa Vspa.Backend Vspa.Pack Vspa.Pack.BlockRun Vspa.Pack.BlockCheck Vspa.Pack.ProgPacked.Gen
namespace Vspa.TextMutants

local instance : Vspa.Backend.Own := Vspa.Backend.Own.none

def check (t : String) :=
  FullRun.checkText t "@NAME@" (prg.opsF 0x1e00#32) (pbOf (prg.blks (prgCert, prgOrders) 0x1e00#32)) (FullRun.kersOf (prg.opsF 0x1e00#32))

def mutants : IO Unit := do
  let txt : String := include_str "@TEXT@"
  if let .error e := check txt then throw (IO.userError s!"the untouched text is refused: {e}")
  let ls := (txt.splitOn "\n").toArray
  let at0 := (ls.findIdx? (·.trimAscii.toString == "_@NAME@:")).getD 0
  let mut kept : Array String := #[]
  let mut made := 0
  for i in [at0 + 1 : ls.size] do
    let s := ls[i]!
    for (a, b) in [("g3", "g4"), ("a1", "a2"), ("[sp-4]", "[sp-6]"), ("ldh ", "ldh.s "), ("add ", "sub "), ("jmp.ne", "jmp.eq"),
        ("jmp L", "nop; //L"), ("rts", "nop"), ("nop", "mv g0, 7"), ("jsr _pf_copy_sx", "jsr _pf_copybits_sx"), ("mpy ", "add ")] do
      let s' := s.replace a b
      if s' == s || s.trimAscii.toString.startsWith "//" then continue
      made := made + 1
      match check ("\n".intercalate (ls.set! i s').toList) with
      | .error _ => pure ()
      | .ok _ => kept := kept.push s!"line {i + 1}: {s'}"
  IO.println s!"{made} mutants of the decoded text, {kept.size} accepted"
  for k in kept do IO.println s!"  {k}"
  if made == 0 || !kept.isEmpty then throw (IO.userError "mutants accepted")

#eval mutants

end Vspa.TextMutants
'''
mutants = work / "Mutants.lean"
mutants.write_text("import VspaModel.Pack.FullText\n" + good.read_text() + MUTANTS.replace("@NAME@", NAME).replace("@TEXT@", str(sx)))
r = subprocess.run(["lake", "env", "lean", str(mutants)], capture_output=True, text=True)
print(r.stdout + r.stderr, end="")
bad += r.returncode != 0
print(f"text: {len(TAMPERED)} changed texts and the mutants to be refused, {bad} bad")
sys.exit(bad != 0)
