"""The premise on the hardware return stack at its limit (docs/PROOFS.md): the theorem file of `line_calls` (mir/lines), which calls a
kernel, with 15 and with 16 of the 16 entries in use, C's return address included. With 15 the program returns the right word and the
premise holds. With 16 the machine stops at the kernel call and the premise is false (target `returnstack` of the Makefile).

    python3 -I tests/translation/return_stack.py WORKDIR      (run from the top of vspa-model)"""
import subprocess
import sys
from pathlib import Path

work = Path(sys.argv[1]).resolve()
work.mkdir(parents=True, exist_ok=True)
theorem, out = work / "ReturnTheorem.lean", work / "ReturnStack.lean"
r = subprocess.run(["lake", "env", "lean", "--run", "tests/translation/ProgFile.lean", "tests/translation/mir/lines", "line_calls", "ii",
                    "0x1e00", str(theorem)])
if r.returncode:
    sys.exit("no theorem file for line_calls")

CHECK = r'''
open Vspa Vspa.Backend Vspa.Backend.Mir Vspa.Pack.ProgPacked.Gen
namespace Vspa.ReturnStack

local instance : Vspa.Backend.Own := Vspa.Backend.Own.none

/-- `prg_full` and the others ask for `s.rs.length + prg.returns lim ≤ 16`. It holds with 15 entries in use. -/
example : (List.replicate 15 0).length + prg.returns 0x1e00#32 ≤ 16 := by rw [prg_returns]; decide

/-- With 16 it is false. -/
example : ¬ (List.replicate 16 0).length + prg.returns 0x1e00#32 ≤ 16 := by rw [prg_returns]; decide

/-- The runs of `line_calls(3, 4)` with `n` entries in use: 15 returns the word, 16 stops at a call. -/
def runs : String :=
  let prog := (prg.opsF 0x1e00#32).toArray
  let run := fun n =>
    (FastRun.runKF prog 20000000 64 (FastRun.FS.init
      { g := fun r => if r = 0 then 3#32 else if r = 1 then 4#32 else 0#32, a := fun _ => 0#32, mem := fun _ => 0#16,
        sp := 0x400#32, rs := List.replicate n prog.size })).s
  -- the second line that `fill` made, word 4, and nothing from `odd`
  let want : Word := (4#32 * 2654435761#32 + 4#32) &&& 0x3fff3fff#32
  let (s, t) := (run 15, run 16)
  let good := !s.trap && s.pc == prog.size && s.g 0 == want
  let atCall := t.trap && match prog[t.pc - 1]? with | some (.jsrExt _) => true | _ => false
  s!"15 in use: {if good then "right" else "WRONG"}; 16 in use: {if atCall then "stops at a call" else "WRONG"}"

/-- info: "15 in use: right; 16 in use: stops at a call" -/
#guard_msgs in #eval runs

end Vspa.ReturnStack
'''
out.write_text("import VspaModel.Backend.FastRun\n" + theorem.read_text() + CHECK)
r = subprocess.run(["lake", "env", "lean", str(out)], capture_output=True, text=True)
print(r.stdout + r.stderr, end="")
print("return stack: 15 entries in use return, 16 stop at the call, the premise is false there" if r.returncode == 0 else "return stack: FAILED")
sys.exit(r.returncode != 0)
