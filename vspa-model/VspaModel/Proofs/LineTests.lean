/-
The refusals of the check of LineCheck.lean, on the text of `pf_mul_sx`, and what it accepts besides. A build fails when one of them changes.

A bundle is changed with `at`, counted from the start of the loop. What is accepted here is right by `lines_run`: `rd` and `wr` may move as far as the values stay the same.
-/
import VspaModel.Proofs.LineMul

namespace Vspa.Machine.Lines.Tests
open Vspa.Proofs.Programs
open Vspa.Machine.Lines.MulText (pc shape)

/-- The text up to the next routine. -/
def cut : Array (List Instr) :=
  let n := ((timedomainLabels.map (·.2)).filter (· > pc)).foldl min timedomainCode.size
  (timedomainCode.toList.take n).toArray
/-- The first bundle of the loop. -/
def top : Nat := ((timedomainLoopEnd.map (·.1)).filter (· > pc)).foldl min cut.size

abbrev Text := Array (List Instr)
def Text.at (c : Text) (n : Int) (f : List Instr → List Instr) : Text := c.modify (top + n).toNat f
def Text.without (c : Text) (n : Int) (p : Instr → Bool) : Text := c.at n (·.filter (!p ·))
def Text.with (c : Text) (n : Int) (i : Instr) : Text := c.at n (i :: ·)

def ok (c : Text) (s : Shape := shape) : Bool := (why c timedomainLoopEnd pc s).isEmpty
/-- Refused, and the message has these words. -/
def says (c : Text) (m : String) (s : Shape := shape) : Bool := (why c timedomainLoopEnd pc s).any fun l => (l.splitOn m).length > 1

def isLd (n : Nat) : Instr → Bool | .ldV r _ => r == ⟨true, n⟩ | _ => false
def isWr : Instr → Bool | .wr _ => true | _ => false
def isMad : Instr → Bool | .rmad => true | _ => false
def isRd (p : Nat) : Instr → Bool | .rd q => q == p | _ => false
def x : Instr := .ldV ⟨true, 1⟩ (.lines 1)
def y : Instr := .ldV ⟨true, 2⟩ (.lines 1)

#guard ok cut

-- a load one bundle late (the other one takes its place)
#guard says ((((Text.without cut 0 (isLd 1)).with 0 y).without 1 (isLd 2)).with 1 x) "of the output"
-- a wrong step of a pointer, in the loop and in front of it
#guard says (Text.at cut 0 (·.map fun i => if isLd 1 i then .ldV ⟨true, 1⟩ (.lines 2) else i)) "further in each round"
#guard says (Text.at cut (-3) (·.map fun i => if isLd 1 i then .ldV ⟨true, 1⟩ (.lines 2) else i)) "behind the last one of the round"
-- the buffers swapped
#guard says (cut.map (·.map fun i => if isLd 1 i then y else if isLd 2 i then x else i)) "of the output"
-- `wr` a bundle too early: the AU result has not arrived
#guard says ((Text.without cut 0 isWr).with 2 (.wr .straight)) "of the output"
-- one delay bundle missing in front of the loop: `set.loop` needs its distance, and the pipeline has a line less
#guard !ok (cut.toList.eraseIdx (top - 1)).toArray
-- fewer lines read ahead promised than are read
#guard says cut "behind the last one" { shape with bufs := shape.bufs.map ({ · with ahead := 3 }) }
-- a register that the routine changes and the shape does not name
#guard !ok cut { shape with clob := [⟨true, 0⟩, ⟨true, 1⟩] }
-- another formula
#guard !ok cut { shape with want := (.wr .straight .halfFixed 1 MulText.value, .wr .straight .halfFixed 0 MulText.value) }

-- accepted: the same values a bundle earlier or later
#guard ok ((Text.without cut 2 isMad).with 1 .rmad)
#guard ok ((Text.without cut 0 isWr).with 1 (.wr .straight))
#guard ok ((Text.without cut 2 (isRd 1)).with 0 (.rd 1))
#guard ok ((Text.without cut 1 (isRd 0)).with 2 (.rd 0))

/-! A count of 1 is covered (`CountOk.pos`): the loop runs once. A count of 0 is not: the machine, like the chip's simulator, takes `set.loop` with 0 as a loop of 65536 rounds, so a
kernel's contract asks for at least one line. -/
example (s : St) (q : Walk.Plan) : ¬ CountOk s q 0 := fun h => absurd h.pos (Nat.lt_irrefl 0)
example (s : St) (q : Walk.Plan) (h : ∀ r, q.count = some r → (s.reg r).toNat = 1) : CountOk s q 1 := ⟨h, by decide, by decide⟩

end Vspa.Machine.Lines.Tests
