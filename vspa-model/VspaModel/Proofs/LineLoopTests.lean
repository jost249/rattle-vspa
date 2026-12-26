/-
The check of LineCheck.lean on a hardware loop inside the loop over the lines, and on `ror`: what it accepts and what it refuses. A build fails when one of them changes.
Kernels of real use are kernels/fir16, kernels/fir and kernels/corr.
-/
import VspaModel.Proofs.LineLanes
import VspaModel.Proofs.LineText

namespace Vspa.Machine.Lines.LoopTests
open Vspa.Proofs

/-- y[j] = x[j] + x[j + 1] + x[j + 2] + x[j + 3], complex, half_fixed; the four steps for a line are a loop of their own. -/
def text : MProg := text_of% "    .text
    .global _move
    .type _move, @function
_move:
    clr.VRA;
    set.prec half_fixed, half_fixed, half_fixed, single, half_fixed;
    set.VRAptr rV, 128; set.Smode S0straight, S1real1;
    set.VRAptr rSt, 2;
    set.rot R0R1r2;
    rd S1; set.loop g0, 15;
    nop;
    ld.laddr [a1]+1; loop_begin;
    ld.laddr [a1]+0; set.loop 2, 1;
    nop;
    ld.normal R0;
    ld.normal R1; clr.au;
    rd S0; ror;
    rd S0; ror;
    rd S0; ror; rmac; loop_begin; loop_end;
    rmac;
    rmac;
    nop;
    nop;
    nop;
    wr.straight;
    st.laddr [a0]+1; loop_end;
    rts;
    nop;
    nop;
"

def A (n : Nat) : Reg := ⟨true, n⟩
def win (q : Nat) : Nat → Tm
  | 0 => .ld 0 0 q
  | k + 1 => .win (k + 1) (.ld 0 0 0) (.ld 0 0 1) (.ld 0 1 0) (.ld 0 1 1) q
def sumT : Nat → Tm
  | 0 => .zero
  | k + 1 => .au .rmad (.rd .straight {} 0 .halfFixed 0 (win 0 k) (win 1 k) .nil .nil) (.rd .real1 {} 1 .halfFixed 0 .nil .nil .nil .nil) (sumT k)
def moving (n : Nat) : Shape where
  out := A 0
  bufs := [{ ptr := A 1, ahead := 1 }]
  clob := [A 0, A 1]
  want := (.wr .straight .halfFixed 0 (sumT n), .wr .straight .halfFixed 1 (sumT n))

def code : Array (List Instr) := text.code
def le : List (Nat × Nat) := text.loopEnd
def ok (c : Array (List Instr)) (s : Shape := moving 4) (le := le) : Bool := (why c le 0 s).isEmpty
def says (c : Array (List Instr)) (m : String) (s : Shape := moving 4) (le := le) : Bool := (why c le 0 s).any fun l => (l.splitOn m).length > 1
/-- Bundle `n` changed. -/
def at_ (n : Nat) (f : List Instr → List Instr) : Array (List Instr) := code.modify n f

theorem taken : accepts text.code text.loopEnd (line_plan_of% text 0) 0 (moving 4) = true := by decide +kernel
#guard ok code
#guard le == [(7, 21), (14, 14)] || le == [(14, 14), (7, 21)]

-- three steps, or five
#guard says code "of the output" (moving 3)
#guard says code "of the output" (moving 5)
-- the inner loop once more, and once less
#guard says (at_ 8 fun l => l.map fun | .setLoop _ => .setLoop (.imm 3) | i => i) "of the output"
#guard says (at_ 8 fun l => l.map fun | .setLoop _ => .setLoop (.imm 1) | i => i) "of the output"
#guard ok (at_ 8 fun l => l.map fun | .setLoop _ => .setLoop (.imm 3) | i => i) (moving 5)
-- its count in a register: not known
#guard !ok (at_ 8 fun l => l.map fun | .setLoop _ => .setLoop (.reg ⟨false, 0⟩) | i => i)
#guard !ok (at_ 8 fun l => l.map fun | .setLoop _ => .setLoop (.reg ⟨false, 1⟩) | i => i)
-- both loops end at one bundle; a third one inside
#guard says code "ends together" (le := [(7, 21), (14, 21)])
#guard says ((at_ 15 (.loopBegin :: ·)).modify 14 (.setLoop (.imm 2) :: ·)) "third" (le := [(7, 21), (14, 17), (15, 15)])
-- `ror`: missing, without its mode, beside a load into R1, and beside a `wr` into R0
#guard says (at_ 13 (·.filter fun | .ror => false | _ => true)) "of the output"
#guard says (at_ 4 fun _ => [.nop]) "no set.rot"
#guard says ((at_ 11 (·.filter fun | .ldR .. => false | _ => true)).modify 12 (.ldR .normal 1 :: ·)) "beside"
#guard says ((at_ 2 (·.filter fun | .setPtr .. => false | _ => true)).modify 14 (.wr .straight :: ·)) "beside"
#guard says (at_ 12 (.setRot "r0r1r2" :: ·)) "beside"
#guard ok (at_ 12 (.ldR .normal 5 :: ·))
-- the same through the second window, R2 and R3
def second : Array (List Instr) :=
  (((at_ 4 fun _ => [.setRot "r2r3r2"]).modify 3 (.setPtr 0 128 :: ·)).modify 10 fun l => l.map fun | .ldR m _ => .ldR m 2 | i => i).modify 11 fun l => l.map fun | .ldR m _ => .ldR m 3 | i => i
#guard ok second
#guard !ok (second.modify 4 fun _ => [.setRot "r0r1r2"])
#guard !ok (at_ 4 fun _ => [.setRot "r2r3r2"])
#guard ok (second.modify 12 (.ldR .normal 1 :: ·))
#guard says (second.modify 12 (.ldR .normal 2 :: ·)) "beside"
-- two writes of one register: `ld.normal` beside the `wr`, `mv` beside `add`, an increment beside `clr.VRA`
#guard says (at_ 20 (.ldR .normal 2 :: ·)) "two writes"
#guard ok (at_ 20 (.ldR .normal 3 :: ·))
#guard says (at_ 6 fun _ => [.mv ⟨true, 1⟩ (.reg ⟨true, 1⟩), .add ⟨true, 1⟩ (.reg ⟨true, 1⟩) (.imm 0) false]) "two writes"
#guard says (at_ 0 (.setIncr 1 0 :: ·)) "a pair of ops"

end Vspa.Machine.Lines.LoopTests
