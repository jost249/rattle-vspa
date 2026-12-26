/-
The check of LineCheck.lean on a kernel that adds up lines (`Shape.sum`): what it accepts and what it refuses. A build fails when one of them changes.
-/
import VspaModel.Proofs.LineLanes
import VspaModel.Proofs.LineText

namespace Vspa.Machine.Lines.SumTests
open Vspa.Proofs

/-- s[j] = a[0][j] + … + a[n-1][j] for lines of 32 numbers in single precision, one bundle for a line. -/
def text : MProg := text_of% "    .text
    .global _sum
    .type _sum, @function
_sum:
    clr.VRA;
    set.prec single, single, single, single, single;
    set.VRAptr rS0, 64;
    ld.laddr [a1]+1; set.loop g0, 1;
    ld.laddr [a1]+1; rd S1; set.Smode S0straight, S1real1;
    ld.laddr [a1]+1; set.VRAptr rV, 128;
    ld.laddr [a1]+1; ld.normal R1; set.VRAptr rSt, 2;
    ld.laddr [a1]+1; ld.normal R1; rd S0;
    ld.laddr [a1]+1; ld.normal R1; rd S0; clr.au;
    ld.laddr [a1]+1; ld.normal R1; rd S0; rmac; loop_begin; loop_end;
    nop;
    nop;
    rts;
    wr.straight;
    st.laddr [a0]+1;
"

def A (n : Nat) : Reg := ⟨true, n⟩
/-- One line more. -/
def step (z : Tm) : Tm := .au .rmad (.rd .straight {} 0 .single 0 (.ld 0 0 0) (.ld 0 0 1) (.ld 0 0 0) (.ld 0 0 1)) (.rd .real1 {} 1 .single 0 .nil .nil .nil .nil) z
def shape : Shape where
  out := A 0
  bufs := [{ ptr := A 1, ahead := 6 }]
  rest := 1
  clob := [A 0, A 1]
  sum := some (step (.acc 0))
  want := (.wr .straight .single 0 (.acc 0), .wr .straight .single 1 (.acc 0))

/-- What the terms say: the sum of each lane, `rmad` with a one for each line. -/
def sums (a : Nat → Nat → Word) (j : Nat) : Nat → Word
  | 0 => Vspa.Arith.Lane.zero
  | n + 1 => Vspa.Arith.Lane.rmad (a n j) Vspa.Arith.Lane.one (sums a j n)

def code : Array (List Instr) := text.code
def ok (c : Array (List Instr)) (s : Shape := shape) : Bool := (why c text.loopEnd 0 s).isEmpty
def says (c : Array (List Instr)) (m : String) (s : Shape := shape) : Bool := (why c text.loopEnd 0 s).any fun l => (l.splitOn m).length > 1

/-- Bundle `n` changed. -/
def at_ (n : Nat) (f : List Instr → List Instr) : Array (List Instr) := code.modify n f
def isMac : Instr → Bool | .rmac => true | _ => false
def isClr : Instr → Bool | .clrAU => true | _ => false

theorem taken : accepts text.code text.loopEnd (line_plan_of% text 0) 0 shape = true := by decide +kernel
#guard ok code

-- without `clr.au` the sum starts from what the caller left
#guard says (at_ 8 (·.filter (!isClr ·))) "clr.au first"
-- `clr.au` in the loop, in the place of the first step
#guard !ok (at_ 9 fun l => .clrAU :: l.filter (!isMac ·))
-- a bundle too early: the first `rd` has not reached the AU
#guard !ok ((at_ 7 (.clrAU :: ·)).modify 8 fun l => .rmac :: l.filter (!isClr ·))
-- the sum behind one more line
#guard says (code.toList.insertIdx 10 [.rmac]).toArray "of the output"
-- cmac leaves every second lane undefined, and rmac goes on from all of them
#guard says ((at_ 9 fun l => .cmac :: l.filter (!isMac ·)).modify 10 (.rmac :: ·)) "undefined"
-- `wr` a bundle early gets the sum without the last line
#guard !ok (((at_ 13 fun _ => [.nop]).modify 12 (.wr .straight :: ·)))
-- a store in the loop
#guard says (at_ 9 fun l => .stV ⟨true, 0⟩ (.lines 0) :: l.filter fun | .ldV .. => false | _ => true) "before the loop has ended"
-- a step that is not on `acc 0`, two lines of output, and an output on the place of the input
#guard says code "has to add to acc 0" { shape with sum := some (step .zero) }
#guard says code "has to add to acc 0" { shape with sum := some (step (.acc (-1))) }
#guard says code "one line" { shape with rest := 2 }
#guard says code "one line" { shape with bufs := [{ ptr := A 1, ahead := 6, over := true }] }
-- another formula
#guard !ok code { shape with sum := some (.au .rmad (.rd .real1 {} 0 .single 0 .nil .nil .nil .nil) (.rd .real1 {} 1 .single 0 .nil .nil .nil .nil) (.acc 0)) }
#guard !ok code { shape with want := (.wr .straight .single 0 (.acc (-1)), .wr .straight .single 1 (.acc (-1))) }

/-- **What the kernel does**, for `n` lines. -/
theorem sum_correct (s : St) (hs : Fresh s) (ha : AuReady s) (n : Nat) (h0 : 0 < n) (hn : n ≤ 65536) (hg : (s.reg ⟨false, 0⟩).toNat = n)
    (ho : (s.reg (A 0)).toNat % 64 = 0 ∧ (s.reg (A 0)).toNat + 64 ≤ 2 ^ 32) (hi : (s.reg (A 1)).toNat % 64 = 0 ∧ (s.reg (A 1)).toNat + 64 * (n + 6) ≤ 2 ^ 32)
    (hd : (s.reg (A 1)).toNat + 64 * (n + 6) ≤ (s.reg (A 0)).toNat ∨ (s.reg (A 0)).toNat + 64 ≤ (s.reg (A 1)).toNat) :
    ∃ t, run text "_sum" s = .ok t ∧ (∀ j, j < 32 → t.memWord ((s.reg (A 0)).toNat / 2 + j) = sums (fun i j => s.memWord ((s.reg (A 1)).toNat / 2 + 32 * i + j)) j n) ∧
      ∀ w, (w < (s.reg (A 0)).toNat / 2 ∨ (s.reg (A 0)).toNat / 2 + 32 ≤ w) → t.memWord w = s.memWord w := by
  have hl : shape.lines n = 1 := by show 0 * n + 1 = 1; omega
  have hb : ({ ptr := A 1, ahead := 6 } : Buf).lines shape n = n + 6 := by show 1 * n + 6 = _; omega
  obtain ⟨t, t1, t2, t3, -⟩ := run_lines text (line_plan_of% text 0) shape "_sum" 0 (by decide +kernel) taken s hs ha n ⟨fun r hr => by
      have : (line_plan_of% text 0).count = some ⟨false, 0⟩ := by decide +kernel
      rw [this] at hr; cases hr; exact hg, h0, hn⟩
    ⟨by rw [hl]; exact ho, fun b hb' => by
      obtain rfl := List.mem_singleton.mp hb'
      rw [hb, hl]; exact ⟨hi.1, hi.2, .inr hd⟩⟩ [0, 1] [] (by decide)
  rw [hl] at t2 t3
  refine ⟨t, t1, fun j hj => (t2 j (by omega)).trans ?_, t3⟩
  rw [show j / 32 = 0 by omega, show j % 32 = j by omega]
  have key : ∀ k, env s shape accB k j = sums (fun i j => s.memWord ((s.reg (A 1)).toNat / 2 + 32 * i + j)) j k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [env_sum_succ s shape _ rfl k]
      show Vspa.Arith.Lane.rmad (rdVal .straight {} 0 .single 0 _ j) (rdVal .real1 {} 1 .single 0 _ j) (env s shape accB ((k : Int) + 0).toNat j) = _
      rw [rd_straight1 0 (by decide) _ _ (by omega), rd_real1 1 (by decide) _ _ _ _ (by omega), Int.add_zero, Int.toNat_natCast, ih, join_ld _ _ _ _ _ _ _ hj]
      rfl
  rw [want_straight1 _ shape (.acc 0) rfl _ _ hj]
  show env s shape accB (((1 * n : Nat) : Int) + 0).toNat j = _
  rw [Nat.one_mul, Int.add_zero, Int.toNat_natCast]
  exact key n

end Vspa.Machine.Lines.SumTests
