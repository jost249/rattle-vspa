/-
`answer` comes after every store of the program (docs/PROOFS.md, "The two calls of the entry"): `complete_told` at the place of the call, in a
run of the whole packed program.
-/
import VspaModel.Pack.EntryKernels

namespace Vspa.Pack.ProgPacked
open Vspa.Backend Vspa.Pack.BlockRun Vspa.Pack.BlockCheck Vspa.Pack.BlockEnd

theorem stepsP_trans {pb : PProg} {ks : List (String × (Backend.St → Backend.St))} {s u t : Backend.St} (h1 : StepsP pb ks s u)
    (h2 : StepsP pb ks u t) : StepsP pb ks s t := by
  induction h1 with
  | refl => exact h2
  | step _ ih => exact .step (ih h2)
  | call a b c d e f _ ih => exact .call a b c d e f (ih h2)

/-- The state in which a routine starts that the program calls at `c`: behind the call bundle and its two delay bundles, at the routine's
first bundle, with the return address on the stack. -/
def callee (nx : Nat → Nat) (c : Backend.St) : Backend.St :=
  { runOps [.nop, .nop] (age c) with pc := 0, jump := none, trap := false, rs := nx (nx (nx c.pc)) :: c.rs }

/-- **The program up to `complete`, then `complete` bundle by bundle.** The packed program runs from `s` to `c`, where it calls `complete`. `h` is the half-word
address of the reply.
- The run goes on behind the call with the memory that the routine's own bundles leave.
- At every bundle of the routine: if `answer` is the request, and was not at the call, then `value` and `status` are written, and all other memory is that
  of `c`, where every store of the run up to there is done. -/
theorem answer_after {pb : PProg} {s c : Backend.St} (hrun : StepsP pb entryKernels s c) (hq : c.Quiet) (hj : c.jump = none) (ht : c.trap = false)
    {b : List Op} (hb : pb.bundle c.pc = some b) (hc : b.filter notNop = [.jsrExt completeSym]) (hrs : c.rs.length < 16)
    (h : Nat) (hh : (c.a 0).toNat = h) (he : h % 2 = 0) (hlt : h + 6 ≤ 2 ^ 31) :
    let u := callee pb.next c
    let m := fun k => (iter (pbOf completeBlks) k u).mem
    (∃ t, StepsP pb entryKernels s t ∧ t.pc = pb.next (pb.next (pb.next c.pc)) ∧ t.rs = c.rs ∧ t.mem = m 6) ∧
    m 0 = c.mem ∧
    (readWord c.mem (h + 4) ≠ c.g (wr 0) → ∀ k, k ≤ 6 → readWord (m k) (h + 4) = c.g (wr 0) →
      readWord (m k) h = c.g (wr 2) ∧ readWord (m k) (h + 2) = c.g (wr 1) ∧ ∀ x, x < h ∨ h + 6 ≤ x → m k x = c.mem x) := by
  have hnops : runOps [.nop, .nop] (age c) = c := by
    obtain ⟨hp, hf⟩ := hq
    obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap⟩ := c
    simp only at hp hf; subst hp hf; rfl
  have hu : callee pb.next c = { c with pc := 0, jump := none, trap := false, rs := pb.next (pb.next (pb.next c.pc)) :: c.rs } := by
    unfold callee; rw [hnops]
  have hh' : hopP pb.next completeEff c = { completeEff c with pc := pb.next (pb.next (pb.next c.pc)) } := by unfold hopP; rw [hnops]
  have hgo : StepsP pb entryKernels s (hopP pb.next completeEff c) := stepsP_trans hrun (.call ht hj hb hc hrs rfl (.refl _))
  rw [hh'] at hgo
  rw [hu]
  have hp := complete_packed { c with pc := 0, jump := none, trap := false, rs := pb.next (pb.next (pb.next c.pc)) :: c.rs } hq rfl rfl rfl _ _ rfl
  refine ⟨⟨_, hgo, rfl, rfl, ?_⟩, rfl, fun hold k hk hnew =>
    complete_told { c with pc := 0, jump := none, trap := false, rs := pb.next (pb.next (pb.next c.pc)) :: c.rs } hq rfl rfl rfl _ _ rfl h hh he hlt hold k hk hnew⟩
  exact (congrArg (·.mem) hp.2).symm

end Vspa.Pack.ProgPacked
