/-
`pf_copybits_sx` at the scalar level, as `copyEff` is for `pf_copy_sx` (Backend/KernelPre.lean): its precondition
and read footprint on Rattle's byte arguments, its effect as a function on scalar states (`copybitsEff`), and that
effect's agreement with the machine run (`copybitsEff_ok`). It copies lines bit by bit; `pf_copy_sx` goes through
half-fixed point and changes some words.
-/
import VspaModel.Backend.KernelPre
import VspaModel.Proofs.CopyBitsKernel

namespace Vspa.Backend

open Vspa.Proofs

/-- `pf_copybits_sx(y, x, n)`: `copybitsKernel`'s precondition on the halfword addresses. -/
def copybitsPreB (args : List Word) : Prop :=
  CbPre ((args.getD 1 0#32) >>> 1) ((args.headD 0#32) >>> 1) (args.getD 2 0#32).toNat ∧
    (args.headD 0#32).toNat % 2 = 0 ∧ (args.getD 1 0#32).toNat % 2 = 0

/-- DMEM by word after `pf_copybits_sx(a0, a1, g0)` (`copybitsKernel`'s post). -/
def copybitsMemW (s : St) (w : Nat) : Word :=
  if (s.a 0).toNat / 2 ≤ w ∧ w < (s.a 0).toNat / 2 + 32 * (s.g 0).toNat then
    readWord s.mem (2 * ((s.a 1).toNat / 2 + (w - (s.a 0).toNat / 2)))
  else readWord s.mem (2 * w)

/-- `pf_copybits_sx` as a function on scalar states. -/
def copybitsEff (s : St) : St := { poisonRegs s copybitsKernel.clobA [] with mem := halves (copybitsMemW s) }

/-- **`copybitsEff` agrees with the contract** on everything it fixes: memory, the kept registers,
`sp`, the return stack and the control state. -/
theorem copybitsEff_ok (p : Vspa.Machine.MProg)
    (hp : (p.code, p.labels, p.loopEnd) = (copybitsKernel.code, copybitsKernel.labels, copybitsKernel.loopEnd))
    (s : St) (m : Vspa.Machine.St) (hm : Fresh m) (hau : AuReady m) (hs : Stands m s)
    (hpre : CbPre (s.a 1) (s.a 0) (s.g 0).toNat) :
    ∃ t, Vspa.Machine.run p copybitsKernel.entry m = .ok t ∧ ∀ fl : Word × FlagY,
      (copybitsEff s).mem = (s.afterKernel t.view fl).mem ∧
      (∀ i : G, (copybitsEff s).g i = (s.afterKernel t.view fl).g i) ∧
      (∀ i : A, i.val ∉ copybitsKernel.clobA → (copybitsEff s).a i = (s.afterKernel t.view fl).a i) ∧
      (copybitsEff s).sp = (s.afterKernel t.view fl).sp ∧
      (copybitsEff s).rs = (s.afterKernel t.view fl).rs ∧
      Keeps (s.afterKernel t.view fl) (copybitsEff s) := by
  have e0 : s.kview.a 0 = s.a 0 := kview_a s 0 (by decide)
  have e1 : s.kview.a 1 = s.a 1 := kview_a s 1 (by decide)
  have eg : s.kview.g 0 = s.g 0 := kview_g s 0 (by decide)
  obtain ⟨t, hrun, hpost, hstep⟩ :=
    kernel_step copybitsKernel copybitsKernel_holds p hp s m hm (fun _ => hau) hs
      (by show CbPre (s.kview.a 1) (s.kview.a 0) (s.kview.g 0).toNat
          rw [e0, e1, eg]; exact hpre)
  obtain ⟨hY, hfr, -⟩ := hpost
  dsimp only at hY hfr
  rw [e0, e1, eg] at hY
  rw [e0, eg] at hfr
  refine ⟨t, hrun, fun fl => ?_⟩
  obtain ⟨_, _, hgk, haK, hgK, _, _, hsp, hrs, hkeep, _⟩ := hstep fl
  refine ⟨?_, fun i => ?_, fun i hi => ?_, hsp.symm, hrs.symm, ⟨hrs, hkeep.pc, hkeep.jump, hkeep.trap, hkeep.lc⟩⟩
  · show halves (copybitsMemW s) = halves t.view.mem
    congr 1
    funext w
    unfold copybitsMemW
    split
    · rename_i h
      have := hY (w - (s.a 0).toNat / 2) (by omega)
      rw [show (s.a 0).toNat / 2 + (w - (s.a 0).toNat / 2) = w by omega] at this
      rw [this]
      rfl
    · rename_i h
      rw [hfr w (by omega)]
      rfl
  · rw [hgK i (by simp [copybitsKernel])]
    show (if i.val ∈ ([] : List Nat) then poison else s.g i) = s.g i
    rw [if_neg (by simp)]
  · rw [haK i hi]
    show (if i.val ∈ copybitsKernel.clobA then poison else s.a i) = s.a i
    rw [if_neg hi]

end Vspa.Backend
