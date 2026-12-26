/-
The kernel `pf_copy_sx` at the scalar level, as `sumLo2Eff` is for
`pf_sum_lo2_sx` (docs/PROOFS.md, "Kernel effects for the backend"): their effect as a function on scalar states
(`copyEff`), its agreement with the machine run through `kernel_step`
(`copyEff_ok`), and the kernels' preconditions and read footprints on Rattle's
byte arguments, for `Mir.Foreign` (`sumLo2PreB`, `copyPreB`, `*Reads`).
-/
import VspaModel.Backend.Kernel
import VspaModel.Proofs.Chain

namespace Vspa.Backend

open Vspa.Proofs

/-! ## Preconditions and read footprints on byte arguments -/

/-- `pf_sum_lo2_sx(line)`: `line` word aligned, the 32 words in range. -/
def sumLo2PreB (args : List Word) : Prop :=
  (args.headD 0#32).toNat % 4 = 0 ∧ (args.headD 0#32).toNat / 2 + 64 ≤ 2 ^ 32

/-- `pf_copy_sx(y, x, n)`: `copyKernel`'s precondition on the halfword addresses. -/
def copyPreB (args : List Word) : Prop :=
  CpPre ((args.getD 1 0#32) >>> 1) ((args.headD 0#32) >>> 1) (args.getD 2 0#32).toNat ∧
    (args.headD 0#32).toNat % 2 = 0 ∧ (args.getD 1 0#32).toNat % 2 = 0

/-- The half-words `Mir.sumLo2`'s meaning reads: the 32 words of the line. -/
def sumLo2Reads (args : List Word) (h : Nat) : Prop :=
  (args.headD 0#32).toNat / 2 ≤ h ∧ h < (args.headD 0#32).toNat / 2 + 64

/-- The half-words `Mir.copy`'s meaning reads: the `n` lines of X. (The routine loads five lines
more, which never reach Y.) -/
def copyReads (args : List Word) (h : Nat) : Prop :=
  (args.getD 1 0#32).toNat / 2 ≤ h ∧ h < (args.getD 1 0#32).toNat / 2 + 64 * (args.getD 2 0#32).toNat

/-! ## The effects -/

/-- `kview`'s registers are the scalar state's. -/
theorem kview_a (s : St) (i : Nat) (h : i < 20) : s.kview.a i = s.a ⟨i, h⟩ := by simp [St.kview, h]
theorem kview_g (s : St) (i : Nat) (h : i < 12) : s.kview.g i = s.g ⟨i, h⟩ := by simp [St.kview, h]

/-- The kernel's registers `as`, `gs` and the flags poisoned (as `sumLo2Eff`). -/
def poisonRegs (s : St) (as gs : List Nat) : St :=
  { s with a := fun i => if i.val ∈ as then poison else s.a i,
           g := fun i => if i.val ∈ gs then poison else s.g i,
           flags := (poison, poison) }

/-- DMEM by word after `pf_copy_sx(a0, a1, g0)` (`copyKernel`'s post). -/
def copyMemW (s : St) (w : Nat) : Word :=
  if (s.a 0).toNat / 2 ≤ w ∧ w < (s.a 0).toNat / 2 + 32 * (s.g 0).toNat then
    copyWord (readWord s.mem (2 * ((s.a 1).toNat / 2 + (w - (s.a 0).toNat / 2))))
  else readWord s.mem (2 * w)

/-- `pf_copy_sx` as a function on scalar states. -/
def copyEff (s : St) : St := { poisonRegs s [0, 1] [] with mem := halves (copyMemW s) }

/-! ## Agreement with the machine -/

/-- **`copyEff` agrees with the contract** on everything it fixes: memory, the kept registers,
`sp`, the return stack and the control state. -/
theorem copyEff_ok (p : Vspa.Machine.MProg)
    (hp : (p.code, p.labels, p.loopEnd) = (copyKernel.code, copyKernel.labels, copyKernel.loopEnd))
    (s : St) (m : Vspa.Machine.St) (hm : Fresh m) (hau : AuReady m) (hs : Stands m s)
    (hpre : CpPre (s.a 1) (s.a 0) (s.g 0).toNat) :
    ∃ t, Vspa.Machine.run p copyKernel.entry m = .ok t ∧ ∀ fl : Word × FlagY,
      (copyEff s).mem = (s.afterKernel t.view fl).mem ∧
      (∀ i : G, (copyEff s).g i = (s.afterKernel t.view fl).g i) ∧
      (∀ i : A, i.val ∉ copyKernel.clobA → (copyEff s).a i = (s.afterKernel t.view fl).a i) ∧
      (copyEff s).sp = (s.afterKernel t.view fl).sp ∧
      (copyEff s).rs = (s.afterKernel t.view fl).rs ∧
      Keeps (s.afterKernel t.view fl) (copyEff s) := by
  have e0 : s.kview.a 0 = s.a 0 := kview_a s 0 (by decide)
  have e1 : s.kview.a 1 = s.a 1 := kview_a s 1 (by decide)
  have eg : s.kview.g 0 = s.g 0 := kview_g s 0 (by decide)
  obtain ⟨t, hrun, hpost, hstep⟩ :=
    kernel_step copyKernel copyKernel_holds p hp s m hm (fun _ => hau) hs
      (by show CpPre (s.kview.a 1) (s.kview.a 0) (s.kview.g 0).toNat
          rw [e0, e1, eg]; exact hpre)
  obtain ⟨hY, hfr, -⟩ := hpost
  dsimp only at hY hfr
  rw [e0, e1, eg] at hY
  rw [e0, eg] at hfr
  refine ⟨t, hrun, fun fl => ?_⟩
  obtain ⟨_, _, hgk, haK, hgK, _, _, hsp, hrs, hkeep, _⟩ := hstep fl
  refine ⟨?_, fun i => ?_, fun i hi => ?_, hsp.symm, hrs.symm, ⟨hrs, hkeep.pc, hkeep.jump, hkeep.trap, hkeep.lc⟩⟩
  · show halves (copyMemW s) = halves t.view.mem
    congr 1
    funext w
    unfold copyMemW
    split
    · rename_i h
      have := hY (w - (s.a 0).toNat / 2) (by omega)
      rw [show (s.a 0).toNat / 2 + (w - (s.a 0).toNat / 2) = w by omega] at this
      rw [this]
      rfl
    · rename_i h
      rw [hfr w (by omega)]
      rfl
  · rw [hgK i (by simp [copyKernel])]
    show (if i.val ∈ ([] : List Nat) then poison else s.g i) = s.g i
    rw [if_neg (by simp)]
  · rw [haK i hi]
    show (if i.val ∈ copyKernel.clobA then poison else s.a i) = s.a i
    rw [if_neg hi]

end Vspa.Backend
