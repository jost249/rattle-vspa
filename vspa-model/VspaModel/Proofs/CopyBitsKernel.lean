/-
`pf_copybits_sx` at the call interface (`KernelSpec`, Kernel.lean). Not in one file with the proof: the
symbolic runs of CopyBits.lean depend on which `cbv_eval` rules are imported.
-/
import VspaModel.Proofs.CopyBits
import VspaModel.Proofs.Kernel

namespace Vspa.Proofs

open Vspa Vspa.Machine Vspa.Proofs.Programs

/-- `void pf_copybits_sx(uint32_t *Y, const uint32_t *X, unsigned n)`: `a0` = Y, `a1` = X (halfword
addresses), `g0` = n. -/
def copybitsKernel : KernelSpec where
  code := copybitsCode
  labels := copybitsLabels
  loopEnd := copybitsLoopEnd
  entry := "_pf_copybits_sx"
  nA := 2
  nG := 1
  clobA := [0, 1, 2]
  clobG := []
  pre v := CbPre (v.a 1) (v.a 0) (v.g 0).toNat
  post v w :=
    (∀ g, g < 32 * (v.g 0).toNat → w.mem ((v.a 0).toNat / 2 + g) = v.mem ((v.a 1).toNat / 2 + g)) ∧
    (∀ x, (x < (v.a 0).toNat / 2 ∨ (v.a 0).toNat / 2 + 32 * (v.g 0).toNat ≤ x) → w.mem x = v.mem x) ∧
    (CbKnown (v.a 1) (v.g 0).toNat v.memU →
      (∀ g, g < 32 * (v.g 0).toNat → w.memU ((v.a 0).toNat / 2 + g) = false) ∧
      (∀ x, (x < (v.a 0).toNat / 2 ∨ (v.a 0).toNat / 2 + 32 * (v.g 0).toNat ≤ x) → w.memU x = v.memU x))
  args_ok := by decide
  clob_ok := by decide
  pre_args := fun v w ha hg _ _ h => by
    rw [← ha 0 (by decide), ← ha 1 (by decide), ← hg 0 (by decide)]; exact h

theorem copybitsKernel_holds : copybitsKernel.Holds := by
  intro p hp s hs _ hpre
  obtain ⟨t, h, h1, h2, h3, h4, h5, -, -, -, -, -, -, h6⟩ := copybits_contract p hp s hs hpre
  exact ⟨t, h, ⟨h1, h2, h6⟩, h3, h4, h5, fun hr => absurd hr (by decide)⟩

end Vspa.Proofs
