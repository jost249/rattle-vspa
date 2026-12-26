/-
The kernels `sumLo2` and `copy` as the translation calls them: their symbols, their effects in
`knownKernels` (the ones `runK` hops over), and that they are `FOk` for them.
-/
import VspaModel.Backend.TranslationStmts
import VspaModel.Backend.KernelOut
import VspaModel.Backend.Mir

variable [Vspa.Backend.Outs]

namespace Vspa.Backend.Mir

open Vspa.Backend

omit [Vspa.Backend.Outs] in
theorem kernelSym_sumLo2 : kernelSym Vspa.Proofs.sumLo2Kernel = "pf_sum_lo2_sx" := rfl
omit [Vspa.Backend.Outs] in
theorem kernelSym_copy : kernelSym Vspa.Proofs.copyKernel = "pf_copy_sx" := rfl
omit [Vspa.Backend.Outs] in
theorem knownKernels_copy : knownKernels.lookup Mir.copy.sym = some copyEff := by
  simp only [knownKernels, Mir.copy, kernelSym_sumLo2, kernelSym_copy]; rfl

omit [Vspa.Backend.Outs] in
theorem knownKernels_sumLo2 : knownKernels.lookup Mir.sumLo2.sym = some sumLo2Eff := by
  simp [knownKernels, Mir.sumLo2]

theorem copy_fok : FOk knownKernels Mir.copy := by
  refine ⟨⟨copy_semReads, copy_outIn⟩, fun vals hl s hpre _ => ⟨copyEff, knownKernels_copy, ?_⟩⟩
  match vals, hl with
  | [y, x, n], _ => exact copy_effOk y x n hpre s

theorem sumLo2_fok : FOk knownKernels Mir.sumLo2 := by
  refine ⟨⟨sumLo2_semReads, sumLo2_outIn⟩, fun vals hl s _ _ => ⟨sumLo2Eff, knownKernels_sumLo2, ?_⟩⟩
  match vals, hl with
  | [q], _ => exact sumLo2_effOk q s

end Vspa.Backend.Mir
