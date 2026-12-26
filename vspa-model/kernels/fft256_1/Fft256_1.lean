/-
`own_fft256_1(y, x, w, n)`: pass 1 of `n` FFTs of 256 points (samples in half_fixed, stages 1 and 2), from memory to memory in single precision (fft256_1.sx). The formula and the proof are those of all passes
([FftKernel.lean](../../VspaModel/Backend/FftKernel.lean)); here Lean runs the checks on the text. That the passes one behind the other are the transform says [FftPasses.lean](../../VspaModel/Backend/FftPasses.lean).
-/
import VspaModel.Backend.FftKernel

namespace Fft256_1
open Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs

def source : String := include_str "fft256_1.sx"
def text : MProg := text_of% source
def plan : Walk.Plan := line_plan_of% text 0

set_option maxHeartbeats 2000000 in
def kernel : Backend.LineKernel :=
  Backend.Fft.kernel Backend.Fft.head256 (by decide +kernel) source text "_own_fft256_1" plan (plan_of% text 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The function, printed for Rattle. -/
def formula : Backend.Formula := Backend.Fft.formula Backend.Fft.head256 "fft256_1"
theorem formula_ok : formula.Of kernel := Backend.Fft.formula_ok _ (by decide +kernel) _ rfl rfl

/-- For `make prog KERNELS=Fft256_1:Fft256_1.kernels`. -/
def kernels : List Backend.FullKernel := [kernel.full]
end Fft256_1
