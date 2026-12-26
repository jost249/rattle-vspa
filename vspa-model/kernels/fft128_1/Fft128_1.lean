/-
`own_fft128_1(y, x, w, n)`: pass 1 of `n` FFTs of 128 points (samples in half_fixed, stages 1 to 3), from memory to memory in single precision (fft128_1.sx). The formula and the proof are those of all passes
([FftKernel.lean](../../VspaModel/Backend/FftKernel.lean)); here Lean runs the checks on the text. That the passes one behind the other are the transform says [FftPasses.lean](../../VspaModel/Backend/FftPasses.lean).
-/
import VspaModel.Backend.FftKernel

namespace Fft128_1
open Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs

def source : String := include_str "fft128_1.sx"
def text : MProg := text_of% source
def plan : Walk.Plan := line_plan_of% text 0

def kernel : Backend.LineKernel :=
  Backend.Fft.kernel Backend.Fft.head128 (by decide +kernel) source text "_own_fft128_1" plan (plan_of% text 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The function, printed for Rattle. -/
def formula : Backend.Formula := Backend.Fft.formula Backend.Fft.head128 "fft128_1"
theorem formula_ok : formula.Of kernel := Backend.Fft.formula_ok _ (by decide +kernel) _ rfl rfl

/-- For `make prog KERNELS=Fft128_1:Fft128_1.kernels`. -/
def kernels : List Backend.FullKernel := [kernel.full]
end Fft128_1
