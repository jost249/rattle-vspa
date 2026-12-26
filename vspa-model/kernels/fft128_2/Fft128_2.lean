/-
`own_fft128_2(y, x, w, n)`: pass 2 of `n` FFTs of 128 points (stages 4 and 5), from memory to memory in single precision (fft128_2.sx). The formula and the proof are those of all passes
([FftKernel.lean](../../VspaModel/Backend/FftKernel.lean)); here Lean runs the checks on the text. That the passes one behind the other are the transform says [FftPasses.lean](../../VspaModel/Backend/FftPasses.lean).
-/
import VspaModel.Backend.FftKernel

namespace Fft128_2
open Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs

def source : String := include_str "fft128_2.sx"
def text : MProg := text_of% source
def plan : Walk.Plan := line_plan_of% text 0

def kernel : Backend.LineKernel :=
  Backend.Fft.kernel (Backend.Fft.two 7 3) (by decide +kernel) source text "_own_fft128_2" plan (plan_of% text 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The function, printed for Rattle. -/
def formula : Backend.Formula := Backend.Fft.formula (Backend.Fft.two 7 3) "fft128_2"
theorem formula_ok : formula.Of kernel := Backend.Fft.formula_ok _ (by decide +kernel) _ rfl rfl

/-- For `make prog KERNELS=Fft128_2:Fft128_2.kernels`. -/
def kernels : List Backend.FullKernel := [kernel.full]
end Fft128_2
