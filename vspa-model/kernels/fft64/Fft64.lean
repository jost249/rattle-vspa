/-
`own_fft64(y, x, w, n)`: `n` FFTs of 64 points, half_fixed to single precision, samples and result in natural order (fft64.sx). The formula and the
proof are those of all three lengths ([FftKernel.lean](../../VspaModel/Backend/FftKernel.lean)); here Lean runs the checks on the text.
-/
import VspaModel.Backend.FftKernel

namespace Fft64
open Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs

def source : String := include_str "fft64.sx"
def text : MProg := text_of% source
def plan : Walk.Plan := line_plan_of% text 0

def kernel : Backend.LineKernel :=
  Backend.Fft.kernel (Backend.Fft.whole 6) (by decide +kernel) source text "_own_fft64" plan (plan_of% text 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The function, printed for Rattle. -/
def formula : Backend.Formula := Backend.Fft.formula (Backend.Fft.whole 6) "fft64"
theorem formula_ok : formula.Of kernel := Backend.Fft.formula_ok _ (by decide +kernel) _ rfl rfl

/-- For `make prog KERNELS=Fft64:Fft64.kernels`. -/
def kernels : List Backend.FullKernel := [kernel.full]
end Fft64
