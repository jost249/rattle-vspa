/-
`own_fft16(y, x, w, n)`: `4 n` FFTs of 16 points, half_fixed to single precision, samples and result in natural order (fft16.sx). The table is the one of own_fft64, of which this kernel reads the first 4 lines. The formula and the
proof are those of all three lengths ([FftKernel.lean](../../VspaModel/Backend/FftKernel.lean)); here Lean runs the checks on the text.
-/
import VspaModel.Backend.FftKernel

namespace Fft16
open Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs

def source : String := include_str "fft16.sx"
def text : MProg := text_of% source
def plan : Walk.Plan := line_plan_of% text 0

def kernel : Backend.LineKernel :=
  Backend.Fft.kernel (Backend.Fft.whole 4) (by decide +kernel) source text "_own_fft16" plan (plan_of% text 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The function, printed for Rattle. -/
def formula : Backend.Formula := Backend.Fft.formula (Backend.Fft.whole 4) "fft16"
theorem formula_ok : formula.Of kernel := Backend.Fft.formula_ok _ (by decide +kernel) _ rfl rfl

/-- For `make prog KERNELS=Fft16:Fft16.kernels`. -/
def kernels : List Backend.FullKernel := [kernel.full]
end Fft16
