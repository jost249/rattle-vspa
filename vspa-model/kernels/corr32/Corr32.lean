/- `own_corr32` (written by kernels/corr/gen.py): the checks of the text; formula and proof are in VspaModel/Backend/CorrKernel.lean. -/
import VspaModel.Backend.CorrKernel

namespace Corr32
open Vspa Vspa.Machine Vspa.Proofs

def source : String := include_str "corr32.sx"
def text : MProg := text_of% source

def kernel : Backend.LineKernel :=
  Backend.Corr.kernel 32 (by decide) source text "_own_corr32" 0 (line_plan_of% text 0) (plan_of% text 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Its function, as it is printed for Rattle. -/
def formula : Backend.Formula := Backend.Corr.formula "corr32" 32
theorem formula_ok : formula.Of kernel := Backend.Corr.formula_ok "corr32" (by decide) rfl rfl

/-- For `make prog KERNELS=Corr32:Corr32.kernels`. -/
def kernels : List Backend.FullKernel := [kernel.full]
end Corr32
