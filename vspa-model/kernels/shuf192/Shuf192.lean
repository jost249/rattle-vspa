/-
`own_shuf192(out, in, n)`: of each 192 half-words the first 96 go to the even places and the others to the odd ones (shuf192.sx).
The meaning and the proof are in [PickKernel.lean](../../VspaModel/Backend/PickKernel.lean); here Lean runs the checks on the text.
-/
import VspaModel.Backend.PickKernel

namespace Shuf192
open Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs Vspa.Backend.Pick

def source : String := include_str "shuf192.sx"
def text : MProg := text_of% source
def pick : Pick where
  unit := 3
  ahead := 6
  clob := [A 0, A 1]
  outs :=
    let odd := fun k h => (one0, (Part.mk (ln k) h).odd); let even := fun k h => (one0, (Part.mk (ln k) h).even)
    [all (sum [odd 1 1, even 0 0]), all (sum [even 0 1, odd 2 0]), all (sum [odd 2 1, even 1 0])]
  idx := 96 * (h % 2) + h / 2

def plan : Walk.Plan := line_plan_of% text 0

def kernel : Backend.LineKernel :=
  pick.kernel (by decide +kernel) source text "_own_shuf192" plan (plan_of% text 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The function, printed for Rattle. -/
def formula : Backend.Formula := pick.formula "shuf192"
theorem formula_ok : formula.Of kernel := pick.formula_ok (by decide +kernel) _ rfl rfl

/-- For `make prog KERNELS=Shuf192:Shuf192.kernels`. -/
def kernels : List Backend.FullKernel := [kernel.full]
end Shuf192
