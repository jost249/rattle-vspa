/-
`own_rows3(out, in, n)`: three lines of 4 rows of 16 half-words each, by turns a row of the first, the second and the third (rows3.sx). The input starts one round before, with three lines that the kernel may read and that do not matter.
The meaning and the proof are in [PickKernel.lean](../../VspaModel/Backend/PickKernel.lean); here Lean runs the checks on the text.
-/
import VspaModel.Backend.PickKernel

namespace Rows3
open Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs Vspa.Backend.Pick

def source : String := include_str "rows3.sx"
def text : MProg := text_of% source
def pick : Pick where
  unit := 3
  ahead := 8
  clob := [A 0, A 1, A 2]
  outs :=
    let l := (Reg2.rd (ones, zeros) 0); let r := (Reg2.rd (zeros, ones) 0)
    let a := fun h => (Part.mk (ln 3) h).both; let c := fun h => (Part.mk (ln 5) h).both
    let b := fun h => (Part.mk (cut 1 4 24) h).both; let b' := (Part.mk (cut 4 7 24) 0).both
    let half := fun x y => every2 (sum [(l, x), (r, y)])
    [(half (a 0) (b 0), half (c 0) (a 0)), (half (b 1) (c 0), half (a 1) (b 1)), (half (c 1) (a 1), half b' (c 1))]
  idx := 192 + 64 * (h / 16 % 3) + 16 * (h / 48) + h % 16

def plan : Walk.Plan := line_plan_of% text 0

def kernel : Backend.LineKernel :=
  pick.kernel (by decide +kernel) source text "_own_rows3" plan (plan_of% text 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The function, printed for Rattle. -/
def formula : Backend.Formula := pick.formula "rows3"
theorem formula_ok : formula.Of kernel := pick.formula_ok (by decide +kernel) _ rfl rfl

/-- For `make prog KERNELS=Rows3:Rows3.kernels`. -/
def kernels : List Backend.FullKernel := [kernel.full]
end Rows3
