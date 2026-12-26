/-
`own_shuf96(out, in, n)`: of each 96 half-words the first 48 go to the even places and the others to the odd ones; two such blocks in a round (shuf96.sx). Four of these one behind the other turn 16 rows into columns.
The meaning and the proof are in [PickKernel.lean](../../VspaModel/Backend/PickKernel.lean); here Lean runs the checks on the text.
-/
import VspaModel.Backend.PickKernel

namespace Shuf96
open Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs Vspa.Backend.Pick

def source : String := include_str "shuf96.sx"
def text : MProg := text_of% source

-- the masks of the middle line: lanes below 32 from the odd ones, the others from the even ones, and the rest
def od : Tm := every2 (sum [(const .real1 0 .half { chs := true }, const (.perm .cplx1S1) 1)] (const (.perm .cplx1S2) 2)) .half
def ev : Tm := every2 (sum [(const (.perm .cplx1S0) 0 .half, const (.perm .cplx1S1) 1)]) .half
def mask (r : Reg2) : Tm := r.rd 0 .half { abs := true }

def pick : Pick where
  unit := 3
  ahead := 4
  clob := [A 0, A 1, A 2]
  outs :=
    let m := mask (od, ev); let n := mask (ev, od); let o := mask (ones, ones)
    [all (sum [(o, (Part.mk (cut 0 1 24) 0).odd), (o, (Part.mk (ln 0) 0).even)]),
     all (sum [(n, (Part.mk (ln 0) 1).even), (m, (Part.mk (cut 0 1 24) 1).both), (n, (Part.mk (ln 2) 0).odd)]),
     all (sum [(o, (Part.mk (cut 1 2 24) 0).even), (o, (Part.mk (ln 2) 1).odd)])]
  idx := 96 * (h / 96) + 48 * (h % 96 % 2) + h % 96 / 2

def plan : Walk.Plan := line_plan_of% text 0

def kernel : Backend.LineKernel :=
  pick.kernel (by decide +kernel) source text "_own_shuf96" plan (plan_of% text 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The function, printed for Rattle. -/
def formula : Backend.Formula := pick.formula "shuf96"
theorem formula_ok : formula.Of kernel := pick.formula_ok (by decide +kernel) _ rfl rfl

/-- For `make prog KERNELS=Shuf96:Shuf96.kernels`. -/
def kernels : List Backend.FullKernel := [kernel.full]
end Shuf96
