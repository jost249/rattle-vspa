/-
`own_shuf192t(out, in, n)`: the last of the four shuffles of 192 half-words that undo the interleaver of 16-QAM, with its second permutation (shuf192t.sx): what goes to the odd places comes from the second half, and there each 8 half-words
change places with the next 8.
The meaning and the proof are in [PickKernel.lean](../../VspaModel/Backend/PickKernel.lean); here Lean runs the checks on the text.
-/
import VspaModel.Backend.PickKernel

namespace Shuf192t
open Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs Vspa.Backend.Pick

def source : String := include_str "shuf192t.sx"
def text : MProg := text_of% source

-- ones where bit 4 of the lane is 0, and where it is 1; then both with ones in the even lanes
def low : Tm := every2 (sum [(Reg2.rd (ones, zeros) 0, const .real1 1)]) .half
def high : Tm := every2 (sum [(Reg2.rd (ones, zeros) 0 .half { chs := true }, const .real1 1)] (const .real1 2)) .half
def m : Reg2 := all (sum [(Reg2.rd (high, high) 0, const (.perm .cplx1S1) 1)] (Reg2.rd (low, low) 2)) .half
def n : Reg2 := all (sum [(Reg2.rd (low, low) 0, const (.perm .cplx1S1) 1)] (Reg2.rd (high, high) 2)) .half

def pick : Pick where
  unit := 3
  ahead := 5
  clob := [A 0, A 1, A 2, A 3]
  outs :=
    let a := fun k h => (m.rd 0, (Part.mk (cut k (k + 1) 20) h).odd); let b := fun k h => (n.rd 0, (Part.mk (cut k (k + 1) 12) h).odd)
    [all (sum [(m.rd 0, (Part.mk (ln 0) 0).even), b 1 0, a 1 0]), all (sum [b 1 1, a 1 1, (n.rd 0, (Part.mk (ln 0) 1).even)]), all (sum [(m.rd 0, (Part.mk (ln 1) 0).even), b 2 0, a 2 0])]
  idx := h / 2 + h % 2 * (88 + 16 * ((h / 16 + 1) % 2))

def plan : Walk.Plan := line_plan_of% text 0

def kernel : Backend.LineKernel :=
  pick.kernel (by decide +kernel) source text "_own_shuf192t" plan (plan_of% text 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The function, printed for Rattle. -/
def formula : Backend.Formula := pick.formula "shuf192t"
theorem formula_ok : formula.Of kernel := pick.formula_ok (by decide +kernel) _ rfl rfl

/-- For `make prog KERNELS=Shuf192t:Shuf192t.kernels`. -/
def kernels : List Backend.FullKernel := [kernel.full]
end Shuf192t
