/-
`own_mix3(out, a, b, c, n)`: line by line three lines, each from the lines of `a`, `b` and `c` by turns, by the place in a row of 16 half-words (mix3.sx): the second permutation of the interleaver of 64-QAM, on the three levels of soft bits
behind the four shuffles.
The meaning and the proof are in [PickKernel.lean](../../VspaModel/Backend/PickKernel.lean); here Lean runs the checks on the text.
-/
import VspaModel.Backend.PickKernel

namespace Mix3
open Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs Vspa.Backend.Pick

def source : String := include_str "mix3.sx"
def text : MProg := text_of% source

-- ones in the lanes i with i % 4 % 3 = 0, 1, 2; then with i % 8 % 3 and with i % 16 % 3
def x : Reg2 := all (sum [(const (.perm .cplx1S0) 0 .half { chs := true }, const .real1 1 .half)] (const .real1 2 .half)) .half
def m4 : List Reg2 :=
  [all (sum [(const (.perm .cplx1S0) 0 .half, const .real1 1 .half)] (zero2 .half)) .half,
   all (sum [(x.rd 0 .half { chs := true }, const (.perm .cplx1S1) 1 .half)] (x.rd 2)) .half, all (sum [(x.rd 0, const (.perm .cplx1S1) 1 .half)] (zero2 .half)) .half]
def twice (m : List Reg2) : List Reg2 :=
  let r := fun k => Part.mk (m.getD k (.nil, .nil)) 0
  [(0, 1), (2, 0), (1, 2)].map fun (i, j) => all (sum [(one0, (r i).even .half), (one0, (r j).odd .half)] (zero2 .half)) .half
def mask (k : Nat) : Tm := ((twice (twice m4)).getD k (.nil, .nil)).rd 0

def pick : Pick where
  unit := 1
  ahead := 2
  clob := [A 0, A 1, A 2, A 3]
  bufs := 3
  outs := [(0, 2, 1), (1, 0, 2), (2, 1, 0)].map fun (i, j, k) => all (sum [(mask 0, (ln 0 i).rd 1 .halfFixed), (mask 1, (ln 0 j).rd 1 .halfFixed), (mask 2, (ln 0 k).rd 1 .halfFixed)])
  idx := h % 64
  buf := (h / 64 + 2 * (h % 16 % 3)) % 3

def plan : Walk.Plan := line_plan_of% text 0

def kernel : Backend.LineKernel :=
  pick.kernel (by decide +kernel) source text "_own_mix3" plan (plan_of% text 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The function, printed for Rattle. -/
def formula : Backend.Formula := pick.formula "mix3"
theorem formula_ok : formula.Of kernel := pick.formula_ok (by decide +kernel) _ rfl rfl

/-- For `make prog KERNELS=Mix3:Mix3.kernels`. -/
def kernels : List Backend.FullKernel := [kernel.full]
end Mix3
