/-
`line_plan_of% p e`: the plan for the check of LineCheck.lean, for the text of `p` from bundle `e` on. It is evaluated once, when the file is compiled, and stands in the module as
data; it is only a hint to the check (OwnText.lean has the same for the check of the stores).
-/
import VspaModel.Proofs.OwnText
import VspaModel.Proofs.LineCheck

namespace Vspa.Machine.OwnText
open Lean Elab Term Meta

unsafe def elabLinePlanU (p e : Syntax) : TermElabM Expr := do
  let p ← evalU MProg ``MProg p
  return toExpr (Lines.guess p.code p.loopEnd (← evalU Nat ``Nat e))

@[implemented_by elabLinePlanU] opaque elabLinePlan (p e : Syntax) : TermElabM Expr

elab "line_plan_of% " p:term:max e:term:max : term => elabLinePlan p e

end Vspa.Machine.OwnText
