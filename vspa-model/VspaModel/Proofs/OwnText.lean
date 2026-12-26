/-
What a project writes down of its own kernel's text (docs/OWN_KERNELS.md): both terms are evaluated once, when the file is compiled, and stand in the module as
data. Nobody has to trust them. The text is compared with the source again by `make prog` (`LinkedImage.kerRoutine`), and a plan is only a hint to a check.

- `text_of% s`: the program (`MProg`: bundles, labels, loop ends) that the assembler source `s` decodes to.
- `plan_of% p e`: what the check of OwnStores.lean has to follow in the text of `p` from bundle `e` on.
-/
import Lean
import VspaModel.Proofs.OwnStores

namespace Vspa.Machine.OwnText
open Lean Elab Term Meta

deriving instance ToExpr for Vspa.Machine.Reg
deriving instance ToExpr for Src
deriving instance ToExpr for PostMod
deriving instance ToExpr for LdMode
deriving instance ToExpr for LogicOp
deriving instance ToExpr for WrMode
deriving instance ToExpr for Vspa.Arith.Lane.Prec
deriving instance ToExpr for NcoMode
deriving instance ToExpr for Instr
deriving instance ToExpr for Walk.Plan

unsafe def evalU (α : Type) (ty : Name) (e : Syntax) : TermElabM α := do
  let e ← elabTermEnsuringType e (mkConst ty)
  synthesizeSyntheticMVarsNoPostponing
  evalExpr α (mkConst ty) (← instantiateMVars e)

/-- Text, labels and loop ends of a source, without the lines (`bundles`), which only messages use. -/
def textOf (s : String) : Except String MProg := do
  let p ← load "kernel" s (Vspa.Sx.predefined 16)
  return { p with file := "", bundles := #[] }

unsafe def elabTextU (s : Syntax) : TermElabM Expr := do
  match textOf (← evalU String ``String s) with
  | .error e => throwError "the source has no program: {e}"
  | .ok p =>
    let e ← `(MProg.mk "" #[])
    let f ← elabTerm e none
    return mkApp3 (← instantiateMVars f) (← mkAppM ``List.toArray #[toExpr p.code.toList]) (toExpr p.labels) (toExpr p.loopEnd)

unsafe def elabPlanU (p e : Syntax) : TermElabM Expr := do
  let p ← evalU MProg ``MProg p
  return toExpr (Walk.guess p.code p.loopEnd (← evalU Nat ``Nat e))

@[implemented_by elabTextU] opaque elabText (s : Syntax) : TermElabM Expr
@[implemented_by elabPlanU] opaque elabPlan (p e : Syntax) : TermElabM Expr

elab "text_of% " s:term:max : term => elabText s
elab "plan_of% " p:term:max e:term:max : term => elabPlan p e

end Vspa.Machine.OwnText
