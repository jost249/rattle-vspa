/- Writes kernels' clauses (`ClauseText`) as Rattle and as AnTT text:
    lake env lean --run tests/clauses/Print.lean NAME OUT-DIR [MODULE:CONST]     for clauses.py. NAME: the function in Rattle, e.g. copy_kernel
    lake env lean --run tests/clauses/Print.lean --crate NAME MODULE:CONST       the src/lib.rt of rattle/kernel_NAME
    lake env lean --run tests/clauses/Print.lean --specs NAME MODULE:CONST       its specs/Formula.antt
    lake env lean --run tests/clauses/Print.lean --record NAME MODULE:CONST      what records.py lets AnTT check of the kernel in translation/src/LineKernels.antt
    lake env lean --run tests/clauses/Print.lean --texts NAME OUT-DIR MODULE:CONST   the first for a `List ClauseText`
CONST in the compiled module MODULE is a project's own `List LineCrate`; without it NAME is one of `clauseTexts`. -/
import VspaModel.Backend.LineCrate
import Lean.Environment
import Lean.Util.Path
open Vspa.Backend

unsafe def ownU (α : Type) (type : Lean.Name) (what : String) : IO (List α) := do
  let [mod, const] := what.splitOn ":" | throw (IO.userError "MODULE:CONST")
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := `Init }, { module := mod.toName }] {}
  let some c := env.find? const.toName | throw (IO.userError s!"{mod} has no {const}")
  if c.type != Lean.mkApp (.const ``List [.zero]) (.const type []) then throw (IO.userError s!"{const} is not a List {type}")
  IO.ofExcept (env.evalConst (List α) {} const.toName)

@[implemented_by ownU] opaque own (α : Type) (type : Lean.Name) (what : String) : IO (List α)

def main (args : List String) : IO UInt32 := do
  if let ["--crate", name, what] := args then
    let some c := (← own LineCrate ``LineCrate what).find? (·.name == name) | IO.eprintln s!"no LineCrate has the name {name}"; return 2
    IO.print c.lib; return 0
  if let ["--specs", name, what] := args then
    let some c := (← own LineCrate ``LineCrate what).find? (·.name == name) | IO.eprintln s!"no LineCrate has the name {name}"; return 2
    IO.print c.specs; return 0
  if let ["--record", name, what] := args then
    let some c := (← own LineCrate ``LineCrate what).find? (·.name == name) | IO.eprintln s!"no LineCrate has the name {name}"; return 2
    IO.print c.record; return 0
  match args with
  | ["--texts", name, out, what] =>
    let some c := (← own ClauseText ``ClauseText what).find? (·.name == name) | IO.eprintln s!"no ClauseText has the name {name}"; return 2
    write out c; return 0
  | [name, out] =>
    let some c := clauseTexts.find? (·.name == name) | IO.eprintln s!"no ClauseText has the name {name}"; return 2
    write out c; return 0
  | [name, out, what] =>
    let some c := (← own LineCrate ``LineCrate what).find? (·.clause.name == name) | IO.eprintln s!"no LineCrate has the function {name}"; return 2
    write out c.clause
    IO.FS.writeFile (System.FilePath.mk out / "Printed.antt") c.isPrinted
    IO.FS.writeFile (System.FilePath.mk out / "Formula.antt") c.specs
    return 0
  | _ => IO.eprintln "NAME OUT-DIR [MODULE:CONST], or --crate|--specs|--record NAME MODULE:CONST, or --texts NAME OUT-DIR MODULE:CONST"; return 2
where write (out : String) (c : ClauseText) : IO Unit := do
  IO.FS.writeFile (System.FilePath.mk out / "clause.rt") (c.rattle ++ "\n")
  IO.FS.writeFile (System.FilePath.mk out / "Clause.antt") c.antt
