/-
Prints the driver's MIR that `FromRattle` makes of one function as Lean source, so that a proof can
state it as a literal (docs/TRANSLATION.md). Callees are named from the folder's `functions`
list by their last path segment; a kernel call prints as its `Foreign` (`sumLo2`, `copy`, …).

    lake env lean --run tests/translation/DumpFn.lean MIR_DIR ID NAME
    lake env lean --run tests/translation/DumpFn.lean MIR_DIR ID copy_half check
    lake env lean --run tests/translation/DumpFn.lean MIR_DIR prog frame

With `prog` for ID, the whole folder is read as `vspa-isel-test` reads it (`loadProg`, a copy of `rattleProgram` with short names: the
foreign kernels, types, impls and unread parameters) and the function NAME is taken from it.

With `check`, it compares the translation with the literal of the proof instead
(`Backend/TranslationLiterals.lean`) and exits 1 if they differ. That check is the
tested seam between the front end's MIR and the proved part.
-/
import VspaModel.Backend.LoadMir
import VspaModel.Backend.MirShow
import VspaModel.Backend.TranslationLiterals

open Vspa Vspa.Backend Vspa.Backend.Mir Vspa.Backend.FromRattle Vspa.Backend.MirShow
  Vspa.Backend.LoadMir


def main (args : List String) : IO UInt32 := do
  let (dir, id, name, check) ← match args with
    | [d, i, n] => pure (d, i, n, false)
    | [d, i, n, "check"] => pure (d, i, n, true)
    | _ => IO.eprintln "usage: DumpFn MIR_DIR ID NAME [check]"; return 2
  let fromProg : IO (Except String Fn) := do
    match ← loadProg dir with
    | .error es => return .error ("\n".intercalate es)
    | .ok (prog, _) => return match prog.find? (·.name == name) with
      | some f => .ok f
      | none => .error s!"no function {name}"
  let fromOne : IO (Except String Fn) := do
    let text ← IO.FS.readFile s!"{dir}/{id}.mir"
    let names := uniqueNames <| ((← IO.FS.readFile s!"{dir}/functions").splitOn "\n").filterMap fun l =>
      match l.splitOn " " with
      | [i, p] => i.toNat?.map fun i => (i, ((p.splitOn "::").getLast?.getD p))
      | _ => none
    return Antt.parse text >>= (FromRattle.function names [] name · [] [] .vspa2 [])
  match ← (if id == "prog" then fromProg else fromOne) with
  | .error e => IO.eprintln e; return 1
  | .ok f =>
    if !check then
      IO.println (showFn f)
      return 0
    let some g := literals.lookup name | IO.eprintln s!"no literal for {name}"; return 1
    if showFn f == showFn g then
      IO.println s!"{name}: the translation equals the proof's literal"
      return 0
    IO.eprintln s!"{name}: the translation differs from the proof's literal"
    IO.eprintln (showFn f)
    return 1
