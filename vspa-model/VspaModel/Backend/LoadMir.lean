/-
Reads a folder of MIR files, as `rattle/vspa-mir.sh` writes it, as a driver program. A tool: the
theorems speak about the program it returns, not about the folder (docs/TRANSLATION.md).
-/
import VspaModel.Backend.EntryCalls
import VspaModel.Backend.Statics

namespace Vspa.Backend.LoadMir
open Vspa Vspa.Backend Vspa.Backend.Mir Vspa.Backend.FromRattle

/-- The crates of the compiler's own library. Their contracts are proved with the compiler, so a claim need not name them. -/
def library : List String := ["core", "os", "access", "global", "alloc", "heap", "std", "vspa_host"]

/-- The claims `crate=proof` at the start of a text. The first word without `=` ends them, and what is behind it does not count. -/
def claimsOf (t : String) : List (String × String) :=
  (((t.splitOn " ").filter (· ≠ "")).takeWhile (·.contains '=')).filterMap fun w => match w.splitOn "=" with
    | c :: p => if c.isEmpty || ("".intercalate p).isEmpty then none else some (c, "=".intercalate p)
    | [] => none

/-- **What the caller must say to compile specialized MIR** (docs/BACKEND.md): `marked` is whether the folder has the file `specialized`, `crates` and
`functions` those two files, and `claim` the text of `--contracts-proved=TEXT`. TEXT has to name a proof for every crate of `crates`, as the specializer
puts code of one into functions of another. That somebody claims the proofs is all that is checked, not that there are any. The result is the line for
the generated files, none for other MIR. -/
def specializedNote (dir : String) (marked : Bool) (crates : Option String) (functions : String) (claim : Option String) :
    Except String (Option String) := do
  if !marked then return none
  let some t := claim | .error (s!"{dir} is specialized MIR, which lacks the checks of strict operators, casts and array indices: it is only for " ++
      "functions whose contracts are proved. If they are, say so with --contracts-proved=\"CRATE=PROOF ..\", " ++
      "a proof for each crate of the folder's file `crates`; it goes into the generated files")
  if !t.all (fun c => ' ' ≤ c && c ≤ '~' && c != '*' && c != '\\') then .error "--contracts-proved: only printable ASCII without * and \\"
  let some cs := crates | .error (s!"{dir} is specialized MIR without a file `crates`, so nobody knows whose contracts have to be proved " ++
    "(specialized-mir.sh writes it: `app` and each crate it was given, a line each)")
  let cs := (cs.splitOn "\n").filter (· ≠ "")
  if cs.isEmpty then .error s!"{dir}: the file `crates` is empty"
  -- the crate of a function is the start of its path
  let used := ((functions.splitOn "\n").filter (· ≠ "")).map fun l => (((l.splitOn " ").getD 1 "").splitOn "::").headD ""
  if let some c := used.find? fun c => !cs.contains c && !library.contains c then
    .error s!"{dir} has a function of the crate {c}, which its file `crates` does not name"
  let ps := claimsOf t
  let missing := cs.filter fun c => (ps.lookup c).isNone
  if !missing.isEmpty then .error (s!"--contracts-proved names no proof for {", ".intercalate missing}, of the crates {", ".intercalate cs} in {dir}: " ++
    "it needs CRATE=PROOF for each of them, before any other text")
  return some (s!"SPECIALIZED MIR, without the checks of strict operators, casts and array indices. Its crates: {", ".intercalate cs}. " ++
    s!"The caller says that their contracts are proved: {t}")

/-- `specializedNote` of a folder. -/
def specializedAt (dir : String) (claim : Option String) : IO (Except String (Option String)) := do
  let read := fun (f : String) => do if ← System.FilePath.pathExists s!"{dir}/{f}" then return some (← IO.FS.readFile s!"{dir}/{f}") else return none
  return specializedNote dir (← read "specialized").isSome (← read "crates") ((← read "functions").getD "") claim

/-- `Test.rattleProgram`, callees named by their last path segment. `specialized`: without the checks that a proved program does
not need (`FromRattle.Cx.specialized`); only for a folder that `specializedAt` took. `place`: the entry's name, and where its message and
its reply are, for a program that gets them by the two platform calls (`EntryCalls`). `own`: the C routines with a proof in another project.
The answer: the program, the parameters of each function, and the statics that it reads (with `entry`: that this function and what it calls read), laid out in `room`. -/
def loadWith (room : Tables.Room) (dir : String) (specialized : Bool := false) (place : Option (String × EntryCalls.Place) := none)
    (own : List Foreign := []) (entry : String := "") :
    IO (Except (List String) (Program × List (String × Nat) × List Table)) := do
  let lines := (← IO.FS.readFile s!"{dir}/functions").splitOn "\n" |>.filter (· ≠ "")
  let fns := lines.map fun l => match l.splitOn " " with
    | id :: path => (id.toNat!, " ".intercalate path)
    | [] => (0, "")
  -- the target the MIR is for (`target`, from stage0's WORK; x86_64 if the folder has none)
  let target ← match FromRattle.Target.parse (← if ← System.FilePath.pathExists s!"{dir}/target"
      then IO.FS.readFile s!"{dir}/target" else pure "x86_64") with
    | .ok t => pure t
    | .error e => return .error [e]
  -- the foreign functions (`<id>.foreign`, listed in `foreign`), each
  -- checked against the proved kernel of its symbol (`FromRattle.foreignOf`); they have no MIR
  let foreignText ← if ← System.FilePath.pathExists s!"{dir}/foreign" then
      IO.FS.readFile s!"{dir}/foreign" else pure ""
  let mut foreigns : List (Nat × Foreign) := []
  for line in (foreignText.splitOn "\n").filter (· ≠ "") do
    let some id := (line.splitOn " ").head!.toNat? | return .error [s!"foreign: the line {line}"]
    match Antt.parse (← IO.FS.readFile s!"{dir}/{id}.foreign") >>= (FromRattle.foreignOf · own) with
    | .ok g =>
      if (line.splitOn " ").getD 1 "" != g.sym then return .error [s!"foreign {id}: the symbol of {line}"]
      foreigns := foreigns ++ [(id, g)]
    | .error e => return .error [s!"foreign {id}: {e}"]
  let names := FromRattle.namesOf (foreigns.map (·.1)) (fns.map fun (id, path) => (id, (path.splitOn "::").getLast?.getD path))
  let fns := fns.filter fun (id, _) => (foreigns.lookup id).isNone
  for (id, path) in fns do
    let some name := names.lookup id | continue
    if name != (path.splitOn "::").getLast?.getD path then
      IO.eprintln s!"note: {path} (function {id}) is compiled as {name}: other functions of the program have the same name"
  if !foreigns.isEmpty && (← System.FilePath.pathExists s!"{dir}/axioms-unchecked") then
    IO.println "note: the foreign calls were not checked against a verdict's axioms (vspa-mir.sh)"
  -- the impls whose methods are called (`<id>.impl`, listed in `impls`)
  let implText ← if ← System.FilePath.pathExists s!"{dir}/impls" then
      IO.FS.readFile s!"{dir}/impls" else pure ""
  let implIds := (implText.splitOn "\n").filterMap (·.toNat?)
  let mut impls : FromRattle.Impls := []
  for id in implIds do
    match Antt.parse (← IO.FS.readFile s!"{dir}/{id}.impl") >>= FromRattle.implMethods with
    | .ok ms => impls := impls ++ [(id, ms)]
    | .error e => return .error [s!"impl {id}: {e}"]
  -- the struct types (`<id>.type`, listed in `types`)
  let typeText ← if ← System.FilePath.pathExists s!"{dir}/types" then
      IO.FS.readFile s!"{dir}/types" else pure ""
  let mut types : List (Nat × Antt.T) := []
  for id in (typeText.splitOn "\n").filterMap (·.toNat?) do
    match Antt.parse (← IO.FS.readFile s!"{dir}/{id}.type") with
    | .ok t => types := types ++ [(id, t)]
    | .error e => return .error [s!"type {id}: {e}"]
  -- with `RATTLE_ROOTS=path,…` only those roots and what they call are taken
  let fns ← match ← IO.getEnv "RATTLE_ROOTS" with
    | none => pure fns
    | some rs =>
      let wanted := rs.splitOn ","
      let mut seen : List Nat := []
      let mut todo := (fns.filter fun (_, p) => wanted.contains p).map (·.1)
      while !todo.isEmpty do
        let id := todo.head!
        todo := todo.tail!
        if seen.contains id then continue
        seen := seen ++ [id]
        if let .ok t := Antt.parse (← IO.FS.readFile s!"{dir}/{id}.mir") then
          todo := todo ++ FromRattle.callees impls t
      pure (fns.filter fun (id, _) => seen.contains id)
  let mut mirs : List (Nat × Antt.T) := []
  let mut errs : List String := []
  for (id, path) in fns do
    match Antt.parse (← IO.FS.readFile s!"{dir}/{id}.mir") with
    | .ok t => mirs := mirs ++ [(id, t)]
    | .error e => errs := errs ++ [s!"{path}: {e}"]
  -- the two platform calls of an entry (`EntryCalls`)
  if let some (entry, pl) := place then
    if target != .vspa2 then return .error ["an entry with a message needs MIR for vspa2"]
    let some (id, _) := names.find? (·.2 == entry) | return .error [s!"no function {entry}, or more than one (see the notes)"]
    if (foreigns.lookup id).isSome then return .error [s!"{entry} is a C function"]
    match EntryCalls.entryCalls pl types impls id (((foreigns.map (·.1)).foldl max 0) + 1) mirs with
    | .ok (ms, f) => mirs := ms; foreigns := foreigns ++ [(f, Mir.complete)]
    | .error e => return .error [s!"{entry}: {e}"]
  -- the parameters each function never reads (for the drop of a `&mut`, FromRattle.slotAddrs)
  let mut unread : List (Nat × List Nat) := []
  for (id, t) in mirs do unread := unread ++ [(id, FromRattle.unreadParams t)]
  -- the statics that the functions point to (`<id>.static`)
  let mut read : List (Nat × Nat × List Nat) := []
  let mut statics : List (Nat × Except String Nat) := []
  -- a function that `entry` does not reach gets no room for its tables, and is left out
  let near := if entry.isEmpty then fns.map (·.1) else FromRattle.reach impls mirs ((names.filter (·.2 == entry)).map (·.1))
  let far := (mirs.filter fun (id, t) => !near.contains id && !(FromRattle.staticsIn t).isEmpty).map (·.1)
  for id in ((mirs.filter fun (id, _) => !far.contains id).flatMap fun (_, t) => FromRattle.staticsIn t).eraseDups do
    if !(← System.FilePath.pathExists s!"{dir}/{id}.static") then
      statics := statics ++ [(id, .error s!"the folder has no {id}.static (its writer may be older than tables)")]
    else match Antt.parse (← IO.FS.readFile s!"{dir}/{id}.static") >>= FromRattle.staticBytes types with
      | .ok (align, bytes) => read := read ++ [(id, align, bytes)]
      | .error e => statics := statics ++ [(id, .error e)]
  let tables ← match Tables.lay room read with
    | .ok ts => pure ts
    | .error e => return .error [e]
  statics := statics ++ tables.map fun (id, t) => (id, .ok t.addr)
  let mut prog : Program := []
  let mut params : List (String × Nat) := []
  for (id, path) in fns do
    let some t := mirs.lookup id | continue
    if far.contains id then continue
    match FromRattle.function names impls ((names.lookup id).getD path) t types unread target foreigns
        (specialized := specialized) (statics := statics) with
    | .ok f => prog := prog ++ [f]; params := params ++ [(path, f.params)]
    | .error e => errs := errs ++ [s!"{path}: {e}"]
  return if errs.isEmpty then .ok (prog, params, tables.map (·.2)) else .error errs

/-- `loadWith` for whoever has no use for tables: a program that reads one is refused, not taken without it. -/
def loadProg (dir : String) (specialized : Bool := false) (place : Option (String × EntryCalls.Place) := none)
    (own : List Foreign := []) : IO (Except (List String) (Program × List (String × Nat))) := do
  match ← loadWith {} dir specialized place own with
  | .error e => return .error e
  | .ok (prog, params, []) => return .ok (prog, params)
  | .ok (_, _, ts) => return .error [s!"the program reads {ts.length} static(s): tables are not taken here"]

end Vspa.Backend.LoadMir
