/-
Prints FromRattle's translation of one function of a MIR folder as an AnTT term of
`VspaTranslation.Mir.Fn` (src/Mir.antt), for the agreement test of `translate` (run.sh).

    lean --run PrintFn.lean MIR_DIR ID NAME [MESSAGE,SIZE,REPLY]
    lean --run PrintFn.lean MIR_DIR --tables

The foreign functions (`foreign`, `<id>.foreign`) are loaded as the driver loads them
(tests/translation/DumpFn.lean), and a call of one is printed as `V.foreign K.<kernel>`, the
kernel's `Foreign` in src/Kernels.antt. The impls (`impls`), the struct and enum types (`types`) and
the parameters a function never reads are given to FromRattle as the driver gives them (Test.lean).
A file `own` in the folder declares a project's own kernels, one a line: symbol, arguments (`p` a pointer, `i` a word, `-` none) and 1 or 0 for a
result. The declaration in the MIR must be the same (`foreignOf`). A call of one is printed as `V.foreign own_<symbol>`.
Exits 4 when FromRattle refuses the function (or a foreign function), 3 when it calls a kernel that
src/Kernels.antt does not have; 1 is lean's own failure (a library being rebuilt, say) or a folder
PrintFn cannot read, never a refusal. FromRattle's option `fuse` (`fuseTemps`) is on unless `FUSE=0`
is in the environment.

The folder's statics (`statics`, `<id>.static`) lie as the driver lays them, in its default block. `--tables` prints each one that is a table: `id address word …`, in
decimal. A function that points to another static is refused.

With MESSAGE,SIZE,REPLY (byte addresses) the function is an entry that gets a message by the two platform calls. Then the program is read as
the one of the theorem is (`LoadMir.loadProg`, with `EntryCalls`; `FUSE` is not looked at), and the call of `rattle_complete` is printed as `V.foreign complete`.
NAME is the entry then, or `ENTRY/NAME` for another function of its program.
-/
import VspaModel.Backend.LoadMir

open Vspa Vspa.Backend Vspa.Backend.Mir Vspa.Backend.FromRattle

def opnd : Operand → String
  | .loc i => s!"(V.loc {i})"
  | .const v => s!"(V.const {v.toNat})"

def binName : Binary → String
  | .add => "add" | .subtract => "subtract" | .multiply => "multiply" | .divide => "divide"
  | .remainder => "remainder" | .and => "land" | .or => "lor" | .xor => "lxor"
  | .shiftLeft => "shift_left" | .shiftRight => "shift_right"
  | .shiftRightSigned => "shift_right_signed" | .isEqual => "is_equal" | .isBelow => "is_below"
  | .isLess => "is_less" | .atWord => "V.at_word" | .atHalf => "V.at_half"  -- no such operator in AnTT, and `FromRattle` never makes it

def width : Width → String
  | .bits8 => "V.bits8" | .bits16 => "V.bits16" | .bits32 => "V.bits32"

def unName : Unary → String
  | .zeroExtend w => s!"(V.zero_extend {width w})"
  | .signExtendFrom w => s!"(V.sign_extend_from {width w})"

def rv : Rvalue → String
  | .use o => s!"(V.copy {opnd o})"
  | .unary op o => s!"(V.unary {unName op} {opnd o})"
  | .binary op a b => s!"(V.binary V.{binName op} {opnd a} {opnd b})"
  | .load w p => s!"(V.load {width w} {opnd p})"
  | .addrOf l => s!"(V.addr_of {l})"
  -- only a pass behind `FromRattle` makes it; AnTT has no such form and would refuse the text
  | .elem .. | .elemH .. => "(V.elem)"

def list (xs : List String) : String := "(" ++ String.join (xs.map (· ++ " ∷ ")) ++ "[])"

/-- The kernel of a symbol in src/Kernels.antt. -/
def kernel (own : List String) : String → Except String String
  | "pf_sum_lo2_sx" => pure "K.sum_lo2_k"
  | "pf_bitrev_sx" => pure "K.bitrev_k"
  | "pf_copy_sx" => pure "K.copy_k"
  | "rattle_complete" => pure "complete"
  | sym => if own.contains sym then pure s!"own_{sym}" else throw s!"no kernel {sym}"

mutual
partial def stmt (own : List String) : Stmt → Except String String
  | .assign l r => pure s!"V.assign {l} {rv r}"
  | .store w p v => pure s!"V.store {width w} {opnd p} {opnd v}"
  | .call l (.fn n) as => pure s!"V.call {l} (V.fn \"{n}\") {list (as.map opnd)}"
  | .call l (.foreign g) as => do pure s!"V.call {l} (V.foreign {← kernel own g.sym}) {list (as.map opnd)}"
  | .cond o a b => do pure s!"V.cond {opnd o} {← stmts own a} {← stmts own b}"
  | .block b => do pure s!"V.block {← stmts own b}"
  | .loop b => do pure s!"V.loop {← stmts own b}"
  | .exit d => pure s!"V.exit {d}"
  | .ret o => pure s!"V.ret {opnd o}"
  | .abort => pure "V.abort"
partial def stmts (own : List String) : List Stmt → Except String String
  | [] => pure "V.snil"
  | s :: rest => do pure s!"(V.scons ({← stmt own s}) {← stmts own rest})"
end

/-- The ids that a dump's list `f` names, one a line; none if there is no such file. -/
def ids (f : String) : IO (List Nat) := do
  if ← System.FilePath.pathExists f then
    return ((← IO.FS.readFile f).splitOn "\n").filterMap (·.toNat?)
  return []

def show1 (f : Fn) (own : List String := []) : IO UInt32 := do
  match stmts own f.body with
  | .error _ => return 3
  | .ok body =>
    IO.println s!"record \{ name = \"{f.name}\"; params = {f.params}; locals = {f.locals}; body = {body} }"
    return 0

/-- The project's own kernels (`own`). The meaning plays no part in the translation, and is not printed. -/
def ownOf (dir : String) : IO (Option (List Foreign)) := do
  let text ← if ← System.FilePath.pathExists s!"{dir}/own" then IO.FS.readFile s!"{dir}/own" else pure ""
  let mut own : List Foreign := []
  for line in (text.splitOn "\n").filter (· ≠ "") do
    let [sym, kinds, result] := line.splitOn " " | IO.eprintln s!"own: the line {line}"; return none
    let some kinds := (if kinds == "-" then [] else kinds.toList).mapM fun | 'p' => some CArg.ptr | 'i' => some .int | _ => none
      | IO.eprintln s!"own: the line {line}"; return none
    own := own ++ [{ sym, kinds, sem := fun _ _ => (0, []), result := result == "1" }]
  return some own

/-- The entry `name` of the program that the theorem is about, or with `entry/name` another function of it. -/
def entry (dir name place : String) : IO UInt32 := do
  let [some message, some size, some reply] := (place.splitOn ",").map (·.toNat?) | IO.eprintln "the place is MESSAGE,SIZE,REPLY, in bytes"; return 2
  let (start, name) := match name.splitOn "/" with | [start, name] => (start, name) | _ => (name, name)
  let some own ← ownOf dir | return 1
  match ← LoadMir.loadProg dir (specialized := ← System.FilePath.pathExists s!"{dir}/specialized") (place := some (start, ⟨message, size, reply⟩)) (own := own) with
  | .error es => IO.eprintln ("\n".intercalate es); return 4
  | .ok (prog, _) =>
    let some f := prog.find? (·.name == name) | IO.eprintln s!"no function {name}"; return 1
    show1 f (own.map (·.sym))

/-- The struct and enum types (`types`, `<id>.type`). -/
def typesOf (dir : String) : IO (List (Nat × Antt.T)) := do
  let mut types : List (Nat × Antt.T) := []
  for id in ← ids s!"{dir}/types" do
    match Antt.parse (← IO.FS.readFile s!"{dir}/{id}.type") with
    | .ok t => types := types ++ [(id, t)]
    | .error e => throw (IO.userError s!"type {id}: {e}")
  return types

/-- The folder's tables where they lie, and why another static is none. -/
def tablesOf (dir : String) (types : List (Nat × Antt.T)) : IO (List (Nat × Table) × List (Nat × Except String Nat)) := do
  let mut read : List (Nat × Nat × List Nat) := []
  let mut others : List (Nat × Except String Nat) := []
  for id in ← ids s!"{dir}/statics" do
    match Antt.parse (← IO.FS.readFile s!"{dir}/{id}.static") >>= FromRattle.staticBytes types with
    | .ok (align, bytes) => read := read ++ [(id, align, bytes)]
    | .error e => others := others ++ [(id, .error e)]
  match Tables.lay {} read with
  | .ok tables => return (tables, others)
  | .error e => throw (IO.userError e)

def main (args : List String) : IO UInt32 := do
  if let [d, "--tables"] := args then
    for (id, t) in (← tablesOf d (← typesOf d)).1 do
      IO.println (" ".intercalate ([id, t.addr].map toString ++ t.words.map (toString ·.toNat)))
    return 0
  let (dir, id, name) ← match args with
    | [d, i, n] => pure (d, i, n)
    | [d, _, n, place] => return ← entry d n place
    | _ => IO.eprintln "usage: PrintFn MIR_DIR ID NAME [MESSAGE,SIZE,REPLY]"; return 2
  let text ← IO.FS.readFile s!"{dir}/{id}.mir"
  let listed : List (Nat × String) := ((← IO.FS.readFile s!"{dir}/functions").splitOn "\n").filterMap fun l =>
    match l.splitOn " " with
    | i :: p => i.toNat?.map fun i => (i, (((" ".intercalate p).splitOn "::").getLast?.getD ""))
    | [] => none
  let foreignText ← if ← System.FilePath.pathExists s!"{dir}/foreign" then
      IO.FS.readFile s!"{dir}/foreign" else pure ""
  let some own ← ownOf dir | return 1
  let mut foreigns : List (Nat × Foreign) := []
  for line in (foreignText.splitOn "\n").filter (· ≠ "") do
    let some fid := (line.splitOn " ").head!.toNat? | IO.eprintln s!"foreign: the line {line}"; return 1
    match Antt.parse (← IO.FS.readFile s!"{dir}/{fid}.foreign") >>= (FromRattle.foreignOf · own) with
    | .ok g => foreigns := foreigns ++ [(fid, g)]
    | .error e => IO.eprintln s!"foreign {fid}: {e}"; return 4
  -- The impls whose methods are called (`impls`, `<id>.impl`), the struct and enum types (`types`,
  -- `<id>.type`) and the parameters each function never reads, as the driver's loader has them
  -- (`Test.lean`): without them FromRattle refuses functions that the driver takes.
  let mut impls : FromRattle.Impls := []
  for id in ← ids s!"{dir}/impls" do
    match Antt.parse (← IO.FS.readFile s!"{dir}/{id}.impl") >>= FromRattle.implMethods with
    | .ok ms => impls := impls ++ [(id, ms)]
    | .error e => throw (IO.userError s!"impl {id}: {e}")
  let types ← typesOf dir
  let (tables, others) ← tablesOf dir types
  let statics := others ++ tables.map fun (id, t) => (id, .ok t.addr)
  let names := namesOf (foreigns.map (·.1)) listed
  let mut unread : List (Nat × List Nat) := []
  for (id, _) in names do
    if ← System.FilePath.pathExists s!"{dir}/{id}.mir" then
      if let .ok t := Antt.parse (← IO.FS.readFile s!"{dir}/{id}.mir") then
        unread := unread ++ [(id, FromRattle.unreadParams t)]
  let fuse := (← IO.getEnv "FUSE") != some "0"
  -- MIR that Rattle's verdict specialized: without the checks of what is a fault in Rattle.
  let specialized ← System.FilePath.pathExists s!"{dir}/specialized"
  match Antt.parse text >>= (FromRattle.function names impls name · types unread .vspa2 foreigns fuse specialized statics) with
  | .error e => IO.eprintln e; return 4
  | .ok f => show1 f (own.map (·.sym))
