/-
The two platform calls of a Rattle `main` on the chip (docs/BACKEND.md): from `main`'s MIR to MIR
that `FromRattle` takes. A tool, as the reader of the MIR folder is: what it does is not proved, but it refuses all that it does not know.

    main() -> u8 {
        let mut room = MaybeUninit::<[u32; N]>::uninit();
        if !message::receive(&mut room) { return 1 }        // system_call "vspa_receive" (room, size)
        …
        message::complete(request, status, value, words)    // system_call "vspa_complete" (request, status, value, room, size)
    }

- `room` is no frame memory but the message, at a fixed address (`Place.message`): the pointer to it is that constant.
- `receive` is no code. The M4 has written the message before it wakes the VSPA, so the call answers `size`. What `main` did
  to `room` before is a copy of uninitialised memory, and is dropped; anything else there is refused.
- `room` may be a struct whose only field with bytes is that array, as `line_kernels::Room`, whose other field gives it a line's alignment.
  The struct literal is such a copy, too. A pointer to that field is the pointer to `room` (`roomPointers`).
- `complete` is a call of the C routine `rattle_complete` (`Mir.complete`) with the address of the reply (`Place.reply`), and
  answers 0.
-/
import VspaModel.Backend.FromRattle
import VspaModel.Backend.CompleteRoutine

namespace Vspa.Backend.EntryCalls
open Vspa.Backend.Antt Vspa.Backend.FromRattle

/-- Where the M4 and the program meet, as byte addresses of the VSPA. The linker has to put them there. -/
structure Place where
  message : Nat
  /-- The bytes there. -/
  size : Nat
  /-- `result`, `status`, `answer`. -/
  reply : Nat
  deriving Repr, Inhabited

/-- The message starts at a line, and the reply is no part of it. The two are in the VSPA's 32 bits. -/
def Place.ok (p : Place) : Bool :=
  p.message % 128 == 0 && p.reply % 4 == 0 && 0 < p.size && p.message + p.size ≤ 2 ^ 31 && p.reply + 12 ≤ 2 ^ 31 &&
    (p.message + p.size ≤ p.reply || p.reply + 12 ≤ p.message)

def isWordInt (i : T) : Bool := ["u32", "i32"].contains i.name

/-- A constant that a term names, or that the user of a generic type gave. -/
partial def lengthOf : Env → Nat → Option Nat
  | .mk terms args, k =>
    match args[k]? with
    | some (env, j) => lengthOf env j
    | none => do
      let c ← terms[k]?
      match c.name, c.args with
      | "const_term", [.num n] => some n
      | _, _ => none

mutual
/-- The bytes of a type of words, `MaybeUninit` and structs with one field that has bytes seen through. -/
partial def bytesOf (types : List (Nat × T)) : Env → T → Option Nat
  | .mk terms args, t =>
    let rec term : Nat → Option Nat := fun k =>
      match args[k]? with
      | some (.mk ts as, j) => bytesOf types (.mk ts as) (.app "generic" [.num j])
      | none => do
        let tm ← terms[k]?
        match tm.name, tm.args with
        | "type_term", [τ] => bytesOf types (.mk terms args) τ
        | "array_term", [.num e, .num n] =>
          return (← lengthOf (.mk terms args) n) * (← term e)
        | "named_term", [.num id, .list js] =>
          let ns ← fieldBytes types (.mk terms args) id js
          -- the field with bytes starts the struct. The others may align it to a line at most, and then nothing is missing behind the field
          match ns with
          | [n] => some n
          | _ => match ns.filter (· != 0) with
            | [n] => if n % 128 == 0 then some n else none
            | _ => none
        | _, _ => none
    match t.name, t.args with
    | "int", [i] => if isWordInt i then some 4 else none
    | "array", [e, .num n] => return n * (← bytesOf types (.mk terms args) e)
    | "maybe_uninit", [x] => bytesOf types (.mk terms args) x
    | "generic", [.num k] => term k
    | _, _ => none

/-- The bytes of each field of a struct. -/
partial def fieldBytes (types : List (Nat × T)) : Env → Nat → List T → Option (List Nat)
  | .mk terms args, id, js => do
    let some (.app _ [r]) := types.lookup id | none
    let g ← r.field "generics"
    match g.field "parameter_count", g.field "terms", r.field "variants" with
    | some (.num pc), some (.list ts), some (.list [.list fs]) =>
      let js ← js.mapM fun (x : T) => match x with | .num j => some (Env.mk terms args, j) | _ => none
      if js.length != pc then none else fs.mapM (bytesOf types (.mk (genericIndex pc ts) js))
    | _, _, _ => none
end

/-- The bytes of each field, for a type that a term names as a struct. -/
def fieldsOf (types : List (Nat × T)) (terms : List T) (τ : T) : List Nat :=
  match τ.name, τ.args with
  | "generic", [.num k] => match terms[k]? with
    | some tm => match tm.name, tm.args with
      | "named_term", [.num id, .list js] => (fieldBytes types (.mk terms []) id js).getD []
      | _, _ => []
    | none => []
  | _, _ => []

/-- Whether a type is `MaybeUninit`, or a term that names it. -/
partial def isUninit (terms : List T) (t : T) : Bool :=
  match t.name, t.args with
  | "maybe_uninit", [_] => true
  | "generic", [.num k] => match terms[k]? with
    | some tm => match tm.name, tm.args with
      | "type_term", [τ] => isUninit terms τ
      | _, _ => false
    | none => false
  | _, _ => false

/-- Whether a type is an array without elements, or a term that names it: a value without bytes. -/
partial def isEmpty (terms : List T) (t : T) : Bool :=
  match t.name, t.args with
  | "array", [_, .num 0] => true
  | "generic", [.num k] => match terms[k]? with
    | some tm => match tm.name, tm.args with
      | "type_term", [τ] => isEmpty terms τ
      | _, _ => false
    | none => false
  | _, _ => false

partial def chain (t : T) : M (List T) :=
  match t.name, t.args with
  | "skip", [] => pure []
  | "seq", [s, r] => return s :: (← chain r)
  | _, _ => throw s!"the body {t.name} is not understood"

def unchain (ss : List T) : T := ss.foldr (fun s r => .app "M.seq" [s, r]) (.app "M.skip" [])

/-- `d := name(operands)`, a system call. -/
def systemCall (t : T) : Option (Nat × String × List T) :=
  match t.name, t.args with
  | "assign", [.num d, rv] => match rv.name, rv.args with
    | "intrinsic", [c, .list os] => match c.name, c.args with
      | "system_call", [s] => match s.name, s.args with
        | "string_of", [.list cs] =>
          (cs.mapM fun (x : T) => match x with | .num n => some (Char.ofNat n) | _ => none).map fun cs => (d, String.ofList cs, os)
        | _, _ => some (d, "?", os)
      | _, _ => none
    | _, _ => none
  | _, _ => none

def local? (t : T) : Option Nat := match t.name, t.args with
  | "copy", [.num l] | "move", [.num l] => some l
  | _, _ => none

def constNat? (t : T) : Option Nat := match t.name, t.args with
  | "constant", [_, .num n] => some n
  | _, _ => none

def i32 : T := .app "M.int" [.app "M.i32" []]
def u32 : T := .app "M.int" [.app "M.u32" []]
def set (d : Nat) (τ : T) (n : Nat) : T := .app "M.assign" [.num d, .app "M.operand" [.app "M.constant" [τ, .num n]]]

/-- `isize` is `i32` at 32 bits. -/
partial def noIsize (t : T) : T :=
  match t with
  | .app h as => if t.name == "isize" && as.isEmpty then i32 else .app h (as.map noIsize)
  | .record fs => .record (fs.map fun (k, v) => (k, noIsize v))
  | .list xs => .list (xs.map noIsize)
  | t => t

/-- `complete`, as a call of the C function `f`. `p` is the pointer to the message, `n` its bytes. -/
partial def completes (pl : Place) (f p n : Nat) (t : T) : M T := do
  match t.name, t.args with
  | "seq", [s, r] =>
    let r ← completes pl f p n r
    match systemCall s with
    | some (d, "vspa_complete", [request, status, value, m, size]) =>
      if local? m != some p || constNat? size != some n then throw "complete: not the whole message"
      return .app "M.seq" [.app "M.call" [.num d, .app "M.function" [.num f, .list []],
        .list [.app "M.constant" [.app "M.usize" [], .num pl.reply], request, status, value]], .app "M.seq" [set d i32 0, r]]
    | some (_, name, _) => throw s!"the system call {name} is outside the subset (one receive, then complete)"
    | none => return .app "M.seq" [← completes pl f p n s, r]
  | _, _ => match t with
    | .app h as => return .app h (← as.mapM (completes pl f p n))
    | .list xs => return .list (← xs.mapM (completes pl f p n))
    | t => return t

/-- Whether the MIR has a system call. -/
def hasCalls (t : T) : Bool := (allNodes t).any (·.name == "system_call")

def isU8 (τ : T) : Bool := τ.name == "int" && (τ.args.map (·.name)) == ["u8"]

/-- The constants that `main` returns, from `u8` to `u32`. -/
partial def exits (t : T) : T :=
  match t with
  | .app h as => match t.name, as with
    | "return", [.app c [τ, .num k]] => if isU8 τ then .app h [.app c [u32, .num k]] else t
    | _, _ => .app h (as.map exits)
  | .list xs => .list (xs.map exits)
  | t => t

/-- The locals that are assigned once, the address of field `k` of `*p`, where `p` points to the message of type `τ` and `ok k`. -/
def roomPointers (p : Nat) (τ : T) (ok : Nat → Bool) (body : T) : List Nat :=
  (allNodes body).filterMap fun t => match t.name, t.args with
    | "assign", [.num q, rv] => match rv.name, rv.args with
      | "address_of", [l] => match l.name, l.args with
        | "field_of", [d, .num 0, .num k] => match d.name, d.args with
          | "deref", [o, τ'] => if local? o == some p && τ'.toString == τ.toString && ok k && assignCount q body == 1 then some q else none
          | _, _ => none
        | _, _ => none
      | _, _ => none
    | _, _ => none

/-- `p` for the locals `qs`, whose assignments are gone. -/
partial def forPointers (p : Nat) (qs : List Nat) (t : T) : T :=
  match t.name, t.args with
  | "seq", [s, r] => match s.name, s.args with
    | "assign", .num q :: _ => if qs.contains q then forPointers p qs r else .app "M.seq" [forPointers p qs s, forPointers p qs r]
    | _, _ => .app "M.seq" [forPointers p qs s, forPointers p qs r]
  | "copy", [.num q] | "move", [.num q] => if qs.contains q then .app "M.copy" [.num p] else t
  | _, _ => match t with
    | .app h as => .app h (as.map (forPointers p qs))
    | .record fs => .record (fs.map fun (k, v) => (k, forPointers p qs v))
    | .list xs => .list (xs.map (forPointers p qs))
    | t => t

/-- `main` with its two calls as above. `f` is a free function number, for `rattle_complete`. -/
def entryMain (pl : Place) (types : List (Nat × T)) (f : Nat) (t : T) : M T := do
  let some r := (match t with | .app _ [r] => some r | _ => none) | throw "no MIR"
  let get (k : String) : M T := match r.field k with
    | some v => pure v
    | none => throw s!"the record has no field {k}"
  let .list [] ← get "parameters" | throw "the entry has parameters"
  let terms ← match (← get "generics").field "parameter_count", (← get "generics").field "terms" with
    | some (.num 0), some (.list ts) => pure ts
    | _, _ => throw "the entry is generic"
  let body ← get "body"
  let ns := allNodes body
  if (ns.filter (·.name == "loop")).any hasCalls then throw "a system call in a loop: one wake-up is one message"
  if ns.any fun n => n.name == "cast" && n.args.any (·.name == "isize") then throw "a cast of isize"
  let vars ← match ← get "variables" with
    | .list vs => pure vs
    | _ => throw "variables"
  -- the memory that `receive` fills
  let fs := (← chain body).filter (fun s => s.name == "with_storage" && hasCalls s) |>.map fun s => match s.args with
    | [.num p, τ, _] => (p, roomPointers p τ (fun k => (fieldsOf types terms τ)[k]?.any (· != 0)) body)
    | _ => (0, [])
  let body := fs.foldl (fun b (p, qs) => forPointers p qs b) body
  let ss ← chain body
  let isRoom := fun (s : T) => s.name == "with_storage" && hasCalls s
  let (before, ws :: after) := ss.span (!isRoom ·) | throw "no receive into a local of the entry"
  let [.num p, τ, inner] := ws.args | throw "with_storage"
  if (before ++ after).any hasCalls then throw "a system call outside the message's scope"
  if assignCount p body != 0 then throw "the pointer to the message is assigned"
  let (pre, call :: rest) := (← chain inner).span (systemCall · |>.isNone) | throw "no receive"
  let some (d, "vspa_receive", [room, size]) := systemCall call | throw "the first system call is not receive"
  let some n := constNat? size | throw "receive: the size is no constant"
  if local? room != some p then throw "receive: not a local of its own"
  if bytesOf types (.mk terms []) τ != some n then throw s!"receive: {n} bytes are not the whole local"
  if n > pl.size then throw s!"the message has {n} bytes, there is room for {pl.size}"
  -- before it only copies of uninitialised memory
  let mut raw : List Nat := []
  for s in pre do
    let fresh := fun (o : T) => (local? o).any raw.contains
    match s.name, s.args with
    | "assign", [.num a, rv] =>
      let some v := vars[a]? | throw s!"there is no local {a}"
      let ok := match rv.name, rv.args with
        | "operand", [o] => fresh o || (o.name == "constant" && isUninit terms v && (o.args[0]?).any (isUninit terms))
        | "construct", [_, .num 0, .list []] => isEmpty terms v
        | "construct", [_, .num 0, .list os] => os.all fresh
        | _, _ => false
      if !ok then throw s!"before receive: {s}"
      raw := a :: raw
    | "store", [dst, v] =>
      let whole := match dst.name, dst.args with
        | "deref", [q, _] => local? q == some p
        | _, _ => false
      if !(whole && fresh v) then throw s!"before receive: {s}"
    | _, _ => throw s!"before receive: {s}"
  let rest ← completes pl f p n (unchain rest)
  let body' := unchain (before ++ set p (.app "M.usize" []) pl.message :: set d i32 n :: (← chain rest) ++ after)
  for a in raw do if mentionCount a body' != 0 then throw s!"local {a}: uninitialised memory is used"
  -- the exit code: a small number, which nobody reads on the chip
  let result ← get "result"
  let .record fs := r | throw "no record"
  return .app "some" [noIsize (.record (fs.map fun (k, v) =>
    (k, if k == "body" then (if isU8 result then exits body' else body') else if k == "result" && isU8 v then u32 else v)))]

/-- `entryMain` for the one function that has system calls, which has to be `entry` and be called by nobody. Gives the changed MIR and
the number of `rattle_complete`, which is `free` or more. -/
def entryCalls (pl : Place) (types : List (Nat × T)) (impls : Impls) (entry free : Nat) (mirs : List (Nat × T)) : M (List (Nat × T) × Nat) := do
  let f := (mirs.map (·.1)).foldl max free + 1
  if !pl.ok then throw s!"the message has to start at a multiple of 128, and the reply at a multiple of 4 outside of it: {repr pl}"
  for (id, t) in mirs do
    if (callees impls t).contains entry then throw s!"function {id} calls the entry"
    if id != entry && hasCalls t then throw s!"function {id}: a system call outside the entry"
  let mirs ← mirs.mapM fun (id, t) => if id == entry then return (id, ← entryMain pl types f t) else pure (id, t)
  return (mirs, f)

end Vspa.Backend.EntryCalls
