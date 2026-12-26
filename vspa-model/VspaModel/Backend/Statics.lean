/-
The bytes of a static, from the front end's `<id>.static` (docs/BACKEND.md). UNPROVED, like FromRattle.lean.

Taken: statics of `u32`, `i32`, `usize`, `u16`, `i16`, arrays of these, and structs around an array of words (`arrayStruct`), such as a line. Everything else is refused, a
pointer in a table too. The record's `writable` says nothing about the program: the front end sets it for every declared static, since one may hold a cell. Rattle has no
`static mut`, and a cell (`UnsafeCell`, the one type with `hides_niche`) is refused, so safe code cannot write such a static.
-/
import VspaModel.Backend.FromRattle
import VspaModel.Backend.Tables

namespace Vspa.Backend.FromRattle
open Vspa.Backend Vspa.Backend.Antt

/-- The elements of a constant: a list, or a chain of `next_constant`. -/
partial def constants (t : T) : M (List T) :=
  match t, t.name, t.args with
  | .list xs, _, _ => pure xs
  | _, "no_constants", [] => pure []
  | _, "next_constant", [x, r] => do return x :: (← constants r)
  | _, _, _ => throw s!"the constants {t} are outside the subset"

/-- The bytes of a word type that a table may have. -/
def tableWord (τ : T) : M Nat := do
  match ← ty τ with
  | .u32 | .i32 | .usize => pure 4
  | .u16 | .i16 => pure 2
  | _ => throw s!"a table of {τ} is outside the subset (u32, i32, usize, u16, i16)"

/-- Little-endian bytes. `c` has the terms with the structs around arrays taken away, `wrapped` says whether a type is one. -/
partial def constantBytes (c : Cx) (wrapped : T → Bool) (t : T) : M (List Nat) :=
  match t.name, t.args with
  | "scalar_constant", [τ, .num v] => do
    let n ← tableWord (c.resolve 8 τ)
    if v ≥ 256 ^ n then throw s!"the constant {v} does not fit {n} bytes"
    return (List.range n).map fun i => v / 256 ^ i % 256
  | "aggregate_constant", [τ, .num 0, xs] => do
    let xs ← constants xs
    if wrapped τ then
      let [x] := xs | throw s!"a struct around an array has one field, not {xs.length}"
      return ← constantBytes c wrapped x
    let arr := c.resolve 8 τ
    let ("array", [_, .num n]) := (arr.name, arr.args) | throw s!"a table with a {arr} is outside the subset"
    if xs.length != n then throw s!"{xs.length} elements for an array of {n}"
    return (← xs.mapM (constantBytes c wrapped)).flatten
  | "repeat_constant", [_, .num n, x] => do
    if n ≥ 2 ^ 16 then throw s!"a table of {n} elements is outside the subset"
    return (List.replicate n (← constantBytes c wrapped x)).flatten
  | _, _ => throw s!"the constant {t} is outside the subset: a table holds numbers"

/-- The alignment and the bytes of a static. -/
def staticBytes (types : List (Nat × T)) (t : T) : M (Nat × List Nat) := do
  let ("some", [r]) := (t.name, t.args) | throw "no static"
  let field := fun (k : String) => match r.field k with
    | some v => (pure v : M T)
    | none => throw s!"the static has no field {k}"
  let .list terms ← field "terms" | throw "terms"
  -- each struct that the type names has to be one around an array of words, and no cell
  for tm in terms do
    if let ("named_term", .num id :: args) := (tm.name, tm.args) then
      let some d := (types.lookup id).bind fun d => d.args.head? | throw s!"the type {id} of the static is not in the folder"
      if (d.field "hides_niche").map (·.name) != some "false" then throw s!"the static holds a cell, the type {id}: a table does not change"
      if !(args matches [.list []]) || (← arrayStruct types id).isNone then
        throw s!"the type {id} of the static is outside the subset: a struct in a table has one field, an array of words"
  let wraps ← terms.mapM fun tm => match tm.name, tm.args with
    | "named_term", [.num id, .list []] => arrayStruct types id
    | _, _ => pure none
  let raw : Cx := { names := [], tys := [], storage := [], types, terms }
  let wrapped := fun (τ : T) => match (raw.resolve 8 τ).name, (raw.resolve 8 τ).args with
    | "generic", [.num k] => ((wraps[k]?).join).isSome
    | _, _ => false
  let c := { raw with terms := (terms.zip wraps).map fun (tm, w) => match w with
    | some (τ, _) => .app "type_term" [τ]
    | none => tm }
  let τ := c.resolve 8 (← field "type")
  let bytes ← constantBytes c wrapped (← field "initial")
  -- the size that the type says
  let size ← match c.arrayOf τ, c.smallArrayOf τ with
    | some w, _ => pure (4 * w)
    | none, some (_, n) => pure (2 * n)
    | none, none => tableWord τ
  if bytes.length != size then throw s!"{bytes.length} bytes for the type {τ} of {size}"
  return ((wraps.filterMap id).foldl (fun a (_, b) => max a b) 4, bytes)

/-- The statics that a term points to, each once, in order. -/
def staticsIn (t : T) : List Nat :=
  ((allNodes t).filterMap fun n => match n.name, n.args with
    | "static_pointer", [.num id] => some id
    | _, _ => none).eraseDups

/-- `todo` and the functions that they call, directly or not. -/
partial def reach (impls : Impls) (mirs : List (Nat × T)) (todo : List Nat) (seen : List Nat := []) : List Nat :=
  match todo with
  | [] => seen
  | id :: r => if seen.contains id then reach impls mirs r seen else
    reach impls mirs (((mirs.lookup id).map (callees impls)).getD [] ++ r) (id :: seen)

end Vspa.Backend.FromRattle
