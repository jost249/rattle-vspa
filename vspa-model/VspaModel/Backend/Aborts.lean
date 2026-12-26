/-
Calls that only abort (docs/BACKEND.md, UNPROVED, tested).

At `vspa2` Rattle's panics are a plain `abort`, without a message, but their callers still pass one:
a pointer to a static text, a `u8` that names the failed operator. The backend compiles neither. This
pass rewrites a program's MIR before `FromRattle`:
- a call of a function that does nothing but abort (`abortsOnly`, through other such functions
  too) becomes `abort`, and that function is not compiled;
- the end of a body that aborts in any case, without an effect before, is just `abort`;
- what follows a statement that never ends normally is dropped;
- a value that only such a call would have taken is not computed, where computing it can have no
  effect (`quiet`). Any other computation stays, and is compiled or refused as before;
- a parameter that only goes to such calls is passed as zeros.

A program without such a function is left as it is.
-/
import VspaModel.Backend.FromRattle

namespace Vspa.Backend.FromRattle

open Antt

/-- What the pass knows of the program. -/
structure AbortInfo where
  /-- The functions that do nothing but abort. -/
  aborting : List Nat := []
  /-- For other functions, the parameters whose values only go to aborting calls. -/
  unused : List (Nat × List Nat) := []

/-- A function's record, its body and its number of parameters. -/
def bodyOf (t : T) : Option (T × Nat) :=
  let r := match t.name, t.args with
    | "some", [r] => r
    | _, _ => t
  match r.field "body", r.field "parameters" with
  | some b, some (.list ps) => some (b, ps.length)
  | _, _ => none

def withBody (t b : T) : T :=
  let set := fun (r : T) => match r with
    | .record fs => T.record (fs.map fun (k, v) => (k, if k == "body" then b else v))
    | r => r
  match t with
  | .app h [r] => .app h [set r]
  | t => set t

/-- The function that `f` names, also one with generic arguments. -/
def calleeId (impls : Impls) (terms : List T) (f : T) : Option Nat :=
  match f.name, f.args with
  | "function", [.num id, _] => some id
  | _, _ => methodCallee impls terms f

def termsOf (t : T) : List T :=
  let r := match t.name, t.args with
    | "some", [r] => r
    | _, _ => t
  match r.field "generics" with
  | some g => match g.field "terms", g.field "parameter_count" with
    | some (.list xs), some (.num pc) => genericIndex pc xs
    | _, _ => []
  | none => []

/-- The locals that `t` reads. -/
def localsIn (t : T) : List Nat := (allNodes t).filterMap localOf

/-- The local whose memory or target a place lies in. -/
partial def baseOf (p : T) : Option Nat := match derefOf p, p.args with
  | some (l, _), _ => some l
  | none, inner :: _ => if p.name == "deref" then none else baseOf inner
  | none, [] => none

/-- Whether place `p` is, by its form, one of the `with_storage` memories `slots` or a field in one:
`*s` or `(*s).f…` for the slot's own pointer `s`, not a pointer that was loaded or computed, nor an
element at an index. -/
def ownPlace (slots : List Nat) (p : T) : Bool :=
  (baseOf p).any slots.contains &&
    !(allNodes p).any fun n => ["element_of", "further", "unaligned"].contains n.name

/-- The `with_storage` memories of a body whose pointers are never assigned. -/
def slotsOf (b : T) : List Nat := (allNodes b).filterMap fun n => match n.name, n.args with
  | "with_storage", [.num p, _, _] => if assignCount p b == 0 then some p else none
  | _, _ => none

/-- Whether computing `rv` can do nothing but give a value: no panic, no call. Operators that
the backend checks (`strict`), indexing and intrinsics are not. -/
def quiet (rv : T) : Bool :=
  ["operand", "const_value", "static_pointer", "address_of", "load", "construct", "extract",
    "variant_at", "variant_of", "truncating_cast", "bit_cast"].contains rv.name &&
  !(allNodes rv).any fun n => ["element_of", "further", "unaligned"].contains n.name

/-- Whether control can come to the end of a statement or a body, and the enclosing blocks and
loops it can `exit` to. -/
partial def flow (t : T) : Bool × List Nat :=
  let out := fun (xs : List Nat) => xs.filterMap fun d => if d == 0 then none else some (d - 1)
  let join := fun (a b : Bool × List Nat) => (a.1 || b.1, a.2 ++ b.2)
  match t.name, t.args with
  | "seq", [s, rest] =>
    let a := flow s
    if a.1 then let b := flow rest; (b.1, a.2 ++ b.2) else a
  | "abort", _ | "unreachable", _ | "return", _ => (false, [])
  | "exit", [.num d] => (false, [d])
  | "cond", [_, a, b] => join (flow a) (flow b)
  | "switch", [_, arms] => flow arms
  | "otherwise", [b] => flow b
  | "arm", [_, b, rest] => join (flow b) (flow rest)
  | "with_storage", [_, _, b] => flow b
  | "block", [b] => let r := flow b; (r.1 || r.2.contains 0, out r.2)
  | "loop", [b] => (false, out (flow b).2)
  | _, _ => (true, [])

/-- Where a body can go when it is run from its start (as `flow`), if it has no effect on the
way, else `none`. A loop is one (it may never end), and so is a call, but of an aborting function,
and a store, but to the function's own `with_storage` memory (`ownPlace`), which nobody can read
after an abort. The panic of a checked operator or index is an abort too. -/
partial def quietFlow (isAbort : T → Bool) (slots : List Nat) (t : T) : Option (Bool × List Nat) :=
  let go := quietFlow isAbort slots
  let join := fun (a b : Bool × List Nat) => (a.1 || b.1, a.2 ++ b.2)
  match t.name, t.args with
  | "skip", [] | "label", [_] => some (true, [])
  | "seq", [s, rest] => do
    let a ← go s
    if a.1 then let b ← go rest; some (b.1, a.2 ++ b.2) else some a
  | "assign", [_, rv] =>
    if ["binary", "unary", "cast", "load", "address_of"].contains rv.name || quiet rv then
      some (true, []) else none
  | "store", [p, _] =>
    if ownPlace slots p then some (true, []) else none
  | "with_storage", [_, _, b] => go b
  | "abort", [_] | "unreachable", [] => some (false, [])
  | "exit", [.num d] => some (false, [d])
  | "call", [_, f, _] => if isAbort f then some (false, []) else none
  | "cond", [_, a, b] => do some (join (← go a) (← go b))
  | "switch", [_, arms] => go arms
  | "otherwise", [b] => go b
  | "arm", [_, b, rest] => do some (join (← go b) (← go rest))
  | "block", [b] => do
    let r ← go b
    some (r.1 || r.2.contains 0, r.2.filterMap fun d => if d == 0 then none else some (d - 1))
  | "loop", _ => none
  -- any other statement (`return`, `bulk`, `vector`, `with_witness`, …)
  | _, _ => none

/-- Whether a body aborts whatever its arguments are, with no effect before. -/
def abortsOnly (isAbort : T → Bool) (b : T) : Bool := match quietFlow isAbort (slotsOf b) b with
  | some (false, []) => true
  | _ => false

/-- `a`, then `b` (two bodies). -/
partial def appendBody (a b : T) : T := match a with
  | .app h [s, rest] => if a.name == "seq" then .app h [s, appendBody rest b] else b
  | _ => b

/-- Aborting calls become `abort`, and so does the end of a body that aborts in any case without
an effect before (`quietFlow`, `slots` the function's `with_storage` memories): with it go the
computations of the call's arguments, whose own panics come to the same. What follows a statement
that never ends normally goes. -/
partial def cutAborts (isAbort : T → Bool) (slots : List Nat) : T → T
  | .app h as =>
    let t := T.app h as
    let abort := T.app "M.abort" [.app "M.user_abort" []]
    match t.name, as with
    | "call", [_, f, _] => if isAbort f then abort else t
    | "seq", [s, rest] =>
      let aborts := (allNodes t).any fun n => match n.name, n.args with
        | "abort", _ => true
        | "call", [_, f, _] => isAbort f
        | _, _ => false
      if aborts && quietFlow isAbort slots t matches some (false, []) then
        .app h [abort, .app "M.skip" []]
      else
        let s := cutAborts isAbort slots s
        .app h [s, if (flow s).1 then cutAborts isAbort slots rest else .app "M.skip" []]
    | _, _ => .app h (as.map (cutAborts isAbort slots))
  | t => t

/-- What the locals `dead` are, for `liveReads` and `dropDead`. -/
structure Dead where
  dead : List Nat
  slots : List Nat
  /-- The parameters of a callee that it does not use. -/
  unusedOf : T → List Nat

/-- Whether `s` only computes a dead value. -/
def Dead.drops (d : Dead) (s : T) : Bool := match s.name, s.args with
  | "assign", [.num l, rv] => d.dead.contains l && quiet rv
  | "store", [p, _] => ownPlace (d.slots.filter d.dead.contains) p
  | _, _ => false

/-- The locals read by what stays when the dead ones go. -/
partial def Dead.liveReads (d : Dead) (t : T) : List Nat :=
  if d.drops t then [] else match t with
  | .app _ as => match t.name, as with
    | "copy", [.num l] | "move", [.num l] => [l]
    | "call", [_, f, .list xs] =>
      d.liveReads f ++ xs.zipIdx.flatMap fun (x, i) =>
        if (d.unusedOf f).contains i && (localOf x).isSome then [] else d.liveReads x
    | _, _ => as.flatMap d.liveReads
  | .record fs => fs.flatMap fun (_, v) => d.liveReads v
  | .list xs => xs.flatMap d.liveReads
  | _ => []

/-- The body without the dead locals. `unread l` stands for an argument of `l`'s type. -/
partial def Dead.drop (d : Dead) (t : T) : T := match t with
  | .app h as => match t.name, as with
    | "seq", [s, rest] =>
      if d.drops s then d.drop rest else match s.name, s.args with
      | "with_storage", [.num p, _, b] =>
        if d.dead.contains p && d.slots.contains p then appendBody (d.drop b) (d.drop rest)
        else .app h [d.drop s, d.drop rest]
      | _, _ => .app h [d.drop s, d.drop rest]
    | "call", [l, f, .list xs] =>
      .app h [l, f, .list (xs.zipIdx.map fun (x, i) => match localOf x with
        | some l => if (d.unusedOf f).contains i && d.dead.contains l then .app "M.unread" [.num l] else x
        | none => x)]
    | _, _ => .app h (as.map d.drop)
  | t => t

/-- One function rewritten, and its parameters that only go to aborting calls. -/
def dropAborts (impls : Impls) (info : AbortInfo) (t : T) : T × List Nat := Id.run do
  let some (b, params) := bodyOf t | return (t, [])
  let terms := termsOf t
  let isAbort := fun (f : T) => (calleeId impls terms f).any info.aborting.contains
  let unusedOf := fun (f : T) => ((calleeId impls terms f).bind (List.lookup · info.unused)).getD []
  -- the values that only aborting calls might take: their arguments, and what those come from
  let seeds := (allNodes b).flatMap fun n => match n.name, n.args with
    | "call", [_, f, .list xs] =>
      if isAbort f then xs.filterMap localOf
      else xs.zipIdx.filterMap fun (x, i) => if (unusedOf f).contains i then localOf x else none
    | _, _ => []
  let isCall := (allNodes b).any fun n => match n.name, n.args with
    | "call", [_, f, _] => isAbort f
    | _, _ => false
  if seeds.isEmpty && !isCall then return (t, [])
  let ns := allNodes b
  let slots := slotsOf b
  let b := cutAborts isAbort slots b
  let mut dead := seeds.eraseDups
  let mut grown := true
  while grown do
    let more := (ns.flatMap fun n => match n.name, n.args with
      | "assign", [.num l, rv] => if dead.contains l then localsIn rv else []
      | "store", [p, v] => if (baseOf p).any dead.contains then localsIn v else []
      | _, _ => []).eraseDups.filter (!dead.contains ·)
    dead := dead ++ more
    grown := !more.isEmpty
  let mut shrunk := true
  while shrunk do
    let live := (Dead.mk dead slots unusedOf).liveReads b
    let keep := dead.filter (!live.contains ·)
    shrunk := keep.length < dead.length
    dead := keep
  return (withBody t ((Dead.mk dead slots unusedOf).drop b), dead.filter (· < params))

/-- The whole program: its functions by id, rewritten, without those that no root needs any
more. Without an aborting function, unchanged. -/
def cutAbortingCalls (impls : Impls) (roots : List Nat) (fns : List (Nat × T)) : List (Nat × T) :=
  Id.run do
  let mut info : AbortInfo := {}
  let mut changed := true
  while changed do
    let more := fns.filterMap fun (id, t) =>
      if info.aborting.contains id then none else
      let terms := termsOf t
      let isAbort := fun (f : T) => (calleeId impls terms f).any info.aborting.contains
      match bodyOf t with
      | some (b, _) => if abortsOnly isAbort b then some id else none
      | none => none
    info := { info with aborting := info.aborting ++ more }
    changed := !more.isEmpty
  if info.aborting.isEmpty then return fns
  let mut out := fns
  changed := true
  while changed do
    let rs := fns.map fun (id, t) => (id, dropAborts impls info t)
    out := rs.map fun (id, t, _) => (id, t)
    let unused := rs.filterMap fun (id, _, ps) => if ps.isEmpty then none else some (id, ps)
    changed := unused != info.unused
    info := { info with unused }
  let mut seen : List Nat := []
  let mut todo := roots
  while !todo.isEmpty do
    let id :: rest := todo | break
    todo := rest
    if seen.contains id then continue
    seen := seen ++ [id]
    if let some t := out.lookup id then todo := callees impls t ++ todo
  return out.filter (seen.contains ·.1)

end Vspa.Backend.FromRattle
