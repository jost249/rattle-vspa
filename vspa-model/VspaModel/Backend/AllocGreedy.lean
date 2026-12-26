/-
A simple allocator (docs/REGALLOC.md): the most used locals first, each in a free register, one that
saves a move if there is one. A tool: what it returns is checked by `Fn.homesOk`, so nothing here is trusted.
-/
import VspaModel.Backend.HomeFn
import VspaModel.Backend.Layout

namespace Vspa.Backend.Mir.AllocGreedy
open Vspa.Backend Vspa.Backend.Mir

/-- The locals a body writes, with weights: eightfold for every loop around the write. -/
partial def written (w : Nat) : List Stmt → List (Nat × Nat)
  | [] => []
  | s :: r => (match s with
    | .assign l _ | .call l _ _ => [(l, w)]
    | .cond _ a b => written w a ++ written w b
    | .block b => written w b
    | .loop b => written (8 * w) b
    | _ => []) ++ written w r

/-- The locals with a write that somebody reads. -/
partial def liveWrites (d : LSet) (ex : List LSet) (out : LSet) : List Stmt → LSet
  | [] => 0
  | s :: r =>
    let o := Stmt.liveL d ex out r
    liveWrites d ex out r ||| match s with
    | .assign l _ => o &&& LSet.one l
    | .call l f _ => if f.writes then LSet.one l else 0
    | .cond _ a b => liveWrites d ex o a ||| liveWrites d ex o b
    | .block b => liveWrites d (o :: ex) o b
    | .loop b => let H := loopHead fun H => Stmt.liveL d (H :: ex) H b; liveWrites d (H :: ex) H b
    | _ => 0

/-- The locals of `all` no value of which is read, to a fixed point. -/
partial def deadSet (f : Fn) (all d : LSet) : LSet :=
  let d' := all.del (liveWrites d [] 0 f.body ||| Stmt.liveL d [] 0 f.body)
  if d' == d then d else deadSet f all d'

/-- The locals that are only a comparison's word for the `cond` right behind it. -/
partial def pairs (d : LSet) (ex : List LSet) (out : LSet) : List Stmt → LSet × LSet
  | [] => (0, 0)
  | s :: r =>
    let o := Stmt.liveL d ex out r
    let here : LSet × LSet := match s, r with
      | .assign l rv, .cond (.loc i) a b :: r' =>
        let o' := Stmt.liveL d ex out r'
        if l == i && rv.compares && !(Stmt.liveL d ex o' a ||| Stmt.liveL d ex o' b).has l then (LSet.one l, 0) else (0, LSet.one l)
      | .assign l _, _ | .call l _ _, _ => (0, LSet.one l)
      | .cond _ a b, _ => let x := pairs d ex o a; let y := pairs d ex o b; (x.1 ||| y.1, x.2 ||| y.2)
      | .block b, _ => pairs d (o :: ex) o b
      | .loop b, _ => let H := loopHead fun H => Stmt.liveL d (H :: ex) H b; pairs d (H :: ex) H b
      | _, _ => (0, 0)
    let t := pairs d ex out r
    (here.1 ||| t.1, here.2 ||| t.2)

/-- What the body asks of the registers. -/
structure Wants where
  /-- `conf[l]`: the locals that are live where `l` is written. -/
  conf : Array LSet
  /-- Live across a call: not in `g0` to `g7`. -/
  kept : LSet := 0
  /-- `low[l] = i`: not in a register below `i` (an earlier argument is moved there). -/
  low : Array Nat
  /-- Registers and locals whose register saves a move. -/
  regs : List (Nat × Nat) := []
  pals : List (Nat × Nat) := []

partial def wants (d fs : LSet) (ex : List LSet) (out : LSet) : List Stmt → StateM Wants Unit
  | [] => pure ()
  | s :: r => do
    wants d fs ex out r
    let o := Stmt.liveL d ex out r
    let write := fun (l : Nat) (same : LSet) => modify fun w =>
      { w with conf := w.conf.modify l (· ||| (o.del (LSet.one l)).del same) }
    match s with
    | .assign l rv =>
      if !d.has l && !fs.has l then
        write l rv.source
        if let .use (.loc i) := rv then modify fun w => { w with pals := (l, i) :: (i, l) :: w.pals }
    | .store .. | .exit _ | .abort => pure ()
    | .ret v => if let .loc i := v then modify fun w => { w with regs := (i, 0) :: w.regs }
    | .call l f args =>
      if f.writes then
        write l 0
        modify fun w => { w with regs := (l, 0) :: w.regs }
      modify fun w => { w with kept := w.kept ||| (if f.writes then o.del (LSet.one l) else o) }
      let regArgs := match f with
        | .fn _ => args
        | .foreign g => intArgs g.kinds args
      for (a, i) in regArgs.zipIdx do
        if let .loc k := a then
          modify fun w => { w with low := w.low.modify k (max (min i 6)), regs := if i < 5 then (k, i) :: w.regs else w.regs }
    | .cond _ a b => wants d fs ex o a; wants d fs ex o b
    | .block b => wants d fs (o :: ex) o b
    | .loop b => let H := loopHead fun H => Stmt.liveL d (H :: ex) H b; wants d fs (H :: ex) H b

/-- The words no statement names, where the function takes an address: its stack arrays. -/
def arrayWords (f : Fn) : LSet :=
  if Stmt.takesAddrL f.body then
    (List.range f.locals).foldl (fun S l => if l < f.params || f.scalars.contains l then S else S ||| LSet.one l) 0
  else 0

/-- The allocation, and the locals left in the frame. -/
def greedy (f : Fn) : Alloc × List Nat := Id.run do
  let ws := written 1 f.body
  let all := (ws.map (·.1) ++ List.range f.params).foldl (fun S l => S ||| LSet.one l) 0
  let arrays := arrayWords f
  let dead := deadSet f all 0
  let ps := pairs dead [] 0 f.body
  let fused := ((ps.1.del ps.2).del dead).del (Stmt.liveL dead [] 0 f.body)
  let (_, w) := (wants dead fused [] 0 f.body).run
    { conf := Array.replicate f.locals 0, low := Array.replicate f.locals 0 }
  let named := (List.range f.locals).filter fun l => all.has l && !dead.has l && !fused.has l
  -- a local whose frame word is out of reach comes first
  let use := named.map fun l =>
    (ws.foldl (fun n (k, w) => if k == l then n + w else n) (if maxNear < l then 1000000 else 0), l)
  let np := min f.params 6
  let calls := Stmt.callsL f.body
  let mut regs : Array LSet := Array.replicate 12 0
  let mut left := []
  for (_, l) in use.mergeSort (fun a b => a.1 ≥ b.1) do
    let fits := fun (r : Nat) =>
      let S := regs[r]!
      r != 8 && (r != 7 || calls) && (8 ≤ r || !w.kept.has l) && w.low[l]! ≤ r && LSet.disj S w.conf[l]! &&
      (List.range f.locals).all (fun k => !S.has k || !(w.conf[k]!).has l) &&
      (f.params ≤ l || ((r ≤ l || np ≤ r) && LSet.disj S (2 ^ f.params - 1)))
    let pals := (w.pals.filter (·.1 == l)).filterMap fun (_, k) => (List.range 12).find? (regs[·]!.has k)
    let first := pals ++ (if l < 5 && l < f.params then [l] else []) ++ (w.regs.filter (·.1 == l)).map (·.2)
    match (first ++ [0, 1, 2, 3, 4, 7, 9, 10, 11]).find? fits with
    | some r => regs := regs.modify r (· ||| LSet.one l)
    | none => left := l :: left
  -- a kept register is saved in the frame word of a local that does not live there
  let words := (List.range (min f.locals (maxNear + 1))).filter fun l =>
    !arrays.has l && (dead.has l || regs.any (·.has l))
  let saves := ((List.range 4).filter fun j => regs[8 + j]! != 0).zip words
  return ({ regs := regs.toList, dead := dead ||| arrays, fused, saves, arrays }, left)

end Vspa.Backend.Mir.AllocGreedy
