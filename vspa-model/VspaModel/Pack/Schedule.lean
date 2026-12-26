/-
The op scheduler before the packer (docs/PACK.md). A tool: what it returns is checked by
`BlockCheck.ordOk` as part of the certificate, so nothing here is trusted.

The packer keeps the order of the ops, and never moves one behind a jump. So here the ops of a block
get an order in which others fill the wait for a load, a product or a compare, and up to two of them go into the
slots behind the jump: a list schedule, the op with the longest way to the block's end first. The block keeps
its length in ops, so no jump target changes; what is won is `nop`s, which the packer drops.
-/
import VspaModel.Pack.CertOf

namespace Vspa.Pack.Schedule
open Vspa Vspa.Backend Vspa.Pack.ScalarSound Vspa.Pack.ScalarSim Vspa.Pack.BlockEnd Vspa.Pack.BlockRun Vspa.Pack.BlockCheck Vspa.Pack.Reorder

/-- How long after `x` the op `y`, which comes later in the block, has to wait: for `x`'s results until they have landed,
after a read of what `y` writes only behind it. `none`: they may change places. -/
def wait (x y : Op) : Option Nat :=
  if free x y then none else
    let dy := Settled.dep y
    let wy := (wrs y).map (·.1)
    some <| (wrs x).foldl (fun m (r, L) => if dy.contains r || wy.contains r then max m L else m) 1

/-- How many bundles before the jump its operand has to have landed. `jmp gR` reads one op earlier than others
(Backend/Scalar.lean). -/
def early : Op → Nat | .jmpR _ | .setLoop _ => 1 | _ => 0

/-- What an op needs of a bundle: 0 the memory port, 1 the multiplier and divider, 2 the ALU, 3 a move. -/
def unit : Op → Nat
  | .mv _ _ | .mvi _ _ | .toA _ _ | .fromA _ _ | .mvA _ _ | .mvc _ _ _ | .mvci _ _ _ | .mvSym _ _ _ | .mvSymA _ _ _ | .mvLabel _ _
  | .fromSp _ | .toSp _ => 3
  | .alu o _ _ _ | .alui o _ _ _ | .aluT o _ _ => if o.latency > 0 then 1 else 2
  | .aluc .. | .aluci .. | .btst .. => 2
  | .ld _ _ _ | .ldh _ _ _ | .ldSp _ _ | .ldhs _ _ _ | .ldhSp _ _ | .ldhsSp _ _ | .st _ _ _ | .sth _ _ _ | .stSp _ _ | .stSpUp _ _
  | .sthSp _ _ | .stSpA _ _ | .ldPost _ _ _ | .ldhPost _ _ _ | .ldhsPost _ _ _ | .stPost _ _ _ | .sthPost _ _ _
  | .ldx _ _ _ | .ldx2 _ _ _ | .ldhx _ _ _ | .ldhsx _ _ _ | .sthx _ _ _ | .stx2 _ _ _ => 0
  | _ => 2

/-- The new order of one block, `[]` if none is found. `width`: ops per bundle the order is made for. -/
def block (width : Nat) (B : List Op) (tail : Tail) : List (Option Nat) := Id.run do
  let ctl : Option (Op × Op × Op) := match tail with | .ctl c d1 d2 => some (c, d1, d2) | _ => none
  let all := (match ctl with | some (_, d1, d2) => B ++ [d1, d2] | none => B).toArray
  let n := all.size
  let room := B.length
  let real := (List.range n).filter fun i => notNop all[i]!
  if real.isEmpty then return []
  let mut preds : Array (List (Nat × Nat)) := Array.replicate n []
  let mut succs : Array (List (Nat × Nat)) := Array.replicate n []
  for j in real do
    for i in real do
      if i < j then
        if let some w := wait all[i]! all[j]! then
          preds := preds.modify j ((i, w) :: ·)
          succs := succs.modify i ((j, w) :: ·)
  -- the jump reads `cr`
  let co := match tail with | .ctl c _ _ | .lp c => some c | _ => none
  let cr := match co with | some c => cRds c | none => []
  let cw := match co with | some c => early c | none => 0
  let forJump := fun i => (wrs all[i]!).foldl (fun m (r, L) => if cr.contains r then max m (L + cw) else m) 0
  -- the longest way to the end; a result the jump does not read may land in its slots
  let slots := match tail with | .lp _ => 1 | _ => if tail.data.isEmpty then 0 else 3
  let mut way : Array Nat := Array.replicate n 0
  for i in real.reverse do
    let lat := (wrs all[i]!).foldl (fun m (_, L) => max m L) 1
    let w := succs[i]!.foldl (fun m (j, w) => max m (way[j]! + w)) (max (forJump i + slots) lat)
    way := way.set! i w
  -- the slots: from the last op on, ops that nothing outside the slots waits for
  let mut d2 : Option Nat := none
  let mut d1 : Option Nat := none
  if ctl.isSome then
    let okFor := fun (maxL : Nat) (out : Option Nat) (i : Nat) =>
      forJump i == 0 && (wrs all[i]!).all (fun (_, L) => L ≤ maxL) && straight all[i]! &&
      succs[i]!.all (fun (j, w) => some j == out && w ≤ 1)
    -- those with the longest chain in front win most
    let mut deep : Array Nat := Array.replicate n 0
    for j in real do deep := deep.set! j (preds[j]!.foldl (fun m (i, w) => max m (deep[i]! + w)) 0)
    let best := fun (l : List Nat) => l.foldl (fun (b : Option Nat) i => match b with
      | some k => if deep[i]! ≥ deep[k]! then some i else b | none => some i) none
    d2 := best (real.filter (okFor 1 none))
    d1 := best (real.filter fun i => some i != d2 && okFor 2 d2 i)
  let body := real.filter fun i => some i != d1 && some i != d2
  -- the list schedule, for the order only
  let mut at_ : Array (Option Nat) := Array.replicate n none
  let mut seq : Array Nat := #[]
  let mut left := body
  let mut t := 0
  for _ in [0:8 * n + 8] do
    if left.isEmpty then break
    let mut used : List Nat := []
    for _ in [0:width] do
      -- within a bundle, an op may stand with one it overwrites an operand of
      let free := left.filter fun i => !used.contains (unit all[i]!) && preds[i]!.all fun (k, w) =>
        match at_[k]! with
        | some tk => tk + (if width > 1 && w == 1 && !((wrs all[k]!).any fun (r, _) => (Settled.dep all[i]!).contains r || (wrs all[i]!).any (·.1 == r))
            then 0 else w) ≤ t
        | none => false
      let pick := free.foldl (fun (b : Option Nat) i => match b with
        | some k => if way[i]! > way[k]! then some i else b | none => some i) none
      if let some i := pick then
        at_ := at_.set! i (some t); seq := seq.push i; left := left.filter (· != i)
        used := unit all[i]! :: used
    t := t + 1
  if !left.isEmpty then return []
  -- one op after the other, a `nop` where one has to wait
  let mut pos : Array (Option Nat) := Array.replicate n none
  let mut out : Array (Option Nat) := #[]
  for i in seq do
    let e := preds[i]!.foldl (fun m (k, w) => max m ((pos[k]!.getD 0) + w)) 0
    while out.size < e do out := out.push none
    pos := pos.set! i (some out.size)
    out := out.push (some i)
  -- up to the jump: its operands, and what the slots wait for
  let mut e := body.foldl (fun m i => max m ((pos[i]!.getD 0) + forJump i)) 0
  for (d, s) in [(d1, 1), (d2, 2)] do
    if let some j := d then
      e := preds[j]!.foldl (fun m (k, w) => match pos[k]! with | some p => max m (p + w - s) | none => m) e
  e := body.foldl (fun m i => max m ((pos[i]!.getD 0) + (wrs all[i]!).foldl (fun m (_, L) => max m L) 0 - slots)) e
  if max out.size e > room then return []
  while out.size < room do out := out.push none
  if ctl.isSome then out := (out.push d1).push d2
  -- places among the ops that are left
  let mut rest := List.range n
  let mut ks : Array (Option Nat) := #[]
  for o in out do
    match o with
    | none => ks := ks.push none
    | some i =>
      ks := ks.push (some (rest.takeWhile (· != i)).length)
      rest := rest.filter (· != i)
  return if ordOk B tail ks.toList then ks.toList else []

/-- The blocks of a program: where they start, how many ops stand before the jump. -/
def cut (ops : Array Op) : List (List Op × Tail) :=
  (CertOf.certOf ops (Array.range (ops.size + 1)) ops.size).foldl (fun (acc : List (List Op × Tail) × Nat) (m, t, _, _) =>
    let B := (ops.extract acc.2 (acc.2 + m)).toList
    let e := if t then tailLen [ops[acc.2 + m]!] else 0
    let tl := (mkTail (ops.extract (acc.2 + m) (acc.2 + m + e)).toList).getD .fall
    ((B, tl) :: acc.1, acc.2 + m + e)) ([], 0) |>.1.reverse

/-- The program with the ops of its blocks in the given orders. -/
def apply (ops : List Op) (os : Orders) : List Op :=
  ((cut ops.toArray).zip (os ++ List.replicate ops.length [])).flatMap fun ((B, tl), ks) =>
    (moved B tl ks).1 ++ (moved B tl ks).2.ops

/-- The new order of every block. -/
def orders (width : Nat) (ops : List Op) : Orders := (cut ops.toArray).map fun (B, tl) => block width B tl

end Vspa.Pack.Schedule
