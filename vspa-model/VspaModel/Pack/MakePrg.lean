/-
The `Prg` (Pack/ProgPacked.lean) of a driver program: every function's place and stack need, and with
`homes` its allocation. A tool: `Prg.ok` checks what it returns, so nothing here is trusted.
-/
import VspaModel.Pack.ProgPacked
import VspaModel.Backend.Allocate
import VspaModel.Backend.Order
import VspaModel.Backend.Walk
import VspaModel.Backend.Enter
import VspaModel.Backend.CondOps
import VspaModel.Backend.Rounds
import VspaModel.Backend.Bits
import VspaModel.Backend.Near

namespace Vspa.Pack.ProgPacked
open Vspa Vspa.Backend Vspa.Backend.Mir

/-- Numbers for `Program.orderBy`: for a function without an allocation because a local that stays in its frame is out of reach
(`maxNear`), such locals change places with near ones that need no word. A guess, tried again a few times, as other numbers can
give another allocation. -/
def orders (alloc : Fn → Option Alloc) (prog : Program) : List (String × List Nat × List Nat) := prog.filterMap fun f => Id.run do
  if (alloc f).isSome then return none
  let names := f.scalars
  let mut place : Array Nat := Array.range f.locals
  let mut framed : List Nat := []
  for _ in List.range 8 do
    let g := f.orderAs names (names.map fun l => place.getD l l)
    if (alloc g).isSome then return some (f.name, names, names.map fun l => place.getD l l)
    let al := Allocate.color g ([0, 1, 2, 3, 4] ++ (if Stmt.callsL f.body then [7] else []) ++ [9, 10, 11])
    -- one that needed its word in an earlier try stays near, or the tries would undo each other
    framed := names.filter fun l => framed.contains l || al.home (place.getD l l) == .frame
    let far := framed.filter fun l => maxNear < place.getD l l
    -- the ones without a register first, then the most used: they get a register again, whatever their number
    let (regs, none_) := (names.filter fun l => !framed.contains l && place.getD l l ≤ maxNear).partition fun l =>
      match al.home (place.getD l l) with | .reg _ => true | _ => false
    let near := none_ ++ regs
    if far.isEmpty || near.length < far.length then return none
    for (a, b) in far.zip near do
      let (x, y) := (place.getD a a, place.getD b b)
      place := (place.setIfInBounds a y).setIfInBounds b x
  return none

mutual
/-- The counters of the loops that run in hardware. -/
def hwCounters (al : Alloc) : Stmt → List Nat
  | .loop b => (match hwOf al immFit b with | some (i, _, _, _) => [i] | none => []) ++ hwCountersL al b
  | .cond _ a b => hwCountersL al a ++ hwCountersL al b
  | .block b => hwCountersL al b
  | _ => []
def hwCountersL (al : Alloc) : List Stmt → List Nat
  | [] => []
  | s :: r => hwCounters al s ++ hwCountersL al r
end

/-- `al` with the counters free that nobody reads, where the check agrees and no loop goes back to software. -/
def freeCounters (al : Alloc) (f : Fn) : Alloc :=
  let is := hwCountersL al f.body
  is.eraseDups.foldl (fun al i =>
    let al' := { al with free := al.free ||| LSet.one i }
    if al'.ok f && (hwCountersL al' f.body).length == is.length then al' else al) al

/-- The passes for speed, behind `fill` and `simp`: tests without negation (Flip.lean), small branches computed on both sides (Ifs.lean), loops unrolled (Unroll.lean), addresses stepped along (Stride.lean), own names for the values of
the rounds (Names.lean), fields that follow each other through one address and words by their index (Walk.lean), the load of the next round in this one (Rounds.lean), constants in registers over inner loops (Const.lean), and the steps of the addresses right behind their accesses
(Near.lean). `L`: how much the loops may grow. `rounds`: the loops whose rounds overlap (`pickRounds` in RoundPick.lean). `tests/translation/ProgFile.lean` writes the same down as a theorem. -/
def speed (ifs unroll stride con near : Bool) (prog : Program) (L : Limits := {})
    (rounds : Program → List RoundAt := fun _ => []) : Program :=
  let prog := if ifs || unroll then prog.flips else prog
  let prog := if ifs then (prog.layBy prog.room).choose else prog
  let prog := if unroll then prog.unroll L else prog
  let round := fun (prog : Program) =>
    let prog := if stride && !prog.ptrs.isEmpty then prog.stride.simp else prog
    if unroll then prog.tidy else prog
  let prog := round prog
  -- once more: the names that the first round no longer needs give more addresses to step
  let prog := if unroll then (round prog).weave.walks.indexes else prog
  let loops := if unroll then rounds prog else []
  let prog := if loops.isEmpty then prog else prog.roundsBy loops
  let prog := if con then prog.con else prog
  let prog := if stride && near then prog.near else prog
  let prog := if unroll then prog.signs else prog
  let prog := if ifs then prog.condOps.bits else prog
  -- last: the passes before it put statements between a counter's start and its loop (Enter.lean)
  if unroll then prog.enters else prog

/-- `prog` is what `entry` needs (`live`). `alloc`: the allocator; a function it has none for keeps its locals in the frame.
`hw`: counted loops run in hardware (`Mir.hwOk`). `bare`: a leaf that can do without gets no stub, frame and stack check.
`park`: such a leaf may keep C's `g9` to `g11` in address registers.
`direct`: an entry that calls C routines only gets no stub and no stack check, if it can (`Prg.directOn`); the room is then a premise. -/
def makePrg (prog : Program) (entry : String) (kinds : List CArg) (lim : Word) (homes : Bool)
    (alloc : Fn → Option Alloc := Fn.allocate) (hw : Bool := false) (bare : Bool := true) (direct : Bool := false) (park : Bool := true) : Prg := Id.run do
  let prog := Program.lay prog
  let prog := if homes then prog.init else prog
  let prog := if homes then prog.orderBy (orders alloc prog) else prog
  let chk := checkedSet prog
  let p : Prg := {
    fns := prog, ent := prog.findIdx (·.name == entry), kinds, chk, at_ := []
    need := prog.map fun f => needOf prog chk (prog.length + 1) f.name
    frames := (prog.map fun f => f.frame.size + f.maxA).foldl max 0
    als := if homes then prog.filterMap fun f => (alloc f).map fun al =>
      -- the words of an array are no locals (`Fn.homesOk`)
      (f.name, freeCounters { al with dead := al.dead ||| al.arrays, hw := hw } f) else [] }
  let p := { p with arr := homes && p.fns.any (Stmt.takesAddrL ·.body) }
  -- lengths do not depend on placement
  let mut a := p.ovfAt + (ovfCode 0).length
  let mut at_ := []
  for f in prog do
    at_ := at_ ++ [a]
    a := a + (p.code lim 0 f).length
  let p := { p with at_ }
  -- a leaf that needs no stub, no frame and no check (Pack/BareLeaf.lean)
  let p := { p with bare := bare && (park || p.entryAl.saves.isEmpty) && { p with bare := true }.bareOn lim }
  return { p with direct := direct && !p.bare && { p with direct := true }.directOn lim }

end Vspa.Pack.ProgPacked
