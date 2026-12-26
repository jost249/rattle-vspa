/-
Which loops `Program.roundsBy` changes (docs/BACKEND.md): those that the packer makes shorter by it, in the whole program. A tool; nothing here is trusted.
-/
import VspaModel.Pack.MakePrg
import VspaModel.Pack.PackOps

namespace Vspa.Pack.ProgPacked
open Vspa Vspa.Backend Vspa.Backend.Mir

/-- The rounds of a packed text: the bundles from each `loop_begin` to its `loop_end`. -/
def roundsOfText (text : String) : List Nat :=
  let has := fun (l t : String) => (l.splitOn t).length > 1
  let (_, ns) := (text.splitOn "\n").foldl (fun ((n, ns) : Nat × List Nat) l =>
    if !has l ";" then (n, ns) else
    let n := if has l "loop_begin" then 1 else if n = 0 then 0 else n + 1
    if n != 0 && has l "loop_end" then (0, n :: ns) else (n, ns)) (0, [])
  ns.reverse

/-- The hardware loops of `ops`, each as a program of its own: the packer takes the blocks of a `quiet` program one by one, so a round is as long there as in the whole. `none`: one has a way out. -/
def loopBodies (ops : List Op) : Option (List (List Op)) :=
  let A := ops.toArray
  (ops.zipIdx.filterMap fun | (.loopEnd t, i) => some (t, i) | _ => none).mapM fun (t, i) =>
    ((A.extract t (i + 1)).toList.mapM fun op => (PackedRun.retarget (fun k => if t ≤ k && k ≤ i then some (k - t) else none) op).toOption).map (· ++ [.nop])

/-- The bundles of a round of each hardware loop of `f`, in the order of the packed text: `P` compiled for `f` as entry, with the passes that come later. Only the loops are packed, if nothing is in flight
between the blocks. -/
def roundLengths (P : Program) (f : String) : Option (List Nat) :=
  let prog := Program.enters (Program.condOps (Program.signs (Program.near P.con))).bits
  let ops := (makePrg prog f [] 0x1000#32 true (hw := true)).opsF 0x1000#32
  let pack := fun (ops : List Op) => (PackOps.packOps f ops).toOption.map (roundsOfText ·.text)
  match if PackOps.quiet ops then loopBodies ops else none with
  | some bs => (bs.mapM pack).map List.flatten
  | none => pack ops

/-- The loops whose rounds get shorter in the whole program. If the old loop stays as the other side of a test of two pointers, the code grows by a second loop: then the round has to get 15 % shorter.
`all`: every loop whose round gets shorter. -/
def pickRounds (all : Bool := false) (P : Program) : List RoundAt := P.flatMap fun f =>
  let cands := Stmt.roundsOfL f.locals [] 0 f.body
  if cands.isEmpty then [] else
  -- the function and what it calls: the passes need not go through the rest again for every way
  let P := live P f.name
  match roundLengths P f.name with
  | none => []
  | some old =>
    let good : List (RoundAt × Nat) := cands.filterMap fun (i, p, w, _, _) => do
      let new ← roundLengths (P.roundsBy [(f.name, i, p, w)]) f.name
      -- the new loop stands where the old one was, in front of it if both are there
      let (a, b) ← (old.zip new).find? fun (a, b) => a != b
      let least := if new.length > old.length then 15 else 0
      if b < a && (all || Nat.ble (least * a) (100 * (a - b))) then some ((f.name, i, p, w), b) else none
    -- for each loop the way with the shortest round, the first of those that are alike
    good.foldl (init := []) (fun got ((n, i, p, w), b) =>
      match got.find? fun ((_, i', p', _), _) => i' == i && p' == p with
      | some old => if b < old.2 then got.map fun g => if g.1 == old.1 then ((n, i, p, w), b) else g else got
      | none => got ++ [((n, i, p, w), b)]) |>.map (·.1)

/-- What `roundsFor` gets: `RATTLE_ROUNDS`, or `all` with `RATTLE_OPT=3`, the level for speed at the price of bytes. -/
def roundsHow : IO (Option String) := do
  let how ← IO.getEnv "RATTLE_ROUNDS"
  let fast := (← IO.getEnv "RATTLE_OPT") == some "3"
  return how.orElse fun _ => if fast then some "all" else none

/-- `0`: none, `all`: wherever a round gets shorter. -/
def roundsFor (how : Option String) : Program → List RoundAt :=
  if how == some "0" then fun _ => [] else pickRounds (how == some "all")

end Vspa.Pack.ProgPacked
