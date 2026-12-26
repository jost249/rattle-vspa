/-
Running packed backend code on the Lean machine, bundle by bundle (docs/PACK.md).

The proofs of Pack/ScalarSim.lean assume a bundle step (`ScalarSim.stepB`). This file runs whole
programs with it, so that the assumption is checked against the ISS like the rest of the model:
`vspa-isel-test --pack` reads each case back from the packed `cases.sx` (`packedBundles`), runs
it with `runBun` / `runKB` (the bundle versions of `Backend.run` / `runK`), requires the same
results as the unpacked op-by-op run, and writes the packed run's results into `cases.json`,
which `tests/backend/diff.py` compares with the ISS running the packed code.
-/
import VspaModel.Backend.KernelRun
import VspaModel.Backend.Emit
import VspaModel.Pack.ScalarSim

namespace Vspa.Pack.PackedRun
open Vspa.Backend Vspa.Pack.ScalarSim

/-- Code in bundles with jumps (targets are bundle indices): like `Backend.run`, one bundle per
step, with `stepB`. -/
def runBun (prog : Array (List Op)) : Nat → Backend.St → Backend.St
  | 0, s => s
  | fuel + 1, s =>
    if s.trap then s else
    match prog[s.pc]? with
    | none => s
    | some b =>
      let pend := s.jump
      let t := stepB { s with jump := none } b
      let t := match pend with
        | some j => { t with jump := some j }
        | none => t
      runBun prog fuel (advance t)

/-- `runK` in bundles: a call of a known kernel takes the kernel's effect. -/
def runKB (prog : Array (List Op)) (fuel : Nat) : Nat → Backend.St → Backend.St
  | 0, s => runBun prog fuel s
  | n + 1, s =>
    let t := runBun prog fuel s
    if t.trap then
      match prog[t.pc - 1]? with
      | some [.jsrExt name] =>
        match knownKernels.lookup name with
        | some eff =>
          let u := runOps [.nop, .nop] { t with trap := false, jump := none }
          if t.rs.length < 16 then runKB prog fuel n { eff u with pc := t.pc + 2 } else t
        | none => t
      | _ => t
    else t

def retarget (lab : Nat → Option Nat) : Op → Except String Op
  | .jmp t => (lab t).map .jmp |>.elim (.error s!"no label {t}") .ok
  | .jmpc c t => (lab t).map (.jmpc c) |>.elim (.error s!"no label {t}") .ok
  | .jsr t => (lab t).map .jsr |>.elim (.error s!"no label {t}") .ok
  | .loopEnd t => (lab t).map .loopEnd |>.elim (.error s!"no label {t}") .ok
  | .mvLabel d t => (lab t).map (.mvLabel d) |>.elim (.error s!"no label {t}") .ok
  | op => .ok op

/-- A `set.loop` without the size, which only the text knows. -/
def noSize (tx : String) : String := if tx.startsWith "set.loop " then ((tx.splitOn ",").headD tx) else tx

/-- The bundles of routine `_nm` in the packed source: every bundle line's ops other than `nop`
matched, in order, against `ops` (whose `nop`s are skipped: they only hold time), labels `L_nm_t` mapped to
bundle indices, targets rewritten. Lines after the last op of `ops` (the routine's own `rts`) are
not part of it. -/
def packedBundles (packed : String) (nm : String) (ops : List Op) : Except String (Array (List Op)) := do
  let lines := (packed.splitOn "\n").map (·.trimAscii.toString)
  let body := (lines.dropWhile (· != s!"_{nm}:")).drop 1 |>.takeWhile (fun l => !l.startsWith ".global")
  let label := fun (t : Nat) => s!"L_{nm}_{t}"
  let orig := ops.toArray
  let mut i := 0
  let mut bundles : Array (List (Nat × Op)) := #[]
  let mut labs : List (Nat × Nat) := []
  for l in body do
    if l.isEmpty || l.startsWith "//" then continue
    -- past the last op that is not a `nop`: the routine's own return begins
    let rest := (List.range (orig.size - i)).all fun k => orig[i + k]! == .nop
    if rest && !(l.startsWith s!"L_{nm}_" && l.endsWith ":") &&
        ((l.splitOn ";").map (·.trimAscii.toString)).any (fun t => t != "" && t != "nop") then break
    if l.startsWith s!"L_{nm}_" && l.endsWith ":" then
      let t := ((l.dropEnd 1).toString.drop (s!"L_{nm}_".length)).toString.toNat!
      labs := (t, bundles.size) :: labs
      continue
    let texts := (l.splitOn ";").map (noSize ·.trimAscii.toString) |>.filter (· != "")
    let mut b : List (Nat × Op) := []
    for tx in texts do
      -- a `nop` is an empty slot: the packer moves ops past them, so they match no original op
      -- the mark of a loop's first bundle: the check of the decoded text looks at it
      if tx == "loop_begin" then continue
      if tx == "nop" then b := b ++ [(0, Op.nop)]; continue
      let mut found := false
      while !found && i < orig.size do
        let op := orig[i]!
        if op.text label == tx then
          b := b ++ [(i, op)]; found := true
        else if op == .nop then pure ()
        else throw s!"{nm}: packed `{tx}` where `{op.text label}` was expected"
        i := i + 1
      if !found then throw s!"{nm}: packed `{tx}` after the last op"
    bundles := bundles.push b
  for k in [i:orig.size] do
    if orig[k]! != .nop then throw s!"{nm}: op {k} `{orig[k]!.text label}` missing in the packed code"
  let lab := fun t => labs.lookup t
  bundles.mapM fun b => b.mapM fun (_, op) => retarget lab op

/-- The bundle of every op of `ops` in the packed code (`p` of Pack/ScalarSim.lean): a matched op
its bundle's index, a `nop` the packer dropped the index of the next matched op's bundle, or of the next label's. -/
def packedPositions (packed : String) (nm : String) (ops : List Op) : Except String (List Nat) := do
  let lines := (packed.splitOn "\n").map (·.trimAscii.toString)
  let body := (lines.dropWhile (· != s!"_{nm}:")).drop 1 |>.takeWhile (fun l => !l.startsWith ".global")
  let label := fun (t : Nat) => s!"L_{nm}_{t}"
  let orig := ops.toArray
  let mut i := 0
  let mut k := 0
  let mut pos : Array Nat := #[]
  for l in body do
    if l.isEmpty || l.startsWith "//" then continue
    if l.startsWith s!"L_{nm}_" && l.endsWith ":" then
      -- a block starts here, also where it starts with a `nop`
      let t := ((l.dropEnd 1).toString.drop (s!"L_{nm}_".length)).toString.toNat!
      while i < orig.size && i ≤ t && orig[i]! == .nop do pos := pos.push k; i := i + 1
      continue
    let texts := (l.splitOn ";").map (noSize ·.trimAscii.toString) |>.filter (· != "")
    let rest := (List.range (orig.size - i)).all fun j => orig[i + j]! == .nop
    if rest && texts.any (· != "nop") then break
    for tx in texts do
      if tx == "nop" || tx == "loop_begin" then continue
      let mut found := false
      while !found && i < orig.size do
        let op := orig[i]!
        if op.text label == tx then found := true
        else if op != .nop then throw s!"{nm}: packed `{tx}` where `{op.text label}` was expected"
        pos := pos.push k
        i := i + 1
      if !found then throw s!"{nm}: packed `{tx}` after the last op"
    k := k + 1
  -- dropped `nop`s at the end: after the last bundle
  while i < orig.size do pos := pos.push k; i := i + 1
  return pos.toList

/-- The calls of a packed source that are not alone: each `jsr` must be the only op of its bundle, and
its two delay slots must be empty. The run over a kernel's effect (`runKB`, `BlockRun.hopP`) takes
that as given: it runs two empty bundles after a call without looking at the program. A label in a
slot counts as a violation. -/
def callSlots (packed : String) : List String :=
  let bundles := ((packed.splitOn "\n").zipIdx 1).filterMap fun (l, n) =>
    let ops := ((((l.splitOn "//").headD "").splitOn ";").map (·.trimAscii.toString)).filter (· != "")
    if ops.isEmpty || ops.all (·.startsWith ".") then none else some (n, ops)
  let rec go : List (Nat × List String) → List String
    | [] => []
    | (n, ops) :: r =>
      if ops.any (·.startsWith "jsr") && !(ops.length == 1 && (r.take 2).map (·.2) == [["nop"], ["nop"]])
      then s!"line {n}: `{"; ".intercalate ops}` is not alone with two empty delay slots" :: go r
      else go r
  go bundles

end Vspa.Pack.PackedRun
