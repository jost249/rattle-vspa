/-
Rounds that overlap (docs/BACKEND.md): every loop of a family runs as before, with 0 to 7 rounds and with the two pointers apart, next to each other and
over each other; loops that must stay as they are stay; and a changed `Round` is refused.

    lake env lean --run tests/full/Rounds.lean
-/
import VspaModel.Pack.FullText
import VspaModel.Pack.RoundPick
import VspaModel.Pack.PackedRun
import VspaModel.Backend.MirShow

/-- No kernels of a project. -/
local instance : Vspa.Backend.Own := Vspa.Backend.Own.none
open Vspa Vspa.Backend Vspa.Backend.Mir Vspa.Backend.Mir.Overlap Vspa.Pack Vspa.Pack.CertOf Vspa.Pack.BlockCheck Vspa.Pack.FullRun Vspa.Pack.ProgPacked

def L (n : Nat) : Operand := .loc n
def K (n : Int) : Operand := .const (BitVec.ofInt 32 n)
def add (l : Nat) (a b : Operand) : Stmt := .assign l (.binary .add a b)

/-- `f(n, r, w)`: 3 the counter, 4 its test, 5 the word, 6 to 9 values, 10 another test, 11 a second word, 12 its pointer (`ps`: where it starts from `r`), the rest free. -/
def loopOf (N : Operand) (w : Width) (body : List Stmt) : Stmt :=
  .loop ([.assign 4 (.binary .isBelow (L 3) N), .cond (L 4) [] [.exit 1], .assign 5 (.load w (L 1))] ++ body)
def progOf (N : Operand) (w : Width) (body : List Stmt) (ret : List Stmt) (ps : Int := 0) : Program :=
  [{ name := "f", params := 3, locals := 24, body := [.assign 11 (.use (K 0)), add 12 (L 1) (K ps), .assign 3 (.use (K 0)), .assign 9 (.use (K 7)), .assign 6 (.use (K 0)), .assign 7 (.use (K 0)), .assign 8 (.use (K 0)),
    .assign 5 (.use (K 5)), .block [loopOf N w body]] ++ ret }]

/-- Multiply, round, limit. -/
def gain (w : Width) (s : Nat) : List Stmt :=
  [.assign 6 (.binary .multiply (L 5) (K 23170)), add 7 (L 6) (K 16384), .assign 7 (.binary .shiftRightSigned (L 7) (K 15)), .assign 10 (.binary .isLess (K 32767) (L 7)),
    .cond (L 10) [.assign 8 (.use (K 32767))] [.assign 8 (.use (L 7))], .store w (L s) (L 8)]
/-- `x` is read up to the store, and the sum of the words leaves the loop. -/
def copy (w : Width) (s : Nat) : List Stmt :=
  [.assign 6 (.binary .shiftRight (L 5) (K 16)), .assign 10 (.binary .isEqual (L 6) (K 5)), .cond (L 10) [.assign 5 (.binary .xor (L 5) (K 255))] [], add 9 (L 9) (L 5), .store w (L s) (L 5)]
/-- Two words of a round, the second through a pointer of its own: a sum that takes one in and lets the other go. -/
def window (w : Width) (s : Nat) : List Stmt :=
  [add 9 (L 9) (L 5), .assign 11 (.load w (L 12)), .assign 9 (.binary .subtract (L 9) (L 11)), .assign 6 (.binary .shiftRight (L 9) (K 3)), .store w (L s) (L 6)]
/-- Two words of a round and nothing written: their products in a sum. -/
def dot (w : Width) : List Stmt := [.assign 11 (.load w (L 12)), .assign 6 (.binary .multiply (L 5) (L 11)), add 9 (L 9) (L 6)]
/-- The sum of two words to a third place. -/
def plus (w : Width) : List Stmt := [.assign 11 (.load w (L 12)), add 6 (L 5) (L 11), .store w (L 2) (L 6)]
def steps (ps : List (Nat × Int)) : List Stmt := (ps ++ [(3, 1)]).map fun (p, d) => add p (L p) (K d)

/-- The values of the last round are read behind the loop. -/
def all : List Stmt := [add 9 (L 9) (L 11), add 9 (L 9) (L 5), .assign 9 (.binary .xor (L 9) (L 6)), .assign 9 (.binary .multiply (L 9) (K 3)), add 9 (L 9) (L 8), add 9 (L 9) (L 1), add 9 (L 9) (L 3), .ret (L 9)]

def family : List (String × Program) := (([(Operand.loc 0, "n"), (K 4, "4"), (K 5, "5")]).flatMap fun (N, b) => [(Width.bits32, 4), (Width.bits16, 2)].flatMap fun (w, z) =>
  [ (s!"gain {z} {b}", progOf N w (gain w 1 ++ steps [(1, z)]) all),
    (s!"gain back {z} {b}", progOf N w (gain w 1 ++ steps [(1, -z)]) all),
    (s!"copy {z} {b}", progOf N w (copy w 2 ++ steps [(1, z), (2, z)]) all),
    (s!"copy behind {z} {b}", progOf N w (copy w 2 ++ steps [(1, z), (2, z)]) [.ret (L 9)]),
    (s!"gain to another {z} {b}", progOf N w (gain w 2 ++ steps [(1, z), (2, z)]) all),
    (s!"window {z} {b}", progOf N w (window w 2 ++ steps [(1, z), (2, z), (12, z)]) all (-8)),
    (s!"window in place {z} {b}", progOf N w (window w 1 ++ steps [(1, z), (12, z)]) all 8),
    (s!"dot {z} {b}", progOf N w (dot w ++ steps [(1, z), (12, z)]) all 24),
    (s!"two to a third {z} {b}", progOf N w (plus w ++ steps [(1, z), (2, z), (12, z)]) all (-16))])

def whole (prog : Program) : Except String (Vspa.Machine.Full.Prog × Nat) := do
  let lim := 0x1000#32
  let p := makePrg (Program.enters (Program.condOps (Program.near prog))) "f" [.int, .int, .int] lim true (hw := true)
  let ops := p.opsF lim
  let orders ← PackOps.choose "f" ops
  let r ← PackOps.packAs "f" ops orders
  if !p.ok lim then throw "Prg.ok"
  let sg ← segOfText r.text "f" ops (pbOf (p.blks (r.cert.1, orders) lim)) (kersOf ops)
  return ({ segs := [sg, panicSeg 0x2000] }, r.size)

/-- The result, and the 64 words around the two pointers. -/
def runOn (P : Vspa.Machine.Full.Prog) (n r w : Nat) : Except String (List Word) := do
  let m : Vspa.Machine.St := {}
  let m := { m with g := ((m.g.set! 0 (BitVec.ofNat 32 n)).set! 1 (BitVec.ofNat 32 r)).set! 2 (BitVec.ofNat 32 w) }
  let m := { m with dmem := (List.range 0x40).foldl (fun h k => h.insert (0x200 + k) (BitVec.ofNat 32 (0x9E3779B1 * (k + 1)))) {} }
  let t ← Vspa.Machine.Full.run P "_f" { m, sp := 0x800#32, gPrev := m.g } 100_000
  return t.m.g[0]! :: (List.range 0x40).map fun k => t.m.memWord (0x200 + k)

/-- Loops that have to stay: (name, body behind the load, what follows the loop). -/
def stay : List (String × Width × List Stmt × List Stmt) :=
  let g := gain .bits32 1
  [ ("a second way out", .bits32, g ++ [.cond (L 7) [.exit 1] []] ++ steps [(1, 4)], all),
    ("a panic in the straight part", .bits32, [.cond (L 5) [] [.abort]] ++ g ++ steps [(1, 4)], all),
    ("a panic behind the product", .bits32, [.assign 6 (.binary .multiply (L 5) (K 3)), .cond (L 6) [] [.abort], .store .bits32 (L 1) (L 6)] ++ steps [(1, 4)], all),
    ("a return", .bits32, g ++ [.cond (L 7) [] [.ret (L 5)]] ++ steps [(1, 4)], all),
    ("a call", .bits32, [.call 6 (.fn "f") [L 5, L 5, L 5]] ++ g ++ steps [(1, 4)], all),
    ("bytes", .bits8, gain .bits8 1 ++ steps [(1, 1)], all),
    ("a store of another width", .bits32, gain .bits16 1 ++ steps [(1, 4)], all),
    ("two pointers with two steps", .bits32, gain .bits32 2 ++ steps [(1, 4), (2, 8)], all),
    ("stores through two pointers", .bits32, g ++ [.store .bits32 (L 2) (L 5)] ++ steps [(1, 4), (2, 4)], all),
    ("a store onto the next word", .bits32, [.assign 6 (.binary .multiply (L 5) (K 3)), add 1 (L 1) (K 4), .store .bits32 (L 1) (L 6), add 3 (L 3) (K 1)], all),
    ("a counter by 2", .bits32, g ++ [add 1 (L 1) (K 4), add 3 (L 3) (K 2)], all),
    ("a pointer from the memory", .bits32, g ++ [.assign 1 (.load .bits32 (L 2)), add 3 (L 3) (K 1)], all),
    ("the round uses the test's local", .bits32, g ++ [.assign 4 (.use (L 5))] ++ steps [(1, 4)], all),
    ("a bound that changes", .bits32, g ++ [add 0 (L 0) (K (-1))] ++ steps [(1, 4)], all) ]

/-- Loads that must not wait for `x := n` (`Fn.late`), and one that may: (name, what is behind the load and its step, whether it changes). `n` is 6, its pointer 1, `x` 5, and 9 is read behind. -/
def waits : List (String × List Stmt × Bool) :=
  let c : Stmt := .assign 5 (.use (L 6))
  let r := [add 9 (L 9) (L 5)]
  [("a load that may wait", [add 9 (L 9) (L 5), c] ++ r, true), ("past a test of another value", [.assign 7 (.binary .isLess (L 9) (K 3)), c] ++ r, true),
    ("the word is read before", [add 9 (L 9) (L 6), c] ++ r, false), ("the word is read behind", [c, add 9 (L 9) (L 6)] ++ r, false), ("the word's local is set again", [.assign 6 (.use (K 1)), c] ++ r, false),
    ("the pointer is read", [add 9 (L 9) (L 1), c] ++ r, false), ("the pointer is stepped again", [add 1 (L 1) (K 4), c] ++ r, false), ("past a store", [.store .bits32 (L 2) (L 9), c] ++ r, false),
    ("past a branch", [.cond (L 9) [] [.abort], c] ++ r, false), ("the word goes into the pointer", [.assign 1 (.use (L 6))] ++ r, false), ("no copy", r, false)]

/-- Whether the loop with this body changes. -/
def changes (b : List Stmt) (ret : List Stmt) (N : Operand) (w : Width) : Bool :=
  let P := progOf N w b ret
  P.any fun f => !(Stmt.roundsOfL f.locals [] 0 f.body).isEmpty

def main : IO UInt32 := do
  let mut bad := 0
  let mut runs := 0
  let mut shorter := 0
  let mut two := 0
  for (name, P) in family do
    let some f := P.head? | return 1
    let found := (Stmt.roundsOfL f.locals [] 0 f.body).map fun (i, p, k, _, _) => ("f", i, p, k)
    if found.isEmpty then IO.println s!"{name}: no loop changes"; bad := bad + 1
    if (name.startsWith "window" || name.startsWith "two" || name.startsWith "dot") && !found.any (·.2.2.2.loads == 2) then IO.println s!"{name}: not with two loads ahead"; bad := bad + 1
    two := two + (found.filter (·.2.2.2.loads == 2)).length
    if !(pickRounds true P).isEmpty then shorter := shorter + 1
    let old := whole P
    for way in found do
      match old, whole (P.roundsBy [way]) with
      | .ok (A, _), .ok (B, _) =>
        for n in (if name.endsWith "n" then [0, 1, 2, 3, 4, 7] else [0]) do
          for d in [-64, -8, -4, -2, 0, 2, 4, 6, 8, 64] do
            runs := runs + 1
            let w := ((0x880 : Int) + d).toNat
            match runOn A n 0x880 w, runOn B n 0x880 w with
            | .ok a, .ok b => if a != b then IO.println s!"{name}: n = {n}, distance {d}: other results"; bad := bad + 1
            | .error e, _ | _, .error e => IO.println s!"{name}: n = {n}, distance {d}: {e}"; bad := bad + 1
      | .error e, _ | _, .error e => IO.println s!"{name}: {e}"; bad := bad + 1
  let mut kept := 0
  for (name, w, b, ret) in stay do
    if changes b ret (L 0) w then IO.println s!"changed: {name}"; kept := kept + 1
  -- a constant bound below 4 is not worth it, and the loop of the family without a change is one
  if changes (gain .bits32 1 ++ steps [(1, 4)]) all (K 3) .bits32 then IO.println "changed: three rounds"; kept := kept + 1
  if !changes (gain .bits32 1 ++ steps [(1, 4)]) all (L 0) .bits32 then IO.println "not changed: the loop to compare with"; kept := kept + 1
  let same := fun (a b : List Stmt) => MirShow.stmts "" a == MirShow.stmts "" b
  for (name, r, yes) in waits do
    for d in [4, -4, 0] do
      let ss := [.assign 6 (.load .bits32 (L 1)), add 1 (L 1) (K d)] ++ r
      if same (lateHead [] (LSet.one 9) ss) ss == yes then IO.println s!"{if yes then "does not wait" else "waits"}: {name}"; kept := kept + 1
  -- a `Round` with one thing changed
  let rest := gain .bits32 1 ++ steps [(1, 4)]
  let mut forged := 0
  let one : Nat → List Stmt → Option Round := fun k rest => do
    let body : List Stmt := .assign 5 (.load .bits32 (L 1)) :: rest
    let plan ← planRound 0 24 4 3 (L 0) 5 { loads := k } rest body
    planned 4 3 (L 0) .bits32 1 plan (loadsFirst .bits32 plan.names [0, 0] 0 body)
  let some R := one 1 rest | IO.println "no round"; return 1
  let some R2 := one 2 (window .bits32 2 ++ steps [(1, 4), (2, 4), (12, 4)]) | IO.println "no round with two loads"; return 1
  let q := (R.ls.map (·.q)).headD 0
  let at1 := fun (R : Round) (f : Ld → Ld) => { R with ls := R.ls.take 1 ++ (R.ls.drop 1).map f }
  let live := LSet.one 0 ||| LSet.one 1 ||| LSet.one 2 ||| LSet.one 3 ||| LSet.one 9
  if !R.fits live 0 then IO.println "the round to change is refused"; return 1
  let live2 := live ||| LSet.one 12
  if R2.ls.length != 2 || !R2.fits live2 0 then IO.println "the round with two loads is refused"; return 1
  let forgeries : List (String × Round × LSet × LSet) := [
    ("q is read behind the loop", R, live, LSet.one q), ("q is read by the round", { R with ls := R.ls.map ({ · with q := 7 }) }, live, 0), ("q is the pointer", { R with ls := R.ls.map ({ · with q := 1 }) }, live, 0),
    ("another distance", { R with d := 8 }, live, 0), ("no stores", { R with os := [] }, live, 0), ("another store", { R with os := [4] }, live, 0),
    ("another pointer of the stores", { R with s := 2 }, live, 0), ("the bound is not one less", { R with nb := .loc 0 }, live, 0), ("the bound is written", { R with nb := .loc 7 }, live, 0),
    ("the bound's local is read by the loop", { R with nb := .loc 9 }, live, 0), ("the product too early", { R with k := 0 }, live, 0), ("the test is read", R, live ||| LSet.one 4, 0),
    ("the distance's local is read by the loop", { R with t := 2 }, live, 0), ("the word is read by C", { R with C := R.C ++ [add 9 (L 9) (L 5)] }, live, 0),
    ("another counter", { R with i := 9 }, live, 0), ("another test", { R with c := 7 }, live, 0), ("another width", { R with wd := .bits16 }, live, 0),
    ("a way out", { R with C := R.C ++ [.exit 0] }, live, 0), ("a panic", { R with Y := R.Y ++ [.abort] }, live, 0),
    ("two loads, one address ahead", { R2 with ls := R2.ls.map ({ · with q := (R2.ls.map (·.q)).headD 0 }) }, live2, 0), ("two loads, one q is the other's pointer", at1 R2 ({ · with q := 1 }), live2, 0),
    ("two loads, one q is the other's word", at1 R2 ({ · with q := (R2.ls.map (·.x)).headD 0 }), live2, 0), ("two loads, the second q is read behind the loop", R2, live2, LSet.one ((R2.ls.map (·.q)).getD 1 0)),
    ("two loads, a pointer that does not step", at1 R2 ({ · with p := 0 }), live2, 0), ("two loads, the second word overwrites the first pointer", at1 R2 ({ · with x := 1 }), live2, 0),
    ("two loads, the copies too early", { R2 with k := 0 }, live2, 0), ("two loads, another step", { R2 with d := 8 }, live2, 0),
    ("two loads, the test's local is a pointer", { R2 with t := 12 }, live2, 0), ("two loads, one local for test and distance", { R2 with t := R2.u }, live2, 0)]
  for (name, R', live, dead) in forgeries do
    forged := forged + 1
    if R'.fits live dead then IO.println s!"accepted: {name}"; kept := kept + 1
  IO.println s!"rounds: {family.length} loops, {shorter} of them shorter, {two} with two loads ahead, {runs} runs, {bad} wrong; {stay.length + 1} loops that stay, {waits.length} loads that wait or not, {forged} changed, {kept} accepted"
  return if bad == 0 && kept == 0 && 0 < shorter then 0 else 1
