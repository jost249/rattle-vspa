/-
A program with hardware loops (docs/REGALLOC.md): the text is the packed program (`textOkP`), changed marks, counts and sizes
are refused, a counter that is read is not left out, and runs on `Full.step`, with counts on both sides of 65,536, against the sum they have to give.

    lake env lean --run tests/full/Loops.lean [OUT.sx]

OUT.sx gets the packed text, for the ISS.
-/
import VspaModel.Pack.FullText
import VspaModel.Pack.MakePrg
import VspaModel.Pack.PackedRun
import VspaModel.Pack.CertOf
import VspaModel.Pack.PackOps
import VspaModel.Backend.Driver

/-- No kernels of a project. -/
local instance : Vspa.Backend.Own := Vspa.Backend.Own.none
open Vspa Vspa.Backend Vspa.Backend.Mir Vspa.Pack Vspa.Pack.BlockCheck Vspa.Pack.CertOf Vspa.Pack.FullRun Vspa.Pack.ProgPacked

/-- `while i < b { x += 3 * i + 1; i += 1 }`, `while i < 10 { … }` with the `i` that it leaves, and `while i < 30 { … }` with steps of 2 and 2. -/
def loop (t x i y : Nat) (b : Operand) (body : List Stmt) (steps : List Word := [1]) : Stmt :=
  .block [.loop ([.assign t (.binary .isBelow (.loc i) b), .cond (.loc t) ([.assign y (.binary .multiply (.loc i) (.const 3#32))] ++ body) [.exit 1],
    .assign x (.binary .add (.loc x) (.loc y))] ++ steps.map fun k => .assign i (.binary .add (.loc i) (.const k)))]

/-- `loops(n, i)`. The counter 7 of the first loop is read by its own test only, and by `more`. -/
def progWith (more : List Stmt) : Program := [
  { name := "loops", params := 2, locals := 10, body := [
      .assign 2 (.use (.const 0#32)), .assign 7 (.use (.loc 1)),
      .block [.loop [.assign 8 (.binary .isBelow (.loc 7) (.loc 0)), .cond (.loc 8) [.assign 9 (.binary .add (.loc 2) (.const 5#32))] [.exit 1],
        .assign 2 (.use (.loc 9)), .assign 7 (.binary .add (.loc 7) (.const 1#32))]]] ++ more ++ [
      loop 3 2 1 4 (.loc 0) [.assign 4 (.binary .add (.loc 4) (.const 1#32))],
      .assign 1 (.binary .and (.loc 1) (.const 15#32)),
      loop 5 2 1 6 (.const 10#32) [],
      .assign 1 (.binary .and (.loc 1) (.const 3#32)),
      loop 5 2 1 6 (.const 30#32) [] [2, 2],
      .ret (.loc 2)] }]

def prog : Program := progWith []

def want (n i : Nat) : Word := Id.run do
  let mut x : Word := 0
  for k in [i : n] do x := x + BitVec.ofNat 32 (3 * k + 6)
  let j := (max n i) % 16
  for k in [j : 10] do x := x + BitVec.ofNat 32 (3 * k)
  for k in [(max j 10) % 4 : 30 : 4] do x := x + BitVec.ofNat 32 (3 * k)
  return x

/-- The step that `hwOf` finds, as a power of 2. -/
def stepOf (b : Operand) (steps : List Word) : Option Nat :=
  match loop 5 2 1 6 b [] steps with
  | .block [.loop b] => (hwOf { hw := true, fused := LSet.one 5 } immFit b).map (·.2.2.2)
  | _ => none

/-- Steps, and what becomes of them: other steps than a power of 2 up to 1,024, a count that may be too large, and a step other than 1 to a
bound that is a local stay in software. -/
def steps : List (Operand × List Word × Option Nat) := [
  (.const 30#32, [1], some 0), (.const 30#32, [2, 2], some 2), (.const 30#32, [1, 2, 1, 4], some 3), (.const 30#32, [5, -1], some 2), (.const 30#32, [1024], some 10),
  (.const 30#32, [2048], none), (.const 30#32, [3], none), (.const 30#32, [], none), (.const 30#32, [1, -1], none), (.const 30#32, [-1], none),
  (.const 65536#32, [1], some 0), (.const 65533#32, [4], some 2), (.const 65534#32, [4], none), (.const 0xffffffff#32, [2], none),
  (.loc 0, [1], some 0), (.loc 0, [2], none)]

def main (args : List String) : IO UInt32 := do
  let get {α} (x : Except String α) : IO α := match x with
    | .error e => throw (IO.userError e) | .ok a => pure a
  let l := 0x1000
  let lim : Word := BitVec.ofNat 32 l
  let p := makePrg prog "loops" [.int, .int] lim true (hw := true)
  let ops := p.opsF lim
  let orders ← get (PackOps.choose "loops" ops)
  let r ← get (PackOps.packAs "loops" ops orders)
  if let f :: _ := args then IO.FS.writeFile f r.text
  let cert : Packing := (r.cert.1, orders)
  let pb := pbOf (p.blks cert lim)
  let ks := kersOf ops
  for (n, ok) in [("ok", p.ok lim), ("homed", p.homed), ("packOk", p.packOk cert lim), ("callOk", p.callOk),
      ("textOkP of textOf", textOkP pb ops.length ks (textOf pb ops.length ks "_loops"))] do
    if !ok then IO.println s!"premise: {n} is false"; return 1
  let n ← match checkText r.text "loops" ops pb ks with
    | .error e => IO.println e; return 1
    | .ok n => pure n
  let sg ← get (segOfText r.text "loops" ops pb ks)
  let lp := sg.p.loopEnd
  -- the counters without code: only one that nobody reads
  let freed := fun (p : Prg) (S : LSet) => show Prg from { p with als := p.als.map (fun x => (x.1, { x.2 with free := S })) }
  let p' := makePrg (progWith [.assign 2 (.binary .add (.loc 2) (.loc 7))]) "loops" [.int, .int] lim true (hw := true)
  let mut frees := 0
  for (n, q, S, want) in [("nobody's", p, LSet.one 7, true), ("one that the body reads", p, LSet.one 1, false), ("both", p, LSet.one 7 ||| LSet.one 1, false),
      ("none, with one read later", p', 0, true), ("one read later", p', LSet.one 7, false)] do
    if q.als.length != 1 || (freed q S).ok lim != want then IO.println s!"counters without code: {n}: not {want}"; frees := frees + 1
  if p.als.map (·.2.free) != [LSet.one 7] || p'.als.map (·.2.free) != [0] then IO.println "makePrg frees other counters"; frees := frees + 1
  for (b, ks, t) in steps do
    if stepOf b ks != t then IO.println s!"steps {ks} to {repr b}: {stepOf b ks}, not {t}"; frees := frees + 1
  -- the segment changed: marks, counts, what stands between the count and the loop, the extents
  let code := sg.p.code
  let has := fun (i : Nat) (f : Vspa.Machine.Instr → Bool) => (code[i]?.getD []).any f
  let withCode := fun (c : Array (List Vspa.Machine.Instr)) => { sg with p := { sg.p with code := c } }
  let mut changed : List (String × Vspa.Machine.Full.Seg) := []
  for i in [0 : code.size] do
    if has i fun | .setLoop _ => true | _ => false then
      changed := changed ++ [("no set.loop", withCode (code.set! i [])),
        ("another count register", withCode (code.set! i [.setLoop (.reg (FullStep.gR 6))])), ("a count one too large", withCode (code.set! i [.setLoop (.imm 11)])),
        ("an op between set.loop and the loop", { sg with ext := sg.ext.set! (i + 1) [.mv (FullStep.gR 6) (.imm 1)] }),
        ("two set.loops", withCode (code.set! (i + 1) (code[i]!)))]
    if has i fun | .loopBegin => true | _ => false then
      changed := changed ++ [("no loop_begin", withCode (code.modify i (·.filter fun | .loopBegin => false | _ => true))),
        ("loop_begin a bundle late", withCode ((code.modify i (·.filter fun | .loopBegin => false | _ => true)).modify (i + 1) (.loopBegin :: ·)))]
    if has i fun | .loopEnd => true | _ => false then
      changed := changed ++ [("no loop_end", withCode (code.modify i (·.filter fun | .loopEnd => false | _ => true))),
        ("loop_end behind the loop", withCode ((code.modify i (·.filter fun | .loopEnd => false | _ => true)).modify (i + 1) (.loopEnd :: ·)))]
  for f in [fun (l : List (Nat × Nat)) => l.drop 1, fun l => l.map fun (b, e) => (b, e + 1), fun l => l.map fun (b, e) => (b, e - 1),
      fun l => l.map fun (b, e) => (b + 1, e), fun l => l ++ [(0, code.size - 1)]] do
    changed := changed ++ [("other extents", { sg with p := { sg.p with loopEnd := f lp } })]
  let mut kept := 0
  for (n, s) in changed do
    if textOkP pb ops.length ks s then IO.println s!"accepted: {n}"; kept := kept + 1
  -- the text changed: the size, without which the chip takes that of the loop before
  let ls := (r.text.splitOn "\n").toArray
  let mut texts := 0
  for i in [0 : ls.size] do
    let s := ls[i]!
    if !s.trimAscii.toString.startsWith "set.loop " then continue
    let hd := (s.splitOn ",").headD s
    let k := ((((s.splitOn ",").getD 1 "").splitOn ";").headD "").trimAscii.toString.toNat!
    for s' in [hd ++ ";", "    nop;", s!"{hd}, N;"] ++ [k + 1, k - 1, 0, 1025, k + 1024].map (s!"{hd}, {·};") do
      texts := texts + 1
      if (checkText ("\n".intercalate (ls.set! i s').toList) "loops" ops pb ks) matches .ok _ then
        IO.println s!"accepted: line {i + 1}: {s'}"; kept := kept + 1
  -- runs
  let P : Vspa.Machine.Full.Prog := { segs := [sg, panicSeg 0x2000] }
  let mut bad := 0
  let mut runs := 0
  for (n, i) in [(0, 0), (1, 0), (2, 0), (5, 0), (5, 4), (5, 5), (5, 6), (7, 0xffffffff), (0xffffffff, 0xfffffff0), (0xffffffff, 0xffffffff),
      (65535, 0), (65536, 0), (65537, 0), (65537, 1), (65540, 3)] do
    let m : Vspa.Machine.St := {}
    let g := (List.range 12).foldl (fun g j => g.set! j (BitVec.ofNat 32 (0x1000 + j))) m.g
    let m := { m with g := (g.set! 0 (BitVec.ofNat 32 n)).set! 1 (BitVec.ofNat 32 i) }
    runs := runs + 1
    match Vspa.Machine.Full.run P "_loops" { m, sp := 0x200#32, gPrev := m.g } 4_000_000 with
    | .error e => IO.println s!"run {n} {i}: {e}"; bad := bad + 1
    | .ok t => if t.m.g[0]! != want n i then IO.println s!"run {n} {i}: {t.m.g[0]!}, not {want n i}"; bad := bad + 1
  IO.println s!"loops: {n} bundles, {lp.length} hardware loops; {changed.length + texts} changed, {kept} accepted; {runs} runs, {bad} wrong"
  return if lp.length == 4 && frees == 0 && kept == 0 && bad == 0 then 0 else 1
