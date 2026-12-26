/-
`vspa-isel-test DIR`: writes the differential test of the instruction selection (docs/BACKEND.md) to DIR: `cases.sx` (one routine per case), `cases.c` (their table for tests/backend/harness.c)
and `cases.json` (inputs, and the results the Lean semantics `Backend.Scalar` gives). Then
`make -C tests/backend` and `python3 -I tests/backend/diff.py` run the cases on the ISS.
With `--pack`, every `.sx` written goes through the packetizer first (Pack/Api.lean,
docs/PACK.md): the same cases, in bundles.

It also checks, before writing anything, that every emitted op is in the target description and
that the Lean run of each case agrees with the word operator's meaning (`Backend.Words`), or for
a command-layer case (docs/BACKEND.md) with `Cmd.eval`/`Expr.eval`, the meaning `call_soft_ok`
states.
-/
import VspaModel.Backend.LoadMir
import VspaModel.Backend.Isel
import VspaModel.Backend.Emit
import VspaModel.Backend.Commands
import VspaModel.Backend.Control
import VspaModel.Backend.Spill
import VspaModel.Backend.KernelRun
import VspaModel.Backend.Driver
import VspaModel.Backend.Aborts
import VspaModel.Backend.Layout
import VspaModel.Backend.CopyLoop
import VspaModel.Backend.Simp
import VspaModel.Backend.Stride
import VspaModel.Backend.Const
import VspaModel.Backend.Near
import VspaModel.Backend.Allocate
import VspaModel.Backend.AllocGreedy
import VspaModel.Pack.MakePrg
import VspaModel.Pack.RoundPick
import VspaModel.Backend.Fill
import VspaModel.Backend.MirShow
import VspaModel.Backend.TranslationLiterals
import VspaModel.Backend.FastRun
import VspaModel.Backend.ExecGF
import VspaModel.Pack.Api
import VspaModel.Pack.DepsCheck
import VspaModel.Pack.PackedRun
import VspaModel.Pack.PackOps

namespace Vspa.Backend.Test

open Vspa.Backend

/-- Half-word address of the harness's scratch buffer in the Lean runs. The ISS's differs; the
cases only depend on it through its alignment (64 half-words, like `g_mem`). -/
def memBase : Nat := 0x1000
def memWords : Nat := 32

/-- The big buffer of `Case.big` (half-word address, aligned to 2048 half-words), and its size
in words (`BIGW` in the harness). -/
def bigBase : Nat := 0x10000
def bigWords : Nat := 3584

structure Case where
  name : String
  ops : List Op
  /-- With `--sched`, the ops before they were put in order: the Lean runs take these. (One op at a time, the new order stops
  at `jmp gR`: `retOk` wants `mv g7, L` right before the call's jump, and a slot has it now.) -/
  orig : Option (List Op) := none
  args : List (Word × Word)
  memin : List Word := List.replicate memWords 0#32
  /-- The word operator's meaning for these inputs (`none`: no spec check). -/
  spec : Option (Word → Word → Word) := none
  checkMem : Bool := false
  ignoreResult : Bool := false
  /-- A whole program (wrapper and functions, with their own `rts`), not a routine body. -/
  whole : Bool := false
  /-- For a command case: the linkage, the function's frame, body and result, for `denote`. -/
  sem : Option (Link × Frame × Cmd × Expr) := none
  /-- For a control case: linkage, frame, body and result, for `denoteCtl`. -/
  ctl : Option (Link × Frame × Ctl × Expr) := none
  /-- C source that goes into `cases.c` (interop cases, docs/BACKEND.md). -/
  cCode : List String := []
  /-- The C function the harness calls instead of the case's routine. -/
  cEntryName : Option String := none
  /-- The routine's name instead of `bk_<k>`. -/
  asmName : Option String := none
  /-- The expected result from `a`, `b` and the buffer, where the Lean run cannot reach (C code). -/
  oracle : Option (Word → Word → List Word → Word) := none
  /-- An independent expected result (`none`: no check). -/
  expect : Option (Word → Word → Word) := none
  /-- For a driver case: the MIR program and its entry `(a, b, mem)`, for `Mir.run`. -/
  mir : Option (Mir.Program × String) := none
  /-- For a Rattle case: the result from a plain Lean copy of the source (`none`: it panics). -/
  ref : Option (Word → Word → Option Word) := none
  /-- A case on the big buffer (`bigBase`; on the ISS `g_big`, aligned to 2048 half-words) instead
  of the 32-word one. Its runs are too long for the Lean machine runs, whose memory is a chain
  of closures: the checks are `Mir.run` against `ref`, and the ISS against both. -/
  big : Bool := false
  /-- For a case on the big buffer: its buffers, `(offset, size)` in bytes from the buffer's
  start, the same numbers the case's code places them with. `Case.bigBytes` takes their end. -/
  bigBufs : List (Nat × Nat) := []
  /-- For a driver case: the inputs whose run overflows the stack. `Mir.run` knows no stack, so
  there the Lean run (and the ISS) must panic instead of agreeing with it. -/
  overflows : Word → Word → Bool := fun _ _ => false

/-- The end of the highest of the buffers `bs` (`(offset, size)`, bytes). -/
def bufsEnd (bs : List (Nat × Nat)) : Nat := bs.foldl (fun m (o, n) => max m (o + n)) 0

/-- The bytes of the big buffer a case takes (the end of its highest buffer), for the link-time
check against `g_big`'s size (`_rattle_big_need_CASE`). Derived from `bigBufs`, so it moves with
the layout. -/
def Case.bigBytes (c : Case) : Nat := bufsEnd c.bigBufs

def initState (c : Case) (x y : Word) : St :=
  let mem := fun (h : Nat) =>
    if memBase ≤ h ∧ h < memBase + 2 * memWords then
      let w := c.memin.getD ((h - memBase) / 2) 0#32
      if (h - memBase) % 2 = 0 then w.extractLsb' 0 16 else w.extractLsb' 16 16
    else 0#16
  { g := fun r => if r = 0 then x else if r = 1 then y else 0#32,
    a := fun r => if r = 0 then BitVec.ofNat 32 (if c.big then bigBase else memBase) else 0#32,
    mem }

/-- The stack pointer of the Lean runs (half-words; frames grow up from here, far from the
buffer). The ISS's differs; the command cases never let a frame address escape. -/
def spBase : Nat := 0x4000

/-- What the Lean runs run. -/
def Case.src (c : Case) : List Op := c.orig.getD c.ops

/-- The Lean run, with nops after it until nothing is in flight. A whole program returns with
its last `rts` to the index just past it, where the run stops. -/
def simulate (c : Case) (x y : Word) : Word × List Word :=
  if c.whole then
    let prog := c.src.toArray
    let s0 := initState c x y
    let s := runK prog 100000 8 { s0 with sp := BitVec.ofNat 32 spBase, rs := [prog.size] }
    (s.g 0, (List.range memWords).map fun k => readWord s.mem (memBase + 2 * k))
  else
  let prog := (c.src ++ nops 8).toArray
  let s := run prog (4 * prog.size + 16) (initState c x y)
  (s.g 0, (List.range memWords).map fun k => readWord s.mem (memBase + 2 * k))

/-- The Lean run of a whole program by `FastRun.runKF` (the same steps, flat state), over at
most 64 kernel calls: the state at the end. -/
def fastEnd (c : Case) (fuel : Nat) (x y : Word) : St :=
  let prog := c.src.toArray
  let s0 := initState c x y
  (FastRun.runKF prog fuel 64
    (FastRun.FS.init { s0 with sp := BitVec.ofNat 32 spBase, rs := [prog.size] })).s

/-- Whether a run ended at the call of `rattle_panic`. -/
def endsInPanic (prog : Array Op) (s : St) : Bool :=
  s.trap && match prog[s.pc - 1]? with
    | some (.jsrExt n) => n == Mir.panicSym
    | _ => false

/-- Whether a whole program comes back to C with C's `sp` and `g8` to `g11`, also after a panic: then
`rattle_panic` returns, as the harness's does, with other values in the registers that a C routine may
change, and the code goes on. The other Lean runs end at the panic. -/
def keepsCaller (c : Case) (fuel : Nat) (x y : Word) : Bool :=
  let prog := c.src.toArray
  let s0 := initState c x y
  let mark := fun (r : G) => BitVec.ofNat 32 (0xC0DE0000 + r.val)
  let f := FastRun.runKF prog fuel 64 (FastRun.FS.init { s0 with
    g := fun r => if r.val < 8 then s0.g r else mark r, sp := BitVec.ofNat 32 spBase, rs := [prog.size] })
  let s := if endsInPanic prog f.s then
      let ⟨t, base, over⟩ := f
      let t := { t with g := fun r => if r.val < 8 then 0xDEADBEEF#32 else t.g r, a := fun _ => 0xDEADBEEF#32,
                        trap := false, jump := none, pc := t.pc + 2 }
      (FastRun.runKF prog fuel 64 (FastRun.FS.flat base over t [])).s
    else f.s
  !s.trap && s.pc == prog.size && s.sp == BitVec.ofNat 32 spBase &&
    (List.finRange 12).all fun r => r.val < 8 || s.g r == mark r

/-- Whether the Lean run of a whole program stops at the call of `rattle_panic`. -/
def leanPanics (c : Case) (x y : Word) : Bool :=
  c.whole && (
    let prog := c.src.toArray
    let s0 := initState c x y
    let s := runK prog 100000 8 { s0 with sp := BitVec.ofNat 32 spBase, rs := [prog.size] }
    s.trap && match prog[s.pc - 1]? with
      | some (.jsrExt n) => n == Mir.panicSym
      | _ => false)

/-! ## Inputs -/

def edges : List Word :=
  [0, 1, 2, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0xFFFFFFFE, 31, 32, 33, 0x8000, 0xFFFF,
   0x12345678, 0x80000001, 0x7FFF, 0x10000].map (BitVec.ofNat 32)

/-- A small linear congruential generator, so the files are the same on every run. -/
def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

def randoms (seed n : Nat) : List Word := Id.run do
  let mut s := seed
  let mut out := []
  for _ in [0:n] do
    s := lcg s
    out := out ++ [BitVec.ofNat 32 (s >>> 32)]
  return out

def pairs (seed : Nat) : List (Word × Word) :=
  let e := edges.take 8
  (e.flatMap fun x => e.map fun y => (x, y)) ++ (randoms seed 64).zip (randoms (seed + 7) 64)

/-! ## Cases -/

def binaryCases : List Case :=
  Binary.all.map fun op =>
    let ps := (pairs (Binary.all.idxOf op + 1)).filter fun (_, y) =>
      !((op == .divide || op == .remainder) && y == 0)
    { name := s!"bin_{repr op}".replace "Vspa.Backend.Binary." "", ops := selBinary op 0 0 1 7,
      args := ps, spec := some (apply op) }

def unaryCases : List Case :=
  Unary.all.zipIdx.map fun (op, k) =>
    { name := s!"un_{k}", ops := selUnary op 0 0, args := pairs (100 + k),
      spec := some (fun x _ => applyUnary op x) }

/-- `g2 := byte address of the buffer + g0` (the buffer's half-word address is in `a0`). -/
def pointerFromOffset : List Op := [.fromA 2 0, .alui .sl 2 2 1#32, .alu .add 2 2 0]

def pattern : List Word := randoms 4242 memWords

/-- The `memWords`-word buffer as bytes (little-endian), for the load/store specs. -/
def byteAt (mem : List Word) (i : Nat) : Word :=
  ((mem.getD (i / 4) 0#32) >>> (8 * (i % 4))) &&& 0xFF#32

def loadSpec (w : Width) (off : Word) : Word :=
  (List.range w.bytes).foldl (fun acc k => acc ||| (byteAt pattern (off.toNat + k) <<< (8 * k))) 0#32

def loadCases : List Case :=
  [Width.bits8, .bits16, .bits32].map fun w =>
    let offs := (List.range (4 * memWords / w.bytes)).map fun k => BitVec.ofNat 32 (k * w.bytes)
    { name := s!"load_{w.bits}", ops := pointerFromOffset ++ selLoad w 0 2 7 1,
      args := offs.map fun o => (o, 0#32), memin := pattern,
      spec := some (fun off _ => loadSpec w off) }

def storeCases : List Case :=
  [Width.bits8, .bits16, .bits32].map fun w =>
    let offs := (List.range (4 * memWords / w.bytes)).map fun k => BitVec.ofNat 32 (k * w.bytes)
    { name := s!"store_{w.bits}", ops := pointerFromOffset ++ selStore w 2 1 5 6 7 1,
      args := offs.zip (randoms (77 + w.bits) offs.length), memin := pattern,
      checkMem := true, ignoreResult := true }

def ifCases : List Case :=
  Cond.all.filterMap fun c => do
    let ops ← selIf c 0 1 [.mvi 0 1#32] [.mvi 0 2#32] 0
    return { name := s!"if_{c.name}", ops, args := pairs (300 + Cond.all.idxOf c),
             spec := some (fun x y => if c.holds x y then 1#32 else 2#32) }

/-! ## The command layer (docs/BACKEND.md) -/

/-- Where the wrapper's call returns (`cEntry l 2 _` placed at 2), and where the function
starts. -/
def retAt (l : Link) : Nat := 2 + (callOps l 2 0).length
def funAt (l : Link) : Nat := (cEntry l 2 0).length + 2

/-- A wrapper with the harness's signature `f(a, b, mem)` (called by C with `jsr`) that calls
`function l fr body result` with three parameters: `a`, `b` and the buffer's byte address;
then the function. -/
def callProgram (l : Link) (fr : Frame) (body : Cmd) (result : Expr) : List Op :=
  [.fromA 2 0, .alui .sl 2 2 1#32] ++ cEntry l 2 (funAt l) ++ function l fr body result

/-- A chain of `n + 1` nested calls: function `k < n` calls function `k + 1` with its parameter
plus one, keeps the result in a local and returns it plus one; the last returns its parameter.
With `a` in `g0` the wrapper's result is `a + 2n`. With the soft linkage the depth is not
bounded by the hardware return stack; with `jsr`/`rts` more than 16 would trap. -/
def chainProgram (l : Link) (n : Nat) : List Op := Id.run do
  let fr : Frame := { size := 64, params := 1 }
  let callee (at_ tgt : Nat) : List Op :=
    prologue l fr ++
      callCode l (at_ + (prologue l fr).length) tgt [.binary .add (param 0) (.number 1#32)]
        (.frame 20) ++
      epilogue l fr (.binary .add (.load .bits32 (.frame 20)) (.number 1#32))
  let len := (callee 0 0).length
  let mut out := [Op.nop, .nop] ++ cEntry l 2 (funAt l)
  for k in [0:n] do
    let at_ := funAt l + k * len
    out := out ++ callee at_ (at_ + len)
  return out ++ function l { fr with leaf := true } .skip (param 0)
def frame3 : Frame := { size := 64, params := 3 }

/-- `frame3`, as a leaf (link kept in `g7`) when the code leaves `g7` alone. -/
def frameFor (body : Cmd) (result : Expr) : Frame :=
  if body.need ≤ 7 && result.need ≤ 7 then { frame3 with leaf := true } else frame3

/-- Byte addresses of the buffer that pass through values outside it: `p + 2^31 + 2^31 + off`
(wraps round 2^32), `p − 4 + (4 + off)` (below the buffer first), `p + (2^32 − 2) + (2 + off)`
(the highest byte addresses). The half-word conversion is applied to the final address only
(docs/BACKEND.md), so these must behave exactly as `bufAt off`. -/
def bufWrap (kind off : Nat) : Expr :=
  match kind % 3 with
  | 0 => .binary .add (.binary .add (param 2) (.number 0x80000000#32))
           (.number (BitVec.ofNat 32 (0x80000000 + off)))
  | 1 => .binary .add (.binary .subtract (param 2) (.number 4#32)) (.number (BitVec.ofNat 32 (4 + off)))
  | _ => .binary .add (.binary .add (param 2) (.number 0xFFFFFFFE#32)) (.number (BitVec.ofNat 32 (2 + off)))

/-- Random words over the two numeric parameters; every divisor is made odd. -/
partial def randExpr (seed depth : Nat) : Expr × Nat :=
  let s := lcg seed
  let pick := (s >>> 33) % 10
  if depth = 0 || pick < 3 then
    let s2 := lcg s
    match (s2 >>> 33) % 3 with
    | 0 => (param 0, s2)
    | 1 => (param 1, s2)
    | _ => (.number (BitVec.ofNat 32 ((lcg s2) >>> 32)), lcg s2)
  else if pick < 5 then
    let (a, s2) := randExpr s (depth - 1)
    let u := Unary.all.getD ((s2 >>> 35) % Unary.all.length) (.zeroExtend .bits8)
    (.unary u a, lcg s2)
  else
    let (a, s2) := randExpr s (depth - 1)
    let (b, s3) := randExpr s2 (depth - 1)
    let op := Binary.all.getD ((s3 >>> 35) % Binary.all.length) .add
    let b := if op == .divide || op == .remainder then .binary .or b (.number 1#32) else b
    (.binary op a b, lcg s3)

def bufAt (off : Nat) : Expr := .binary .add (param 2) (.number (BitVec.ofNat 32 off))

def exprCases : List Case := Id.run do
  let mut out := []
  let mut seed := 9001
  for k in [0:24] do
    let (e, s') := randExpr seed 4
    seed := s'
    if e.need ≤ 8 then
      out := out ++ [{ name := s!"cmd_expr_{k}", ops := callProgram .soft (frameFor .skip e) .skip e,
                       args := pairs (500 + k) |>.take 24, whole := true,
                       sem := some (.soft, frameFor .skip e, .skip, e) }]
  return out

def memCases : List Case := Id.run do
  let mut out := []
  let mut seed := 4711
  for k in [0:12] do
    let (e1, s1) := randExpr seed 3
    let (e2, s2) := randExpr s1 3
    seed := s2
    let w := [Width.bits8, .bits16, .bits32].getD (k % 3) .bits32
    let off := (s2 >>> 40) % (4 * memWords / w.bytes) * w.bytes
    let off2 := ((s2 >>> 20) % (4 * memWords / 4)) * 4
    -- a store to the buffer, a store to a local, results read back from both
    let body := Cmd.seq (.store w (bufAt off) e1) (.store .bits32 (.frame 20) e2)
    let result := Expr.binary .xor (.load w (bufAt off)) (.binary .add (.load .bits32 (.frame 20))
      (.load .bits32 (bufAt off2)))
    if body.need ≤ 8 && result.need ≤ 8 then
      let l := if k % 4 = 3 then Link.hw else .soft
      let fr := if k % 2 = 0 then frameFor body result else frame3
      out := out ++ [{ name := s!"cmd_mem_{k}", ops := callProgram l fr body result,
                       args := pairs (700 + k) |>.take 16, memin := pattern, checkMem := true,
                       whole := true, sem := some (l, fr, body, result) }]
  -- bytes of a local, at every offset of its word
  for off in [20, 19, 18, 17] do
    let body := Cmd.seq (.store .bits32 (.frame 20) (param 0)) (.store .bits8 (.frame off) (param 1))
    let result := Expr.binary .add (.load .bits32 (.frame 20))
      (.binary .shiftLeft (.load .bits8 (.frame off)) (.number 8#32))
    out := out ++ [{ name := s!"cmd_local8_{off}", ops := callProgram .soft frame3 body result,
                     args := pairs (800 + off) |>.take 16, whole := true,
                     sem := some (.soft, frame3, body, result) }]
  -- addresses whose intermediate values leave the buffer (the selAddress hazard)
  for k in [0:6] do
    let w := [Width.bits8, .bits16, .bits32].getD (k % 3) .bits32
    let off := (4 * k + 2 * (k % 2)) % (4 * memWords - 4) / w.bytes * w.bytes
    let body := Cmd.seq (.store w (bufWrap k off) (param 0)) (.store .bits32 (bufWrap (k + 1) 32) (param 1))
    let result := Expr.binary .add (.load w (bufWrap (k + 2) off)) (.load .bits32 (bufAt 32))
    out := out ++ [{ name := s!"cmd_wrap_{k}", ops := callProgram .soft frame3 body result,
                     args := pairs (900 + k) |>.take 16, memin := pattern, checkMem := true,
                     whole := true, sem := some (.soft, frame3, body, result) }]
  return out

/-- Nested calls: 40 deep with the soft linkage (beyond the 16 return addresses of `jsr`), 6
deep with `jsr`/`rts`. -/
def callCases : List Case :=
  [(Link.soft, 40), (.hw, 6), (.soft, 3)].map fun (l, n) =>
    { name := s!"cmd_chain_{if l = .soft then "soft" else "hw"}_{n}", ops := chainProgram l n,
      args := pairs (950 + n) |>.take 8, whole := true,
      expect := some (fun x _ => x + BitVec.ofNat 32 (2 * n)) }

/-! ## Control flow (docs/BACKEND.md) -/

def ctlProgram (l : Link) (fr : Frame) (body : Ctl) (result : Expr) : List Op :=
  [.fromA 2 0, .alui .sl 2 2 1#32] ++ cEntry l 2 (funAt l) ++ ctlFunction l fr (funAt l) body result

def lcl (off : Nat) : Expr := .load .bits32 (.frame off)
def setL (off : Nat) (v : Expr) : Ctl := .cmd (.store .bits32 (.frame off) v)
def num (n : Nat) : Expr := .number (BitVec.ofNat 32 n)
def bin (op : Binary) (a b : Expr) : Expr := .binary op a b

/-- A counting loop: `i` from 0 to `param0 mod 16`, `acc = acc·3 + i` from `acc = param1`. -/
def countLoop : Ctl :=
  .seq (setL 20 (num 0)) (.seq (setL 24 (param 1)) (.loop
    (.seq (.branch (bin .isEqual (lcl 20) (bin .and (param 0) (num 15))) (.exit 0) (.cmd .skip))
      (.seq (setL 24 (bin .add (bin .multiply (lcl 24) (num 3)) (lcl 20)))
        (setL 20 (bin .add (lcl 20) (num 1)))))))

/-- Two nested loops inside a block; the inner one leaves both (`exit 1`) when `i·j` passes
`param0 mod 64`, and the block is left (`exit 0` from the block level) when `i` reaches 9. -/
def nestedLoops : Ctl :=
  .seq (setL 20 (num 0)) (.seq (setL 28 (num 0)) (.block (.loop (.seq
    (.branch (bin .isEqual (lcl 20) (num 9)) (.exit 1) (.cmd .skip))
    (.seq (setL 24 (num 0)) (.seq (.loop (.seq
        (.branch (bin .isLess (bin .and (param 0) (num 63)) (bin .multiply (lcl 20) (lcl 24)))
          (.exit 2) (.cmd .skip))
        (.seq (.branch (bin .isEqual (lcl 24) (num 5)) (.exit 0) (.cmd .skip))
          (.seq (setL 28 (bin .add (lcl 28) (bin .xor (lcl 20) (lcl 24))))
            (setL 24 (bin .add (lcl 24) (num 1)))))))
      (setL 20 (bin .add (lcl 20) (num 1)))))))))

/-- Recursion: `F(n) = if n ≠ 0 then F(n − 1) + 2 else 7`, a non-leaf calling itself, placed
after the C entry; `F(n) = 7 + 2n`. With the soft linkage `n` is bounded by the data stack only. -/
def recProgram (l : Link) : List Op :=
  let fr : Frame := { size := 16, params := 1 }
  let P := funAt l
  let pro := prologue l fr
  let testAt := P + pro.length
  let thenAt := testAt + (testCode (param 0) 0).length
  let call := callCode l thenAt P [bin .subtract (param 0) (num 1)] (.frame 20)
  let add2 := cmdCode (.store .bits32 (.frame 24) (bin .add (lcl 20) (num 2)))
  let elseAt := thenAt + call.length + add2.length + 3
  let base := cmdCode (.store .bits32 (.frame 24) (num 7))
  let endAt := elseAt + base.length
  [.fromA 2 0, .alui .sl 2 2 1#32] ++ cEntry l 2 P ++
    pro ++ testCode (param 0) elseAt ++ call ++ add2 ++ [.jmp endAt, .nop, .nop] ++ base ++
    epilogue l fr (lcl 24)

/-- `recProgram` with the stack check (§8.8): the wrapper keeps C's `sp` in buffer word 15; on
overflow the handler puts it back and returns `0xDEAD` to C. The model's limit is the ISS's
relative to the wrapper's entry (`__stack + 0x200` half-words, entered at `__stack + 0x40`). -/
def limModel : Word := BitVec.ofNat 32 (spBase + 0x1C0)

/-- The hand case's own limit symbol (`_rattle_test_limit`, `__stack + 0x400` bytes in the harness):
Rattle code checks `_rattle_stack_limit`, the stack's real end. -/
def testLimitSym : String := "rattle_test_limit"

def recCheckProgram : List Op :=
  let l := Link.soft
  let fr : Frame := { size := 16, params := 1 }
  let pre : List Op := [.fromSp 6, .st 0 30 6]
  let P := pre.length + (cEntry l 2 0).length
  let chk := stackCheck fr limModel 0 testLimitSym
  let pro := prologue l fr
  let testAt := P + chk.length + pro.length
  let thenAt := testAt + (testCode (param 0) 0).length
  let call := callCode l thenAt P [bin .subtract (param 0) (num 1)] (.frame 20)
  let add2 := cmdCode (.store .bits32 (.frame 24) (bin .add (lcl 20) (num 2)))
  let elseAt := thenAt + call.length + add2.length + 3
  let base := cmdCode (.store .bits32 (.frame 24) (num 7))
  let endAt := elseAt + base.length
  let fn := pro ++ testCode (param 0) elseAt ++ call ++ add2 ++ [.jmp endAt, .nop, .nop] ++ base ++
    epilogue l fr (lcl 24)
  let ovf := P + chk.length + fn.length
  pre ++ cEntry l pre.length P ++ stackCheck fr limModel ovf testLimitSym ++ fn ++
    [.ld 1 0 30, .nop, .nop, .nop, .toSp 1, .mvi 0 0xDEAD#32, .rts, .nop, .nop]

def recCases : List Case :=
  { name := "rec_soft_checked", ops := recCheckProgram,
    args := [0, 1, 2, 10, 20, 35, 40, 64].map fun n => (BitVec.ofNat 32 n, 0#32), whole := true,
    oracle := some fun x _ _ => if x.toNat ≤ 20 then x + x + 7#32 else 0xDEAD#32 } ::
  [(Link.soft, [0, 1, 2, 15, 16, 17, 20, 33, 40, 47, 64]), (.hw, [0, 1, 2, 5, 9])].map
    fun (l, ns) =>
      { name := s!"rec_{if l = .soft then "soft" else "hw"}", ops := recProgram l,
        args := ns.map fun n => (BitVec.ofNat 32 n, 0#32), whole := true,
        expect := some (fun x _ => x + x + 7#32) }

/-! ## Stack arguments and the C boundary (docs/BACKEND.md) -/

/-- The ten-argument function of the interop cases, as Rattle (`h10Body`/`h10Result`) and as C
(`cCallee`): `(a, P, b, c, d, e, f, g, Q, h)` with `P`, `Q` pointers; it sets `Q[1] = a + h` and
returns a hash of the integers and of `P[0]`, `Q[0]`, `Q[1]`. -/
def h10Frame : Frame := { size := 32, params := 6 }
def h10Arg (i : Nat) : Expr := if i < 6 then param i else stackParam h10Frame (i - 6)
def h10Body : Cmd :=
  .store .bits32 (bin .add (h10Arg 8) (num 4)) (bin .add (h10Arg 0) (h10Arg 9))
def h10Result : Expr :=
  let ints := [0, 2, 3, 4, 5, 6, 7, 9]
  let hashed := (ints.zip (List.range 8)).foldl (fun acc (i, k) =>
    bin .xor acc (bin .shiftLeft (h10Arg i) (num k))) (num 0)
  bin .xor (bin .xor (bin .xor hashed (Expr.load .bits32 (h10Arg 1)))
      (bin .shiftLeft (Expr.load .bits32 (h10Arg 8)) (num 9)))
    (bin .shiftLeft (Expr.load .bits32 (bin .add (h10Arg 8) (num 4))) (num 11))

def cCallee (name : String) : List String :=
  [s!"u32 {name}(u32 a, u32 *p, u32 b, u32 c, u32 d, u32 e, u32 f, u32 g, u32 *q, u32 h) \{",
   "  q[1] = a + h;",
   "  return a ^ (b << 1) ^ (c << 2) ^ (d << 3) ^ (e << 4) ^ (f << 5) ^ (g << 6) ^ (h << 7) ^ p[0]",
   "    ^ (q[0] << 9) ^ (q[1] << 11);", "}"]

/-- The hash, from the eight integers and the three words. -/
def h10 (ints : List Word) (p0 q0 q1 : Word) : Word :=
  let hashed := (ints.zip (List.range 8)).foldl (fun acc (v, k) => acc ^^^ (v <<< k)) 0#32
  hashed ^^^ p0 ^^^ (q0 <<< 9) ^^^ (q1 <<< 11)

/-- The arguments every interop case passes: `(a, mem, b, a^b, a+1, b+2, 3a, 5b, mem+16 bytes, a−b)`,
so `P[0]` is buffer word 0 and `Q` buffer word 4. -/
def h10Ints (a b : Word) : List Word := [a, b, a ^^^ b, a + 1#32, b + 2#32, a * 3#32, b * 5#32, a - b]
def h10Oracle (a b : Word) (mem : List Word) : Word :=
  h10 (h10Ints a b) (mem.getD 0 0#32) (mem.getD 4 0#32) (a + (a - b))
def h10Kinds : List CArg := [.int, .ptr, .int, .int, .int, .int, .int, .int, .ptr, .int]
def h10Exprs : List Expr :=
  [param 0, param 2, param 1, bin .xor (param 0) (param 1), bin .add (param 0) (num 1),
   bin .add (param 1) (num 2), bin .multiply (param 0) (num 3), bin .multiply (param 1) (num 5),
   bufAt 16, bin .subtract (param 0) (param 1)]

/-- Rattle → Rattle with four stack arguments: the wrapper's function calls the Rattle `h10` and
returns its result plus `Q[1]` plus 1. -/
def stackArgProgram (l : Link) : List Op :=
  let fr := frame3
  let P := funAt l
  let caller (tgt : Nat) : List Op :=
    prologue l fr ++ callCode l (P + (prologue l fr).length) tgt h10Exprs (.frame 20) ++
      epilogue l fr (bin .add (bin .add (lcl 20) (Expr.load .bits32 (bufAt 20))) (num 1))
  let H := P + (caller 0).length
  [.fromA 2 0, .alui .sl 2 2 1#32] ++ cEntry l 2 P ++ caller H ++
    function l { h10Frame with leaf := true } h10Body h10Result

/-- Rattle → C: the wrapper's function calls the C `cCallee`. -/
def callCProgram (l : Link) (name : String) : List Op :=
  let fr := frame3
  [.fromA 2 0, .alui .sl 2 2 1#32] ++ cEntry l 2 (funAt l) ++
    prologue l fr ++ callC name (h10Kinds.zip h10Exprs) (.frame 20) ++
      epilogue l fr (bin .add (bin .add (lcl 20) (Expr.load .bits32 (bufAt 20))) (num 1))

/-- C → Rattle: the stub `cEntrySig` that C calls, then the Rattle `h10`. -/
def entryProgram (l : Link) : List Op :=
  let stub := cEntrySig l 0 0 h10Kinds
  cEntrySig l 0 stub.length h10Kinds ++ function l { h10Frame with leaf := true } h10Body h10Result

def interopArgs : List (Word × Word) := pairs 1300 |>.take 24

def interopCases : List Case :=
  [Link.soft, .hw].flatMap fun l =>
    let tag := if l = .soft then "soft" else "hw"
    let plus (a b : Word) (mem : List Word) := h10Oracle a b mem + (a + (a - b)) + 1#32
    [{ name := s!"stackargs_{tag}", ops := stackArgProgram l, args := interopArgs,
       memin := pattern, whole := true, oracle := some plus },
     { name := s!"rattle_to_c_{tag}", ops := callCProgram l s!"c_callee_{tag}", args := interopArgs,
       memin := pattern, whole := true, oracle := some plus, cCode := cCallee s!"c_callee_{tag}" },
     { name := s!"c_to_rattle_{tag}", ops := entryProgram l, args := interopArgs,
       memin := pattern, whole := true, oracle := some h10Oracle, asmName := some s!"rt_in_{tag}",
       cEntryName := some s!"cr_in_{tag}",
       cCode := [s!"extern u32 rt_in_{tag}(u32 a, u32 *p, u32 b, u32 c, u32 d, u32 e, u32 f, u32 g, u32 *q, u32 h);",
         s!"static u32 cr_in_{tag}(u32 a, u32 b, u32 *mem) \{",
         s!"  return rt_in_{tag}(a, mem, b, a ^ b, a + 1, b + 2, a * 3, b * 5, mem + 4, a - b);", "}"] }]

/-! ## Spills (docs/BACKEND.md) -/

/-- A right-leaning random word of `depth` levels: each level needs one register more than the
one below it without spills, so from depth 7 on it needs more than `g0`–`g7`. -/
partial def deepExpr (seed depth : Nat) : Expr × Nat :=
  let s := lcg seed
  let leaf : Expr := match (s >>> 33) % 4 with
    | 0 => param 0 | 1 => param 1 | 2 => Expr.load .bits32 (bufAt ((s >>> 40) % 16 * 4))
    | _ => num ((s >>> 20) % 100000)
  if depth = 0 then (leaf, s) else
  let (b, s2) := deepExpr s (depth - 1)
  let ops := [Binary.add, .subtract, .xor, .multiply, .and, .or, .shiftLeft, .isLess, .divide]
  let op := ops.getD ((s2 >>> 35) % ops.length) .add
  let b := if op == .divide then bin .or b (num 1) else b
  let (a, s3) := if (s2 >>> 30) % 3 = 0 then randExpr s2 2 else (leaf, lcg s2)
  (.binary op a b, s3)

/-- The function returns `e`, computed with spills. -/
def spillProgram (e : Expr) : List Op :=
  [.fromA 2 0, .alui .sl 2 2 1#32] ++ cEntry .soft 2 (funAt .soft) ++
    prologue .soft frame3 ++ intoS e 0 0 ++ exitTail .soft frame3 ++ returnOps .soft

def spillCases : List Case := Id.run do
  let mut out : List Case := []
  let mut seed := 777
  for k in [0:10] do
    let (e, s') := deepExpr seed (8 + k)
    seed := s'
    if topS e 0 ≤ 8 && slotsS e 0 0 ≤ 5 then
      out := out ++ [{ name := s!"spill_{k}_need{e.need}_slots{slotsS e 0 0}", ops := spillProgram e,
                       args := pairs (1400 + k) |>.take 24, memin := pattern, whole := true,
                       sem := some (.soft, frame3, .skip, e) }]
  return out

def ctlCases : List Case := recCases ++ interopCases ++ spillCases ++ Id.run do
  let fr : Frame := { size := 64, params := 3 }
  let mut out : List Case := []
  -- branches on random words, both arms storing to the buffer
  let mut seed := 31337
  for k in [0:12] do
    let (t, s1) := randExpr seed 3
    let (e1, s2) := randExpr s1 2
    seed := s2
    let t := if k % 3 = 0 then bin .isLess t (param 1) else t
    let body := Ctl.seq (.branch t (.cmd (.store .bits32 (bufAt 8) e1))
      (.cmd (.store .bits16 (bufAt 12) (param 1)))) (setL 20 (bin .add (Expr.load .bits32 (bufAt 8)) (num 1)))
    let result := bin .xor (lcl 20) (Expr.load .bits32 (bufAt 12))
    if body.need ≤ 8 && result.need ≤ 8 then
      out := out ++ [{ name := s!"ctl_branch_{k}", ops := ctlProgram .soft fr body result,
                       args := pairs (1100 + k) |>.take 24, memin := pattern, checkMem := true,
                       whole := true, ctl := some (.soft, fr, body, result) }]
  for (name, body, result) in [("count", countLoop, lcl 24), ("nested", nestedLoops, lcl 28)] do
    for l in [Link.soft, .hw] do
      out := out ++ [{ name := s!"ctl_{name}_{if l = .soft then "soft" else "hw"}",
                       ops := ctlProgram l fr body result,
                       args := (List.range 24).map fun k =>
                         (BitVec.ofNat 32 (k * 11 % 64 + 64 * k), BitVec.ofNat 32 (k * 1234567)),
                       whole := true, ctl := some (l, fr, body, result) }]
  return out

/-- What `call_soft_ok`/`call_hw_ok` and `Cmd.eval`/`Expr.eval` say the call gives: the result word and the
buffer, from the registers and memory at the `jsr` (`g2` = the buffer's byte address). -/
def denote (c : Case) (x y : Word) : Option (Word × List Word) := do
  let (l, fr, body, result) ← c.sem
  let s0 := initState c x y
  let g := fun (r : G) =>
    if r = 2 then BitVec.ofNat 32 (2 * memBase)
    else if r = linkReg ∧ l = .soft then BitVec.ofNat 32 (retAt l) else s0.g r
  let sp' := BitVec.ofNat 32 spBase + BitVec.ofNat 32 fr.size
  let m1 ← body.eval sp' (entryMem (savesLink l fr) s0.mem sp' g fr.params)
  let v ← result.eval sp' m1
  return (v, (List.range memWords).map fun k => readWord m1 (memBase + 2 * k))

/-- What `Ctl.eval` says a control case gives (fuel 10000). -/
def denoteCtl (c : Case) (x y : Word) : Option (Word × List Word) := do
  let (l, fr, body, result) ← c.ctl
  let s0 := initState c x y
  let g := fun (r : G) =>
    if r = 2 then BitVec.ofNat 32 (2 * memBase)
    else if r = linkReg ∧ l = .soft then BitVec.ofNat 32 (retAt l) else s0.g r
  let sp' := BitVec.ofNat 32 spBase + BitVec.ofNat 32 fr.size
  let out ← body.eval sp' 10000 (entryMem (savesLink l fr) s0.mem sp' g fr.params)
  match out with
  | .done m1 =>
    let v ← result.eval sp' m1
    return (v, (List.range memWords).map fun k => readWord m1 (memBase + 2 * k))
  | .exit _ _ => none

/-! ## Calling a proved kernel (docs/BACKEND.md) -/

/-- The wrapper's function writes `a + b` into buffer word 12, calls the real `pf_sum_lo2_sx`
(timedomain.sx, proved in `Proofs/SumLo2.lean`) on the buffer, stores its result in a local and
in buffer word 31, and returns it xor `a`. The Lean run takes the call's effect from the contract
(`sumLo2Eff`, `runK`). -/
def kernelProgram (l : Link) : List Op :=
  let fr := frame3
  [.fromA 2 0, .alui .sl 2 2 1#32] ++ cEntry l 2 (funAt l) ++
    prologue l fr ++ cmdCode (.store .bits32 (bufAt 48) (bin .add (param 0) (param 1))) ++
    callKernel Vspa.Proofs.sumLo2Kernel [(.ptr, bufAt 0)] (.frame 20) ++
    cmdCode (.store .bits32 (bufAt 124) (lcl 20)) ++
    epilogue l fr (bin .xor (lcl 20) (param 0))

/-- The same, computed directly from the buffer. -/
def kernelExpect (a b : Word) : Word :=
  let ws := pattern.set 12 (a + b)
  let acc := ws.foldl (fun acc w => acc + (w &&& 0x7FFF#32)) 0#32
  (acc + acc) ^^^ a

def kernelCases : List Case :=
  [Link.soft, .hw].map fun l =>
    { name := s!"kernel_sum_lo2_{if l = .soft then "soft" else "hw"}", ops := kernelProgram l,
      args := pairs 1500 |>.take 24, memin := pattern, whole := true, checkMem := true,
      expect := some kernelExpect }

/-! ## Whole MIR programs through the driver (docs/BACKEND.md) -/

section
open Mir

def L (i : Nat) : Operand := .loc i
def K (n : Nat) : Operand := .const (BitVec.ofNat 32 n)
def bi (l : Nat) (op : Binary) (a b : Operand) : Stmt := .assign l (.binary op a b)

/-- `scale(x, k)`: `x` added `k` times, by a loop that leaves its block when `i = k`. -/
def scaleFn : Fn where
  name := "scale"; params := 2; locals := 5
  body := [.assign 2 (.use (K 0)), .assign 3 (.use (K 0)),
    .block [.loop [bi 4 .isEqual (L 3) (L 1), .cond (L 4) [.exit 1] [],
                   bi 2 .add (L 2) (L 0), bi 3 .add (L 3) (K 1)]],
    .ret (L 2)]

/-- `mix8(p0, …, p7)`: eight parameters, two of them on the stack. -/
def mix8Fn : Fn where
  name := "mix8"; params := 8; locals := 9
  body := [bi 8 .shiftLeft (L 7) (K 3), bi 8 .xor (L 0) (L 8), bi 8 .add (L 8) (L 6),
    bi 8 .subtract (L 8) (L 1), bi 8 .xor (L 8) (L 5), .ret (L 8)]

/-- `main(a, b, mem)`: fills `mem[i] = a·i + b` for `i < 8` (a loop whose body continues with
`Exit 0` and leaves its block with `Exit 1`), calls the proved kernel `pf_sum_lo2_sx` on the
buffer, calls `scale` and `mix8`, stores a word, returns. -/
def mainFn : Fn where
  name := "main"; params := 3; locals := 10
  body := [.assign 3 (.use (K 0)),
    .block [.loop [bi 8 .isLess (L 3) (K 8), .cond (L 8) [] [.exit 1],
                   bi 4 .multiply (L 3) (L 0), bi 4 .add (L 4) (L 1),
                   bi 7 .shiftLeft (L 3) (K 2), bi 7 .add (L 2) (L 7), .store .bits32 (L 7) (L 4),
                   bi 3 .add (L 3) (K 1), .exit 0]],
    .call 5 (.foreign sumLo2) [L 2],
    bi 4 .and (L 5) (K 0xFF), bi 7 .and (L 1) (K 7),
    .call 6 (.fn "scale") [L 4, L 7],
    bi 7 .add (L 2) (K 124), .store .bits32 (L 7) (L 6),
    bi 8 .xor (L 5) (L 6),
    .call 9 (.fn "mix8") [L 0, L 1, L 3, L 5, L 4, L 6, L 8, L 4],
    .ret (L 9)]

def demoProgram : Program := [mainFn, scaleFn, mix8Fn]

/-- Nested loops and blocks with every kind of `Exit` and a `Return` from inside a loop (only for
the code check against `toCtl`). -/
def loopsFn : Fn where
  name := "loops"; params := 2; locals := 6
  body := [.assign 2 (.use (K 0)),
    .loop [bi 3 .isLess (L 2) (L 0), .cond (L 3) [] [.ret (L 2)],
      .block [.loop [bi 4 .add (L 4) (K 1), .cond (L 4) [.exit 0] [.exit 1]],
              .cond (L 1) [.exit 1] [.exit 0]],
      bi 2 .add (L 2) (K 1)],
    .ret (L 1)]

/-- `h10m(a, P, b, c, d, e, f, g, Q, h)`: the ten-argument interop function (`cCallee`) in MIR,
`P`, `Q` byte addresses: `Q[1] = a + h`, then the hash of the eight integers, `P[0]`, `Q[0]`,
`Q[1]`. -/
def h10mFn : Fn where
  name := "h10m"; params := 10; locals := 14
  body := [bi 10 .add (L 8) (K 4), bi 11 .add (L 0) (L 9), .store .bits32 (L 10) (L 11),
    .assign 12 (.use (K 0))] ++
    (([0, 2, 3, 4, 5, 6, 7, 9].zip (List.range 8)).flatMap fun (i, k) =>
      [bi 13 .shiftLeft (L i) (K k), bi 12 .xor (L 12) (L 13)]) ++
    [.assign 13 (.load .bits32 (L 1)), bi 12 .xor (L 12) (L 13),
     .assign 13 (.load .bits32 (L 8)), bi 13 .shiftLeft (L 13) (K 9), bi 12 .xor (L 12) (L 13),
     .assign 13 (.load .bits32 (L 10)), bi 13 .shiftLeft (L 13) (K 11), bi 12 .xor (L 12) (L 13),
     .ret (L 12)]

/-- `bits(a, b)`: tests of one bit in front of an `if` (docs/BACKEND.md), for the first and the last bit and three between: with a jump, a move,
an operation under the condition, and one behind an operation that both sides start with. -/
def bitsFn : Fn where
  name := "bits"; params := 2; locals := 5
  body := .assign 2 (.use (L 0)) :: ([0, 1, 13, 16, 31].flatMap fun n =>
    let t : Stmt := bi 3 .and (L 2) (.const (1#32 <<< n))
    [t, .cond (L 3) [bi 2 .multiply (L 2) (K 3), bi 2 .add (L 2) (L 1)] [bi 2 .xor (L 2) (L 1), bi 2 .subtract (L 2) (K 5)],
     t, .cond (L 3) [.assign 4 (.use (L 1))] [.assign 4 (.use (K 77))],
     t, .cond (L 3) [bi 2 .xor (L 2) (L 4)] [],
     t, .cond (L 3) [bi 2 .shiftRight (L 2) (K 1), bi 2 .xor (L 2) (.const 0xEDB88320#32)] [bi 2 .shiftRight (L 2) (K 1)],
     t, .cond (L 3) [bi 2 .add (L 2) (K 9)] [bi 2 .add (L 2) (K 9), bi 2 .subtract (L 2) (L 4)]]) ++ [.ret (L 2)]

def driverCases : List Case :=
  ([Link.soft, .hw].map fun l =>
    { name := s!"driver_main_{if l = .soft then "soft" else "hw"}",
      ops := (compile l demoProgram "main" [.int, .int, .ptr]).ops,
      args := pairs 1600 |>.take 24, memin := pattern, whole := true, checkMem := true,
      mir := some (demoProgram, "main") }) ++
  [{ name := "driver_bits", ops := (compile .soft [bitsFn] "bits" [.int, .int, .ptr]).ops, args := pairs 1700 |>.take 64, memin := pattern, whole := true,
     mir := some ([bitsFn], "bits") }] ++
  -- C → Rattle through the driver's entry stub (`cEntryPanic`) with ten C arguments: two
  -- integers on C's stack, four Rattle parameters stored above `sp` (docs/BACKEND.md)
  [{ name := "c_to_rattle_driver", ops := (compile .soft [h10mFn] "h10m" h10Kinds).ops,
     args := interopArgs, memin := pattern, whole := true, oracle := some h10Oracle,
     asmName := some "rt_in_driver", cEntryName := some "cr_in_driver",
     cCode := ["extern u32 rt_in_driver(u32 a, u32 *p, u32 b, u32 c, u32 d, u32 e, u32 f, u32 g, u32 *q, u32 h);",
       "static u32 cr_in_driver(u32 a, u32 b, u32 *mem) {",
       "  return rt_in_driver(a, mem, b, a ^ b, a + 1, b + 2, a * 3, b * 5, mem + 4, a - b);", "}"] }]
end

/-! ### The stack check (docs/BACKEND.md)

The entry stub rounds `sp` up to a line and checks the program's static stack need against
`_rattle_stack_limit` (`Mir.stackLim` in the Lean runs); functions on a call cycle, and those
they reach, check their own frame at entry. Either panics if the stack is too small. The room
above the entry stub's `sp` is `stackLim − spBase` = 0x26C0 half-words, the same on the ISS
(`check_limit.py`); after the stub's push and the rounding (`spBase` is a line: 0x40 half-words)
a need of up to 0x2680 = 9856 half-words fits. -/

section
open Mir

/-- A leaf of `n` locals (a frame of `2(n + 3)` half-words) returning `a + b`. -/
def bigLeaf (n : Nat) : Mir.Fn :=
  { name := "big", params := 2, locals := n, body := [bi 2 .add (L 0) (L 1), .ret (L 2)] }

/-- `deep(n, b)`: `n + 1` nested frames of 5016 half-words
(about 10 KB); returns `b + n`. One fits, two do not. -/
def deepFn : Mir.Fn :=
  { name := "deep", params := 2, locals := 2505, body := [
      .cond (L 0) [bi 2 .subtract (L 0) (K 1), .call 3 (.fn "deep") [L 2, L 1], bi 4 .add (L 3) (K 1),
        .ret (L 4)] [.ret (L 1)]] }

def stackCase (name : String) (prog : Mir.Program) (entry : String) (args : List (Word × Word))
    (ovf : Word → Word → Bool) : Case :=
  { name, ops := (compile .soft prog entry [.int, .int, .ptr]).ops, args, whole := true,
    mir := some (prog, entry), overflows := ovf }

/-- `outer(a, b)` (a frame of 5000 half-words) returns `inner(a, b) + 1` (a frame of 5016): each
fits, the two together do not. No cycle, so no function checks; the entry stub's check of the
static need (10016) panics before any Rattle code runs. -/
def outerFn : Mir.Fn :=
  { name := "outer", params := 2, locals := 2497, body := [
      .call 2 (.fn "inner") [L 0, L 1], bi 3 .add (L 2) (K 1), .ret (L 3)] }
def innerFn : Mir.Fn := { bigLeaf 2505 with name := "inner" }

/-- `deep7(n, b, x2, …, x7)`: eight parameters, recursive; returns `b` after `n` calls of itself
with eight arguments (two words on the stack). A frame of 46 half-words. -/
def deep7Fn : Mir.Fn :=
  { name := "deep7", params := 8, locals := 20, body := [
      .cond (L 0) [bi 8 .subtract (L 0) (K 1),
        .call 9 (.fn "deep7") [L 8, L 1, L 2, L 3, L 4, L 5, L 6, L 7], .ret (L 9)] [.ret (L 1)]] }

/-- `top7(n, b)` = `deep7(n, b, 0, …)`, a frame of 9806 half-words: `deep7`'s entry `sp` plus its
frame is exactly the limit, so a check of the frame alone passes and `deep7`'s own stack
arguments (4 half-words, `Fn.maxA`) would lie past the limit: the check of frame plus `maxA`
panics, also for `n = 0`, where no call is made. -/
def top7Fn : Mir.Fn :=
  { name := "top7", params := 2, locals := 4900, body := [
      .call 2 (.fn "deep7") [L 0, L 1, K 0, K 0, K 0, K 0, K 0, K 0], .ret (L 2)] }

/-- `n` locals: two parameters, an array of `n − 4` words, a pointer into it and the sum (both out
of reach of `ld [sp-k]`), which goes through the array. `Fn.lay` moves the last two next to `sp`, so
the laid-out frame has `n + 2` locals. -/
def arrayLeaf (n : Nat) : Mir.Fn :=
  { name := "arr", params := 2, locals := n, body := [
      .assign (n - 2) (.addrOf (n - 3)), bi (n - 1) .add (L 0) (L 1),
      .store .bits32 (L (n - 2)) (L (n - 1)), .assign (n - 1) (.use (K 0)),
      .assign (n - 1) (.load .bits32 (L (n - 2))), .ret (L (n - 1))] }

/-- `again(k, b)`: `k` calls of itself (a frame of 40 half-words), then `arr(0, b)`. -/
def againFn : Mir.Fn :=
  { name := "again", params := 2, locals := 17, body := [
      .cond (L 0) [bi 2 .subtract (L 0) (K 1), .call 3 (.fn "again") [L 2, L 1], .ret (L 3)]
        [.call 3 (.fn "arr") [L 0, L 1], .ret (L 3)]] }

/-- The leaf that just fits (9856 half-words), and the one two half-words too big (the entry
stub's check of the static need); a chain of two frames that fits only one at a time (the static
need); the recursion with 10 KB frames (each frame's own check): one fits, two do not. -/
def stackCases : List Case :=
  [stackCase "stack_fits" [bigLeaf 4925] "big" [(1, 2), (7, 9)] (fun _ _ => false),
   stackCase "stack_overflow_by_one" [bigLeaf 4926] "big" [(1, 2), (7, 9)] (fun _ _ => true),
   stackCase "stack_static_need" [outerFn, innerFn] "outer" [(1, 2), (7, 9)] (fun _ _ => true),
   stackCase "stack_args_checked" [top7Fn, deep7Fn] "top7" [(0, 5), (1, 5)] (fun _ _ => true),
   -- a need beyond the limit's address (480 KB): `limit − need` would wrap below zero and let
   -- every `sp` pass; the stub adds the need to `sp` instead, and panics
   stackCase "stack_need_wraps" [bigLeaf 120000] "big" [(1, 2), (7, 9)] (fun _ _ => true),
   stackCase "stack_overflow_10k_frames" [deepFn] "deep"
     ([0, 1, 2, 5].map fun n => (BitVec.ofNat 32 n, 100#32)) (fun n _ => 1 ≤ n.toNat),
   -- the laid-out frame counts, not the one before (Layout.lean): 4925 locals fit. The second
   -- would fit without the two words that the layout adds.
   stackCase "layout_fits" (Program.lay [arrayLeaf 4923]) "arr" [(1, 2), (7, 9)] (fun _ _ => false),
   stackCase "layout_overflow_by_one" (Program.lay [arrayLeaf 4924]) "arr" [(1, 2), (7, 9)]
     (fun _ _ => true),
   -- the same where the function checks its own frame, called from a recursive one: 40 + 9816
   -- half-words fit, one more frame of 40 does not
   stackCase "layout_checked" (Program.lay [againFn, arrayLeaf 4903]) "again" [(0, 5), (1, 5)]
     (fun n _ => 1 ≤ n.toNat),
   stackCase "layout_checked_by_one" (Program.lay [againFn, arrayLeaf 4904]) "again" [(0, 5)]
     (fun _ _ => true)]

end

/-- What `Mir.run` says for a driver case: the result and the buffer's words. -/
def mirMeaning (c : Case) (x y : Word) : Option (Word × List Word) := do
  let (prog, entry) ← c.mir
  let (v, m) ← Mir.run prog 100000 entry [x, y, BitVec.ofNat 32 (2 * memBase)] (initState c x y).mem
  return (v, (List.range memWords).map fun k => readWord m (memBase + 2 * k))

/-! ## Rattle functions from the front end (docs/BACKEND.md; UNPROVED route)

With `RATTLE_MIR=DIR` (written by `rattle/bootstrap/vspa/vspa-mir.sh`), every function there is
translated (`FromRattle`, refusing what is outside the subset) and compiled; each root with at
most two parameters becomes a case `rattle_unproved_<path>`, called with `(a, b)` (72 pairs), `b` below 16
(it may be a loop count). Its expected results come from a plain Lean copy of the source, where
one is listed here. -/

/-- `mix` of `vspa-model/rattle/milestone/main.rt`, written again in Lean. -/
def mixRef (a n : Word) : Word := Id.run do
  let mut s := a
  for i in List.range n.toNat do
    let i := BitVec.ofNat 32 i
    s := (s ^^^ i) * 2654435761#32 + (s + i + 7#32)
  return s

/-- `checked_sum`: `none` where Rattle's checked `+`/`*` overflow. -/
def checkedSumRef (a n : Word) : Option Word := Id.run do
  let mut s := a.toNat
  for i in List.range n.toNat do
    s := s + i * 3 + 1
    if s ≥ 2 ^ 32 then return none
  return some (BitVec.ofNat 32 s)

/-- `signed_step` on integers: `none` where a step leaves `i32`. -/
def signedStepRef (a b : Word) : Option Word :=
  let fits := fun (v : Int) => -2 ^ 31 ≤ v ∧ v < 2 ^ 31
  let d := a.toInt - b.toInt
  if !fits d then none else
  let e := if d < 0 then -d else d / 2   -- d ≥ 0, so `>> 1` is `/ 2`
  if !fits e || !fits (e + 1) then none else some (BitVec.ofInt 32 (e + 1))

/-- `ratio`: `none` for a zero divisor. -/
def ratioRef (a b : Word) : Option Word :=
  if b = 0 then none else some ((a / b) ^^^ (a % 7#32))

/-- The kernel of `sum_lo2_indexed` over the words `w i`, `i < 32` (no overflow: below 2²⁰). -/
def sumLo2Of (w : Nat → Word) : Word :=
  let acc := (List.range 32).foldl (fun acc i => acc + (w i &&& 0x7FFF#32)) 0#32
  acc + acc

/-- `rev10` of `vspa_kernels`: the low 10 bits of `i` reversed. -/
def rev10 (i : Nat) : Nat :=
  (List.range 10).foldl (fun acc k => 2 * acc + (i / 2 ^ k) % 2) 0

/-- The roots of `vspa-model/rattle/milestone_kernels/main.rt` (stack arrays handed to the
kernels), written again in Lean. -/
def sumLo2AbRef (a b : Word) : Option Word := some (sumLo2Of fun i => a ^^^ b * BitVec.ofNat 32 i)
def sumLo2FixedRef (_ _ : Word) : Option Word :=
  some (sumLo2Of fun i => 0x00018001#32 * BitVec.ofNat 32 (i + 1))
/-- `dst[rev10 i] = a ^ b·i`, so `dst[k] = a ^ b·rev10 k` (`rev10` is its own inverse). -/
def bitrevAtRef (a b : Word) : Option Word :=
  some (a ^^^ b * BitVec.ofNat 32 (rev10 (b &&& 1023#32).toNat))
def copyLinesAtRef (a b : Word) : Option Word :=
  some (Vspa.Proofs.copyWord (a ^^^ b * BitVec.ofNat 32 (b &&& 63#32).toNat))

/-- The root of `vspa-model/rattle/milestone_lines/main.rt` (arrays aligned by a struct, to a kernel), written again in Lean. -/
def lineCallsRef (a b : Word) : Option Word :=
  let odd := fun (x : Word) => (x &&& 1#32) == 1#32
  let w := ((if odd a then b else a) * 2654435761#32 + (b &&& 31#32)) &&& 0x3fff3fff#32
  some (w + if odd a == odd b then b else 0#32)

/-- The roots of `vspa-model/rattle/milestone_enums/main.rt` (part C2: enums as values),
written again in Lean. -/
def modeCodeRef (a b : Word) : Option Word :=
  let m := if a = 0 then 1 else if a.toNat < 10 then 2 else 3
  -- Rattle's `+` is checked: it panics past 2³²
  if m * 16 + b.toNat < 2 ^ 32 then some (BitVec.ofNat 32 (m * 16 + b.toNat)) else none
def checkedOrRef (a b : Word) : Option Word :=
  some (if a.toNat + b.toNat < 2 ^ 32 then a + b else 0#32)
def optUseRef (a b : Word) : Option Word :=
  some ((if a.toNat % 2 = 0 then a / 2#32 + 1#32 else 7#32) ^^^ b)
def shapeAreaRef (a b : Word) : Option Word :=
  some (if a.toNat % 3 = 0 then 1#32 else if a.toNat % 3 = 1 then b + 2#32 else a * 3#32 - b)
def pairUseRef (a b : Word) : Option Word := some (b - (a ^^^ 5#32))

/-- The roots of `vspa-model/rattle/milestone_structs/main.rt` (part C1: structs behind
references), written again in Lean. A `Triple` is its three fields. -/
def weighRef (a b c : Word) : Word := a * 3#32 + b * 5#32 + c * 7#32
def readRefRef (a b : Word) : Option Word :=
  some (weighRef a (if b.toNat < 8 then 1#32 else 2#32) b)
def writeRefRef (a b : Word) : Option Word :=
  let (x, z) := (List.range b.toNat).foldl (fun (x, z) i =>
    let z := z + (BitVec.ofNat 32 i + a)
    (x ^^^ z, z)) (a, 9#32)
  some (weighRef x 4#32 z ^^^ x)
def swapRefsRef (a b : Word) : Option Word :=
  some (weighRef b 2#32 11#32 - weighRef a 1#32 b * 2#32)
def wordRefsRef (a b : Word) : Option Word :=
  let x := a * 2#32 + b
  some (weighRef (2#32 + x) 2#32 b)
def nestedRefsRef (a b : Word) : Option Word :=
  some (weighRef a 1#32 b * b + weighRef b 2#32 a)
/-- After `turn`: `one` is the old `two`, bumped by `k`; `two` is `t` with `c ^ old one.a`. -/
def innerStructsRef (a b : Word) : Option Word :=
  let c := b + a
  some ((weighRef (5#32 ^^^ c) 1#32 c * 2#32 + weighRef a 2#32 (8#32 ^^^ b)) ^^^ a)

/-- The roots of `vspa-model/rattle/milestone_enum_refs/main.rt` (part C3: enums behind
references), written again in Lean. A mode is its variant's number. -/
def stateMachineRef (a b : Word) : Option Word :=
  let (mode, on, steps) := (List.range 5).foldl (fun (mode, on, steps) i =>
    let x := (a >>> i) &&& 15#32
    let (mode, on) := if mode = 0 then (1, on)
      else if mode = 1 then (if x.toNat > 9 then (2, false) else (1, on)) else (0, true)
    (mode, on, steps + x)) ((0, true, b) : Nat × Bool × Word)
  some (steps * 64#32 ^^^ BitVec.ofNat 32 (mode + 1 + if on then 16 else 0))

inductive ShapeRef where
  | dot | line (l : Word) | rect (w h : Word)

def ShapeRef.grow (s : ShapeRef) (d : Word) : ShapeRef := match s with
  | dot => line d
  | line l => line (l * d)
  | rect w h => rect h (w ^^^ d)

def ShapeRef.weigh : ShapeRef → Word
  | dot => 1#32
  | line l => l + 2#32
  | rect w h => w * 3#32 - h

def growShapeRef (a b : Word) : Option Word :=
  let s : ShapeRef := if a.toNat % 3 = 0 then .dot else if a.toNat % 3 = 1 then .line b else .rect a b
  let s := s.grow a
  some (s.weigh * 5#32 ^^^ (s.grow b).weigh)

def maybeRefRef (a b : Word) : Option Word :=
  some ((if a.toNat % 2 = 0 then a + b else b ^^^ 0x55#32) * 3#32 ^^^ (b ^^^ 0x54#32))

def nestedEnumsRef (a b : Word) : Option Word :=
  let mode := a.toNat % 3 + 1
  let one := if b.toNat % 2 = 0 then a * 2#32 else a
  let four := if mode = 2 then 4 else 8 + mode
  some (one ^^^ BitVec.ofNat 32 ((8 + mode) * 4096 + (8 + mode) * 256 + four * 16))

def swapOptsRef (a b : Word) : Option Word :=
  let x := if b.toNat % 2 = 0 then b ^^^ 21#32 else 5#32
  let y := if a.toNat + b.toNat < 2 ^ 32 then a + b else 9#32
  some (x * 3#32 + y)

/-- The roots of `vspa-model/rattle/milestone_narrow/main.rt` with two words, written again in Lean on the
integers: a narrow number is its value, `cut` a wrapping operator's or a shift's result. -/
def narrowOpsRef (a b : Word) : Option Word :=
  let cut := fun (n : Int) => n % 65536
  let (x, y, m) : Int × Int × Int := (a.toNat % 65536, a.toNat / 65536, b.toNat)
  let n := y - 32768
  if m ≥ 32768 then none else
  let low := (cut ((x + y) * 3) / 8).toNat ||| (cut ((x - y) * 4)).toNat
  let low := low ^^^ (65535 - x).toNat
  let fits := fun (v : Int) => decide (-32768 ≤ v ∧ v < 32768)
  let s := n / 4 + m
  let t := if s < n then n - m else s
  let (p, q) := (t + m, t - m)
  let u := if t ≤ m && p != q then p % 256 * (q % 16) / 4 else -p
  if !fits s || !fits t || !fits p || !fits q || !fits (p % 256 * (q % 16)) || !fits u then none else
  some (BitVec.ofNat 32 low ^^^ if u < 0 then 0x80000000#32 else BitVec.ofNat 32 (u.toNat * 256))

def narrowFrameRef (a b : Word) : Option Word :=
  if b.toNat ≥ 16 then none else
  let r := ((a >>> 16) * BitVec.ofInt 32 (a.toNat % 65536 - 32768 : Int)).sshiftRight b.toNat
  let h := b ^^^ 1#32
  some (if r.toInt < 0 then h else r ^^^ h)

/-- The roots of `vspa-model/rattle/milestone_bytes/main.rt` with two words, on the integers in the same way. -/
def byteOpsRef (a b : Word) : Option Word :=
  let cut := fun (n : Int) => n % 256
  let (x, y, m) : Int × Int × Int := (a.toNat % 256, a.toNat / 256 % 256, b.toNat)
  let n : Int := a.toNat / 65536 % 256 - 128
  if m ≥ 128 then none else
  let low := ((cut ((x + y) * 3) / 8).toNat ||| (cut ((x - y) * 4)).toNat) ^^^ (255 - x).toNat
  let fits := fun (v : Int) => decide (-128 ≤ v ∧ v < 128)
  let s := n / 4 + m
  let t := if s < n then n - m else s
  let (p, q) := (t + m, t - m)
  let u := if t ≤ m && p != q then p % 8 * (q % 16) / 2 else -p
  if !fits s || !fits t || !fits p || !fits q || !fits u then none else
  some (BitVec.ofNat 32 low ^^^ if u < 0 then 0x80000000#32 else BitVec.ofNat 32 (u.toNat * 256))

def byteFrameRef (a b : Word) : Option Word :=
  if b.toNat ≥ 256 then none else
  let old := a &&& 0xFF#32
  let r := old ^^^ (b <<< 8) ^^^ (((a >>> 16) ^^^ old) <<< 16)
  some (if a.toNat / 256 % 256 < 128 then ~~~r else r)

/-- The roots of `vspa-model/rattle/milestone_lists/main.rt`. -/
def listOneRef (a b : Word) : Option Word :=
  some (b ^^^ 9#32 ^^^ (a <<< 3) ^^^ (a >>> 1))

def listThreeRef (a b : Word) : Option Word :=
  some ((7#32 ||| (b <<< 2)) ^^^ (b >>> 3) ^^^ ((a ^^^ b) <<< 1) ^^^ (b &&& 7#32))

def listCallRef (a b : Word) : Option Word :=
  some (((b ^^^ a) * 7#32 + a) ^^^ b)

/-- The root of `vspa-model/rattle/milestone_helpers/main.rt`. -/
def smoothRef (a b : Word) : Option Word :=
  let mix := fun (x : Word) => (x ^^^ b) ^^^ ((x &&& b) <<< 1)
  let (c0, c1, c2) := (mix a + a, mix b + a, mix (a ^^^ b) + a)
  some (if c0.toNat < 2 ^ 31 then c1 ^^^ (c1 >>> 16) else (c2 ^^^ (c1 &&& 0xffff#32)) + c0)

def rattleRefs : List (String × (Word → Word → Option Word)) :=
  [("app::smooth", smoothRef),
   ("app::list_one", listOneRef), ("app::list_three", listThreeRef), ("app::list_call", listCallRef),
   ("app::narrow_ops", narrowOpsRef), ("app::narrow_frame", narrowFrameRef),
   ("app::byte_ops", byteOpsRef), ("app::byte_frame", byteFrameRef),
   ("app::mix", fun a n => some (mixRef a n)), ("app::checked_sum", checkedSumRef),
   ("app::signed_step", signedStepRef), ("app::ratio", ratioRef),
   ("app::sum_lo2_ab", sumLo2AbRef), ("app::sum_lo2_fixed", sumLo2FixedRef),
   ("app::bitrev_at", bitrevAtRef), ("app::copy_lines_at", copyLinesAtRef),
   ("app::line_calls", lineCallsRef),
   ("app::mode_code", modeCodeRef), ("app::checked_or", checkedOrRef),
   ("app::opt_use", optUseRef), ("app::shape_area", shapeAreaRef), ("app::pair_use", pairUseRef),
   ("app::read_ref", readRefRef), ("app::write_ref", writeRefRef),
   ("app::swap_refs", swapRefsRef), ("app::word_refs", wordRefsRef),
   ("app::nested_refs", nestedRefsRef),
   ("app::inner_structs", innerStructsRef),
   ("app::state_machine", stateMachineRef), ("app::grow_shape", growShapeRef),
   ("app::maybe_ref", maybeRefRef), ("app::nested_enums", nestedEnumsRef),
   ("app::swap_opts", swapOptsRef),
   ("app::ratio_or_fail", fun a b => if b = 0#32 then none else some (BitVec.udiv a b)),
   ("app::expect_sum", fun a b => if a.toNat + b.toNat < 2 ^ 32 then some (a + b) else none),
   ("app::late_fail", fun a b => if b.toNat > 7 then none else some (a ^^^ b)),
   ("app::effects_first", fun a b => if b.toNat > 12 then none else some (a ^^^ b)),
   ("app::call_first", fun a b => if b.toNat > 11 then none else some (a + b)),
   -- a specialized folder with core's own panics (docs/BACKEND.md)
   ("app::strict", fun a b => if a.toNat + b.toNat < 2 ^ 32 then some (a + b) else none),
   ("app::word", fun _ _ => some 32#32)] ++
  (["text", "text_in_locals", "failed", "failed_at", "text_at"].map fun f =>
    (s!"app::{f}", fun a _ => if a.toNat > 3 then none else some a))

/-- Roots whose runs are too long for the Lean machine runs with closure memory: they run as
big cases (`Case.big`), checked by `Mir.runF` and the fast Lean run against their `ref`, on
`vectors` vectors. -/
def rattleLong : List (String × Nat) := [("app::bitrev_at", 6), ("app::copy_lines_at", 12), ("app::line_calls", 40)]

def symbolOf (path : String) : String :=
  "rt_" ++ String.ofList ((path.replace "::" "_").toList.map fun c => if c.isAlphanum then c else '_')

/-- A shape as the AnTT term of its extent (`tests/backend/layout/src/Fields.antt`). -/
partial def layoutTerm : FromRattle.Shape → String
  | .word .bool _ => "flag"
  | .word .unit _ => "nothing"
  | .word .ptr nonNull => if nonNull then "reference" else "pointer"
  | .word .. => "word"
  | s => s!"(inner {layoutArgs s})"
where
  list (xs : List String) : String := if xs.isEmpty then "[]" else "[ " ++ ", ".intercalate xs ++ " ]"
  /-- The field orders and the variants' fields. -/
  layoutArgs (s : FromRattle.Shape) : String :=
    let (r, vs) := match s with
      | .struct _ r fs => (r, [fs])
      | .enum _ r vs => (r, vs)
      | .word .. => ({}, [])
    list (r.orders.map fun o => list (o.map toString)) ++ " " ++
      list (vs.map fun fs => list (fs.map layoutTerm))

/-- The shapes that `layoutChecks` compares: structs of up to four words in every order, some with
inner structs, and enums with fields of every kind the backend takes, themselves inside others. -/
def layoutShapes : List FromRattle.Shape :=
  let rec perms : List Nat → Nat → List (List Nat)
    | _, 0 => [[]]
    | xs, k + 1 => xs.flatMap fun x => (perms (xs.filter (· != x)) k).map (x :: ·)
  let u := FromRattle.Shape.word .u32
  let b := FromRattle.Shape.word .bool
  let r := FromRattle.Shape.word .ptr true
  let raw := FromRattle.Shape.word .ptr
  let struct := fun (o : List Nat) fs => FromRattle.Shape.struct 0 { orders := if o.isEmpty then [] else [o] } fs
  let enum := fun vs => FromRattle.Shape.enum 0 {} vs
  let two := struct [] [u, r]
  let structs := [[u], [u, u], [u, r, raw], [u, u, r, raw], [two, u], [u, two, b], [b, two, b, u],
    [b, b, u], [r, b]].flatMap fun fs => ([] :: perms (List.range fs.length) fs.length).map (struct · fs)
  let fields := [[], [u], [r], [b], [raw], [u, b], [b, u], [r, b], [b, r], [b, b], [r, r], [u, r]]
  let pairs := fields.flatMap fun x => fields.map fun y => enum [x, y]
  let some_ := fun x => enum [[], [x]]
  let inner := [enum [[], [], []], some_ u, some_ r, some_ b, some_ raw, two, struct [1, 0] [b, r],
    enum [[], [u], [u, u]], enum [[u], [r, b]], enum (List.replicate 256 []), some_ (some_ b), .word .unit]
  let outer := inner.flatMap fun x => [some_ x, enum [[x], []], enum [[], [x], [u]], enum [[x, b], [x]],
    enum [[], [b, x], [], [x, u]], struct [] [x, u, b], struct [2, 1, 0] [x, b, x],
    FromRattle.Shape.enum 0 { orders := [[1, 0], []] } [[b, x], [u, b]]]
  structs ++ pairs ++ inner.filter (fun s => !(s matches .word ..)) ++ outer

/-- `FromRattle.arrangementOf` on `layoutShapes`, as an AnTT module that compares it with Rattle's
own `arrangement_of` at `vspa2` (`tests/backend/layout/run.sh` checks it). -/
def layoutChecks : Except String String := do
  let nats := fun (xs : List Nat) => layoutTerm.list (xs.map toString)
  let tag := fun (x : Option Nat) => match x with
    | some k => k + 1
    | none => 0
  let cases ← layoutShapes.zipIdx.mapM fun (s, i) => do
    let a ← s.arrangement
    let n := a.extent.niche
    let want := [[a.extent.size, a.extent.align, a.tagAt, a.tagSize, tag a.untagged],
      if n.count == 0 then [] else [n.at_, n.size, n.first, n.count], a.tags.map tag] ++ a.offsets
    pure [s!"case-{i} : layout {layoutTerm.layoutArgs s} ≡ {layoutTerm.list (want.map nats)}",
          s!"case-{i} = refl", ""]
  pure ("\n".intercalate (["-- Generated by vspa-isel-test (Backend/Test.lean, layoutChecks): do not edit.", "",
    "from LayoutCheck.Fields use flag, inner, layout, nothing, pointer, reference, word",
    "from std.List use [], ◌∷◌", "from std.Path use refl, ◌≡◌", ""] ++ cases.flatten))

/-- Functions of `milestone_aborts` that abort in any case, but only after an effect: they must
be compiled, never taken for a plain abort (`FromRattle.cutAbortingCalls`). -/
def rattleKept : List String := ["app::loop_then_fail", "app::store_then_fail", "app::call_then_fail"]

/-- The program from `dir`, or the refusals. `specialized`: without the checks that a proved program does not need
(`FromRattle.Cx.specialized`); only for a folder that `LoadMir.specializedAt` took. -/
def rattleProgram (dir : String) (specialized : Bool := false) : IO (Except (List String) (Mir.Program × List (String × Nat))) := do
  -- FromRattle's `fuseTemps`, on by default; `RATTLE_FUSE=0` turns it off (docs/BACKEND.md)
  let fuse := (← IO.getEnv "RATTLE_FUSE") != some "0"
  let lines := (← IO.FS.readFile s!"{dir}/functions").splitOn "\n" |>.filter (· ≠ "")
  let fns := lines.map fun l => match l.splitOn " " with
    | id :: path => (id.toNat!, " ".intercalate path)
    | [] => (0, "")
  -- the target the MIR is for (`target`, from stage0's WORK; x86_64 if the folder has none)
  let target ← match FromRattle.Target.parse (← if ← System.FilePath.pathExists s!"{dir}/target"
      then IO.FS.readFile s!"{dir}/target" else pure "x86_64") with
    | .ok t => pure t
    | .error e => return .error [e]
  -- the foreign functions (`<id>.foreign`, listed in `foreign`), each
  -- checked against the proved kernel of its symbol (`FromRattle.foreignOf`); they have no MIR
  let foreignText ← if ← System.FilePath.pathExists s!"{dir}/foreign" then
      IO.FS.readFile s!"{dir}/foreign" else pure ""
  let mut foreigns : List (Nat × Mir.Foreign) := []
  for line in (foreignText.splitOn "\n").filter (· ≠ "") do
    let some id := (line.splitOn " ").head!.toNat? | return .error [s!"foreign: the line {line}"]
    match Antt.parse (← IO.FS.readFile s!"{dir}/{id}.foreign") >>= (FromRattle.foreignOf ·) with
    | .ok g =>
      if (line.splitOn " ").getD 1 "" != g.sym then return .error [s!"foreign {id}: the symbol of {line}"]
      foreigns := foreigns ++ [(id, g)]
    | .error e => return .error [s!"foreign {id}: {e}"]
  let names := FromRattle.namesOf (foreigns.map (·.1)) (fns.map fun (id, path) => (id, symbolOf path))
  let nameOf := fun (id : Nat) (path : String) => (names.lookup id).getD (symbolOf path)
  let fns := fns.filter fun (id, _) => (foreigns.lookup id).isNone
  if !foreigns.isEmpty && (← System.FilePath.pathExists s!"{dir}/axioms-unchecked") then
    IO.println "note: the foreign calls were not checked against a verdict's axioms (vspa-mir.sh)"
  -- the impls whose methods are called (`<id>.impl`, listed in `impls`)
  let implText ← if ← System.FilePath.pathExists s!"{dir}/impls" then
      IO.FS.readFile s!"{dir}/impls" else pure ""
  let implIds := (implText.splitOn "\n").filterMap (·.toNat?)
  let mut impls : FromRattle.Impls := []
  for id in implIds do
    match Antt.parse (← IO.FS.readFile s!"{dir}/{id}.impl") >>= FromRattle.implMethods with
    | .ok ms => impls := impls ++ [(id, ms)]
    | .error e => return .error [s!"impl {id}: {e}"]
  -- the struct types (`<id>.type`, listed in `types`)
  let typeText ← if ← System.FilePath.pathExists s!"{dir}/types" then
      IO.FS.readFile s!"{dir}/types" else pure ""
  let mut types : List (Nat × Antt.T) := []
  for id in (typeText.splitOn "\n").filterMap (·.toNat?) do
    match Antt.parse (← IO.FS.readFile s!"{dir}/{id}.type") with
    | .ok t => types := types ++ [(id, t)]
    | .error e => return .error [s!"type {id}: {e}"]
  -- with `RATTLE_ROOTS=path,…` only those roots and what they call are taken
  let fns ← match ← IO.getEnv "RATTLE_ROOTS" with
    | none => pure fns
    | some rs =>
      let wanted := rs.splitOn ","
      let mut seen : List Nat := []
      let mut todo := (fns.filter fun (_, p) => wanted.contains p).map (·.1)
      while !todo.isEmpty do
        let id := todo.head!
        todo := todo.tail!
        if seen.contains id then continue
        seen := seen ++ [id]
        if let .ok t := Antt.parse (← IO.FS.readFile s!"{dir}/{id}.mir") then
          todo := todo ++ FromRattle.callees impls t
      pure (fns.filter fun (id, _) => seen.contains id)
  -- the parameters each function never reads (for the drop of a `&mut`, FromRattle.slotAddrs)
  let roots := ((← IO.FS.readFile s!"{dir}/roots").splitOn "\n").filterMap (·.toNat?)
  let mut terms : List (Nat × Antt.T) := []
  for (id, path) in fns do
    match Antt.parse (← IO.FS.readFile s!"{dir}/{id}.mir") with
    | .ok t => terms := terms ++ [(id, t)]
    | .error e => return .error [s!"{path}: {e}"]
  -- calls that only abort (Backend/Aborts.lean)
  terms := FromRattle.cutAbortingCalls impls (roots.filter fun id => fns.any (·.1 == id)) terms
  for (id, path) in fns do
    if rattleKept.contains path && (terms.lookup id).isNone then
      return .error [s!"{path}: taken for a plain abort, but it has an effect before"]
  let unread := terms.map fun (id, t) => (id, FromRattle.unreadParams t)
  let mut infos : List FromRattle.FnInfo := []
  let mut errs : List String := []
  let mut params : List (String × Nat) := []
  for (id, path) in fns do
    let some t := terms.lookup id | continue
    match FromRattle.functionWith names impls (nameOf id path) t types unread target foreigns
        (fuse := fuse) (specialized := specialized) with
    | .ok f => infos := infos ++ [f]; params := params ++ [(path, f.fn.params)]
    | .error e => errs := errs ++ [s!"{path}: {e}"]
  -- no struct behind a pointer reaches a foreign function or C (`structEscapes`)
  if errs.isEmpty then
    errs := FromRattle.structEscapes infos ((fns.filter (roots.contains ·.1)).map fun (id, path) => nameOf id path)
  return if errs.isEmpty then .ok (infos.map (·.fn), params) else .error errs

def rattleCase (prog : Mir.Program) (sym : String) (params : Nat)
    (ref : Option (Word → Word → Option Word)) : Case where
  name := s!"rattle_unproved_{sym}"
  ops := (Mir.compile .soft (Mir.live prog sym) sym (List.replicate params .int)).ops
  args := (pairs 1900 |>.take 72).map (fun (x, y) => (x, y &&& 15#32))
  whole := true
  mir := some (prog, sym)
  ref := ref

/-- A case for a Rattle root that computes `k` times what `pf_sum_lo2_sx` computes: `twin(a, b, mem)` writes `a + b` into word 12 of the buffer, calls
the Rattle root and the hand kernel on the buffer, panics if they differ, and returns the root's
result. Expected: `sumLo2Spec` of the buffer, no panic. -/
def twinCase (prog : Mir.Program) (sym : String) (k : Nat := 1) : Case :=
  let g := Mir.sumLo2
  let w : Mir.Fn := { name := "twin", params := 3, locals := 8, body := [
    .assign 3 (.binary .add (L 0) (L 1)),
    .assign 7 (.binary .add (L 2) (K 48)),
    .store .bits32 (L 7) (L 3),
    .call 4 (.fn sym) [L 2],
    .call 5 (.foreign g) [L 2],
    .assign 5 (.binary .multiply (L 5) (K k)),
    .assign 6 (.binary .isEqual (L 4) (L 5)),
    .cond (L 6) [] [.abort],
    .ret (L 4)] }
  let program := prog ++ [w]
  { name := s!"rattle_unproved_{sym}_vs_kernel"
    ops := (Mir.compile .soft (Mir.live program "twin") "twin" [.int, .int, .ptr]).ops
    args := pairs 1950 |>.take 24, memin := pattern, whole := true, checkMem := true
    mir := some (program, "twin")
    ref := some fun a b =>
      let ws := pattern.set 12 (a + b)
      let acc := ws.foldl (fun acc w => acc + (w &&& 0x7FFF#32)) 0#32
      some (BitVec.ofNat 32 k * (acc + acc)) }

/-- `narrow_calls` of `rattle/milestone_narrow`, which takes three pointers and a word. The root alone does not get such arguments: `twin(a, b, mem)` writes `a` and
`a xor b` into the first and the last word of the samples `x` (words 0 to 3 of the buffer), calls the root with `y` in words 4 to 7, `t` in words 8 and 9 and the gain `b & 0x7fff`,
and mixes the four words of `y` into its result. Expected: a copy of the source on the integers, a sample being its value. -/
def narrowCase (prog : Mir.Program) (sym : String) : Case :=
  let mix := fun (k : Nat) => [.assign 6 (.binary .add (L 2) (K (16 + 4 * k))), .assign 6 (.load .bits32 (L 6)),
    bi 5 .multiply (L 5) (K 5), bi 5 .xor (L 5) (L 6)]
  let w : Mir.Fn := { name := "twin", params := 3, locals := 10, body := [
    .store .bits32 (L 2) (L 0), bi 3 .xor (L 0) (L 1), bi 4 .add (L 2) (K 12), .store .bits32 (L 4) (L 3),
    bi 7 .add (L 2) (K 16), bi 8 .add (L 2) (K 32), bi 9 .and (L 1) (K 0x7fff),
    .call 5 (.fn sym) [L 2, L 7, L 8, L 9]] ++ (List.range 4).flatMap mix ++ [.ret (L 5)] }
  let program := prog ++ [w]
  { name := s!"rattle_unproved_{sym}"
    ops := (Mir.compile .soft (Mir.live program "twin") "twin" [.int, .int, .ptr]).ops
    args := pairs 1980 |>.take 40, memin := pattern, whole := true, checkMem := true
    mir := some (program, "twin")
    ref := some fun a b =>
      let ws := (pattern.set 0 a).set 3 (a ^^^ b)
      let half := fun (i : Nat) => ((ws.getD (i / 2) 0#32).toNat / 65536 ^ (i % 2)) % 65536
      let signed := fun (n : Nat) => if n < 32768 then (n : Int) else n - 65536
      let g := (b &&& 0x7fff#32).toNat
      let y := (List.range 8).map fun i => signed (half i) * g / 32768
      let p := y.foldl (fun m v => max m (max v (-v))) 0
      if p + 5 ≥ 32768 then none else
      let q := if p ≤ 5 then (p + 5) % 256 * ((p - 5) % 16) / 4 else -(p + 5)
      let low := (((g + 7) * 3 : Int) % 65536 / 8).toNat ||| (((g - 7) * 4 : Int) % 65536).toNat
      let m := low ^^^ (65535 - g)
      let c := 2 * g + 2 * p + if g > 3 then 1 else 0
      let s := ((List.range 4).map fun i => half (16 + i)).sum % 65536
      let r := BitVec.ofInt 32 (q + m + c + s)
      let word := fun (k : Nat) => BitVec.ofInt 32 (y.getD (2 * k) 0 % 65536 + y.getD (2 * k + 1) 0 % 65536 * 65536)
      some ((List.range 4).foldl (fun r k => r * 5#32 ^^^ word k) r) }

/-- `byte_calls` of `rattle/milestone_bytes`, called in the same way: `a` and `a xor b` are the eight bytes of `x` (words 0 and 1 of the buffer), `y` is in
words 2 and 3, `b` is the four bytes of `z` (word 4), and the gain is `b & 0x7f`. The two words of `y` go into the result. -/
def byteCase (prog : Mir.Program) (sym : String) : Case :=
  let mix := fun (k : Nat) => [.assign 6 (.binary .add (L 2) (K (8 + 4 * k))), .assign 6 (.load .bits32 (L 6)),
    bi 5 .multiply (L 5) (K 5), bi 5 .xor (L 5) (L 6)]
  let w : Mir.Fn := { name := "twin", params := 3, locals := 10, body := [
    .store .bits32 (L 2) (L 0), bi 3 .xor (L 0) (L 1), bi 4 .add (L 2) (K 4), .store .bits32 (L 4) (L 3),
    bi 7 .add (L 2) (K 8), bi 8 .add (L 2) (K 16), .store .bits32 (L 8) (L 1), bi 9 .and (L 1) (K 0x7f),
    .call 5 (.fn sym) [L 2, L 7, L 8, L 9]] ++ (List.range 2).flatMap mix ++ [.ret (L 5)] }
  let program := prog ++ [w]
  { name := s!"rattle_unproved_{sym}"
    ops := (Mir.compile .soft (Mir.live program "twin") "twin" [.int, .int, .ptr]).ops
    args := pairs 1990 |>.take 40, memin := pattern, whole := true, checkMem := true
    mir := some (program, "twin")
    ref := some fun a b =>
      let ofWord := fun (w : Word) => (List.range 4).map fun i => w.toNat / 256 ^ i % 256
      let g := b.toNat % 128
      let y := (ofWord a ++ ofWord (a ^^^ b)).map fun v => v * g / 256
      let shift := fun (c : Nat) => if c ≥ 128 then (c * 2 % 256) ^^^ 7 else c * 2
      let crc := y.foldl (fun c v => (List.range 8).foldl (fun c _ => shift c) (c ^^^ v)) 0
      let level : Int := ((ofWord b).map fun (v : Nat) => (if v < 128 then (v : Int) else (v : Int) - 256)).sum
      let r := BitVec.ofInt 32 (crc * 1024 + level + 2 * g + 231)
      let word := fun (k : Nat) => BitVec.ofNat 32 ((List.range 4).foldl (fun w i => w + y.getD (4 * k + i) 0 * 256 ^ i) 0)
      some ((List.range 2).foldl (fun r k => r * 5#32 ^^^ word k) r) }

/-- The buffers of `firCase`, `(offset, size)` in bytes: sixteen samples, eight taps, sixteen results. -/
def firBufs : List (Nat × Nat) := [(0, 32), (32, 16), (48, 64)]

/-- `fir` of `rattle/milestone_buffers`, which keeps its delay line in an array of its own: `twin(a, b, mem)` writes `a (2k + 1) xor b` into the words of
the samples and `b (2k + 3) xor a` into those of the taps, and mixes the sixteen results. Expected: the sum of taps times samples, with zeros before
the first sample. On the big buffer, since it takes more steps than the short Lean runs have. -/
def firCase (prog : Mir.Program) (sym : String) : Case :=
  let put := fun (at_ k m : Nat) (u v : Nat) => [bi 3 .multiply (L u) (K m), bi 3 .xor (L 3) (L v), bi 4 .add (L 2) (K (at_ + 4 * k)),
    .store .bits32 (L 4) (L 3)]
  let mix := fun (k : Nat) => [bi 6 .add (L 2) (K (48 + 4 * k)), .assign 6 (.load .bits32 (L 6)),
    bi 5 .multiply (L 5) (K 5), bi 5 .xor (L 5) (L 6)]
  let w : Mir.Fn := { name := "twin", params := 3, locals := 9, body :=
    (List.range 8).flatMap (fun k => put 0 k (2 * k + 1) 0 1) ++ (List.range 4).flatMap (fun k => put 32 k (2 * k + 3) 1 0) ++
    [bi 7 .add (L 2) (K 32), bi 8 .add (L 2) (K 48), .call 5 (.fn sym) [L 2, L 7, L 8], .assign 5 (.use (K 0))] ++
    (List.range 16).flatMap mix ++ [.ret (L 5)] }
  let program := prog ++ [w]
  { name := s!"rattle_unproved_{sym}"
    ops := (Mir.compile .soft (Mir.live program "twin") "twin" [.int, .int, .ptr]).ops
    args := pairs 1991 |>.take 24, whole := true
    big := true
    bigBufs := firBufs
    mir := some (program, "twin")
    ref := some fun a b =>
      let half := fun (w : Word) (i : Nat) => let n := w.toNat / 65536 ^ (i % 2) % 65536; if n < 32768 then (n : Int) else n - 65536
      let x := fun (i : Nat) => half (a * BitVec.ofNat 32 (2 * (i / 2) + 1) ^^^ b) i
      let tap := fun (i : Nat) => half (b * BitVec.ofNat 32 (2 * (i / 2) + 3) ^^^ a) i
      let y := fun (i : Nat) => ((List.range 8).map fun k => if k ≤ i then x (i - k) * tap k else 0).sum
      some ((List.range 16).foldl (fun r i => r * 5#32 ^^^ BitVec.ofInt 32 (y i)) 0#32) }

/-- `header` of `rattle/milestone_buffers` with `a`, `b` and `a xor b`: seven bytes in an array of its own, and their CRC-8. -/
def headerCase (prog : Mir.Program) (sym : String) : Case :=
  let w : Mir.Fn := { name := "twin", params := 2, locals := 4, body := [
    bi 2 .xor (L 0) (L 1), .call 3 (.fn sym) [L 0, L 1, L 2], .ret (L 3)] }
  let program := prog ++ [w]
  { name := s!"rattle_unproved_{sym}"
    ops := (Mir.compile .soft (Mir.live program "twin") "twin" [.int, .int]).ops
    args := pairs 1992 |>.take 60, whole := true
    mir := some (program, "twin")
    ref := some fun a b =>
      let byte := fun (w : Word) (i : Nat) => w.toNat / 256 ^ i % 256
      let shift := fun (c : Nat) => if c ≥ 128 then (c * 2 % 256) ^^^ 7 else c * 2
      let bytes := [byte a 0, byte b 0, byte b 1, byte b 2, byte (a ^^^ b) 0, byte (a ^^^ b) 1, 0]
      some (BitVec.ofNat 32 (bytes.foldl (fun c v => (List.range 8).foldl (fun c _ => shift c) (c ^^^ v)) 0)) }

/-- `for i < n { body }` with `i` in local `i` and the test in local `f`. -/
def forBelow (i f : Nat) (n : Mir.Operand) (body : List Mir.Stmt) : List Mir.Stmt :=
  [.assign i (.use (K 0)),
   .block [.loop ([bi f .isLess (L i) n, .cond (L f) [] [.exit 1]] ++ body ++
     [bi i .add (L i) (K 1)])]]

/-! ### Filling a stack array by lines (Fill.lean) -/

section
open Mir

/-- `filler n k`: an array of `n` words `k` from a line on, with `a` in the word before it and `b` in
the word after it, all three read back. The result also has the loop's own locals after the loop.
`mask`, `zero` and `one` are the loop's constants (the negative tests change them). -/
def fillerFn (n : Nat) (k : Word) (mask : Word := 0xFFFFFF80#32) (zero : Word := 0#32) : Mir.Fn :=
  { name := "filler", params := 2, locals := n + 90, body := [
      .assign 3 (.addrOf (n + 89)), bi 3 .add (L 3) (K 252), bi 3 .and (L 3) (.const mask),
      bi 5 .subtract (L 3) (K 4), .store .bits32 (L 5) (L 0),
      bi 6 .add (L 3) (K (4 * n)), .store .bits32 (L 6) (L 1),
      .assign 7 (.use (.const k)), .assign 8 (.use (L 7)), .assign 9 (.use (.const zero)),
      .block [.loop (FillLoop.body ⟨3, 8, 9, 10, 11, 12, n⟩)],
      bi 13 .add (L 9) (L 10), bi 13 .add (L 13) (L 11), bi 13 .add (L 13) (L 12),
      bi 13 .subtract (L 13) (L 3),
      .assign 14 (.use (K 0))] ++
      forBelow 15 16 (K (n + 2)) [bi 17 .shiftLeft (L 15) (K 2), bi 17 .add (L 5) (L 17),
        .assign 18 (.load .bits32 (L 17)), bi 14 .multiply (L 14) (K 3), bi 14 .add (L 14) (L 18)] ++
      [bi 14 .xor (L 14) (L 13), .ret (L 14)] }

/-- What it returns: the words in order, each time times 3, and the loop's locals. -/
def fillerRef (n : Nat) (k a b : Word) : Word :=
  let ws := a :: List.replicate n k ++ [b]
  ws.foldl (fun acc w => acc * 3#32 + w) 0#32 ^^^ BitVec.ofNat 32 (n + 8 * (n - 1))

/-- With the pass, and one without it: the same results. -/
def fillCases : List Case :=
  [(64, 0#32, true), (64, 0#32, false), (96, 0x12345678#32, true), (160, 0xFFFFFFFF#32, true)].map
    fun (n, k, on) =>
      let f := fillerFn n k
      { stackCase s!"{if on then "fill" else "nofill"}_{n}" [if on then f.fill else f] "filler" [(1, 2), (0xFFFFFFFF, 0x80008000)]
          (fun _ _ => false) with ref := some fun a b => some (fillerRef n k a b) }

end

/-- The `bitrev` twin's buffers on the big buffer (bytes): the root's `dst`, the hand kernel's
`dst`, `src`; 1024 words each. -/
def bitrevAt : Nat × Nat × Nat := (0, 4096, 8192)

def bitrevBufs : List (Nat × Nat) :=
  let (dst, kdst, src) := bitrevAt
  [(dst, 4096), (kdst, 4096), (src, 4096)]

/-- A case for a Rattle root `bitrev(dst, src)` against the proved `pf_bitrev_sx`, on the big
buffer `B` (aligned to 2048 half-words, so the hand kernel's precondition holds):
`twin(a, b, B)` fills `src = B + 8192` (bytes) with `src[i] = a i ^ b`, calls the root with
`dst = B` and the hand kernel with `dst = B + 4096`, compares all 1024 words and panics at the
first difference, and returns `dst[1]`. Expected: `src[512] = 512 a ^ b` (`rev10 512 = 1`), no
panic. With `flip`, the negative control: one bit of `src[7]` flips between the two calls, so the
compare must find the difference and panic. -/
def bitrevTwin (flip : Bool) (prog : Mir.Program) (sym : String) : Case :=
  -- the root's `dst` is `B` itself (`bitrevAt.1 = 0`)
  let (_, kdst, src) := bitrevAt
  let body := [bi 6 .add (L 2) (K src), bi 7 .add (L 2) (K kdst)] ++
    forBelow 3 9 (K 1024) [bi 4 .multiply (L 3) (L 0), bi 4 .xor (L 4) (L 1),
      bi 5 .shiftLeft (L 3) (K 2), bi 5 .add (L 6) (L 5), .store .bits32 (L 5) (L 4)] ++
    [.call 4 (.fn sym) [L 2, L 6]] ++
    (if flip then [bi 5 .add (L 6) (K 28), .assign 4 (.load .bits32 (L 5)),
                   bi 4 .xor (L 4) (K 1), .store .bits32 (L 5) (L 4)] else []) ++
    [.call 4 (.foreign Mir.bitrev) [L 7, L 6]] ++
    forBelow 3 9 (K 1024) [bi 5 .shiftLeft (L 3) (K 2),
      bi 4 .add (L 2) (L 5), .assign 4 (.load .bits32 (L 4)),
      bi 5 .add (L 7) (L 5), .assign 5 (.load .bits32 (L 5)),
      bi 9 .isEqual (L 4) (L 5), .cond (L 9) [] [.abort]] ++
    [bi 8 .add (L 2) (K 4), .assign 8 (.load .bits32 (L 8)), .ret (L 8)]
  let w : Mir.Fn := { name := "twin", params := 3, locals := 10, body }
  let program := prog ++ [w]
  { name := s!"rattle_unproved_{sym}_vs_kernel{if flip then "_flipped" else ""}"
    ops := (Mir.compile .soft (Mir.live program "twin") "twin" [.int, .int, .ptr]).ops
    args := (1#32, 0#32) :: (pairs (if flip then 1961 else 1960)).take (if flip then 1 else 2)
    whole := true
    big := true
    bigBufs := bitrevBufs
    mir := some (program, "twin")
    ref := some fun a b => if flip then none else some ((512#32 * a) ^^^ b) }

/-- Offsets (bytes) of source and destination for the copied lines: apart, touching, overlapping, the same, and off a line. -/
def linesArgs : List (Nat × Nat) :=
  [(0, 1024), (0, 256), (256, 0), (2048, 128), (0, 128), (128, 0), (512, 512), (4, 1024), (0, 1028), (4, 1028), (64, 1024),
   (0, 260), (1024, 1152), (3840, 3584)]

/-- 64 words copied by a loop as `FromRattle` writes it, from `B + a` to `B + b`, and a hash of the 1024 words of the buffer. With
`lines` after the pass of CopyLoop.lean: the kernel copies where both addresses start a line and the arrays lie apart, else the
loop, whose result shows where they overlap. -/
def linesCase (lines : Bool) : Case :=
  let body := [bi 3 .add (L 2) (L 0), bi 4 .add (L 2) (L 1)] ++
    forBelow 5 6 (K 1024) [bi 7 .multiply (L 5) (K 0x9E3779B1), bi 7 .xor (L 7) (K 0x80008000), bi 8 .shiftLeft (L 5) (K 2),
      bi 8 .add (L 2) (L 8), .store .bits32 (L 8) (L 7)] ++
    [.assign 5 (.use (K 0)), .block [.loop (Mir.CopyLoop.body ⟨4, 3, 5, 6, 7, 8, 9, 64⟩)], bi 10 .xor (L 9) (L 7), bi 10 .add (L 10) (L 8)] ++
    [bi 10 .subtract (L 10) (L 4)] ++
    forBelow 5 6 (K 1024) [bi 8 .shiftLeft (L 5) (K 2), bi 8 .add (L 2) (L 8), .assign 7 (.load .bits32 (L 8)),
      bi 10 .multiply (L 10) (K 31), bi 10 .add (L 10) (L 7)] ++ [.ret (L 10)]
  let prog : Mir.Program := [{ name := "lines", params := 3, locals := 11, body }]
  let prog := if lines then prog.copyLines else prog
  { name := s!"copied_{if lines then "lines" else "words"}"
    ops := (Mir.compile .soft prog "lines" [.int, .int, .ptr]).ops
    args := linesArgs.map fun (a, b) => (BitVec.ofNat 32 a, BitVec.ofNat 32 b)
    whole := true
    big := true
    bigBufs := [(0, 4096)]
    mir := some (prog, "lines")
    ref := some fun a b => Id.run do
      let mut m := (Array.range 1024).map fun i => (BitVec.ofNat 32 i * 0x9E3779B1#32) ^^^ 0x80008000#32
      for j in List.range 64 do m := m.set! (b.toNat / 4 + j) m[a.toNat / 4 + j]!
      let last := m[b.toNat / 4 + 63]!
      return some (m.foldl (fun h w => h * 31#32 + w) ((last ^^^ 252#32) + 252#32)) }

/-- The source words of the copy twin: `a i ^ b`, with a top half `0x8000` in every 4th word, a
low half `0x8000` at `i ≡ 1 (mod 8)` and both at `i ≡ 2 (mod 16)` (the halves `copy_half`
treats apart). -/
def copySrc (a b : Word) (i : Nat) : Word :=
  let iw := BitVec.ofNat 32 i
  let t := (a * iw) ^^^ b
  let t := if i % 4 = 0 then (t &&& 0xFFFF#32) ||| 0x80000000#32 else t
  let t := if i % 8 = 1 then (t &&& 0xFFFF0000#32) ||| 0x8000#32 else t
  if i % 16 = 2 then 0x80008000#32 else t

/-- The `copy_lines` twin's buffers on the big buffer (bytes): `x` (up to 8 lines, and the 5
lines the hand kernel reads past it), the root's `y`, the hand kernel's `y` (up to 8 lines). -/
def copyAt : Nat × Nat × Nat := (0, 2048, 4096)

def copyBufs : List (Nat × Nat) :=
  let (x, y, ky) := copyAt
  [(x, 13 * 128), (y, 8 * 128), (ky, 8 * 128)]

/-- A case for the Rattle root `copy_lines(y, x, n)` (slices `y`, `x` as pointer and length)
against the proved `pf_copy_sx(y, x, n)`, on the big buffer `B`: `twin(a, b, B)` takes
`n = (a & 7) + 1` lines, fills `x = B` with `copySrc`, calls the root with `y = B + 2048`
(bytes) and the hand kernel with `y = B + 4096` (both line aligned, `x` with the 5 lines the
kernel reads past it), compares the `32 n` words and panics at the first difference, and
returns the last word. Expected: `copyWord` of the last source word, no panic. With `wrongN`, the
negative control: the root gets `n + 1` for slices of `32 n` words, so its index `32 n` is out
of range, and it must panic (before it reads or writes there); the hand kernel is not called. -/
def copyTwin (wrongN : Bool) (prog : Mir.Program) (sym : String) : Case :=
  let fill := forBelow 3 11 (L 10) [bi 4 .multiply (L 3) (L 0), bi 4 .xor (L 4) (L 1),
    bi 5 .and (L 3) (K 3), bi 11 .isEqual (L 5) (K 0),
    .cond (L 11) [bi 4 .and (L 4) (K 0xFFFF), bi 4 .or (L 4) (K 0x80000000)] [],
    bi 5 .and (L 3) (K 7), bi 11 .isEqual (L 5) (K 1),
    .cond (L 11) [bi 4 .and (L 4) (K 0xFFFF0000), bi 4 .or (L 4) (K 0x8000)] [],
    bi 5 .and (L 3) (K 15), bi 11 .isEqual (L 5) (K 2),
    .cond (L 11) [.assign 4 (.use (K 0x80008000))] [],
    bi 5 .shiftLeft (L 3) (K 2), bi 5 .add (L 6) (L 5), .store .bits32 (L 5) (L 4)]
  -- `x` is `B` itself (`copyAt.1 = 0`)
  let (_, y, ky) := copyAt
  let body := [.assign 6 (.use (L 2)), bi 7 .add (L 2) (K y), bi 8 .add (L 2) (K ky),
      bi 9 .and (L 0) (K 7), bi 9 .add (L 9) (K 1), bi 10 .shiftLeft (L 9) (K 5)] ++ fill ++
    (if wrongN then
      [bi 13 .add (L 9) (K 1), .call 4 (.fn sym) [L 7, L 10, L 6, L 10, L 13], .ret (K 0)]
    else
      [.call 4 (.fn sym) [L 7, L 10, L 6, L 10, L 9], .call 4 (.foreign Mir.copy) [L 8, L 6, L 9]] ++
      forBelow 3 11 (L 10) [bi 5 .shiftLeft (L 3) (K 2),
        bi 4 .add (L 7) (L 5), .assign 4 (.load .bits32 (L 4)),
        bi 5 .add (L 8) (L 5), .assign 5 (.load .bits32 (L 5)),
        bi 11 .isEqual (L 4) (L 5), .cond (L 11) [] [.abort]] ++
      [bi 12 .shiftLeft (L 10) (K 2), bi 12 .add (L 7) (L 12), bi 12 .subtract (L 12) (K 4),
       .assign 12 (.load .bits32 (L 12)), .ret (L 12)])
  let w : Mir.Fn := { name := "twin", params := 3, locals := 14, body }
  let program := prog ++ [w]
  { name := s!"rattle_unproved_{sym}_vs_kernel{if wrongN then "_wrong_n" else ""}"
    ops := (Mir.compile .soft (Mir.live program "twin") "twin" [.int, .int, .ptr]).ops
    args := (1#32, 0#32) :: (pairs (if wrongN then 1971 else 1970)).take (if wrongN then 1 else 5)
    whole := true
    big := true
    bigBufs := copyBufs
    mir := some (program, "twin")
    ref := some fun a b =>
      let n := (a &&& 7#32).toNat + 1
      if wrongN then none else some (Vspa.Proofs.copyWord (copySrc a b (32 * n - 1))) }

/-- The derived extents equal the hand values they replace. -/
example : bufsEnd bitrevBufs = 12288 ∧ bufsEnd copyBufs = 5120 ∧ bitrevAt.1 = 0 ∧ copyAt.1 = 0 := by decide

/-- A case for `sum_slice(xs)` on the first `b & 31` words of the buffer: `twin(a, b, mem)` calls it
with a slice (pointer and length, two words), or with all 32 words where `a` is odd. -/
def sliceCase (prog : Mir.Program) (sym : String) : Case :=
  let w : Mir.Fn := { name := "twin", params := 3, locals := 5, body := [
    .assign 3 (.binary .and (L 1) (K 31)),
    .assign 4 (.binary .and (L 0) (K 1)),
    .cond (L 4) [.assign 3 (.use (K 32))] [],
    .call 4 (.fn sym) [L 2, L 3],
    .ret (L 4)] }
  let program := prog ++ [w]
  { name := s!"rattle_unproved_{sym}"
    ops := (Mir.compile .soft (Mir.live program "twin") "twin" [.int, .int, .ptr]).ops
    args := (pairs 1960).take 48, memin := pattern, whole := true, checkMem := true
    mir := some (program, "twin")
    ref := some fun a b =>
      let n := if a.toNat % 2 = 1 then 32 else b.toNat % 32
      some ((pattern.take n).foldl (fun acc w => acc + (w &&& 0x7FFF#32)) 0#32) }

/-- A case for a function of tests/translation/chunks on a slice of the first `b & 31` words, for `row` with `a & 7` as the row: `ref` gets the words and the row. -/
def chunkCase (row : Bool) (ref : List Word → Nat → Word) (prog : Mir.Program) (sym : String) : Case :=
  let w : Mir.Fn := { name := "twin", params := 3, locals := 6, body := [
    .assign 3 (.binary .and (L 1) (K 31)),
    .assign 5 (.binary .and (L 0) (K 7)),
    .call 4 (.fn sym) ([L 2, L 3] ++ if row then [L 5] else []),
    .ret (L 4)] }
  let program := prog ++ [w]
  { name := s!"rattle_unproved_{sym}"
    ops := (Mir.compile .soft (Mir.live program "twin") "twin" [.int, .int, .ptr]).ops
    args := [(0#32, 0#32), (0#32, 3#32), (0#32, 4#32), (0#32, 5#32), (6#32, 31#32), (7#32, 31#32), (1#32, 7#32), (1#32, 8#32)] ++ (pairs 1961).take 40
    memin := pattern, whole := true, checkMem := true
    mir := some (program, "twin")
    ref := some fun a b => some (ref (pattern.take (b.toNat % 32)) (a.toNat % 8)) }

/-- The sum of the low halves of two of the words, or 0 if there aren't `n`. -/
def lowPair (xs : List Word) (n i j : Nat) : Word := if xs.length < n then 0#32 else (xs.getD i 0#32 &&& 0xFFFF#32) + (xs.getD j 0#32 &&& 0xFFFF#32)

/-- A case for `sum_range(n)`, with `n` below 1024. -/
def rangeCase (prog : Mir.Program) (sym : String) : Case :=
  { rattleCase prog sym 1 (some fun n _ =>
      some ((List.range n.toNat).foldl (fun acc i => acc + BitVec.ofNat 32 (i % 256)) 0#32)) with
    args := [0, 1, 2, 3, 255, 256, 257, 1023].map fun n => (BitVec.ofNat 32 n, 0#32) }

/-- Rattle roots that compute what a proved hand-written kernel computes, and their cases. -/
def rattleTwins : List (String × (Mir.Program → String → List Case)) :=
  [("app::kernels::sum_lo2_indexed", fun p s => [twinCase p s]),
   -- `milestone_loops`: `for` over an array, a slice and a range (specialized MIR), and by index
   ("app::sum_lo2", fun p s => [twinCase p s]), ("app::sum_index", fun p s => [twinCase p s]),
   ("app::sum_slice", fun p s => [sliceCase p s]), ("app::sum_range", fun p s => [rangeCase p s]),
   ("app::sum_front", fun p s => [chunkCase false (fun xs _ => lowPair xs 4 0 3) p s]),
   ("app::sum_split", fun p s => [chunkCase false (fun xs _ => if xs.length < 4 then 0#32 else (xs.getD 3 0#32 &&& 0xFFFF#32) + BitVec.ofNat 32 (xs.length - 4)) p s]),
   ("app::row", fun p s => [chunkCase true (fun xs i => lowPair xs (4 * i + 4) (4 * i + 1) (4 * i + 2)) p s]),
   ("app::narrow_calls", fun p s => [narrowCase p s]),
   ("app::byte_calls", fun p s => [byteCase p s]),
   ("app::fir", fun p s => [firCase p s]), ("app::header", fun p s => [headerCase p s]),
   ("app::kernels::bitrev", fun p s => [bitrevTwin false p s, bitrevTwin true p s]),
   ("app::kernels::copy_lines", fun p s => [copyTwin false p s, copyTwin true p s])]

/-- The checked-in MIR folders the test takes without `RATTLE_MIR` (written by `vspa-mir.sh` from
`rattle/milestone_*`, TARGET=vspa2). The first holds the function of every proof literal; the
others cover enums, structs, enums behind references, stack arrays in called functions, narrow integers (half-words and bytes), stack arrays of
them, and arrays given by their elements. -/
def rattleFixtures : List String :=
  ["kernels", "enums", "structs", "enum_refs", "arrays", "lines", "narrow", "bytes", "buffers", "lists", "helpers"].map ("tests/translation/mir/" ++ ·)

def rattleCases (dir : String) (specialized : Bool) (prog : Mir.Program) : IO (List Case) := do
  let roots := ((← IO.FS.readFile s!"{dir}/roots").splitOn "\n").filterMap fun l => l.toNat?
  let lines := (← IO.FS.readFile s!"{dir}/functions").splitOn "\n" |>.filter (· ≠ "")
  let pathOf := fun (id : Nat) => (lines.findSome? fun l => match l.splitOn " " with
    | i :: p => if i.toNat? == some id then some (" ".intercalate p) else none
    | [] => none).getD ""
  let mut out : List Case := []
  -- a twin is any compiled function with a hand kernel to compare with, root or callee
  for (path, g) in rattleTwins do
    if prog.any (·.name == symbolOf path) then out := out ++ g prog (symbolOf path)
  for id in roots do
    let path := pathOf id
    let sym := symbolOf path
    if (rattleTwins.lookup path).isSome then continue
    if let some f := prog.find? (·.name == sym) then
      if f.params ≤ 2 then
        let c := rattleCase prog sym f.params (rattleRefs.lookup path)
        let c := match rattleLong.lookup path with
          | some n => { c with big := true, args := (1#32, 2#32) :: ((pairs 1950).drop 64).take (n - 1) }
          | none => c
        -- `m * 16 + b` panics inside the function, with its registers in use: these 16 of 80 inputs (the harness takes 128)
        let c := if path != "app::mode_code" then c else
          let as := (List.range 10).map (BitVec.ofNat 32) ++ [31#32, 32#32, 33#32, 0x7FFFFFFF#32, 0x80000000#32, 0xFFFFFFFF#32]
          { c with args := c.args.take 48 ++ as.flatMap fun a => [0#32, 1#32, 5#32, 40#32, 0xFFFFFFFF#32].map (a, ·) }
        out := out ++ [c]
  -- these expect the panic of a bounds check, which specialized MIR need not have
  let (skip, keep) := out.partition fun c => specialized && c.name.endsWith "_wrong_n"
  for c in skip do IO.println s!"SKIPPED {c.name}: {dir} is specialized MIR, without bounds checks"
  return keep

/-! ## Scalar forms of compiled code (docs/PACK.md: the packer's `scalarForms`)

Each form's meaning and latency against the ISS: a value case over many inputs, and latency cases
that read the result `k` ops after the op (the model says which value that read sees). `k` is the
first op that sees a load's or a divider's result: one op earlier is a hazard, which the gate's
`vspa-check --strict` refuses. (The ISS agreed with the model there too, the old value: `div.s`,
`mod.s` at 6, `ldh.s [a]`, `ldh [a]+k`, `ldh`/`ldh.s [sp-k]` at 3, 2026-12-22.) -/

/-- `sp` onto the buffer's half-word 32 (`g6` keeps the old one; caller-saved, as the harness
needs `g8`–`g11` kept), the ops, `sp` back. -/
def onBufSp (ops : List Op) : List Op :=
  [.fromSp 6, .fromA 5 0, .alui .add 5 5 32#32, .toSp 5] ++ ops ++ [.toSp 6]

/-- `pre`, then `op`, then the read `rd` at distance `k` (`k − 1` ops in between). -/
def atDist (pre : List Op) (op : Op) (k : Nat) (rd : List Op) : List Op :=
  pre ++ [op] ++ nops (k - 1) ++ rd

/-- A form case: `mem` compares the buffer instead of the result. -/
def fc (name : String) (ops : List Op) (args : List (Word × Word))
    (memin : List Word := List.replicate memWords 0#32) (mem : Bool := false) : Case :=
  { name, ops, args, memin, checkMem := mem, ignoreResult := mem }

def formCases : List Case := Id.run do
  let mut out : List Case := []
  -- `div.s` / `mod.s`, every pair (zero divisors and `0x80000000 / −1` included)
  for (o, nm) in [(Alu.divs, "divs"), (.mods, "mods")] do
    out := out ++ [fc s!"form_{nm}" ([.alu o 0 0 1] ++ nops 6) (pairs 900)]
    for k in [7] do
      out := out ++ [fc s!"form_{nm}_lat{k}"
        (atDist [.mvi 3 0x55#32] (.alu o 3 0 1) k [.mv 0 3])
        ((pairs 901).filter (fun (_, y) => y != 0))]
  -- `cmp g, n` and `mv.<c> g, n` (the conditions with that form)
  for c in [Cond.eq, .ne, .lt, .le, .gt, .ge, .lo, .ls, .hi, .hs] do
    for v in [0#32, 7#32, 0x80000000#32, 0xFFFFFFFF#32] do
      out := out ++ [fc s!"form_cmpi_{c.name}_{v.toNat}"
        [.mvi 2 2#32, .cmpi 0 v, .nop, .mvci c 2 1#32, .mv 0 2] (pairs 910)]
  -- the flags of `cmp g, n` from the second op after it (`cmp g0, g0` before: eq holds)
  for k in [1, 2] do
    out := out ++ [fc s!"form_cmpi_lat{k}"
      (atDist [.mvi 2 2#32, .cmp 0 0, .nop, .nop] (.cmpi 0 0x12345#32) k [.mvci .eq 2 1#32, .mv 0 2])
      (pairs 911)]
  -- `or g, n` (tied)
  for v in [0#32, 0xF0#32, 0x80000001#32] do
    out := out ++ [fc s!"form_ori_{v.toNat}" [.aluT .or 0 v] (pairs 920)]
  -- Several constants in one case (the linker does not take a program with a hundred cases more): `g3 = 5 * g3 + result` after each, so that no error hides another.
  let many (rs : List (Alu × Word)) : List Op :=
    [.mvi 3 0] ++ (rs.map fun (o, v) => [.alui o 2 0 v] ++ nops 3 ++ [.alui .mpy 3 3 5] ++ nops 3 ++ [.alu .add 3 3 2] ++ nops 3).flatten ++ [.mv 0 3]
  let sum (rs : List Word) : Word := rs.foldl (fun a r => 5 * a + r) 0
  -- `op g, g, n` with constants of every size, against the operator on words
  let wide := [0x7FFF#32, 0x8000#32, 0xFFFF#32, 0x10000#32, 0x01010101#32, 0x7FFFFFFF#32, 0x80000000#32, 0xEDB88320#32, 0xFFFFFFFF#32]
  for (op, o) in [(Binary.add, Alu.add), (.subtract, .sub), (.multiply, .mpy), (.and, .and), (.xor, .xor)] do
    out := out ++ [{ fc s!"form_wide_{(repr op).pretty.splitOn "." |>.getLast!}" (many (wide.map fun v => (o, v))) (pairs 930) with
      spec := some fun x _ => sum (wide.map (apply op x)) }]
  -- what a division by a power of two becomes, against the division
  for b in List.range 4 do
    let ks := (List.range 8).map (8 * b + ·)
    out := out ++ [{ fc s!"form_shifted_div_{8 * b}" (many (ks.map fun k => (.sr, BitVec.ofNat 32 k))) (pairs 940) with
        spec := some fun x _ => sum (ks.map fun k => apply .divide x (1#32 <<< k)) },
      { fc s!"form_shifted_rem_{8 * b}" (many (ks.map fun k => (.and, (1#32 <<< k) - 1#32))) (pairs 941) with
        spec := some fun x _ => sum (ks.map fun k => apply .remainder x (1#32 <<< k)) }]
  out := out ++ [fc "form_ori_lat1" [.mv 3 0, .aluT .or 3 0xF0#32, .mv 0 3] (pairs 921)]
  -- `ldh.s g, [a+n]`: every half-word of the buffer (`a1` = buffer + g0)
  let ptr : List Op := [.fromA 2 0, .alu .add 2 2 0, .toA 1 2]
  let halves := (List.range (2 * memWords)).map fun k => (BitVec.ofNat 32 k, 0#32)
  out := out ++ [fc "form_ldhs" (ptr ++ [.ldhs 0 1 0] ++ nops 3) halves pattern]
  for k in [4] do
    out := out ++ [fc s!"form_ldhs_lat{k}"
      (atDist (ptr ++ [.mvi 3 0x55#32]) (.ldhs 3 1 1) k [.mv 0 3]) (halves.take 8) pattern]
  -- post-modify `ld`/`ldh gD, [aB]+k` and `st`/`sth [aB]+k, gS`: the access at `aB`, and the
  -- next op sees `aB + k` (as a value and as an address)
  let evens := (List.range 28).map fun k => (BitVec.ofNat 32 (2 * k), BitVec.ofNat 32 (7919 * k + 3))
  out := out ++ [
    fc "form_ldpost" (ptr ++ [.ldPost 0 1 2] ++ nops 3) evens pattern,
    fc "form_ldhpost" (ptr ++ [.ldhPost 0 1 1] ++ nops 3) halves pattern,
    fc "form_ldhspost" (ptr ++ [.ldhsPost 0 1 1] ++ nops 3) halves pattern,
    fc "form_ldpost_a" (ptr ++ [.fromA 4 1, .ldPost 3 1 6, .fromA 0 1, .alu .sub 0 0 4]) evens pattern,
    -- a step leaves bits 0 to 19 of the sum (`stepA`); the store has only bit 31 set, which no model counts, so that it hits the buffer
    fc "form_ldpost_cut" (ptr ++ [.fromA 4 1, .mvi 5 0xFFF00000#32, .alu .add 5 5 4, .toA 1 5, .nop, .ldPost 3 1 6, .fromA 0 1, .alu .sub 0 0 4]) evens pattern,
    fc "form_stpost_cut" (ptr ++ [.fromA 4 1, .mvi 5 0x80000000#32, .alu .add 5 5 4, .toA 1 5, .nop, .stPost 1 6 0, .fromA 0 1, .alu .sub 0 0 4]) evens pattern,
    fc "form_ldhpost_addr" (ptr ++ [.ldhPost 3 1 2, .ld 0 1 0] ++ nops 3) evens pattern,
    fc "form_ldhspost_addr" (ptr ++ [.ldhsPost 3 1 2, .ld 0 1 0] ++ nops 3) evens pattern,
    fc "form_stpost" (ptr ++ [.stPost 1 2 1, .st 1 0 0]) evens pattern true,
    fc "form_sthpost" (ptr ++ [.sthPost 1 1 1, .sth 1 0 0]) (halves.take 62) pattern true,
    fc "form_stpost_a" (ptr ++ [.fromA 4 1, .sthPost 1 5 1, .fromA 0 1, .alu .sub 0 0 4]) evens pattern]
  for k in [4] do
    out := out ++ [fc s!"form_ldhpost_lat{k}"
      (atDist (ptr ++ [.mvi 3 0x55#32]) (.ldhPost 3 1 1) k [.mv 0 3]) (halves.take 8) pattern,
      fc s!"form_ldhspost_lat{k}"
      (atDist (ptr ++ [.mvi 3 0x55#32]) (.ldhsPost 3 1 1) k [.mv 0 3]) (halves.take 8) pattern]
  -- `[aB+gI]`: the value, the latency, and that `aB` and `gI` are read in the bundle of the access: right behind their own writes, and a write
  -- of either in the next bundle comes too late
  let words := (List.range 28).map fun k => (BitVec.ofNat 32 k, BitVec.ofNat 32 (7919 * k + 3))
  let loads : List (String × (G → A → G → Op) × List (Word × Word)) :=
    [("ldx", Op.ldx, evens), ("ldx2", Op.ldx2, words), ("ldhx", Op.ldhx, halves.take 60), ("ldhsx", Op.ldhsx, halves.take 60)]
  for (nm, ld, at_) in loads do
    out := out ++ [
      -- in one case, for the linker (as `many`): far from every write, right behind both writes, with both overwritten behind
      fc s!"form_{nm}" ([.mvi 5 1, .fromA 6 0, .alui .sub 6 6 2, .toA 2 6] ++ nops 2 ++ [ld 7 0 0, .nop, .toA 1 6, .alui .add 0 0 0, ld 4 1 0, .mvi 0 0, .toA 1 5] ++ nops 4 ++
          [.alui .mpy 7 7 5] ++ nops 3 ++ [.alu .add 0 7 4]) (at_.drop 2) pattern,
      fc s!"form_{nm}_lat4" (atDist [.mvi 3 0x55#32] (ld 3 0 0) 4 [.mv 0 3]) (at_.take 8) pattern]
  -- the sum of base and index beyond 2^32, and `.x2` of an index with its top bit set
  out := out ++ [
    fc "form_idx_wrap" ([.fromA 2 0, .alui .add 2 2 64, .toA 1 2, .alui .sub 3 0 64, .ldx 4 1 3, .mvi 6 0x80000000#32, .alui .sr 5 0 1, .alu .add 5 5 6, .ldx2 5 0 5] ++
      nops 3 ++ [.alui .mpy 4 4 5] ++ nops 3 ++ [.alu .add 0 4 5]) evens pattern,
    -- the store, with the index right behind its write and overwritten behind the store, and a load of it at once
    fc "form_sthx" ([.alui .add 2 0 1, .sthx 0 2 1, .mvi 2 0, .alui .add 2 0 1, .ldhx 0 0 2] ++ nops 3) (halves.take 60) pattern true,
    fc "form_stx2" ([.alui .add 2 0 1, .stx2 0 2 1, .mvi 2 0, .alui .add 2 0 1, .ldx2 0 0 2] ++ nops 3) words pattern true,
    -- an index with its top bit set
    fc "form_stx2_wrap" ([.mvi 6 0x80000000#32, .alu .add 5 0 6, .stx2 0 5 1, .ldx2 0 0 0] ++ nops 3) words pattern true]
  -- `ldh` / `ldh.s` / `sth gS` / `st aS` at `[sp−k]`, `sp` on the buffer
  for k in [1, 2, 5, 32] do
    out := out ++ [
      fc s!"form_ldhsp_{k}" (onBufSp ([.ldhSp 0 k] ++ nops 3)) ((pairs 930).take 4) pattern,
      fc s!"form_ldhssp_{k}" (onBufSp ([.ldhsSp 0 k] ++ nops 3)) ((pairs 931).take 4) pattern,
      fc s!"form_sthsp_{k}" (onBufSp [.sthSp k 1]) (pairs 932) pattern true,
      fc s!"form_stspa_{k}" (onBufSp [.toA 3 1, .stSpA k 3]) (pairs 933) pattern true]
  for k in [4] do
    out := out ++ [
      fc s!"form_ldhsp_lat{k}" (onBufSp (atDist [.mvi 3 0x55#32] (.ldhSp 3 3) k [.mv 0 3]))
        ((pairs 934).take 2) pattern,
      fc s!"form_ldhssp_lat{k}" (onBufSp (atDist [.mvi 3 0x55#32] (.ldhsSp 3 3) k [.mv 0 3]))
        ((pairs 935).take 2) pattern]
  -- `st [sp−k], aS` then a load of it at once
  out := out ++ [fc "form_stspa_ld" (onBufSp ([.toA 3 1, .stSpA 7 3, .ldSp 0 7] ++ nops 3))
    (pairs 936) pattern]
  -- `mv a, a`: the value, and the next op sees it (as a value and as an address)
  out := out ++ [
    fc "form_mva" [.toA 4 0, .toA 3 1, .mvA 4 3, .fromA 0 4] (pairs 940),
    fc "form_mva_addr" ([.mvA 5 0, .ld 0 5 3] ++ nops 3) ((pairs 941).take 4) pattern]
  -- `mv g, sym` / `mv a, sym`: the buffer's symbol is its half-word address (`a0` of the call)
  out := out ++ [
    fc "form_mvsym" [.mvSym 2 "_g_mem" (BitVec.ofNat 32 memBase), .fromA 3 0, .alu .sub 0 2 3]
      ((pairs 950).take 4),
    fc "form_mvsyma" ([.mvSymA 5 "_g_mem" (BitVec.ofNat 32 memBase), .ld 0 5 3] ++ nops 3)
      ((pairs 951).take 4) pattern]
  return out

/-- Words of an array by their index (`Rvalue.elem`, docs/BACKEND.md): `state = table[(state ^ s) & 31]` for 8 symbols `s` of 4 bits in `b`, with the
buffer as the table, as the front end gives it; `indexed`: behind the passes that make `ld.x2` of the load, and put the table's address in an `a` register. -/
def stateFn : Mir.Fn := { name := "table", params := 3, locals := 11, body :=
  [.assign 3 (.use (L 1))] ++ forBelow 4 5 (K 8) [bi 6 .and (L 3) (K 15), bi 3 .shiftRight (L 3) (K 4), bi 7 .xor (L 0) (L 6), bi 7 .and (L 7) (K 31),
    bi 8 .shiftLeft (L 7) (K 2), bi 8 .add (L 2) (L 8), .assign 0 (.load .bits32 (L 8))] ++ [.ret (L 0)] }

def stateIndexed : Mir.Program := (Mir.Program.indexes [stateFn]).con

-- the passes do what the case is there for
example : (stateIndexed.map fun f => ((MirShow.showFn f).splitOn "(.elem (.loc 8) (.loc 7))").length) = [2] := by native_decide

/-- An index that is a constant, one that is the target too, and one whose top bits get lost: `4 * (2^30 + i)` is `4 * i`. -/
def elemFn : Mir.Fn := { name := "table", params := 3, locals := 8, body := [
  bi 3 .and (L 0) (K 31), .assign 3 (.elem (L 2) (L 3)), .assign 4 (.elem (L 2) (K 7)), bi 5 .and (L 1) (K 31), bi 5 .or (L 5) (K 0x40000000),
  .assign 5 (.elem (L 2) (L 5)), bi 6 .add (L 2) (K 4), bi 7 .and (L 1) (K 15), .assign 6 (.elem (L 6) (L 7)),
  bi 3 .multiply (L 3) (K 5), bi 3 .add (L 3) (L 4), bi 3 .multiply (L 3) (K 5), bi 3 .add (L 3) (L 5), bi 3 .multiply (L 3) (K 5), bi 3 .add (L 3) (L 6), .ret (L 3)] }

/-- Half-words of an array by their index (`Rvalue.elemH`, docs/BACKEND.md), as the front end writes them: `x = x * 3 + table[(x ^ i) & 63]` with the sign in a loop,
then one without it, one at a constant index, and one whose index loses its top bit: `2 * (2^31 + i)` is `2 * i`. -/
def halfFn : Mir.Fn := { name := "table", params := 3, locals := 14, body :=
    (forBelow 4 5 (K 8) [bi 6 .xor (L 0) (L 4), bi 6 .and (L 6) (K 63), bi 7 .shiftLeft (L 6) (K 1), bi 7 .add (L 2) (L 7), .assign 8 (.load .bits16 (L 7)),
      .assign 8 (.unary (.signExtendFrom .bits16) (L 8)), bi 0 .multiply (L 0) (K 3), bi 0 .add (L 0) (L 8)] ++
    [bi 6 .and (L 1) (K 63), bi 7 .shiftLeft (L 6) (K 1), bi 7 .add (L 2) (L 7), .assign 9 (.load .bits16 (L 7)),
     bi 7 .add (L 2) (K 14), .assign 10 (.load .bits16 (L 7)), .assign 10 (.unary (.signExtendFrom .bits16) (L 10)),
     bi 6 .shiftRight (L 1) (K 6), bi 6 .and (L 6) (K 63), bi 6 .or (L 6) (K 0x80000000), bi 7 .shiftLeft (L 6) (K 1), bi 7 .add (L 2) (L 7), .assign 11 (.load .bits16 (L 7)),
     .assign 11 (.unary (.signExtendFrom .bits16) (L 11)),
     bi 0 .multiply (L 0) (K 5), bi 0 .add (L 0) (L 9), bi 0 .multiply (L 0) (K 5), bi 0 .add (L 0) (L 10), bi 0 .multiply (L 0) (K 5), bi 0 .add (L 0) (L 11), .ret (L 0)]) }

def halfIndexed : Mir.Program := (Mir.Program.indexes [halfFn]).con

-- three with the sign, one without, and the base of the one in the loop has a local of its own
example : (halfIndexed.map fun f => let t := MirShow.showFn f; ((t.splitOn "(.elemH true ").length, (t.splitOn "(.elemH false ").length, (t.splitOn ".load").length)) =
  [(4, 2, 1)] := by native_decide

/-- Half-words written by their index: `out[(i * 5) & 31] = (a >> i) + table[i]` for 16 of them, into the second half of the buffer, one with the top bit of its index lost,
and the sum of what stands there then. -/
def halfStoreFn : Mir.Fn := { name := "table", params := 3, locals := 14, body :=
    ([bi 3 .add (L 2) (K 64)] ++
    forBelow 4 5 (K 16) [bi 7 .shiftLeft (L 4) (K 1), bi 7 .add (L 2) (L 7), .assign 8 (.load .bits16 (L 7)), bi 9 .shiftRight (L 0) (L 4), bi 9 .add (L 9) (L 8),
      bi 6 .multiply (L 4) (K 5), bi 6 .and (L 6) (K 31), bi 7 .shiftLeft (L 6) (K 1), bi 7 .add (L 3) (L 7), .store .bits16 (L 7) (L 9)] ++
    [bi 6 .and (L 1) (K 31), bi 6 .or (L 6) (K 0x80000000), bi 7 .shiftLeft (L 6) (K 1), bi 7 .add (L 3) (L 7), .store .bits16 (L 7) (L 1), .assign 0 (.use (K 0))] ++
    forBelow 4 5 (K 32) [bi 7 .shiftLeft (L 4) (K 1), bi 7 .add (L 3) (L 7), .assign 8 (.load .bits16 (L 7)), bi 0 .multiply (L 0) (K 3), bi 0 .add (L 0) (L 8)] ++ [.ret (L 0)]) }

def halfStoreIndexed : Mir.Program := (Mir.Program.indexes [halfStoreFn]).con

example : (halfStoreIndexed.map fun f => ((MirShow.showFn f).splitOn "(.binary .atHalf ").length) = [3] := by native_decide

/-- A filter with eight taps over half-words with their sign, `y[n] = sum of x[n + k] * h[7 - k], >> 15`, as one inner loop: unrolled, the eight addresses in `x` stand at fixed distances
(`Ptr.wide`), those in `h` are offsets. Then four stores at fixed offsets, two half-words and two words, and the sum of what stands in the second half of the buffer. -/
def tapsFn : Mir.Fn := { name := "table", params := 3, locals := 20, body :=
    ([bi 10 .add (L 2) (K 48), bi 11 .add (L 2) (K 64)] ++
    forBelow 3 4 (K 16) ([.assign 5 (.use (K 0))] ++
      forBelow 6 7 (K 8) [bi 8 .add (L 3) (L 6), bi 9 .shiftLeft (L 8) (K 1), bi 9 .add (L 2) (L 9), .assign 12 (.load .bits16 (L 9)), .assign 12 (.unary (.signExtendFrom .bits16) (L 12)),
        bi 8 .subtract (K 7) (L 6), bi 9 .shiftLeft (L 8) (K 1), bi 9 .add (L 10) (L 9), .assign 13 (.load .bits16 (L 9)), .assign 13 (.unary (.signExtendFrom .bits16) (L 13)),
        bi 14 .multiply (L 12) (L 13), bi 5 .add (L 5) (L 14)] ++
      [bi 5 .shiftRightSigned (L 5) (K 15), bi 9 .shiftLeft (L 3) (K 1), bi 9 .add (L 11) (L 9), .store .bits16 (L 9) (L 5)]) ++
    [bi 9 .add (L 11) (K 34), .store .bits16 (L 9) (L 0), bi 9 .add (L 11) (K 62), .store .bits16 (L 9) (L 1),
      bi 9 .add (L 11) (K 40), .store .bits32 (L 9) (L 1), bi 9 .add (L 11) (K 56), .store .bits32 (L 9) (L 0), .assign 0 (.use (K 0))] ++
    forBelow 3 4 (K 32) [bi 9 .shiftLeft (L 3) (K 1), bi 9 .add (L 11) (L 9), .assign 8 (.load .bits16 (L 9)), bi 0 .multiply (L 0) (K 3), bi 0 .add (L 0) (L 8)] ++ [.ret (L 0)]) }

def tapsRef (a b : Word) : Option Word :=
  let at_ := fun (i : Word) => pattern.getD (i.toNat % 32) 0#32
  let half := fun (i : Word) => ((at_ (i >>> 1) >>> (16 * (i.toNat % 2))).setWidth 16 : Half)
  let x := fun i => (half (BitVec.ofNat 32 i)).signExtend 32
  let y := (List.range 16).map fun n =>
    ((List.range 8).foldl (fun (s : Word) k => s + x (n + k) * x (24 + 7 - k)) 0#32).sshiftRight 15
  let m := ((List.range 32).map fun i => half (BitVec.ofNat 32 (32 + i))).toArray
  let m := (y.zipIdx).foldl (fun (m : Array Half) (v, i) => m.setIfInBounds i (v.setWidth 16)) m
  let m := (m.setIfInBounds 17 (a.setWidth 16)).setIfInBounds 31 (b.setWidth 16)
  let m := (m.setIfInBounds 20 (b.setWidth 16)).setIfInBounds 21 ((b >>> 16).setWidth 16)
  let m := (m.setIfInBounds 28 (a.setWidth 16)).setIfInBounds 29 ((a >>> 16).setWidth 16)
  some (m.foldl (fun s h => s * 3#32 + h.setWidth 32) 0#32)

def elemCases : List Case :=
  let at_ := fun (i : Word) => pattern.getD (i.toNat % 32) 0#32
  let state := fun (a b : Word) => some ((List.range 8).foldl (fun s k => at_ (s ^^^ (b >>> (4 * k) &&& 15#32))) a)
  let one := fun (name : String) (p : Mir.Program) (ref : Word → Word → Option Word) => ({
    name, ops := (Mir.compile .soft p "table" [.int, .int, .ptr]).ops, args := pairs 1960 |>.take 24, memin := pattern, whole := true
    mir := some (p, "table"), ref := some ref } : Case)
  let half := fun (i : Word) => ((at_ (i >>> 1) >>> (16 * (i.toNat % 2))).setWidth 16 : Half)
  let halves := fun (a b : Word) =>
    let x := (List.range 8).foldl (fun x k => x * 3#32 + (half ((x ^^^ BitVec.ofNat 32 k) &&& 63#32)).signExtend 32) a
    some (((x * 5#32 + (half (b &&& 63#32)).setWidth 32) * 5#32 + (half 7#32).signExtend 32) * 5#32 + (half (b >>> 6 &&& 63#32)).signExtend 32)
  let stored := fun (a b : Word) =>
    let m := (List.range 16).foldl (fun (m : Array Half) i => m.setIfInBounds (i * 5 % 32) ((a >>> i).setWidth 16 + half (BitVec.ofNat 32 i)))
      ((List.range 32).map fun i => half (BitVec.ofNat 32 (32 + i))).toArray
    let m := m.setIfInBounds (b.toNat % 32) (b.setWidth 16)
    some (m.foldl (fun x h => x * 3#32 + h.setWidth 32) 0#32)
  [one "mir_taps" [tapsFn] tapsRef, one "mir_taps_fast" (Pack.ProgPacked.speed true true true true true (Mir.Program.simp [tapsFn])) tapsRef,
   one "mir_half_store" [halfStoreFn] stored, one "mir_half_store_indexed" halfStoreIndexed stored,
   one "mir_half" [halfFn] halves, one "mir_half_indexed" halfIndexed halves,
   one "mir_state" [stateFn] state, one "mir_state_indexed" stateIndexed state,
   one "mir_elem" [elemFn] fun a b => some (((at_ a * 5#32 + at_ 7#32) * 5#32 + at_ b) * 5#32 + at_ ((b &&& 15#32) + 1#32))]

def allCases : List Case := elemCases ++ binaryCases ++ unaryCases ++ loadCases ++ storeCases ++ ifCases ++
  exprCases ++ memCases ++ callCases ++ ctlCases ++ kernelCases ++ driverCases ++ stackCases ++ fillCases ++ [linesCase false, linesCase true] ++
    formCases

/-! ## Files -/

/-- A whole program as one routine `_name`: every jump and call target gets a label. -/
def program (name : String) (ops : List Op) : List String := Mir.programText name ops

/-- The Lean run of a case's packed code, bundle by bundle (`Pack/PackedRun.lean`, the bundle step
of docs/PACK.md); `bs` from `PackedRun.packedBundles`. -/
def simulateB (c : Case) (bs : Array (List Op)) (x y : Word) : Word × List Word :=
  let s := if c.whole then
      let s0 := initState c x y
      Pack.PackedRun.runKB bs 100000 8 { s0 with sp := BitVec.ofNat 32 spBase, rs := [bs.size] }
    else
      let prog := bs ++ (List.replicate 8 [Op.nop]).toArray
      Pack.PackedRun.runBun prog (4 * (c.ops.length + 8) + 16) (initState c x y)
  (s.g 0, (List.range memWords).map fun k => readWord s.mem (memBase + 2 * k))

/-- For a straight-line case: the proofs' own run (`ScalarSim.runB` at the packed positions, then
8 drain bundles, as in `run_final`). -/
def simulateRunB (c : Case) (pos : List Nat) (x y : Word) : Word × List Word :=
  let p := fun i => pos.getD i (pos.getLastD 0)
  let s := (Pack.ScalarSim.closeN 8 (Pack.ScalarSim.runB p c.ops (initState c x y))).s
  (s.g 0, (List.range memWords).map fun k => readWord s.mem (memBase + 2 * k))

def leanPanicsB (c : Case) (bs : Array (List Op)) (x y : Word) : Bool :=
  c.whole && (
    let s0 := initState c x y
    let s := Pack.PackedRun.runKB bs 100000 8 { s0 with sp := BitVec.ofNat 32 spBase, rs := [bs.size] }
    s.trap && match bs[s.pc - 1]? with
      | some [.jsrExt n] => n == Mir.panicSym
      | _ => false)

def jsonList (xs : List Nat) : String := "[" ++ ", ".intercalate (xs.map toString) ++ "]"

def caseJson (c : Case) (bs : Option (Array (List Op)) := none) : String :=
  let runs := c.args.map fun (x, y) => match c.oracle, c.big, c.ref with
    | some o, _, _ => (o x y c.memin, [])
    | none, true, some f => ((f x y).getD 0#32, [])
    | _, _, _ => match bs with
      | some bs => simulateB c bs x y
      | none => simulate c x y
  let expMem := if c.checkMem then
      "[" ++ ", ".intercalate (runs.map fun r => jsonList (r.2.map (·.toNat))) ++ "]"
    else "null"
  s!"\{\"name\": \"{c.name}\", \"a\": {jsonList (c.args.map (·.1.toNat))}, " ++
  s!"\"b\": {jsonList (c.args.map (·.2.toNat))}, \"memin\": {jsonList (c.memin.map (·.toNat))}, " ++
  s!"\"expect\": {jsonList (runs.map (·.1.toNat))}, \"expect_mem\": {expMem}, " ++
  s!"\"ignore_result\": {if c.ignoreResult then "true" else "false"}" ++
  -- the ISS budget per vector: a big case runs about 10⁶ ops, a Rattle case some 10⁴
  (if c.big then ", \"phases\": 20000000" else if c.mir.isSome then ", \"phases\": 400000" else "") ++
  (if c.mir.isSome then
    s!", \"expect_panic\": [{", ".intercalate (c.args.map fun (x, y) =>
      if (if c.big then (c.ref.bind fun f => f x y).isNone else
          match bs with | some bs => leanPanicsB c bs x y | none => leanPanics c x y)
      then "true" else "false")}]"
  else "") ++ "}"

/-- A case's or program's name as a symbol suffix: letters, digits and `_`. -/
def symSuffix (n : String) : String :=
  String.map (fun c => if c.isAlphanum then c else '_') n

/-- The link-time stack assertion's two absolute symbols of one program, in bytes, named by its
suffix so that an image can link several (docs/BACKEND.md): `_rattle_stack_need_SFX`, the
static need above the C caller's `sp` (`Mir.stackNeed`), and `_rattle_check_size_SFX`, the most
one of its functions' own checks adds to `sp` (`Mir.checkSize`). -/
def stackSymLines (sfx : String) (need chk : Nat) : List String :=
  [s!"    .global _rattle_stack_need_{sfx}", s!"    .set _rattle_stack_need_{sfx}, {2 * need}",
   s!"    .global _rattle_check_size_{sfx}", s!"    .set _rattle_check_size_{sfx}, {2 * chk}"]

/-- NXP's linker takes an assertion over a symbol that nobody defines as true, so each needs this one too. -/
def assertDefined (sym : String) : String :=
  s!"ASSERT(DEFINED({sym}), \"rattle: {sym} is not defined, a check of the image would pass unseen\");"

/-- The big buffer's need of one case, in bytes (`Case.bigBytes`), and its assertion against
`_rattle_big_size`, the size of the harness's `g_big` in bytes, which the command file sets. -/
def bigSymLines (sfx : String) (bytes : Nat) : List String :=
  [s!"    .global _rattle_big_need_{sfx}", s!"    .set _rattle_big_need_{sfx}, {bytes}"]

def bigAsserts (sfx : String) : List String :=
  ["_rattle_big_size", s!"_rattle_big_need_{sfx}"].map assertDefined ++
  [s!"ASSERT(_rattle_big_size >= _rattle_big_need_{sfx}, " ++
     s!"\"rattle: g_big smaller than the buffer extent of {sfx}\");"]

def stackSyms (body : List String) : String :=
  "\n".intercalate (["// Generated by vspa-isel-test (VspaModel/Backend/Test.lean). Do not edit."] ++
    body ++ [""])

/-- The command-file assertions over `stackSymLines sfx`: the stack region holds the
program's static need above `__stack`, and no checked frame exceeds the limit. An image appends
the lines of every program it links; no maximum is taken. -/
def stackAsserts (sfx : String) : List String :=
  ["_rattle_stack_limit", "__stack", s!"_rattle_stack_need_{sfx}", s!"_rattle_check_size_{sfx}"].map assertDefined ++
  [s!"ASSERT(_rattle_stack_limit >= __stack + _rattle_stack_need_{sfx}, " ++
     s!"\"rattle: stack region smaller than the static stack need of {sfx}\");",
   s!"ASSERT(_rattle_stack_limit >= _rattle_check_size_{sfx}, " ++
     s!"\"rattle: a checked frame of {sfx} exceeds the stack limit\");"]

/-- Code that calls `pf_copy_sx` reads 5 lines (0x280 bytes) past the source. Memory has to exist there,
behind everything a source can lie in: the stack, the data, and the harness's `g_big` for a case that uses
it. The command file sets `_rattle_dmem_end` (docs/BACKEND.md). -/
def endAsserts (sfx : String) (ops : List Op) (big : Bool) : List String :=
  if !ops.any (fun | .jsrExt n => n == "pf_copy_sx" | _ => false) then [] else
  (["_rattle_dmem_end", "__bss_end"] ++ if big then ["_g_big"] else []).map assertDefined ++
  (["_rattle_stack_limit", "__bss_end"] ++ if big then ["_g_big + _rattle_big_size"] else []).map fun e =>
    s!"ASSERT(_rattle_dmem_end >= {e} + 0x280, " ++
      s!"\"rattle: {sfx} calls pf_copy_sx, which reads 0x280 bytes past its source: too little memory behind {e}\");"

/-- What a case's entry stub pushes beyond the 2 half-words that `Mir.stackNeed` counts: C's registers that the
program uses as homes (`Mir.cEntryH`). -/
def morePush (c : Case) : Nat := match c.src with
  | _ :: _ :: _ :: .addSp n :: _ => n
  | _ => 0

open Pack.ProgPacked in
/-- A program with the locals of its functions in registers (Pack/MakePrg.lean, docs/REGALLOC.md). A function
that the check refuses keeps today's code. -/
def homesPrg (alloc : Mir.Fn → Option Mir.Alloc) (prog : Mir.Program) (e : String) (kinds : List CArg) (hw : Bool := false) : Prg :=
  let p := makePrg prog e kinds Mir.stackLim true alloc hw
  let no := (p.fns.filter fun f => !p.fnOk f).map (·.name)
  if no.isEmpty then p
  else makePrg prog e kinds Mir.stackLim true (fun f => if no.contains f.name then none else alloc f) hw

/-- A case compiled from MIR, with homes (`RATTLE_HOMES=1`), and whether the program theorem covers it. A case
whose ops are not `compile`'s stays: it tests something else. -/
def withHomes (hw : Bool) (alloc : Mir.Fn → Option Mir.Alloc) (c : Case) : Case × Bool := Id.run do
  let some (p, e) := c.mir | return (c, false)
  let live := Mir.live p e
  let n := ((p.find? (·.name == e)).map (·.params)).getD 0
  for kinds in [List.replicate n CArg.int, [.int, .int, .ptr]] do
    for q in [live, p] do
      if (Mir.compile .soft q e kinds).ops == c.ops then
        let r := homesPrg alloc q e kinds hw
        -- a leaf without stub and frame has no stack check (Pack/BareLeaf.lean): a case about the check keeps them
        let r := if Mir.stackNeed live e ≤ Mir.stackLim.toNat - spBase then r else { r with bare := false }
        let b := { c with ops := r.opsF Mir.stackLim }
        -- a case that fits to the word (`layout_fits`) does not fit with C's registers saved: it stays
        let room := Mir.stackLim.toNat - spBase
        let need := Mir.stackNeed live e
        if need ≤ room && room < need + morePush b then return (c, false)
        return (b, r.ok Mir.stackLim)
  return (c, false)

/-- Write generated assembly, `note` in front; with `--pack`, after the packetizer pass (Pack/Api.lean).
`quiet`: nothing is in flight between its blocks. `loops`: its hardware loops (`PackOps.loopLabels`). -/
def writeSx (pack : Bool) (path text : String) (note : String := "") (quiet : Bool := false) (loops : List (String × String) := []) : IO Unit := do
  if !pack then IO.FS.writeFile path (note ++ text); return
  if !loops.isEmpty then
    match Pack.PackOps.packLoops loops text path (quiet := quiet) with
    | .error why => throw (IO.userError s!"{path}: --pack: {why}")
    | .ok o => IO.FS.writeFile path (note ++ o); IO.println s!"packed {path}, with {loops.length} hardware loops"
    return
  match Pack.packSource text path (quiet := quiet) with
  | .error why => throw (IO.userError s!"{path}: --pack: {why}")
  | .ok o =>
    if let some why := (Pack.PackedRun.callSlots o.text).head? then
      throw (IO.userError s!"{path}: --pack: {why}")
    IO.FS.writeFile path (note ++ o.text)
    IO.println s!"packed {path}: {o.before} -> {o.after} bundles, {o.kept.length} blocks kept"

def main (args : List String) : IO UInt32 := do
  -- with STAGE_TRACE set: each stage of the checks, with the time since the start
  let t0 ← IO.monoMsNow
  let trace := (← IO.getEnv "STAGE_TRACE").isSome
  let stage := fun (what : String) => do
    if trace then IO.eprintln s!"stage {what}: {(← IO.monoMsNow) - t0} ms"
  let pack := args.contains "--pack"
  -- the op scheduler before the packer (Pack/Schedule.lean); alone, its order runs one op after the other
  let sched := args.contains "--sched"
  let trE := fun (ops : List Op) => if !sched then .ok ops else
    (Pack.PackOps.choose "f" ops).map fun os => if os.isEmpty then ops else Pack.Schedule.apply ops os
  let tr := fun ops => match trE ops with | .ok x => x | .error e => panic! e
  -- the packer may take the blocks one by one only where nothing is in flight between them, and nobody checks it behind this: the code of a function
  -- without homes can end a block with a load
  let calm := fun (p : Mir.Program) (e : String) (kinds : List CArg) => sched && Pack.PackOps.quiet (tr (Mir.compile .soft p e kinds).ops)
  let claimed := "--contracts-proved="
  let claim := (args.find? (·.startsWith claimed)).map fun a => (a.drop claimed.length).toString
  let rest := args.filter fun a => a != "--pack" && a != "--sched" && !a.startsWith claimed
  if let some a := rest.find? (·.startsWith "-") then
    IO.eprintln s!"unknown option {a}"
    return 1
  let dir := rest.headD "tests/backend/build"
  IO.FS.createDirAll dir
  let mut bad := 0
  let mut rattleProg : Mir.Program := []
  let mut rattle : List Case := []
  -- `RATTLE_MIR=DIR[:DIR…]`, folders that `vspa-mir.sh` wrote; by default the checked-in
  -- `rattleFixtures` (every proof literal is checked); `RATTLE_MIR=none` for
  -- none
  let rdirs ← match ← IO.getEnv "RATTLE_MIR" with
    | some "none" => pure []
    | some v => pure ((v.splitOn ":").filter (· ≠ ""))
    | none => rattleFixtures.filterM fun d => System.FilePath.pathExists d
  -- the check of packed calls (`callSlots`): what it takes, and what it must refuse
  for (src, ok) in [("jsr _k;\n    nop;\n    nop;\n", true), ("jsr _k; mv g0, g1;\n    nop;\n    nop;\n", false),
      ("jsr _k;\n    mv g0, g1;\n    nop;\n", false), ("jsr _k;\n    nop;\n    mv g0, g1;\n", false),
      ("jsr _k;\n    nop;\nL_1:\n    nop;\n", false), ("jsr _k;\n    nop;\n", false)] do
    if (Pack.PackedRun.callSlots s!"_f:\n    {src}").isEmpty != ok then
      IO.eprintln s!"packed call slots: {if ok then "refused" else "taken"}: {src}"; bad := bad + 1
  let mut litsChecked : List String := []
  let mut specialized : Option String := none
  for (marked, crates, claim, ok) in [(false, none, none, true), (false, none, some "x", true), (true, some "app\n", none, false),
      (true, some "app\n", some " ", false), (true, some "app\n", some "app=a */ b", false), (true, some "app\n", some "app=a\nb", false),
      (true, some "app\n", some "app=x", true), (true, some "app\nk\n", some "app=x k=y and more", true),
      -- a crate without a proof, one named behind other text, an empty proof, no list, and a list that lacks the crate of a function
      (true, some "app\nk\n", some "app=x", false), (true, some "app\nk\n", some "app=x and k=y", false), (true, some "app\n", some "app=", false),
      (true, some "app\n", some "x", false), (true, none, some "app=x", false), (true, some "", some "app=x", false), (true, some "k\n", some "k=y", false)] do
    match LoadMir.specializedNote "D" marked crates "1 app::f\n2 core::g\n" claim with
    | .ok n => if !ok || n.isSome != marked then
        IO.eprintln s!"specialized MIR, {marked}, {crates}, {claim}: taken"; bad := bad + 1
    | .error e => if ok then IO.eprintln s!"specialized MIR, {marked}, {crates}, {claim}: {e}"; bad := bad + 1
  for rdir in rdirs do
    let marked ← System.FilePath.pathExists s!"{rdir}/specialized"
    match ← LoadMir.specializedAt rdir claim with
    | .error e => IO.eprintln s!"refused: {e}"; return 1
    | .ok n => specialized := specialized.or n
    match ← rattleProgram rdir (specialized := marked) with
    | .error es =>
      for e in es do IO.eprintln s!"refused: {e}"
      IO.eprintln s!"{es.length} refusals: the program is outside the subset that the VSPA backend takes"
      return 1
    | .ok (p, _) =>
      -- the scalars next to `sp` in functions with stack arrays (Layout.lean), on by default;
      -- `RATTLE_LAYOUT=0` turns it off. The literals below are compared before it.
      let layout := (← IO.getEnv "RATTLE_LAYOUT") != some "0"
      -- before it, `[k; n]` by lines (Fill.lean); `RATTLE_FILL=0` turns that off
      let p := if (← IO.getEnv "RATTLE_FILL") == some "0" then p else p.fill
      -- `RATTLE_LINES=1`: whole lines copied by the kernel (CopyLoop.lean); off by default
      let p := if (← IO.getEnv "RATTLE_LINES") == some "1" then p.copyLines else p
      -- `RATTLE_SIMP=1`: repeated values and checks taken once (Simp.lean); off by default
      let s := if (← IO.getEnv "RATTLE_SIMP") == some "1" then p.simp else p
      -- the passes for speed (`speed` in Pack/MakePrg.lean), all off by default. `RATTLE_IFS=1`: small branches computed on both sides; `RATTLE_UNROLL=1`: loops unrolled; `RATTLE_STRIDE=1`: addresses in
      -- loops stepped along, with their steps right behind the accesses unless `RATTLE_ADR=0`; `RATTLE_CONST=1`: constants in registers; `RATTLE_ROUNDS`: the rounds that overlap, `0` none, `all` (or `RATTLE_OPT=3`) wherever a round gets shorter
      let on := fun v => return (← IO.getEnv v) == some "1"
      let s := Pack.ProgPacked.speed (← on "RATTLE_IFS") (← on "RATTLE_UNROLL") (← on "RATTLE_STRIDE") (← on "RATTLE_CONST") ((← IO.getEnv "RATTLE_ADR") != some "0") s
        (rounds := Pack.ProgPacked.roundsFor (← Pack.ProgPacked.roundsHow))
      let q := if layout then s.lay else s
      for (f, g) in if layout then p.zip q else [] do
        if g.locals != f.locals then
          IO.println s!"layout {f.name}: {g.locals - f.locals} named locals moved next to sp, \
            {f.locals} -> {g.locals} words"
        else if Mir.Stmt.takesAddrL f.body && f.scalars.any (Mir.nearLocals ≤ ·) then
          IO.println s!"layout {f.name}: {f.locals} words, unchanged (it calls Rattle functions)"
      rattleProg := rattleProg ++ q
      let cs ← rattleCases rdir marked q
      rattle := rattle ++ cs
      -- the proofs' MIR literals (`TranslationLiterals.lean`) against this translation, compared as
      -- text with every function named by the last segment of its path: the tested seam between
      -- the front end and the proved part (docs/TRANSLATION.md)
      let short : List (String × String) :=
        ((← IO.FS.readFile s!"{rdir}/functions").splitOn "\n").filterMap fun l =>
          match l.splitOn " " with
          | _ :: path => let path := " ".intercalate path
            some (symbolOf path, (path.splitOn "::").getLast?.getD path)
          | [] => none
      let shortOf := fun (n : String) => (short.lookup n).getD n
      -- specialized MIR differs from the reference front end's, which the literals are from
      let lits ← if marked then do
          IO.println s!"Rattle, {rdir}: proof literals NOT compared (specialized MIR)"
          pure []
        else pure Mir.literals
      for (name, lit) in lits do
        if let some f := p.find? (shortOf ·.name == name) then
          if MirShow.showFn (MirShow.renameFn shortOf f) != MirShow.showFn lit then
            -- the literals are of the fused translation (the default): with `RATTLE_FUSE=0` a
            -- function that `fuseTemps` changes differs
            if (← IO.getEnv "RATTLE_FUSE") == some "0" then
              IO.println s!"literal {name}: differs under RATTLE_FUSE=0 (the literal is the fused one)"
              continue
            IO.eprintln s!"literal {name}: the translation differs from the proof's literal ({rdir})"
            IO.eprintln (MirShow.showFn (MirShow.renameFn shortOf f))
            return 1
          if !litsChecked.contains name then litsChecked := litsChecked ++ [name]
      IO.println s!"Rattle (unproved route), {rdir}: {p.length} functions, {cs.length} cases"
  if !rdirs.isEmpty then
    IO.println s!"Rattle: {litsChecked.length} of {Mir.literals.length} proof literals equal the translation"
    -- with the default folders every literal has its function there
    if (← IO.getEnv "RATTLE_MIR").isNone && litsChecked.length != Mir.literals.length then
      IO.eprintln s!"proof literals without a function in {rdirs}: {(Mir.literals.map (·.1)).filter (!litsChecked.contains ·)}"
      return 1
  let allCases := allCases ++ rattle
  -- `RATTLE_HOMES=1`: every case that comes from MIR with its locals in registers. A list, as `9,10,11`:
  -- only in those; it brings locals into the frame and into the registers that are saved.
  -- `greedy`: the allocator of `AllocGreedy.lean`
  let allCases ← match ← IO.getEnv "RATTLE_HOMES" with
   | none => pure allCases
   | some w =>
    -- `RATTLE_HWLOOP=1`: counted loops in hardware; off by default. Only packed text has the marks of such a loop
    let hw := (← IO.getEnv "RATTLE_HWLOOP") == some "1"
    if hw && !pack then IO.eprintln "RATTLE_HWLOOP=1 needs --pack"; return 1
    let new := allCases.map <| withHomes hw fun f => match w with
      | "1" => f.allocate
      | "greedy" => some (Mir.AllocGreedy.greedy f).1
      | _ => f.allocate (some ((w.splitOn ",").filterMap (·.toNat?)))
    let mirs := (allCases.zip new).filter (·.1.mir.isSome)
    let same := mirs.filter fun (a, b, _) => a.ops == b.ops
    let open_ := mirs.filter fun (a, b, k) => a.ops != b.ops && !k
    IO.println s!"homes: {mirs.length - same.length} of {mirs.length} MIR cases have other code; not \
      {same.map (·.1.name)}; outside the program theorem: {open_.map (·.1.name)}"
    pure (new.map (·.1))
  -- every op in the description
  for c in allCases do
    for op in c.ops ++ pointerFromOffset do
      if !op.encodable then
        IO.eprintln s!"{c.name}: not in the target description: {op.text (fun _ => "L")}"
        bad := bad + 1
      if let some why := Pack.DepsCheck.depsCheck op then
        IO.eprintln s!"{c.name}: dependence model: {why}"
        bad := bad + 1
  -- the packer's text model against the typed footprint (Pack/DepsCheck.lean), every op form
  for op in Pack.DepsCheck.sample do
    if let some why := Pack.DepsCheck.depsCheck op then
      IO.eprintln s!"dependence model: {why}"
      bad := bad + 1
  -- the layout pass changes these programs (else the cases above test nothing), and only the leaf
  for (what, f, n) in [("arrayLeaf 4923", arrayLeaf 4923, 4925), ("bigLeaf 4925", bigLeaf 4925, 4925),
      ("arrayLeaf 100", arrayLeaf 100, 100), ("again", againFn, 17)] do
    if f.lay.locals != n then
      IO.eprintln s!"layout {what}: {f.lay.locals} locals, expected {n}"; bad := bad + 1
  -- the fill pass: where it applies, and what it leaves alone (for each, one condition fails)
  for (what, f, want) in [
      ("64 words", fillerFn 64 0#32, true), ("1024 words", fillerFn 1024 0x7FFF0001#32, true),
      ("one line", fillerFn 32 0#32, false), ("half a line more", fillerFn 80 0#32, false),
      ("a page", fillerFn 1024 0#32 (mask := 0xFFFFF000#32), true),
      ("a half 0x8000, which the kernel changes", fillerFn 64 0x8000#32, false),
      ("the upper half 0x8000", fillerFn 64 0x80000000#32, false),
      ("no line", fillerFn 64 0#32 (mask := 0xFFFFFFC0#32), false),
      ("not from word 0 on", fillerFn 64 0#32 (zero := 1#32), false)] do
    if Mir.Stmt.callsCopyL f.fill.body != want then
      IO.eprintln s!"fill pass, {what}: expected {want}"; bad := bad + 1
  stage "generic bodies"
  -- a generic function's body is compiled once for all instances: only when it names no generic
  -- parameter (Rattle numbers them before the terms). `drop` of `&mut [T]` names none; the same
  -- body with a local of type `generic 0` (the parameter `T`) is refused, loudly.
  for (bodyVar, ok) in [("M.unit", true), ("M.generic 0", false), ("M.generic 1", true)] do
    let text := "some record {generics = record {parameter_count = 1; terms = M.type_term M.unit ∷ " ++
      "M.type_term M.non_null ∷ []}; parameters = M.non_null ∷ []; result = M.unit; variables = " ++
      s!"M.unit ∷ {bodyVar} ∷ []; body = M.seq (M.assign 1 (M.operand (M.constant M.unit 0))) " ++
      "(M.seq (M.return (M.copy 1)) M.skip)}"
    match Antt.parse text >>= (FromRattle.function [] [] "generic_drop" · [] [] .vspa2 []) with
    | .ok _ =>
      if !ok then IO.eprintln s!"generic body with {bodyVar}: taken, should be refused"; bad := bad + 1
    | .error e =>
      if ok || !(e.splitOn "generic bodies not supported").length > 1 then
        IO.eprintln s!"generic body with {bodyVar}: {e}"; bad := bad + 1
  stage "array copies"
  -- a whole-array copy `a := *p; *q := a` is a forward word loop: taken only where `*p` and `*q`
  -- cannot overlap in part (`Cx.copyOk`). Local 0 is a pointer parameter, kept in `with_storage`
  -- memory 1 and loaded into local 5 (an input); 2 and 3 are `with_storage` arrays of 4 words.
  let sq : List String → String := fun xs => xs.foldr (fun x acc => s!"(M.seq {x} {acc})") "M.skip"
  let G := "(M.generic 2)"
  let ld := fun (p : Nat) => s!"(M.assign 4 (M.load (M.deref (M.copy {p}) {G})))"
  let st := fun (q : Nat) => s!"(M.store (M.deref (M.copy {q}) {G}) (M.copy 4))"
  let inp := fun (b : List String) => s!"(M.with_storage 1 M.non_null " ++ sq ([
    "(M.store (M.deref (M.copy 1) M.non_null) (M.copy 0))",
    "(M.assign 5 (M.load (M.deref (M.copy 1) M.non_null)))"] ++ b) ++ ")"
  let ws := fun (p : Nat) (b : List String) => s!"(M.with_storage {p} {G} " ++ sq b ++ ")"
  for (what, b, ok) in [
      ("storage to storage", inp [ws 2 [ws 3 [ld 2, st 3]]], true),
      ("storage to input", inp [ws 2 [ld 2, st 5]], true),
      ("input to storage", inp [ws 2 [ld 5, st 2]], true),
      ("an array to itself through a second pointer",
        inp [ws 2 [s!"(M.assign 5 (M.address_of (M.deref (M.copy 2) {G})))", ld 2, st 5]], false),
      ("input to input", inp [ld 0, st 5], false)] do
    let text := "some record {generics = record {parameter_count = 0; terms = M.type_term (M.int M.u32) ∷ " ++
      "M.const_term 4 ∷ M.array_term 0 1 ∷ []}; parameters = M.non_null ∷ []; result = M.unit; " ++
      s!"variables = M.non_null ∷ M.non_null ∷ M.non_null ∷ {G} ∷ M.non_null ∷ M.unit ∷ []; body = " ++
      sq [b, "(M.assign 6 (M.operand (M.constant M.unit 0)))", "(M.return (M.copy 6))"] ++ "}"
    match Antt.parse text >>= (FromRattle.function [] [] "array_copy" · [] [] .vspa2 []) with
    | .ok f =>
      if !ok then IO.eprintln s!"array copy, {what}: taken, should be refused"; bad := bad + 1
      else if !(MirShow.showFn f).contains "load" then
        IO.eprintln s!"array copy, {what}: no copy loop"; bad := bad + 1
    | .error e =>
      if ok || !(e.splitOn "possibly overlapping places").length > 1 then
        IO.eprintln s!"array copy, {what}: {e}"; bad := bad + 1
  stage "aborting calls"
  -- `FromRattle.splitArray`: local 1, an array, assigned twice; new locals from 9 on
  let set1 := fun (v : Nat) => s!"(M.assign 1 (M.intrinsic (M.repeat (M.generic 0)) (M.copy {v} ∷ [])))"
  let use1 := fun (l : Nat) => s!"(M.store (M.deref (M.copy 2) (M.generic 0)) (M.copy {l}))"
  let set9 := (set1 3).replace "M.assign 1" "M.assign 9"
  for (what, b, want) in [
      ("two uses", [set1 3, use1 1, set1 4, use1 1], some [set9, use1 9, set1 4, use1 1]),
      ("a use before", [use1 1, set1 3, use1 1, set1 4], some [use1 1, set9, use1 9, set1 4]),
      ("an exit that stays", [set1 3, "(M.block " ++ sq ["(M.exit 0)", use1 1] ++ ")", set1 4],
        some [set9, "(M.block " ++ sq ["(M.exit 0)", use1 9] ++ ")", set1 4]),
      ("an exit that leaves", [set1 3, "(M.block " ++ sq ["(M.exit 1)", use1 1] ++ ")", set1 4], none),
      ("one assignment", [set1 3, use1 1], none)] do
    match Antt.parse (sq b), Antt.parse (sq (want.getD b)) with
    | .ok t, .ok w =>
      if ((FromRattle.splitArray 1 t).run 9).1.toString != w.toString then
        IO.eprintln s!"splitArray, {what}: {((FromRattle.splitArray 1 t).run 9).1}"; bad := bad + 1
    | _, _ => IO.eprintln s!"splitArray, {what}: no term"; bad := bad + 1
  -- `FromRattle.abortsOnly`: a body that aborts in any case, with no effect before. Function 7
  -- aborts, 8 is any other one; 0 is a pointer parameter
  let isAbort := fun (f : Antt.T) => f.args.head? matches some (.num 7)
  let ab := "(M.abort M.user_abort)"
  let word := "(M.deref (M.copy 0) (M.int M.u32))"
  let own := "(M.deref (M.copy 1) (M.int M.u32))"
  for (what, b, want) in [
      ("an abort", [ab], true),
      ("a call of an aborting function", ["(M.call 2 (M.function 7 []) (M.copy 0 ∷ []))", "M.unreachable"], true),
      ("a choice of aborts", ["(M.cond (M.copy 2) " ++ sq [ab] ++ " " ++ sq ["(M.call 2 (M.function 7 []) [])"] ++ ")"], true),
      ("an abort on one way only", ["(M.cond (M.copy 2) " ++ sq [ab] ++ " M.skip)"], false),
      ("a load before", [s!"(M.assign 2 (M.load {word}))", ab], true),
      ("a store to its own memory before",
        ["(M.with_storage 1 (M.int M.u32) " ++ sq [s!"(M.store {own} (M.copy 2))", ab] ++ ")"], true),
      ("a store through a parameter before", [s!"(M.store {word} (M.copy 2))", ab], false),
      ("a store through a pointer read from its own memory before", ["(M.with_storage 1 M.non_null " ++
        sq ["(M.assign 2 (M.load (M.deref (M.copy 1) M.non_null)))",
            "(M.store (M.deref (M.copy 2) (M.int M.u32)) (M.copy 3))", ab] ++ ")"], false),
      ("a store through its own pointer, set anew", ["(M.with_storage 1 (M.int M.u32) " ++
        sq ["(M.assign 1 (M.operand (M.copy 0)))", s!"(M.store {own} (M.copy 2))", ab] ++ ")"], false),
      ("a store to a field of its own memory before", ["(M.with_storage 1 (M.generic 0) " ++
        sq ["(M.store (M.field_of (M.deref (M.copy 1) (M.generic 0)) 0 1) (M.copy 2))", ab] ++ ")"], true),
      ("a store at an index in its own memory before", ["(M.with_storage 1 (M.generic 0) " ++
        sq ["(M.store (M.element_of (M.deref (M.copy 1) (M.generic 0)) (M.copy 2)) (M.copy 3))", ab] ++ ")"], false),
      ("a loop before", ["(M.block (M.seq (M.loop " ++ sq ["(M.cond (M.copy 2) " ++ sq ["(M.exit 1)"] ++ " M.skip)"] ++
        ") M.skip))", ab], false),
      ("an abort in a loop", ["(M.loop " ++ sq [ab] ++ ")"], false),
      ("a call before", ["(M.call 2 (M.function 8 []) [])", ab], false),
      ("a call before, in a block", ["(M.block " ++ sq ["(M.call 2 (M.function 8 []) [])"] ++ ")", ab], false),
      ("a return", ["(M.return (M.copy 2))"], false),
      ("an exit past the abort", ["(M.block " ++ sq ["(M.cond (M.copy 2) " ++ sq ["(M.exit 0)"] ++ " M.skip)", ab] ++ ")"], false),
      ("a memory copy before", ["(M.bulk 2 M.copy_bytes (M.copy 0 ∷ M.copy 0 ∷ M.copy 2 ∷ []))", ab], false)] do
    match Antt.parse (sq b) with
    | .ok t => if FromRattle.abortsOnly isAbort t != want then
        IO.eprintln s!"abort only, {what}: should be {want}"; bad := bad + 1
    | .error e => IO.eprintln s!"abort only, {what}: {e}"; bad := bad + 1
  stage "struct escapes"
  -- a struct behind a pointer stays inside Rattle (`FromRattle.structEscapes`): refused where it
  -- may reach a foreign function (9, `pf_sum_lo2_sx`, one pointer) or a root's caller in C.
  -- Type 7 is a struct of two words, type 8 one of a pointer; `G k` names them.
  let tyText := fun (fs : String) => "some record {generics = record {parameter_count = 0; terms = []}; " ++
    "variants = (" ++ fs ++ " ∷ []) ∷ []; repr = record {orders = []; discriminants = []; tag = none; " ++
    "align = 1; valid = none}; hides_niche = false}"
  let fnText := fun (ps vs : String) (b : List String) =>
    "some record {generics = record {parameter_count = 0; terms = M.named_term 7 [] ∷ " ++
    "M.named_term 8 [] ∷ M.type_term (M.int M.u32) ∷ M.const_term 4 ∷ M.array_term 2 3 ∷ M.named_term 12 [] ∷ []}; " ++
    s!"parameters = {ps}; result = M.int M.u32; variables = {vs} ∷ []; body = {sq b}}"
  let asg := fun (l : Nat) (rv : String) => s!"(M.assign {l} ({rv}))"
  let addr := fun (l q : Nat) (G : Nat) => asg l s!"M.address_of (M.deref (M.copy {q}) (M.generic {G}))"
  let ret := fun (l : Nat) => s!"(M.return (M.copy {l}))"
  let u := "M.int M.u32"
  let call := fun (l f x : Nat) => s!"(M.call {l} (M.function {f} []) (M.copy {x} ∷ []))"
  let field0 := fun (l q G : Nat) => asg l s!"M.load (M.field_of (M.deref (M.copy {q}) (M.generic {G})) 0 0)"
  let wsG := fun (p G : Nat) (b : List String) => s!"(M.with_storage {p} (M.generic {G}) {sq b})"
  -- locals of a body without parameters: 0, 1 `with_storage` pointers, 2 a pointer, 3 a word
  let vs := s!"M.non_null ∷ M.non_null ∷ M.non_null ∷ {u}"
  -- `helper(p)` hands its pointer to the kernel; `reader(p)` reads the struct's first field
  let helper := ("helper", fnText "M.non_null ∷ []" u [call 1 9 0, ret 1])
  let reader := ("reader", fnText "M.non_null ∷ []" u [field0 1 0 0, ret 1])
  for (what, fns, roots, want) in ([
      ("an array to the kernel", [("f", fnText "[]" vs [wsG 0 4 [addr 2 0 4, call 3 9 2, ret 3]])], ["f"], none),
      ("a struct to a Rattle function", [("f", fnText "[]" vs [wsG 0 0 [addr 2 0 0, call 3 11 2, ret 3]]), reader],
        ["f"], none),
      ("a struct to the kernel", [("f", fnText "[]" vs [wsG 0 0 [addr 2 0 0, call 3 9 2, ret 3]])], ["f"],
        some "foreign function pf_sum_lo2_sx"),
      ("an enum to the kernel", [("f", fnText "[]" vs [wsG 0 5 [addr 2 0 5, call 3 9 2, ret 3]])], ["f"],
        some "foreign function pf_sum_lo2_sx"),
      ("a struct to the kernel through a function",
        [("f", fnText "[]" vs [wsG 0 0 [addr 2 0 0, call 3 10 2, ret 3]]), helper], ["f"],
        some "foreign function pf_sum_lo2_sx"),
      ("a struct's field to the kernel", [("f", fnText "[]" vs [wsG 0 0
        [asg 2 "M.address_of (M.field_of (M.deref (M.copy 0) (M.generic 0)) 0 1)", call 3 9 2, ret 3]])], ["f"],
        some "foreign function pf_sum_lo2_sx"),
      ("a struct that a pointer in the kernel's struct names", [("f", fnText "[]" vs [wsG 0 0 [wsG 1 1
        [addr 2 0 0, "(M.store (M.field_of (M.deref (M.copy 1) (M.generic 1)) 0 0) (M.copy 2))",
         addr 2 1 1, call 3 10 2, ret 3]]]), helper], ["f"], some "foreign function pf_sum_lo2_sx"),
      ("a root's struct parameter", [reader], ["reader"], some "parameter 0 of a root that C calls"),
      ("the same function, not a root", [reader], [], none)] :
      List (String × List (String × String) × List String × Option String)) do
    let run : Except String (List String) := do
      let t7 ← Antt.parse (tyText "M.int M.u32 ∷ M.int M.u32")
      let t8 ← Antt.parse (tyText "M.non_null ∷ M.int M.u32")
      let t12 ← Antt.parse ((tyText "M.int M.u32").replace "variants = (" "variants = [] ∷ (")
      let infos ← fns.mapM fun (n, text) => Antt.parse text >>=
        (FromRattle.functionWith [(10, "helper"), (11, "reader")] [] n · [(7, t7), (8, t8), (12, t12)] [] .vspa2 [(9, Mir.sumLo2)])
      pure (FromRattle.structEscapes infos roots)
    let ok := match run, want with
      | .ok [], none => true
      | .ok (e :: _), some w => (e.splitOn w).length > 1
      | _, _ => false
    if !ok then
      IO.eprintln s!"struct escapes, {what}: {repr run}, expected {repr want}"; bad := bad + 1
  stage "structs around arrays"
  -- a struct whose only field is an array of words is that array at the struct's alignment (`FromRattle.unwrapArrays`): `n` words
  -- at alignment `al`, `k` of them in an array (none if 0). What the front end makes of it, or what it says.
  let wrapped := fun (n al k : Nat) (second : Bool) => do
    let t7 ← Antt.parse ("some record {generics = record {parameter_count = 0; terms = M.type_term (M.int M.u32) ∷ " ++
      s!"M.const_term {n} ∷ M.array_term 0 1 ∷ []}; variants = (M.generic 2 ∷ {if second then "M.int M.u32 ∷ " else ""}[]) ∷ []; " ++
      s!"repr = record \{orders = []; discriminants = []; tag = none; align = {al}; valid = none}; hides_niche = false}")
    let line := if k == 0 then "(M.deref (M.copy 0) (M.generic 0))"
      else s!"(M.element_of (M.deref (M.copy 0) (M.generic 1)) (M.constant M.usize {k - 1}))"
    let word := s!"(M.element_of (M.field_of {line} 0 0) (M.constant M.usize 3))"
    let text := "some record {generics = record {parameter_count = 0; terms = M.named_term 7 [] ∷ " ++
      s!"M.type_term (M.array (M.generic 0) {k}) ∷ []}; parameters = []; result = M.int M.u32; variables = M.non_null ∷ M.int M.u32 ∷ []; body = " ++
      sq [s!"(M.with_storage 0 (M.generic {if k == 0 then 0 else 1}) " ++ sq [s!"(M.store {word} (M.constant (M.int M.u32) 5))",
        s!"(M.assign 1 (M.load {word}))"] ++ ")", "(M.return (M.copy 1))"] ++ "}"
    let f ← Antt.parse text >>= (FromRattle.function [] [] "f" · [(7, t7)] [] .vspa2 [])
    pure (f.body.take 3, f)
  for (what, n, al, k, second, want) in ([
      ("a line", 32, 128, 0, false, .ok (some (30, 128))), ("a page", 1024, 4096, 0, false, .ok (some (1022, 4096))),
      ("half a line", 16, 64, 0, false, .ok (some (14, 64))), ("two words", 4, 8, 0, false, .ok (some (0, 8))),
      ("lines", 32, 128, 6, false, .ok (some (30, 128))), ("half lines, 32 words or more", 16, 64, 6, false, .ok (some (30, 128))),
      ("four words", 4, 1, 0, false, .ok none), ("padding", 16, 128, 0, false, .error "leaves padding"),
      ("a second field", 32, 128, 0, true, .error "outside the subset")] :
      List (String × Nat × Nat × Nat × Bool × Except String (Option (Nat × Nat)))) do
    let words := n * max 1 k
    let head : Option (Nat × Nat) → List Mir.Stmt := fun
      | some (gap, a) => [.assign 0 (.addrOf (2 + words + gap)), .assign 0 (.binary .add (.loc 0) (.const (BitVec.ofNat 32 (a - 4)))),
          .assign 0 (.binary .and (.loc 0) (.const (BitVec.ofNat 32 (2 ^ 32 - a))))]
      | none => [.assign 0 (.addrOf (2 + words - 1))]
    match wrapped n al k second, want with
    | .ok (b, f), .ok w =>
      let show_ := fun (ss : List Mir.Stmt) => MirShow.showFn { name := "", params := 0, locals := 0, body := ss }
      if show_ (b.take (head w).length) != show_ (head w) then
        IO.eprintln s!"struct around an array, {what}: starts with {show_ b}"; bad := bad + 1
      -- the value, and that every word lies in the frame's own words
      for top in [0x3000, 0x3004, 0x3010, 0x307c] do
        let Gd := fun (h : Nat) => (top - 4 * (f.locals + 1)) / 2 ≤ h && h < top / 2
        let ran := match Mir.execGF Gd [f] 100 top f.body #[] { base := fun _ => 0, over := {} } with
          | some (.ret v, _) => v == 5#32
          | _ => false
        if !ran then
          IO.eprintln s!"struct around an array, {what}: the wrong value at {top}"; bad := bad + 1
    | .error e, .error w => if (e.splitOn w).length < 2 then IO.eprintln s!"struct around an array, {what}: {e}"; bad := bad + 1
    | .ok _, .error _ => IO.eprintln s!"struct around an array, {what}: taken, should be refused"; bad := bad + 1
    | .error e, .ok _ => IO.eprintln s!"struct around an array, {what}: {e}"; bad := bad + 1
  stage "operator meaning"
  -- the Lean run agrees with the operator's meaning
  for c in allCases do
    if let some f := c.spec then
      for (x, y) in c.args do
        let r := (simulate c x y).1
        if r != f x y then
          IO.eprintln s!"{c.name}: Lean run {r.toNat} ≠ spec {(f x y).toNat} for {x.toNat}, {y.toNat}"
          bad := bad + 1
  for c in allCases do
    if let some f := c.expect then
      for (x, y) in c.args do
        let r := (simulate c x y).1
        if r != f x y then
          IO.eprintln s!"{c.name}: Lean run {r.toNat} ≠ expected {(f x y).toNat} for {x.toNat}, {y.toNat}"
          bad := bad + 1
  stage "command layer"
  -- the Lean run of a command case agrees with the command layer's meaning (`call_soft_ok`, `call_hw_ok`)
  for c in allCases do
    if c.sem.isSome then
      for (x, y) in c.args do
        let r := simulate c x y
        match denote c x y with
        | none => IO.eprintln s!"{c.name}: no meaning for {x.toNat}, {y.toNat}"; bad := bad + 1
        | some (v, mem) =>
          if r.1 != v || (c.checkMem && r.2 != mem) then
            IO.eprintln s!"{c.name}: Lean run ≠ meaning for {x.toNat}, {y.toNat}"
            bad := bad + 1
  for c in allCases do
    if c.ctl.isSome then
      for (x, y) in c.args do
        let r := simulate c x y
        match denoteCtl c x y with
        | none => IO.eprintln s!"{c.name}: no meaning for {x.toNat}, {y.toNat}"; bad := bad + 1
        | some (v, mem) =>
          if r.1 != v || (c.checkMem && r.2 != mem) then
            IO.eprintln s!"{c.name}: Lean run ≠ Ctl.eval for {x.toNat}, {y.toNat}"
            bad := bad + 1
  stage "fast run"
  -- the fast Lean run (FastRun.lean) is the Lean run: result, buffer and panic, on every whole
  -- case it can run (kernels it knows)
  let mut nfast := 0
  let mut nkeep := 0
  for c in allCases do
    if !c.whole || c.big || c.cEntryName.isSome ||
        c.ops.any (fun | .jsrExt n => n != Mir.panicSym && (knownKernels.lookup n).isNone | _ => false) then
      continue
    let fastTrace := (← IO.getEnv "FAST_TRACE").isSome
    let fuel := ((← IO.getEnv "FAST_FUEL").bind (·.toNat?)).getD 100000
    if fastTrace then IO.eprintln s!"fast: {c.name}"
    for (x, y) in c.args do
      let t1 ← IO.monoMsNow
      let s := fastEnd c fuel x y
      if fastTrace then IO.eprintln s!"  pc {s.pc} trap {s.trap}: {(← IO.monoMsNow) - t1} ms"
      let fast := (s.g 0, (List.range memWords).map fun k => readWord s.mem (memBase + 2 * k))
      let pan := endsInPanic c.ops.toArray s
      nfast := nfast + 1
      if pan != leanPanics c x y || (!pan && fast != simulate c x y) then
        IO.eprintln s!"{c.name}: fast Lean run ≠ Lean run for {x.toNat}, {y.toNat}"
        bad := bad + 1
      if c.mir.isSome then
        if keepsCaller c fuel x y then nkeep := nkeep + 1 else
          IO.eprintln s!"{c.name}: sp or a callee-saved register changed{if pan then ", after a panic" else ""}, for {x.toNat}, {y.toNat}"
          bad := bad + 1
  IO.println s!"fast Lean run = Lean run on {nfast} vectors"
  IO.println s!"{nkeep} calls of compiled programs come back with C's sp and g8 to g11, also after a panic"
  stage "big: fast run vs copy"
  -- a big case: the fast Lean run of its first two vectors agrees with the plain Lean copy
  for c in allCases do
    if c.big then
      if let some f := c.ref then
        stage s!"  {c.name}"
        for (x, y) in c.args.take 2 do
          let s := fastEnd c 100000000 x y
          let pan := endsInPanic c.ops.toArray s
          if pan != (f x y).isNone || (!pan && some (s.g 0) != f x y) then
            IO.eprintln s!"{c.name}: fast Lean run ({pan}, {(s.g 0).toNat}) ≠ plain Lean copy for {x.toNat}, {y.toNat}"
            bad := bad + 1
  stage "big: Mir.runF vs copy"
  -- a big case: `Mir.run` agrees with the plain Lean copy, panics included
  for c in allCases do
    if c.big then
      if let (some f, some (prog, entry)) := (c.ref, c.mir) then
        stage s!"  {c.name}"
        for (x, y) in c.args do
          let args := [x, y, BitVec.ofNat 32 (2 * bigBase)]
          let pan := Mir.panicsF prog 10000000 entry args (fun _ => 0#16)
          let got := if pan == some false then
              (Mir.runF prog 10000000 entry args (fun _ => 0#16)).map (·.1) else none
          if pan != some (f x y).isNone || (f x y).isSome && got != f x y then
            IO.eprintln s!"{c.name}: Mir.runF ({pan}, {got.map (·.toNat)}) ≠ plain Lean copy for {x.toNat}, {y.toNat}"
            bad := bad + 1
      else
        IO.eprintln s!"{c.name}: a big case needs `ref` and `mir`"; bad := bad + 1
  stage "in-bounds"
  -- In-bounds (docs/TRANSLATION.md): every load, store and kernel read and write of a
  -- driver case's run stays in its buffers, the guard `Gd` of the translation proof, and every
  -- kernel's precondition holds: where `Mir.exec` has a result, `execG Gd` has one too (here its
  -- fast copy `execGF`; `execGF_execG` proves its result is `execG`'s). The guard is the case's buffers: on the big buffer `bigBufs`, else the
  -- 32 words. A case with stack arrays (`addrOf`) is outside the proved
  -- fragment (its guard holds no frame), and one that calls a routine that
  -- `kernelCallOk` does not know has no known reads: both are only counted.
  let mut nin := 0
  let mut nout := 0
  for c in allCases do
    if let some (prog, entry) := c.mir then
      if Mir.Program.usesAddrOf (Mir.live prog entry) || Mir.Program.otherForeign (Mir.live prog entry) then
        nout := nout + 1
        continue
      let G : Nat → Bool := if c.big then
          fun h => c.bigBufs.any fun (o, n) => bigBase + o / 2 ≤ h && h < bigBase + (o + n) / 2
        else fun h => memBase ≤ h && h < memBase + 2 * memWords
      for (x, y) in c.args do
        let args := [x, y, BitVec.ofNat 32 (2 * (if c.big then bigBase else memBase))]
        let m0 := if c.big then fun _ => 0#16 else (initState c x y).mem
        let fuel := if c.big then 10000000 else 100000
        if !Mir.runsF prog fuel entry args m0 then continue
        nin := nin + 1
        if !Mir.runsGF G prog fuel entry args m0 then
          IO.eprintln s!"{c.name}: an access leaves the case's buffers (execG has no result) for {x.toNat}, {y.toNat}"
          bad := bad + 1
  IO.println s!"in-bounds: execG has a result on {nin} driver-case inputs ({nout} cases with stack arrays or other routines not asked)"
  stage "Rattle vs copy"
  -- a Rattle case agrees with the plain Lean copy of its source, panics included
  for c in allCases do
    if c.big then continue
    if let some f := c.ref then
      for (x, y) in c.args do
        let ok := match f x y with
          | none => leanPanics c x y
          | some v => !leanPanics c x y && (simulate c x y).1 == v
        if !ok then
          IO.eprintln s!"{c.name}: Lean run ≠ plain Lean copy for {x.toNat}, {y.toNat}"
          bad := bad + 1
  stage "ctlFunction"
  -- the driver's code of a call-free function is `ctlFunction` of its translation into `Ctl`
  for f in demoProgram ++ [loopsFn] ++ rattleProg do
    if f.params ≤ 6 then
      if let some b := f.toCtl then
        for l in [Link.soft, .hw] do
          for at_ in [0, 37] do
            if f.code l (fun _ => 0) at_ != checkedFunction l f.frame at_ Mir.stackLim 0 b
                (Mir.Operand.loc f.locals).expr true f.maxA then
              IO.eprintln s!"{f.name}: driver code ≠ checkedFunction of toCtl at {at_}"
              bad := bad + 1
  stage "Lean run vs Mir"
  -- the Lean run of a driver case agrees with the MIR interpreter
  for c in allCases do
    if c.big then continue
    if let some (prog, entry) := c.mir then
      for (x, y) in c.args do
        let pan := Mir.panics prog 100000 entry [x, y, BitVec.ofNat 32 (2 * memBase)]
          (initState c x y).mem
        -- the fast interpreter of the big cases is `Mir.run` here
        let args := [x, y, BitVec.ofNat 32 (2 * memBase)]
        let fast := Mir.runF prog 100000 entry args (initState c x y).mem
        let slow := Mir.run prog 100000 entry args (initState c x y).mem
        let words := fun (r : Option (Word × (Nat → Half))) => r.map fun (v, m) =>
          (v, (List.range memWords).map fun k => readWord m (memBase + 2 * k))
        if Mir.panicsF prog 100000 entry args (initState c x y).mem != pan || words fast != words slow then
          IO.eprintln s!"{c.name}: Mir.runF ≠ Mir.run for {x.toNat}, {y.toNat}"
          bad := bad + 1
        if c.overflows x y then
          if !leanPanics c x y then
            IO.eprintln s!"{c.name}: the stack overflows for {x.toNat}, {y.toNat}, but the Lean run does not panic"
            bad := bad + 1
          continue
        if pan != some (leanPanics c x y) then
          IO.eprintln s!"{c.name}: Lean run panics: {leanPanics c x y}, Mir: {pan} for {x.toNat}, {y.toNat}"
          bad := bad + 1
        if pan == some true then continue
        match mirMeaning c x y with
        | none => IO.eprintln s!"{c.name}: no MIR meaning for {x.toNat}, {y.toNat}"; bad := bad + 1
        | some r =>
          if simulate c x y != r then
            IO.eprintln s!"{c.name}: Lean run ≠ Mir.run for {x.toNat}, {y.toNat}"
            bad := bad + 1
  stage "oracle"
  -- where the whole program is in the model (no C), the Lean run agrees with the oracle
  for c in allCases do
    if let some o := c.oracle then
      if c.cEntryName.isNone &&
          !(c.ops.any fun | .jsrExt n => (knownKernels.lookup n).isNone | _ => false) then
        for (x, y) in c.args do
          if (simulate c x y).1 != o x y c.memin then
            IO.eprintln s!"{c.name}: Lean run ≠ oracle for {x.toNat}, {y.toNat}"
            bad := bad + 1
  if bad > 0 then
    IO.eprintln s!"{bad} problems"
    return 1
  -- everything from here on is about the code that is written
  let mut moved := 0
  let mut allCases := allCases
  if sched then
    let mut new := #[]
    for c in allCases do
      if c.ops.length > 1000 then stage s!"--sched {c.name}, {c.ops.length} ops"
      match trE c.ops with
      | .error e => IO.eprintln s!"{c.name}: --sched: {e}"; return 1
      | .ok ops =>
        if ops != c.ops then moved := moved + 1
        new := new.push { c with ops, orig := some c.ops }
    allCases := new.toList
    IO.println s!"scheduled: {moved} of {allCases.length} cases changed"
  let mut sx := ["// Generated by vspa-isel-test (VspaModel/Backend/Test.lean). Do not edit.",
    "    .section .text", ""]
  let mut k := 0
  let mut loops : List (String × String) := []
  for c in allCases do
    let nm := c.asmName.getD s!"bk_{k}"
    loops := loops ++ Pack.PackOps.loopLabels nm c.ops
    sx := sx ++ (if c.whole then program nm c.ops else routine nm c.ops)
    k := k + 1
  -- specialized MIR: every generated file says so, and so does the image, by a symbol
  let note := (specialized.map (s!"// {·}\n")).getD ""
  let noteSym := if specialized.isSome then
    ["    .global _rattle_specialized_mir", "    .set _rattle_specialized_mir, 1"] else []
  writeSx pack s!"{dir}/cases.sx" ("\n".intercalate sx ++ "\n") note (loops := loops)
  -- the link-time stack assertion (tests/backend/Makefile): `stack_syms.sx` has the two symbols
  -- of every MIR case, named by the case; `stack/CASE.lcf` its two assertions; and
  -- `stack_asserts.lcf` those of the cases that are to run (not those meant to overflow), which
  -- this test's image appends to its command file
  let mirCases := allCases.filterMap fun c => c.mir.map fun (p, e) => (c, Mir.live p e, e)
  -- a case on the big buffer also gets `_rattle_big_need_CASE` and its assertion against
  -- `_rattle_big_size` (`Case.bigBytes`)
  let bigOf := fun (c : Case) => if c.big && c.bigBytes > 0 then some c.bigBytes else none
  match layoutChecks with
  | .ok text => IO.FS.writeFile s!"{dir}/Offsets.antt" text
  | .error e => IO.eprintln s!"layout: {e}"; return 1
  IO.FS.writeFile s!"{dir}/stack_syms.sx" (note ++ stackSyms (noteSym ++ mirCases.flatMap fun (c, p, e) =>
    stackSymLines (symSuffix c.name) (Mir.stackNeed p e + morePush c) (Mir.checkSize p) ++
      ((bigOf c).map (bigSymLines (symSuffix c.name))).getD []))
  let assertsOf := fun (c : Case) =>
    stackAsserts (symSuffix c.name) ++ (((bigOf c).map fun _ => bigAsserts (symSuffix c.name)).getD []) ++
      endAsserts (symSuffix c.name) c.ops c.big
  IO.FS.createDirAll s!"{dir}/stack"
  for (c, _, _) in mirCases do
    IO.FS.writeFile s!"{dir}/stack/{c.name}.lcf" ("\n".intercalate (assertsOf c) ++ "\n")
  let runs := mirCases.filter fun (c, _, _) => !(c.args.any fun (x, y) => c.overflows x y)
  IO.FS.writeFile s!"{dir}/stack_asserts.lcf"
    ("\n".intercalate (runs.flatMap fun (c, _, _) => assertsOf c) ++ "\n")
  -- the Lean runs' big buffer holds every case's
  for c in allCases do
    if c.bigBytes > 4 * bigWords then
      IO.eprintln s!"{c.name}: needs {c.bigBytes} bytes of the big buffer, which has {4 * bigWords}"
      return 1
  let n := allCases.length
  let entries := (allCases.zip (List.range n)).map fun (c, i) => c.cEntryName.getD s!"bk_{i}"
  let ext := ((allCases.zip (List.range n)).filter (·.1.cEntryName.isNone)).map fun (_, i) =>
    s!"extern u32 bk_{i}(u32, u32, u32 *);"
  let cfile := (specialized.map (s!"/* {·} */")).toList ++ ["/* Generated by vspa-isel-test. Do not edit. */", "#include <stdint.h>",
    "typedef uint32_t u32;", "typedef u32 (*bk_fn)(u32, u32, u32 *);"] ++ ext ++
    allCases.flatMap (·.cCode) ++
    ["bk_fn const bk_table[] = {" ++ ", ".intercalate entries ++ "};",
     s!"const unsigned bk_count = {n};",
     "/* 1: the case runs on g_big, not g_mem (Case.big) */",
     "const u32 bk_big[] = {" ++ ", ".intercalate (allCases.map fun c => if c.big then "1" else "0") ++ "};"]
  IO.FS.writeFile s!"{dir}/cases.c" ("\n".intercalate cfile ++ "\n")
  -- the stack limit the Lean runs take, for tests/backend/check_limit.py
  stage "stack need"
  -- `needOkB` of every MIR case's program with the driver's numbers (the premise the proofs take,
  -- `NeedAt`), and one program whose numbers are one short: refused
  for c in allCases do
    if let some (p, e) := c.mir then
      let p := Mir.live p e
      let rec_ := Mir.checkedSet p
      if !Mir.needOkB p (rec_.contains ·) (Mir.needOf p rec_ (p.length + 1)) then
        IO.eprintln s!"{c.name}: needOkB fails"; bad := bad + 1
  let p2 := [outerFn, innerFn]
  let short := fun n => Mir.needOf p2 [] 3 n - (if n == "outer" then 1 else 0)
  if Mir.needOkB p2 (fun _ => false) short then
    IO.eprintln "needOkB takes a need one short"; bad := bad + 1
  -- the static need of every MIR case (`Mir.stackNeed`), for the link-time check; a case that is
  -- meant to overflow is marked
  let needs := allCases.filterMap fun c => c.mir.map fun (p, e) =>
    s!"\{\"case\": \"{c.name}\", \"need\": {Mir.stackNeed (Mir.live p e) e + morePush c}, " ++
    s!"\"overflows\": {if c.args.any (fun (x, y) => c.overflows x y) then "true" else "false"}}"
  IO.FS.writeFile s!"{dir}/stack.json"
    (s!"\{\"sp_base\": {spBase}, \"stack_lim\": {Mir.stackLim.toNat}, \"stub_push\": 2, " ++
      s!"\"needs\": [{", ".intercalate needs}]}\n")
  for c in rattle do
    if let some (p, sym) := c.mir then
      let n := ((p.find? (·.name == sym)).map (·.params)).getD 0
      -- a twin's wrapper is `twin(a, b, mem)` in every twin case: the file is named by the case
      let (file, kinds) := if sym == "twin" then
          ((c.name.replace "rattle_unproved_" ""), [CArg.int, .int, .ptr])
        else (sym, List.replicate n CArg.int)
      -- only the functions the root reaches (`Mir.live`), as in its case
      writeSx pack s!"{dir}/{file}.sx" (Mir.sx .soft (Mir.live p sym) sym kinds sym tr |>.replace
        "// Generated by the VSPA backend driver (VspaModel/Backend/Driver.lean)."
        s!"// UNPROVED: Rattle MIR from {if specialized.isSome then "a specialized folder" else "the reference front end"}, through FromRattle.lean and Driver.lean.") note (calm (Mir.live p sym) sym kinds)
      IO.FS.writeFile s!"{dir}/{file}.need" s!"{Mir.stackNeed (Mir.live p sym) sym}\n"
      let bigL := if c.big && c.bigBytes > 0 then some c.bigBytes else none
      IO.FS.writeFile s!"{dir}/{file}_stack.sx" (note ++ stackSyms (noteSym ++ stackSymLines (symSuffix file)
        (Mir.stackNeed (Mir.live p sym) sym) (Mir.checkSize (Mir.live p sym)) ++
          ((bigL.map (bigSymLines (symSuffix file))).getD [])))
      IO.FS.writeFile s!"{dir}/{file}_stack.lcf" ("\n".intercalate (stackAsserts (symSuffix file) ++
        ((bigL.map fun _ => bigAsserts (symSuffix file)).getD []) ++ endAsserts (symSuffix file) c.ops c.big) ++ "\n")
  -- a program that needs the backend's runtime library and one that does not (§11.17), for the
  -- link test tests/backend/runtime/check.py
  for (what, p) in [("fill", Mir.Program.fill [fillerFn 64 0#32]), ("nofill", [fillerFn 64 0#32])] do
    writeSx pack s!"{dir}/runtime_{what}.sx" (Mir.sx .soft p "filler" [.int, .int] "rattle_filler" tr) "" (calm p "filler" [.int, .int])
  writeSx pack s!"{dir}/demo_main.sx" (Mir.sx .soft demoProgram "main" [.int, .int, .ptr] "rattle_main" tr) "" (calm demoProgram "main" [.int, .int, .ptr])
  stage "pack"
  -- with `--pack`: the packed code, run with the bundle step, must give what the unpacked run
  -- gives, and its results go into cases.json, for diff.py to compare with the ISS running the
  -- packed code (docs/PACK.md)
  let mut packed : List (Option (Array (List Op))) := allCases.map fun _ => none
  if pack then
    let ptxt ← IO.FS.readFile s!"{dir}/cases.sx"
    let mut out := []
    let mut nb := 0
    let mut nm := 0
    let mut nv := 0
    let mut nsc := 0
    let mut nsv := 0
    for (c, ci) in allCases.zip (List.range n) do
      match Pack.PackedRun.packedBundles ptxt (c.asmName.getD s!"bk_{ci}") c.ops with
      | .error e => IO.eprintln s!"{c.name}: packed code: {e}"; bad := bad + 1; out := out ++ [none]
      | .ok bs =>
        nb := nb + bs.size
        nm := nm + (bs.toList.filter fun b => (b.filter (· != .nop)).length ≥ 2).length
        for (x, y) in c.args do
          if c.big then continue
          if c.oracle.isNone then
            nv := nv + 1
            let (r1, m1) := simulate c x y
            let (r2, m2) := simulateB c bs x y
            if r1 != r2 || (c.checkMem && m1 != m2) then
              IO.eprintln s!"{c.name}: packed bundle run {r2.toNat} ≠ op run {r1.toNat} for {x.toNat}, {y.toNat}"
              bad := bad + 1
          if c.mir.isSome && leanPanics c x y != leanPanicsB c bs x y then
            IO.eprintln s!"{c.name}: packed bundle run panics differently for {x.toNat}, {y.toNat}"
            bad := bad + 1
        -- straight-line cases: also the run the theorems speak about (`runB`, `run_final`)
        if !c.whole && c.ops.all Pack.ScalarSound.straight then
          match Pack.PackedRun.packedPositions ptxt (c.asmName.getD s!"bk_{ci}") c.ops with
          | .error e => IO.eprintln s!"{c.name}: packed positions: {e}"; bad := bad + 1
          | .ok pos =>
            nsc := nsc + 1
            for (x, y) in c.args do
              if c.oracle.isNone then
                nsv := nsv + 1
                let (r1, m1) := simulateB c bs x y
                let (r2, m2) := simulateRunB c pos x y
                if r1 != r2 || (c.checkMem && m1 != m2) then
                  IO.eprintln s!"{c.name}: runB {r2.toNat} ≠ bundle run {r1.toNat} for {x.toNat}, {y.toNat}"
                  bad := bad + 1
        out := out ++ [some bs]
    packed := out
    IO.println s!"bundle runs of the packed code: {nb} bundles ({nm} with 2+ ops), {nv} vectors equal to the op runs"
    IO.println s!"runB (the theorems' run) on {nsc} straight-line cases: {nsv} vectors equal to the bundle runs"
    if bad > 0 then
      IO.eprintln s!"{bad} problems"
      return 1
  IO.FS.writeFile s!"{dir}/cases.json"
    ("[\n" ++ ",\n".intercalate ((allCases.zip packed).map fun (c, bs) => caseJson c bs) ++ "\n]\n")
  IO.println s!"{n} cases, {(allCases.map (·.args.length)).foldl (· + ·) 0} vectors → {dir}"
  return 0

end Vspa.Backend.Test

def main (args : List String) : IO UInt32 := Vspa.Backend.Test.main args
