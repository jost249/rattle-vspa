/-
Machine state of the VSPA2 (16 AU) for the executable semantics of straight-line and
hardware-loop `.sx` code (docs/MACHINE.md).

One step is one VLIW bundle. The AU pipeline is explicit state:
* `snaps`: the `rd` snapshots per source port, with the bundle that took them;
  an AU op in bundle K uses the newest snapshot of a bundle ≤ K−2.
* `ops`: AU results with their issue bundle; a `wr` in bundle J writes the newest
  result issued in a bundle ≤ J−4 (V holds it until the next op replaces it).
* `inflight` / `dataReg`: vector loads land 3 bundles after the `ld` in a single
  internal data register that `ld.<Rmode> Rn` commits into the VRA.
Timing facts: 🧪 ISS; docs/RULES.md T1–T3.
-/
import Std.Data.HashMap
import Std.Data.HashSet
import VspaModel.Arith.Lane
import VspaModel.Machine.NcoState

namespace Vspa.Machine

open Vspa.Arith.Lane (Prec SignMod)

/-- 64 fp32 AU lanes (one source register, or V). -/
abbrev Lanes := Array F32

def nLanes : Nat := 64
/-- Words per VRA register / DMEM line (16 AU: 1024 bits). -/
def lineWords : Nat := 32
/-- Halfwords per VRA register / DMEM line; DMEM addresses count halfwords. -/
def lineHalves : Nat := 64

def zeroLanes : Lanes := Array.replicate nLanes 0#32

/-! ## Source port modes (`set.Smode`) -/

/-- The stateless lane permutations of `set.Smode` beyond the ISA's basic modes (🧪 ISS
2026-12-21, oracle Smode probe: 64 lanes × 5 pointer offsets × single/half, `Step.readPort`). -/
inductive PermKind where
  /-- `S0word`, `S0group2nc`: one complex element broadcast as (re, −im, im, re). -/
  | cbcast
  /-- `S0i1r1i1r1`, `S2i1r1i1r1`: one complex element broadcast as (re, im). -/
  | i1r1
  /-- `S0i1i1r1r1`: one complex element as (re, re, im, im). -/
  | i1i1r1r1
  /-- `S0cplx1`: the constants (1, 0, 0, 1); `S1cplx1`: (1, 0); `S2cplx1`: (1, 0, 0, 0). -/
  | cplx1S0 | cplx1S1 | cplx1S2
  /-- `S2i1i2r1r2`: lanes (2, 0, 3, 1) of every 4 (no offset). -/
  | i1i2r1r2
  /-- `S1interp2nc`: each complex element on 2^(c+1) lane pairs, c = creg 24 (orders 5, 6: straight). -/
  | interp2nc
  /-- `S1i2i1r2r1`: the middle two of each 4 lanes swapped. -/
  | i2i1r2r1
  /-- `S1r2c`, `S1r2c_re0`, `S1r2c_im0`: each real element twice / as the im or re part. -/
  | r2c | r2cRe0 | r2cIm0
  /-- `S1r2c_conj`: `S1r2c` with every odd element negated (lanes 2, 3 of each 4). -/
  | r2cConj
  /-- `S1real_conj`: the lanes straight from the line start (no offset), odd lanes negated. -/
  | realConj
  /-- `S1cplx_conj`: `S1interp2nc` at order 0 with the odd lanes (im) negated; creg 24 has no
  effect. -/
  | cplxConj
  deriving Repr, BEq, DecidableEq, Inhabited

inductive SMode where
  | straight | hword | hlinecplx | real1 | zeros | interp2nr
  /-- `S1nco`: `rd S1` loads NCO samples instead of a VRA line (Machine/NcoState.lean). -/
  | nco
  /-- The stateless permutations (`PermKind`). -/
  | perm (k : PermKind)
  /-- `S0fft<n>`, `S2fft<n>` (0: `fftn`): the two sources of radix-2 butterflies while the FFT switch in control
  register 15 is on (`fftOn`), another name of a mode above while it is off (`fftAlias`). -/
  | fft (n : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

structure PortMode where
  mode : SMode := .straight
  sign : SignMod := {}
  deriving Repr, BEq, Inhabited

/-! ## VRA address generators (rS0, rS1, rS2, rV, rSt) -/

/-- One RAG register set (ISA 03d §4.9.1). All fields are the raw register values. -/
structure Rag where
  ptr    : Nat := 0
  incr   : Int := 0
  start1 : Nat := 0
  wrap1  : Nat := 0
  start2 : Nat := 0
  wrap2  : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Port numbers of the RAG sets. -/
def pS0 : Nat := 0
def pS1 : Nat := 1
def pS2 : Nat := 2
def pV  : Nat := 3
def pSt : Nat := 4

/-- Width of the ptr register: 9 bits, rSt 3 bits. -/
def ragBits (port : Nat) : Nat := if port == pSt then 3 else 9

/-- RAG pointer update after an access (ISA 03d §4.9.1.2, verbatim algorithm). -/
def Rag.step (r : Rag) (bits : Nat) : Rag :=
  let m : Int := (2 ^ bits : Nat)
  let nxt : Nat := ((r.ptr + r.incr) % m).toNat
  let b1 := !(r.start1 == 0 && r.wrap1 == 0)
  let b2 := !(r.start2 == 0 && r.wrap2 == 0)
  let nxt :=
    if b1 && b2 then
      if r.ptr == r.wrap1 then r.start2 else if r.ptr == r.wrap2 then r.start1 else nxt
    else if b1 then
      if r.ptr == r.wrap1 then r.start1 else nxt
    else nxt
  { r with ptr := nxt }

/-! ## Pipeline records -/

/-! Pipeline time is relative: records carry their age (bundles since they were made) or the
bundles until they are due, and every bundle ages them. No decision compares absolute bundle
numbers, so the control state of a loop body is the same in every iteration. -/

/-- An `rd` snapshot: the source register value it produced and its age. -/
structure Snap where
  age : Nat
  v : Lanes
  /-- Lanes whose value the model does not know (see `St.vraU`). -/
  u : Array Bool
  /-- Vprec before the rd's bundle. A `wr` does not use it (`St.wrOps`). -/
  vprec : Prec
  deriving Inhabited

inductive OpKind where
  | real | cplx | clr
  deriving Repr, BEq, Inhabited

/-- An AU result in V. `vprec` is the one of the op's newest rd; a `wr` replaces it by the
Vprec 6 bundles before the wr (`St.wrOps`). -/
structure OpRes where
  /-- Bundles since the op issued. -/
  age   : Nat
  v     : Lanes
  kind  : OpKind
  vprec : Prec
  /-- Bundle index (pc) of the op. -/
  line  : Nat
  u     : Array Bool
  deriving Inhabited

/-- A DMEM line on its way to the data register. -/
structure Landing where
  /-- Bundles until it reaches the data register (3 at the `ld`, 0 = arrives in this bundle). -/
  due  : Nat
  /-- The aligned line, 32 words. -/
  line : Array Word
  /-- Bits [5:0] of the halfword address of the `ld` (the `h2l`/`l2h` split). -/
  off  : Nat
  /-- Undefined words of the line. -/
  lineU : Array Bool
  deriving Inhabited

/-! ## IP registers (`mvip`, docs/MACHINE.md "IP registers")

The machine holds no IP-register contents. Status and DMA registers change underneath the core,
so a read is answered by the environment (`St.ipRead`), and a write is only logged
(`St.ipLog`) for whoever plays the peripherals (the multi-core side, a test harness). -/

/-- One `mvip` access. -/
inductive IpOp where
  /-- A write of the bits of `val` under `mask`; the others keep their value
  (ISA: ip[i] ← (val & mask) | (ip[i] & ~mask); full-word forms: mask = all ones). -/
  | wr (val mask : Word)
  /-- A read under `mask` (gX ← ip[i] & mask); `got`: the environment's answer (`none`: the
  read faulted, see `St.ipRead`). -/
  | rd (mask : Word) (got : Option Word)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- An entry of the access log. -/
structure IpAcc where
  /-- Bundle number (`St.k`) and bundle index (`St.pc`) of the access. -/
  k   : Nat
  pc  : Nat
  /-- Word index (byte offset / 4). -/
  idx : Nat
  op  : IpOp
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The environment's answer to a read: from the log before the bundle, the bundle number and
the word index. `none`: no answer; the read is a fault. -/
abbrev IpEnv := Array IpAcc → Nat → Nat → Option Word

/-- No answers: every `mvip` read faults (the default of `St`). -/
def IpEnv.none : IpEnv := fun _ _ _ => Option.none

/-- Plain storage: each register holds what was written to it (masked writes merged in log
order) over `init`; a read is answered only if every bit is known (`init` gives the register,
or the writes since covered all 32 bits). No read side effects, no write-1-to-clear, no
hardware updates: meant for tests and for registers that are plain storage. -/
def IpEnv.store (init : Nat → Option Word) : IpEnv := fun log _ i =>
  let start : Word × Word := match init i with
    | some v => (v, BitVec.allOnes 32)
    | Option.none => (0#32, 0#32)
  let (v, known) := log.foldl (fun (v, known) a =>
    if a.idx == i then
      match a.op with
      | .wr x m => ((v &&& ~~~m) ||| (x &&& m), known ||| m)
      | .rd _ _ => (v, known)
    else (v, known)) start
  if known == BitVec.allOnes 32 then some v else Option.none

/-- One active hardware loop. -/
structure Frame where
  start : Nat
  stop  : Nat
  /-- Iterations still to run, the current one included. -/
  left  : Nat
  deriving Repr, Inhabited

/-- Vprec before each of the last 6 bundles: `h1` one bundle ago, `h6` six bundles ago. -/
structure VHist where
  h1 : Prec := .single
  h2 : Prec := .single
  h3 : Prec := .single
  h4 : Prec := .single
  h5 : Prec := .single
  h6 : Prec := .single
  deriving Repr, Inhabited, DecidableEq

/-- One bundle passes that started under Vprec `p`. -/
def VHist.push (h : VHist) (p : Prec) : VHist := ⟨p, h.h1, h.h2, h.h3, h.h4, h.h5⟩

/-- Vprec was `p` before each of the last 6 bundles. -/
def VHist.const (p : Prec) : VHist := ⟨p, p, p, p, p, p⟩

structure St where
  a      : Array Word := Array.replicate 20 0#32
  g      : Array Word := Array.replicate 12 0#32
  creg   : Std.HashMap Nat Nat := {}
  /-- VRA: register r, word w at index 32·r + w; halfword h of a register is the low
  (h even) or high (h odd) half of word h/2 (🧪 ISS: even lane in the low half-word). -/
  vra    : Array Word := Array.replicate 256 0#32
  /-- Per VRA halfword (64·r + h): the model does not know its value. At entry the whole VRA
  is unknown (whatever the caller left); a DMEM word written from an unknown halfword is
  reported as undefined output instead of being compared. -/
  vraU   : Array Bool := Array.replicate 512 true
  rag    : Array Rag := Array.replicate 5 {}
  sprec  : Array Prec := #[.single, .single, .single]
  auPrec : Prec := .single
  vPrec  : Prec := .single
  mode   : Array PortMode := #[{}, {}, {}]
  /-- Newest first, per port. -/
  snaps  : Array (List Snap) := #[[], [], []]
  /-- Newest first. -/
  ops    : List OpRes := []
  inflight : List Landing := []
  /-- Scalar loads in flight: (landing bundle, destination, value). -/
  sload    : List (Nat × Nat × Word) := []
  dataReg  : Option Landing := none
  /-- DMEM by 32-bit word address (= halfword address / 2). Unwritten words read 0. -/
  dmem   : Std.HashMap Nat Word := {}
  /-- DMEM words written with unknown content. Words never written are unknown too. -/
  dmemU  : Std.HashSet Nat := {}
  loops  : List Frame := []
  /-- Bit-reversed addressing per aX: (size code, address of the previous access). The first
  `.br` access after `set.br` uses the address latched by `set.br` (🧪 ISS: "the first bit-reversed access uses the address of the previous one"). -/
  br     : Std.HashMap Nat (Nat × Nat) := {}
  /-- `set.rot` mode of `ror` (`R0R1r2` and `R2R3r2`; the others are not modelled). -/
  rot    : Option String := none
  /-- Iteration count of the last `set.loop`. -/
  loopCnt : Option Nat := none
  pc     : Nat := 0
  /-- Bundles executed so far (the K of the timing rules). -/
  k      : Nat := 0
  /-- Delay slots left before a taken jump / `rts` takes effect, and its target. -/
  jump   : Option (Nat × Option Nat) := none
  halted : Bool := false
  /-- Uses of state that the model does not know (initial source registers, …). -/
  notes  : Array String := #[]
  /-- The first data-dependent fault (an odd address, …). Execution goes on (the faulting
  access uses the address rounded down) and `run` reports the fault as an error when the
  routine returns: control never branches on data, so proofs can evaluate the control flow
  symbolically and discharge the fault condition once, at the end. -/
  fault  : Option String := none
  /-- The NCO (Machine/NcoState.lean). -/
  nco    : Nco := {}
  /-- The environment's answers to `mvip` reads (see `IpEnv`). Never written by the machine;
  the caller sets it (a harness, the multi-core side, a proof's hypothesis). Default: no
  answers, so a routine that reads an IP register faults unless the caller says what it reads. -/
  ipRead : IpEnv := IpEnv.none
  /-- Every `mvip` access, in program order (within a bundle: instruction order). Only
  appended to by the machine; whoever consumes it may cut it between bundles (the machine reads
  it only through `ipRead`). -/
  ipLog  : Array IpAcc := #[]
  /-- Vprec before each of the last 6 bundles, for `wr` (`St.wrOps`). -/
  vHist  : VHist := {}
  deriving Inhabited

/-- The AU results as a `wr` sees them: it writes in the format of the newest `set.prec` ≥ 7
bundles before the wr, wherever the rd of the op was (🧪 ISS 2026-12-22, `set.prec` at every place
from before the rd up to the wr, wr 6..16 bundles after the rd). -/
def St.wrOps (s : St) : List OpRes := s.ops.map fun o => { o with vprec := s.vHist.h6 }

/-- Record a fault if `bad` (the first one wins). The condition only enters the `fault` field. -/
def St.check (s : St) (bad : Bool) (msg : String) : St :=
  { s with fault := if bad then s.fault.orElse (fun _ => some msg) else s.fault }

/-- A note if `c`; the condition only enters the `notes` field. -/
def St.noteIf (s : St) (c : Bool) (msg : String) : St :=
  { s with notes := if c then s.notes.push msg else s.notes }

/-! ## VRA access -/

def St.vraWord (s : St) (r w : Nat) : Word := s.vra[(r % 8) * 32 + (w % 32)]!

def St.vraHalf (s : St) (r h : Nat) : BitVec 16 :=
  let w := s.vraWord r (h / 2)
  if h % 2 == 0 then w.setWidth 16 else (w >>> 16).setWidth 16

def St.vraHalfU (s : St) (r h : Nat) : Bool := s.vraU[(r % 8) * 64 + (h % 64)]!

def St.vraWordU (s : St) (r w : Nat) : Bool :=
  s.vraHalfU r (2 * (w % 32)) || s.vraHalfU r (2 * (w % 32) + 1)

def St.setVraWord (s : St) (r w : Nat) (x : Word) (u : Bool := false) : St :=
  let h := (r % 8) * 64 + 2 * (w % 32)
  { s with vra := s.vra.set! ((r % 8) * 32 + (w % 32)) x,
           vraU := (s.vraU.set! h u).set! (h + 1) u }

def St.setVraHalf (s : St) (r h : Nat) (x : BitVec 16) (u : Bool := false) : St :=
  let w := s.vraWord r (h / 2)
  let w' : Word :=
    if h % 2 == 0 then (w &&& 0xFFFF0000#32) ||| x.setWidth 32
    else (w &&& 0x0000FFFF#32) ||| (x.setWidth 32 <<< 16)
  let t := { s with vra := s.vra.set! ((r % 8) * 32 + (h % 64) / 2) w' }
  { t with vraU := t.vraU.set! ((r % 8) * 64 + (h % 64)) u }

/-- Bit reversal of halfword address `a` for FFT size 32·2^c: bits [5+c : 1] mirrored
(ISA 02 §3.2.2.5 Table 5). -/
def brAddr (c a : Nat) : Nat :=
  let m := 5 + c
  let field := (a >>> 1) % 2 ^ m
  let rev := (List.range m).foldl (fun acc i => acc * 2 + (field >>> i) % 2) 0
  (a >>> (m + 1) <<< (m + 1)) + rev * 2 + a % 2

/-! ## DMEM access (halfword addresses) -/

def St.memWord (s : St) (wa : Nat) : Word := s.dmem.getD wa 0#32

def St.memWordU (s : St) (wa : Nat) : Bool := !s.dmem.contains wa || s.dmemU.contains wa

/-- The aligned 32-word line containing halfword address `ha`, with its unknown words. -/
def St.memLine (s : St) (ha : Nat) : Array Word × Array Bool :=
  let base := (ha / lineHalves) * lineWords
  ((List.range lineWords).toArray.map fun i => s.memWord (base + i),
   (List.range lineWords).toArray.map fun i => s.memWordU (base + i))

def St.setMemLine (s : St) (ha : Nat) (ws : Array Word) (us : Array Bool) : St :=
  let base := (ha / lineHalves) * lineWords
  (List.range lineWords).foldl (fun t i =>
    { t with dmem := t.dmem.insert (base + i) ws[i]!,
             dmemU := if us[i]! then t.dmemU.insert (base + i) else t.dmemU.erase (base + i) }) s

end Vspa.Machine
