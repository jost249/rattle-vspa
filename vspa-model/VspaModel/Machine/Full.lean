/-
The whole program on one machine (docs/MACHINE.md, "The whole program").

`Machine.step` (Run.lean) runs the vector kernels: one routine, no compare flags, no stack pointer, no
jump but the hardware loop. `Full.step` here is one bundle of a whole program: scalar code as Rattle's
backend emits it, and the kernels it calls. It is a hull around `Machine.step`, which stays as it is:

* the state is the kernel machine's (`St.m`) and what scalar code has besides: the stack pointer, the
  compare flags, the hardware return stack, a jump on its way;
* a program is a list of segments, each a text with labels. A kernel's text is a segment (all of it runs
  by `Machine.step`), scalar code is another. Where the linker puts them in program memory is no part of
  the model: a code address is what `Seg.addr` says, and only `mv gD, L` and `jmp gR` see it;
* a bundle does `Machine.step` with the ops that `Machine.decode` knows (a `nop` in place of the others),
  so AU results, vector loads and the NCO age across scalar code as across a kernel's; then the ops of
  `SOp`, all of which read the state before the bundle.

Every rule names where the ISS measured it: `tests/backend` (docs/BACKEND.md), or `tests/full` (this
machine against the ISS, scalar code around AU work and kernel calls).
-/
import VspaModel.Target
import VspaModel.Machine.Run
import VspaModel.Backend.Scalar

namespace Vspa.Machine.Full

open Vspa.Sx
open Vspa.Backend (Cond Alu COp FlagY)

/-! ## Instructions -/

/-- Where a jump goes: a bundle of a segment, or a routine that is not part of the program. -/
inductive Tgt where
  | loc (seg pc : Nat)
  | ext (name : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The address of a memory op, in half-words. -/
inductive AMode where
  /-- `[aB+n]`, `[aB-n]` -/
  | off (b : Reg) (n : Int)
  /-- `[sp+n]`, `[sp-n]` -/
  | sp (n : Int)
  /-- `[aB]+n`: at `aB`, which then steps by `n`. -/
  | post (b : Reg) (pm : PostMod)
  /-- `[aB+gI]` (`k` = 1), and with `.x2` twice the index (`k` = 2). -/
  | idx (b i : Reg) (k : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `ld`, `ldh`, `ldh.s`. -/
inductive LdKind where
  | word | half | halfS
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The scalar ops beyond `Machine.Instr`. -/
inductive SOp where
  /-- `mv dst, x` -/
  | mv (dst : Reg) (x : Src)
  /-- `op dst, x, y`; in the two-operand forms `x` is `dst`. -/
  | alu (o : Alu) (dst : Reg) (x y : Src)
  | not (dst : Reg) (x : Src)
  | cmp (x y : Src)
  /-- `mv.<c> dst, x` -/
  | mvc (c : Cond) (dst : Reg) (x : Src)
  /-- `op.<c> dst, x, y`; in the two-operand forms `x` is `dst`. -/
  | aluc (c : Cond) (o : COp) (dst : Reg) (x y : Src)
  | btst (x : Src) (n : Nat)
  /-- `add sp, n`, `sub sp, n` -/
  | addSp (n : Int)
  /-- `mv dst, sp` -/
  | fromSp (dst : Reg)
  /-- `mv sp, x` -/
  | toSp (x : Src)
  | ld (k : LdKind) (dst : Reg) (m : AMode)
  /-- `st` (all 32 bits), `sth` (the low half). -/
  | st (half : Bool) (m : AMode) (x : Reg)
  /-- `st SYM, x`: all 32 bits of a register or a constant at the half-word `h`. -/
  | stAbs (h : Nat) (x : Src)
  /-- `jmp L`, `jmp.<c> L` -/
  | jmp (c : Option Cond) (t : Tgt)
  /-- `jmp gR` -/
  | jmpR (r : Reg)
  | jsr (t : Tgt)
  /-- `done`: the core sleeps until the next go. -/
  | done
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The register an op writes for the next bundle. -/
def SOp.direct? : SOp → Option Reg
  | .alu o d _ _ => if o.latency = 0 then some d else none
  | .mv d _ | .not d _ | .mvc _ d _ | .aluc _ _ d _ _ | .fromSp d => some d
  | _ => none

def SOp.isJump : SOp → Bool
  | .jmp _ _ | .jmpR _ | .jsr _ | .done => true
  | _ => false

/-! ## Programs -/

/-- One text. `p.code` holds the ops `Machine.step` runs, `ext` the others, bundle by bundle. A bundle of
nothing but scalar ops is all in `ext` (`rts` excepted). -/
structure Seg where
  p : MProg
  ext : Array (List SOp) := #[]
  /-- The code address of each bundle, as `mv gD, L` gives it (empty: no address is taken). -/
  addr : Array Nat := #[]

structure Prog where
  segs : List Seg

/-- The bundle at a code address. -/
def Prog.find (P : Prog) (x : Nat) : Option Tgt :=
  (P.segs.zipIdx.findSome? fun (sg, i) => (sg.addr.idxOf? x).map (Tgt.loc i ·))

/-- The routine `_name`. -/
def Prog.entry (P : Prog) (name : String) : Option (Nat × Nat) :=
  P.segs.zipIdx.findSome? fun (sg, i) => (sg.p.labels.lookup name).map (i, ·)

/-! ## State -/

structure St where
  /-- The registers, memory, vector and AU state, NCO, hardware loops; `m.pc` is the bundle. -/
  m : Machine.St := {}
  /-- The segment of `m.pc`. -/
  seg : Nat := 0
  /-- The stack pointer, in half-words. -/
  sp : Word := 0
  /-- The operands of the last `cmp` whose flags are visible. -/
  flags : Word × FlagY := (0, (0 : Word))
  /-- A `cmp` whose flags are not visible yet, and the bundles that still see the old ones. -/
  flagsP : Option (Word × FlagY × Nat) := none
  /-- The return addresses that the program's own `jsr`s pushed, newest first. -/
  rs : List (Nat × Nat) := []
  /-- The entries of the hardware return stack below them (the caller's). -/
  below : Nat := 1
  /-- A taken jump: delay bundles left before it takes effect, and its target. -/
  jump : Option (Nat × Tgt) := none
  /-- `g0`–`g11` before the last bundle (`jmp gR` reads them). -/
  gPrev : Array Word := Array.replicate 12 0#32
  /-- Stores at an odd half-word address in the last three bundles: how many bundles ago, less one. -/
  odd : List Nat := []
  /-- The routine outside the program that the run went to (`_name`), or `sleep`: it stops there. -/
  out : Option String := none
  /-- The program has returned to its caller. -/
  halted : Bool := false

/-- `St.out` of a core that sleeps. A routine's name starts with `_`. -/
def sleep : String := "done"

/-- A `done` has put the core to sleep. -/
def St.asleep (s : St) : Bool := s.out == some sleep

/-- **The core after a reset**: control register 22 is 1 and 4 is 0 (docs/STARTUP.md), the hardware return
stack is empty, nothing is in flight, the AU and the modes are as `Machine.St` starts them. Registers, `sp`
and memory are what they are. -/
def reset (a g : Array Word) (dmem : Std.HashMap Nat Word) (sp : Word) : St where
  m := { a, g, dmem, creg := ({} : Std.HashMap Nat Nat).insert 22 1 }
  sp := sp
  below := 0
  gPrev := g

/-! ## One bundle -/

/-- The half-word address. `ld` and `st` at an odd one use the even one below it. Bit 31 of an address register does not count: on the ISS
only bits 0 to 19 do (docs/MACHINE.md, `tests/machine/addr`), and the model says no more than it needs. `sp` does not wrap here, and stays at 0
below it (no program gets there). -/
def AMode.addr (s : St) : AMode → Nat
  | .off b n => (((s.m.reg b).toNat + n) % 2 ^ 31).toNat
  | .sp n => (s.sp.toNat + n).toNat
  | .post b _ => (s.m.reg b).toNat % 2 ^ 31
  | .idx b i k => ((s.m.reg b).toNat + k * (s.m.reg i).toNat) % 2 ^ 31

/-- An `a` register keeps the low `Target.addrBits` bits of a stepped address (`Backend.stepA`). -/
def AMode.cut (b : Reg) (v : Word) : Word := if b.isA then BitVec.ofNat 32 (v.toNat % 2 ^ Vspa.Target.addrBits) else v

/-- `add` and `sub` into an `a` register clear the high bits like a step; the other ops and `mv` keep all 32. -/
def _root_.Vspa.Backend.Alu.cut (o : Alu) (d : Reg) (v : Word) : Word := match o with | .add | .sub => AMode.cut d v | _ => v

/-- The pointer steps by its post-modification, for the next bundle (`tests/backend` `formCases`). -/
def AMode.step (s : St) (t : Machine.St) : AMode → Machine.St
  | .post b pm => t.setReg b (AMode.cut b (postMod s.m (s.m.reg b) pm))
  | _ => t

/-- The number of a register in `sload`. -/
def regNo (r : Reg) : Nat := if r.isA then r.n else 100 + r.n

/-- A register write that `lat` more bundles do not see. (The bundle has aged already, so a write that
lands `lat` bundles later has `lat - 1` to go.) -/
def writeReg (t : Machine.St) (d : Reg) (v : Word) (lat : Nat) : Machine.St :=
  if lat = 0 then t.setReg d v else { t with sload := t.sload ++ [(lat - 1, regNo d, v)] }

/-- The half-word at `h`. -/
def halfAt (m : Machine.St) (h : Nat) : Half :=
  if h % 2 = 0 then (m.memWord (h / 2)).extractLsb' 0 16 else (m.memWord (h / 2)).extractLsb' 16 16

def LdKind.read (m : Machine.St) (h : Nat) : LdKind → Word
  | .word => m.memWord (h / 2)
  | .half => (halfAt m h).setWidth 32
  | .halfS => (halfAt m h).signExtend 32

/-- Store the word `v`, or with `half` its low half, at `h`. An unknown word stays unknown after a
half-word store. -/
def store (t : Machine.St) (h : Nat) (half : Bool) (v : Word) : Machine.St :=
  let w := h / 2
  let old := t.memWord w
  let x : Word := if !half then v
    else if h % 2 = 0 then old.extractLsb' 16 16 ++ v.extractLsb' 0 16
    else v.extractLsb' 0 16 ++ old.extractLsb' 0 16
  { t with dmem := t.dmem.insert w x,
           dmemU := if !half then t.dmemU.erase w
             else if t.memWordU w then t.dmemU.insert w else t.dmemU }

/-- Whether the condition holds for the flags that the bundle sees. -/
def St.holds (s : St) (c : Cond) : Bool := c.on s.flags.1 s.flags.2

/-- What `op` does: it reads `s`, the state before the bundle, and writes onto `t`. -/
def exec (P : Prog) (s t : St) : SOp → M St
  | .mv d x => pure { t with m := t.m.setReg d (s.m.src x) }
  -- `div`, `mod` land 6 bundles later; shifts take the amount modulo 32; `mpy` lands 3 bundles later (`tests/backend` binaryCases, formCases);
  -- together with a `div` of 3 bundles before into the same register it stops the ISS (an assertion there)
  | .alu o d x y =>
    if o.latency = 3 && t.m.sload.any (fun l => l.1 == 2 && l.2.1 == regNo d) then
      throw s!"mpy and an earlier div land in {d.name} together (the ISS stops)"
    else pure { t with m := writeReg t.m d (o.cut d (o.eval (s.m.src x) (s.m.src y))) o.latency }
  | .not d x => pure { t with m := t.m.setReg d (~~~ (s.m.src x)) }
  -- the bundle after a `cmp` still sees the old flags (`tests/backend` ifCases, formCases)
  | .cmp x y => pure { t with flagsP := some (s.m.src x, s.m.src y, 1) }
  | .mvc c d x => pure (if s.holds c then { t with m := t.m.setReg d (s.m.src x) } else t)
  -- Z and N from the bit, C and V from the last `cmp`, also one in the bundle before (whose flags `t` has already): `tests/machine/btst.py`, all 32 bits, 98,304
  -- conditions read, 0 wrong
  | .btst x n => pure { t with flagsP := some (t.flags.1, ⟨t.flags.2.y, some (s.m.src x &&& (1#32 <<< n))⟩, 1) }
  -- the condition as for `mv.<c>`: the register keeps its value if it doesn't hold, and the flags stay as they are in both cases
  -- (ISS, 2026-12-23, `tests/machine/cond_alu.py`: 26 forms, 13 conditions, 43,264 inputs, 21,645 of them with the condition true)
  | .aluc c o d x y => pure (if s.holds c then { t with m := t.m.setReg d (o.alu.eval (s.m.src x) (s.m.src y)) } else t)
  -- `sp` is seen by the next bundle (`tests/backend` callCases, formCases)
  | .addSp n => pure { t with sp := Vspa.Backend.cutSp (t.sp + BitVec.ofInt 32 n) }
  | .fromSp d => pure { t with m := t.m.setReg d s.sp }
  | .toSp x => pure { t with sp := Vspa.Backend.cutSp (s.m.src x) }
  -- lands 3 bundles later (`tests/backend` loadCases, formCases). The line and the offset also replace
  -- the vector load data (`tests/machine` dreg.sx, `tests/full`)
  | .ld k d m =>
    let h := m.addr s
    let (ln, lu) := s.m.memLine h
    let t' := writeReg (m.step s t.m) d (k.read s.m h) 3
    pure { t with m := { t' with
      inflight := t'.inflight ++ [{ due := 2, line := ln, off := h % lineHalves, lineU := lu }] } }
  -- the next bundle reads the new value (`tests/backend` storeCases, formCases)
  | .st half m r =>
    let h := m.addr s
    let t := { t with m := store (m.step s t.m) h half (s.m.reg r) }
    if h % 2 = 0 then pure t else
      -- at an odd address the store also sets bit 0 of the offset of a line that was loaded one bundle
      -- before (ISS only; `ld.h2l` then stops, `Machine.phaseVra`), and see `h2lClash` (`tests/full` h2l)
      pure { t with odd := 0 :: t.odd,
                    m := { t.m with inflight := t.m.inflight.map fun l =>
                      if l.due == 1 then { l with off := l.off ||| 1 } else l } }
  -- as `st` (`tests/full` panic.sx: C's `rattle_panic` is such a store in the delay bundle of its `rts`)
  | .stAbs h x =>
    if h % 2 = 0 then pure { t with m := store t.m h false (s.m.src x) }
    else throw "st to an odd absolute address (not modelled)"
  -- two delay bundles, whether taken or not (`tests/backend` ifCases, ctlCases)
  | .jmp c x => pure (if (c.map s.holds).getD true then { t with jump := some (1, x) } else t)
  -- reads `gR` one bundle earlier than other ops (`tests/full` jmpr)
  | .jmpR r =>
    match P.find (s.gPrev[r.n]!).toNat with
    | some x => pure { t with jump := some (1, x) }
    | none => throw s!"jmp {r.name}: no bundle at code address {(s.gPrev[r.n]!).toNat}"
  -- the return address goes to the hardware return stack of 16 entries; one more stops the ISS
  -- (`tests/backend` callCases, `tests/full` depth)
  | .jsr x =>
    if s.rs.length + s.below < 16 then
      pure { t with jump := some (1, x), rs := (s.seg, s.m.pc + 3) :: s.rs }
    else throw "too many nested jsrs"
  -- no bundle behind it runs, a store of the bundle before arrives; registers, modes, control registers and
  -- the newest AU result are as before at the next go, which starts at address 0 (ISS, docs/MACHINE.md). A
  -- load needs three bundles before it (ISA manual §4.8.3); this asks for four
  | .done =>
    if !s.m.sload.isEmpty || !s.m.inflight.isEmpty then throw "done with a load or a result in flight"
    else if !s.m.loops.isEmpty then throw "done in a hardware loop (not modelled)"
    else pure { t with out := some sleep }

/-- The flags of the last `cmp` become visible after one bundle. -/
def ageFlags (s : St) : St :=
  match s.flagsP with
  | some (x, y, w) => if w ≤ 1 then { s with flags := (x, y), flagsP := none }
      else { s with flagsP := some (x, y, w - 1) }
  | none => s

/-- Control goes to `x`. -/
def goto (t : St) (x : Tgt) : M St :=
  if !t.m.loops.isEmpty then throw "a jump out of a hardware loop (not modelled)" else
  match x with
  | .loc i pc => pure { t with seg := i, m := { t.m with pc := pc } }
  | .ext n => pure { t with out := some n }

/-- Behind the ops of a bundle: a jump of an earlier bundle counts down its delay bundles, a return
takes the newest return address. `s` is the state before the bundle, `t` after its ops. -/
def control (s t : St) : M St :=
  match s.jump with
  | some (0, x) => goto { t with jump := none } x
  | some (n + 1, x) => pure { t with jump := some (n, x) }
  | none =>
    if t.m.halted then
      match t.rs with
      | (i, pc) :: rest => goto { t with m := { t.m with halted := false }, rs := rest } (.loc i pc)
      | [] => pure { t with halted := true }
    else pure t

/-- A jump beside or in the delay bundles of another: the run stops. (`Machine.step` stops on an `rts` in
the delay bundles of an `rts`.) A `set.creg 15` there stops too: the bundle behind the jump would see it too early (`Machine.fftEarly`). -/
def jumpClash (s : St) (ins : List Instr) (xs : List SOp) : Bool :=
  let js := (xs.filter SOp.isJump).length
  let r := ins.any fun | .rts => true | _ => false
  let c15 := ins.any fun | .setCreg 15 _ => true | _ => false
  (0 < js || r || c15) && s.jump.isSome || 0 < js && (r || s.m.jump.isSome) || 1 < js

/-- An `ld.h2l` (`l2h`, `l2h_h2l`, `h2l_l2h`) three bundles behind a store at an odd half-word address: on the ISS the store sets bit 0
of the line's offset for just that bundle (`tests/full` h2l), on the chip it does not (docs/MACHINE.md).
The run stops. -/
def h2lClash (s : St) (ins : List Instr) : Bool :=
  s.odd.contains 2 && ins.any fun | .ldR md _ => md != .normal | _ => false

/-- `sth` beside `rmad`, `rmac`, `mads` or `maf`, and `ldh.s` beside `mads`: on the ISS the AU result is
wrong; on the chip it is right for both (one board; docs/MACHINE.md, `vspa-check`
T17-sth-au, T17-ldhs-mads). The run stops. -/
def halfAu (ins : List Instr) (xs : List SOp) : Bool :=
  xs.any (fun | .st true _ _ => true | _ => false) &&
    ins.any (fun | .rmad | .rmac | .mads | .maf => true | _ => false) ||
  xs.any (fun | .ld .halfS _ _ => true | _ => false) && ins.contains .mads

/-- Control registers 4 and 22 are 0 and the switches in 15 are off, as compiled code needs them. -/
def modesOk (m : Machine.St) : Bool := m.cregD 4 == 0 && m.cregD 22 == 0 && m.cregD 15 == 0

/-- With 1 in control register 4 `add` and `sub` set the flags, with 1 in 22 memory ops use other addresses
(ISS, docs/MACHINE.md "Control registers"). No rule here knows that, so the run stops, unless the bundle does
nothing but set control registers. A new value holds from the next bundle on. -/
def modeClash (s : St) (ins : List Instr) (xs : List SOp) : Bool :=
  !modesOk s.m && !(xs.isEmpty && ins.all fun | .setCreg _ _ | .nop => true | _ => false) &&
    !(s.m.cregD 4 == 0 && s.m.cregD 22 == 0 && fftOps s.m ins)

/-- **One bundle of the program.** -/
def step (P : Prog) (s : St) : M St := do
  let some sg := P.segs[s.seg]? | throw s!"no segment {s.seg}"
  let xs := sg.ext[s.m.pc]?.getD []
  let ins := sg.p.code[s.m.pc]?.getD []
  if jumpClash s ins xs then
    throw s!"{sg.p.file}:{sg.p.line s.m.pc}: a jump beside another or in its delay slots, or set.creg 15 there"
  if h2lClash s ins then
    throw s!"{sg.p.file}:{sg.p.line s.m.pc}: ld.h2l 3 bundles after a store at an odd address (not modelled)"
  if halfAu ins xs then
    throw s!"{sg.p.file}:{sg.p.line s.m.pc}: sth or ldh.s beside an AU op (the ISS gives a wrong AU result)"
  if modeClash s ins xs then
    throw s!"{sg.p.file}:{sg.p.line s.m.pc}: control register 4 or 22 is not 0, or an op beside the FFT modes of register 15 (not modelled)"
  -- the kernel machine's ops, and the passing of the bundle for everything in flight
  let m ← Machine.step sg.p s.m
  -- the other scalar ops; a direct write beats a result that lands in the same bundle
  let t ← xs.foldlM (exec P s) { ageFlags s with
    m := m, gPrev := s.m.g, odd := (s.odd.map (· + 1)).filter (· < 3) }
  control s t

/-- At most `n` bundles, until the program has returned, left for a routine outside it, or sleeps. -/
def runFuel (P : Prog) : Nat → St → M St
  | 0, _ => throw "fuel exhausted"
  | n + 1, s =>
    if s.halted || s.out.isSome then
      match s.m.fault with
      | none => pure s
      | some why => throw why
    else step P s >>= runFuel P n

/-- **Run the routine `entry` of the program** until it returns. -/
def run (P : Prog) (entry : String) (s : St) (fuel : Nat := 10_000_000) : M St := do
  let some (i, pc) := P.entry entry | throw s!"no routine {entry}"
  runFuel P fuel { s with seg := i, m := { s.m with pc := pc } }

/-! ## From the texts -/

/-- What a name is worth in an operand: a data symbol in half-words, a code label its code address. -/
abbrev Env := String → Option Int

def parseSrcE? (env : Env) (s : String) : Option Src :=
  match parseReg? s with
  | some r => some (.reg r)
  | none => (tokenize (trimS s).toList >>= evalToks env).map .imm

/-- `cc` is the assembler's second name for `hs`. `al` (always) is read as the op without a condition, `nv` (never) gets
no meaning (🧪 ISS 2026-12-24: all 18 after `cmp` and `btst`). -/
def parseCond? (s : String) : Option Cond := if lowerS s == "cc" then some .hs else Cond.all.find? (·.name == lowerS s)

/-- `[aB+n]`, `[aB-n]`, `[sp+n]`, `[sp-n]`, `[aB]`, `[aB]+n`, `[aB]+aY`, … -/
def parseAMode? (env : Env) (s : String) : Option AMode :=
  match parseMemOp? s false with
  | some (b, pm) => if b.isA then some (.post b pm) else none
  | none =>
    let t := (trimS s).toList.filter (!isSpace ·)
    match t with
    | '[' :: rest =>
      if rest.getLast? != some ']' then none else
      let inner := rest.dropLast
      let base := String.ofList (inner.takeWhile fun c => c != '+' && c != '-')
      let n := match inner.dropWhile (fun c => c != '+' && c != '-') with
        | '+' :: r => tokenize r >>= evalToks env
        | '-' :: r => (tokenize r >>= evalToks env).map (- ·)
        | _ => none
      match n, lowerS base == "sp", parseReg? base with
      | some n, true, _ => some (.sp n)
      | some n, false, some b => if b.isA then some (.off b n) else none
      | _, _, _ => none
    | _ => none

/-- `[aB+gI]` -/
def parseIdx? (s : String) (k : Nat) : Option AMode :=
  match (trimS s).toList.filter (!isSpace ·) with
  | '[' :: rest =>
    if rest.getLast? != some ']' then none else
    let inner := rest.dropLast
    match parseReg? (String.ofList (inner.takeWhile (· != '+'))), parseReg? (String.ofList ((inner.dropWhile (· != '+')).drop 1)) with
    | some b, some i => if b.isA && !i.isA then some (.idx b i k) else none
    | _, _ => none
  | _ => none

/-- A decoded instruction of scalar code. -/
inductive Dec where
  | base (i : Instr)
  | ext (x : SOp)
  deriving Repr, Inhabited

open Vspa.Timing (splitMnemonic) in
/-- Decode an instruction of scalar code: `code` finds a code label or a routine. The scalar memory ops
are always this file's (`Machine.Instr.ldScalar` calls an odd address a fault); whatever is neither here
nor in `Machine.decode` stays `.unsupported` and stops the run. -/
def decodeS (env : Env) (code : String → Option Tgt) (i : SxInsn) : Dec :=
  let (stem, sfx) := splitMnemonic i.mnemonic
  let bad : Dec := .base (Machine.decode i)
  let isSp (o : String) : Bool := lowerS (trimS o) == "sp"
  let opt (x : Option SOp) : Dec := (x.map .ext).getD bad
  let src := parseSrcE? env
  let alu (o : Alu) (d x y : String) : Dec := opt do some (.alu o (← parseReg? d) (← src x) (← src y))
  let aluc (o : COp) (c d x y : String) : Dec := match parseCond? c with
    | some c => opt do some (.aluc c o (← parseReg? d) (← src x) (← src y))
    | none => bad
  let ldK (k : LdKind) (d m : String) : Dec := opt do some (.ld k (← parseReg? d) (← (parseIdx? m 1).orElse fun _ => parseAMode? env m))
  -- `st` has no `[aB+gI]`
  let stK (h : Bool) (m x : String) : Dec := opt do
    some (.st h (← (if h then parseIdx? m 1 else none).orElse fun _ => parseAMode? env m) (← parseReg? x))
  match stem, sfx, i.operands with
  | "ld", [], [d, m] => ldK .word d m
  | "ld", ["x2"], [d, m] => opt do some (.ld .word (← parseReg? d) (← parseIdx? m 2))
  | "ldh", [], [d, m] => ldK .half d m
  | "ldh", ["s"], [d, m] => ldK .halfS d m
  | "st", [], [m, x] => match parseAMode? env m, src m with
    | none, some (.imm h) => opt do if h < 0 then none else some (.stAbs h.toNat (← src x))
    | _, _ => stK false m x
  | "st", ["x2"], [m, x] => opt do some (.st false (← parseIdx? m 2) (← parseReg? x))
  | "sth", [], [m, x] => stK true m x
  | "add", [], [d, x] => if isSp d then
        opt do match ← src x with | .imm n => some (.addSp n) | _ => none
      else bad
  | "sub", [], [d, x] => if isSp d then
        opt do match ← src x with | .imm n => some (.addSp (-n)) | _ => none
      else bad
  -- with a constant from 0 to 0xffff this form is 16 bits wide and keeps the upper half (🧪 ISS 2026-12-24; `or`, `xor`
  -- and the forms with three operands or a condition are not); a constant that has a name is refused, its form is not measured
  | "and", [], [d, x] => match evalConst (trimS x), src x with
    | some n, _ => opt do let d ← parseReg? d; some (.alu .and d (.reg d) (.imm (if 0 ≤ n && n < 65536 then n - 65536 else n)))
    | none, some (.imm _) => bad
    | none, _ => alu .and d d x
  | "or", [], [d, x] => alu .or d d x
  | "xor", [], [d, x] => alu .xor d d x
  | "sl", [], [d, x, y] => alu .sl d x y
  | "sr", [], [d, x, y] => alu .sr d x y
  | "sr", ["s"], [d, x, y] => alu .srs d x y
  | "mpy", [], [d, x, y] => alu .mpy d x y
  | "not", [], [d, x] => opt do some (.not (← parseReg? d) (← src x))
  -- an `a` register is compared without its sign (🧪 ISS 2026-12-24, `tests/full/diff_forms.py`), which `flagsP` cannot say
  | "cmp", [], [x, y] => match src x, src y with
    | some (.reg ⟨true, _⟩), _ | _, some (.reg ⟨true, _⟩) => bad
    | some x, some y => .ext (.cmp x y)
    | _, _ => bad
  | "jmp", [], [t] =>
    match parseReg? t with
    | some r => if r.isA then bad else .ext (.jmpR r)
    | none => opt ((code (trimS t)).map (.jmp none ·))
  | "jmp", ["al"], [t] => opt ((code (trimS t)).map (.jmp none ·))
  | "jmp", [c], [t] => opt do some (.jmp (some (← parseCond? c)) (← code (trimS t)))
  | "done", [], [] => .ext .done
  | "jsr", [], [t] => opt ((code (trimS t)).map .jsr)
  | "mv", [], [d, x] =>
    if isSp d then opt ((src x).map .toSp)
    else if isSp x then opt ((parseReg? d).map .fromSp)
    else match Machine.decode i with
      -- a data symbol or a code label
      | .unsupported _ => match parseReg? d, src x with
        | some d, some x => .base (.mv d x)
        | _, _ => bad
      | b => .base b
  | "mv", ["al"], [d, x] => match parseReg? d, src x with
    | some d, some x => .base (.mv d x)
    | _, _ => bad
  | "mv", [c], [d, x] => match parseCond? c with
    | some c => opt do some (.mvc c (← parseReg? d) (← src x))
    | none => bad
  | "btst", [], [x, n] => opt do match ← src n with
    | .imm v => if v.toNat < 32 then some (.btst (← src x) v.toNat) else none
    | _ => none
  | "add", [c], [d, x, y] => aluc .add c d x y
  | "sub", [c], [d, x, y] => aluc .sub c d x y
  | "and", [c], [d, x, y] => aluc .and c d x y
  | "or", [c], [d, x, y] => aluc .or c d x y
  | "xor", [c], [d, x, y] => aluc .xor c d x y
  | "add", [c], [d, x] => aluc .add c d d x
  | "sub", [c], [d, x] => aluc .sub c d d x
  | "and", [c], [d, x] => aluc .and c d d x
  | "or", [c], [d, x] => aluc .or c d d x
  | "xor", [c], [d, x] => aluc .xor c d d x
  | _, _, _ => bad

/-- An op of `Machine.decode` as a scalar op. -/
def scalar? : Instr → Option SOp
  | .mv d x => some (.mv d x)
  | .add d x y sub => some (.alu (if sub then .sub else .add) d x y)
  | .logic o d x y => some (.alu (match o with | .and => .and | .or => .or | .xor => .xor) d x y)
  | .divmod d x y sg md => some (.alu (match sg, md with
      | false, false => .div | false, true => .mod | true, false => .divs | true, true => .mods) d x y)
  | _ => none

/-- A bundle of decoded ops: what `Machine.step` runs of it, and the rest. In a bundle of scalar ops the
rest is all but `rts` and the marks of a hardware loop. The rules of `Machine.step` for bundles that mix scalar ops with vector ops (`mv`
beside `set.VRAptr`) need both in one place, so such a bundle stays as decoded. -/
def splitBundle (ds : List Dec) : List Instr × List SOp :=
  let sc := ds.all fun
    | .base .nop | .base .rts | .base .loopBegin | .base .loopEnd | .ext _ => true
    | .base b => (scalar? b).isSome
  -- `mv aX, …` beside `add aX, …` (or `sub`): the `mv` stands on the ISS and on the chip in either text order (`Machine.writeTwice`)
  let xs := ds.filterMap fun | .base b => scalar? b | .ext x => some x
  if xs.any (fun | .mv d _ | .fromSp d => d.isA && xs.any (fun | .alu .add e _ _ | .alu .sub e _ _ => e == d | _ => false) | _ => false) then
    ([.unsupported s!"mv and add into one address register in a bundle (which one wins is not modelled)"], [])
  else if sc then
    (ds.filterMap fun
        | .base .rts => some .rts
        | .base .loopBegin => some .loopBegin
        | .base .loopEnd => some .loopEnd
        | _ => none, xs)
  else
    (ds.map fun | .base b => b | .ext _ => .nop, ds.filterMap fun | .ext x => some x | .base _ => none)

/-- The segment of a kernel's text. -/
def kernelSeg (p : MProg) : Seg := { p }

/-- The segment `i` of a text of scalar code. `p` is the text as `Machine.load` reads it, `routines` the
other segments' names, `syms` the data symbols, `addr` the code address of each bundle. -/
def scalarSeg (i : Nat) (p : MProg) (routines : String → Option Tgt) (syms : Env) (addr : Array Nat) : Seg :=
  let code := fun (l : String) => match p.labels.lookup l with
    | some b => some (Tgt.loc i b)
    | none => (routines l).orElse fun _ => if l.startsWith "_" then some (.ext l) else none
  let env : Env := fun l => match p.labels.lookup l with
    | some b => addr[b]?.map Int.ofNat
    | none => syms l
  let ds := p.bundles.map fun b => splitBundle (b.insns.map (decodeS env code))
  { p := { p with code := ds.map (·.1) }, ext := ds.map (·.2), addr }

/-- The program of a scalar text and its kernels' texts. The scalar text is segment 0, its bundles at
consecutive code addresses unless `addr` says otherwise. `more`: further scalar texts that call nothing (`rattle_panic`),
the segments behind the kernels'. -/
def link (scalar : MProg) (kernels : List MProg) (syms : Env)
    (addr : Array Nat := (Array.range (scalar.bundles.size + 1)).map (0x100 + ·)) (more : List MProg := []) : Prog :=
  let routines := fun l => (kernels ++ more).zipIdx.findSome? fun (p, i) => (p.labels.lookup l).map (Tgt.loc (i + 1) ·)
  { segs := scalarSeg 0 scalar routines syms addr :: (kernels.map kernelSeg ++
      more.zipIdx.map fun (p, i) => scalarSeg (kernels.length + 1 + i) p (fun _ => none) syms #[]) }

/-! ## A check of finished programs -/

/-- `jmp gR` reads `gR` a bundle early, and the models that the proofs of Rattle's code use do not know it.
So a finished text has to keep every write of `gR` away: none that becomes visible with the bundle of the
`jmp`, on the straight way to it (at most 7 bundles: `div` is the slowest), and no label at the `jmp`
itself, where other code comes in. The bundles of the `jmp`s that break this. -/
def early (sg : Seg) : List Nat :=
  (List.range sg.ext.size).filter fun k =>
    (sg.ext[k]!.filterMap fun | .jmpR r => some r | _ => none).any fun r =>
      sg.p.labels.any (·.2 == k) || k == 0 ||
      (List.range (min k 7)).any fun j =>
        let q := k - 1 - j
        (sg.ext[q]!.any fun
          | .ld _ d _ => d == r && j == 3
          | .alu o d _ _ => d == r && j == o.latency
          | x => x.direct? == some r && j == 0) ||
        (sg.p.code[q]!.any fun
          | .divmod d _ _ _ _ => d == r && j == divLatency
          | .ldScalar d _ _ => d == r && j == 3
          | x => x.directWrite? == some r && j == 0)

end Vspa.Machine.Full
