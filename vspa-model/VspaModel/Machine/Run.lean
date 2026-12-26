/-
Program loading, the bundle step and the run loop (docs/MACHINE.md).
-/
import VspaModel.Machine.Step
import VspaModel.Machine.Div
import VspaModel.Sx.Parse
import VspaModel.Timing.Trace

namespace Vspa.Machine

open Vspa.Sx
open Vspa.Arith.Lane (Prec)

structure MProg where
  file    : String
  bundles : Array Bundle
  code    : Array (List Instr)
  /-- Labels → bundle, sorted by bundle (an association list, so that proofs can evaluate it). -/
  labels  : List (String × Nat)
  /-- `loop_begin` bundle → last bundle of the hardware loop (the `set.loop` size wins over
  the markers, ISA 03g §4.17.7; computed by the timing front end). -/
  loopEnd : List (Nat × Nat)

def MProg.line (p : MProg) (i : Nat) : Nat := (p.bundles[i]?.map (·.line)).getD 0

def load (file src : String) (defs : Defines) : Except String MProg := do
  let pr := parseFile file src defs
  if let some why := pr.partialWhy then throw s!"{file}: not analysable ({why})"
  if let some d := pr.diags.find? (·.severity == .error) then throw d.render
  let tp := Vspa.Timing.buildProg pr.prog pr.entries
  if let some d := tp.diags.find? (·.severity == .error) then throw d.render
  return { file, bundles := pr.prog.bundles,
           code := pr.prog.bundles.map (·.insns.map decode),
           labels := (tp.labels.toArray.qsort (fun a b => a.2 < b.2 || (a.2 == b.2 && a.1 < b.1))).toList,
           loopEnd := (tp.loopEnd.toArray.qsort (fun a b => a.1 < b.1)).toList }

/-! ## The bundle step

`step` is written as a chain of small total functions (no `while`, no mutable loops) so that
it can be evaluated symbolically in proofs: every phase is a `List.foldlM` over the
instructions of the bundle with a per-instruction `match`. -/

/-- What a phase of a bundle sees: the state before the bundle (after the data-register
landing) and the state with this bundle's modes. -/
structure Ctx where
  p    : MProg
  pc   : Nat
  s0   : St
  sm   : St

/-- An error (only evaluated on the error path; notes and faults name the bundle as `pc N`,
which `vspa-run` renders as a source line, so that symbolic evaluation never has to render
a line number from the program text). -/
def Ctx.err {α : Type} (c : Ctx) (m : String) : M α := throw s!"{c.p.file}:{c.p.line c.pc}: {m}"

/-- Loads that reach their landing bundle move into the single data register (the newest wins). -/
def landData (s : St) : St :=
  let (arrived, still) := s.inflight.partition (·.due == 0)
  let dataReg := match arrived with
    | [] => s.dataReg
    | ls => ls.foldl (fun acc l => match acc with
        | some _ => some l
        | none => some l) none
  { s with inflight := still, dataReg := dataReg }

def phaseMode (c : Ctx) (t : St) : Instr → M St
  | .setPrec ps => pure { t with sprec := #[ps[0]!, ps[1]!, ps[2]!], auPrec := ps[3]!, vPrec := ps[4]! }
  | .setSmode its =>
    match applySmode t its with
    | .ok x => pure x
    | .error e => c.err e
  | _ => pure t

/-- rd: VRA and pointer from before the bundle; set.Smode of this bundle applies, set.prec does
not (oracle 🧪 ISS 2026-12-20: an rd beside set.prec reads with the old precision). -/
def phaseRd (c : Ctx) (t : St) : Instr → M St
  | .rd port =>
    let mp := { c.sm with sprec := c.s0.sprec, auPrec := c.s0.auPrec }
    match readPort c.s0 (unalias mp port) port c.s0.rag[port]!.ptr with
    | .ok (v, u) =>
      let t := { t with snaps := t.snaps.set! port ((⟨0, v, u, c.s0.vPrec⟩ :: t.snaps[port]!).take 4) }
      -- under S1nco the read draws the NCO's samples at the index and advances it by v, like an
      -- `nco` (🧪 ISS, oracle/probe_nco.py checks 4-7); the pointer moves as for any rd
      if port == 1 && mp.mode[1]!.mode == .nco then
        let n := c.s0.nco
        pure { t with nco := { t.nco with acc := n.acc + BitVec.ofNat 32 n.mode.v,
                                          rd := t.nco.rd.push ⟨n.mode, n.k, n.f, n.acc⟩ } }
      else pure t
    | .error e => c.err e
  | _ => pure t

def phaseAU (c : Ctx) (t : St) (i : Instr) : M St :=
  match i with
  | .rmad | .cmad | .clrAU =>
    match auOp c.sm i c.pc with
    | .ok (o, notes) => pure { t with ops := (o :: t.ops).take 8, notes := t.notes ++ notes }
    | .error e => c.err e
  | .rmac | .cmac | .mads | .maf =>
    match auAccOp c.sm i c.pc with
    | .ok (o, notes) => pure { t with ops := (o :: t.ops).take 8, notes := t.notes ++ notes }
    | .error e => c.err e
  | _ => pure t

def fillLine (t : St) (r : Nat) (w : Word) : St :=
  (List.range lineWords).foldl (fun t j => t.setVraWord r j w) t

/-- Beside a `ror`: a `set.rot`, or another write into the two registers it rotates. The ISS rotates by the new mode, and the other write goes over the
rotated value (🧪 2026-12-24, `tests/full/diff_vec.py`, both windows; ✅ one board, 2026-12-25). That order is not modelled: the run stops. -/
def rorClash (s0 : St) (ins : List Instr) : Bool :=
  let here (r : Nat) : Bool := (r % 8 / 2 == 1) == (s0.rot == some "r2r3r2") && r % 8 < 4
  ins.any fun
    | .setRot _ => true
    | .ldR md r => here r || md.two && here (r + 1)
    | .wr _ | .wrFn | .fillW _ | .mvWrV _ => here (s0.rag[pV]!.ptr / lineHalves)
    | _ => false

def phaseVra (c : Ctx) (ins : List Instr) (t : St) : Instr → M St
  | .wr .hlinecplx =>
    let ptr := c.s0.rag[pV]!.ptr
    match doWrHl t c.s0.wrOps ((ptr / lineHalves) % 8) ((ptr % lineHalves) / 32) c.pc with
    | .ok x => pure x
    | .error e => c.err e
  | .wr (.fft n) =>
    let ptr := c.s0.rag[pV]!.ptr
    match doWrFft t c.s0.wrOps c.s0.fftLine n ((ptr / lineHalves) % 8) (ptr % lineHalves) c.pc with
    | .ok x => pure x
    | .error e => c.err e
  | .wr md =>
    match doWr t c.s0.wrOps md ((c.s0.rag[pV]!.ptr / lineHalves) % 8) c.pc with
    | .ok x => pure x
    | .error e => c.err e
  | .ldR md r =>
    match c.s0.dataReg with
    | some l =>
      -- every store sets bit 0 of the offset to bit 0 of its address, 3 bundles later (🧪 ISS
      -- 2026-12-22, scratch probe). The stores modelled here have even addresses, so only an odd
      -- offset can change: the run stops there, with or without a store
      if md != .normal && l.off % 2 == 1 then
        c.err "ld.<split> of a load at an odd half-word address (a store in between clears bit 0 of the offset, not modelled)"
      else pure (commitLd t l md r)
    | none =>
      -- the data register holds whatever the caller loaded last: unknown
      let t := commitLd t ⟨0, Array.replicate lineWords 0#32, 0, Array.replicate lineWords true⟩ .normal r
      let t := if md.two then commitLd t ⟨0, Array.replicate lineWords 0#32, 0, Array.replicate lineWords true⟩ .normal ((r + 1) % 8) else t
      pure { t with notes := t.notes.push s!"pc {c.pc}: ld.<Rmode> before any ld landed (unknown line)" }
  | .wrFn =>
    -- under Vprec half / half_fixed (that of `wrOps`) the ISS writes samples 0..15 converted (🧪 ISS, MACHINE.md
    -- §NCO); the recorded sample would claim single words: stop instead
    if c.s0.vHist.h6 != .single then c.err "wr.fn under Vprec ≠ single (converted samples, not modelled)" else
    -- the words are not modelled: the line becomes unknown, the sample is recorded
    let r := (c.s0.rag[pV]!.ptr / lineHalves) % 8
    let t := (List.range lineWords).foldl (fun t i => t.setVraWord r i 0#32 true) t
    let x := c.s0.nco.visible
    let t := t.noteIf x.isNone s!"pc {c.pc}: wr.fn without an nco ≥ 2 bundles earlier (unknown SAU result)"
    pure { t with nco := { t.nco with out := t.nco.out.push x } }
  | .fillW x =>
    -- through the rV from before the bundle, also beside a `set.VRAptr rV` (🧪 ISS 2026-12-22,
    -- vptr.sx, both text orders; this corrects an earlier note, which had `fill.w` use the new rV)
    let ov := c.s0.rag[pV]!.ptr
    pure (fillLine t ((ov / lineHalves) % 8) (c.s0.src x))
  | .mvWrV x =>
    let ov := c.s0.rag[pV]!.ptr
    let h := ov % lineHalves
    if h % 2 != 0 then c.err "mv.w [rV] at an odd halfword"
    else pure (t.setVraWord ((ov / lineHalves) % 8) (h / 2) (c.s0.src x))
  | .ror =>
    if rorClash c.s0 ins then c.err "ror beside a set.rot or another write into its registers (not modelled)" else pure t
  | _ => pure t

/-- st reads the VRA from before the bundle; ld reads DMEM from before the bundle. -/
def phaseMem (c : Ctx) (t : St) : Instr → M St
  | .stV r pm =>
    let s0 := c.s0
    let addr := (s0.reg r).toNat
    let vr := s0.rag[pSt]!.ptr % 8
    let ws := (List.range lineWords).toArray.map fun j => s0.vraWord vr j
    let us := (List.range lineWords).toArray.map fun j => s0.vraWordU vr j
    pure ((t.setMemLine addr ws us).setReg r (postMod s0 (s0.reg r) pm))
  | .stW r pm isBr => do
    let s0 := c.s0
    let a := (s0.reg r).toNat
    let (t, addr) ← (if isBr then
        match s0.br[r.n]? with
        | some (cd, prev) => pure ({ t with br := t.br.insert r.n (cd, brAddr cd a) }, prev)
        | none => c.err "st.w.br without set.br"
      else pure (t, a) : M (St × Nat))
    let t := t.check (addr % 2 != 0) s!"pc {c.pc}: st.w at an odd halfword address"
    do
      let vr := s0.rag[pSt]!.ptr % 8
      let dm := t.dmem.insert (addr / 2) (s0.vraWord vr 0)
      let du := if s0.vraWordU vr 0 then t.dmemU.insert (addr / 2) else t.dmemU.erase (addr / 2)
      pure ({ t with dmem := dm, dmemU := du }.setReg r (postMod s0 (s0.reg r) pm))
  | .ldScalar d r pm =>
    let s0 := c.s0
    let addr := (s0.reg r).toNat
    let t := t.check (addr % 2 != 0) s!"pc {c.pc}: scalar ld at an odd halfword address"
    let t := t.noteIf (s0.memWordU (addr / 2)) s!"pc {c.pc}: scalar ld of an unknown DMEM word"
    do
      let dn := if d.isA then d.n else 100 + d.n
      -- the whole line and the offset also replace the vector load data (🧪 ISS 2026-12-22,
      -- tests/machine/vspa/dreg.sx; silicon not checked)
      let (ln, lu) := s0.memLine addr
      pure ({ t with sload := t.sload ++ [(3, dn, s0.memWord (addr / 2))],
                     inflight := t.inflight ++ [({ due := 3, line := ln, off := addr % lineHalves, lineU := lu } : Landing)] }.setReg r
        (postMod s0 (s0.reg r) pm))
  | .ldV r pm =>
    let s0 := c.s0
    let addr := (s0.reg r).toNat
    let (ln, lu) := s0.memLine addr
    pure ({ t with inflight := t.inflight ++ [({ due := 3, line := ln, off := addr % lineHalves, lineU := lu } : Landing)] }.setReg r
      (postMod s0 (s0.reg r) pm))
  | _ => pure t

/-- `ror` under `R0R1r2`: R0:R1 as one 128-halfword chain, rotated right by 2 elements
(ISA 03d Table 37). -/
def rorR0R1 (s0 t : St) : St :=
  (List.range 128).foldl (fun t i =>
    let j := (i + 2) % 128
    t.setVraHalf (i / 64) (i % 64) (s0.vraHalf (j / 64) (j % 64)) (s0.vraHalfU (j / 64) (j % 64))) t

/-- `ror` under `R2R3r2`: the same for R2:R3. -/
def rorR2R3 (s0 t : St) : St :=
  (List.range 128).foldl (fun t i =>
    let j := (i + 2) % 128
    t.setVraHalf (i / 64 + 2) (i % 64) (s0.vraHalf (j / 64 + 2) (j % 64)) (s0.vraHalfU (j / 64 + 2) (j % 64))) t

/-! ## The NCO (Machine/NcoState.lean; 🧪 ISS, oracle/probe_nco.py) -/

/-- Updates of the NCO that are due land at the start of the bundle. -/
def landNco (s : St) : St := { s with nco := s.nco.land }

def St.ncoPend (t : St) (d : Nat) (u : NcoUpd) : St :=
  { t with nco := { t.nco with pend := t.nco.pend ++ [(d, u)] } }

/-- What `mv gX, nco_phase` and the swap return: the "look-ahead" phase, one step past the
accumulator after this bundle's `nco` (🧪 ISS: +v, not the manual's larger values). A phase
written in the bundle before is already seen here. -/
def ncoLook (s0 : St) (ins : List Instr) : BitVec 32 :=
  let n := s0.nco
  let base := match n.pend.find? (fun x => x.1 == 1 && match x.2 with | .setPhase _ => true | _ => false) with
    | some (_, .setPhase p) => p
    | _ => n.acc
  let own := if ins.any (fun | .nco => true | _ => false) then 1 else 0
  base + BitVec.ofNat 32 (n.mode.v * (1 + own))

/-- A read of the phase while a write is 1 bundle old and an `nco` runs: not measured. -/
def ncoLookOdd (s0 : St) (ins : List Instr) : Bool :=
  ins.any (fun | .nco => true | _ => false) &&
    s0.nco.pend.any (fun x => x.1 == 1 && match x.2 with | .setPhase _ => true | _ => false)

/-- A `rd S1` under `S1nco` in this bundle (it draws NCO samples). -/
def s1Draw (c : Ctx) (ins : List Instr) : Bool :=
  c.sm.mode[1]!.mode == .nco && ins.any (fun | .rd 1 => true | _ => false)

/-- Latencies: `set.nco` / `nco_k` / `nco_freq` reach the generator 3 bundles later, a phase 2
(an `nco` in the write's bundle or the next continues the old accumulator, and the phase then
replaces it); an `nco`'s result is seen 2 bundles later. -/
def phaseNco (c : Ctx) (ins : List Instr) (t : St) : Instr → M St
  | .setNco m k f => pure (t.ncoPend 3 (.setAll m k (BitVec.ofInt 32 f)))
  | .ncoK r => pure (t.ncoPend 3 (.setK (c.s0.reg r).toNat))
  | .ncoKImm v add => pure (t.ncoPend 3 (.immK v add))
  | .ncoFreq r => pure (t.ncoPend 3 (.setF (c.s0.reg r)))
  | .ncoSwap r =>
    let t := t.noteIf (ncoLookOdd c.s0 ins) s!"pc {c.pc}: phase read beside an nco 1 bundle after a phase write (not measured)"
    pure ((t.setReg r (ncoLook c.s0 ins)).ncoPend 2 (.setPhase (c.s0.reg r)))
  | .ncoRead r =>
    let t := t.noteIf (s1Draw c ins) s!"pc {c.pc}: phase read beside a rd S1 under S1nco (not measured)"
    let t := t.noteIf (ncoLookOdd c.s0 ins) s!"pc {c.pc}: phase read beside an nco 1 bundle after a phase write (not measured)"
    pure (t.setReg r (ncoLook c.s0 ins))
  | .nco =>
    let t := t.noteIf (s1Draw c ins) s!"pc {c.pc}: nco beside a rd S1 under S1nco (not measured)"
    let n := c.s0.nco
    let x : NcoSample := ⟨n.mode, n.k, n.f, n.acc⟩
    pure { t with nco := { t.nco with sau := (0, x) :: t.nco.sau,
                                      acc := n.acc + BitVec.ofNat 32 n.mode.v },
                  -- the samples replace the S1 operand of every AU op from 2 bundles later until
                  -- the next `rd S1` (🧪 ISS 2026-12-22); their values are not modelled here
                  snaps := t.snaps.set! 1
                    ((⟨0, zeroLanes, Array.replicate nLanes true, c.s0.vPrec⟩ :: t.snaps[1]!).take 4) }
  | _ => pure t

/-! ## IP registers (`mvip`; State.lean `IpEnv`, docs/MACHINE.md "IP registers") -/

/-- The word index of an `mvip`: an immediate (in range, `decode` checked it), or `gZ` from
before the bundle. A read uses `gZ` modulo the space (🧪 ISS). A write with `gZ` outside the space
is a fault: on the ISS it does not reach word `gZ` mod the space, and where it goes is not known;
the run goes on with the value modulo the space. -/
def ipIndex (c : Ctx) (t : St) (ix : Src) (write : Bool) : St × Nat :=
  let n := (c.s0.src ix).toNat
  let sp := Vspa.Target.vspa2Ip
  (t.check (write && n ≥ sp.words) s!"pc {c.pc}: mvip write index {n} outside the IP space",
   n % sp.words)

/-- `mvip` write: logged, nothing else in the core changes. -/
def ipWrite (c : Ctx) (t : St) (ix x m : Src) : St :=
  let (t, i) := ipIndex c t ix true
  { t with ipLog := t.ipLog.push ⟨c.s0.k, c.pc, i, .wr (c.s0.src x) (c.s0.src m)⟩ }

/-- `mvip` read: the environment's answer for the log before the bundle, masked. A normal
register reaches `d` for the next bundle (like `mv`), a slow one a bundle later (through
`sload`; the bundle in between still sees the old `d`). No answer: a fault, and `d` keeps its
value. -/
def ipReadOp (c : Ctx) (t : St) (d : Reg) (ix m : Src) : St :=
  let (t, i) := ipIndex c t ix false
  let got := c.s0.ipRead c.s0.ipLog c.s0.k i
  let mask := c.s0.src m
  let t := { t with ipLog := t.ipLog.push ⟨c.s0.k, c.pc, i, .rd mask got⟩ }
  match got with
  | none => t.check true s!"pc {c.pc}: mvip read of IP word {i} without an answer from the environment (St.ipRead)"
  | some v =>
    if Vspa.Target.vspa2Ip.slow i then
      { t with sload := t.sload ++ [(1, if d.isA then d.n else 100 + d.n, v &&& mask)] }
    else t.setReg d (v &&& mask)

/-- `set.creg 15` counts for an `rd` and a `wr` from the second bundle on. Which value the bundle between sees is not modelled for
all of them, so it may hold neither. It is the next one in the text, or the first one of a loop that ends here. Behind a jump it is
not looked for: there `set.creg 15` stops the run (`Full.jumpClash` for the jumps that this machine does not know). -/
def fftEarly (c : Ctx) : Bool :=
  c.s0.jump.isSome || ((c.pc + 1) :: (c.s0.loops.filter (·.stop == c.pc)).map (·.start)).any fun b =>
    (c.p.code[b]?.getD []).any fun | .rd _ | .wr _ | .wrFn => true | _ => false

def phaseScalar (c : Ctx) (t : St) : Instr → M St
  | .mv d x => pure (t.setReg d (c.s0.src x))
  | .add d x y sub =>
    let a := c.s0.src x; let b := c.s0.src y
    pure (t.setReg d (if sub then a - b else a + b))
  | .logic op d x y =>
    let a := c.s0.src x; let b := c.s0.src y
    pure (t.setReg d (match op with | .and => a &&& b | .or => a ||| b | .xor => a ^^^ b))
  | .setCreg n v =>
    if n == 15 && fftEarly c then c.err "rd or wr right behind set.creg 15, or one in the delay slots of a jump (not modelled)"
    else pure { t with creg := t.creg.insert n (if n == 15 then fftSet (t.cregD 15) v else v) }
  | .setBr r cd => pure { t with br := t.br.insert r.n (cd, brAddr cd (c.s0.reg r).toNat) }
  | .setRot m => pure { t with rot := some m }
  | .ror =>
    if c.s0.rot != some "r0r1r2" then
      if c.s0.rot != some "r2r3r2" then c.err "ror without set.rot R0R1r2 or R2R3r2"
      else pure (rorR2R3 c.s0 t)
    else pure (rorR0R1 c.s0 t)
  | .setLoop x => pure { t with loopCnt := some (c.s0.src x).toNat }
  | .ipWr ix x m => pure (ipWrite c t ix x m)
  | .ipRd d ix m => pure (ipReadOp c t d ix m)
  | .divmod d x y sg md =>
    let v := divmodEval sg md (c.s0.src x) (c.s0.src y)
    pure { t with sload := t.sload ++ [(divLatency, if d.isA then d.n else 100 + d.n, v)] }
  | _ => pure t

/-- RAG sets whose pointer an instruction of the bundle uses (they post-update). -/
def touches (ins : List Instr) (port : Nat) : Bool :=
  ins.any fun
    | .rd q => q == port
    | .wr _ | .wrFn | .fillW _ | .mvWrV _ => port == pV
    | .stV _ _ | .stW _ _ _ => port == pSt
    | _ => false

/-- `fill.w` / `mv.w [rV]` beside a `set.VRAptr` of another port. ISS and silicon differ: on the ISS
rV loses its post-increment (🧪 2026-12-22, vptr.sx: rS0, rS1, rS2, rSt), on the chip it keeps it (✅ one
board, 2026-12-22). `dataPath` stops the run on such a bundle, so nothing rests on what `stepsAt` says
about it (docs/MACHINE.md step model, `vspa-check` T17-vptr-cancel). -/
def vCancel (ins : List Instr) : Bool :=
  ins.any (fun | .fillW _ | .mvWrV _ => true | _ => false) &&
  ins.any (fun | .setPtr p _ => p != pV | _ => false)

/-- The generators the bundle post-modifies: those its ops use, except rV in a `vCancel`
bundle. -/
def stepsAt (ins : List Instr) (port : Nat) : Bool :=
  touches ins port && !(port == pV && vCancel ins)

/-- The increment of a `set.VRAincr rV` beside a `fill.w` / `mv.w [rV]`, if the bundle has both. ISS and
silicon differ: the ISS steps rV by this new increment, in either text order (🧪 2026-12-22,
vincr.sx), the chip by the old one, as both do for `wr` (rV), `rd` (rS0) and `st` (rSt) (✅ one board,
2026-12-22). `dataPath` stops the run on such a bundle (`vspa-check` T17-vincr-same). -/
def vIncr (ins : List Instr) : Option Int :=
  if ins.any (fun | .fillW _ | .mvWrV _ => true | _ => false) then
    (ins.filterMap fun | .setIncr p v => if p == pV then some v else none | _ => none).getLast?
  else none

/-- The post-update of one generator in bundle `ins` (`vIncr` for rV). -/
def stepPort (ins : List Instr) (port : Nat) (r : Rag) : Rag :=
  match (if port == pV then vIncr ins else none) with
  | some v => { r with ptr := ({ r with incr := v }.step (ragBits port)).ptr }
  | none => r.step (ragBits port)

/-- RAG: post-modify the accessed pointers, then clr.VRA, then set.VRAptr / incr / range. -/
def ragUpdate (rag0 : Array Rag) (ins : List Instr) : Array Rag :=
  let rag := (List.range 5).foldl (fun rag port =>
    if stepsAt ins port then rag.set! port (stepPort ins port rag[port]!) else rag) rag0
  let rag := if ins.any (fun | .clrVRA => true | _ => false) then Array.replicate 5 {} else rag
  ins.foldl (fun rag i => match i with
    | .setPtr port v => rag.set! port { rag[port]! with ptr := v % 2 ^ ragBits port }
    | .setIncr port v => rag.set! port { rag[port]! with incr := v }
    | .setRange 1 port a b => rag.set! port { rag[port]! with start1 := a, wrap1 := b }
    | .setRange _ port a b => rag.set! port { rag[port]! with start2 := a, wrap2 := b }
    | _ => rag) rag

/-- Two `set.VRAptr` of one port in a bundle: the ISS traps, with equal values too (🧪 2026-12-22),
so the run stops (`vspa-check` T17-vptr-twice). -/
def ptrTwice (ins : List Instr) : Bool :=
  let ports := ins.filterMap fun | .setPtr p _ => some p | _ => none
  ports.any fun p => ports.count p > 1

/-- Two `set.VRAincr` of one port in a bundle: on the ISS the one in slot B wins, whatever the text
order (🧪 2026-12-22). `Instr` does not keep the slot, so the run stops (T17-vincr-twice). -/
def incrTwice (ins : List Instr) : Bool :=
  let ports := ins.filterMap fun | .setIncr p _ => some p | _ => none
  ports.any fun p => ports.count p > 1

/-- `set.VRAincr` beside `clr.VRA`: ISS and silicon differ, so the run stops. On the ISS the increment is 0 afterwards, in either text order (🧪 2026-12-25,
`tests/full/diff_two.py`), on the chip the set stands (✅ one board, 2026-12-25), as in `ragUpdate`. `set.VRAptr` stands on both. -/
def clrIncr (ins : List Instr) : Bool :=
  ins.contains .clrVRA && ins.any (fun | .setIncr _ _ => true | _ => false)

/-- `mv X, S` with S one of g6, g7, a10, a11 beside a `set.VRAptr` / `set.VRAincr` with a value
256..383: ISS and silicon differ. On the ISS the `mv` is lost (🧪 2026-12-22, quirk.sx), on the chip it
is not (✅ one board, 2026-12-22, g6 and g7), so the run stops (`vspa-check` T17-mv-lost). -/
def mvLost (ins : List Instr) : Bool :=
  ins.any (fun | .setPtr _ v => 256 ≤ v && v < 384 | .setIncr _ v => 256 ≤ v && v < 384 | _ => false) &&
  ins.any (fun | .mv _ (.reg r) => if r.isA then r.n == 10 || r.n == 11 else r.n == 6 || r.n == 7
               | _ => false)

/-- A write through rV (`fill.w`, `mv.w [rV]`) beside an `ld.<Rmode>`. -/
def fillLd (ins : List Instr) : Bool :=
  ins.any (fun | .fillW _ | .mvWrV _ => true | _ => false) &&
  ins.any (fun | .ldR _ _ => true | _ => false)

/-- Two writes of one register in a bundle of which another one stands on the ISS and on the chip than here (🧪 2026-12-25,
`tests/full/diff_two.py`; ✅ one board, 2026-12-25). The run stops:
* `ld.<Rmode> Rn` beside a write through rV into the same register: the `ld` stands there, here the later one in the text;
* a result that arrives beside an `mvip` read (not a slow one) or an `mv nco_phase` into its register: these stand there, as an `mv` does
  here too (`landScalar`);
* `mv aX, …` beside `add aX, …`: the `mv` stands there, here the later one in the text. -/
def writeTwice (s0 : St) (ins : List Instr) : Bool :=
  let at_ (r : Reg) : Bool := s0.sload.any fun l => l.1 == 0 && l.2.1 == (if r.isA then r.n else 100 + r.n)
  ins.any (fun
    | .ldR md r => ins.any (fun | .wr _ | .wrFn | .fillW _ | .mvWrV _ => true | _ => false) &&
        (ins.any (fun | .wr (.fft _) => true | _ => false) && (s0.rag[pV]!.ptr / 128 % 4 == r % 8 / 2 || md.two && s0.rag[pV]!.ptr / 128 % 4 == (r + 1) % 8 / 2) ||
         s0.rag[pV]!.ptr / lineHalves % 8 == r % 8 || md.two && s0.rag[pV]!.ptr / lineHalves % 8 == (r + 1) % 8)
    | .ipRd d _ _ | .ncoSwap d => at_ d
    | .mv d _ => d.isA && ins.any (fun | .add e _ _ _ => e == d | _ => false)
    | _ => false)

/-- The data path of a non-fnop bundle. -/
def dataPath (p : MProg) (pc : Nat) (ins : List Instr) (s0 : St) : M St := do
  let sm ← ins.foldlM (phaseMode ⟨p, pc, s0, s0⟩) s0
  let c : Ctx := ⟨p, pc, s0, sm⟩
  let t ← ins.foldlM (phaseRd c) sm
  let t ← ins.foldlM (phaseAU c) t
  let t ← ins.foldlM (phaseVra c ins) t
  let t ← ins.foldlM (phaseMem c) t
  let t ← ins.foldlM (phaseScalar c) t
  let t ← ins.foldlM (phaseNco c ins) t
  -- a step through a port with range 2 set and range 1 at 0, 0 traps the ISS (🧪 2026-12-22,
  -- tests/machine/vspa/vrange.sx); `Rag.step` would ignore range 2, so stop instead
  for q in List.range 5 do
    let r := s0.rag[q]!
    if stepsAt ins q && r.start1 == 0 && r.wrap1 == 0 && !(r.start2 == 0 && r.wrap2 == 0) then
      throw s!"{p.file}:{p.line pc}: step through a port with range 2 set and range 1 at 0, 0 (the ISS traps)"
  if ptrTwice ins then
    throw s!"{p.file}:{p.line pc}: two set.VRAptr of one port in a bundle (the ISS traps)"
  if incrTwice ins || clrIncr ins then
    throw s!"{p.file}:{p.line pc}: two set.VRAincr of one port in a bundle (which one wins depends on the slot), or one beside clr.VRA (ISS and silicon differ)"
  if mvLost ins then
    throw s!"{p.file}:{p.line pc}: mv from g6, g7, a10 or a11 beside set.VRAptr / set.VRAincr 256..383 (ISS and silicon differ: the ISS loses the mv)"
  if vCancel ins then
    throw s!"{p.file}:{p.line pc}: fill / mv.w [rV] beside set.VRAptr of another port (rV's step: ISS and silicon differ)"
  if (vIncr ins).isSome then
    throw s!"{p.file}:{p.line pc}: fill / mv.w [rV] beside set.VRAincr rV (rV's step: ISS and silicon differ)"
  -- 3 bundles after a scalar load rV keeps its pointer on the ISS (🧪 2026-12-22, T17-ld-rvstep), but
  -- not on the chip (✅ one board, 2026-12-22): stop;
  -- a `div` / `mod` 6 or an `mvip` read 1 bundle earlier looks the same in `sload` and stops too
  if fillLd ins && s0.sload.any (·.1 == 0) || writeTwice s0 ins then
    throw s!"{p.file}:{p.line pc}: {if writeTwice s0 ins then "two writes of one register in a bundle (which one wins is not modelled)"
      else "fill / mv.w [rV] beside ld.<mode> 3 bundles after a scalar load (ISS and silicon differ: the ISS loses rV's step)"}"
  return { t with rag := ragUpdate s0.rag ins }

/-- The registers an op of the bundle writes directly (`mv`, `add`/`sub`, `and`/`or`/`xor`,
`mv gX, nco_phase`). -/
def Instr.directWrite? : Instr → Option Reg
  | .mv d _ | .add d _ _ _ | .logic _ d _ _ | .ncoRead d => some d
  | _ => none

/-- Scalar loads and divider results that reached their landing bundle (visible from the next
bundle). A direct write to the same register in the landing bundle wins: the landing is
dropped (🧪 ISS 2026-12-22, `ld` and `div` with an `mv` in that bundle, divmod.sx). -/
def landScalar (ins : List Instr) (t : St) : St :=
  let (landed, flying) := t.sload.partition (·.1 == 0)
  let direct := ins.filterMap Instr.directWrite?
  landed.foldl (fun t (_, dn, v) =>
    let r : Reg := if dn ≥ 100 then ⟨false, dn - 100⟩ else ⟨true, dn⟩
    if direct.contains r then t else t.setReg r v) { t with sload := flying }

/-- One bundle passes: snapshots and results age, loads come one bundle closer. -/
def age (t : St) : St :=
  { t with snaps := t.snaps.map (·.map fun sn => { sn with age := sn.age + 1 }),
           ops := t.ops.map fun o => { o with age := o.age + 1 },
           inflight := t.inflight.map fun l => { l with due := l.due - 1 },
           sload := t.sload.map fun (d, dn, v) => (d - 1, dn, v),
           nco := t.nco.age }

/-- A `set.loop` count the ISS refuses (more than 65536). -/
def loopOver (cnt : Nat) : Bool := 65536 < cnt

/-- Leave the hardware loops that end at `pc`: the innermost one either loops back (returns its
start) or is popped, and then the next one ending at the same bundle is considered. -/
def popLoops (pc : Nat) : List Frame → List Frame × Option Nat
  | f :: rest =>
    if f.stop == pc then
      if f.left > 1 then ({ f with left := f.left - 1 } :: rest, some f.start)
      else popLoops pc rest
    else (f :: rest, none)
  | [] => ([], none)

/-- Bundle `pc` of `p` on state `s`. -/
def step (p : MProg) (s : St) : M St := do
  let pc := s.pc
  let some ins := p.code[pc]? | throw s!"pc {pc} outside the program"
  let k := s.k
  -- unsupported instructions stop the run
  if let some (.unsupported u) := ins.find? (fun | .unsupported _ => true | _ => false) then
    throw s!"{p.file}:{p.line pc}: unsupported instruction `{u}`"
  let s0 := landNco (landData s)
  let isFnop := ins.any fun | .fnop => true | _ => false
  let t ← if isFnop then pure s0 else dataPath p pc ins s0
  let t := landScalar (if isFnop then [] else ins) t
  -- control: hardware loops (address based, so also through an fnop bundle), rts
  let mut loops0 := t.loops
  if ins.any (fun | .loopBegin => true | _ => false) then
    let fresh := match loops0.head? with
      | some f => f.start != pc
      | none => true
    if fresh then
      let some cnt := t.loopCnt | throw s!"{p.file}:{p.line pc}: loop_begin without a set.loop count"
      let some e := p.loopEnd.lookup pc | throw s!"{p.file}:{p.line pc}: loop_begin without a loop end"
      -- a register count of 0 runs the body 65536 times (🧪 ISS 2026-12-21, MACHINE.md); more
      -- than 65536 stops the ISS, so the run stops too (`loopOver`)
      if loopOver cnt then throw s!"{p.file}:{p.line pc}: set.loop count {cnt} > 65536 (the ISS stops)"
      let cnt := if cnt == 0 then 65536 else cnt
      loops0 := ⟨pc, e, cnt⟩ :: loops0
  let (loops, back) := popLoops pc loops0
  let mut next := back.getD (pc + 1)
  -- jumps: 2 delay slots
  let mut jump := t.jump
  let mut halted := false
  match jump with
  | some (0, tgt) =>
    match tgt with
    | some x => next := x
    | none => halted := true
    jump := none
  | some (n + 1, tgt) => jump := some (n, tgt)
  | none => pure ()
  if !isFnop && ins.any (fun | .rts => true | _ => false) then
    if t.jump.isSome then throw s!"{p.file}:{p.line pc}: rts in a delay slot"
    jump := some (1, none)
  return age { t with pc := next, k := k + 1, loops := loops, jump := jump, halted := halted,
                      vHist := s.vHist.push s.vPrec }

/-- At most `n` bundles from `t`, until the routine has returned. -/
def runFuel (p : MProg) : Nat → St → M St
  | 0, _ => throw "fuel exhausted"
  | n + 1, t =>
    if t.halted then
      match t.fault with
      | none => pure t
      | some m => throw m
    else step p t >>= runFuel p n

/-- With a switch of control register 15 on (`fftSet`), the ops that the machine knows then: `rd` in the `fft<n>` modes on
S0 and S2 and in `S1hlinecplx`, `cmad`, `wr.fft<n>` with the first switch, and `wr.hlinecplx` with the first switch alone; the ops that do not use the AU are as ever.
The S-modes mean other lanes then (🧪 ISS 2026-12-25). With the second switch `wr.straight` arranges its words otherwise, and
behind an `rmad` the odd ones also depend on registers that no op names (🧪 ISS 2026-12-25). A `set.Smode` beside an `rd` is
refused, to keep this simple. `Full.modeClash` and `vspa-run` stop on the others. `step` does not look: a contract proved on it is for the switches off,
or for a text whose run passes here. -/
def fftOps (m : St) (ins : List Instr) : Bool :=
  !(ins.any (fun | .setSmode _ => true | _ => false) && ins.any (fun | .rd _ => true | _ => false)) &&
  ins.all fun
    | .rd p => !m.fftOn || (match m.mode[p]!.mode with | .fft _ => p != 1 | .hlinecplx => p == 1 | _ => false)
    | .rmad | .rmac | .cmac | .mads | .maf | .wr .straight | .wrFn => false
    | .wr .hlinecplx => !m.fftLine
    | .wr (.fft _) => m.fftOn
    | _ => true

/-- `runFuel`, but it stops where `fftOps` does not know the ops of a bundle: what `vspa-run` runs. -/
def runFuelSw (p : MProg) : Nat → St → M St
  | 0, _ => throw "fuel exhausted"
  | n + 1, t =>
    if t.halted then runFuel p (n + 1) t
    else if t.cregD 15 != 0 && !fftOps t (p.code[t.pc]?.getD []) then
      throw s!"pc {t.pc}: an op that is not modelled while an FFT switch of creg 15 is on (docs/MACHINE.md, Butterflies)"
    else step p t >>= runFuelSw p n

/-- Run from `entry` until the routine returns (`rts` + 2 delay slots). -/
def run (p : MProg) (entry : String) (s : St) (fuel : Nat := 10_000_000) : M St := do
  let some e := p.labels.lookup entry | throw s!"no label {entry}"
  runFuel p fuel { s with pc := e }

end Vspa.Machine
