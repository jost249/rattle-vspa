/-
A check for kernels that work line by line in one software-pipelined hardware loop (docs/PROOFS.md, "Line kernels").

`accepts` runs the text once with terms in the place of data: what a register, a source snapshot, an AU result or a load on its way holds is written as a term over
the lines of the input buffers ("line i + 3 of buffer 1", "`cmad` of these three"). It runs the prologue, the first round, one more round from what all later rounds have in
common, and the end. The numbers of a round (`T`) stay open, so what is true of that round is true of each. `LineSound.lean` proves that a text that passes returns, and that
line `i` of its output is the wanted term of line `i` of its inputs.

The addresses are the business of `AddrCheck.lean`: this check runs beside its nodes and asks them where a pointer is.
Lean's kernel evaluates `accepts`. `why` gives the reason of a refusal, with the bundle.
-/
import VspaModel.Proofs.OwnStores

namespace Vspa.Machine.Lines
open Vspa.Arith.Lane (Prec SignMod)
open Vspa.Machine.Walk

/-! ## Terms -/

inductive AuK | rmad | cmad
  deriving Repr, DecidableEq, Inhabited

/-- What the arithmetic unit and the registers can hold. A term stands for 64 lanes (`rd`, `au`) or for 16 words, half a register (the others).
Lines are counted from the start of the buffer, and `k` in `ld` from the round's first line on. -/
inductive Tm where
  /-- Nothing: a source that the mode does not look at. -/
  | nil
  /-- Half `h` (0, 1) of line `T + k` of buffer `b`. -/
  | ld (b : Nat) (k : Int) (h : Nat)
  /-- Half `h` of line `k` of buffer `b`, the same in every round. -/
  | fix (b k h : Nat)
  /-- `rd`: mode, sign and precision of the port, the pointer's place in the line, and the halves of the register, with those of its partner under `single`. -/
  | rd (mode : SMode) (sign : SignMod) (port : Nat) (p : Prec) (off : Nat) (r0 r1 r2 r3 : Tm)
  | au (op : AuK) (x y z : Tm)
  /-- What the arithmetic unit holds after the first `T + k` steps of the sum (`Shape.sum`). -/
  | acc (k : Int)
  /-- Zero in every lane. -/
  | zero
  /-- `wr`: what half `h` of the register gets. For `wr.fft<n>` 0 and 1 are the halves of the one line, 2 the sums and 3 the differences of the two registers. -/
  | wr (m : WrMode) (p : Prec) (h : Nat) (v : Tm)
  /-- Quarter `q` of a window (R0 and R1, or R2 and R3), which held the four halves `r0` … `r3`, after `k` times `ror`: word `w` of the 64 is word `w + k` of those, round about. -/
  | win (k : Nat) (r0 r1 r2 r3 : Tm) (q : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The same, `u` lines further on. -/
def Tm.sh (u : Int) : Tm → Tm
  | .ld b k h => .ld b (k + u) h
  | .rd m s q p o r0 r1 r2 r3 => .rd m s q p o (r0.sh u) (r1.sh u) (r2.sh u) (r3.sh u)
  | .au op x y z => .au op (x.sh u) (y.sh u) (z.sh u)
  | .acc k => .acc (k + u)
  | .wr m p h v => .wr m p h (v.sh u)
  | .win k r0 r1 r2 r3 q => .win k (r0.sh u) (r1.sh u) (r2.sh u) (r3.sh u) q
  | t => t

/-- The sum that the last source of the AU ops goes back to. -/
def Tm.accK : Tm → Option Int
  | .acc k => some k
  | .au _ _ _ z => z.accK
  | _ => none

/-- Every `acc` in the term is `acc 0`. -/
def Tm.only0 : Tm → Bool
  | .acc k => decide (k = 0)
  | .rd _ _ _ _ _ r0 r1 r2 r3 => r0.only0 && r1.only0 && r2.only0 && r3.only0
  | .au _ x y z => x.only0 && y.only0 && z.only0
  | .wr _ _ _ v => v.only0
  | .win _ r0 r1 r2 r3 _ => r0.only0 && r1.only0 && r2.only0 && r3.only0
  | _ => true

/-- The number that the sum has among the inputs (`Env`). -/
def accB : Nat := 1000

/-- No input has the number of the sum. -/
def Tm.noAcc : Tm → Bool
  | .ld b _ _ | .fix b _ _ => b != accB
  | .rd _ _ _ _ _ r0 r1 r2 r3 => r0.noAcc && r1.noAcc && r2.noAcc && r3.noAcc
  | .au _ x y z => x.noAcc && y.noAcc && z.noAcc
  | .wr _ _ _ v => v.noAcc
  | .win _ r0 r1 r2 r3 _ => r0.noAcc && r1.noAcc && r2.noAcc && r3.noAcc
  | _ => true

/-- The quarters of the two registers of a window after one more `ror`. -/
def Tm.ror (r0 r1 r2 r3 : Tm) (q : Nat) : Tm := match r0 with
  | .win k a b c d 0 => if r1 = .win k a b c d 1 ∧ r2 = .win k a b c d 2 ∧ r3 = .win k a b c d 3 then .win ((k + 1) % 64) a b c d q else .win 1 r0 r1 r2 r3 q
  | _ => .win 1 r0 r1 r2 r3 q


/-- Why something is not known: the bundle where it was lost, and the reason. -/
structure Why where
  pc : Nat
  what : Nat
  deriving Repr, DecidableEq, Inhabited

inductive V where
  | ok (t : Tm)
  /-- Only the first `n` words are known: `ld.h2l` has brought the first part of a line that `ld.l2h` will complete. -/
  | part (n : Nat) (t : Tm)
  | bad (w : Why)
  deriving Repr, DecidableEq, Inhabited

def V.sh (u : Int) : V → V
  | .ok t => .ok (t.sh u)
  | .part n t => .part n (t.sh u)
  | .bad w => .bad w

def V.both : V → V → (Tm → Tm → V) → V
  | .ok x, .ok y, f => f x y
  | .bad w, _, _ => .bad w
  | _, .bad w, _ => .bad w
  | _, _, _ => .bad ⟨0, 6⟩

/-! ## The state -/

/-- A load: a buffer, whether the line moves with the rounds, the line, and the half-word of it that the address points to. -/
structure Ln where
  b : Nat
  fixed : Bool
  k : Int
  off : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def Ln.half (l : Ln) (h : Nat) : Tm := if l.fixed then .fix l.b l.k.toNat h else .ld l.b l.k h
def Ln.sh (u : Int) (l : Ln) : Ln := if l.fixed then l else { l with k := l.k + u }

deriving instance DecidableEq for Rag
deriving instance DecidableEq for PortMode

structure Au where
  age : Nat
  v : V
  /-- A result of `rmad` or `rmac`. -/
  real : Bool
  /-- All lanes have a value; `cmad` and `cmac` leave the odd ones undefined. -/
  whole : Bool
  /-- A result of `cmad` or `cmac`. -/
  cplx : Bool
  deriving Repr, DecidableEq, Inhabited

/-- What is known of the vector side between two bundles. The lists of snapshots and results are the newest ones; behind them there may be more.
An age of 2 (snapshots) or 4 (results) means that or more. -/
structure D where
  /-- The halves of R0 … R7. -/
  vra : List V
  rag : List (Option Rag)
  /-- `Sprec` of the three ports and `AUprec`. -/
  prec : Option (Prec × Prec × Prec × Prec)
  vp : Option Prec
  /-- `Vprec` before the last six bundles. -/
  vh : List (Option Prec)
  mode : List (Option PortMode)
  /-- The first register of the window that `ror` moves, by the last `set.rot`: 0 for R0R1r2, 2 for R2R3r2. -/
  rot : Option Nat
  /-- The FFT switches in control register 15, as the machine keeps them (`fftSet`): 1 for the sources, 4 for the results in one line. -/
  fft : Option Nat
  snaps : List (List (Nat × V))
  ops : List Au
  /-- Behind `ops` there is nothing, or first a real result of at least this age. -/
  old : Option Nat
  fly : List (Nat × Ln)
  dat : Option Ln
  /-- The number of lines written, counted from the round's first store. -/
  done : Int
  deriving Repr, DecidableEq, Inhabited

/-- `u` lines of the inputs and `o` of the output further on. -/
def D.sh (u o : Int) (d : D) : D :=
  { d with vra := d.vra.map (·.sh u), snaps := d.snaps.map (·.map fun x => (x.1, x.2.sh u)), ops := d.ops.map (fun o => { o with v := o.v.sh u }),
           fly := d.fly.map (fun x => (x.1, x.2.sh u)), dat := d.dat.map (·.sh u), done := d.done + o }

/-- At the entry nothing is known but the sign modifiers of S1 and S2 (there are none). -/
def D.start : D :=
  { vra := (List.range 16).map fun _ => .bad ⟨0, 0⟩, rag := [none, none, none, none, none], prec := none, vp := none, vh := [none, none, none, none, none, none],
    mode := [none, none, none], rot := none, fft := none, snaps := [[], [], []], ops := [], old := some 0, fly := [], dat := none, done := 0 }

/-! ## What the kernel should do -/

/-- An input: its pointer at the entry, whether it moves by the same number of lines as the output, and how many lines behind the last one that it gives to the output are read. -/
structure Buf where
  ptr : Reg
  fixed : Bool := false
  ahead : Nat := 0
  /-- The output may be written over it, from the same address on. -/
  over : Bool := false
  deriving Repr, DecidableEq, Inhabited

structure Shape where
  out : Reg
  bufs : List Buf
  /-- Lines in a round, of the inputs and of the output. -/
  unit : Nat := 1
  /-- Lines of output after the last round. -/
  rest : Nat := 0
  /-- For a kernel that adds up all lines: what the AU holds after line `T`, where `acc 0` is what it held before (0 at the first line). Then `want` is about the whole sum, `acc 0` too,
  and the output is one line, written behind the loop. -/
  sum : Option Tm := none
  /-- Line `i` of the output, lower and upper half: `ld b k h` stands for line `i + k`. -/
  want : Tm × Tm
  /-- For a round that writes other lines than it reads: the lines of a round, where `ld b k h` stands for line `k` behind the first that the round reads (`want` is not used then). -/
  outs : List (Tm × Tm) := []
  /-- The order in which a round writes its lines, if it is not that of their places: store `n` of a round writes line `order[n]` of it. -/
  order : List Nat := []
  /-- The registers that the text may change. -/
  clob : List Reg
  deriving Repr, DecidableEq, Inhabited

/-- Lines of output in a round. -/
def Shape.outU (sh : Shape) : Nat := if sh.sum.isSome then 0 else if sh.outs.isEmpty then sh.unit else sh.outs.length

/-- The lines of a round, if they are not all of one form. -/
def Shape.many (sh : Shape) : Bool := !sh.sum.isSome && !sh.outs.isEmpty

/-- The order is one: every line of a round comes once. -/
def Shape.okOrder (sh : Shape) : Bool := sh.order.isEmpty || (sh.many && sh.rest == 0 && sh.order.length == sh.outs.length && (sh.order.all fun i => decide (i < sh.outs.length)) && decide sh.order.Nodup && (List.range sh.outs.length).all fun i => sh.order.contains i)

/-- The line that store `n` writes, both counted from the first one of the round. -/
def Shape.spotI (sh : Shape) (n : Int) : Int := if sh.order.isEmpty then n else sh.outU * (n / sh.outU) + (sh.order.getD (n % sh.outU).toNat 0 : Nat)

/-- Line `k` of the output, counted from the first line that the round writes. -/
def Shape.wantAt (sh : Shape) (k : Int) : Tm × Tm :=
  if sh.many then
    let p := (sh.outs[(k % sh.outU).toNat]?).getD (.nil, .nil)
    let u := sh.unit * (k / sh.outU)
    (p.1.sh u, p.2.sh u)
  else
    let u := if sh.sum.isSome then 0 else k
    (sh.want.1.sh u, sh.want.2.sh u)

abbrev Err := Nat × String

/-! ## One bundle -/

/-- The windows of `set.rot` that the machine has. -/
def rotAt (m : String) : Option Nat := if m = "r0r1r2" then some 0 else if m = "r2r3r2" then some 2 else none

/-- The ops that the check follows. -/
def okIns : Instr → Bool
  | .nop | .fnop | .rts | .loopBegin | .loopEnd | .mv _ _ | .add _ _ _ _ | .logic _ _ _ _ | .setLoop _ | .clrVRA | .setPrec _ | .setSmode _ | .ror => true
  | .setRot m => (rotAt m).isSome
  | .setCreg n _ => n == 15
  | .wr (.fft n) => decide (n ≤ 4)
  | .setPtr q _ | .setIncr q _ | .setRange _ q _ _ => decide (q < 5)
  | .rd q => decide (q < 3)
  | .rmad | .cmad | .rmac | .cmac | .clrAU | .wr .straight | .wr .hlinecplx | .ldR _ _ | .ldV _ _ | .stV _ _ => true
  | _ => false

/-- The register an op writes. -/
def written : Instr → Option Reg
  | .mv d _ | .add d _ _ _ | .logic _ d _ _ => some d
  | .ldV r _ | .stV r _ => some r
  | _ => none

/-- The modes that look at nothing but the port's precision, its pointer and the register. -/
def okMode : SMode → Bool
  | .nco | .interp2nr | .perm .interp2nc => false
  | .fft n => decide (n ≤ 4)
  | _ => true

/-- The sources of the butterflies. -/
def isFft : SMode → Bool
  | .fft _ => true
  | _ => false

/-- The modes with constant lanes. -/
def constMode : SMode → Bool
  | .zeros | .real1 | .perm .cplx1S0 | .perm .cplx1S1 | .perm .cplx1S2 => true
  | _ => false

/-- Loads that arrive go to the data register. -/
def landD (d : D) : D :=
  { d with fly := d.fly.filter fun x => !(x.1 == 0)
           dat := (d.fly.filter fun x => x.1 == 0).foldl (fun _ x => some x.2) d.dat }

def modeItem (x : List (Option PortMode) × SignMod × Bool × Bool) (it : String) : M (List (Option PortMode) × SignMod × Bool × Bool) :=
  match parseSmodeItem it with
  | .error e => .error e
  | .ok (pm, sg) =>
    let (md, sign, named, any) := x
    let (md, named) := match pm with
      | some (p, m) => (md.set p (some ⟨m, {}⟩), named || p == 0)
      | none => (md, named)
    match sg with
    | some g => .ok (md, (match g with | "conj" => { sign with conj := true } | "chs" => { sign with chs := true } | _ => { sign with abs := true }), named, true)
    | none => .ok (md, sign, named, any)

def modeD (d : D) : Instr → M D
  | .setPrec ps => pure { d with prec := some (ps[0]!, ps[1]!, ps[2]!, ps[3]!), vp := some ps[4]! }
  | .setSmode its => match its.foldlM modeItem (d.mode, {}, false, false) with
    | .error e => .error e
    | .ok (md, sign, named, any) =>
      if any && !named then .error "set.Smode with a sign modifier of S0 but no mode of S0" else
      if signStop sign its then .error "S0conj with S0group2nc, or a sign with S0zeros, which the machine model does not have" else
      .ok { d with mode := if named then md.set 0 ((md[0]?.getD none).map fun m => { m with sign := sign }) else md }
  | _ => pure d

/-- The four halves that an `rd` from register `r` takes, as one value. The halves that the mode does not look at are left out. -/
def rdV (d0 : D) (m : PortMode) (port : Nat) (p : Prec) (r off : Nat) : V :=
  let h (r i : Nat) : V := (d0.vra[2 * (r % 8) + i]?).getD (.bad ⟨0, 0⟩)
  if constMode m.mode then .ok (.rd m.mode m.sign port p 0 .nil .nil .nil .nil) else
  if m.mode = .fft 0 then (h r (off / 32)).both (.ok .nil) fun x n => .ok (if off < 32 then .rd m.mode m.sign port p off x n n n else .rd m.mode m.sign port p off n x n n) else
  (h r 0).both (h r 1) fun x y =>
    if p = .single ∧ isFft m.mode = false ∧ m.mode ≠ .hlinecplx then (h (r ||| 1) 0).both (h (r ||| 1) 1) fun z w => .ok (.rd m.mode m.sign port p off x y z w)
    else .ok (.rd m.mode m.sign port p off x y .nil .nil)

def precAt (p : Prec × Prec × Prec × Prec) : Nat → Prec
  | 0 => p.1
  | 1 => p.2.1
  | _ => p.2.2.1

/-- `d0`: before the bundle; `dm`: with its modes; `d`: so far. -/
def rdD (d0 dm d : D) : Instr → M D
  | .rd q => match dm.mode[q]?.getD none, d0.prec, d0.rag[q]?.getD none with
    | some m, some p, some g =>
      if p.2.2.2 != .single then .error "AUprec other than single" else
      if !okMode m.mode then .error s!"rd S{q}: the check does not follow this Smode" else
      if isFft m.mode && !(q != 1 && decide (m.sign = {}) && d0.fft.any (· % 2 == 1)) then .error s!"rd S{q} in an fft mode: without a sign, and behind a set.creg 15 that has bits 3, 1 and 0 set" else
      if !isFft m.mode && m.mode != .hlinecplx && d0.fft.any (· != 0) then .error s!"rd S{q}: with a switch of creg 15 on the check takes the fft modes and hlinecplx only" else
      let l := d.snaps[q]?.getD []
      if l.length ≥ 4 then .error "too many rd" else
      .ok { d with snaps := d.snaps.set q ((0, rdV d0 m q (precAt p q) (g.ptr / 64) (g.ptr % 64)) :: l) }
    | none, _, _ => .error s!"rd S{q}, and no set.Smode before has named the port"
    | _, none, _ => .error s!"rd S{q}, and no set.prec before it"
    | _, _, none => .error s!"rd S{q}, and its VRA pointer is not known: neither clr.VRA nor its set.VRAptr with increment and ranges came before"
  | _ => pure d

/-- The source that an AU op takes from a port. -/
def srcD (pc : Nat) (l : List (Nat × V)) : V := match l.find? fun x => 2 ≤ x.1 with
  | some x => x.2
  | none => .bad ⟨pc, 1⟩

def auV (op : AuK) (x y z : V) : V := match x, y, z with
  | .ok x, .ok y, .ok z => .ok (.au op x y z)
  | .bad w, _, _ => .bad w
  | _, .bad w, _ => .bad w
  | _, _, .bad w => .bad w
  | _, _, _ => .bad ⟨0, 6⟩

def auPush (d : D) (v : V) (real whole : Bool) : M D := if d.ops.length ≥ 8 then .error "too many AU ops" else .ok { d with ops := ⟨0, v, real, whole, !whole⟩ :: d.ops }

/-- A result that is the sum with one more line. -/
def stepV (sum : Option Tm) (v : V) : V := match v, sum with
  | .ok t, some s => (match t.accK with
    | some k => if 0 ≤ k ∧ t = s.sh k then .ok (.acc (k + 1)) else v
    | none => v)
  | _, _ => v

/-- `first`: in front of the loop, where no line is behind us. -/
def auD (sum : Option Tm) (first : Bool) (pc : Nat) (dm d : D) : Instr → M D
  | .rmad => auPush d (auV .rmad (srcD pc (dm.snaps[0]?.getD [])) (srcD pc (dm.snaps[1]?.getD [])) (srcD pc (dm.snaps[2]?.getD []))) true true
  | .cmad => auPush d (auV .cmad (srcD pc (dm.snaps[0]?.getD [])) (srcD pc (dm.snaps[1]?.getD [])) (srcD pc (dm.snaps[2]?.getD []))) false false
  | .clrAU => auPush d (.ok (if first && sum.isSome then .acc 0 else .zero)) false true
  | .rmac => match dm.ops with
    | [] => .error "rmac, and the check does not know what the AU holds: clr.au first"
    | a :: _ => if !a.whole then .error "rmac behind a cmad or cmac, which leaves the odd lanes undefined" else
      auPush d (stepV sum (auV .rmad (srcD pc (dm.snaps[0]?.getD [])) (srcD pc (dm.snaps[1]?.getD [])) a.v)) true true
  | .cmac => match dm.ops with
    | [] => .error "cmac, and the check does not know what the AU holds: clr.au first"
    | a :: _ => auPush d (stepV sum (auV .cmad (srcD pc (dm.snaps[0]?.getD [])) (srcD pc (dm.snaps[1]?.getD [])) a.v)) false false
  | _ => .ok d

/-- Half `h` of a register that `wr` writes whole. -/
def wrV (m : WrMode) (p : Option Prec) (pc h : Nat) (v : V) : V := match p, v with
  | none, _ => .bad ⟨pc, 2⟩
  | _, .bad w => .bad w
  | _, .part _ _ => .bad ⟨pc, 6⟩
  | some p, .ok t => .ok (.wr m p h t)

def setReg (vra : List V) (r : Nat) (x y : V) : List V := (vra.set (2 * r) x).set (2 * r + 1) y

def isWrFft : WrMode → Bool
  | .fft _ => true
  | _ => false

/-- The stages that can write two registers. -/
def lowFft : WrMode → Bool
  | .fft n => decide (n < 2)
  | _ => false

/-- Half `q` of a register after `ld.h2l`: the line's words from the address on, at the beginning of the register. -/
def openV (l : Ln) (q : Nat) : V := .part (32 - l.off / 2 - 16 * q) (.win (l.off / 2) (l.half 0) (l.half 1) .nil .nil q)

/-- The same half after an `ld.l2h` of the next line at the same place: the words before the address, at the end of the register. -/
def closeV (pc : Nat) (l : Ln) (q : Nat) : V → V
  | .part n (.win k a b .nil .nil q') => if n = 32 - l.off / 2 - 16 * q ∧ k = l.off / 2 ∧ q' = q then .ok (.win k a b (l.half 0) (l.half 1) q) else .bad ⟨pc, 7⟩
  | _ => .bad ⟨pc, 7⟩

def openD (l : Ln) (r : Nat) (d : D) : D := { d with vra := setReg d.vra r (openV l 0) (openV l 1) }
def closeD (pc : Nat) (l : Ln) (r : Nat) (d : D) : D :=
  { d with vra := setReg d.vra r (closeV pc l 0 ((d.vra[2 * r]?).getD (.bad ⟨0, 0⟩))) (closeV pc l 1 ((d.vra[2 * r + 1]?).getD (.bad ⟨0, 0⟩))) }

/-- What a `wr` finds: a result, or something that nobody needs, or an answer that is not known. -/
def vraD (pc : Nat) (d0 d : D) : Instr → M D
  | .wr m => match d0.rag[pV]?.getD none with
    | none => .error "wr, and the pointer rV is not known: neither clr.VRA nor its set.VRAptr with increment and ranges came before"
    | some g =>
      let r := g.ptr / 64 % 8
      let p : Option Prec := (d0.vh[5]?).getD none
      if isWrFft m then match d0.ops.find? (fun o => 4 ≤ o.age), d0.fft, p with
        | none, _, _ => .error "wr.fft<n> finds no AU op of this kernel that is 4 bundles old"
        | _, none, _ => .error "wr.fft<n>, and no set.creg 15 with bits 3 and 1 set before it"
        | some o, some f, some .single =>
          if !o.cplx then .error "wr.fft<n> of a result that is no cmad" else
          if f / 4 % 2 = 1 then .ok { d with vra := setReg d.vra r (wrV m p pc 0 o.v) (wrV m p pc 1 o.v) } else
          if !lowFft m then .error "wr.fft2, wr.fft3 or wr.fft4 with the results in two registers" else
          .ok { d with vra := (d.vra.set (2 * (r / 2 * 2) + g.ptr % 64 / 32) (wrV m p pc 2 o.v)).set (2 * (r / 2 * 2 + 1) + g.ptr % 64 / 32) (wrV m p pc 3 o.v) }
        | _, _, _ => .error "wr.fft<n> with another Vprec than single, or one that is not known" else
      match d0.ops.find? (fun o => 4 ≤ o.age), m with
      | _, .fft _ => .error ""
      | none, .straight =>
        if d0.old.any (4 ≤ ·) then .ok { d with vra := setReg d.vra r (.bad ⟨pc, 3⟩) (.bad ⟨pc, 3⟩) }
        else .error "wr.straight finds no AU op of this kernel that is 4 bundles old, and the one it finds may be a cmad"
      | none, .hlinecplx => .ok { d with vra := setReg d.vra r (.bad ⟨pc, 3⟩) (.bad ⟨pc, 3⟩) }
      | some o, .straight =>
        if !o.real then .error "wr.straight of a cmad result (it has no odd lanes)" else
        .ok { d with vra := setReg d.vra r (wrV m p pc 0 o.v) (wrV m p pc 1 o.v) }
      | some o, .hlinecplx => match p with
        | some .single => .ok { d with vra := setReg d.vra r (wrV m p pc 0 o.v) (wrV m p pc 1 o.v) }
        | some _ => .ok { d with vra := d.vra.set (2 * r + g.ptr % 64 / 32) (wrV m p pc 0 o.v) }
        | none => .ok { d with vra := setReg d.vra r (.bad ⟨pc, 2⟩) (.bad ⟨pc, 2⟩) }
  | .ldR .normal r => .ok (match d0.dat with
    | some l => { d with vra := setReg d.vra (r % 8) (.ok (l.half 0)) (.ok (l.half 1)) }
    | none => { d with vra := setReg d.vra (r % 8) (.bad ⟨pc, 4⟩) (.bad ⟨pc, 4⟩) })
  | .ldR md r => match d0.dat with
    | none => .error "ld.h2l or ld.l2h finds no line: the ld has to be at least 3 bundles before"
    | some l => .ok (match md with
      | .h2l => openD l (r % 8) d
      | .l2h => closeD pc l (r % 8) d
      | .l2h_h2l => openD l ((r + 1) % 8) (closeD pc l (r % 8) d)
      | .h2l_l2h => closeD pc l ((r + 1) % 8) (openD l (r % 8) d)
      | .normal => d)
  | _ => pure d

/-- Where in the text a node is: before and in the loop (`false`), or behind it. -/
structure Cx where
  sh : Shape
  behind : Bool

/-- By how many lines a pointer grows for each round. -/
def Cx.per (cx : Cx) (fixed : Bool) : Nat := if fixed then 0 else cx.sh.unit

/-- The lines of an input that may be read from the round's first line on. -/
def Cx.reach (cx : Cx) (b : Buf) : Int := if b.fixed || cx.behind then b.ahead else b.ahead + cx.sh.unit

/-- The line that a pointer is at, from the round's first line on, and whether it is the same in all rounds. `u`: the lines by which the pointer moves in a round, 64 half words for each. -/
def lineOf (cx : Cx) (inLoop : Bool) (u : Nat) (l : Lin) : Option Int :=
  if l.a % 64 != 0 || (inLoop && cx.behind) then none else
  if inLoop then (if l.b = 0 ∧ l.s = 64 * (u : Int) then some (l.a / 64) else none)
  else if cx.behind then (if l.b = 64 * (u : Int) ∧ l.s = 0 then some (l.a / 64) else none)
  else if l.b = 0 ∧ l.s = 0 then some (l.a / 64) else none

def findBuf (r : Reg) : List Buf → Nat → Option (Nat × Buf)
  | [], _ => none
  | b :: l, i => if b.ptr = r then some (i, b) else findBuf r l (i + 1)

def showIdx (k : Int) : String := if k = 0 then "i" else if k > 0 then s!"i+{k}" else s!"i-{-k}"

def showMode (m : SMode) (s : SignMod) : String :=
  (if s.abs then "abs " else "") ++ (if s.chs then "-" else "") ++ (if s.conj then "conj " else "") ++ match m with
    | .straight => "" | .zeros => "0" | .real1 => "1" | .hword => "one half word of " | .hlinecplx => "complex " | _ => "permuted "

/-- A term for the reader. Input buffers are x0, x1, … -/
def Tm.show : Tm → String
  | .nil => "?"
  | .ld b k h => s!"x{b}[{showIdx k}].{if h = 0 then "lo" else "hi"}"
  | .fix b k h => s!"x{b}[{k}, fixed].{if h = 0 then "lo" else "hi"}"
  | .rd m s _ _ off r0 r1 r2 _ => if constMode m then showMode m s else
      match m, r0, r1, r2 with
      | .straight, .ld b k 0, .ld b' k' 1, .nil => if b = b' ∧ k = k' then s!"{showMode m s}x{b}[{showIdx k}]" else s!"{showMode m s}({r0.show}, {r1.show})"
      | .hlinecplx, .ld b k 0, .ld b' k' 1, .nil => if b = b' ∧ k = k' then s!"{showMode m s}x{b}[{showIdx k}].{if off < 32 then "lo" else "hi"}" else s!"{showMode m s}({r0.show}, {r1.show})"
      | _, _, _, .nil => s!"{showMode m s}({r0.show}, {r1.show})@{off}"
      | _, _, _, _ => s!"{showMode m s}({r0.show}, {r1.show}, {r2.show}, …)@{off}"
  | .au .rmad x y z => s!"rmad({x.show}, {y.show}, {z.show})"
  | .au .cmad x y z => s!"cmad({x.show}, {y.show}, {z.show})"
  | .acc k => s!"sum[{showIdx k}]"
  | .zero => "0"
  | .wr m p h v => s!"wr({v.show}).{if h = 0 then "lo" else "hi"}{match m with | .hlinecplx => ":cplx" | .fft n => s!":fft{n}" | _ => ""}{if p = .single then "" else ":half"}"
  | .win k a b c d q => s!"({a.show}, {b.show}, {c.show}, {d.show}) from word {k + 16 * q} on"

def reasons : List String :=
  ["nothing of this kernel was written there",
   "the AU op finds no rd of one of its ports that is at least 2 bundles old",
   "Vprec 6 bundles before the wr is not known: set.prec comes too late",
   "the wr finds no AU op that is at least 4 bundles old",
   "ld.normal finds no line: the ld has to be at least 3 bundles before",
   "its value is another one in later rounds than in the first",
   "only the first part of a line is there: ld.h2l without its ld.l2h",
   "ld.l2h needs an ld.h2l into the same register before it, from an address at the same place in its line"]

def V.show : V → String
  | .ok t => t.show
  | .part n t => s!"{t.show}, only the first {n} words"
  | .bad w => s!"unknown (bundle {w.pc}: {reasons[w.what]?.getD "?"})"

def memD (cx : Cx) (n : Node) (d0 d : D) : Instr → M D
  | .ldV r _ => match getR n.regs r with
    | none => .error s!"ld through {r.name}: the check does not know this address"
    | some l => match l.base.bind fun b => findBuf b cx.sh.bufs 0 with
      | none => .error s!"ld through {r.name}: it does not come from the pointer of an input"
      | some (b, bf) => if l.a % 2 != 0 then .error s!"ld through {r.name}: an odd half-word address" else
        match lineOf cx n.loop.isSome (cx.per bf.fixed) { l with a := l.a - l.a % 64 } with
        | none => .error s!"ld through {r.name}: input {b} should be read {if bf.fixed then "at one place" else s!"{cx.sh.unit} line(s) further in each round"}"
        | some k =>
          if bf.fixed && k < 0 then .error s!"ld through {r.name}: a line before input {b}" else
          if !bf.fixed && !decide (0 ≤ k) then .error s!"ld through {r.name}: a line before input {b}" else
          if k + 1 > cx.reach bf then
            .error s!"ld through {r.name}: it reads line {showIdx k} of input {b}, more than {bf.ahead} line(s) behind the last one of the round" else
          if b = accB then .error "too many inputs" else
          if bf.over && !bf.fixed && (cx.sh.sum.isSome || cx.sh.many || decide (k < d0.done)) then .error s!"ld through {r.name}: the output has been written over line {showIdx k} of input {b}" else
          .ok { d with fly := d.fly ++ [(3, ⟨b, bf.fixed, k, (l.a % 64).toNat⟩)] }
  | .stV r _ => match getR n.regs r, d0.rag[pSt]?.getD none with
    | none, _ => .error s!"st through {r.name}: the check does not know this address"
    | _, none => .error "st, and the pointer rSt is not known"
    | some l, some g => if l.base != some cx.sh.out then .error s!"st through {r.name}: it does not come from the pointer of the output" else
      if cx.sh.sum.isSome && !cx.behind then .error s!"st through {r.name}: the sum is not complete before the loop has ended" else
      match lineOf cx n.loop.isSome cx.sh.outU l with
      | none => .error s!"st through {r.name}: the output should move {cx.sh.outU} line(s) further in each round, and start at a line"
      | some k => if k != cx.sh.spotI d.done then .error s!"st through {r.name}: it writes line {showIdx k}, and line {showIdx (cx.sh.spotI d.done)} is next" else
        if cx.behind && !decide (k < cx.sh.rest) then .error s!"st through {r.name}: a line more than the output has" else
        if !cx.behind && !decide (k < cx.sh.outU + cx.sh.rest) then .error s!"st through {r.name}: a line more than the output has" else
        let q := 2 * (g.ptr % 8 % 8)
        let x := (d0.vra[q]?).getD (.bad ⟨0, 0⟩)
        let y := (d0.vra[q + 1]?).getD (.bad ⟨0, 0⟩)
        if x = .ok (cx.sh.wantAt k).1 ∧ y = .ok (cx.sh.wantAt k).2 then .ok { d with done := d.done + 1 }
        else .error s!"st through {r.name}: line {showIdx k} of the output, from R{g.ptr % 8}
  lower half: {x.show}
    expected: {(cx.sh.wantAt k).1.show}
  upper half: {y.show}
    expected: {(cx.sh.wantAt k).2.show}"
  | _ => pure d

/-- The VRA pointers after the bundle, each on its own. -/
def ragOne (ins : List Instr) (port : Nat) (g : Option Rag) : Option Rag :=
  let g := if stepsAt ins port then g.map (stepPort ins port) else g
  let g := if ins.any (fun | .clrVRA => true | _ => false) then some {} else g
  ins.foldl (fun g i => match i with
    | .setPtr q v => if q = port then g.map fun g => { g with ptr := v % 2 ^ ragBits q } else g
    | .setIncr q v => if q = port then g.map fun g => { g with incr := v } else g
    | .setRange 1 q a b => if q = port then g.map fun g => { g with start1 := a, wrap1 := b } else g
    | .setRange _ q a b => if q = port then g.map fun g => { g with start2 := a, wrap2 := b } else g
    | _ => g) g

/-- A step through a port that the simulator refuses, or that is not known. -/
def ragBad (ins : List Instr) (q : Nat) (g : Option Rag) : Bool :=
  stepsAt ins q && match g with
    | none => true
    | some r => r.start1 == 0 && r.wrap1 == 0 && !(r.start2 == 0 && r.wrap2 == 0)

/-- Up to the first that has the age. -/
def upTo {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: l => if p x then [x] else x :: upTo p l

/-- What nobody can need any more is left out, and everything is a bundle older. An AU op asks a snapshot for 2 bundles and a `wr` asks a result for 4, so 2 stands for
2 or more, and 4 for 4 or more: a source that is read once before the loop looks the same in every round. -/
def ageD (vp : Option Prec) (d : D) : D :=
  { d with snaps := d.snaps.map fun l => (upTo (fun x => 2 ≤ x.1) l).map fun x => (min (x.1 + 1) 2, x.2)
           ops := (upTo (fun o => 4 ≤ o.age) d.ops).map fun o => { o with age := min (o.age + 1) 4 }
           old := if d.ops.any (fun o => 4 ≤ o.age) then none else d.old.map (· + 1)
           fly := d.fly.map fun x => (x.1 - 1, x.2)
           vh := vp :: d.vh.take 5 }

/-- `ror` moves the window at register `b` by one word, as it was before the bundle. -/
def rorV (d0 : D) (b q : Nat) : V :=
  let h (i : Nat) : V := (d0.vra[2 * b + i]?).getD (.bad ⟨0, 0⟩)
  match h 0, h 1, h 2, h 3 with
  | .ok a, .ok b, .ok c, .ok d => .ok (.ror a b c d q)
  | .bad w, _, _, _ | _, .bad w, _, _ | _, _, .bad w, _ | _, _, _, .bad w => .bad w
  | _, _, _, _ => .bad ⟨0, 6⟩

/-- Rotations; they come last in a bundle. -/
def rotD (d0 d : D) : Instr → M D
  | .setRot m => .ok { d with rot := rotAt m }
  | .setCreg _ v => .ok { d with fft := if v / 2 % 2 = 1 ∧ v / 8 % 2 = 1 then some (fftSet 0 v) else d.fft.map (fftSet · v) }
  | .ror => match d0.rot with
    | none => .error "ror, and no set.rot R0R1r2 or R2R3r2 before it"
    | some b => .ok { d with vra := setReg (setReg d.vra b (rorV d0 b 0) (rorV d0 b 1)) (b + 1) (rorV d0 b 2) (rorV d0 b 3) }
  | _ => .ok d

/-- `ror` beside a `set.rot`, or beside another op that writes one of the two registers it moves: the machine stops there. -/
def rorLost (ins : List Instr) (d0 : D) : Bool :=
  ins.any (fun | .ror => true | _ => false) && match d0.rot with
    | none => true
    | some b => ins.any fun
      | .setRot _ => true
      | .ldR md r => r % 8 / 2 * 2 == b || md.two && (r + 1) % 8 / 2 * 2 == b
      | .wr _ => match d0.rag[pV]?.getD none with | some g => g.ptr / 64 % 8 / 2 * 2 == b | none => true
      | _ => false

/-- Two writes of one register at which the machine stops: `ld.<mode>` and `wr` into one VRA register, `mv` and `add` into one address register. -/
def wrTwice (ins : List Instr) (d0 : D) : Bool := ins.any fun
  | .ldR md r => ins.any (fun | .wr _ => true | _ => false) && match d0.rag[pV]?.getD none with
    | some g => g.ptr / 64 % 8 == r % 8 || md.two && g.ptr / 64 % 8 == (r + 1) % 8 ||
        ins.any (fun | .wr (.fft _) => true | _ => false) && (g.ptr / 64 % 8 / 2 == r % 8 / 2 || md.two && g.ptr / 64 % 8 / 2 == (r + 1) % 8 / 2)
    | none => true
  | .mv d _ => d.isA && ins.any (fun | .add e _ _ _ => e == d | _ => false)
  | _ => false

def pathD (cx : Cx) (n : Node) (ins : List Instr) (d0 : D) : M D := do
  let dm ← ins.foldlM modeD d0
  let d ← ins.foldlM (rdD d0 dm) dm
  let d ← ins.foldlM (auD cx.sh.sum (!cx.behind && n.loop.isNone) n.pc dm) d
  let d ← ins.foldlM (vraD n.pc d0) d
  let d ← ins.foldlM (memD cx n d0) d
  let d ← ins.foldlM (rotD d0) d
  if (List.range 5).any fun q => ragBad ins q (d0.rag[q]?.getD none) then
    .error "a step through a VRA pointer that is not known, or with range 2 set and range 1 at 0, 0"
  else if rorLost ins d0 then .error "ror beside a set.rot, or beside an op that writes a register it moves"
  else if wrTwice ins d0 then .error "two writes of one register in a bundle"
  else if ptrTwice ins || incrTwice ins || mvLost ins || vCancel ins || (vIncr ins).isSome || clrIncr ins then
    .error "a pair of ops that the machine model stops at (vspa-check says more)"
  else pure { d with rag := (List.range 5).map fun q => ragOne ins q (d0.rag[q]?.getD none) }

/-- The vector side after a bundle. -/
def bundleD (cx : Cx) (n : Node) (ins : List Instr) (d : D) : M D :=
  let d0 := landD d
  if isFnop ins then .ok (ageD d.vp d0) else
  match pathD cx n ins d0 with
  | .ok d' => .ok (ageD d.vp d')
  | .error e => .error e

/-! ## The way through the text -/

/-- The loop that a node is in runs as often as the count register of the call says. -/
def counts (l : Loop) : Bool := match l with
  | some (_, _, .num _) => false
  | _ => true

/-- A number as loop count is one that `set.loop` can hold. -/
def smallCnt : Option Cnt → Bool
  | some (.num k) => decide (k ≤ 65536)
  | _ => true

/-- `set.creg 15` counts from the second bundle on: the one between may hold no `rd` and no `wr`, and `set.creg 15` may not stand in a delay slot. The machine stops there (`fftEarly`). -/
def fftSoon (code : Array (List Instr)) (n : Node) (ins : List Instr) : Bool :=
  let uses (b : Nat) : Bool := (code[b]?.getD []).any fun | .rd _ | .wr _ | .wrFn => true | _ => false
  ins.any (fun | .setCreg .. => true | _ => false) && (n.jump.isSome || uses (n.pc + 1) ||
    (match n.loop with | some (s, e, _) => e == n.pc && uses s | none => false) || match n.inner with | some (s, e, _) => e == n.pc && uses s | none => false)

/-- What the text of a bundle has to be like, whatever the state is. -/
def insBad (code : Array (List Instr)) (sh : Shape) (n : Node) (ins : List Instr) : Option String :=
  if !ins.all okIns then some "it has an op that the check does not follow"
  else if ins.any fun i => match written i with | some r => !sh.clob.contains r | none => false then some "it writes a register that is not among those the kernel may change"
  else if (isRts ins || isBegin ins) && n.jump.isSome then some "an rts or a loop_begin in a delay slot"
  else if !counts n.loop then some "the count of its loop is not the count register of the call"
  else if fftSoon code n ins then some "set.creg 15 in a delay slot, or an rd or a wr in the bundle behind it, where it is not yet known what it sees"
  else none

inductive Out where
  | halt (d : D)
  | split (b e : Node) (d : D)
  deriving Repr

/-- From a node on to the end of the round or of the routine. -/
def go (p : MProg) (q : Plan) (cx : Cx) : Nat → Node → D → Except Err Out
  | 0, n, _ => .error (n.pc, "the way through the text is too long")
  | f + 1, n, d => match p.code[n.pc]? with
    | none => .error (n.pc, "the way leaves the text")
    | some ins => match insBad p.code cx.sh n ins with
      | some e => .error (n.pc, e)
      | none => match bundleD cx n ins d with
        | .error e => .error (n.pc, e)
        | .ok d' => match next p q n with
          | none => .error (n.pc, (cause p q n).getD "the check does not follow this bundle")
          | some [] => if n.loop.isSome || n.inner.isSome then .error (n.pc, "the routine returns in a loop") else .ok (.halt d')
          | some [n'] => if !counts n'.loop then .error (n.pc, "the count of the loop is not the count register of the call") else
            if !smallCnt n'.cnt then .error (n.pc, "a loop count above 65536") else go p q cx f n' d'
          | some (b :: e :: _) => if !(b.loop.isSome && counts b.loop && smallCnt b.cnt) then .error (n.pc, "the count of the loop is not the count register of the call") else .ok (.split b e d')

/-! ### What all rounds have in common -/

def V.meet (pc : Nat) (x y : V) : V := if x = y then x else match x, y with
  | .bad w, _ => .bad w
  | _, .bad w => .bad w
  | _, _ => .bad ⟨pc, 5⟩

def optMeet {α : Type} [DecidableEq α] (x y : Option α) : Option α := if x = y then x else none

def snapMeet (pc : Nat) : List (Nat × V) → List (Nat × V) → List (Nat × V)
  | x :: l, y :: k => if x.1 = y.1 then (x.1, x.2.meet pc y.2) :: snapMeet pc l k else []
  | _, _ => []

def opsMeet (pc : Nat) : List Au → List Au → List Au
  | x :: l, y :: k => if x.age = y.age then ⟨x.age, x.v.meet pc y.v, x.real && y.real, x.whole && y.whole, x.cplx && y.cplx⟩ :: opsMeet pc l k else []
  | _, _ => []

def D.meet (pc : Nat) (x y : D) : D :=
  { vra := x.vra.zipWith (V.meet pc) y.vra, rag := x.rag.zipWith optMeet y.rag, prec := optMeet x.prec y.prec, vp := optMeet x.vp y.vp, vh := x.vh.zipWith optMeet y.vh,
    mode := x.mode.zipWith optMeet y.mode, rot := optMeet x.rot y.rot, fft := optMeet x.fft y.fft, snaps := x.snaps.zipWith (snapMeet pc) y.snaps, ops := opsMeet pc x.ops y.ops,
    old := if x.ops.length = y.ops.length ∧ (opsMeet pc x.ops y.ops).length = x.ops.length then
        (match x.old, y.old with | some a, some b => some (min a b) | _, _ => none) else none,
    fly := x.fly, dat := optMeet x.dat y.dat, done := x.done }

def V.le (x y : V) : Bool := match x with | .bad _ => true | _ => decide (x = y)
def optLe {α : Type} [DecidableEq α] (x y : Option α) : Bool := x.isNone || decide (x = y)
def allLe {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: l, y :: k => f x y && allLe f l k
  | _, _ => false
/-- The first list says something of a beginning of the second. -/
def preLe {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], _ => true
  | x :: l, y :: k => f x y && preLe f l k
  | _, _ => false

/-- What `x` says is true wherever `y` is. -/
def D.le (x y : D) : Bool :=
  allLe V.le x.vra y.vra && allLe optLe x.rag y.rag && optLe x.prec y.prec && optLe x.vp y.vp && allLe optLe x.vh y.vh && allLe optLe x.mode y.mode &&
  allLe (preLe fun a b => a.1 == b.1 && a.2.le b.2) x.snaps y.snaps && preLe (fun a b => a.age == b.age && (!a.real || b.real) && (!a.whole || b.whole) && (!a.cplx || b.cplx) && a.v.le b.v) x.ops y.ops &&
  (match x.old, y.old with | none, _ => true | some a, some b => decide (a ≤ b) && x.ops.length == y.ops.length | _, _ => false) &&
  decide (x.fly = y.fly) && optLe x.dat y.dat && decide (x.done = y.done) && optLe x.rot y.rot && optLe x.fft y.fft

/-- `i` is what a round may start from: a round from it ends in something that says as much again. The last round's end comes with it. -/
def rounds (p : MProg) (q : Plan) (sh : Shape) (fuel : Nat) (b : Node) : Nat → D → Except Err (Node × D × D)
  | 0, _ => .error (b.pc, "what the rounds have in common was not found")
  | f + 1, i => match go p q ⟨sh, false⟩ fuel b i with
    | .error e => .error e
    | .ok (.halt _) => .error (b.pc, "the routine returns in the loop")
    | .ok (.split b' e d) =>
      let d := d.sh (-sh.unit) (-sh.outU)
      if b' != b then .error (b.pc, "the pointers do not grow by the same amount in every round") else
      if d.fly != i.fly then .error (b.pc, "the loads that are on their way at the start of a round are not the same in every round") else
      if d.done != i.done then .error (b.pc, s!"a round should write {sh.outU} line(s)") else
      if i.le d then .ok (e, i, d) else rounds p q sh fuel b f (i.meet b.pc d)

/-- The end of the routine is as it should be. -/
def endBad (sh : Shape) (d : D) : Option String :=
  if d.done != sh.rest then some s!"the output has {sh.outU} line(s) for each round and {d.done} more, and not {sh.rest} more"
  else if d.fft.any (· != 0) then some "a switch of creg 15 is on at the return: set.creg 15, 0xA turns both off"
  else if !d.fly.isEmpty then some "a load is still on its way at the return"
  else match d.ops with
    | [] => some "the kernel has no AU op; the next kernel could find an old cmad"
    | o :: _ => if o.real then none else some "the newest AU op at the return is a cmad, and the next kernel's first wr.straight would find it: an rmad behind it (beside the rts, say) helps"

def finish (p : MProg) (q : Plan) (sh : Shape) (fuel : Nat) (e : Node) (d : D) : Except Err Unit :=
  match go p q ⟨sh, true⟩ fuel e d with
  | .error e => .error e
  | .ok (.split _ _ _) => .error (e.pc, "a second loop")
  | .ok (.halt d') => match endBad sh d' with
    | some m => .error (e.pc, m)
    | none => .ok ()

/-- The longest way that the check follows in one piece. -/
def farthest : Nat := 4096

/-- The number of bundles of a round, from its first node on, with those of the loops inside. -/
def roundLen (p : MProg) (q : Plan) : Nat → Node → Nat
  | 0, _ => 0
  | f + 1, n => match next p q n with
    | some [x] => roundLen p q f x + 1
    | _ => 1

/-- The parts of the shape fit together. -/
def shapeBad (q : Plan) (sh : Shape) : Option String :=
  if sh.unit = 0 then some "no line of output in a round" else
  if !(okReg sh.out && sh.bufs.all fun b => okReg b.ptr) then some "a pointer that is no register" else
  if !sh.okOrder then some "the order of the stores has to name every line of a round once, and there is no line behind the last round" else
  if q.regs.isEmpty then some "no pointer to follow" else
  if !q.late.isEmpty then some "a scalar load" else
  if sh.sum.isSome && (sh.rest != 1 || sh.bufs.any (·.over)) then some "the output of a sum is one line, and not on the place of an input" else
  if sh.sum.any fun s => !s.only0 || !s.noAcc || s.accK != some 0 then some "a step of the sum has to add to acc 0" else none

/-- The whole check of the text from bundle `pc` on; the answer names what each round may start from. -/
def check (code : Array (List Instr)) (le : List (Nat × Nat)) (q : Plan) (pc : Nat) (sh : Shape) : Except Err (Node × D) :=
  let p := Vspa.Proofs.bareProg code le
  let fuel := farthest
  match shapeBad q sh with
  | some m => .error (pc, m)
  | none => match go p q ⟨sh, false⟩ fuel (Walk.start q pc) D.start with
    | .error e => .error e
    | .ok (.halt _) => .error (pc, "the text has no hardware loop")
    | .ok (.split b e d) =>
      let d := d.sh (-sh.unit) (-sh.outU)
      match finish p q sh fuel e d with
      | .error e => .error e
      | .ok () => if 2 * fuel + 65536 * roundLen p q farthest b ≥ 9999999 then .error (b.pc, "the loop has too many bundles for the fuel of a run") else match rounds p q sh (roundLen p q farthest b) b 6 d with
        | .error e => .error e
        | .ok (e', i, d') => if !i.le d then .error (b.pc, "the first round") else
          match finish p q sh fuel e' d' with
          | .error e => .error e
          | .ok () => .ok (b, i)

def accepts (code : Array (List Instr)) (le : List (Nat × Nat)) (q : Plan) (pc : Nat) (sh : Shape) : Bool := match check code le q pc sh with
  | .ok _ => true
  | .error _ => false

/-! ## For the author -/

/-- The registers that the check has to follow: those of `Walk.follows` and the pointers of the loads. -/
def followsAll (code : List (List Instr)) : List Reg :=
  let lds := code.flatten.filterMap fun | .ldV r _ => some r | _ => none
  (follows code ++ lds ++ code.flatten.filterMap fun | .ldV _ (.reg r _) => some r | _ => none).eraseDups

def guess (code : Array (List Instr)) (le : List (Nat × Nat)) (pc : Nat) : Plan :=
  let p := Vspa.Proofs.bareProg code le
  let n := 2 * farthest
  (List.range (le.length + 2)).foldl (fun q _ => tour p q n (Walk.start q pc) []) ⟨none, followsAll (code.toList.drop pc), [], [], true⟩

/-- The first rounds one after the other, without looking for what they have in common: a refusal that comes in one of them names real values. -/
def tryRounds (p : MProg) (q : Plan) (sh : Shape) (fuel : Nat) (r : Nat) : Nat → Node → D → Option (Nat × Err)
  | 0, _, _ => none
  | f + 1, n, d => match go p q ⟨sh, false⟩ fuel n d with
    | .error e => some (r, e)
    | .ok (.halt _) => none
    | .ok (.split b _ d) => tryRounds p q sh fuel (r + 1) f b (d.sh (-sh.unit) (-sh.outU))

/-- The first bundle, on the way through each loop once, that the walk cannot follow, whatever the lines are. -/
def stuck (p : MProg) (q : Plan) : Nat → Node → Option Err
  | 0, _ => none
  | f + 1, n => match next p q n with
    | none => (cause p q n).map fun m => (n.pc, m)
    | some [] => none
    | some [x] => stuck p q f x
    | some (_ :: x :: _) => stuck p q f x

/-- Empty if the check takes the text. Bundles are counted from the entry. -/
def why (code : Array (List Instr)) (le : List (Nat × Nat)) (pc : Nat) (sh : Shape) : List String :=
  let q := guess code le pc
  match shapeBad q sh with
  | some m => [m]
  | none => match check code le q pc sh with
  | .ok _ => []
  | .error (n, m) => match stuck (Vspa.Proofs.bareProg code le) q farthest (Walk.start q pc) with
  | some (n, m) => [s!"bundle {n - pc}: {m}"]
  | none => match tryRounds (Vspa.Proofs.bareProg code le) q sh farthest 1 6 (Walk.start q pc) D.start with
    | some (1, n, m) => [s!"bundle {n - pc}: {m}"]
    | some (r, n, m) => [s!"bundle {n - pc}, in round {r}: {m}"]
    | none => [s!"bundle {n - pc}: {m}"]

end Vspa.Machine.Lines
