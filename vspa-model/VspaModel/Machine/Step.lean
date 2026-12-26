/-
One VLIW bundle of the machine (docs/MACHINE.md, "Step").

Within a bundle every instruction reads the state from **before** the bundle (M2 of
timedomain.sx: an `rd` does not see an `ld.<Rmode>` commit of its own bundle; a `st` does not
see a `wr` of its own bundle), with two measured exceptions:
* `set.Smode` / `set.prec` already apply to an `rd` in the same bundle ("in the same
  bundle the rd already sees the new mode");
* `fill.w` / `mv.w [rV]` use an rV set in their own bundle (🧪 ISS), whereas `rd`, `wr`, `st`
  see a `set.VRAptr` only from the next bundle.
-/
import VspaModel.Machine.State
import VspaModel.Machine.Decode

namespace Vspa.Machine

open Vspa.Arith.Lane (Prec SignMod srcConv wrConv one zero rmad cmadLane rmac cmacLane mads maf)

abbrev M := Except String

/-! ## Scalar helpers -/

def St.reg (s : St) (r : Reg) : Word := if r.isA then s.a[r.n]! else s.g[r.n]!

def St.setReg (s : St) (r : Reg) (v : Word) : St :=
  if r.isA then { s with a := s.a.set! r.n v } else { s with g := s.g.set! r.n v }

def St.src (s : St) (x : Src) : Word :=
  match x with
  | .reg r => s.reg r
  | .imm v => BitVec.ofInt 32 v

def St.cregD (s : St) (n : Nat) : Nat := s.creg.getD n 0

/-! ## Source path (`rd`) -/

/-- Type converter output: 64 fp32 lanes from the register at `ptr[8:6]`.
Single sources read a register pair Rr:Rr+1 (🧪 ISS: "S0 single at R0 takes R0:R1");
half-word sources read 64 half-words of Rr. -/
def tcOut (s : St) (p : Prec) (r : Nat) : Lanes × Array Bool :=
  let idx := (List.range nLanes).toArray
  match p with
  | .single =>
    -- lanes 32..63 come from R(r | 1): the pair's odd register, or Rr again when r is odd
    -- (🧪 ISS 2026-12-21, oracle probe: single sources at R0..R7, offsets 0 and 34)
    (idx.map fun i => if i < 32 then s.vraWord r i else s.vraWord (r ||| 1) (i - 32),
     idx.map fun i => if i < 32 then s.vraWordU r i else s.vraWordU (r ||| 1) (i - 32))
  | _ =>
    (idx.map fun i => srcConv p ((s.vraHalf r i).setWidth 32),
     idx.map fun i => s.vraHalfU r i)

/-- The stateless permutation modes and the `fft<n>` names (🧪 ISS 2026-12-21, docs/MACHINE.md
"Source path"). The `fft<n>` names are other names of the same mode codes (Target/Data.lean,
tab32/tab34), except `s0fft1` (its own code, not modelled). Kept out of `parseSmodeItem`'s match
so that the proofs' reductions of the basic modes stay as they were. -/
def parseSmodePerm (it : String) : M (Option (Nat × SMode) × Option String) :=
  match it with
  | "s0word" | "s0group2nc" => pure (some (0, .perm .cbcast), none)
  | "s0group2nr" => pure (some (0, .hword), none)
  | "s0fftn" => pure (some (0, .fft 0), none)
  | "s0fft1" => pure (some (0, .fft 1), none)
  | "s0fft2" => pure (some (0, .fft 2), none)
  | "s0fft3" => pure (some (0, .fft 3), none)
  | "s0fft4" => pure (some (0, .fft 4), none)
  | "s0fft5" => pure (some (0, .zeros), none)
  | "s0i1r1i1r1" => pure (some (0, .perm .i1r1), none)
  | "s0i1i1r1r1" => pure (some (0, .perm .i1i1r1r1), none)
  | "s0cplx1" => pure (some (0, .perm .cplx1S0), none)
  | "s1cplx1" => pure (some (1, .perm .cplx1S1), none)
  | "s1interp2nc" => pure (some (1, .perm .interp2nc), none)
  | "s1i2i1r2r1" => pure (some (1, .perm .i2i1r2r1), none)
  | "s1r2c" => pure (some (1, .perm .r2c), none)
  | "s1r2c_re0" => pure (some (1, .perm .r2cRe0), none)
  | "s1r2c_im0" => pure (some (1, .perm .r2cIm0), none)
  | "s1r2c_conj" => pure (some (1, .perm .r2cConj), none)
  | "s1real_conj" => pure (some (1, .perm .realConj), none)
  | "s1cplx_conj" => pure (some (1, .perm .cplxConj), none)
  | "s2i1r1i1r1" => pure (some (2, .perm .i1r1), none)
  | "s2i1i2r1r2" => pure (some (2, .perm .i1i2r1r2), none)
  | "s2cplx1" => pure (some (2, .perm .cplx1S2), none)
  | "s2fftn" => pure (some (2, .fft 0), none)
  | "s2fft1" => pure (some (2, .fft 1), none)
  | "s2fft2" => pure (some (2, .fft 2), none)
  | "s2fft3" => pure (some (2, .fft 3), none)
  | "s2fft4" => pure (some (2, .fft 4), none)
  | "s2fft5" => pure (some (2, .zeros), none)
  | _ => throw s!"unsupported Smode {it}"

/-- Parse one `set.Smode` item (lower case, done by `decode`) into (port, mode) or an S0 sign modifier. -/
def parseSmodeItem (it : String) : M (Option (Nat × SMode) × Option String) :=
  match it with
  | "s0straight" => pure (some (0, .straight), none)
  | "s1straight" => pure (some (1, .straight), none)
  | "s2straight" => pure (some (2, .straight), none)
  | "s0hword" => pure (some (0, .hword), none)
  | "s0hlinecplx" => pure (some (0, .hlinecplx), none)
  | "s1hlinecplx" => pure (some (1, .hlinecplx), none)
  | "s2hlinecplx" => pure (some (2, .hlinecplx), none)
  | "s0real1" => pure (some (0, .real1), none)
  | "s1real1" => pure (some (1, .real1), none)
  | "s2real1" => pure (some (2, .real1), none)
  | "s0zeros" => pure (some (0, .zeros), none)
  | "s2zeros" => pure (some (2, .zeros), none)
  | "s1interp2nr" => pure (some (1, .interp2nr), none)
  | "s1nco" => pure (some (1, .nco), none)
  | "s0conj" => pure (none, some "conj")
  | "s0chs" => pure (none, some "chs")
  -- S0abs is an S0 mode (ISA 03e Table 43: the type converter output with the sign cleared)
  | "s0abs" => pure (some (0, .straight), some "abs")
  | _ => parseSmodePerm it

/-- Signs of S0 that the machine does not take. `S0conj` with `S0group2nc`: the ISS negates the odd lanes there, unlike for `S0word` with the
same lanes; the chip does as for `S0word` (✅ one board, 2026-12-24). A sign with `S0zeros`: the ISS gives +0 (🧪 2026-12-25, visible behind `mads`,
or `rmad` with −0 from S2), and no chip has been asked. `s0fft3` and `s0fft5` are other names of the two modes. -/
def signStop (sign : SignMod) (items : List String) : Bool :=
  sign.conj && items.any (fun it => it == "s0group2nc" || it == "s0fft3") ||
    (sign.conj || sign.chs) && items.any (fun it => it == "s0zeros" || it == "s0fft5")

/-- `set.Smode`: a port named in the instruction gets its new mode; the S0 sign modifiers are
part of the S0 mode register, so they are replaced whenever S0 is named (and only then).
An S0 modifier without an S0 mode is rejected (not in ISA 03e Table 42). -/
def applySmode (s : St) (items : List String) : M St := do
  let mut mode := s.mode
  let mut sign : SignMod := {}
  let mut s0named := false
  let mut anySign := false
  for it in items do
    let (pm, sg) ← parseSmodeItem it
    if let some (p, m) := pm then
      if p == 0 then s0named := true
      mode := mode.set! p { (mode[p]!) with mode := m }
    if let some g := sg then
      anySign := true
      match g with
      | "conj" => sign := { sign with conj := true }
      | "chs" => sign := { sign with chs := true }
      | _ => sign := { sign with abs := true }
  if anySign && !s0named then throw "set.Smode with an S0 sign modifier but no S0 mode"
  if signStop sign items then throw "set.Smode: S0conj with S0group2nc, or a sign with S0zeros (not modelled)"
  if s0named then mode := mode.set! 0 { (mode[0]!) with sign := sign }
  return { s with mode := mode }

/-- The S0 lanes that carry an imaginary part, which `S0conj` negates: it works on the complex element, before the mode spreads
it over the lanes (🧪 ISS 2026-12-24, every S0 mode, `tests/full/diff_vec.py`). `S0group2nc` is an exception there, see `applySmode`. -/
def imagLane (m : SMode) (i : Nat) : Bool :=
  match m with
  | .hlinecplx | .perm .cbcast | .perm .cplx1S0 => i % 4 == 1 || i % 4 == 2
  | .perm .i1i1r1r1 => i % 4 == 2 || i % 4 == 3
  | _ => i % 2 == 1

/-! ### Butterflies (docs/MACHINE.md "FFT")

Control register 15 holds two switches. Bit 1 of a written value lets bit 0 into the first (FFT sources), bit 3 lets
bit 2 into the second (`wr.fft<n>` writes one line). The machine keeps them as bits 0 and 2 of its register 15, so 0 is
the state after the startup (🧪 ISS 2026-12-25). -/

def fftSet (old v : Nat) : Nat :=
  (if v / 2 % 2 == 1 then v % 2 else old % 2) + (if v / 8 % 2 == 1 then v / 4 % 2 else old / 4 % 2) * 4

def St.fftOn (s : St) : Bool := s.cregD 15 % 2 == 1
def St.fftLine (s : St) : Bool := s.cregD 15 / 4 % 2 == 1

/-- What `S0fft<n>` and `S2fft<n>` mean with the FFT switch off (`none`: `S0fft1`, a code of its own, not modelled). -/
def fftAlias (port n : Nat) : Option SMode :=
  if port == 0 then [some .hword, none, some (.perm .cbcast), some (.perm .cbcast), some .real1].getD n none
  else [some (.perm .i1r1), some .straight, some (.perm .cplx1S2), some (.perm .i1i2r1r2), some .real1].getD n none

/-- The state an `rd` takes its mode from: an `fft<n>` mode is its alias while the switch is off. -/
def unalias (s : St) (port : Nat) : St :=
  match s.mode[port]!.mode with
  | .fft n => if s.fftOn then s else match fftAlias port n with
    | some m => { s with mode := s.mode.set! port { (s.mode[port]!) with mode := m } }
    | none => s
  | _ => s

/-- The complex element of butterfly `m` (0..7) of `fft<n>`: `u`, or `v`, 2^(n-1) elements behind it, among 16. `fftn` (n = 0) takes
element m of eight on both ports. `b`: where the pointer stands in the line, in elements (words or half-words). -/
def fftElem (n b m : Nat) (v : Bool) : Nat :=
  if n == 0 then 8 * (b / 16) + m else 16 * (b / 32) + let d := 2 ^ (n - 1); m / d * (2 * d) + m % d + if v then d else 0

/-- Source lane `i` with the FFT switch on, as a lane of the type converter and whether it is negated. The even lanes 2e
carry the results: e = 2m and 2m + 1 the real parts of u - v*w and u + v*w, 16 more the imaginary parts. -/
def fftLane (port n b i : Nat) : Nat × Bool :=
  let e := i / 2
  let m := e % 16 / 2
  let im := 16 ≤ e
  let minus := e % 2 == 0
  if port == 0 then
    let odd := i % 2 == 1
    (2 * fftElem n b m true + (if im == odd then 0 else 1), minus != (odd && !im))
  else (2 * fftElem n b m false + (if im then 1 else 0), false)

/-- The value an `rd` on `port` loads into its source register, from the VRA state `sv`
(before the bundle), the pointer `ptr` (before the bundle) and the modes of `sm` (S-modes after
this bundle's `set.Smode`, precisions from before the bundle). -/
def readPort (sv sm : St) (port ptr : Nat) : M (Lanes × Array Bool) := do
  let pm := sm.mode[port]!
  let p := sm.sprec[port]!
  if sm.auPrec != .single then throw "AUprec other than single"
  let r := (ptr / lineHalves) % 8
  let off := ptr % lineHalves
  let (tc, tu) := tcOut sv p r
  let idx := (List.range nLanes).toArray
  let known := Array.replicate nLanes false
  -- `sel i` = which type-converter lane feeds source lane i (none: a constant)
  let (raw, ru) : Lanes × Array Bool ←
    match pm.mode with
    | .straight => pure (tc, tu)
    | .real1 => pure (Array.replicate nLanes one, known)
    | .zeros => pure (Array.replicate nLanes zero, known)
    | .hword =>
      -- one element broadcast; a single element is addressed by ptr[5:1] (🧪 ISS)
      let j := (if p == .single then off / 2 else off) % nLanes
      pure (Array.replicate nLanes tc[j]!, Array.replicate nLanes tu[j]!)
    | .hlinecplx =>
      -- half select ptr[5] for half-word sources; single uses the lower half (ISA 03e Table 43)
      let h := if p == .single then 0 else off / 32
      let src (i : Nat) : Option Nat :=
        let k := i / 4 + 16 * h
        match port, i % 4 with
        | 0, 0 => some (2 * k) | 0, 1 => some (2 * k + 1) | 0, 2 => some (2 * k + 1) | 0, _ => some (2 * k)
        | 1, 0 => some (2 * k) | 1, 1 => some (2 * k + 1) | 1, 2 => some (2 * k) | 1, _ => some (2 * k + 1)
        | _, 0 => some (2 * k) | _, 1 => none | _, 2 => some (2 * k + 1) | _, _ => none
      pure (idx.map fun i =>
              match src i with
              | some j => if port == 0 && i % 4 == 1 then tc[j]! ^^^ 0x80000000#32 else tc[j]!
              | none => zero,
            idx.map fun i => match src i with | some j => tu[j]! | none => false)
    -- 🧪 ISS 2026-12-21 (oracle Smode probe, 150 cases exact): `e` = the complex element at the
    -- pointer, `h` = the half selected by ptr[5] (half-word sources only)
    | .perm k =>
      -- creg 24 = c (the interpolation order): S1interp2nc repeats each complex element on
      -- 2^(c+1) lane pairs, starting at the pointer's complex element rounded down to a multiple
      -- of 16 / 2^c; orders 5 and 6 pass the line straight (🧪 ISS 2026-12-21, 140 cases:
      -- single and half, orders 0-6, 10 offsets; MACHINE.md)
      let c := sm.cregD 24
      if k == .interp2nc && c > 6 then throw s!"S1interp2nc with creg 24 = {c}"
      let ncStart := ((if p == .single then off / 4 else off / 2) / (16 / 2 ^ c)) * (16 / 2 ^ c)
      let e := if p == .single then 2 * (off / 4) else 2 * (off / 2)
      let h := if p == .single then 0 else 32 * (off / 32)
      -- (type-converter lane, negated) or a constant (some false: +0, some true: 1)
      let sel (i : Nat) : Sum (Nat × Bool) Bool :=
        let q := i % 4
        match k with
        | .cbcast => if q == 0 || q == 3 then .inl (e, false) else .inl (e + 1, q == 1)
        | .i1r1 => .inl (e + i % 2, false)
        | .i1i1r1r1 => .inl (e + q / 2, false)
        | .cplx1S0 => .inr (q == 0 || q == 3)
        | .cplx1S1 => .inr (i % 2 == 0)
        | .cplx1S2 => .inr (q == 0)
        | .i1i2r1r2 => .inl (4 * (i / 4) + (if q == 0 then 2 else if q == 1 then 0 else if q == 2 then 3 else 1), false)
        | .interp2nc =>
          if c ≥ 5 then .inl (i, false) else .inl (2 * (ncStart + i / 2 / 2 ^ (c + 1)) + i % 2, false)
        | .i2i1r2r1 => .inl (4 * (i / 4) + (if q == 1 then 2 else if q == 2 then 1 else q), false)
        | .r2c => .inl (i / 2 + h, false)
        | .r2cRe0 => if i % 2 == 0 then .inr false else .inl (i / 2 + h, false)
        | .r2cIm0 => if i % 2 == 1 then .inr false else .inl (i / 2 + h, false)
        | .r2cConj => .inl (i / 2 + h, i / 2 % 2 == 1)
        | .realConj => .inl (i, i % 2 == 1)
        | .cplxConj => .inl (2 * (i / 4) + i % 2 + h, i % 2 == 1)
      pure (idx.map fun i =>
              match sel i with
              | .inl (j, ng) => if ng then tc[j % nLanes]! ^^^ 0x80000000#32 else tc[j % nLanes]!
              | .inr c => if c then one else zero,
            idx.map fun i => match sel i with | .inl (j, _) => tu[j % nLanes]! | .inr _ => false)
    | .fft n =>
      if port == 1 || !sm.fftOn then throw s!"S{port}fft{n} without the FFT switch in creg 15 (not modelled)"
      if pm.sign != {} then throw "an S0 sign with an fft mode (not modelled)"
      -- the odd lanes of S2 play no part in `cmad`
      let b := if p == .single then off / 2 else off
      pure (idx.map fun i => let (j, ng) := fftLane port n b i
                             if ng then tc[j]! ^^^ 0x80000000#32 else tc[j]!,
            idx.map fun i => port == 2 && i % 2 == 1 || tu[(fftLane port n b i).1]!)
    -- the NCO's samples (abstract, model (a)): unknown words; `Run.phaseRd` records the sample
    -- and advances the index (🧪 ISS, oracle/probe_nco.py checks 4-7)
    | .nco =>
      if port != 1 then throw "nco mode on a port other than S1"
      pure (zeroLanes, Array.replicate nLanes true)
    | .interp2nr =>
      if port != 1 then throw "interp2nr on a port other than S1"
      let ord := sm.cregD 24
      if ord > 6 then throw s!"S1interp2nr with creg 24 = {ord}"
      let n := 2 ^ ord
      -- the first element: the one at the pointer (off for half sources, off / 2 for single),
      -- rounded down to a multiple of 64 / n; order 0 passes the lanes straight through
      -- (🧪 ISS 2026-12-21, oracle probe: orders 0-6, offsets 0-62, single and half)
      let a := 64 / n
      let o := if p == .single then (if ord == 1 then 0 else off / 2 / a * a) else off / a * a
      pure (idx.map fun i => tc[(i / n + o) % nLanes]!, idx.map fun i => tu[(i / n + o) % nLanes]!)
  if port == 0 then
    return (idx.map fun i => pm.sign.apply (imagLane pm.mode i) raw[i]!, ru)
  else
    -- S1/S2 have no sign modifiers (ISA 03e Table 42; `applySmode` only sets S0's)
    return (raw, ru)

/-! ## AU -/

def newestSnap (snaps : List Snap) : Option Snap :=
  snaps.find? fun sn => 2 ≤ sn.age

def auOp (s : St) (op : Instr) (pc : Nat) : M (OpRes × Array String) := do
  let mut srcs : Array Snap := #[]
  let mut notes : Array String := #[]
  for p in [0:3] do
    match newestSnap s.snaps[p]! with
    | some sn => srcs := srcs.push sn
    | none =>
      notes := notes.push s!"pc {pc}: AU op without an rd on S{p} ≥ 2 bundles earlier (unknown source)"
      srcs := srcs.push ⟨0, zeroLanes, Array.replicate nLanes true, s.vPrec⟩
  -- Vprec of the newest rd that feeds this op
  let vp := (srcs.foldl (fun (b : Snap) sn => if sn.age ≤ b.age then sn else b) srcs[0]!).vprec
  if vp != s.vPrec then
    notes := notes.push s!"pc {pc}: a set.prec changes Vprec between the rd and the op"
  let s0 := srcs[0]!.v; let s1 := srcs[1]!.v; let s2 := srcs[2]!.v
  let u0 := srcs[0]!.u; let u1 := srcs[1]!.u; let u2 := srcs[2]!.u
  let idx := (List.range nLanes).toArray
  match op with
  | .rmad =>
    let v := idx.map fun i => rmad s0[i]! s1[i]! s2[i]!
    let u := idx.map fun i => u0[i]! || u1[i]! || u2[i]!
    return (⟨0, v, .real, vp, pc, u⟩, notes)
  | .cmad =>
    let v := idx.map fun i =>
      if i % 2 == 0 then cmadLane s0[i]! s1[i]! s0[i+1]! s1[i+1]! s2[i]! else zero
    let u := idx.map fun i =>
      if i % 2 == 0 then u0[i]! || u1[i]! || u0[i+1]! || u1[i+1]! || u2[i]! else true
    return (⟨0, v, .cplx, vp, pc, u⟩, notes)
  | _ => return (⟨0, zeroLanes, .clr, vp, pc, Array.replicate nLanes false⟩, notes)

/-- The accumulator lanes of `rmac`/`cmac` (the newest AU result, at any distance; `clr.au`: +0)
and of `maf` (the newest result ≥ 4 bundles old, what a `wr` in its place would write)
(🧪 ISS 2026-12-21, tests/machine/vspa/mac.sx). `none`: no such result in this routine. -/
def auTap (s : St) (op : Instr) : Option OpRes :=
  match op with
  | .rmac | .cmac => s.ops.head?
  | .maf => s.ops.find? (fun o => 4 ≤ o.age)
  | _ => none

/-- `rmac`, `cmac`, `mads`, `maf` (kept apart from `auOp`, whose shape the proofs rely on).
`rmac`/`cmac` read S0, S1 and the accumulator, `maf` the fed-back result, S1 and S2, `mads` all
three ports. -/
def auAccOp (s : St) (op : Instr) (pc : Nat) : M (OpRes × Array String) := do
  let ports : List Nat := match op with
    | .rmac | .cmac => [0, 1]
    | .maf => [1, 2]
    | _ => [0, 1, 2]
  let mut srcs : Array Snap := #[]
  let mut notes : Array String := #[]
  for p in [0:3] do
    match newestSnap s.snaps[p]! with
    | some sn => srcs := srcs.push sn
    | none =>
      if ports.contains p then
        notes := notes.push s!"pc {pc}: AU op without an rd on S{p} ≥ 2 bundles earlier (unknown source)"
      srcs := srcs.push ⟨0, zeroLanes, Array.replicate nLanes true, s.vPrec⟩
  -- Vprec of the newest rd that feeds this op
  let vp := match ports.map (srcs[·]!) with
    | [] => s.vPrec
    | u :: us => (us.foldl (fun (b : Snap) sn => if sn.age ≤ b.age then sn else b) u).vprec
  if vp != s.vPrec then
    notes := notes.push s!"pc {pc}: a set.prec changes Vprec between the rd and the op"
  let s0 := srcs[0]!.v; let s1 := srcs[1]!.v; let s2 := srcs[2]!.v
  let u0 := srcs[0]!.u; let u1 := srcs[1]!.u; let u2 := srcs[2]!.u
  let idx := (List.range nLanes).toArray
  let (a, ua) := match auTap s op with
    | some o => (o.v, o.u)
    | none => (zeroLanes, Array.replicate nLanes true)
  if (auTap s op).isNone && !(op matches .mads) then
    notes := notes.push (if op matches .maf then s!"pc {pc}: maf without an AU op ≥ 4 bundles earlier (unknown feedback)"
      else s!"pc {pc}: rmac/cmac without an earlier AU op (unknown accumulator)")
  match op with
  | .rmac =>
    return (⟨0, idx.map (fun i => rmac a[i]! s0[i]! s1[i]!), .real, vp, pc,
             idx.map fun i => ua[i]! || u0[i]! || u1[i]!⟩, notes)
  | .cmac =>
    let v := idx.map fun i =>
      if i % 2 == 0 then cmacLane a[i]! s0[i]! s1[i]! s0[i+1]! s1[i+1]! else zero
    let u := idx.map fun i =>
      if i % 2 == 0 then ua[i]! || u0[i]! || u1[i]! || u0[i+1]! || u1[i+1]! else true
    return (⟨0, v, .cplx, vp, pc, u⟩, notes)
  | .maf =>
    return (⟨0, idx.map (fun i => maf a[i]! s1[i]! s2[i]!), .real, vp, pc,
             idx.map fun i => ua[i]! || u1[i]! || u2[i]!⟩, notes)
  | _ =>
    return (⟨0, idx.map (fun i => mads s0[i]! s1[i]! s2[i]!), .real, vp, pc,
             idx.map fun i => u0[i]! || u1[i]! || u2[i]!⟩, notes)

/-- `wr`: the newest result issued ≥ 4 bundles earlier, into register `r`. Without such a result
V holds whatever the caller left: the register becomes unknown (and a note is made). -/
def doWr (s : St) (ops : List OpRes) (mode : WrMode) (r : Nat) (pc : Nat) : M St := do
  let some o := ops.find? (fun o => 4 ≤ o.age)
    | let t := { s with notes := s.notes.push s!"pc {pc}: wr before any AU op (unknown V)" }
      return (List.range lineWords).foldl (fun t i => t.setVraWord r i 0#32 true) t
  match mode, o.vprec with
  | .straight, .single =>
    if o.kind == .cplx then throw s!"pc {pc}: wr.straight of a cmad result (odd lanes undefined)"
    return (List.range lineWords).foldl (fun t i => t.setVraWord r i o.v[i]! o.u[i]!) s
  | .straight, p =>
    if o.kind == .cplx then throw s!"pc {pc}: wr.straight of a cmad result (odd lanes undefined)"
    return (List.range nLanes).foldl
      (fun t i => t.setVraHalf r i ((wrConv p o.v[i]!).setWidth 16) o.u[i]!) s
  | .hlinecplx, .single =>
    if o.kind == .real then throw s!"pc {pc}: wr.hlinecplx of a real op (not modelled)"
    return (List.range lineWords).foldl (fun t i => t.setVraWord r i o.v[2 * i]! o.u[2 * i]!) s
  | .hlinecplx, _ => throw s!"pc {pc}: wr.hlinecplx with this Vprec is not modelled"
  | .fft _, _ => throw s!"pc {pc}: wr.fft<n>" -- `doWrFft`

/-- `wr.hlinecplx` with the V pointer's half select `h` (ptr[5]): the even lanes of the newest
result ≥ 4 bundles old (one value per complex lane pair; `rmad` results too). Under Vprec
single they fill the 32 words of the line, the pointer offset is ignored. Under half / half_fixed they
fill the 32 half-words of half `h`, converted; the other half of the line is kept (🧪 ISS
2026-12-21, oracle probe: rmad and cmad, V offsets 0, 2, 32, 34). -/
def doWrHl (s : St) (ops : List OpRes) (r h : Nat) (pc : Nat) : M St := do
  let some o := ops.find? (fun o => 4 ≤ o.age)
    | let t := { s with notes := s.notes.push s!"pc {pc}: wr before any AU op (unknown V)" }
      return (List.range lineWords).foldl (fun t i => t.setVraWord r i 0#32 true) t
  match o.vprec with
  | .single =>
    return (List.range lineWords).foldl (fun t i => t.setVraWord r i o.v[2 * i]! o.u[2 * i]!) s
  | p =>
    return (List.range 32).foldl
      (fun t i => t.setVraHalf r (32 * (h % 2) + i) ((wrConv p o.v[2 * i]!).setWidth 16) o.u[2 * i]!) s

/-- The even result lane (by its half) that `wr.fft<n>` puts into element `j`. In one line: the results go where `fft<n>` took
its inputs from, the sum to u, the difference to v. In two registers: elements 0..15 of the sums, then of the differences. -/
def fftWord (line : Bool) (n j : Nat) : Nat :=
  let c := j / 2
  if line then
    let d := if n == 0 then 1 else 2 ^ (n - 1)
    16 * (j % 2) + 2 * (c / (2 * d) * d + c % d) + (if c / d % 2 == 0 then 1 else 0)
  else 16 * (j % 2) + 2 * (c % 8) + (if c < 8 then 1 else 0)

/-- `wr.fft<n>`: 32 elements into register `r` (`line`), or, for `fftn` and `fft1`, 16 each into the even and the odd register of the
pair of `r` (🧪 ISS 2026-12-25). `off`: rV's place in the line. The elements are words, or half-words by Vprec; they go to the 32 or 16
around the pointer, the others stay. -/
def doWrFft (s : St) (ops : List OpRes) (line : Bool) (n r off pc : Nat) : M St := do
  let some o := ops.find? (fun o => 4 ≤ o.age) | throw s!"pc {pc}: wr.fft<n> before any AU op"
  if o.kind == .real then throw s!"pc {pc}: wr.fft<n> of a real op (not modelled)"
  if !line && 2 ≤ n then throw s!"pc {pc}: wr.fft{n} with creg 15 set for two registers (the ISS stops, or gives no butterflies)"
  let b := if o.vprec == .single then off / 2 else off
  return (List.range lineWords).foldl (fun t j =>
      let q := 2 * fftWord line n j
      let (r, e) := if line then (r, b / 32 * 32 + j) else (r / 2 * 2 + j / 16, b / 16 * 16 + j % 16)
      if o.vprec == .single then t.setVraWord r e o.v[q]! o.u[q]!
      else t.setVraHalf r e ((wrConv o.vprec o.v[q]!).setWidth 16) o.u[q]!) s

/-! ## Loads into the VRA -/

def commitLd (s : St) (l : Landing) (mode : LdMode) (r : Nat) : St :=
  let half (i : Nat) : BitVec 16 :=
    let w := l.line[i / 2]!
    if i % 2 == 0 then w.setWidth 16 else (w >>> 16).setWidth 16
  let low (r : Nat) (s : St) : St := (List.range l.off).foldl (fun t i => t.setVraHalf r (lineHalves - l.off + i) (half i) l.lineU[i / 2]!) s
  match mode with
  | .normal => (List.range lineWords).foldl (fun t i => t.setVraWord r i l.line[i]! l.lineU[i]!) s
  | .h2l => -- h2l: Rx[63−off : 0] = memRead[63 : off] (ISA 03d Table 33)
    (List.range (lineHalves - l.off)).foldl
      (fun t i => t.setVraHalf r i (half (i + l.off)) l.lineU[(i + l.off) / 2]!) s
  | .l2h => low r s
  | .l2h_h2l => (List.range (lineHalves - l.off)).foldl (fun t i => t.setVraHalf ((r + 1) % 8) i (half (i + l.off)) l.lineU[(i + l.off) / 2]!) (low r s)
  | .h2l_l2h => low ((r + 1) % 8) ((List.range (lineHalves - l.off)).foldl (fun t i => t.setVraHalf r i (half (i + l.off)) l.lineU[(i + l.off) / 2]!) s)

def postMod (s : St) (base : Word) (pm : PostMod) : Word :=
  match pm with
  | .lines n => base + BitVec.ofInt 32 (n * lineHalves)
  | .units n => base + BitVec.ofInt 32 n
  | .reg r neg => if neg then base - s.reg r else base + s.reg r

end Vspa.Machine
