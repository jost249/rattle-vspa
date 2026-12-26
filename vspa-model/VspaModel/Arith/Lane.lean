/-
Per-lane AU API for the machine semantics (stage B, `VspaModel/Machine/`).

Split of responsibilities:
* **Machine** (routing): which VRA element feeds which AU lane — S-modes such as `straight`,
  `hword`, `hlinecplx` duplication, constant sources (`S1real1`, `S2zeros`), the rS pointers,
  and the packing of `wr` results into VRA half-words / words.
* **Lane** (this file): what happens to one element on its way in (type converter, sign
  modifiers), the AU arithmetic of one lane, and the type converter on the way out (`wr`).

All arithmetic is `Cfg.manual`, the semantics verified bit for bit on the ccssim2 ISS. Half-word values travel as the low 16 bits of a `Word`.
-/
import VspaModel.Arith.Bounds

namespace Vspa.Arith.Lane

/-! ## Precisions (`set.prec`) -/

/-- Element precision of a VRA operand or of the AU (`S0prec`…`S2prec`, `AUprec`, `Vprec`). -/
inductive Prec where
  | single     -- 32-bit fp32 (one VRA word)
  | half       -- 16-bit half float
  | halfFixed  -- 16-bit `half_fixed`, signed magnitude (SM16)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Bits per element in the VRA. -/
def Prec.bits : Prec → Nat
  | .single => 32
  | .half | .halfFixed => 16

/-! ## Constants of the constant S-modes -/

/-- `S0real1` / `S1real1` / `S2real1`: fp32 1.0. -/
def one : F32 := 0x3f800000#32
/-- `S0zeros` / `S2zeros`: fp32 +0 (manual 03e: floating-point constant "0"). -/
def zero : F32 := 0x00000000#32

/-! ## Source path: type converter, then sign modifiers -/

/-- `half` → fp32 (Sxprec half, AUprec single): exact; exponent 0 (zero or subnormal) reads
as a signed zero (DAZ); exponent 31 reads as sign | 0x7f800000 whatever the fraction
(🧪 ISS, oracle round 2: 0x7c00 and 0x7e00 → 0x7f800000). -/
def ldHf (h : Half) : F32 :=
  let neg := decide (2 ^ 15 ≤ h.toNat)
  let e := (h.toNat >>> 10) % 32
  let f := h.toNat % 1024
  if e = 0 then F32.mk neg 0 0
  else if e = 31 then F32.mk neg 255 0
  else F32.mk neg (e + 112) (f <<< 13)

/-- fp32 → `half` (AUprec single, Vprec half): truncate the significand to 11 bits;
|x| < 2^-14 → signed zero (no subnormals); |x| ≥ 2^16 → sign | 0x7C00
(🧪 ISS, oracle round 2: 70000 → 0x7c00, 65504 → 0x7bff, 1e-5 → 0x0000). The input is a
canonical AU result; a raw exponent-255 pattern gives sign | 0x7C00 like 2^128. -/
def stHf (x : F32) : Half :=
  let s : Nat := if F32.neg x then 0x8000 else 0
  let e := F32.expField x
  let f := F32.fracField x
  if e < 113 then BitVec.ofNat 16 s                          -- |x| < 2^-14 (incl. 0, subnormal)
  else if e > 142 then BitVec.ofNat 16 (s + 0x7C00)          -- |x| ≥ 2^16
  else BitVec.ofNat 16 (s + (e - 112) * 1024 + f / 8192)

def halfEvidence : List (String × Evidence) :=
  [ ("st_half: truncate to 11 bits, FTZ below 2^-14, saturate at 2^16 to sign|0x7c00",
      .iss "oracle round 2 (ccssim2 lin_1_0_63_4, 2026-12-20): 70000 -> 0x7c00, 65504 -> 0x7bff, 1e-5 -> 0x0000"),
    ("ld_half: DAZ for exponent 0, exponent 31 -> sign|0x7f800000, else exact",
      .iss "oracle round 2: all 65536 patterns, 0 mismatches (0x7c00, 0x7e00, 0xfc01 -> sign|0x7f800000; 0x0001, 0x83ff -> signed 0)") ]

/-- Type converter VRA element → AU source (AUprec single). `raw` is the element as stored;
half precisions use its low 16 bits. -/
def srcConv (p : Prec) (raw : Word) : F32 :=
  match p with
  | .single => raw
  | .halfFixed => ldHfx ⟨raw.setWidth 16⟩
  | .half => ldHf (raw.setWidth 16)

/-- Optional sign operations of the S0 path (and `conj` of S1), applied bitwise to the sign
bit **after** the type converter and the source muxing, before the multiplier
(manual 03e §4.12.4 Table 43 note 1). `abs` clears the sign, `chs` (`sign`) inverts every
element, `conj` inverts the imaginary (odd) elements; `conj` + `chs` therefore inverts the real
ones. Since DAZ happens in the multiplier, `chs` of a subnormal gives a zero of the new sign. -/
structure SignMod where
  abs  : Bool := false
  chs  : Bool := false
  conj : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

def SignMod.none : SignMod := {}

/-- Apply the sign operations to one element; `imag` = the element is an imaginary part. -/
def SignMod.apply (m : SignMod) (imag : Bool) (x : F32) : F32 :=
  let x := if m.abs then x &&& 0x7fffffff#32 else x
  if m.chs ^^ (m.conj && imag) then x ^^^ 0x80000000#32 else x

def signModEvidence : Evidence :=
  .iss "oracle round 2: S0chs flips the sign bit (-0 included), S0abs clears it, S0conj flips the imag part (on a real rmad: the odd lanes); manual 03e §4.12.4 Table 43 note 1"

/-- Sign-bit inversion (`S0chs`). -/
def fneg (x : F32) : F32 := Arith.fneg x
/-- Sign-bit clear (`S0abs`). -/
def fabs (x : F32) : F32 := x &&& 0x7fffffff#32

/-- `half_fixed` element → fp32 (`rd` with Sxprec half_fixed). -/
def rdHfx (h : SM16) : F32 := ldHfx h
/-- fp32 → `half_fixed` element (`wr` with Vprec half_fixed). -/
def wrHfx (x : F32) : SM16 := stHfx Cfg.manual x

/-! ## AU lane operations (AUprec single) -/

/-- `rmad`, one lane: `V[i] = T(S2[i] + T(S0[i]·S1[i]))`. -/
def rmad (s0 s1 s2 : F32) : F32 := smad Cfg.manual s0 s1 s2

/-- `rmac`, one lane: `V[i] = T(V[i] + T(S0[i]·S1[i]))` (accumulator in place of S2;
🧪 ISS, oracle round 2 `rmac3`, `rmac4clr`; `clr.au` leaves +0). -/
def rmac (acc s0 s1 : F32) : F32 := smad Cfg.manual s0 s1 acc

/-- `mads`, one lane: `p = T(S0·S1)`, `V = T(p + sign(p)·S2)`, where a −0 product counts as
negative (🧪 ISS, oracle round 2; manual 03f Table 46 note 4). -/
def mads (s0 s1 s2 : F32) : F32 :=
  let p := smul Cfg.manual s0 s1
  sadd Cfg.manual p (if p.msb then Arith.fneg s2 else s2)

/-- `maf`, one lane: `V[n] = T(S2 + T(V[n−4]·S1))` — the accumulator output fed back into the
multiplier (🧪 ISS, oracle round 2 `maf`). -/
def maf (v s1 s2 : F32) : F32 := smad Cfg.manual v s1 s2

/-- Complex multiply-add of one complex lane, as verified on the ISS. -/
def cmad (a b c : C32) : C32 := Arith.cmad Cfg.manual a b c

/-- `cmac`: the accumulator in place of S2 (🧪 ISS, oracle round 2 `cmac3`). -/
def cmac (acc a b : C32) : C32 := Arith.cmad Cfg.manual a b acc

/-- `cmad`, one output lane of a lane pair (manual 03f §4.13.3 Table 47):
`V[i] = T(S2[i] + T(T(S0[i]·S1[i]) + T(S0[i+1]·S1[i+1])))` on the **routed** source lanes
(the `hlinecplx` duplication with its `−imag` element is the machine's job). -/
def cmadLane (s0i s1i s0j s1j s2i : F32) : F32 :=
  sadd Cfg.manual s2i (sadd Cfg.manual (smul Cfg.manual s0i s1i) (smul Cfg.manual s0j s1j))

/-- `cmac`, one output lane: the accumulator in place of S2. -/
def cmacLane (acc s0i s1i s0j s1j : F32) : F32 := cmadLane s0i s1i s0j s1j acc

/-- The lane-pair form agrees with the ISS-verified `cmad` once the machine has routed
`S0 = (ar, −ai | ai, ar)`, `S1 = (br, bi | br, bi)`, `S2 = (cr | ci)`. -/
theorem cmad_eq_lanes (a b c : C32) :
    Arith.cmad Cfg.manual a b c =
      (cmadLane a.1 b.1 (fneg a.2) b.2 c.1, cmadLane a.2 b.1 a.1 b.2 c.2) := by
  obtain ⟨ar, ai⟩ := a; obtain ⟨br, bi⟩ := b; obtain ⟨cr, ci⟩ := c
  simp only [Arith.cmad, cmadLane, fneg, Prod.mk.injEq]
  rw [sadd_comm Cfg.manual (smul Cfg.manual ai br)]
  simp

/-! ## Store path (`wr`): AU result → VRA element under `Vprec` -/

/-- Type converter AU (single) → VRA element. Half precisions return the half-word in the
low 16 bits; the machine packs pairs into words (even lane = low half-word, 🧪 ISS). -/
def wrConv (p : Prec) (v : F32) : Word :=
  match p with
  | .single => v
  | .halfFixed => (stHfx Cfg.manual v).bits.setWidth 32
  | .half => (stHf v).setWidth 32

/-- A `half_fixed` element survives the full lane round trip `rd` → `rmad ·1 + (−0)` → `wr`. -/
theorem halfFixed_roundtrip (h : Half) :
    wrConv .halfFixed (rmad (srcConv .halfFixed (h.setWidth 32)) one 0x80000000#32)
      = h.setWidth 32 := by
  have hw : (h.setWidth 32).setWidth 16 = h := by
    delta Vspa.Half at *; bv_decide
  simp only [wrConv, srcConv, rmad, one, smad, hw]
  rw [smul_one _ (ldHfx_canonical ⟨h⟩), sadd_negZero _ (ldHfx_canonical ⟨h⟩), stHfx_ldHfx]

end Vspa.Arith.Lane
