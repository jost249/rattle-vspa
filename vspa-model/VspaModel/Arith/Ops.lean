/-
VSPA2 AU lane operations: truncating fp32 multiply / add / multiply-add,
complex multiply-add, and the `half_fixed` store/load conversions.

`half_fixed` in the VRA is **signed-magnitude** (`SM16`), not two's complement:
02_vcpu_architecture.md §3.3 Figure 13 ("VSPA uses a signed-magnitude representation
for HPfixed numbers", 0x7FFF = +0.99997, 0xFFFF = −0.99997, both zeros exist).
Two's-complement Q1.15 (`Q15`) is what custom C kernels and the host use; the two
are distinct types here and only meet through the explicit conversions of
§3.3.1 (`Q15.toSM16`, `SM16.toQ15`). Never mix them.
-/
import VspaModel.Arith.F32

namespace Vspa.Arith

/-! ## Exact arithmetic on decoded values -/

/-- Exact product. -/
def mulExact (x y : Exact) : Exact :=
  ⟨x.neg ^^ y.neg, x.mag * y.mag, x.exp + y.exp⟩

/-- Signed integer significand of `x` at exponent `e ≤ x.exp`. -/
def Exact.alignedInt (x : Exact) (e : Int) : Int :=
  let m : Int := (x.mag <<< (x.exp - e).toNat : Nat)
  if x.neg then -m else m

/-- Exact sum. An exact zero sum is +0 unless both addends are −0
(IEEE 754 §6.3 for every rounding mode but toward −∞; see `cfgEvidence`). -/
def addExact (x y : Exact) : Exact :=
  let e := min x.exp y.exp
  let s := x.alignedInt e + y.alignedInt e
  if s = 0 then ⟨x.neg && y.neg, 0, 0⟩
  else ⟨decide (s < 0), s.natAbs, e⟩

def mulVal : Val → Val → Val
  | .nan, _ => .nan
  | _, .nan => .nan
  | .inf s, .inf t => .inf (s ^^ t)
  | .inf s, .fin y => if y.mag = 0 then .nan else .inf (s ^^ y.neg)
  | .fin x, .inf t => if x.mag = 0 then .nan else .inf (x.neg ^^ t)
  | .fin x, .fin y => .fin (mulExact x y)

def addVal : Val → Val → Val
  | .nan, _ => .nan
  | _, .nan => .nan
  | .inf s, .inf t => if s = t then .inf s else .nan
  | .inf s, .fin _ => .inf s
  | .fin _, .inf t => .inf t
  | .fin x, .fin y => .fin (addExact x y)

/-! ## Lane operations -/

/-- `a · b`, truncated to fp32. -/
def smul (cfg : Cfg) (a b : F32) : F32 := encVal cfg (mulVal (decode cfg a) (decode cfg b))

/-- `a + b`, truncated to fp32. -/
def sadd (cfg : Cfg) (a b : F32) : F32 := encVal cfg (addVal (decode cfg a) (decode cfg b))

/-- One `rmad` lane: `c + a · b` with **two** truncations — the product is truncated to
fp32 first, then the sum. Evidence: 🧪 ISS; manual 03f_vcpu_insn_au_sau_store.md §4.13.3 Table 47 gives
only the formula. -/
def smad (cfg : Cfg) (a b c : F32) : F32 := sadd cfg c (smul cfg a b)

/-- The 1.0 constant (`S1real1`). -/
def F32.one : F32 := 0x3f800000#32

/-- An add **as the AU does it**: there is no plain adder, `a + b` is `rmad a · 1.0 + b`,
so `a` passes through the multiplier and an exponent-255 `a` saturates to 2^128 first
(`0xffc00000 + 0x7f7fffff = 0xf3800000`, 🧪 ISS). This is the oracle op `sadd`;
`sadd` above is the exact-sum step inside `smad`/`cmad`. -/
def saddAu (cfg : Cfg) (a b : F32) : F32 := smad cfg a F32.one b

/-- Flip the sign bit (the `-imag` lanes of `S0hlinecplx`, manual 03e §4.12 source modes). -/
def fneg (x : F32) : F32 := x ^^^ 0x80000000#32

/-- A complex lane pair (real, imaginary). -/
abbrev C32 := F32 × F32

/-- One `cmad` complex lane: `c + a · b`, each part in this order:
`re = c.re + ((a.re·b.re) + (−a.im)·b.im)`, `im = c.im + ((a.re·b.im) + a.im·b.re)`,
every product and every sum truncated. Manual 03f §4.13.3 Table 47:
`V[i] = (S0[i]·S1[i]) + (S0[i+1]·S1[i+1]) + S2[i]`, i.e. the two products are summed first. -/
def cmad (cfg : Cfg) (a b c : C32) : C32 :=
  let (ar, ai) := a
  let (br, bi) := b
  let (cr, ci) := c
  let t3r := sadd cfg (smul cfg ar br) (smul cfg (fneg ai) bi)
  let t3i := sadd cfg (smul cfg ar bi) (smul cfg ai br)
  (sadd cfg cr t3r, sadd cfg ci t3i)

/-! ## 16-bit encodings -/

/-- `half_fixed` as stored in the VRA/DMEM: 1 sign bit + 15-bit magnitude,
value `±m / 2^15`. Evidence: manual 02 §3.3 Figure 13. -/
structure SM16 where
  bits : Half
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Two's-complement Q1.15, value `k / 2^15` for `k ∈ [−32768, 32767]`.
Used by custom C kernels and on the AXI/host side; never the VRA `half_fixed` format. -/
structure Q15 where
  bits : Half
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Two's complement → signed magnitude on raw bits (`ld.2scomp` 16-bit, DMA AXI→DMEM):
−32768 (0x8000) has no SM16 image and saturates to 0xFFFF.
Evidence: manual 02 §3.3.1 and Table 9. -/
def q15ToSm16Bits (b : BitVec 16) : BitVec 16 :=
  if b = 0x8000#16 then 0xFFFF#16
  else if b.msb then 0x8000#16 ||| (-b)
  else b

/-- Signed magnitude → two's complement on raw bits (DMA DMEM→AXI): −0 (0x8000) becomes 0.
Evidence: manual 02 §3.3.1 note and Table 9. -/
def sm16ToQ15Bits (b : BitVec 16) : BitVec 16 :=
  if b.msb then -(b &&& 0x7FFF#16) else b

def Q15.toSM16 (q : Q15) : SM16 := ⟨q15ToSm16Bits q.bits⟩
def SM16.toQ15 (s : SM16) : Q15 := ⟨sm16ToQ15Bits s.bits⟩

/-! ## `half_fixed` store and load -/

/-- `wr` with `AUprec = single`, `Vprec = half_fixed`: fp32 lane → SM16.
Magnitude `min(⌊|x| · 2^15⌋, 0x7FFF)` (truncate, saturate at 1 − 2⁻¹⁵), sign bit copied.

Evidence: truncation + saturation at 1 − 2⁻¹⁵ is 🧪 ISS; the SM16 output format is manual 02 §3.3 Figure 13.
🧪 ISS (see `stHfxEvidence`): the sign is kept also when the magnitude is 0
(−0.0 and −tiny store as 0x8000); exponent-255 patterns are large numbers (0xffc00000 → 0xFFFF).
With `Cfg.ieee` a NaN stores as +0x7FFF.

Written with `BitVec` operations only, so facts about it go through `bv_decide`. -/
def stHfx (cfg : Cfg) (x : F32) : SM16 :=
  let e : BitVec 32 := (x >>> 23) &&& 0xFF#32
  let frac : BitVec 32 := x &&& 0x7FFFFF#32
  let sig : BitVec 32 := frac ||| 0x800000#32
  let isNaN : Bool := cfg.ieeeSpecials && e == 0xFF#32 && frac != 0#32
  let neg : Bool := x.msb && !isNaN
  -- |x| = sig · 2^(e − 150); |x| · 2^15 = sig >> (135 − e) for 1 ≤ e ≤ 126
  let mag : BitVec 32 :=
    if 127#32 ≤ e then 0x7FFF#32                 -- |x| ≥ 1 (and Inf/NaN): saturate
    else if e = 0#32 then 0#32                   -- zero / subnormal: |x| < 2^-126
    else sig >>> (135#32 - e)
  ⟨(if neg then 0x8000#16 else 0#16) ||| mag.setWidth 16⟩

/-- Evidence for the `half_fixed` store. -/
def stHfxEvidence : List (String × Evidence) :=
  [ ("st_hfx = sign | min(floor(|x| * 2^15), 0x7fff), SM16",
      .iss "ccssim2 lin_1_0_63_4, vbeta_14_00_781, 2026-12-20, oracle: -0.9714 -> 0xFC57, saturation 0xFFFF / 0x7FFF"),
    ("half_fixed is signed-magnitude",
      .manual "02_vcpu_architecture.md §3.3 Figure 13 (confirmed on the ISS, ccssim2 lin_1_0_63_4, vbeta_14_00_781, 2026-12-20, oracle)"),
    ("st_hfx keeps the sign of -0.0 and of negatives that truncate to 0 (-> 0x8000)",
      .iss "ccssim2 lin_1_0_63_4, vbeta_14_00_781, 2026-12-20, oracle"),
    ("st_hfx of exponent-255 patterns saturates with the sign kept (0xffc00000 -> 0xFFFF)",
      .iss "ccssim2 lin_1_0_63_4, vbeta_14_00_781, 2026-12-20, oracle"),
    ("ld_hfx is exact, 0x8000 -> 0x80000000, 0x7fff -> 0x3f7ffe00",
      .iss "ccssim2 lin_1_0_63_4, vbeta_14_00_781, 2026-12-20, oracle: all 65536 inputs") ]

/-- `rd` with `Sxprec = half_fixed`, `AUprec = single`: SM16 → fp32, exact
(every SM16 value is an fp32 normal or zero). The sign of zero is kept (0x8000 → −0.0; 🧪 ISS, all 2^16 inputs).
Manual 03e §4.12.3 Figure 21 (half fixed to single precision source load).

Normalisation by an explicit cascade on the leading one, so that `bv_decide` can
reason about it; `ldHfx_spec` in tests compares it with `roundEnc` for all 2^16 inputs. -/
def ldHfx (h : SM16) : F32 :=
  let s : BitVec 32 := (h.bits.setWidth 32 >>> 15) <<< 31
  let m : BitVec 32 := h.bits.setWidth 32 &&& 0x7FFF#32
  -- p = index of the leading one of m (0‥14); value = 2^(p−15) · 1.f
  let p : BitVec 32 :=
    if m.getLsbD 14 then 14 else if m.getLsbD 13 then 13 else if m.getLsbD 12 then 12
    else if m.getLsbD 11 then 11 else if m.getLsbD 10 then 10 else if m.getLsbD 9 then 9
    else if m.getLsbD 8 then 8 else if m.getLsbD 7 then 7 else if m.getLsbD 6 then 6
    else if m.getLsbD 5 then 5 else if m.getLsbD 4 then 4 else if m.getLsbD 3 then 3
    else if m.getLsbD 2 then 2 else if m.getLsbD 1 then 1 else 0
  if m = 0#32 then s
  else s ||| ((p + 112#32) <<< 23) ||| ((m <<< (23#32 - p)) &&& 0x7FFFFF#32)

end Vspa.Arith
