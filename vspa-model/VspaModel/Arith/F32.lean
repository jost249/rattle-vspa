/-
VSPA2 AU single precision: decode, exact values, round-toward-zero encode.

No `Float` anywhere. An fp32 bit pattern is decoded into an *exact* value
`(-1)^neg · mag · 2^exp` with `mag : Nat`, `exp : Int`; operations compute
exactly on these and round (truncate) **once** when encoding back to 32 bits.

The corner cases that the manual leaves open are knobs of `Cfg`, so that the
oracle can decide between them without editing the model:

* `Cfg.manual` — the manual's reading, confirmed bit for bit on the ccssim2 ISS
  (default of `vspa-eval`).
* `Cfg.ieee`   — IEEE-754 binary32 with round-toward-zero, gradual underflow,
  Inf/NaN: the mode for a comparison with a computer's IEEE arithmetic.
-/
import VspaModel.Basic

namespace Vspa.Arith

/-! ## Corner-case configuration -/

/-- Corner-case semantics of the fp32 datapath. -/
structure Cfg where
  /-- Subnormal inputs (exponent field 0, fraction ≠ 0) are read as a zero of the same sign. -/
  daz : Bool
  /-- Results with magnitude below 2⁻¹²⁶ are flushed to a zero of the same sign
  (instead of gradual underflow to a subnormal). -/
  ftz : Bool
  /-- `true`: exponent field 255 encodes Inf/NaN (IEEE). `false`: it is an ordinary
  exponent (2¹²⁸), so there is no NaN and no infinity. -/
  ieeeSpecials : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Our reading of the manual: no subnormals (in or out), no Inf/NaN. -/
def Cfg.manual : Cfg := { daz := true, ftz := true, ieeeSpecials := false }

/-- IEEE binary32 with round-toward-zero. -/
def Cfg.ieee : Cfg := { daz := false, ftz := false, ieeeSpecials := true }

/-- Where each knob of `Cfg.manual` comes from. -/
def cfgEvidence : List (String × Evidence) :=
  [ ("rounding = truncation (round toward zero) to a 24-bit significand in every multiply and add",
      .manual "02_vcpu_architecture.md §3.3; Table 8 rnd = 0"),
    ("rmad/cmad = two truncating fp32 steps (product, then sum), no fusion; exact sums (no double rounding)",
      .iss "ccssim2 lin_1_0_63_4, vbeta_14_00_781, 2026-12-20, oracle/exact.py: 0 mismatches on 73k vectors. Example sadd 0xa8babc79 + 0x0c000004 = 0xa8babc78"),
    ("daz: exponent field 0 (zero or subnormal) reads as a zero of the same sign",
      .iss "ccssim2 lin_1_0_63_4, vbeta_14_00_781, 2026-12-20, oracle/exact.py: 0 mismatches on 73k vectors: 0x80000001 * 1.0 = 0x80000000; manual 02 §3.3"),
    ("ftz: a result with |r| < 2^-126 is a zero with the sign of the exact value",
      .iss "ccssim2 lin_1_0_63_4, vbeta_14_00_781, 2026-12-20, oracle/exact.py: 0 mismatches on 73k vectors: 0x80800001 + 0x00800000 = 0x80000000"),
    ("exponent field 255 is an ordinary exponent: (1.f) * 2^128, no Inf/NaN",
      .iss "ccssim2 lin_1_0_63_4, vbeta_14_00_781, 2026-12-20, oracle/exact.py: 0 mismatches on 73k vectors: 0x7f800000 * 0.5 = 0x7f000000, 0x7fc00000 * 0.5 = 0x7f400000; manual 02 §3.3"),
    ("overflow: |r| >= 2^128 gives sign | 0x7f800000 (the only exponent-255 pattern ever produced)",
      .iss "ccssim2 lin_1_0_63_4, vbeta_14_00_781, 2026-12-20, oracle/exact.py: 0 mismatches on 73k vectors: 2^65 * 2^65 + (-2^127) = 0x7f000000 (product saturates before the add)"),
    ("an exact zero sum is +0 unless both addends are -0",
      .iss "ccssim2 lin_1_0_63_4, vbeta_14_00_781, 2026-12-20, oracle/exact.py: 0 mismatches on 73k vectors") ]

/-! ## Fields -/

/-- Sign bit. -/
def F32.neg (x : F32) : Bool := decide (2 ^ 31 ≤ x.toNat)

/-- Biased exponent field, 0‥255. -/
def F32.expField (x : F32) : Nat := x.toNat / 2 ^ 23 % 256

/-- Fraction field, 0‥2²³−1. -/
def F32.fracField (x : F32) : Nat := x.toNat % 2 ^ 23

/-- Assemble a bit pattern from fields (fields are taken modulo their width). -/
def F32.mk (neg : Bool) (e : Nat) (f : Nat) : F32 :=
  BitVec.ofNat 32 ((if neg then 2 ^ 31 else 0) + e % 256 * 2 ^ 23 + f % 2 ^ 23)

def F32.posZero : F32 := 0x00000000#32
def F32.negZero : F32 := 0x80000000#32
/-- Canonical NaN produced in `Cfg.ieee`. -/
def F32.qnan : F32 := 0x7fc00000#32

/-! ## Exact values -/

/-- An exact finite value `(-1)^neg · mag · 2^exp`. `mag = 0` is a (signed) zero. -/
structure Exact where
  neg : Bool
  mag : Nat
  exp : Int
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A decoded operand: a finite exact value, or (only in `Cfg.ieee`) Inf/NaN. -/
inductive Val where
  | fin (x : Exact)
  | inf (neg : Bool)
  | nan
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Decode a bit pattern under `cfg`. -/
def decode (cfg : Cfg) (x : F32) : Val :=
  let s := F32.neg x
  let e := F32.expField x
  let f := F32.fracField x
  if cfg.ieeeSpecials ∧ e = 255 then
    if f = 0 then .inf s else .nan
  else if e = 0 then
    if cfg.daz then .fin ⟨s, 0, 0⟩ else .fin ⟨s, f, -149⟩
  else
    .fin ⟨s, 2 ^ 23 + f, (e : Int) - 150⟩

/-! ## Round toward zero -/

/-- `⌊m · 2^d⌋` for an integer shift `d`: a left shift for `d ≥ 0`, a truncating right
shift for `d < 0`. This is the only place where precision is lost. -/
def scaleTrunc (m : Nat) (d : Int) : Nat :=
  if 0 ≤ d then m <<< d.toNat else m >>> (-d).toNat

/-- Pattern for an overflowing result (|r| ≥ 2^128): `Cfg.manual` saturates at exactly 2^128
(sign | 0x7f800000, 🧪 ISS); IEEE round-toward-zero gives the largest finite number. -/
def Cfg.ovfPattern (cfg : Cfg) (neg : Bool) : F32 :=
  if cfg.ieeeSpecials then F32.mk neg 254 (2 ^ 23 - 1) else F32.mk neg 255 0

/-- Round an exact value toward zero and encode it. -/
def roundEnc (cfg : Cfg) (x : Exact) : F32 :=
  if x.mag = 0 then F32.mk x.neg 0 0
  else
    -- the value lies in [2^E, 2^(E+1))
    let E : Int := x.exp + (Nat.log2 x.mag : Int)
    if E > 127 then cfg.ovfPattern x.neg
    else if E < -126 then
      if cfg.ftz then F32.mk x.neg 0 0
      else F32.mk x.neg 0 (scaleTrunc x.mag (x.exp + 149))
    else
      -- 24-bit significand in [2^23, 2^24)
      let sig := scaleTrunc x.mag (23 - (Nat.log2 x.mag : Int))
      F32.mk x.neg (E + 127).toNat (sig - 2 ^ 23)

/-- Encode a decoded value. -/
def encVal (cfg : Cfg) : Val → F32
  | .fin x => roundEnc cfg x
  | .inf s => F32.mk s 255 0
  | .nan => F32.qnan

/-! ## Basic facts about truncation -/

/-- Truncation never increases the magnitude: for a right shift by `k`,
`⌊m / 2^k⌋ · 2^k ≤ m`. -/
theorem shiftRight_mul_le (m k : Nat) : (m >>> k) * 2 ^ k ≤ m := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_mul_le_self m (2 ^ k)

/-- …and loses less than one unit in the last place. -/
theorem lt_shiftRight_succ_mul (m k : Nat) : m < (m >>> k + 1) * 2 ^ k := by
  rw [Nat.shiftRight_eq_div_pow]
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have := Nat.lt_div_mul_add (a := m) hp
  rw [Nat.add_mul, Nat.one_mul]; exact this

/-- `scaleTrunc` with a non-positive shift is a truncation: `scaleTrunc m d · 2^(-d) ≤ m`
(both sides exact naturals), i.e. `|trunc x| ≤ |x|` on the exact value. -/
theorem scaleTrunc_le (m : Nat) (d : Int) (hd : d ≤ 0) :
    scaleTrunc m d * 2 ^ (-d).toNat ≤ m := by
  unfold scaleTrunc
  by_cases h : 0 ≤ d
  · have : d = 0 := by omega
    subst this; simp
  · simp only [h, if_false]; exact shiftRight_mul_le m _

/-- …within one unit of the last kept place. -/
theorem lt_scaleTrunc_succ (m : Nat) (d : Int) (hd : d ≤ 0) :
    m < (scaleTrunc m d + 1) * 2 ^ (-d).toNat := by
  unfold scaleTrunc
  by_cases h : 0 ≤ d
  · have : d = 0 := by omega
    subst this; simp
  · simp only [h, if_false]; exact lt_shiftRight_succ_mul m _

/-- A non-negative shift is exact. -/
theorem scaleTrunc_exact (m : Nat) (d : Int) (hd : 0 ≤ d) :
    scaleTrunc m d = m * 2 ^ d.toNat := by
  simp [scaleTrunc, hd, Nat.shiftLeft_eq]

end Vspa.Arith
