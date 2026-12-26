/-
Value-level error bounds of the fp32 datapath under `Cfg.manual` (the ISS-verified semantics):
every rounded result `y` of an exact value `x` has the sign of `x` and `|y| ≤ |x|`, and, unless
it saturates or flushes, `|x| < |y| + ulp(y)`. Applied to `smul` and `sadd`.

Values are compared without rationals: `Exact.absLe y x` scales both significands to the
common exponent `min y.exp x.exp`.
-/
import VspaModel.Arith.Theorems
import Std.Tactic.BVDecide

namespace Vspa.Arith

/-- `|y| ≤ |x|` for exact values, compared at the common exponent. -/
def Exact.absLe (y x : Exact) : Prop :=
  y.mag * 2 ^ (y.exp - min y.exp x.exp).toNat ≤ x.mag * 2 ^ (x.exp - min y.exp x.exp).toNat

/-- `|x| < |y| + 2^y.exp`, i.e. x lies below the next value on y's grid. -/
def Exact.absLtSucc (x y : Exact) : Prop :=
  x.mag * 2 ^ (x.exp - min y.exp x.exp).toNat < (y.mag + 1) * 2 ^ (y.exp - min y.exp x.exp).toNat

/-- The decoded value of a pattern in `Cfg.manual` (which never yields Inf/NaN). -/
def decodeM (x : F32) : Exact :=
  if F32.expField x = 0 then ⟨F32.neg x, 0, 0⟩
  else ⟨F32.neg x, 2 ^ 23 + F32.fracField x, (F32.expField x : Int) - 150⟩

theorem decode_manual_eq (x : F32) : decode Cfg.manual x = .fin (decodeM x) := by
  rw [decode_manual, decodeM]; split <;> rfl

theorem F32.neg_mk (n : Bool) (e f : Nat) : F32.neg (F32.mk n e f) = n := by
  simp only [F32.neg, F32.mk, BitVec.toNat_ofNat, Nat.reducePow]
  have := Nat.mod_lt e (show 0 < 256 by decide)
  have := Nat.mod_lt f (show 0 < 8388608 by decide)
  cases n <;> simp <;> omega

theorem decodeM_mk (n : Bool) (e f : Nat) (he : 1 ≤ e ∧ e ≤ 255) (hf : f < 2 ^ 23) :
    decodeM (F32.mk n e f) = ⟨n, 2 ^ 23 + f, (e : Int) - 150⟩ := by
  simp only [decodeM, F32.neg_mk, F32.expField_mk, F32.fracField_mk,
    Nat.mod_eq_of_lt (show e < 256 by omega), Nat.mod_eq_of_lt hf]
  rw [if_neg (by omega)]

theorem decodeM_mk_zero (n : Bool) : (decodeM (F32.mk n 0 0)).mag = 0 := by
  simp [decodeM, F32.expField_mk]

/-- The significand bounds of the normal branch. -/
theorem scaleTrunc_norm (m : Nat) (hm : m ≠ 0) :
    2 ^ 23 ≤ scaleTrunc m (23 - (Nat.log2 m : Int)) ∧ scaleTrunc m (23 - (Nat.log2 m : Int)) < 2 ^ 24 := by
  have h1 := Nat.log2_self_le hm
  have h2 := (Nat.lt_log2_self (n := m))
  unfold scaleTrunc
  by_cases hL : Nat.log2 m ≤ 23
  · rw [if_pos (by omega), Nat.shiftLeft_eq]
    have : (23 - (Nat.log2 m : Int)).toNat = 23 - Nat.log2 m := by omega
    rw [this]
    have e1 : (2:Nat) ^ 23 = 2 ^ m.log2 * 2 ^ (23 - m.log2) := by rw [← Nat.pow_add]; congr 1; omega
    have e2 : (2:Nat) ^ 24 = 2 ^ (m.log2 + 1) * 2 ^ (23 - m.log2) := by rw [← Nat.pow_add]; congr 1; omega
    constructor
    · rw [e1]; exact Nat.mul_le_mul_right _ h1
    · rw [e2]; exact Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide))
  · rw [if_neg (by omega), Nat.shiftRight_eq_div_pow]
    have : (-(23 - (Nat.log2 m : Int))).toNat = Nat.log2 m - 23 := by omega
    rw [this]
    have hp : 0 < 2 ^ (m.log2 - 23) := Nat.pow_pos (by decide)
    constructor
    · rw [Nat.le_div_iff_mul_le hp, ← Nat.pow_add]
      have : 23 + (m.log2 - 23) = m.log2 := by omega
      rw [this]; exact h1
    · rw [Nat.div_lt_iff_lt_mul hp, ← Nat.pow_add]
      have : 24 + (m.log2 - 23) = m.log2 + 1 := by omega
      rw [this]; exact h2


/-- The normal branch: truncating to 24 bits never increases the magnitude and loses less
than one unit in the last place. -/
theorem normal_bounds (n : Bool) (m : Nat) (e : Int) :
    let L : Int := Nat.log2 m
    let y : Exact := ⟨n, scaleTrunc m (23 - L), e + L - 23⟩
    y.absLe ⟨n, m, e⟩ ∧ Exact.absLtSucc ⟨n, m, e⟩ y := by
  intro L y
  simp only [Exact.absLe, Exact.absLtSucc, y, L, scaleTrunc]
  by_cases hL : Nat.log2 m ≤ 23
  · have hk : (23 - (Nat.log2 m : Int)).toNat = 23 - Nat.log2 m := by omega
    rw [if_pos (by omega), Nat.shiftLeft_eq, hk]
    have hmin : min (e + (Nat.log2 m : Int) - 23) e = e + (Nat.log2 m : Int) - 23 := by omega
    rw [hmin]
    have h0 : (e + (Nat.log2 m : Int) - 23 - (e + (Nat.log2 m : Int) - 23)).toNat = 0 := by omega
    have h1 : (e - (e + (Nat.log2 m : Int) - 23)).toNat = 23 - Nat.log2 m := by omega
    rw [h0, h1]
    simp only [Nat.pow_zero, Nat.mul_one]
    constructor
    · exact Nat.le_refl _
    · omega
  · have hk : (-(23 - (Nat.log2 m : Int))).toNat = Nat.log2 m - 23 := by omega
    rw [if_neg (by omega), Nat.shiftRight_eq_div_pow, hk]
    have hmin : min (e + (Nat.log2 m : Int) - 23) e = e := by omega
    rw [hmin]
    have h0 : (e - e).toNat = 0 := by omega
    have h1 : (e + (Nat.log2 m : Int) - 23 - e).toNat = Nat.log2 m - 23 := by omega
    rw [h0, h1]
    simp only [Nat.pow_zero, Nat.mul_one]
    constructor
    · exact Nat.div_mul_le_self m _
    · have hp : 0 < 2 ^ (m.log2 - 23) := Nat.pow_pos (by decide)
      have := Nat.lt_div_mul_add (a := m) hp
      rw [Nat.add_mul, Nat.one_mul]; exact this


/-- Normal-range rounding decodes to the `normal_bounds` value. -/
theorem decodeM_roundEnc_normal (x : Exact) (hm : x.mag ≠ 0)
    (hhi : ¬ x.exp + (Nat.log2 x.mag : Int) > 127) (hlo : ¬ x.exp + (Nat.log2 x.mag : Int) < -126) :
    roundEnc Cfg.manual x = F32.mk x.neg (x.exp + (Nat.log2 x.mag : Int) + 127).toNat
      (scaleTrunc x.mag (23 - (Nat.log2 x.mag : Int)) - 2 ^ 23) ∧
    decodeM (roundEnc Cfg.manual x) =
      ⟨x.neg, scaleTrunc x.mag (23 - (Nat.log2 x.mag : Int)), x.exp + (Nat.log2 x.mag : Int) - 23⟩ := by
  have hr : roundEnc Cfg.manual x = F32.mk x.neg (x.exp + (Nat.log2 x.mag : Int) + 127).toNat
      (scaleTrunc x.mag (23 - (Nat.log2 x.mag : Int)) - 2 ^ 23) := by
    simp only [roundEnc, hm, if_false, hhi, hlo]
  refine ⟨hr, ?_⟩
  rw [hr]
  have ⟨s1, s2⟩ := scaleTrunc_norm x.mag hm
  generalize scaleTrunc x.mag (23 - (Nat.log2 x.mag : Int)) = s at s1 s2 ⊢
  simp only [Nat.reducePow] at s1 s2 ⊢
  rw [decodeM_mk _ _ _ (by omega) (by omega)]
  simp only [Exact.mk.injEq, true_and]
  constructor
  · omega
  · omega

/-- **Truncation never increases the magnitude**, end to end: for every exact value `x`,
the pattern `roundEnc Cfg.manual x` decodes to `y` with `|y| ≤ |x|` and the sign of `x`
(including overflow, which saturates at 2^128 ≤ |x|, and FTZ, which gives ±0). -/
theorem roundEnc_absLe (x : Exact) :
    (decodeM (roundEnc Cfg.manual x)).absLe x ∧ (decodeM (roundEnc Cfg.manual x)).neg = x.neg := by
  by_cases hm : x.mag = 0
  · have : roundEnc Cfg.manual x = F32.mk x.neg 0 0 := by simp [roundEnc, hm]
    rw [this]
    simp [Exact.absLe, decodeM, F32.expField_mk, F32.neg_mk]
  by_cases hhi : x.exp + (Nat.log2 x.mag : Int) > 127
  · have hr : roundEnc Cfg.manual x = F32.mk x.neg 255 0 := by
      simp [roundEnc, hm, hhi, Cfg.ovfPattern, Cfg.manual]
    rw [hr, decodeM_mk _ _ _ (by omega) (by decide)]
    refine ⟨?_, rfl⟩
    simp only [Exact.absLe, Nat.add_zero]
    have h1 := Nat.log2_self_le hm
    calc 2 ^ 23 * 2 ^ ((255 : Nat) - 150 - min ((255 : Nat) - 150 : Int) x.exp).toNat
        = 2 ^ (23 + ((255 : Nat) - 150 - min ((255 : Nat) - 150 : Int) x.exp).toNat) := by
          rw [Nat.pow_add]
      _ ≤ 2 ^ (Nat.log2 x.mag + (x.exp - min ((255 : Nat) - 150 : Int) x.exp).toNat) :=
          Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2 ^ Nat.log2 x.mag * 2 ^ (x.exp - min ((255 : Nat) - 150 : Int) x.exp).toNat := by
          rw [Nat.pow_add]
      _ ≤ x.mag * 2 ^ (x.exp - min ((255 : Nat) - 150 : Int) x.exp).toNat :=
          Nat.mul_le_mul_right _ h1
  by_cases hlo : x.exp + (Nat.log2 x.mag : Int) < -126
  · have : roundEnc Cfg.manual x = F32.mk x.neg 0 0 := by
      simp [roundEnc, hm, hhi, hlo, Cfg.manual]
    rw [this]
    simp [Exact.absLe, decodeM, F32.expField_mk, F32.neg_mk]
  · rw [(decodeM_roundEnc_normal x hm hhi hlo).2]
    exact ⟨(normal_bounds x.neg x.mag x.exp).1, rfl⟩

/-- **The error is below one ulp** whenever the result is neither saturated nor flushed
(2^-126 ≤ |x| < 2^128): `|x| < |y| + ulp(y)`. -/
theorem roundEnc_lt_ulp (x : Exact) (hm : x.mag ≠ 0)
    (hhi : ¬ x.exp + (Nat.log2 x.mag : Int) > 127) (hlo : ¬ x.exp + (Nat.log2 x.mag : Int) < -126) :
    Exact.absLtSucc x (decodeM (roundEnc Cfg.manual x)) := by
  rw [(decodeM_roundEnc_normal x hm hhi hlo).2]
  exact (normal_bounds x.neg x.mag x.exp).2

/-! ## `smul` and `sadd` -/

theorem smul_eq_roundEnc (a b : F32) :
    smul Cfg.manual a b = roundEnc Cfg.manual (mulExact (decodeM a) (decodeM b)) := by
  simp [smul, decode_manual_eq, mulVal, encVal]

theorem sadd_eq_roundEnc (a b : F32) :
    sadd Cfg.manual a b = roundEnc Cfg.manual (addExact (decodeM a) (decodeM b)) := by
  simp [sadd, decode_manual_eq, addVal, encVal]

/-- `|smul a b| ≤ |a·b|` (exact product of the decoded operands), with the sign of `a·b`. -/
theorem smul_absLe (a b : F32) :
    let p := mulExact (decodeM a) (decodeM b)
    (decodeM (smul Cfg.manual a b)).absLe p ∧ (decodeM (smul Cfg.manual a b)).neg = p.neg := by
  rw [smul_eq_roundEnc]; exact roundEnc_absLe _

/-- `|a·b| < |smul a b| + ulp` unless the product saturates or flushes. -/
theorem smul_lt_ulp (a b : F32) (hm : (mulExact (decodeM a) (decodeM b)).mag ≠ 0)
    (hhi : ¬ (mulExact (decodeM a) (decodeM b)).exp
        + (Nat.log2 (mulExact (decodeM a) (decodeM b)).mag : Int) > 127)
    (hlo : ¬ (mulExact (decodeM a) (decodeM b)).exp
        + (Nat.log2 (mulExact (decodeM a) (decodeM b)).mag : Int) < -126) :
    Exact.absLtSucc (mulExact (decodeM a) (decodeM b)) (decodeM (smul Cfg.manual a b)) := by
  rw [smul_eq_roundEnc]; exact roundEnc_lt_ulp _ hm hhi hlo

/-- `|sadd a b| ≤ |a + b|` (exact sum of the decoded operands), with the sign of the sum. -/
theorem sadd_absLe (a b : F32) :
    let s := addExact (decodeM a) (decodeM b)
    (decodeM (sadd Cfg.manual a b)).absLe s ∧ (decodeM (sadd Cfg.manual a b)).neg = s.neg := by
  rw [sadd_eq_roundEnc]; exact roundEnc_absLe _

/-- `|a + b| < |sadd a b| + ulp` unless the sum saturates or flushes. -/
theorem sadd_lt_ulp (a b : F32) (hm : (addExact (decodeM a) (decodeM b)).mag ≠ 0)
    (hhi : ¬ (addExact (decodeM a) (decodeM b)).exp
        + (Nat.log2 (addExact (decodeM a) (decodeM b)).mag : Int) > 127)
    (hlo : ¬ (addExact (decodeM a) (decodeM b)).exp
        + (Nat.log2 (addExact (decodeM a) (decodeM b)).mag : Int) < -126) :
    Exact.absLtSucc (addExact (decodeM a) (decodeM b)) (decodeM (sadd Cfg.manual a b)) := by
  rw [sadd_eq_roundEnc]; exact roundEnc_lt_ulp _ hm hhi hlo

/-! ## Canonical patterns, multiplication by 1.0, adding −0 -/

theorem expField_bv (x : F32) : F32.expField x = ((x >>> 23) &&& 0xFF#32).toNat := by
  simp only [F32.expField, BitVec.toNat_and, BitVec.toNat_ushiftRight]
  rw [show (0xFF#32).toNat = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem fracField_bv (x : F32) : F32.fracField x = (x &&& 0x7FFFFF#32).toNat := by
  simp only [F32.fracField, BitVec.toNat_and]
  rw [show (0x7FFFFF#32).toNat = 2 ^ 23 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- Patterns that `Cfg.manual` arithmetic can produce: no subnormals, exponent 255 only as ±2^128. -/
def Canonical (x : F32) : Prop :=
  (F32.expField x = 0 → F32.fracField x = 0) ∧ (F32.expField x = 255 → F32.fracField x = 0)

/-- Structural (LdHfx.lean): standard axioms only. -/
theorem ldHfx_canonical (h : SM16) : Canonical (ldHfx h) := by
  obtain ⟨b⟩ := h
  have hb := b.isLt
  simp only [Canonical, F32.expField, F32.fracField]
  by_cases hm : b.toNat % 2 ^ 15 = 0
  · rw [ldHfx_zero b hm, s_toNat]
    constructor <;> intro <;> omega
  · obtain ⟨k, hk, hlo, hhi, e⟩ := ldHfx_eq_ldForm b hm
    obtain ⟨hR, hP1, hP2⟩ := ldForm_toNat b k hk hlo hhi
    rw [e, hR]
    generalize b.toNat % 2 ^ 15 * 2 ^ (23 - k) = P at hP1 hP2
    constructor <;> intro <;> omega

theorem mk_zero_of_exp0 (x : F32) (he : F32.expField x = 0) (hf : F32.fracField x = 0) :
    x = F32.mk (F32.neg x) 0 0 := by
  conv => lhs; rw [← F32.mk_fields x]
  rw [he, hf]

/-- Multiplying a canonical pattern by 1.0 (`S1real1`) gives it back. -/
theorem smul_one (x : F32) (hx : Canonical x) : smul Cfg.manual x 0x3f800000#32 = x := by
  have h1 : decodeM 0x3f800000#32 = ⟨false, 2 ^ 23, -23⟩ := by decide
  rw [smul_eq_roundEnc, h1]
  simp only [mulExact, Bool.xor_false]
  by_cases he : F32.expField x = 0
  · have hd : decodeM x = ⟨F32.neg x, 0, 0⟩ := by simp [decodeM, he]
    rw [hd]
    have : roundEnc Cfg.manual ⟨F32.neg x, 0 * 2 ^ 23, 0 + -23⟩ = F32.mk (F32.neg x) 0 0 := by
      simp [roundEnc]
    rw [this, ← mk_zero_of_exp0 x he (hx.1 he)]
  · have hd : decodeM x = ⟨F32.neg x, 2 ^ 23 + F32.fracField x, (F32.expField x : Int) - 150⟩ := by
      simp [decodeM, he]
    rw [hd]
    have : ((F32.expField x : Int) - 150 + -23) = ((F32.expField x : Int) - 150) - ((23 : Nat) : Int) := by omega
    simp only
    rw [this, roundEnc_mul_pow _ _ _ _ _ (by omega)]
    exact roundEnc_decode_normal x he hx.2

/-- Adding −0 to a canonical pattern gives it back (−0 + −0 = −0, −0 + +0 = +0). -/
theorem sadd_negZero (p : F32) (hp : Canonical p) : sadd Cfg.manual 0x80000000#32 p = p := by
  by_cases he : F32.expField p = 0
  · have hf := hp.1 he
    have hpz := mk_zero_of_exp0 p he hf
    rw [hpz]
    cases F32.neg p <;> decide
  · have := sadd_posZero p hp.2
    rw [if_neg he] at this
    -- −0 and +0 behave alike against a non-zero addend
    have hn : decode Cfg.manual 0x80000000#32 = .fin ⟨true, 0, 0⟩ := by decide
    have hz : decode Cfg.manual 0#32 = .fin ⟨false, 0, 0⟩ := by decide
    have hm : (decodeM p).mag ≠ 0 := by simp [decodeM, he]
    have hsame : addExact ⟨true, 0, 0⟩ (decodeM p) = addExact ⟨false, 0, 0⟩ (decodeM p) := by
      simp only [addExact, Exact.alignedInt, Nat.zero_shiftLeft, Int.natCast_zero, Int.neg_zero]
      simp only [if_true, Bool.false_eq_true, if_false, Int.zero_add]
      have : (decodeM p).alignedInt (min 0 (decodeM p).exp) ≠ 0 := by
        simp only [Exact.alignedInt, Nat.shiftLeft_eq]
        have : (decodeM p).mag * 2 ^ ((decodeM p).exp - min 0 (decodeM p).exp).toNat ≠ 0 :=
          Nat.mul_ne_zero hm (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide)))
        split <;> omega
      simp only [Exact.alignedInt] at this
      rw [if_neg this, if_neg this]
    simp only [sadd, decode_manual_eq] at this ⊢
    rw [decode_manual_eq] at hn hz
    simp only [Val.fin.injEq] at hn hz
    rw [hn]; rw [hz] at this
    simp only [addVal, encVal] at this ⊢
    rw [hsame]; exact this

end Vspa.Arith
