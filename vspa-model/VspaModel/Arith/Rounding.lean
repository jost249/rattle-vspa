/-
What a pattern in single precision is worth in an ordered field, and how far the chip's product and sum are from the exact ones: at most `2^-23` of the exact result, and `2^-126` more where
the result is so small that the chip writes 0.
-/
import VspaModel.Arith.Bounds
import VspaModel.Arith.Modulus
namespace Vspa.Arith
open Lean.Grind Cplx
universe u
variable {K : Type u} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]
attribute [local instance] Semiring.natCast Ring.intCast

theorem two_pos : (0 : K) < 2 := by grind
theorem two_ne : (2 : K) ≠ 0 := by have := two_pos (K := K); grind
theorem pow_pos (n : Nat) : (0 : K) < 2 ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; grind
theorem zpow_pos (e : Int) : (0 : K) < 2 ^ e := by
  rcases Int.eq_nat_or_neg e with ⟨n, rfl | rfl⟩
  · rw [Field.zpow_natCast]; exact pow_pos n
  · rw [Field.zpow_neg, Field.zpow_natCast]; exact Field.IsOrdered.inv_pos_iff.mpr (pow_pos n)
theorem zpow_toNat {e f : Int} (h : f ≤ e) : (2 : K) ^ e = ((2 ^ (e - f).toNat : Nat) : K) * 2 ^ f := by
  rw [show e = ((e - f).toNat : Int) + f by omega, Field.zpow_add two_ne, Field.zpow_natCast, Semiring.natCast_pow]
  have : ((e - f).toNat + f - f).toNat = (e - f).toNat := by omega
  rw [this, ← Semiring.ofNat_eq_natCast 2]
theorem zpow_mono {e f : Int} (h : f ≤ e) : (2 : K) ^ f ≤ 2 ^ e := by
  rw [zpow_toNat h]
  have := OrderedRing.mul_le_mul_of_nonneg_right (OrderedRing.natCast_le_natCast_of_le (R := K) 1 (2 ^ (e - f).toNat) (Nat.two_pow_pos _)) (Std.le_of_lt (zpow_pos f))
  rw [Semiring.natCast_one] at this
  grind

/-- The value of an exact number. -/
def Exact.val (x : Exact) : K := (if x.neg then -1 else 1) * ((x.mag : K) * 2 ^ x.exp)
/-- The value of a pattern, as the chip's arithmetic reads it: a subnormal is 0. -/
def fval (x : F32) : K := (decodeM x).val

theorem Exact.mag_val (x : Exact) : Cplx.mag (x.val : K) = (x.mag : K) * 2 ^ x.exp := by
  have := OrderedRing.mul_nonneg (OrderedRing.natCast_nonneg (R := K) (a := x.mag)) (Std.le_of_lt (zpow_pos (K := K) x.exp))
  unfold val
  split
  · rw [show (-1 : K) * (x.mag * 2 ^ x.exp) = -(x.mag * 2 ^ x.exp) by grind, mag_neg]
    rcases mag_cases ((x.mag : K) * 2 ^ x.exp) with h | h <;> grind
  · rcases mag_cases (1 * ((x.mag : K) * 2 ^ x.exp)) with h | h <;> grind

/-- A number of `2 ^ L` to `2 ^ (L + 1)`. -/
theorem Exact.log_val (x : Exact) (h : x.mag ≠ 0) : (2 : K) ^ (x.exp + (Nat.log2 x.mag : Int)) ≤ Cplx.mag (x.val : K) ∧ Cplx.mag (x.val : K) < 2 ^ (x.exp + (Nat.log2 x.mag : Int) + 1) := by
  rw [x.mag_val, Field.zpow_add two_ne, Field.zpow_add two_ne, Field.zpow_add two_ne, Field.zpow_natCast, Field.zpow_one]
  have h1 := OrderedRing.natCast_le_natCast_of_le (R := K) _ _ (Nat.log2_self_le h)
  have h2 := OrderedRing.natCast_lt_natCast_of_lt (R := K) _ _ (Nat.lt_log2_self (n := x.mag))
  rw [Semiring.natCast_pow] at h1 h2
  rw [Semiring.pow_succ] at h2
  have p := zpow_pos (K := K) x.exp
  have a := OrderedRing.mul_le_mul_of_nonneg_right h1 (Std.le_of_lt p)
  have b := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right p).mpr h2
  have : ((2 : Nat) : K) = 2 := (Semiring.ofNat_eq_natCast 2).symm
  rw [this] at a b
  constructor <;> grind

/-- A natural number times `2 ^ e`, at a smaller exponent. -/
theorem scale (m : Nat) {e c : Int} (h : c ≤ e) : (m : K) * 2 ^ e = ((m * 2 ^ (e - c).toNat : Nat) : K) * 2 ^ c := by
  rw [zpow_toNat h, Semiring.natCast_mul]; grind

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem val_zero (n : Bool) : (fval (F32.mk n 0 0) : K) = 0 := by
  unfold fval Exact.val
  rw [decodeM_mk_zero, Semiring.natCast_zero]; grind

/-- **Rounding**, for a result that does not overflow. -/
theorem round_err (x : Exact) (h : mag (x.val : K) < 2 ^ (128 : Int)) :
    mag ((fval (roundEnc Cfg.manual x) : K) - x.val) ≤ 2 ^ (-23 : Int) * mag (x.val : K) + 2 ^ (-126 : Int) := by
  have hX := mag_nonneg (x.val : K)
  have p23 := zpow_pos (K := K) (-23)
  have p126 := zpow_pos (K := K) (-126)
  have hr := OrderedRing.mul_nonneg (Std.le_of_lt p23) hX
  by_cases hm : x.mag = 0
  · have e : roundEnc Cfg.manual x = F32.mk x.neg 0 0 := by simp [roundEnc, hm]
    have e2 : (x.val : K) = 0 := by unfold Exact.val; rw [hm, Semiring.natCast_zero]; grind
    rw [e, val_zero, e2]
    rw [show (0 : K) - 0 = 0 by grind, mag_zero]; grind
  obtain ⟨l1, l2⟩ := x.log_val (K := K) hm
  have hhi : ¬ x.exp + (Nat.log2 x.mag : Int) > 127 := fun g => by
    have := zpow_mono (K := K) (show (128 : Int) ≤ x.exp + (Nat.log2 x.mag : Int) by omega)
    grind
  by_cases hlo : x.exp + (Nat.log2 x.mag : Int) < -126
  · have e : roundEnc Cfg.manual x = F32.mk x.neg 0 0 := by simp [roundEnc, hm, hhi, hlo, Cfg.manual]
    have := zpow_mono (K := K) (show x.exp + (Nat.log2 x.mag : Int) + 1 ≤ -126 by omega)
    rw [e, val_zero, show (0 : K) - x.val = -x.val by grind, mag_neg]
    grind
  · have e := (decodeM_roundEnc_normal x hm hhi hlo).2
    obtain ⟨b1, b2⟩ := normal_bounds x.neg x.mag x.exp
    generalize hS : scaleTrunc x.mag (23 - (Nat.log2 x.mag : Int)) = S at e b1 b2
    unfold Exact.absLe at b1
    unfold Exact.absLtSucc at b2
    dsimp only at b1 b2
    generalize hf : x.exp + (Nat.log2 x.mag : Int) - 23 = f at e b1 b2
    have c1 : min f x.exp ≤ f := by omega
    have c2 : min f x.exp ≤ x.exp := by omega
    generalize min f x.exp = c at b1 b2 c1 c2
    have pc := zpow_pos (K := K) c
    have y1 := OrderedRing.mul_le_mul_of_nonneg_right (OrderedRing.natCast_le_natCast_of_le (R := K) _ _ b1) (Std.le_of_lt pc)
    have y2 := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right pc).mpr (OrderedRing.natCast_lt_natCast_of_lt (R := K) _ _ b2)
    rw [← scale _ c1, ← scale _ c2] at y1
    rw [← scale _ c1, ← scale _ c2, Semiring.natCast_add, Semiring.natCast_one] at y2
    have y2 : (x.mag : K) * 2 ^ x.exp < (S : K) * 2 ^ f + 2 ^ f := by grind
    have ulp : (2 : K) ^ f ≤ 2 ^ (-23 : Int) * mag (x.val : K) := by
      rw [← hf, Int.sub_eq_add_neg, Field.zpow_add two_ne]
      have := OrderedRing.mul_le_mul_of_nonneg_right l1 (Std.le_of_lt p23)
      grind
    have key : mag ((fval (roundEnc Cfg.manual x) : K) - x.val) ≤ 2 ^ f := by
      unfold fval
      rw [e]
      unfold Exact.val
      dsimp only
      generalize (S : K) * 2 ^ f = Y at *
      generalize (x.mag : K) * 2 ^ x.exp = X at *
      split
      · rcases mag_cases ((-1 : K) * Y - -1 * X) with g | g <;> grind
      · rcases mag_cases ((1 : K) * Y - 1 * X) with g | g <;> grind
    grind

/-! ## The chip's product, sum and change of sign -/

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem signs (a b : Bool) : ((if (a ^^ b) then -1 else 1 : K)) = (if a then -1 else 1) * (if b then -1 else 1) := by cases a <;> cases b <;> simp <;> grind

theorem mulExact_val (x y : Exact) : ((mulExact x y).val : K) = x.val * y.val := by
  unfold mulExact Exact.val
  dsimp only
  rw [signs, Semiring.natCast_mul, Field.zpow_add two_ne]
  grind

theorem alignedInt_val (x : Exact) {e : Int} (h : e ≤ x.exp) : ((x.alignedInt e : Int) : K) * 2 ^ e = x.val := by
  unfold Exact.alignedInt Exact.val
  dsimp only
  rw [scale _ h, Nat.shiftLeft_eq]
  split
  · rw [Ring.intCast_neg, Ring.intCast_natCast]; grind
  · rw [Ring.intCast_natCast]; grind

theorem addExact_val (x y : Exact) : ((addExact x y).val : K) = x.val + y.val := by
  have h1 := alignedInt_val (K := K) x (Int.min_le_left x.exp y.exp)
  have h2 := alignedInt_val (K := K) y (Int.min_le_right x.exp y.exp)
  unfold addExact
  dsimp only
  generalize x.alignedInt (min x.exp y.exp) = a at h1 ⊢
  generalize y.alignedInt (min x.exp y.exp) = b at h2 ⊢
  rw [← h1, ← h2, show (a : K) * 2 ^ min x.exp y.exp + (b : K) * 2 ^ min x.exp y.exp = ((a + b : Int) : K) * 2 ^ min x.exp y.exp by rw [Ring.intCast_add]; grind]
  generalize a + b = s
  split
  · rename_i h; rw [h, Ring.intCast_zero]; unfold Exact.val; rw [Semiring.natCast_zero]; grind
  · unfold Exact.val
    dsimp only
    by_cases hs : s < 0
    · rw [if_pos (decide_eq_true hs), ← Ring.intCast_natCast (s.natAbs), show ((s.natAbs : Nat) : Int) = -s by omega, Ring.intCast_neg]; grind
    · rw [if_neg (by simpa using hs), ← Ring.intCast_natCast (s.natAbs), show ((s.natAbs : Nat) : Int) = s by omega]; grind

/-- What a rounding does to a number of size `|q|`. -/
def Off (d q : K) : Prop := mag d ≤ 2 ^ (-23 : Int) * mag q + 2 ^ (-126 : Int)

theorem smul_err (a b : F32) (h : mag ((fval a : K) * fval b) < 2 ^ (128 : Int)) : Off ((fval (smul Cfg.manual a b) : K) - fval a * fval b) (fval a * fval b) := by
  rw [smul_eq_roundEnc]
  have e : ((mulExact (decodeM a) (decodeM b)).val : K) = fval a * fval b := mulExact_val _ _
  rw [← e] at h ⊢
  exact round_err _ h
theorem sadd_err (a b : F32) (h : mag ((fval a : K) + fval b) < 2 ^ (128 : Int)) : Off ((fval (sadd Cfg.manual a b) : K) - (fval a + fval b)) (fval a + fval b) := by
  rw [sadd_eq_roundEnc]
  have e : ((addExact (decodeM a) (decodeM b)).val : K) = fval a + fval b := addExact_val _ _
  rw [← e] at h ⊢
  exact round_err _ h

theorem xor_sign (a : F32) : (a ^^^ 0x80000000#32).toNat % 2 ^ 31 = a.toNat % 2 ^ 31 ∧ (a ^^^ 0x80000000#32).toNat / 2 ^ 31 = 1 - a.toNat / 2 ^ 31 := by
  have h := a.isLt
  rw [BitVec.toNat_xor, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
  constructor
  · rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
  · rw [Nat.xor_div_two_pow, Nat.div_self (by decide)]
    have : a.toNat / 2 ^ 31 = 0 ∨ a.toNat / 2 ^ 31 = 1 := by omega
    rcases this with h | h <;> rw [h] <;> rfl

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem neg_val (a : F32) : (fval (a ^^^ 0x80000000#32) : K) = -fval a := by
  obtain ⟨h1, h2⟩ := xor_sign a
  have h := a.isLt
  have h' := (a ^^^ 0x80000000#32).isLt
  have e : F32.expField (a ^^^ 0x80000000#32) = F32.expField a := by unfold F32.expField; omega
  have f : F32.fracField (a ^^^ 0x80000000#32) = F32.fracField a := by unfold F32.fracField; omega
  have n : F32.neg (a ^^^ 0x80000000#32) = !F32.neg a := by
    unfold F32.neg
    by_cases c : 2 ^ 31 ≤ a.toNat
    · rw [_root_.decide_eq_true c, _root_.decide_eq_false (by omega)]; rfl
    · rw [_root_.decide_eq_false c, _root_.decide_eq_true (by omega)]; rfl
  unfold fval decodeM Exact.val
  rw [e, f, n]
  cases F32.neg a <;> split <;> simp <;> grind
end Vspa.Arith
