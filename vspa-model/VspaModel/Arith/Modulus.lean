/-
Complex numbers over an ordered field, and bounds of their modulus without square roots: `In z r` says `|z| ≤ r`. The field is any one, so the real numbers are a case.
-/
import VspaModel.Arith.Dft
namespace Vspa.Arith
open Lean.Grind
universe u

/-- A complex number over `K`. -/
structure Cplx (K : Type u) where
  re : K
  im : K

namespace Cplx
variable {K : Type u}
theorem ext' {a b : Cplx K} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by cases a; cases b; simp_all

section
variable [CommRing K]
attribute [local instance] Semiring.natCast Ring.intCast
instance : Add (Cplx K) := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Sub (Cplx K) := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Neg (Cplx K) := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Mul (Cplx K) := ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : NatCast (Cplx K) := ⟨fun n => ⟨(n : K), 0⟩⟩
instance : IntCast (Cplx K) := ⟨fun n => ⟨(n : K), 0⟩⟩
instance (n : Nat) : OfNat (Cplx K) n := ⟨⟨(OfNat.ofNat n : K), 0⟩⟩
instance : SMul Nat (Cplx K) := ⟨fun n a => ⟨(n : K) * a.re, (n : K) * a.im⟩⟩
instance : SMul Int (Cplx K) := ⟨fun n a => ⟨(n : K) * a.re, (n : K) * a.im⟩⟩
def npow (a : Cplx K) : Nat → Cplx K
  | 0 => 1
  | n + 1 => npow a n * a
instance : HPow (Cplx K) Nat (Cplx K) := ⟨npow⟩

@[simp] theorem add_re (a b : Cplx K) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : Cplx K) : (a + b).im = a.im + b.im := rfl
@[simp] theorem sub_re (a b : Cplx K) : (a - b).re = a.re - b.re := rfl
@[simp] theorem sub_im (a b : Cplx K) : (a - b).im = a.im - b.im := rfl
@[simp] theorem neg_re (a : Cplx K) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : Cplx K) : (-a).im = -a.im := rfl
@[simp] theorem mul_re (a b : Cplx K) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem mul_im (a b : Cplx K) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] theorem ofNat_re (n : Nat) : (OfNat.ofNat n : Cplx K).re = OfNat.ofNat n := rfl
@[simp] theorem ofNat_im (n : Nat) : (OfNat.ofNat n : Cplx K).im = 0 := rfl
@[simp] theorem zero_re : (0 : Cplx K).re = 0 := rfl
@[simp] theorem zero_im : (0 : Cplx K).im = 0 := rfl
@[simp] theorem one_re : (1 : Cplx K).re = 1 := rfl
@[simp] theorem one_im : (1 : Cplx K).im = 0 := rfl
@[simp] theorem nat_re (n : Nat) : (n : Cplx K).re = (n : K) := rfl
@[simp] theorem nat_im (n : Nat) : (n : Cplx K).im = 0 := rfl
@[simp] theorem int_re (n : Int) : (n : Cplx K).re = (n : K) := rfl
@[simp] theorem int_im (n : Int) : (n : Cplx K).im = 0 := rfl
@[simp] theorem nsmul_re (n : Nat) (a : Cplx K) : (n • a).re = (n : K) * a.re := rfl
@[simp] theorem nsmul_im (n : Nat) (a : Cplx K) : (n • a).im = (n : K) * a.im := rfl
@[simp] theorem zsmul_re (n : Int) (a : Cplx K) : (n • a).re = (n : K) * a.re := rfl
@[simp] theorem zsmul_im (n : Int) (a : Cplx K) : (n • a).im = (n : K) * a.im := rfl

instance : CommRing (Cplx K) where
  add_zero a := ext' (by simp; grind) (by simp; grind)
  add_comm a b := ext' (by simp; grind) (by simp; grind)
  add_assoc a b c := ext' (by simp; grind) (by simp; grind)
  mul_assoc a b c := ext' (by simp; grind) (by simp; grind)
  mul_one a := ext' (by simp; grind) (by simp; grind)
  one_mul a := ext' (by simp; grind) (by simp; grind)
  left_distrib a b c := ext' (by simp; grind) (by simp; grind)
  right_distrib a b c := ext' (by simp; grind) (by simp; grind)
  zero_mul a := ext' (by simp; grind) (by simp; grind)
  mul_zero a := ext' (by simp; grind) (by simp; grind)
  pow_zero a := rfl
  pow_succ a n := rfl
  ofNat_succ n := ext' (by simp only [ofNat_re, add_re]; exact Semiring.ofNat_succ n) (by simp; grind)
  ofNat_eq_natCast n := ext' (by simp only [ofNat_re, nat_re]; exact Semiring.ofNat_eq_natCast n) rfl
  nsmul_eq_natCast_mul n a := ext' (by simp; grind) (by simp; grind)
  neg_add_cancel a := ext' (by simp; grind) (by simp; grind)
  sub_eq_add_neg a b := ext' (by simp; grind) (by simp; grind)
  neg_zsmul n a := ext' (by simp [Ring.intCast_neg]; grind) (by simp [Ring.intCast_neg]; grind)
  zsmul_natCast_eq_nsmul n a := ext' (by simp [Ring.intCast_natCast]) (by simp [Ring.intCast_natCast])
  intCast_ofNat n := ext' (by simp only [int_re, ofNat_re]; exact Ring.intCast_ofNat n) rfl
  intCast_neg n := ext' (by simp [Ring.intCast_neg]) (by simp; grind)
  mul_comm a b := ext' (by simp; grind) (by simp; grind)
end

section
variable [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

/-- The square of the modulus. -/
def sq (z : Cplx K) : K := z.re * z.re + z.im * z.im
/-- `|z| ≤ r`. -/
def In (z : Cplx K) (r : K) : Prop := 0 ≤ r ∧ z.sq ≤ r * r

theorem mul_self_nonneg (a : K) : 0 ≤ a * a := by have := OrderedRing.sq_nonneg (a := a); grind
theorem le_of_sq {a b : K} (h : 0 ≤ b) (h2 : a * a ≤ b * b) : a ≤ b := by
  apply Classical.byContradiction; intro h3
  have : 0 < (a - b) * (a + b) := OrderedRing.mul_pos (by grind) (by grind)
  grind
theorem mul_le {a b c d : K} (ha : 0 ≤ a) (hd : 0 ≤ d) (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  have := OrderedRing.mul_le_mul_of_nonneg_left h2 ha
  have := OrderedRing.mul_le_mul_of_nonneg_right h1 hd
  grind
theorem sq_mono {a b : K} (h : 0 ≤ a) (h1 : a ≤ b) : a * a ≤ b * b := mul_le h (by grind) h1 h1

theorem sq_nonneg (z : Cplx K) : 0 ≤ z.sq := by
  have := mul_self_nonneg z.re; have := mul_self_nonneg z.im; unfold sq; grind
omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem sq_mul (z w : Cplx K) : (z * w).sq = z.sq * w.sq := by simp only [sq, mul_re, mul_im]; grind
omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem sq_pow (z : Cplx K) : ∀ n : Nat, (z ^ n).sq = z.sq ^ n
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero]; simp only [sq, one_re, one_im]; grind
  | n + 1 => by rw [Semiring.pow_succ, Semiring.pow_succ, sq_mul, sq_pow z n]

theorem In.mono {z : Cplx K} {r s : K} (h : In z r) (hs : r ≤ s) : In z s :=
  ⟨by have := h.1; grind, by have := h.2; have := sq_mono h.1 hs; grind⟩

/-- Cauchy and Schwarz. -/
theorem dot_le {z w : Cplx K} {r s : K} (hz : In z r) (hw : In w s) : z.re * w.re + z.im * w.im ≤ r * s := by
  have hp := OrderedRing.mul_nonneg hz.1 hw.1
  refine le_of_sq hp ?_
  have h1 := mul_le (sq_nonneg z) (OrderedRing.mul_nonneg hw.1 hw.1) hz.2 hw.2
  have h2 := mul_self_nonneg (z.re * w.im - z.im * w.re)
  unfold sq at h1
  grind

theorem In.add {z w : Cplx K} {r s : K} (hz : In z r) (hw : In w s) : In (z + w) (r + s) := by
  refine ⟨by have := hz.1; have := hw.1; grind, ?_⟩
  have h1 := dot_le hz hw
  have := hz.2; have := hw.2
  unfold sq at *
  simp only [add_re, add_im]
  grind

theorem In.neg {z : Cplx K} {r : K} (hz : In z r) : In (-z) r := ⟨hz.1, by have := hz.2; unfold sq at *; simp only [neg_re, neg_im]; grind⟩
theorem In.sub {z w : Cplx K} {r s : K} (hz : In z r) (hw : In w s) : In (z - w) (r + s) := by
  rw [Ring.sub_eq_add_neg]; exact hz.add hw.neg
theorem In.mul {z w : Cplx K} {r s : K} (hz : In z r) (hw : In w s) : In (z * w) (r * s) := by
  refine ⟨OrderedRing.mul_nonneg hz.1 hw.1, ?_⟩
  rw [sq_mul]
  have := mul_le (sq_nonneg z) (OrderedRing.mul_nonneg hw.1 hw.1) hz.2 hw.2
  grind

open Classical in
/-- The absolute value. -/
noncomputable def mag (a : K) : K := if 0 ≤ a then a else -a
omit [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem mag_cases (a : K) : (0 ≤ a ∧ mag a = a) ∨ (¬ 0 ≤ a ∧ mag a = -a) := by unfold mag; split <;> simp_all
theorem mag_zero : mag (0 : K) = 0 := by rcases mag_cases (0 : K) with h | h <;> grind
theorem mag_nonneg (a : K) : 0 ≤ mag a := by rcases mag_cases a with h | h <;> grind
theorem mag_mul_self (a : K) : mag a * mag a = a * a := by rcases mag_cases a with h | h <;> grind
theorem mag_mul (a b : K) : mag (a * b) = mag a * mag b := by
  rcases mag_cases a with h | h <;> rcases mag_cases b with h' | h' <;> rcases mag_cases (a * b) with h'' | h'' <;> rw [h.2, h'.2, h''.2]
  · have := OrderedRing.mul_nonneg h.1 h'.1; grind
  · have := OrderedRing.mul_nonneg h.1 (show 0 ≤ -b by grind)
    have : a * b = 0 := by grind
    grind
  · grind
  · have := OrderedRing.mul_nonneg h'.1 (show 0 ≤ -a by grind)
    have : a * b = 0 := by grind
    grind
  · grind
  · grind
  · have := OrderedRing.mul_nonneg (show 0 ≤ -b by grind) (show 0 ≤ -a by grind); grind
theorem mag_add (a b : K) : mag (a + b) ≤ mag a + mag b := by
  rcases mag_cases a with h | h <;> rcases mag_cases b with h' | h' <;> rcases mag_cases (a + b) with h'' | h'' <;> grind
theorem mag_neg (a : K) : mag (-a) = mag a := by rcases mag_cases a with h | h <;> rcases mag_cases (-a) with h' | h' <;> grind

theorem In.re {z : Cplx K} {r : K} (h : In z r) : mag z.re ≤ r := by
  refine le_of_sq h.1 ?_
  have := h.2; have := mul_self_nonneg z.im; rw [mag_mul_self]; unfold sq at *; grind
theorem In.im {z : Cplx K} {r : K} (h : In z r) : mag z.im ≤ r := by
  refine le_of_sq h.1 ?_
  have := h.2; have := mul_self_nonneg z.re; rw [mag_mul_self]; unfold sq at *; grind

/-- From the parts to the modulus: 17/12 is a little more than the square root of 2. -/
theorem in_of_parts {z : Cplx K} {r : K} (h1 : mag z.re ≤ r) (h2 : mag z.im ≤ r) : In z (17 / 12 * r) := by
  have h0 := mag_nonneg z.re
  refine ⟨by grind, ?_⟩
  have a := sq_mono h0 h1
  have b := sq_mono (mag_nonneg z.im) h2
  rw [mag_mul_self] at a b
  have := mul_self_nonneg r
  unfold sq
  grind

/-- Errors that are relative to a number's parts are relative to its modulus. -/
theorem in_of_rel {d q : Cplx K} {r u n : K} (hu : 0 ≤ u) (hn : 0 ≤ n) (hq : In q r) (h1 : mag d.re ≤ u * mag q.re + n) (h2 : mag d.im ≤ u * mag q.im + n) : In d (u * r + 17 / 12 * n) := by
  -- the vector of the bounds
  have a : In (⟨u * mag q.re, u * mag q.im⟩ : Cplx K) (u * r) := by
    refine ⟨OrderedRing.mul_nonneg hu hq.1, ?_⟩
    have := OrderedRing.mul_le_mul_of_nonneg_left hq.2 (mul_self_nonneg u)
    unfold sq at *
    rw [← mag_mul_self q.re, ← mag_mul_self q.im] at this
    dsimp only
    grind
  have b : In (⟨n, n⟩ : Cplx K) (17 / 12 * n) := in_of_parts (by rcases mag_cases n with h | h <;> grind) (by rcases mag_cases n with h | h <;> grind)
  have c := a.add b
  refine ⟨c.1, ?_⟩
  have := c.2
  have x := sq_mono (mag_nonneg d.re) h1
  have y := sq_mono (mag_nonneg d.im) h2
  rw [mag_mul_self] at x y
  unfold sq at *
  simp only [add_re, add_im] at this
  grind
end
end Cplx
end Vspa.Arith
