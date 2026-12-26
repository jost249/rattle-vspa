/-
How far the chip's FFT is from the DFT: `fft_err`. The butterflies are those of `cmad`, two rounded products and two rounded sums for each part; the table's factors are near the powers of a root of
unity. Then every result is within `m * 2 ^ m * 5/2 * 2 ^ -23 * X` of the DFT, where `X` bounds the modulus of the samples and `2 ^ m` is the number of points.
-/
import VspaModel.Arith.Rounding
import VspaModel.Arith.Dft
namespace Vspa.Arith
open Lean.Grind Cplx Dft
universe u
variable {K : Type u} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]
attribute [local instance] Semiring.natCast Ring.intCast

/-- The value of a pair of patterns, real part first. -/
def cval (z : F32 × F32) : Cplx K := ⟨fval z.1, fval z.2⟩

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem e23 : (2 : K) ^ (-23 : Int) = 1 / 8388608 := by
  rw [show (-23 : Int) = -((23 : Nat) : Int) from rfl, Field.zpow_neg, Field.zpow_natCast]; grind
theorem small_n : (0 : K) < 2 ^ (-126 : Int) ∧ (2 : K) ^ (-126 : Int) ≤ 1 := by
  refine ⟨zpow_pos _, ?_⟩
  have := zpow_mono (K := K) (show (-126 : Int) ≤ 0 by decide)
  rw [Field.zpow_zero] at this; exact this

/-- One rounded multiply-add of two products for each part, as `cmad` does it: `u + (a b + c d)`. `G` bounds the exact products, `M` the number they are added to. -/
theorem cmad_err (u : F32 × F32) (a b c d a' b' c' d' : F32) {M G : K} {Q : Cplx K} (hu : In (cval u) M) (hQ : In Q G)
    (q1 : Q.re = fval a * fval b + fval c * fval d) (q2 : Q.im = fval a' * fval b' + fval c' * fval d')
    (g1 : mag ((fval a : K) * fval b) + mag ((fval c : K) * fval d) ≤ G) (g2 : mag ((fval a' : K) * fval b') + mag ((fval c' : K) * fval d') ≤ G)
    (hG : G ≤ 1025 / 1024 * M) (hM : M ≤ 2 ^ (100 : Int)) :
    In (cval (sadd Cfg.manual u.1 (sadd Cfg.manual (smul Cfg.manual a b) (smul Cfg.manual c d)), sadd Cfg.manual u.2 (sadd Cfg.manual (smul Cfg.manual a' b') (smul Cfg.manual c' d'))) - (cval u + Q))
      (9 / 2 * 2 ^ (-23 : Int) * M + 20 * 2 ^ (-126 : Int)) := by
  obtain ⟨n0, n1⟩ := small_n (K := K)
  have big : (16 : K) * 2 ^ (100 : Int) ≤ 2 ^ (128 : Int) := by
    have := zpow_mono (K := K) (show (104 : Int) ≤ 128 by decide)
    rw [show (104 : Int) = 100 + 1 + 1 + 1 + 1 by rfl, Field.zpow_add_one two_ne, Field.zpow_add_one two_ne, Field.zpow_add_one two_ne, Field.zpow_add_one two_ne] at this
    grind
  have one : (1 : K) ≤ 2 ^ (100 : Int) := by
    have := zpow_mono (K := K) (show (0 : Int) ≤ 100 by decide)
    rw [Field.zpow_zero] at this; exact this
  have m1 := mag_nonneg ((fval a : K) * fval b); have m2 := mag_nonneg ((fval c : K) * fval d)
  have m3 := mag_nonneg ((fval a' : K) * fval b'); have m4 := mag_nonneg ((fval c' : K) * fval d')
  have p1 := smul_err (K := K) a b (by grind)
  have p2 := smul_err (K := K) c d (by grind)
  have p3 := smul_err (K := K) a' b' (by grind)
  have p4 := smul_err (K := K) c' d' (by grind)
  unfold Off at p1 p2 p3 p4
  rw [e23] at *
  generalize smul Cfg.manual a b = A at *; generalize smul Cfg.manual c d = B at *; generalize smul Cfg.manual a' b' = A' at *; generalize smul Cfg.manual c' d' = B' at *
  generalize hn : (2 : K) ^ (-126 : Int) = n at *
  -- the products
  let D1 : Cplx K := ⟨(fval A + fval B) - Q.re, (fval A' + fval B') - Q.im⟩
  have h1 : In D1 (17 / 12 * (1 / 8388608 * G + 2 * n)) := by
    apply in_of_parts
    · show mag ((fval A + fval B) - Q.re) ≤ _
      have := mag_add ((fval A : K) - fval a * fval b) (fval B - fval c * fval d)
      rw [show (fval A : K) + fval B - Q.re = (fval A - fval a * fval b) + (fval B - fval c * fval d) by grind]
      grind
    · show mag ((fval A' + fval B') - Q.im) ≤ _
      have := mag_add ((fval A' : K) - fval a' * fval b') (fval B' - fval c' * fval d')
      rw [show (fval A' : K) + fval B' - Q.im = (fval A' - fval a' * fval b') + (fval B' - fval c' * fval d') by grind]
      grind
  have hP := hQ.add h1
  have r1 : (Q + D1).re = fval A + fval B := by show Q.re + ((fval A + fval B) - Q.re) = _; grind
  have r2 : (Q + D1).im = fval A' + fval B' := by show Q.im + ((fval A' + fval B') - Q.im) = _; grind
  have s1 := sadd_err (K := K) A B (by rw [← r1]; have := hP.re; grind)
  have s2 := sadd_err (K := K) A' B' (by rw [← r2]; have := hP.im; grind)
  unfold Off at s1 s2
  rw [e23, hn] at s1 s2
  generalize sadd Cfg.manual A B = S at *; generalize sadd Cfg.manual A' B' = S' at *
  -- the first sum
  have h2 := in_of_rel (d := (⟨fval S, fval S'⟩ : Cplx K) - (Q + D1)) (u := 1 / 8388608) (n := n) (by grind) (by grind) hP
    (by rw [sub_re, r1]; exact s1) (by rw [sub_im, r2]; exact s2)
  have hS := hP.add h2
  rw [show (Q + D1) + ((⟨fval S, fval S'⟩ : Cplx K) - (Q + D1)) = ⟨fval S, fval S'⟩ by grind] at hS
  -- the second
  have hT := hu.add hS
  have t1 := sadd_err (K := K) u.1 S (by have := hT.re; show mag ((cval u + ⟨fval S, fval S'⟩ : Cplx K).re) < _; grind)
  have t2 := sadd_err (K := K) u.2 S' (by have := hT.im; show mag ((cval u + ⟨fval S, fval S'⟩ : Cplx K).im) < _; grind)
  unfold Off at t1 t2
  rw [e23, hn] at t1 t2
  have h3 := in_of_rel (d := (cval (sadd Cfg.manual u.1 S, sadd Cfg.manual u.2 S') : Cplx K) - (cval u + ⟨fval S, fval S'⟩)) (u := 1 / 8388608) (n := n) (by grind) (by grind) hT t1 t2
  have h := (h1.add h2).add h3
  rw [show D1 + ((⟨fval S, fval S'⟩ : Cplx K) - (Q + D1)) + ((cval (sadd Cfg.manual u.1 S, sadd Cfg.manual u.2 S') : Cplx K) - (cval u + ⟨fval S, fval S'⟩)) =
    cval (sadd Cfg.manual u.1 S, sadd Cfg.manual u.2 S') - (cval u + Q) by grind] at h
  exact h.mono (by have := hQ.1; have := hu.1; grind)

/-- The chip's change of sign, product and sum. -/
def cneg (x : F32) : F32 := x ^^^ 0x80000000#32
def cup := Dft.up (sadd Cfg.manual) (smul Cfg.manual) cneg
def cdown := Dft.down (sadd Cfg.manual) (smul Cfg.manual) cneg

theorem parts_le {a b c d : K} {V W : Cplx K} {r s : K} (hV : In V r) (hW : In W s) (h : mag a = mag V.re ∧ mag b = mag W.re ∧ mag c = mag V.im ∧ mag d = mag W.im ∨
    mag a = mag V.im ∧ mag b = mag W.re ∧ mag c = mag V.re ∧ mag d = mag W.im) : mag (a * b) + mag (c * d) ≤ r * s := by
  have w : In (⟨mag W.re, mag W.im⟩ : Cplx K) s := ⟨hW.1, by have := hW.2; unfold sq at *; dsimp only; rw [mag_mul_self, mag_mul_self]; exact this⟩
  rw [mag_mul, mag_mul]
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> rw [h1, h2, h3, h4]
  · exact dot_le (z := ⟨mag V.re, mag V.im⟩) ⟨hV.1, by have := hV.2; unfold sq at *; dsimp only; rw [mag_mul_self, mag_mul_self]; exact this⟩ w
  · exact dot_le (z := ⟨mag V.im, mag V.re⟩) ⟨hV.1, by have := hV.2; unfold sq at *; dsimp only; rw [mag_mul_self, mag_mul_self]; grind⟩ w

/-- **One butterfly of the chip**: operands within `E` of the exact ones, which are at most `A`, and a factor within `t` of an exact one of modulus 1. -/
theorem bf_err {u v : F32 × F32} {w : (F32 × F32) × (F32 × F32)} {U V W : Cplx K} {A E t : K} (hw : w.1 = w.2) (hU : In U A) (hV : In V A) (hW : In W 1)
    (eu : In (cval u - U) E) (ev : In (cval v - V) E) (ew : In (cval w.1 - W) t) (ht : t ≤ 1 / 1024) (hM : A + E ≤ 2 ^ (100 : Int)) :
    let r := (2 + t + 9 / 2 * 2 ^ (-23 : Int)) * E + (t + 9 / 2 * 2 ^ (-23 : Int)) * A + 20 * 2 ^ (-126 : Int)
    In (cval (cup u w v) - (U + W * V)) r ∧ In (cval (cdown u w v) - (U - W * V)) r := by
  have bu : In (cval u) (A + E) := by have := hU.add eu; rwa [show U + (cval u - U) = cval u by grind] at this
  have bv : In (cval v) (A + E) := by have := hV.add ev; rwa [show V + (cval v - V) = cval v by grind] at this
  have bw : In (cval w.1) (1 + t) := by have := hW.add ew; rwa [show W + (cval w.1 - W) = cval w.1 by grind] at this
  have hG : (A + E) * (1 + t) ≤ 1025 / 1024 * (A + E) := by
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 1 + t ≤ 1025 / 1024 by grind) bu.1; grind
  -- the exact butterfly of the computed operands
  have move : In (cval w.1 * (cval v - V) + (cval w.1 - W) * V) ((1 + t) * E + t * A) := (bw.mul ev).add (ew.mul hV)
  have hQ := bv.mul bw
  have q := parts_le bv bw (.inl ⟨rfl, rfl, rfl, rfl⟩)
  have q' := parts_le bv bw (.inr ⟨rfl, rfl, rfl, rfl⟩)
  dsimp only
  constructor
  · have h := cmad_err u v.1 w.1.1 (cneg v.2) w.1.2 v.2 w.1.1 v.1 w.1.2 bu (Q := cval v * cval w.1) hQ
      (by rw [mul_re, show (fval (cneg v.2) : K) = _ from neg_val _]; show fval v.1 * fval w.1.1 - fval v.2 * fval w.1.2 = _; grind)
      (by rw [mul_im]; show fval v.1 * fval w.1.2 + fval v.2 * fval w.1.1 = _; grind)
      (by rw [show (fval (cneg v.2) : K) = _ from neg_val _]; exact parts_le bv bw (.inl ⟨rfl, rfl, mag_neg _, rfl⟩)) q' hG hM
    have := h.add (eu.add move)
    have e : (cval (cup u w v) : Cplx K) = cval (sadd Cfg.manual u.1 (sadd Cfg.manual (smul Cfg.manual v.1 w.1.1) (smul Cfg.manual (cneg v.2) w.1.2)),
      sadd Cfg.manual u.2 (sadd Cfg.manual (smul Cfg.manual v.2 w.1.1) (smul Cfg.manual v.1 w.1.2))) := by unfold cup Dft.up; rw [← hw]
    rw [e]
    rw [show ∀ z : Cplx K, z - (cval u + cval v * cval w.1) + (cval u - U + (cval w.1 * (cval v - V) + (cval w.1 - W) * V)) = z - (U + W * V) by intro z; grind] at this
    exact this.mono (by grind)
  · have h := cmad_err u (cneg v.1) w.1.1 v.2 w.1.2 (cneg v.2) w.1.1 (cneg v.1) w.1.2 bu (Q := -(cval v * cval w.1)) hQ.neg
      (by rw [neg_re, mul_re, show (fval (cneg v.1) : K) = _ from neg_val _]; show -(fval v.1 * fval w.1.1 - fval v.2 * fval w.1.2) = _; grind)
      (by rw [neg_im, mul_im, show (fval (cneg v.1) : K) = _ from neg_val _, show (fval (cneg v.2) : K) = _ from neg_val _]; show -(fval v.1 * fval w.1.2 + fval v.2 * fval w.1.1) = _; grind)
      (by rw [show (fval (cneg v.1) : K) = _ from neg_val _]; exact parts_le bv bw (.inl ⟨mag_neg _, rfl, rfl, rfl⟩))
      (by rw [show (fval (cneg v.1) : K) = _ from neg_val _, show (fval (cneg v.2) : K) = _ from neg_val _]; exact parts_le bv bw (.inr ⟨mag_neg _, rfl, mag_neg _, rfl⟩)) hG hM
    have := h.add (eu.sub move)
    have e : (cval (cdown u w v) : Cplx K) = cval (sadd Cfg.manual u.1 (sadd Cfg.manual (smul Cfg.manual (cneg v.1) w.1.1) (smul Cfg.manual v.2 w.1.2)),
      sadd Cfg.manual u.2 (sadd Cfg.manual (smul Cfg.manual (cneg v.2) w.1.1) (smul Cfg.manual (cneg v.1) w.1.2))) := by unfold cdown Dft.down; rw [← hw]
    rw [e]
    rw [show ∀ z : Cplx K, z - (cval u + -(cval v * cval w.1)) + (cval u - U - (cval w.1 * (cval v - V) + (cval w.1 - W) * V)) = z - (U - W * V) by intro z; grind] at this
    exact this.mono (by grind)

/-- How near the table's factors have to be: `3/8` of `2 ^ -23`. The nearest numbers in single precision are. -/
def near : K := 3 / 8 * 2 ^ (-23 : Int)

/-- After `s` stages: the exact network's numbers, and how far the chip's are. -/
theorem net_err {m : Nat} (hm : m ≤ 64) {X : K} (hX : (2 : K) ^ (-90 : Int) ≤ X) (hX' : 2 ^ m * X ≤ (2 : K) ^ (90 : Int)) (w : Nat → Nat → (F32 × F32) × (F32 × F32)) (W : Nat → Nat → Cplx K)
    (hw : ∀ s p, s < m → p < 2 ^ (m - 1) → (w s p).1 = (w s p).2 ∧ In (W s p) 1 ∧ In (cval (w s p).1 - W s p) near) (x : Nat → F32 × F32) (hx : ∀ j, j < 2 ^ m → In (cval (x j) : Cplx K) X) :
    ∀ s, s ≤ m → ∀ k, k < 2 ^ m → In (net (fun u w v => u + w * v) (fun u w v => u - w * v) W m (fun j => (cval (x j) : Cplx K)) s k) (2 ^ s * X) ∧
      In (cval (net cup cdown w m x s k) - net (fun u w v => u + w * v) (fun u w v => u - w * v) W m (fun j => (cval (x j) : Cplx K)) s k) ((s : K) * (2 ^ s * X) * (5 / 2 * 2 ^ (-23 : Int)))
  | 0, _, k, hk => by
    have h := hx k hk
    refine ⟨h.mono (by rw [Semiring.pow_zero]; grind), ?_⟩
    show In (cval (x k) - cval (x k)) _
    rw [show (cval (x k) : Cplx K) - cval (x k) = 0 by grind, Semiring.natCast_zero]
    refine ⟨by grind, ?_⟩
    unfold sq; rw [zero_re, zero_im]; grind
  | s + 1, hs, k, hk => by
    obtain ⟨hp, h2⟩ := place_lt (show s < m by omega) hk
    obtain ⟨u1, u2⟩ := net_err hm hX hX' w W hw x hx s (by omega) (2 ^ s * (k / 2 ^ s / 2) + k % 2 ^ s) (by omega)
    obtain ⟨v1, v2⟩ := net_err hm hX hX' w W hw x hx s (by omega) (2 ^ s * (k / 2 ^ s / 2) + k % 2 ^ s + 2 ^ (m - 1)) (by omega)
    obtain ⟨w1, w2, w3⟩ := hw s _ (by omega) hp
    obtain ⟨n0, n1⟩ := small_n (K := K)
    have X0 : 0 < X := by have := zpow_pos (K := K) (-90); grind
    have hA : X ≤ 2 ^ s * X := by
      have := OrderedRing.mul_le_mul_of_nonneg_right (OrderedRing.natCast_le_natCast_of_le (R := K) 1 (2 ^ s) (Nat.two_pow_pos s)) (Std.le_of_lt X0)
      rw [Semiring.natCast_one, Semiring.natCast_pow, ← Semiring.ofNat_eq_natCast 2] at this; grind
    have hA' : 2 ^ s * X ≤ (2 : K) ^ (90 : Int) := by
      have := OrderedRing.mul_le_mul_of_nonneg_right (OrderedRing.natCast_le_natCast_of_le (R := K) (2 ^ s) (2 ^ m) (Nat.pow_le_pow_right (by decide) (by omega))) (Std.le_of_lt X0)
      rw [Semiring.natCast_pow, Semiring.natCast_pow, ← Semiring.ofNat_eq_natCast 2] at this; grind
    have big : (2 : K) * 2 ^ (90 : Int) ≤ 2 ^ (100 : Int) := by
      have := zpow_mono (K := K) (show (91 : Int) ≤ 100 by decide)
      rw [show (91 : Int) = 90 + 1 by rfl, Field.zpow_add_one two_ne] at this; grind
    -- what the chip writes as 0 is far below the rounding errors
    have tiny : (2 : K) ^ (-126 : Int) * 68719476736 ≤ X := by
      have : (2 : K) ^ (-90 : Int) = 2 ^ (-126 : Int) * 2 ^ 36 := by
        rw [show (-90 : Int) = -126 + ((36 : Nat) : Int) by rfl, Field.zpow_add two_ne, Field.zpow_natCast]
      grind
    have hT : (s : K) * (2 ^ s * X) ≤ 64 * (2 ^ s * X) := by
      have := OrderedRing.mul_le_mul_of_nonneg_right (OrderedRing.natCast_le_natCast_of_le (R := K) s 64 (by omega)) (show 0 ≤ 2 ^ s * X by grind)
      rw [← Semiring.ofNat_eq_natCast 64] at this; exact this
    have hT0 : 0 ≤ (s : K) * (2 ^ s * X) := OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (by grind)
    have e1 : (2 : K) ^ (s + 1) * X = 2 * (2 ^ s * X) := by rw [Semiring.pow_succ]; grind
    have e2 : ((s + 1 : Nat) : K) * (2 * (2 ^ s * X)) = 2 * ((s : K) * (2 ^ s * X)) + 2 * (2 ^ s * X) := by rw [Semiring.natCast_add, Semiring.natCast_one]; grind
    unfold near at w3
    rw [e23] at u2 v2 w3 ⊢
    rw [e1, e2]
    generalize (s : K) * (2 ^ s * X) = T at *
    generalize (2 : K) ^ s * X = A at *
    have b := bf_err w1 u1 v1 w2 u2 v2 w3 (by grind) (by grind)
    rw [e23] at b
    generalize (2 : K) ^ (-126 : Int) = n at *
    have wv := w2.mul v1
    unfold net
    dsimp only
    split
    · exact ⟨(u1.add wv).mono (by grind), b.1.mono (by grind)⟩
    · exact ⟨(u1.sub wv).mono (by grind), b.2.mono (by grind)⟩

theorem pow_one_le {a : K} (h0 : 0 ≤ a) : ∀ n : Nat, 0 < n → a ^ n = 1 → a = 1 := by
  have lt : ∀ n : Nat, 0 < n → a < 1 → a ^ n < 1 ∧ 0 ≤ a ^ n := by
    intro n hn h
    induction n with
    | zero => omega
    | succ n ih =>
      rw [Semiring.pow_succ]
      by_cases h' : n = 0
      · subst h'; rw [Semiring.pow_zero]; grind
      · obtain ⟨i1, i2⟩ := ih (by omega)
        exact ⟨by have := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt i1) h0; grind, OrderedRing.mul_nonneg i2 h0⟩
  have gt : ∀ n : Nat, 0 < n → 1 < a → 1 < a ^ n := by
    intro n hn h
    induction n with
    | zero => omega
    | succ n ih =>
      rw [Semiring.pow_succ]
      by_cases h' : n = 0
      · subst h'; rw [Semiring.pow_zero]; grind
      · have := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt (ih (by omega))) h0; grind
  intro n hn h
  apply Classical.byContradiction; intro hne
  rcases Std.lt_trichotomy a 1 with h1 | h1 | h1
  · have := (lt n hn h1).1; grind
  · exact hne h1
  · have := gt n hn h1; grind

/-- A root of unity has modulus 1, and so have its powers. -/
theorem root_in {m : Nat} {ω : Cplx K} (hω : ω ^ 2 ^ (m - 1) = -1) (n : Nat) : In (ω ^ n) 1 := by
  have h : ω.sq = 1 := by
    refine pow_one_le (sq_nonneg ω) (2 ^ (m - 1)) (Nat.two_pow_pos _) ?_
    rw [← sq_pow, hω]; unfold sq; rw [neg_re, neg_im, one_re, one_im]; grind
  refine ⟨by grind, ?_⟩
  rw [sq_pow, h, Dft.one_pow]; grind

/-- **The chip's FFT is a DFT with this error.** `ω` is a root of unity, `X` bounds the modulus of the samples, and the table's factors are within `near` of the powers of `ω`. -/
theorem fft_err {m : Nat} (hm : m ≤ 64) {X : K} (hX : (2 : K) ^ (-90 : Int) ≤ X) (hX' : 2 ^ m * X ≤ (2 : K) ^ (90 : Int)) {ω : Cplx K} (hω : ω ^ 2 ^ (m - 1) = -1) (w : Nat → Nat → (F32 × F32) × (F32 × F32))
    (hw : ∀ s p, s < m → p < 2 ^ (m - 1) → (w s p).1 = (w s p).2 ∧ In (cval (w s p).1 - twiddle m ω s p) near) (x : Nat → F32 × F32) (hx : ∀ j, j < 2 ^ m → In (cval (x j) : Cplx K) X)
    {k : Nat} (hk : k < 2 ^ m) :
    In (cval (net cup cdown w m x m k) - dft (2 ^ m) ω (fun j => cval (x j)) k) ((m : K) * (2 ^ m * X) * (5 / 2 * 2 ^ (-23 : Int))) := by
  rw [← net_dft m ω hω _ hk]
  exact (net_err hm hX hX' w (twiddle m ω) (fun s p hs hp => ⟨(hw s p hs hp).1, root_in hω _, (hw s p hs hp).2⟩) x hx m (Nat.le_refl _) k hk).2
end Vspa.Arith
