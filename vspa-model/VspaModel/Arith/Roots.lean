/-
The powers of the 256th root of unity, to 60 bits and more, without real numbers: the root is what comes out of -1 by halving the angle seven times (`Principal`), and `near_pow` says how far
the integers of `approx` are from its powers. So whether a table's words are near enough to the powers is a comparison of integers, which Lean's kernel runs.
-/
import VspaModel.Arith.DftError
namespace Vspa.Arith
open Lean.Grind Cplx Dft
universe u

namespace Cplx
variable {K : Type u} [Field K]
attribute [local instance] Semiring.natCast Ring.intCast
/-- The complex conjugate. -/
def conj (z : Cplx K) : Cplx K := ⟨z.re, -z.im⟩
theorem conj_mul (z w : Cplx K) : conj (z * w) = conj z * conj w := ext' (by simp [conj]; grind) (by simp [conj]; grind)
theorem conj_pow (z : Cplx K) : ∀ n : Nat, conj (z ^ n) = conj z ^ n
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero]; exact ext' rfl (by simp [conj]; grind)
  | n + 1 => by rw [Semiring.pow_succ, Semiring.pow_succ, conj_mul, conj_pow z n]
theorem conj_sub (z w : Cplx K) : conj (z - w) = conj z - conj w := ext' rfl (by simp [conj]; grind)
theorem conj_sq (z : Cplx K) : (conj z).sq = z.sq := by unfold sq conj; dsimp only; grind
end Cplx

variable {K : Type u} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]
attribute [local instance] Semiring.natCast Ring.intCast

/-- `ω` is `exp (-2 π i / 2 ^ m)`: its power `2 ^ (m - 1)` is -1, and the roots on the way there, `ω`, `ω ^ 2`, `ω ^ 4` up to `-i`, are all in the quarter `0 ≤ re`, `im ≤ 0`. -/
def Principal (m : Nat) (ω : Cplx K) : Prop := ω ^ 2 ^ (m - 1) = -1 ∧ ∀ j, j + 1 < m → 0 ≤ (ω ^ 2 ^ j).re ∧ (ω ^ 2 ^ j).im ≤ 0

/-- There is one wherever square roots are, so also in the real numbers. -/
theorem principal_exists (root : ∀ a : K, 0 ≤ a → ∃ b, 0 ≤ b ∧ b * b = a) : ∀ m, 1 ≤ m → ∃ ω : Cplx K, Principal m ω := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h0 : m = 0
    · subst h0; exact ⟨-1, by rw [show 2 ^ (0 + 1 - 1) = 1 from rfl, Semiring.pow_one], fun j hj => by omega⟩
    obtain ⟨ω, h1, h2⟩ := ih (by omega)
    have s1 : ω.sq = 1 := by have := (root_in h1 1); rw [Semiring.pow_one] at this; have h := sq_pow ω (2 ^ (m - 1)); rw [h1] at h; exact pow_one_le (sq_nonneg ω) _ (Nat.two_pow_pos (m - 1)) (by rw [← h]; unfold sq; rw [neg_re, neg_im, one_re, one_im]; grind)
    have r1 : mag ω.re ≤ 1 := by have := (root_in h1 1); rw [Semiring.pow_one] at this; exact this.re
    obtain ⟨a, a0, ha⟩ := root ((1 + ω.re) / 2) (by rcases mag_cases ω.re with h | h <;> grind)
    obtain ⟨b, b0, hb⟩ := root ((1 - ω.re) / 2) (by rcases mag_cases ω.re with h | h <;> grind)
    have im0 : ω.im ≤ 0 := by
      by_cases h : m = 1
      · subst h; rw [show 2 ^ (1 - 1) = 1 from rfl, Semiring.pow_one] at h1; rw [h1, neg_im, one_im]; grind
      · have := (h2 0 (by omega)).2; rwa [Nat.pow_zero, Semiring.pow_one] at this
    have hab : 2 * (a * b) = -ω.im := by
      unfold sq at s1
      have e : (2 * (a * b)) * (2 * (a * b)) = (-ω.im) * (-ω.im) := by
        rw [show (2 * (a * b)) * (2 * (a * b)) = 4 * (a * a) * (b * b) by grind, ha, hb]; grind
      have := OrderedRing.mul_nonneg a0 b0
      exact Std.le_antisymm (le_of_sq (by grind) (by grind)) (le_of_sq (by grind) (by grind))
    have sqr : (⟨a, -b⟩ : Cplx K) ^ 2 = ω := by
      rw [show (2 : Nat) = 1 + 1 from rfl, Semiring.pow_succ, Semiring.pow_one]
      exact ext' (by rw [mul_re]; dsimp only; grind) (by rw [mul_im]; dsimp only; grind)
    have up : ∀ j, (⟨a, -b⟩ : Cplx K) ^ 2 ^ (j + 1) = ω ^ 2 ^ j := fun j => by rw [two_pow, pow_mul, sqr]
    refine ⟨⟨a, -b⟩, ?_, fun j hj => ?_⟩
    · rw [show m + 1 - 1 = m - 1 + 1 by omega, up]; exact h1
    · match j with
      | 0 => rw [Nat.pow_zero, Semiring.pow_one]; exact ⟨a0, by dsimp only; grind⟩
      | j + 1 => rw [up]; exact h2 j (by omega)

/-! ## Integers, 80 bits behind the point -/

theorem int_nonneg {a : Int} (h : 0 ≤ a) : (0 : K) ≤ (a : K) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  rw [Ring.intCast_natCast]; exact OrderedRing.natCast_nonneg
theorem int_le {a b : Int} (h : a ≤ b) : (a : K) ≤ (b : K) := by
  have := int_nonneg (K := K) (show 0 ≤ b - a by omega)
  rw [Ring.intCast_sub] at this; grind

/-- The unit. -/
def ulp : K := 2 ^ (-80 : Int)
def emb (z : Int × Int) : Cplx K := ⟨(z.1 : K) * ulp, (z.2 : K) * ulp⟩
theorem ulp_pos : (0 : K) < ulp := zpow_pos _
theorem ulp_one : ((2 ^ 80 : Int) : K) * ulp = 1 := by
  have : (1 : K) = 2 ^ (80 : Nat) * 2 ^ (-80 : Int) := by
    rw [← Field.zpow_natCast, ← Field.zpow_add two_ne]; exact (Field.zpow_zero _).symm
  unfold ulp; rw [Ring.intCast_pow, Ring.intCast_ofNat]; exact this.symm

/-- `|z| ≤ r`, for integers. -/
def small (z : Int × Int) (r : Nat) : Bool := decide (z.1 * z.1 + z.2 * z.2 ≤ (r * r : Nat))
theorem small_in {z : Int × Int} {r : Nat} (h : small z r = true) : In (emb z : Cplx K) ((r : K) * ulp) := by
  have h := int_le (K := K) (of_decide_eq_true h)
  have p := ulp_pos (K := K)
  refine ⟨OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (Std.le_of_lt p), ?_⟩
  rw [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_mul, Ring.intCast_natCast, Semiring.natCast_mul] at h
  have := OrderedRing.mul_le_mul_of_nonneg_right h (OrderedRing.mul_nonneg (Std.le_of_lt p) (Std.le_of_lt p))
  unfold sq emb
  dsimp only
  grind

/-- A product, rounded down. -/
def mulI (a b : Int × Int) : Int × Int := ((a.1 * b.1 - a.2 * b.2) / 2 ^ 80, (a.1 * b.2 + a.2 * b.1) / 2 ^ 80)
theorem div_err (a : Int) : mag (((a : K) * ulp) * ulp - ((a / 2 ^ 80 : Int) : K) * ulp) ≤ ulp := by
  have e : ((a / 2 ^ 80 : Int) : K) * ulp = (((a / 2 ^ 80 * 2 ^ 80 : Int) : K) * ulp) * ulp := by
    rw [Ring.intCast_mul]; have := ulp_one (K := K); grind
  have p := ulp_pos (K := K)
  have h1 := int_le (K := K) (show a / 2 ^ 80 * 2 ^ 80 ≤ a by omega)
  have h2 := int_le (K := K) (show a ≤ a / 2 ^ 80 * 2 ^ 80 + 2 ^ 80 by omega)
  rw [Ring.intCast_add] at h2
  have pp := Std.le_of_lt (OrderedRing.mul_pos p p)
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right h1 pp
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right h2 pp
  have one := ulp_one (K := K)
  rw [e]
  generalize ((a / 2 ^ 80 * 2 ^ 80 : Int) : K) = q at *
  generalize ((2 ^ 80 : Int) : K) = b at *
  generalize (a : K) = a at *
  have h3 : b * (ulp * ulp) = (ulp : K) := by rw [show b * (ulp * ulp) = b * ulp * ulp by grind, one]; grind
  rcases mag_cases (a * ulp * ulp - q * ulp * ulp) with h | h <;> rw [h.2] <;> clear h one e <;> grind
theorem mulI_err (a b : Int × Int) : In (emb a * emb b - emb (mulI a b) : Cplx K) (2 * ulp) := by
  refine (in_of_parts (r := ulp) ?_ ?_).mono (by have := ulp_pos (K := K); grind)
  · have := div_err (K := K) (a.1 * b.1 - a.2 * b.2)
    rw [Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_mul] at this
    refine Std.le_trans (Std.le_of_eq (congrArg mag ?_)) this
    rw [sub_re, mul_re]; unfold emb mulI; dsimp only; grind
  · have := div_err (K := K) (a.1 * b.2 + a.2 * b.1)
    rw [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_mul] at this
    refine Std.le_trans (Std.le_of_eq (congrArg mag ?_)) this
    rw [sub_im, mul_im]; unfold emb mulI; dsimp only; grind

/-- **Half the angle.** `a'` squared is near `a`, `a` is near `c`, and `c' ^ 2 = c` with both `a'` and `c'` in the quarter: then `a'` is near `c'`. -/
theorem half_near {c c' : Cplx K} {a a' : Int × Int} {d e : Nat} (hc : c' * c' = c) (q : 0 ≤ c'.re ∧ c'.im ≤ 0) (h : In (c - emb a) ((e : K) * ulp))
    (ha : small ((mulI a' a').1 - a.1, (mulI a' a').2 - a.2) d = true) (q' : 0 ≤ a'.1 ∧ a'.2 ≤ 0) (big : (2 ^ 158 : Int) ≤ a'.1 * a'.1 + a'.2 * a'.2) :
    In (c' - emb a') (((2 * (d + e + 2) : Nat) : K) * ulp) := by
  have p := ulp_pos (K := K)
  have h1 := small_in (K := K) ha
  have h2 : In ((c' - emb a') * (c' + emb a')) (((d + e + 2 : Nat) : K) * ulp) := by
    have := (h.sub h1).sub (mulI_err a' a')
    have e1 : (emb ((mulI a' a').1 - a.1, (mulI a' a').2 - a.2) : Cplx K) = emb (mulI a' a') - emb a := by
      apply ext' <;> simp only [emb, sub_re, sub_im, Ring.intCast_sub] <;> grind
    rw [e1, ← hc] at this
    rw [show (c' - emb a') * (c' + emb a') = c' * c' - emb a - (emb (mulI a' a') - emb a) - (emb a' * emb a' - emb (mulI a' a')) by grind]
    refine this.mono ?_
    rw [Semiring.natCast_add, Semiring.natCast_add, ← Semiring.ofNat_eq_natCast 2]; grind
  have r0 := OrderedRing.mul_nonneg (int_nonneg (K := K) q'.1) (Std.le_of_lt p)
  have i0 := OrderedRing.mul_nonneg (int_nonneg (K := K) (show 0 ≤ -a'.2 by omega)) (Std.le_of_lt p)
  rw [Ring.intCast_neg] at i0
  have b : (1 : K) ≤ 4 * (emb a' : Cplx K).sq := by
    have h := OrderedRing.mul_le_mul_of_nonneg_right (int_le (K := K) big) (Std.le_of_lt (OrderedRing.mul_pos p p))
    rw [show ((2 : Int) ^ 158) = 2 ^ 80 * 2 ^ 78 from rfl, Ring.intCast_mul, Ring.intCast_add, Ring.intCast_mul, Ring.intCast_mul] at h
    have one := ulp_one (K := K)
    have q1 : 4 * (((2 ^ 78 : Int) : K) * ulp) = 1 := by rw [← one, show ((2 : Int) ^ 80) = 4 * 2 ^ 78 from rfl, Ring.intCast_mul, Ring.intCast_ofNat]; grind
    unfold sq emb; dsimp only
    generalize ((2 ^ 80 : Int) : K) = b at h one
    generalize ((2 ^ 78 : Int) : K) = b' at h q1
    generalize (a'.1 : K) = x at *; generalize (a'.2 : K) = y at *
    have : 4 * (b * b' * (ulp * ulp)) = (1 : K) := by rw [show 4 * (b * b' * (ulp * ulp)) = (b * ulp) * (4 * (b' * ulp)) by grind, one, q1]; grind
    clear one q1 h1 h2 r0 i0
    grind
  have b2 : (emb a' : Cplx K).sq ≤ (c' + emb a').sq := by
    have x1 := OrderedRing.mul_nonneg q.1 r0
    have x2 := OrderedRing.mul_nonneg (show 0 ≤ -c'.im by grind) i0
    have x3 := mul_self_nonneg c'.re; have x4 := mul_self_nonneg c'.im
    unfold sq; simp only [add_re, add_im]; unfold emb; dsimp only; grind
  refine ⟨OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (Std.le_of_lt p), ?_⟩
  have h3 := h2.2
  rw [sq_mul] at h3
  have h4 := OrderedRing.mul_le_mul_of_nonneg_left (show (1 : K) ≤ 4 * (c' + emb a').sq by grind) (sq_nonneg (c' - emb a'))
  rw [Semiring.natCast_mul, ← Semiring.ofNat_eq_natCast 2]
  grind

/-- The root itself. -/
def aroot : Int × Int := (1208561713760085258884695, -29668524806411653107242)

theorem near_root {ω : Cplx K} (h : Principal 8 ω) : In (ω - emb aroot) (((1024 : Nat) : K) * ulp) := by
  obtain ⟨h1, h2⟩ := h
  have sqr : ∀ j, ω ^ 2 ^ j * ω ^ 2 ^ j = ω ^ 2 ^ (j + 1) := fun j => by rw [← pow_add, Nat.pow_succ, Nat.mul_two]
  have s0 : In (ω ^ 2 ^ 7 - emb (-1208925819614629174706176, 0)) (((0 : Nat) : K) * ulp) := by
    rw [show 7 = 8 - 1 from rfl, h1]
    have : (emb (-1208925819614629174706176, 0) : Cplx K) = -1 := by
      have := ulp_one (K := K)
      unfold emb
      rw [show (-1208925819614629174706176 : Int) = -2 ^ 80 from rfl, Ring.intCast_neg, Ring.intCast_zero]
      exact ext' (by rw [neg_re, one_re]; dsimp only; grind) (by rw [neg_im, one_im]; dsimp only; grind)
    rw [this, show (-1 : Cplx K) - -1 = 0 by grind, Semiring.natCast_zero]
    refine ⟨by grind, ?_⟩
    unfold sq; rw [zero_re, zero_im]; grind
  have s1 := half_near (d := 0) (a' := (0, -1208925819614629174706176)) (sqr 6) (h2 6 (by decide)) s0 (by decide) (by decide) (by decide)
  have s2 := half_near (d := 3) (a' := (854839645001009215068542, -854839645001009215068542)) (sqr 5) (h2 5 (by decide)) s1 (by decide) (by decide) (by decide)
  have s3 := half_near (d := 3) (a' := (1116901821066387782991457, -462635882124905661503633)) (sqr 4) (h2 4 (by decide)) s2 (by decide) (by decide) (by decide)
  have s4 := half_near (d := 3) (a' := (1185696648977439268413811, -235849727442229801031474)) (sqr 3) (h2 3 (by decide)) s3 (by decide) (by decide) (by decide)
  have s5 := half_near (d := 3) (a' := (1203104511360146332467513, -118495451709196174743783)) (sqr 2) (h2 2 (by decide)) s4 (by decide) (by decide) (by decide)
  have s6 := half_near (d := 3) (a' := (1207469615520205493846559, -59319178402857521215137)) (sqr 1) (h2 1 (by decide)) s5 (by decide) (by decide) (by decide)
  have s7 := half_near (d := 3) (a' := aroot) (sqr 0) (h2 0 (by decide)) s6 (by decide) (by decide) (by decide)
  rw [Nat.pow_zero, Semiring.pow_one] at s7
  exact s7.mono (OrderedRing.mul_le_mul_of_nonneg_right (OrderedRing.natCast_le_natCast_of_le (R := K) _ _ (by decide)) (Std.le_of_lt ulp_pos))

/-- Power `n` of the root. -/
def approx : Nat → Int × Int
  | 0 => (2 ^ 80, 0)
  | n + 1 => mulI (approx n) aroot

theorem near_pow {ω : Cplx K} (h : Principal 8 ω) : ∀ n, n ≤ 128 → In (ω ^ n - emb (approx n)) (((n * 4096 : Nat) : K) * ulp)
  | 0, _ => by
    have := ulp_one (K := K)
    have e : (emb (approx 0) : Cplx K) = 1 := by
      unfold emb approx; dsimp only; rw [Ring.intCast_zero]; exact ext' (by rw [one_re]; exact this) (by rw [one_im]; dsimp only; grind)
    rw [e, Semiring.pow_zero, show (1 : Cplx K) - 1 = 0 by grind, Nat.zero_mul, Semiring.natCast_zero]
    refine ⟨by grind, ?_⟩
    unfold sq; rw [zero_re, zero_im]; grind
  | n + 1, hn => by
    have ih := near_pow h n (by omega)
    have p := ulp_pos (K := K)
    have w1 := root_in h.1 1
    rw [Semiring.pow_one] at w1
    have hP : In (emb (approx n) : Cplx K) 2 := by
      have := (root_in h.1 n).sub ih
      rw [show ω ^ n - (ω ^ n - emb (approx n)) = emb (approx n) by grind] at this
      refine this.mono ?_
      have a := OrderedRing.mul_le_mul_of_nonneg_right (OrderedRing.natCast_le_natCast_of_le (R := K) (n * 4096) (2 ^ 80) (by omega)) (Std.le_of_lt p)
      have b := ulp_one (K := K)
      rw [show ((2 : Int) ^ 80) = ((2 ^ 80 : Nat) : Int) from rfl, Ring.intCast_natCast] at b
      grind
    have := ((w1.mul ih).add (hP.mul (near_root h))).add (mulI_err (approx n) aroot)
    rw [show ω * (ω ^ n - emb (approx n)) + emb (approx n) * (ω - emb aroot) + (emb (approx n) * emb aroot - emb (mulI (approx n) aroot)) = ω ^ n * ω - emb (mulI (approx n) aroot) by grind] at this
    rw [Semiring.pow_succ]
    refine this.mono ?_
    rw [Nat.add_mul, Semiring.natCast_add, ← Semiring.ofNat_eq_natCast 1024, ← Semiring.ofNat_eq_natCast (1 * 4096)]
    grind

/-! ## The words of a table -/

/-- What a pattern is worth in units of `ulp`, if that is an integer. -/
def fixed (w : F32) : Option Int := let x := decodeM w; if x.mag = 0 then some 0 else if -80 ≤ x.exp then some (x.alignedInt (-80)) else none
theorem fixed_val {w : F32} {a : Int} (h : fixed w = some a) : (fval w : K) = (a : K) * ulp := by
  unfold fixed at h
  dsimp only at h
  split at h
  · rename_i h0
    obtain rfl := Option.some.inj h
    unfold fval Exact.val; rw [h0, Semiring.natCast_zero, Ring.intCast_zero]; grind
  · split at h
    · rename_i h1
      obtain rfl := Option.some.inj h
      exact (alignedInt_val _ h1).symm
    · cases h

/-- Is the factor within `3/8 * 2 ^ -23` of power `n` of the root, or, with `inv`, of its conjugate? -/
def okFactor (inv : Bool) (n : Nat) (w : F32 × F32) : Bool :=
  match fixed w.1, fixed w.2 with
  | some a, some b => let z := approx n; small (a - z.1, (if inv then -b else b) - z.2) (3 * 2 ^ 54 - 2 ^ 19)
  | _, _ => false

theorem okFactor_near {ω : Cplx K} (h : Principal 8 ω) {inv : Bool} {n : Nat} (hn : n ≤ 128) {w : F32 × F32} (hw : okFactor inv n w = true) :
    In (cval w - (if inv then conj ω else ω) ^ n) near := by
  unfold okFactor at hw
  split at hw
  · rename_i a b ha hb
    dsimp only at hw
    have key : In ((⟨fval w.1, if inv then -fval w.2 else fval w.2⟩ : Cplx K) - ω ^ n) near := by
      have h1 := (small_in (K := K) hw).sub (near_pow h n hn)
      have e : (emb (a - (approx n).1, (if inv then -b else b) - (approx n).2) : Cplx K) = ⟨fval w.1, if inv then -fval w.2 else fval w.2⟩ - emb (approx n) := by
        rw [fixed_val ha, fixed_val hb]
        apply ext' <;> simp only [emb, sub_re, sub_im, Ring.intCast_sub]
        · grind
        · split <;> (try rw [Ring.intCast_neg]) <;> grind
      rw [e, show ∀ z : Cplx K, z - emb (approx n) - (ω ^ n - emb (approx n)) = z - ω ^ n by intro z; grind] at h1
      refine h1.mono ?_
      have p := ulp_pos (K := K)
      have a1 := OrderedRing.mul_le_mul_of_nonneg_right (OrderedRing.natCast_le_natCast_of_le (R := K) (n * 4096) (2 ^ 19) (by omega)) (Std.le_of_lt p)
      have a2 : ((3 * 2 ^ 54 - 2 ^ 19 : Nat) : K) * ulp + ((2 ^ 19 : Nat) : K) * ulp = near := by
        have e2 : ((3 * 2 ^ 54 - 2 ^ 19 : Nat) : K) + ((2 ^ 19 : Nat) : K) = 3 * 2 ^ 54 := by
          rw [← Semiring.natCast_add, show (3 * 2 ^ 54 - 2 ^ 19 + 2 ^ 19 : Nat) = 3 * 2 ^ 54 by decide, Semiring.natCast_mul, Semiring.natCast_pow, ← Semiring.ofNat_eq_natCast 2, ← Semiring.ofNat_eq_natCast 3]
        have e3 : (2 : K) ^ (-23 : Int) = 2 ^ (57 : Nat) * ulp := by
          unfold ulp; rw [← Field.zpow_natCast, ← Field.zpow_add two_ne]; rfl
        rw [show ∀ x y : K, x * ulp + y * ulp = (x + y) * ulp by intro x y; grind, e2]
        unfold near; rw [e3]
        grind
      grind
    cases inv
    · exact key
    · have k : In (conj ((⟨fval w.1, -fval w.2⟩ : Cplx K) - ω ^ n)) near := ⟨key.1, by rw [conj_sq]; exact key.2⟩
      rw [conj_sub, conj_pow] at k
      rwa [show conj (⟨fval w.1, -fval w.2⟩ : Cplx K) = cval w from ext' rfl (by simp only [conj, cval]; grind)] at k
  · cases hw
end Vspa.Arith
