/-
The butterfly network of a radix-2 FFT, and what it computes when nothing is rounded: the DFT.

`net` is the network, with any operation in the place of the butterfly, so that the chip's (rounded) one and an exact one are two cases of it. `net_dft`: in a commutative ring, with
powers of a root of unity as the twiddles, output `k` after `m` stages is the sum of `x j * ω ^ (j * k)` over the `2 ^ m` samples.
This says that the network is the right one. It says nothing about the error of the rounded one.
-/
namespace Vspa.Arith.Dft
open Lean.Grind
universe u v u' v'

/-- The first `s` stages of `2 ^ m` points. `up u w v` and `down u w v` are the two outputs of a butterfly, `u + w v` and `u - w v`; `w s p` is the factor
of butterfly `p` (below `2 ^ (m - 1)`) in the stage behind the first `s`.
Every stage takes `u` from the first half of the places and `v` from the second, and puts the results in blocks of `2 ^ s`, first the sums, then the differences. So nothing has to be reordered. -/
def net {α : Type u} {β : Type v} (up down : α → β → α → α) (w : Nat → Nat → β) (m : Nat) (x : Nat → α) : Nat → Nat → α
  | 0, k => x k
  | s + 1, k =>
    let j := k % 2 ^ s
    let p := 2 ^ s * (k / 2 ^ s / 2) + j
    (if k / 2 ^ s % 2 = 0 then up else down) (net up down w m x s p) (w s p) (net up down w m x s (p + 2 ^ (m - 1)))

/-- The sum of a butterfly in real and imaginary parts, for any addition, multiplication and sign change: `u + w v`. The factor `w` comes twice, for the real part of the result and for the imaginary one. -/
def up {α : Type u} (add mul : α → α → α) (neg : α → α) (u : α × α) (w : (α × α) × (α × α)) (v : α × α) : α × α :=
  (add u.1 (add (mul v.1 w.1.1) (mul (neg v.2) w.1.2)), add u.2 (add (mul v.2 w.2.1) (mul v.1 w.2.2)))
/-- Its difference, `u - w v`. -/
def down {α : Type u} (add mul : α → α → α) (neg : α → α) (u : α × α) (w : (α × α) × (α × α)) (v : α × α) : α × α :=
  (add u.1 (add (mul (neg v.1) w.1.1) (mul v.2 w.1.2)), add u.2 (add (mul (neg v.2) w.2.1) (mul (neg v.1) w.2.2)))

/-- Where butterfly `p` of output `k` is. -/
theorem place_lt {m s k : Nat} (hs : s < m) (hk : k < 2 ^ m) : 2 ^ s * (k / 2 ^ s / 2) + k % 2 ^ s < 2 ^ (m - 1) ∧ 2 ^ m = 2 * 2 ^ (m - 1) := by
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [show m = m - 1 + 1 by omega, Nat.pow_succ, Nat.mul_comm]; rfl
  have hs2 : 2 ^ (m - 1) = 2 ^ s * 2 ^ (m - 1 - s) := by rw [← Nat.pow_add]; congr 1; omega
  have h1 : k / 2 ^ s / 2 < 2 ^ (m - 1 - s) := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by have := Nat.two_pow_pos s; omega)]
    rw [h2, hs2] at hk
    rw [show 2 ^ (m - 1 - s) * (2 ^ s * 2) = 2 * (2 ^ s * 2 ^ (m - 1 - s)) by ac_rfl]; exact hk
  have h3 := Nat.mod_lt k (Nat.two_pow_pos s)
  have h4 := Nat.mul_le_mul_left (2 ^ s) (Nat.succ_le_of_lt h1)
  rw [Nat.mul_succ] at h4
  exact ⟨by omega, h2⟩

/-- The network looks at its `2 ^ m` inputs only. -/
theorem net_input {α : Type u} {β : Type v} (up down : α → β → α → α) (w : Nat → Nat → β) {x x' : Nat → α} (m : Nat) (h : ∀ j, j < 2 ^ m → x j = x' j) :
    ∀ s, s ≤ m → ∀ k, k < 2 ^ m → net up down w m x s k = net up down w m x' s k
  | 0, _, k, hk => h k hk
  | s + 1, hs, k, hk => by
    obtain ⟨hp, h2⟩ := place_lt (show s < m by omega) hk
    unfold net
    dsimp only
    rw [net_input up down w m h s (by omega) _ (by omega), net_input up down w m h s (by omega) _ (by omega)]

/-- A map that goes with the butterflies goes with the network. -/
theorem net_map {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'} (f : α → α') {up down : α → β → α → α} {up' down' : α' → β' → α' → α'} (w : Nat → Nat → β) (w' : Nat → Nat → β') (m : Nat)
    (hu : ∀ s p, s < m → p < 2 ^ (m - 1) → ∀ u v, f (up u (w s p) v) = up' (f u) (w' s p) (f v)) (hd : ∀ s p, s < m → p < 2 ^ (m - 1) → ∀ u v, f (down u (w s p) v) = down' (f u) (w' s p) (f v)) (x : Nat → α) :
    ∀ s, s ≤ m → ∀ k, k < 2 ^ m → f (net up down w m x s k) = net up' down' w' m (fun j => f (x j)) s k
  | 0, _, _, _ => rfl
  | s + 1, hs, k, hk => by
    obtain ⟨hp, h2⟩ := place_lt (show s < m by omega) hk
    unfold net
    dsimp only
    rw [← net_map f w w' m hu hd x s (by omega) _ (by omega), ← net_map f w w' m hu hd x s (by omega) _ (by omega)]
    split
    · exact hu s _ (by omega) hp _ _
    · exact hd s _ (by omega) hp _ _

variable {R : Type u} [CommRing R]

def sum (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => sum f n + f n

/-- Output `k` of the DFT with `n` points. -/
def dft (n : Nat) (ω : R) (x : Nat → R) (k : Nat) : R := sum (fun j => x j * ω ^ (j * k)) n

theorem sum_congr {f g : Nat → R} : ∀ n, (∀ j, j < n → f j = g j) → sum f n = sum g n
  | 0, _ => rfl
  | n + 1, h => by unfold sum; rw [sum_congr n fun j hj => h j (by omega), h n (by omega)]

/-- The even and the odd places apart. -/
theorem sum_two (f : Nat → R) : ∀ n, sum f (2 * n) = sum (fun i => f (2 * i)) n + sum (fun i => f (2 * i + 1)) n
  | 0 => by show (0 : R) = 0 + 0; grind
  | n + 1 => by
    show sum f (2 * n) + f (2 * n) + f (2 * n + 1) = (sum _ n + f (2 * n)) + (sum _ n + f (2 * n + 1))
    rw [sum_two f n]; grind

theorem sum_mul (c : R) (f : Nat → R) : ∀ n, sum (fun i => c * f i) n = c * sum f n
  | 0 => by show (0 : R) = c * 0; grind
  | n + 1 => by unfold sum; rw [sum_mul c f n]; grind

theorem pow_add (a : R) (m : Nat) : ∀ n, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by rw [Nat.add_zero, Semiring.pow_zero]; grind
  | n + 1 => by rw [← Nat.add_assoc, Semiring.pow_succ, Semiring.pow_succ, pow_add a m n]; grind

theorem one_pow : ∀ n : Nat, (1 : R) ^ n = 1
  | 0 => Semiring.pow_zero _
  | n + 1 => by rw [Semiring.pow_succ, one_pow n]; grind

theorem pow_mul (a : R) (m : Nat) : ∀ n, a ^ (m * n) = (a ^ m) ^ n
  | 0 => by rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | n + 1 => by rw [Nat.mul_succ, pow_add, pow_mul a m n, Semiring.pow_succ]

theorem two_pow (n : Nat) : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]

/-- The factors of `2 ^ m` points: stage `s` (from 0) has `2 ^ s` different ones, which come again in every block. -/
def twiddle (m : Nat) (ω : R) (s p : Nat) : R := ω ^ (2 ^ (m - 1 - s) * (p % 2 ^ s))

section
variable (m : Nat) (ω : R) (hω : ω ^ 2 ^ (m - 1) = -1) (x : Nat → R)
include hω

/-- After `s` stages block `b` of `2 ^ s` places holds the DFT of the samples from `b` on that are `2 ^ (m - s)` apart. -/
theorem net_block : ∀ (s : Nat), s ≤ m → ∀ (b r : Nat), r < 2 ^ s →
    net (fun u w v => u + w * v) (fun u w v => u - w * v) (twiddle m ω) m x s (2 ^ s * b + r) =
      sum (fun j => x (b + 2 ^ (m - s) * j) * ω ^ (2 ^ (m - s) * j * r)) (2 ^ s)
  | 0, _, b, r, hr => by
    obtain rfl : r = 0 := by simpa using hr
    show x (2 ^ 0 * b + 0) = 0 + x (b + 2 ^ m * 0) * ω ^ (2 ^ m * 0 * 0)
    simp only [Nat.one_mul, Nat.add_zero, Nat.mul_zero, Semiring.pow_zero]
    grind
  | s + 1, hs, b, r, hr => by
    have ih := net_block s (by omega)
    have hp : 0 < 2 ^ s := Nat.two_pow_pos s
    have h2 := two_pow s
    obtain ⟨t, ht⟩ : ∃ t, m = t + 1 + s := ⟨m - s - 1, by omega⟩
    have e1 : m - s = t + 1 := by omega
    have e2 : m - (s + 1) = t := by omega
    have e3 : m - 1 - s = t := by omega
    have half : (ω ^ 2 ^ t) ^ 2 ^ s = -1 := by rw [← pow_mul, ← Nat.pow_add, ← hω]; congr 2; omega
    rw [e1] at ih
    rw [e2]
    -- the two blocks of the stage before, for a place `q` in a block
    have key : ∀ q i d, (ω ^ 2 ^ t) ^ (2 ^ s * d) = (-1) ^ d → x (b + 2 ^ (t + 1) * i) * ω ^ (2 ^ (t + 1) * i * q) = x (b + 2 ^ t * (2 * i)) * ω ^ (2 ^ t * (2 * i) * (q + 2 ^ s * d)) ∧
        ω ^ (2 ^ t * q) * (x ((b + 2 ^ t) + 2 ^ (t + 1) * i) * ω ^ (2 ^ (t + 1) * i * q)) * (-1) ^ d =
          x (b + 2 ^ t * (2 * i + 1)) * ω ^ (2 ^ t * (2 * i + 1) * (q + 2 ^ s * d)) := by
      intro q i d hd
      have p2 : (2 : Nat) ^ (t + 1) * i = 2 ^ t * (2 * i) := by rw [two_pow]; ac_rfl
      have sq : ∀ e, ((-1 : R) ^ e) ^ 2 = 1 := fun e => by rw [← pow_mul, Nat.mul_comm, pow_mul, show (-1 : R) ^ 2 = 1 by grind, one_pow]
      have big : ω ^ (2 ^ t * (2 * i) * (2 ^ s * d)) = 1 := by
        rw [show 2 ^ t * (2 * i) * (2 ^ s * d) = 2 ^ t * (2 ^ s * d) * 2 * i by ac_rfl, pow_mul, pow_mul, pow_mul ω (2 ^ t), hd, sq, one_pow]
      constructor
      · rw [p2, Nat.mul_add, pow_add ω _ (2 ^ t * (2 * i) * (2 ^ s * d)), big]; grind
      · rw [p2, show b + 2 ^ t + 2 ^ t * (2 * i) = b + 2 ^ t * (2 * i + 1) by rw [Nat.mul_add]; omega,
          show 2 ^ t * (2 * i + 1) * (q + 2 ^ s * d) = 2 ^ t * (2 * i) * q + 2 ^ t * (2 * i) * (2 ^ s * d) + (2 ^ t * q + 2 ^ t * (2 ^ s * d)) by
            simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega,
          pow_add, pow_add, pow_add, big, pow_mul ω (2 ^ t) (2 ^ s * d), hd]; grind
    have total : ∀ q d, q < 2 ^ s → (ω ^ 2 ^ t) ^ (2 ^ s * d) = (-1) ^ d →
        sum (fun j => x (b + 2 ^ t * j) * ω ^ (2 ^ t * j * (q + 2 ^ s * d))) (2 ^ (s + 1)) =
          sum (fun i => x (b + 2 ^ (t + 1) * i) * ω ^ (2 ^ (t + 1) * i * q)) (2 ^ s) +
            (ω ^ (2 ^ t * q) * (-1) ^ d) * sum (fun i => x ((b + 2 ^ t) + 2 ^ (t + 1) * i) * ω ^ (2 ^ (t + 1) * i * q)) (2 ^ s) := by
      intro q d hq hd
      rw [h2, sum_two, ← sum_mul]
      congr 1
      · exact sum_congr _ fun i _ => (key q i d hd).1.symm
      · exact sum_congr _ fun i _ => by rw [← (key q i d hd).2]; grind
    have tw : ∀ q, q < 2 ^ s → twiddle m ω s (2 ^ s * b + q) = ω ^ (2 ^ t * q) := fun q hq => by unfold twiddle; rw [e3, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
    unfold net
    dsimp only
    have hN : 2 ^ (m - 1) = 2 ^ s * 2 ^ t := by rw [← Nat.pow_add]; congr 1; omega
    have hk : ∀ c q, q < 2 ^ s → c < 2 → (2 ^ s * (2 * b + c) + q) / 2 ^ s = 2 * b + c ∧ (2 ^ s * (2 * b + c) + q) % 2 ^ s = q := fun c q hq _ =>
      ⟨by rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hq, Nat.add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hq]⟩
    have pl : ∀ q, 2 ^ s * b + q + 2 ^ (m - 1) = 2 ^ s * (b + 2 ^ t) + q := fun q => by rw [hN, Nat.mul_add]; omega
    by_cases hr0 : r < 2 ^ s
    · have k1 : 2 ^ (s + 1) * b + r = 2 ^ s * (2 * b + 0) + r := by rw [h2, Nat.add_zero]; congr 1; ac_rfl
      obtain ⟨d1, d2⟩ := hk 0 r hr0 (by decide)
      rw [k1, d1, d2, if_pos (by omega), show (2 * b + 0) / 2 = b by omega, pl, ih b r hr0, ih _ r hr0, tw r hr0]
      have := total r 0 hr0 (by rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero])
      rw [Nat.mul_zero, Nat.add_zero, Semiring.pow_zero] at this
      rw [this]; grind
    · obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 ^ s := ⟨r - 2 ^ s, by omega⟩
      have hq : q < 2 ^ s := by omega
      have k1 : 2 ^ (s + 1) * b + (q + 2 ^ s) = 2 ^ s * (2 * b + 1) + q := by rw [h2, Nat.mul_add, show 2 * 2 ^ s * b = 2 ^ s * (2 * b) by ac_rfl]; omega
      obtain ⟨d1, d2⟩ := hk 1 q hq (by decide)
      rw [k1, d1, d2, if_neg (by omega), show (2 * b + 1) / 2 = b by omega, pl, ih b q hq, ih _ q hq, tw q hq]
      have := total q 1 hq (by rw [Nat.mul_one, half]; grind)
      rw [Nat.mul_one] at this
      rw [this]; grind

/-- **Without rounding the network computes the DFT**, samples and result in their natural order. -/
theorem net_dft {k : Nat} (hk : k < 2 ^ m) :
    net (fun u w v => u + w * v) (fun u w v => u - w * v) (twiddle m ω) m x m k = dft (2 ^ m) ω x k := by
  have := net_block m ω hω x m (Nat.le_refl _) 0 k hk
  rw [Nat.mul_zero, Nat.zero_add, Nat.sub_self] at this
  rw [this]
  unfold dft
  refine sum_congr _ fun j _ => ?_
  show x (0 + 2 ^ 0 * j) * ω ^ (2 ^ 0 * j * k) = _
  rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add]
end

/-- **The network of `up` and `down` without rounding is the DFT.** `i` is the imaginary unit, a pair stands for `a + b i`, and the table has the powers of `ω` that `twiddle` names, each twice. -/
theorem exact_dft (m : Nat) (ω i : R) (hi : i * i = -1) (hω : ω ^ 2 ^ (m - 1) = -1) (w : Nat → Nat → (R × R) × (R × R))
    (hw : ∀ s p, s < m → p < 2 ^ (m - 1) → (w s p).1 = (w s p).2 ∧ (w s p).1.1 + (w s p).1.2 * i = twiddle m ω s p) (x : Nat → R × R) {k : Nat} (hk : k < 2 ^ m) :
    let z := net (up (· + ·) (· * ·) (- ·)) (down (· + ·) (· * ·) (- ·)) w m x m k
    z.1 + z.2 * i = dft (2 ^ m) ω (fun j => (x j).1 + (x j).2 * i) k := by
  rw [← net_dft m ω hω _ hk]
  refine net_map (fun z : R × R => z.1 + z.2 * i) w (twiddle m ω) m ?_ ?_ x m (Nat.le_refl _) k hk
  all_goals
    intro s p hs hp u v
    obtain ⟨h1, h2⟩ := hw s p hs hp
    rw [← h2]
    simp only [up, down, ← h1]
    grind

end Vspa.Arith.Dft
