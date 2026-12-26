/-
What the FFT kernels compute, next to the DFT: `Fft.error`. The formula of the contract is bit for bit what the chip writes; here is how far that is from the transform itself.
The table is part of it: `okTable` compares its words with the powers of the root of unity, in integers, and `table` is one that passes.
-/
import VspaModel.Backend.FftKernel
import VspaModel.Arith.LdHfx
import VspaModel.Arith.Roots
namespace Vspa.Backend.Fft
open Lean.Grind Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Arith Vspa.Arith.Cplx Vspa.Arith.Dft
universe u
variable {K : Type u} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]
attribute [local instance] Semiring.natCast Ring.intCast

/-! ## The samples -/

/-- A half word as a number: the sign and 15 bits behind the point. -/
def halfVal (b : BitVec 16) : K := (if 2 ^ 15 ≤ b.toNat then -1 else 1) * (((b.toNat % 2 ^ 15 : Nat) : K) * 2 ^ (-15 : Int))
/-- Sample `a` of the input as a complex number. -/
def sampleVal (x : Nat → Nat → Word) (a : Nat) : Cplx K := ⟨halfVal (hw (x (a / 32)) (2 * (a % 32))), halfVal (hw (x (a / 32)) (2 * (a % 32) + 1))⟩

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem fval_fields (x : F32) (n : Bool) (e f : Nat) (hx : x.toNat = (if n then 2 ^ 31 else 0) + e * 2 ^ 23 + f) (he : e < 256) (hf : f < 2 ^ 23) : x = F32.mk n e f := by
  apply BitVec.eq_of_toNat_eq
  rw [hx]; unfold F32.mk
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hf]
  cases n <;> simp <;> omega

/-- **Loading half_fixed is exact.** -/
theorem load_val (b : BitVec 16) : (fval (ldHfx ⟨b⟩) : K) = halfVal b := by
  have hb := b.isLt
  by_cases hm : b.toNat % 2 ^ 15 = 0
  · have : ldHfx ⟨b⟩ = F32.mk (decide (2 ^ 15 ≤ b.toNat)) 0 0 := by
      rw [ldHfx_zero b hm]
      refine fval_fields _ _ 0 0 ?_ (by decide) (by decide)
      rw [s_toNat]
      by_cases h : 2 ^ 15 ≤ b.toNat
      · rw [if_pos (by simpa using h)]; omega
      · rw [if_neg (by simpa using h)]; omega
    rw [this, val_zero]; unfold halfVal; rw [hm, Semiring.natCast_zero]; grind
  · obtain ⟨k, hk, lo, hi, h⟩ := ldHfx_eq_ldForm b hm
    obtain ⟨t1, t2, t3⟩ := ldForm_toNat b k hk lo hi
    have : ldHfx ⟨b⟩ = F32.mk (decide (2 ^ 15 ≤ b.toNat)) (k + 112) (b.toNat % 2 ^ 15 * 2 ^ (23 - k) - 2 ^ 23) := by
      rw [h]
      refine fval_fields _ _ _ _ ?_ (by omega) (by omega)
      rw [t1]
      by_cases h : 2 ^ 15 ≤ b.toNat
      · rw [if_pos (by simpa using h)]; omega
      · rw [if_neg (by simpa using h)]; omega
    rw [this]
    unfold fval
    rw [decodeM_mk _ _ _ (by omega) (by omega)]
    unfold Exact.val halfVal
    dsimp only
    rw [show 2 ^ 23 + (b.toNat % 2 ^ 15 * 2 ^ (23 - k) - 2 ^ 23) = b.toNat % 2 ^ 15 * 2 ^ ((-15 : Int) - (((k + 112 : Nat) : Int) - 150)).toNat by
      rw [show ((-15 : Int) - (((k + 112 : Nat) : Int) - 150)).toNat = 23 - k by omega]; omega, ← scale _ (show ((k + 112 : Nat) : Int) - 150 ≤ -15 by omega)]
    by_cases h : 2 ^ 15 ≤ b.toNat
    · rw [if_pos (by simpa using h), if_pos h]
    · rw [if_neg (by simpa using h), if_neg h]

theorem half_le (b : BitVec 16) : mag (halfVal b : K) ≤ 1 := by
  have p := zpow_pos (K := K) (-15)
  have h0 := OrderedRing.mul_nonneg (OrderedRing.natCast_nonneg (R := K) (a := b.toNat % 2 ^ 15)) (Std.le_of_lt p)
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right (OrderedRing.natCast_le_natCast_of_le (R := K) (b.toNat % 2 ^ 15) (2 ^ 15) (by omega)) (Std.le_of_lt p)
  have h2 : ((2 ^ 15 : Nat) : K) * 2 ^ (-15 : Int) = 1 := by
    rw [Semiring.natCast_pow, ← Semiring.ofNat_eq_natCast 2, ← Field.zpow_natCast, ← Field.zpow_add two_ne]; exact Field.zpow_zero _
  unfold halfVal
  generalize ((b.toNat % 2 ^ 15 : Nat) : K) * 2 ^ (-15 : Int) = y at *
  split
  · rcases mag_cases (-1 * y) with h | h <;> grind
  · rcases mag_cases (1 * y) with h | h <;> grind

theorem sample_val (x : Nat → Nat → Word) (a : Nat) : (cval (sample x a) : Cplx K) = sampleVal x a := by
  have h : ∀ b : BitVec 16, (fval (Lane.srcConv .halfFixed (b.setWidth 32)) : K) = halfVal b := fun b => by
    rw [← load_val]; congr 1
    show ldHfx ⟨(b.setWidth 32).setWidth 16⟩ = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  exact ext' (h _) (h _)

/-! ## The table -/

/-- Which power of the root of 256 points factor `c` (0 to 7) of line `l` of the table is. -/
def power (l c : Nat) : Nat :=
  if l < 4 then 2 ^ (7 - l) * (c % 2 ^ l) else if l < 6 then 8 * (8 * (l - 4) + c) else if l < 10 then 4 * (8 * (l - 6) + c) else if l < 18 then 2 * (8 * (l - 10) + c) else 8 * (l - 18) + c
/-- Is every factor of the first `n` lines, in both of its places, within `3/8 * 2 ^ -23` of its power? With `inv` for the inverse transform. -/
def okTable (inv : Bool) (n : Nat) (w : Nat → Nat → Word) : Bool :=
  (List.range n).all fun l => (List.range 8).all fun c => okFactor inv (power l c) (w l (2 * c), w l (2 * c + 1)) && w l (16 + 2 * c) == w l (2 * c) && w l (16 + 2 * c + 1) == w l (2 * c + 1)

theorem power_is {m s p : Nat} (h4 : 4 ≤ m) (h8 : m ≤ 8) (hs : s < m) (hp : p < 2 ^ (m - 1)) :
    line s p < rows m ∧ power (line s p) (p % 8) = 2 ^ (8 - m) * (2 ^ (m - 1 - s) * (p % 2 ^ s)) ∧ power (line s p) (p % 8) ≤ 128 := by
  have all : ∀ m, m < 9 → 4 ≤ m → ∀ s, s < m → ∀ p, p < 2 ^ (m - 1) →
    line s p < rows m ∧ power (line s p) (p % 8) = 2 ^ (8 - m) * (2 ^ (m - 1 - s) * (p % 2 ^ s)) ∧ power (line s p) (p % 8) ≤ 128 := by decide +kernel
  exact all m (by omega) h4 s hs p hp

theorem okTable_near {ω : Cplx K} (h : Principal 8 ω) {m : Nat} (h4 : 4 ≤ m) (h8 : m ≤ 8) {inv : Bool} {w : Nat → Nat → Word} (hw : okTable inv (rows m) w = true) (s p : Nat) (hs : s < m) (hp : p < 2 ^ (m - 1)) :
    (tab w s p).1 = (tab w s p).2 ∧ In (cval (tab w s p).1 - twiddle m ((if inv then conj ω else ω) ^ 2 ^ (8 - m)) s p) near := by
  obtain ⟨h1, h2, h3⟩ := power_is h4 h8 hs hp
  have := List.all_eq_true.mp (List.all_eq_true.mp hw _ (List.mem_range.mpr h1)) (p % 8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨⟨t1, t2⟩, t3⟩ := this
  refine ⟨Prod.ext t2.symm t3.symm, ?_⟩
  have := okFactor_near h h3 t1
  rw [h2, pow_mul] at this
  exact this

/-- The factors as words: `exp (-2 π i n / 256)` for `n` from 0 to 127, each number the nearest one in single precision. -/
def factors : List (Word × Word) := [
  (0x3f800000, 0x00000000), (0x3f7fec43, 0xbcc90ab0), (0x3f7fb10f, 0xbd48fb30), (0x3f7f4e6d, 0xbd96a905),
  (0x3f7ec46d, 0xbdc8bd36), (0x3f7e1324, 0xbdfab273), (0x3f7d3aac, 0xbe164083), (0x3f7c3b28, 0xbe2f10a2),
  (0x3f7b14be, 0xbe47c5c2), (0x3f79c79d, 0xbe605c13), (0x3f7853f8, 0xbe78cfcc), (0x3f76ba07, 0xbe888e93),
  (0x3f74fa0b, 0xbe94a031), (0x3f731447, 0xbea09ae5), (0x3f710908, 0xbeac7cd4), (0x3f6ed89e, 0xbeb8442a),
  (0x3f6c835e, 0xbec3ef15), (0x3f6a09a7, 0xbecf7bca), (0x3f676bd8, 0xbedae880), (0x3f64aa59, 0xbee63375),
  (0x3f61c598, 0xbef15aea), (0x3f5ebe05, 0xbefc5d27), (0x3f5b941a, 0xbf039c3d), (0x3f584853, 0xbf08f59b),
  (0x3f54db31, 0xbf0e39da), (0x3f514d3d, 0xbf13682a), (0x3f4d9f02, 0xbf187fc0), (0x3f49d112, 0xbf1d7fd1),
  (0x3f45e403, 0xbf226799), (0x3f41d870, 0xbf273656), (0x3f3daef9, 0xbf2beb4a), (0x3f396842, 0xbf3085bb),
  (0x3f3504f3, 0xbf3504f3), (0x3f3085bb, 0xbf396842), (0x3f2beb4a, 0xbf3daef9), (0x3f273656, 0xbf41d870),
  (0x3f226799, 0xbf45e403), (0x3f1d7fd1, 0xbf49d112), (0x3f187fc0, 0xbf4d9f02), (0x3f13682a, 0xbf514d3d),
  (0x3f0e39da, 0xbf54db31), (0x3f08f59b, 0xbf584853), (0x3f039c3d, 0xbf5b941a), (0x3efc5d27, 0xbf5ebe05),
  (0x3ef15aea, 0xbf61c598), (0x3ee63375, 0xbf64aa59), (0x3edae880, 0xbf676bd8), (0x3ecf7bca, 0xbf6a09a7),
  (0x3ec3ef15, 0xbf6c835e), (0x3eb8442a, 0xbf6ed89e), (0x3eac7cd4, 0xbf710908), (0x3ea09ae5, 0xbf731447),
  (0x3e94a031, 0xbf74fa0b), (0x3e888e93, 0xbf76ba07), (0x3e78cfcc, 0xbf7853f8), (0x3e605c13, 0xbf79c79d),
  (0x3e47c5c2, 0xbf7b14be), (0x3e2f10a2, 0xbf7c3b28), (0x3e164083, 0xbf7d3aac), (0x3dfab273, 0xbf7e1324),
  (0x3dc8bd36, 0xbf7ec46d), (0x3d96a905, 0xbf7f4e6d), (0x3d48fb30, 0xbf7fb10f), (0x3cc90ab0, 0xbf7fec43),
  (0x00000000, 0xbf800000), (0xbcc90ab0, 0xbf7fec43), (0xbd48fb30, 0xbf7fb10f), (0xbd96a905, 0xbf7f4e6d),
  (0xbdc8bd36, 0xbf7ec46d), (0xbdfab273, 0xbf7e1324), (0xbe164083, 0xbf7d3aac), (0xbe2f10a2, 0xbf7c3b28),
  (0xbe47c5c2, 0xbf7b14be), (0xbe605c13, 0xbf79c79d), (0xbe78cfcc, 0xbf7853f8), (0xbe888e93, 0xbf76ba07),
  (0xbe94a031, 0xbf74fa0b), (0xbea09ae5, 0xbf731447), (0xbeac7cd4, 0xbf710908), (0xbeb8442a, 0xbf6ed89e),
  (0xbec3ef15, 0xbf6c835e), (0xbecf7bca, 0xbf6a09a7), (0xbedae880, 0xbf676bd8), (0xbee63375, 0xbf64aa59),
  (0xbef15aea, 0xbf61c598), (0xbefc5d27, 0xbf5ebe05), (0xbf039c3d, 0xbf5b941a), (0xbf08f59b, 0xbf584853),
  (0xbf0e39da, 0xbf54db31), (0xbf13682a, 0xbf514d3d), (0xbf187fc0, 0xbf4d9f02), (0xbf1d7fd1, 0xbf49d112),
  (0xbf226799, 0xbf45e403), (0xbf273656, 0xbf41d870), (0xbf2beb4a, 0xbf3daef9), (0xbf3085bb, 0xbf396842),
  (0xbf3504f3, 0xbf3504f3), (0xbf396842, 0xbf3085bb), (0xbf3daef9, 0xbf2beb4a), (0xbf41d870, 0xbf273656),
  (0xbf45e403, 0xbf226799), (0xbf49d112, 0xbf1d7fd1), (0xbf4d9f02, 0xbf187fc0), (0xbf514d3d, 0xbf13682a),
  (0xbf54db31, 0xbf0e39da), (0xbf584853, 0xbf08f59b), (0xbf5b941a, 0xbf039c3d), (0xbf5ebe05, 0xbefc5d27),
  (0xbf61c598, 0xbef15aea), (0xbf64aa59, 0xbee63375), (0xbf676bd8, 0xbedae880), (0xbf6a09a7, 0xbecf7bca),
  (0xbf6c835e, 0xbec3ef15), (0xbf6ed89e, 0xbeb8442a), (0xbf710908, 0xbeac7cd4), (0xbf731447, 0xbea09ae5),
  (0xbf74fa0b, 0xbe94a031), (0xbf76ba07, 0xbe888e93), (0xbf7853f8, 0xbe78cfcc), (0xbf79c79d, 0xbe605c13),
  (0xbf7b14be, 0xbe47c5c2), (0xbf7c3b28, 0xbe2f10a2), (0xbf7d3aac, 0xbe164083), (0xbf7e1324, 0xbdfab273),
  (0xbf7ec46d, 0xbdc8bd36), (0xbf7f4e6d, 0xbd96a905), (0xbf7fb10f, 0xbd48fb30), (0xbf7fec43, 0xbcc90ab0)]
/-- The table for the transform, or with `inv` for the inverse one. -/
def table (inv : Bool) (l j : Nat) : Word :=
  let z := factors.getD (power l (j % 16 / 2)) (0, 0)
  if j % 2 = 0 then z.1 else if inv && z.2 != 0#32 then neg z.2 else z.2
theorem table_ok : okTable false 34 (table false) = true ∧ okTable true 34 (table true) = true := by decide +kernel
/-- One word that is one step off is found. -/
example : okTable false 34 (fun l j => if l = 30 && j = 2 then table false l j + 1#32 else table false l j) = false := by decide +kernel
/-- What is good for 256 points is good for fewer. -/
theorem okTable_rows {inv : Bool} {w : Nat → Nat → Word} (h : okTable inv 34 w = true) {m : Nat} (h4 : 4 ≤ m) (h8 : m ≤ 8) : okTable inv (rows m) w = true := by
  refine List.all_eq_true.mpr fun l hl => List.all_eq_true.mp h l (List.mem_range.mpr ?_)
  have := List.mem_range.mp hl
  unfold rows at this
  obtain rfl | rfl | rfl | rfl | rfl : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
  all_goals simp at this; omega

/-! ## The bound -/

/-- **The kernels compute the DFT with this error.** `K` is any ordered field, for instance the real numbers, and `ω` is `exp (-2 π i / 2 ^ m)`, given as a power of the root for 256 points; with `inv` it is the conjugate, and then
the DFT is the inverse transform without its factor `1 / 2 ^ m`. For every input, every transform `i` and every place `k`, the result differs from the DFT of the samples by at most `m * 2 ^ m * 85/24 * 2 ^ -23`, as a
complex number and so in each part. A table of one's own is as good, if `okTable` takes it. -/
theorem error {ω : Cplx K} (h : Principal 8 ω) {m : Nat} (h4 : 4 ≤ m) (h8 : m ≤ 8) (inv : Bool) (x w : Nat → Nat → Word) (hw : okTable inv (rows m) w = true) (i k : Nat) (hk : k < 2 ^ m) :
    In (cval (fft m x w i k) - dft (2 ^ m) ((if inv then conj ω else ω) ^ 2 ^ (8 - m)) (fun j => sampleVal x (2 ^ m * i + j)) k) ((m : K) * 2 ^ m * (85 / 24 * 2 ^ (-23 : Int))) := by
  have root : ((if inv then conj ω else ω) ^ 2 ^ (8 - m)) ^ 2 ^ (m - 1) = -1 := by
    have h1 : ω ^ 2 ^ 7 = -1 := h.1
    rw [← pow_mul, ← Nat.pow_add, show 8 - m + (m - 1) = 7 by omega]
    cases inv
    · exact h1
    · show conj ω ^ 2 ^ 7 = -1
      rw [← conj_pow, h1]; exact ext' rfl (by simp only [conj, neg_im, one_im]; grind)
  have big : (2 : K) ^ m * (17 / 12) ≤ 2 ^ (90 : Int) := by
    have h1 := zpow_mono (K := K) (show ((9 : Nat) : Int) ≤ 90 by decide)
    rw [Field.zpow_natCast] at h1
    refine Std.le_trans ?_ h1
    obtain rfl | rfl | rfl | rfl | rfl : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
    all_goals grind
  have low : (2 : K) ^ (-90 : Int) ≤ 17 / 12 := by
    have h1 := zpow_mono (K := K) (show (-90 : Int) ≤ 0 by decide)
    rw [Field.zpow_zero] at h1; grind
  have := fft_err (K := K) (m := m) (by omega) low big root (tab w) (okTable_near h h4 h8 hw) (fun j => sample x (2 ^ m * i + j)) (fun j _ => by
    rw [sample_val]
    exact (in_of_parts (half_le _) (half_le _)).mono (by grind)) hk
  simp only [sample_val] at this
  exact this.mono (by grind)

/-- In numbers, for each part of a result: 0.0000271, 0.0000676, 0.000163, 0.0003784 and 0.0008650 for 16, 32, 64, 128 and 256 points, where the result itself can be as large as the number of points. -/
theorem error_parts {ω : Cplx K} (h : Principal 8 ω) {m : Nat} (h4 : 4 ≤ m) (h8 : m ≤ 8) (inv : Bool) (x w : Nat → Nat → Word) (hw : okTable inv (rows m) w = true) (i k : Nat) (hk : k < 2 ^ m) :
    let z := dft (2 ^ m) ((if inv then conj ω else ω) ^ 2 ^ (8 - m)) (fun j => (sampleVal x (2 ^ m * i + j) : Cplx K)) k
    let r := if m = 4 then 271 / 10000000 else if m = 5 then 676 / 10000000 else if m = 6 then 1630 / 10000000 else if m = 7 then 3784 / 10000000 else (8650 / 10000000 : K)
    mag (fval (fft m x w i k).1 - z.re) ≤ r ∧ mag (fval (fft m x w i k).2 - z.im) ≤ r := by
  have e := error h h4 h8 inv x w hw i k hk
  have : (m : K) * 2 ^ m * (85 / 24 * 2 ^ (-23 : Int)) ≤ if m = 4 then 271 / 10000000 else if m = 5 then 676 / 10000000 else if m = 6 then 1630 / 10000000 else if m = 7 then 3784 / 10000000 else (8650 / 10000000 : K) := by
    rw [e23]
    obtain rfl | rfl | rfl | rfl | rfl : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
    · rw [if_pos rfl, ← Semiring.ofNat_eq_natCast 4]; grind
    · rw [if_neg (by decide), if_pos rfl, ← Semiring.ofNat_eq_natCast 5]; grind
    · rw [if_neg (by decide), if_neg (by decide), if_pos rfl, ← Semiring.ofNat_eq_natCast 6]; grind
    · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl, ← Semiring.ofNat_eq_natCast 7]; grind
    · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), ← Semiring.ofNat_eq_natCast 8]; grind
  exact ⟨Std.le_trans e.re this, Std.le_trans e.im this⟩
end Vspa.Backend.Fft
