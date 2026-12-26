/-
The `half_fixed` load `ldHfx` without `bv_decide`: its leading-one cascade gives, for a nonzero
magnitude with the leading one at `k`, the pattern `ldForm b k` (`ldHfx_eq_ldForm`), whose
value is computed in `Nat` (`ldForm_toNat`). On it the store `stHfx` gives the input back
(`stHfx_ldForm`); a zero magnitude keeps only the sign (`ldHfx_zero`, `stHfx_sign_only`).
`stHfx_ldHfx` (Theorems.lean) and `ldHfx_canonical` (Bounds.lean) are built from these, so they
rest on the standard axioms only.
-/
import VspaModel.Arith.Ops

namespace Vspa.Arith

/-- Disjoint bit ranges: `or` is `+`. -/
theorem nat_or_eq_add (a b i : Nat) (ha : a % 2 ^ i = 0) (hb : b < 2 ^ i) : a ||| b = a + b := by
  have e : a = 2 ^ i * (a / 2 ^ i) := by
    have := Nat.div_add_mod a (2 ^ i); omega
  rw [e, ← Nat.two_pow_add_eq_or_of_lt hb]

theorem lt_of_testBit_false (M j : Nat) (hM : M < 2 ^ (j + 1)) (h : M.testBit j = false) : M < 2 ^ j := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases e : i = j
  · rw [e]; exact h
  · exact Nat.testBit_lt_two_pow <| Nat.lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) (by omega))

/-- The pattern `ldHfx` builds for a nonzero magnitude with its leading one at `k`. -/
def ldForm (b : BitVec 16) (k : Nat) : BitVec 32 :=
  ((b.setWidth 32 >>> 15) <<< 31) ||| ((BitVec.ofNat 32 k + 112#32) <<< 23) |||
    (((b.setWidth 32 &&& 0x7FFF#32) <<< (23#32 - BitVec.ofNat 32 k)) &&& 0x7FFFFF#32)

theorem m_toNat (b : BitVec 16) : (b.setWidth 32 &&& 0x7FFF#32).toNat = b.toNat % 2 ^ 15 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := b.isLt; omega),
    show (0x7FFF#32).toNat = 2 ^ 15 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem s_toNat (b : BitVec 16) : ((b.setWidth 32 >>> 15) <<< 31).toNat = b.toNat / 2 ^ 15 * 2 ^ 31 := by
  have := b.isLt
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32), Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have : b.toNat / 2 ^ 15 ≤ 1 := by omega
  omega

theorem ldForm_toNat (b : BitVec 16) (k : Nat) (hk : k ≤ 14)
    (hlo : 2 ^ k ≤ b.toNat % 2 ^ 15) (hhi : b.toNat % 2 ^ 15 < 2 ^ (k + 1)) :
    (ldForm b k).toNat = b.toNat / 2 ^ 15 * 2 ^ 31 + (k + 112) * 2 ^ 23 +
      (b.toNat % 2 ^ 15 * 2 ^ (23 - k) - 2 ^ 23) ∧
    2 ^ 23 ≤ b.toNat % 2 ^ 15 * 2 ^ (23 - k) ∧ b.toNat % 2 ^ 15 * 2 ^ (23 - k) < 2 ^ 24 := by
  have hb := b.isLt
  have hc : 2 ^ k * 2 ^ (23 - k) = 2 ^ 23 := by rw [← Nat.pow_add]; congr 1; omega
  have hc' : 2 ^ (k + 1) * 2 ^ (23 - k) = 2 ^ 24 := by rw [← Nat.pow_add]; congr 1; omega
  generalize hM : b.toNat % 2 ^ 15 = M at hlo hhi
  generalize hC : 2 ^ (23 - k) = C at hc hc'
  have hP1 : 2 ^ 23 ≤ M * C := by rw [← hc]; exact Nat.mul_le_mul_right _ hlo
  have hP2 : M * C < 2 ^ 24 := by rw [← hc']; exact Nat.mul_lt_mul_of_pos_right hhi (by
    have : 0 < 2 ^ k * C := by rw [hc]; decide
    exact Nat.pos_of_mul_pos_left this)
  refine ⟨?_, hP1, hP2⟩
  have hsh : (23#32 - BitVec.ofNat 32 k).toNat = 23 - k := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, show (23#32).toNat = 23 from rfl,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]
    omega
  have hF : (((b.setWidth 32 &&& 0x7FFF#32) <<< (23#32 - BitVec.ofNat 32 k)) &&& 0x7FFFFF#32).toNat =
      M * C - 2 ^ 23 := by
    rw [BitVec.toNat_and, BitVec.shiftLeft_eq', hsh, BitVec.toNat_shiftLeft, m_toNat, hM,
      Nat.shiftLeft_eq, hC, show (0x7FFFFF#32).toNat = 2 ^ 23 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hE : ((BitVec.ofNat 32 k + 112#32) <<< 23).toNat = (k + 112) * 2 ^ 23 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    simp only [BitVec.toNat_ofNat]
    omega
  unfold ldForm
  rw [BitVec.toNat_or, BitVec.toNat_or, s_toNat, hE, hF]
  have hs1 : b.toNat / 2 ^ 15 ≤ 1 := by omega
  rw [nat_or_eq_add (b.toNat / 2 ^ 15 * 2 ^ 31) ((k + 112) * 2 ^ 23) 31 (by omega) (by omega),
    nat_or_eq_add _ _ 23 (by omega) (by omega)]

theorem stHfx_ldForm (b : BitVec 16) (k : Nat) (hk : k ≤ 14)
    (hlo : 2 ^ k ≤ b.toNat % 2 ^ 15) (hhi : b.toNat % 2 ^ 15 < 2 ^ (k + 1)) :
    stHfx Cfg.manual (ldForm b k) = ⟨b⟩ := by
  obtain ⟨hR, hP1, hP2⟩ := ldForm_toNat b k hk hlo hhi
  have hb := b.isLt
  have hdiv : b.toNat % 2 ^ 15 * 2 ^ (23 - k) / 2 ^ (23 - k) = b.toNat % 2 ^ 15 :=
    Nat.mul_div_cancel _ (Nat.two_pow_pos _)
  generalize b.toNat % 2 ^ 15 * 2 ^ (23 - k) = P at hR hP1 hP2 hdiv
  generalize hr : ldForm b k = r at hR
  have he : (r >>> 23) &&& 0xFF#32 = BitVec.ofNat 32 (k + 112) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hR, show (0xFF#32).toNat = 2 ^ 8 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  have hsig : ((r &&& 0x7FFFFF#32) ||| 0x800000#32).toNat = P := by
    rw [BitVec.toNat_or, BitVec.toNat_and, hR, show (0x7FFFFF#32).toNat = 2 ^ 23 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0x800000#32).toNat = 2 ^ 23 by rfl, Nat.or_comm,
      nat_or_eq_add _ _ 23 (by omega) (by omega)]
    omega
  have hsh : (135#32 - BitVec.ofNat 32 (k + 112)).toNat = 23 - k := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, show (135#32).toNat = 135 from rfl,
      Nat.mod_eq_of_lt (by omega : k + 112 < 2 ^ 32)]
    omega
  have hmag : (((r &&& 0x7FFFFF#32) ||| 0x800000#32) >>> (135#32 - BitVec.ofNat 32 (k + 112))).toNat =
      b.toNat % 2 ^ 15 := by
    rw [BitVec.ushiftRight_eq', hsh, BitVec.toNat_ushiftRight, hsig, Nat.shiftRight_eq_div_pow, hdiv]
  have hmsb : r.msb = decide (b.toNat / 2 ^ 15 = 1) := by
    rw [BitVec.msb_eq_decide, hR]
    simp only [Nat.reduceSub]
    by_cases h : b.toNat / 2 ^ 15 = 1
    · simp only [h, decide_true, decide_eq_true_eq]; omega
    · simp only [h, decide_false, decide_eq_false_iff_not]; omega
  have hn127 : ¬ (127#32 ≤ BitVec.ofNat 32 (k + 112)) := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hn0 : ¬ (BitVec.ofNat 32 (k + 112) = 0#32) := by
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 112 < 2 ^ 32)] at this
    simp at this
  unfold stHfx
  simp only [Cfg.manual, Bool.false_and, Bool.not_false, Bool.and_true, he, if_neg hn127, if_neg hn0,
    hmsb, SM16.mk.injEq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_setWidth, hmag]
  by_cases h : b.toNat / 2 ^ 15 = 1
  · simp only [h, decide_true, if_true, show (0x8000#16).toNat = 2 ^ 15 from rfl]
    rw [Nat.mod_eq_of_lt (by omega : b.toNat % 2 ^ 15 < 2 ^ 16), nat_or_eq_add _ _ 15 (by omega) (by omega)]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false, show (0#16).toNat = 0 from rfl, Nat.zero_or]
    omega

/-- The leading-one cascade of `ldHfx`: a nonzero magnitude with its leading one at `k` gives
`ldForm b k`. -/
theorem ldHfx_eq_ldForm (b : BitVec 16) (hm : b.toNat % 2 ^ 15 ≠ 0) :
    ∃ k, k ≤ 14 ∧ 2 ^ k ≤ b.toNat % 2 ^ 15 ∧ b.toNat % 2 ^ 15 < 2 ^ (k + 1) ∧ ldHfx ⟨b⟩ = ldForm b k := by
  have hM : (b.setWidth 32 &&& 0x7FFF#32) ≠ 0#32 := fun h => hm (by rw [← m_toNat, h]; rfl)
  have ht : ∀ i, (b.setWidth 32 &&& 0x7FFF#32).getLsbD i = (b.toNat % 2 ^ 15).testBit i := fun i => by
    rw [← BitVec.testBit_toNat, m_toNat]
  have u15 : b.toNat % 2 ^ 15 < 2 ^ 15 := Nat.mod_lt _ (by decide)
  unfold ldHfx
  simp only [ht]
  rw [if_neg hM]
  generalize b.toNat % 2 ^ 15 = M at hm u15
  by_cases h14 : M.testBit 14 = true
  · rw [if_pos h14]; exact ⟨14, by omega, Nat.ge_two_pow_of_testBit h14, u15, rfl⟩
  rw [if_neg h14]
  have u14 := lt_of_testBit_false M 14 u15 (by simpa using h14)
  by_cases h13 : M.testBit 13 = true
  · rw [if_pos h13]; exact ⟨13, by omega, Nat.ge_two_pow_of_testBit h13, u14, rfl⟩
  rw [if_neg h13]
  have u13 := lt_of_testBit_false M 13 u14 (by simpa using h13)
  by_cases h12 : M.testBit 12 = true
  · rw [if_pos h12]; exact ⟨12, by omega, Nat.ge_two_pow_of_testBit h12, u13, rfl⟩
  rw [if_neg h12]
  have u12 := lt_of_testBit_false M 12 u13 (by simpa using h12)
  by_cases h11 : M.testBit 11 = true
  · rw [if_pos h11]; exact ⟨11, by omega, Nat.ge_two_pow_of_testBit h11, u12, rfl⟩
  rw [if_neg h11]
  have u11 := lt_of_testBit_false M 11 u12 (by simpa using h11)
  by_cases h10 : M.testBit 10 = true
  · rw [if_pos h10]; exact ⟨10, by omega, Nat.ge_two_pow_of_testBit h10, u11, rfl⟩
  rw [if_neg h10]
  have u10 := lt_of_testBit_false M 10 u11 (by simpa using h10)
  by_cases h9 : M.testBit 9 = true
  · rw [if_pos h9]; exact ⟨9, by omega, Nat.ge_two_pow_of_testBit h9, u10, rfl⟩
  rw [if_neg h9]
  have u9 := lt_of_testBit_false M 9 u10 (by simpa using h9)
  by_cases h8 : M.testBit 8 = true
  · rw [if_pos h8]; exact ⟨8, by omega, Nat.ge_two_pow_of_testBit h8, u9, rfl⟩
  rw [if_neg h8]
  have u8 := lt_of_testBit_false M 8 u9 (by simpa using h8)
  by_cases h7 : M.testBit 7 = true
  · rw [if_pos h7]; exact ⟨7, by omega, Nat.ge_two_pow_of_testBit h7, u8, rfl⟩
  rw [if_neg h7]
  have u7 := lt_of_testBit_false M 7 u8 (by simpa using h7)
  by_cases h6 : M.testBit 6 = true
  · rw [if_pos h6]; exact ⟨6, by omega, Nat.ge_two_pow_of_testBit h6, u7, rfl⟩
  rw [if_neg h6]
  have u6 := lt_of_testBit_false M 6 u7 (by simpa using h6)
  by_cases h5 : M.testBit 5 = true
  · rw [if_pos h5]; exact ⟨5, by omega, Nat.ge_two_pow_of_testBit h5, u6, rfl⟩
  rw [if_neg h5]
  have u5 := lt_of_testBit_false M 5 u6 (by simpa using h5)
  by_cases h4 : M.testBit 4 = true
  · rw [if_pos h4]; exact ⟨4, by omega, Nat.ge_two_pow_of_testBit h4, u5, rfl⟩
  rw [if_neg h4]
  have u4 := lt_of_testBit_false M 4 u5 (by simpa using h4)
  by_cases h3 : M.testBit 3 = true
  · rw [if_pos h3]; exact ⟨3, by omega, Nat.ge_two_pow_of_testBit h3, u4, rfl⟩
  rw [if_neg h3]
  have u3 := lt_of_testBit_false M 3 u4 (by simpa using h3)
  by_cases h2 : M.testBit 2 = true
  · rw [if_pos h2]; exact ⟨2, by omega, Nat.ge_two_pow_of_testBit h2, u3, rfl⟩
  rw [if_neg h2]
  have u2 := lt_of_testBit_false M 2 u3 (by simpa using h2)
  by_cases h1 : M.testBit 1 = true
  · rw [if_pos h1]; exact ⟨1, by omega, Nat.ge_two_pow_of_testBit h1, u2, rfl⟩
  rw [if_neg h1]
  have u1 := lt_of_testBit_false M 1 u2 (by simpa using h1)
  exact ⟨0, by omega, by simp only [Nat.pow_zero]; omega, u1, rfl⟩


/-- A zero magnitude: `ldHfx` is the sign bit alone. -/
theorem ldHfx_zero (b : BitVec 16) (hm : b.toNat % 2 ^ 15 = 0) :
    ldHfx ⟨b⟩ = (b.setWidth 32 >>> 15) <<< 31 := by
  have hM : (b.setWidth 32 &&& 0x7FFF#32) = 0#32 := BitVec.eq_of_toNat_eq (by rw [m_toNat, hm]; rfl)
  unfold ldHfx
  simp only
  rw [if_pos hM]

theorem stHfx_sign_only (b : BitVec 16) (hm : b.toNat % 2 ^ 15 = 0) :
    stHfx Cfg.manual ((b.setWidth 32 >>> 15) <<< 31) = ⟨b⟩ := by
  have hb := b.isLt
  have hS := s_toNat b
  generalize (b.setWidth 32 >>> 15) <<< 31 = r at hS
  have he : (r >>> 23) &&& 0xFF#32 = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hS, show (0xFF#32).toNat = 2 ^ 8 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    show _ = 0
    omega
  have hmsb : r.msb = decide (b.toNat / 2 ^ 15 = 1) := by
    rw [BitVec.msb_eq_decide, hS]
    simp only [Nat.reduceSub]
    by_cases h : b.toNat / 2 ^ 15 = 1
    · simp only [h, decide_true, decide_eq_true_eq]; omega
    · simp only [h, decide_false, decide_eq_false_iff_not]; omega
  have h127 : ¬ (127#32 ≤ (0#32 : BitVec 32)) := by decide
  unfold stHfx
  simp only [Cfg.manual, Bool.false_and, Bool.not_false, Bool.and_true, he, hmsb, SM16.mk.injEq,
    if_neg h127, if_true]
  apply BitVec.eq_of_toNat_eq
  by_cases h : b.toNat / 2 ^ 15 = 1
  · simp only [h, decide_true, if_true]
    show 2 ^ 15 ||| 0 = _
    rw [Nat.or_zero]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    show 0 ||| 0 = _
    rw [Nat.or_zero]
    omega

end Vspa.Arith
