/-
Facts about the AU arithmetic model. No `sorry`; statements we have not proved yet are
listed at the end as comments.
-/
import VspaModel.Arith.Ops
import VspaModel.Arith.LdHfx
import Std.Tactic.BVDecide

namespace Vspa.Arith

/-! ## Commutativity (every `Cfg`) -/

theorem mulExact_comm (x y : Exact) : mulExact x y = mulExact y x := by
  simp [mulExact, Bool.xor_comm, Nat.mul_comm, Int.add_comm]

theorem mulVal_comm (x y : Val) : mulVal x y = mulVal y x := by
  cases x <;> cases y <;> simp [mulVal, mulExact_comm, Bool.xor_comm]

/-- `smul` is commutative, bit for bit, in every configuration. -/
theorem smul_comm (cfg : Cfg) (a b : F32) : smul cfg a b = smul cfg b a := by
  simp [smul, mulVal_comm]

theorem addExact_comm (x y : Exact) : addExact x y = addExact y x := by
  simp only [addExact, Int.min_comm x.exp y.exp, Int.add_comm (x.alignedInt _), Bool.and_comm]

theorem addVal_comm (x y : Val) : addVal x y = addVal y x := by
  cases x <;> cases y <;> simp [addVal, addExact_comm] <;> grind

/-- `sadd` is commutative, bit for bit, in every configuration
(so the operand order of the final add in `smad`/`cmad` does not matter). -/
theorem sadd_comm (cfg : Cfg) (a b : F32) : sadd cfg a b = sadd cfg b a := by
  simp [sadd, addVal_comm]

/-! ## The sign bit in a product -/

/-- A decoded operand with its sign flipped. -/
def negVal : Val → Val
  | .nan => .nan
  | .inf s => .inf (!s)
  | .fin x => .fin { x with neg := !x.neg }

theorem mulVal_neg (x y : Val) : mulVal (negVal x) y = mulVal x (negVal y) := by
  cases x <;> cases y <;> simp [mulVal, negVal, mulExact]

theorem decode_fneg (cfg : Cfg) (a : F32) : decode cfg (fneg a) = negVal (decode cfg a) := by
  have h : (fneg a).toNat = (a.toNat + 2 ^ 31) % 2 ^ 32 := by
    have e : (fneg a).toNat = a.toNat ^^^ 2 ^ 31 := BitVec.toNat_xor ..
    have lo := Nat.xor_mod_two_pow (a := a.toNat) (b := 2 ^ 31) (n := 31)
    have hi := Nat.xor_div_two_pow (a := a.toNat) (b := 2 ^ 31) (n := 31)
    rw [Nat.mod_self, Nat.xor_zero] at lo
    rw [Nat.div_self (by decide)] at hi
    rw [e]
    generalize a.toNat ^^^ 2 ^ 31 = x at lo hi ⊢
    have ha : a.toNat < 2 ^ 32 := a.isLt
    have c : a.toNat / 2 ^ 31 = 0 ∨ a.toNat / 2 ^ 31 = 1 := by omega
    rcases c with c | c <;> rw [c] at hi
    · have hi : x / 2 ^ 31 = 1 := hi
      omega
    · have hi : x / 2 ^ 31 = 0 := hi
      omega
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have hn : F32.neg (fneg a) = !F32.neg a := by
    unfold F32.neg; rw [h]
    by_cases c : 2 ^ 31 ≤ a.toNat <;> simp [c] <;> omega
  have he : F32.expField (fneg a) = F32.expField a := by unfold F32.expField; rw [h]; omega
  have hf : F32.fracField (fneg a) = F32.fracField a := by unfold F32.fracField; rw [h]; omega
  unfold decode; rw [hn, he, hf]
  dsimp only
  split
  · split <;> rfl
  · split
    · split <;> rfl
    · rfl

/-- The sign may sit on either factor, bit for bit. -/
theorem smul_fneg (cfg : Cfg) (a b : F32) : smul cfg (fneg a) b = smul cfg a (fneg b) := by
  simp only [smul, decode_fneg, mulVal_neg]

/-! ## `half_fixed` store: saturation, sign, monotonicity, truncation -/

/-- Every input with |x| ≥ 1.0 and the sign bit clear stores as 0x7FFF = 1 − 2⁻¹⁵
(biased exponent ≥ 127 ⇔ |x| ≥ 1). -/
theorem stHfx_sat_pos (x : BitVec 32) (hs : x.msb = false) (he : 127#32 ≤ (x >>> 23) &&& 0xFF#32) :
    (stHfx Cfg.manual x).bits = 0x7FFF#16 := by
  simp only [stHfx, Cfg.manual] at *
  delta Vspa.F32 Vspa.Half at *
  bv_decide

/-- …and with the sign bit set as 0xFFFF = −(1 − 2⁻¹⁵). -/
theorem stHfx_sat_neg (x : BitVec 32) (hs : x.msb = true) (he : 127#32 ≤ (x >>> 23) &&& 0xFF#32) :
    (stHfx Cfg.manual x).bits = 0xFFFF#16 := by
  simp only [stHfx, Cfg.manual] at *
  delta Vspa.F32 Vspa.Half at *
  bv_decide

/-- In `Cfg.manual` the stored sign is the input sign, for every input (incl. ±0). -/
theorem stHfx_sign (x : BitVec 32) : (stHfx Cfg.manual x).bits.msb = x.msb := by
  simp only [stHfx, Cfg.manual]
  delta Vspa.F32 Vspa.Half at *
  bv_decide

/-- The store is monotone on non-negative inputs (for which the unsigned order of the
bit patterns is the order of the values). -/
theorem stHfx_mono (x y : BitVec 32) (hx : x.msb = false) (hy : y.msb = false) (h : x ≤ y) :
    (stHfx Cfg.manual x).bits ≤ (stHfx Cfg.manual y).bits := by
  simp only [stHfx, Cfg.manual] at *
  delta Vspa.F32 Vspa.Half at *
  bv_decide

/-- Truncation, bit-level: for 0 ≤ x < 1 the stored value, read back, is ≤ x.
(For non-negative fp32 patterns the unsigned order is the value order.) -/
theorem ldHfx_stHfx_le (x : BitVec 32) (hx : x.msb = false) (he : (x >>> 23) &&& 0xFF#32 < 127#32) :
    ldHfx (stHfx Cfg.manual x) ≤ x := by
  simp only [stHfx, ldHfx, Cfg.manual] at *
  delta Vspa.F32 Vspa.Half at *
  bv_decide

/-- …and less than one step (2⁻¹⁵) below x: `x < ld(st x + 1 LSB)` whenever the
store did not saturate. -/
theorem lt_ldHfx_stHfx_succ (x : BitVec 32) (hx : x.msb = false)
    (hst : (stHfx Cfg.manual x).bits < 0x7FFF#16) :
    x < ldHfx ⟨(stHfx Cfg.manual x).bits + 1#16⟩ := by
  simp only [stHfx, ldHfx, Cfg.manual] at *
  delta Vspa.F32 Vspa.Half at *
  bv_decide

/-- Every SM16 value survives load (to fp32) and store (back to SM16), including −0.
Structural (LdHfx.lean): standard axioms only. -/
theorem stHfx_ldHfx (h : SM16) : stHfx Cfg.manual (ldHfx h) = h := by
  obtain ⟨b⟩ := h
  by_cases hm : b.toNat % 2 ^ 15 = 0
  · rw [ldHfx_zero b hm, stHfx_sign_only b hm]
  · obtain ⟨k, hk, hlo, hhi, e⟩ := ldHfx_eq_ldForm b hm
    rw [e, stHfx_ldForm b k hk hlo hhi]

/-- Same in the IEEE configuration (`ldHfx` never produces exponent 255). -/
theorem stHfx_ldHfx_ieee (h : SM16) : stHfx Cfg.ieee (ldHfx h) = h := by
  obtain ⟨b⟩ := h
  simp only [stHfx, ldHfx, Cfg.ieee, SM16.mk.injEq]
  delta Vspa.F32 Vspa.Half at *
  bv_decide

/-! ## SM16 ⇄ Q15 (manual 02 §3.3.1, Table 9) -/

/-- Q15 → SM16 → Q15 is the identity except for −32768 (0x8000), which saturates to −32767. -/
theorem q15_sm16_q15 (b : BitVec 16) :
    sm16ToQ15Bits (q15ToSm16Bits b) = if b = 0x8000#16 then 0x8001#16 else b := by
  simp only [q15ToSm16Bits, sm16ToQ15Bits]
  bv_decide

/-- SM16 → Q15 → SM16 is the identity except for −0 (0x8000), which becomes +0. -/
theorem sm16_q15_sm16 (b : BitVec 16) :
    q15ToSm16Bits (sm16ToQ15Bits b) = if b = 0x8000#16 then 0#16 else b := by
  simp only [q15ToSm16Bits, sm16ToQ15Bits]
  bv_decide

/-- The two encodings agree exactly on the non-negative half (0x0000‥0x7FFF). -/
theorem q15_sm16_nonneg (b : BitVec 16) (h : b.msb = false) : q15ToSm16Bits b = b := by
  simp only [q15ToSm16Bits]
  bv_decide

/-- Why the encodings must not be mixed: the Q15 pattern
0xFFFF (−2⁻¹⁵) read as SM16 is −(1 − 2⁻¹⁵), full scale instead of one LSB. -/
theorem q15_misread_as_sm16 : ldHfx ⟨(0xFFFF#16 : Half)⟩ = 0xbf7ffe00#32 := by decide

/-! ## Rounding is invariant under re-scaling; `rmad` with c = +0 -/

/-- `log2 (m · 2^k) = log2 m + k`. -/
theorem log2_mul_pow (m k : Nat) (hm : m ≠ 0) : Nat.log2 (m * 2 ^ k) = Nat.log2 m + k := by
  have h1 := Nat.log2_self_le hm
  have h2 := (Nat.lt_log2_self (n := m))
  rw [Nat.log2_eq_iff (Nat.mul_ne_zero hm (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide))))]
  constructor
  · rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ h1
  · rw [show Nat.log2 m + k + 1 = (Nat.log2 m + 1) + k by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide))

/-- Shifting the significand left and the exponent down does not change the truncation. -/
theorem scaleTrunc_mul_pow (m k : Nat) (d : Int) :
    scaleTrunc (m * 2 ^ k) (d - k) = scaleTrunc m d := by
  unfold scaleTrunc
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  by_cases hd : 0 ≤ d
  · by_cases hdk : 0 ≤ d - k
    · simp only [hd, hdk, if_true]
      rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
    · simp only [hd, hdk, if_true, if_false]
      have hk : (2 : Nat) ^ k = 2 ^ d.toNat * 2 ^ (-(d - k)).toNat := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hk, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
  · have hdk : ¬ 0 ≤ d - k := by omega
    simp only [hd, hdk, if_false]
    have : (-(d - k)).toNat = k + (-d).toNat := by omega
    rw [this, Nat.pow_add, Nat.mul_comm m, Nat.mul_div_mul_left m _ (Nat.pow_pos (by decide))]


/-- `roundEnc` depends on the exact value only, not on its representation. -/
theorem roundEnc_mul_pow (cfg : Cfg) (n : Bool) (m k : Nat) (e : Int) (hm : m ≠ 0) :
    roundEnc cfg ⟨n, m * 2 ^ k, e - k⟩ = roundEnc cfg ⟨n, m, e⟩ := by
  have hmk : m * 2 ^ k ≠ 0 := Nat.mul_ne_zero hm (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide)))
  have hE : e - k + ((Nat.log2 (m * 2 ^ k) : Nat) : Int) = e + (Nat.log2 m : Int) := by
    rw [log2_mul_pow m k hm]; push_cast; omega
  have hs : scaleTrunc (m * 2 ^ k) (e - k + 149) = scaleTrunc m (e + 149) := by
    rw [show e - k + 149 = (e + 149) - k by omega]; exact scaleTrunc_mul_pow _ _ _
  have hn : scaleTrunc (m * 2 ^ k) (23 - (Nat.log2 (m * 2 ^ k) : Int))
      = scaleTrunc m (23 - (Nat.log2 m : Int)) := by
    rw [log2_mul_pow m k hm, show (23 : Int) - ((m.log2 + k : Nat) : Int) = (23 - m.log2) - k by omega]
    exact scaleTrunc_mul_pow _ _ _
  simp only [roundEnc, hm, hmk, if_false, hE, hs, hn]

/-- Reassembling the fields of a pattern gives the pattern back. -/
theorem F32.mk_fields (x : F32) : F32.mk (F32.neg x) (F32.expField x) (F32.fracField x) = x := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  simp only [F32.mk, F32.neg, F32.expField, F32.fracField, BitVec.toNat_ofNat]
  simp only [Nat.reducePow]
  by_cases h : 2147483648 ≤ x.toNat <;> simp [h] <;> omega

/-- In `Cfg.manual`, rounding the decoded value of a pattern with a non-zero exponent field
gives the pattern back, unless it is an exponent-255 pattern above 2^128 (which saturates). -/
theorem roundEnc_decode_normal (x : F32) (he : F32.expField x ≠ 0)
    (h255 : F32.expField x = 255 → F32.fracField x = 0) :
    roundEnc Cfg.manual ⟨F32.neg x, 2 ^ 23 + F32.fracField x, (F32.expField x : Int) - 150⟩ = x := by
  have hf : F32.fracField x < 2 ^ 23 := Nat.mod_lt _ (by decide)
  have he' : F32.expField x < 256 := Nat.mod_lt _ (by decide)
  have hl : Nat.log2 (2 ^ 23 + F32.fracField x) = 23 := by
    rw [Nat.log2_eq_iff (by omega)]; omega
  have hm : 2 ^ 23 + F32.fracField x ≠ 0 := by omega
  conv => rhs; rw [← F32.mk_fields x]
  simp only [roundEnc, hm, hl, if_false, Cfg.ovfPattern, Cfg.manual, scaleTrunc]
  simp only [Bool.false_eq_true, if_false]
  split
  · have h1 : F32.expField x = 255 := by omega
    rw [h1, h255 h1]
  · split
    · omega
    · have h1 : ((F32.expField x : Int) - 150 + ((23 : Nat) : Int) + 127).toNat = F32.expField x := by
        omega
      have h2 : (23 : Int) - ((23 : Nat) : Int) = 0 := by decide
      rw [h1, h2]
      generalize F32.fracField x = f
      simp [Nat.add_sub_cancel_left]


theorem decode_manual (x : F32) :
    decode Cfg.manual x =
      if F32.expField x = 0 then .fin ⟨F32.neg x, 0, 0⟩
      else .fin ⟨F32.neg x, 2 ^ 23 + F32.fracField x, (F32.expField x : Int) - 150⟩ := by
  simp [decode, Cfg.manual]

/-- Adding +0 in `Cfg.manual` returns the other operand, except that every pattern with
exponent field 0 (±0 and the unsupported subnormals) becomes +0. (Exponent-255 patterns
with a fraction are excluded: they saturate.) -/
theorem sadd_posZero (p : F32) (h255 : F32.expField p = 255 → F32.fracField p = 0) :
    sadd Cfg.manual 0#32 p = if F32.expField p = 0 then 0#32 else p := by
  have h0 : decode Cfg.manual 0#32 = .fin ⟨false, 0, 0⟩ := by decide
  simp only [sadd, h0, decode_manual]
  split
  · simp only [addVal, encVal, addExact, Exact.alignedInt]
    simp
    decide
  · rename_i he
    simp only [addVal, encVal, addExact, Exact.alignedInt]
    generalize hk : (((F32.expField p : Int) - 150) - min 0 ((F32.expField p : Int) - 150)).toNat = k
    have hemin : min 0 ((F32.expField p : Int) - 150) = ((F32.expField p : Int) - 150) - k := by omega
    have hM : (2 ^ 23 + F32.fracField p) <<< k ≠ 0 := by
      rw [Nat.shiftLeft_eq]; exact Nat.mul_ne_zero (by omega) (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide)))
    rw [hemin]
    simp only [Nat.zero_shiftLeft, Int.natCast_zero, Int.neg_zero, Bool.false_eq_true, if_false, Int.zero_add]
    have key : roundEnc Cfg.manual
        ⟨F32.neg p, (2 ^ 23 + F32.fracField p) <<< k, (F32.expField p : Int) - 150 - k⟩ = p := by
      rw [Nat.shiftLeft_eq, roundEnc_mul_pow _ _ _ _ _ (by omega)]
      exact roundEnc_decode_normal p he h255
    generalize (2 ^ 23 + F32.fracField p) <<< k = M at hM key ⊢
    cases hn : F32.neg p <;> rw [hn] at key <;> simp only [Bool.false_eq_true, if_true, if_false]
    · rw [if_neg (by omega)]
      have hd : decide ((M : Int) < 0) = false := by simp
      rw [hd, Int.natAbs_natCast]; exact key
    · rw [if_neg (by omega)]
      have hd : decide (-(M : Int) < 0) = true := by simp; omega
      rw [hd, Int.natAbs_neg, Int.natAbs_natCast]; exact key

theorem F32.expField_mk (n : Bool) (e f : Nat) : F32.expField (F32.mk n e f) = e % 256 := by
  simp only [F32.expField, F32.mk, BitVec.toNat_ofNat, Nat.reducePow]
  have := Nat.mod_lt e (show 0 < 256 by decide)
  have := Nat.mod_lt f (show 0 < 8388608 by decide)
  cases n <;> simp <;> omega

theorem F32.fracField_mk (n : Bool) (e f : Nat) : F32.fracField (F32.mk n e f) = f % 2 ^ 23 := by
  simp only [F32.fracField, F32.mk, BitVec.toNat_ofNat, Nat.reducePow]
  have := Nat.mod_lt e (show 0 < 256 by decide)
  have := Nat.mod_lt f (show 0 < 8388608 by decide)
  cases n <;> simp <;> omega

/-- `Cfg.manual` produces only canonical patterns: exponent field 0 means ±0 (no subnormals)
and exponent field 255 means exactly ±2^128 (the saturation value). -/
theorem roundEnc_manual_canonical (x : Exact) :
    (F32.expField (roundEnc Cfg.manual x) = 0 → F32.fracField (roundEnc Cfg.manual x) = 0) ∧
    (F32.expField (roundEnc Cfg.manual x) = 255 → F32.fracField (roundEnc Cfg.manual x) = 0) := by
  unfold roundEnc
  simp only [Cfg.manual, Cfg.ovfPattern, Bool.false_eq_true, if_false]
  split
  · simp [F32.fracField_mk]
  · split
    · simp [F32.fracField_mk]
    · split
      · simp [F32.fracField_mk]
      · rw [F32.expField_mk]; constructor <;> omega

theorem smul_manual_canonical (a b : F32) :
    (F32.expField (smul Cfg.manual a b) = 0 → F32.fracField (smul Cfg.manual a b) = 0) ∧
    (F32.expField (smul Cfg.manual a b) = 255 → F32.fracField (smul Cfg.manual a b) = 0) := by
  simp only [smul, decode_manual]
  split <;> split <;> exact roundEnc_manual_canonical _

/-- `rmad` with c = +0 is the truncated product, except that a −0 product becomes +0. -/
theorem smad_posZero (a b : F32) :
    smad Cfg.manual a b 0#32 =
      if smul Cfg.manual a b = 0x80000000#32 then 0#32 else smul Cfg.manual a b := by
  have ⟨hns, h255⟩ := smul_manual_canonical a b
  simp only [smad, sadd_posZero _ h255]
  generalize smul Cfg.manual a b = p at hns h255 ⊢
  by_cases he : F32.expField p = 0
  · have hf := hns he
    have hp : p = F32.mk (F32.neg p) 0 0 := by
      conv => lhs; rw [← F32.mk_fields p]
      rw [he, hf]
    rw [if_pos he]
    cases hn : F32.neg p <;> rw [hn] at hp <;> subst hp <;> decide
  · rw [if_neg he]
    split
    · rename_i h; subst h; exact absurd (by decide) he
    · rfl

/-! ## Not yet proved (stated for the record, checked by tests only)

* (Proved since round 2, in `Bounds.lean`: end-to-end |round x| ≤ |x| and the 1-ulp bound.)
* `ldHfx h = roundEnc cfg ⟨sign h, mag h, -15⟩` for all h (checked exhaustively by
  `vspa-eval --selftest`).
* (Proved in round 3, `LaneLemmas.lean`: `cmad_one_zero`, `smul_mono`, `smul_mono_right`.)
-/

end Vspa.Arith
