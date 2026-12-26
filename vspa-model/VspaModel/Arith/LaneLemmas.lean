/-
Lane lemmas for kernel proofs over `Vspa.Arith.Lane` (stage B): small, composable facts about
`rmad`/`cmad`/`wrHfx` that the machine-level proofs (`VspaModel/Machine`) cite.
All under `Cfg.manual`, the ISS-verified semantics.
-/
import VspaModel.Arith.Lane

namespace Vspa.Arith

/-! ## Zeros -/

/-- A zero product keeps the sign xor: `x · (+0) = ±0` with the sign of `x`. -/
theorem smul_posZero (x : F32) : smul Cfg.manual x 0#32 = F32.mk (F32.neg x) 0 0 := by
  have h0 : decodeM 0#32 = ⟨false, 0, 0⟩ := by decide
  have hn : (decodeM x).neg = F32.neg x := by unfold decodeM; split <;> rfl
  rw [smul_eq_roundEnc, h0]
  simp [mulExact, roundEnc, hn]

/-- Adding a signed zero on the left of a canonical pattern. -/
theorem sadd_zero_left (s : Bool) (p : F32) (hp : Canonical p) :
    sadd Cfg.manual (F32.mk s 0 0) p =
      if F32.expField p = 0 then F32.mk (s && F32.neg p) 0 0 else p := by
  cases s
  · have : F32.mk false 0 0 = 0#32 := by decide
    rw [this, sadd_posZero p hp.2]
    split
    · simp; decide
    · rfl
  · have : F32.mk true 0 0 = 0x80000000#32 := by decide
    rw [this, sadd_negZero p hp]
    split
    · rename_i he
      simp only [Bool.true_and]
      exact mk_zero_of_exp0 p he (hp.1 he)
    · rfl

theorem canonical_mk_zero (s : Bool) : Canonical (F32.mk s 0 0) := by
  simp [Canonical, F32.expField_mk, F32.fracField_mk]

/-- `z x` = `x` with −0 (and every exponent-0 pattern) replaced by +0. -/
def zcanon (x : F32) : F32 := if F32.expField x = 0 then 0#32 else x

/-- `cmad` with `b = 1 + 0j` and `c = 0 + 0j` returns `a`, except that zero parts become +0. -/
theorem cmad_one_zero (ar ai : F32) (hr : Canonical ar) (hi : Canonical ai) :
    cmad Cfg.manual (ar, ai) (0x3f800000#32, 0#32) (0#32, 0#32) = (zcanon ar, zcanon ai) := by
  simp only [cmad, Prod.mk.injEq]
  rw [smul_one ar hr, smul_one ai hi, smul_posZero, smul_posZero]
  constructor
  · rw [sadd_comm Cfg.manual ar, sadd_zero_left _ _ hr]
    split
    · rename_i he
      rw [sadd_posZero _ (canonical_mk_zero _).2, zcanon, if_pos he, F32.expField_mk]; rfl
    · rw [sadd_posZero _ hr.2, zcanon]
  · rw [sadd_zero_left _ _ hi]
    split
    · rename_i he
      rw [sadd_posZero _ (canonical_mk_zero _).2, zcanon, if_pos he, F32.expField_mk]; rfl
    · rw [sadd_posZero _ hi.2, zcanon]

/-! ## Monotonicity of rounding and of `smul` -/

/-- Magnitude bits of a pattern (sign cleared). For canonical patterns their order is the
order of the absolute values. -/
def F32.magBits (x : F32) : Nat := x.toNat % 2 ^ 31

theorem F32.magBits_mk (n : Bool) (e f : Nat) :
    F32.magBits (F32.mk n e f) = e % 256 * 2 ^ 23 + f % 2 ^ 23 := by
  simp only [F32.magBits, F32.mk, BitVec.toNat_ofNat, Nat.reducePow]
  have := Nat.mod_lt e (show 0 < 256 by decide)
  have := Nat.mod_lt f (show 0 < 8388608 by decide)
  cases n <;> simp <;> omega

theorem log2_mono {a b : Nat} (ha : a ≠ 0) (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  have hb : b ≠ 0 := by omega
  rw [Nat.le_log2 hb]
  exact Nat.le_trans (Nat.log2_self_le ha) h

theorem scaleTrunc_mono {a b : Nat} (d : Int) (h : a ≤ b) : scaleTrunc a d ≤ scaleTrunc b d := by
  unfold scaleTrunc
  split
  · simp only [Nat.shiftLeft_eq]; exact Nat.mul_le_mul_right _ h
  · simp only [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right h

/-- The magnitude bits of a rounded value, by regime. -/
theorem magBits_roundEnc (x : Exact) :
    F32.magBits (roundEnc Cfg.manual x) =
      if x.mag = 0 then 0
      else if x.exp + (Nat.log2 x.mag : Int) > 127 then 255 * 2 ^ 23
      else if x.exp + (Nat.log2 x.mag : Int) < -126 then 0
      else (x.exp + (Nat.log2 x.mag : Int) + 127).toNat * 2 ^ 23
        + (scaleTrunc x.mag (23 - (Nat.log2 x.mag : Int)) - 2 ^ 23) := by
  by_cases hm : x.mag = 0
  · simp [roundEnc, hm, F32.magBits_mk]
  by_cases hhi : x.exp + (Nat.log2 x.mag : Int) > 127
  · simp [roundEnc, hm, hhi, Cfg.ovfPattern, Cfg.manual, F32.magBits_mk]
  by_cases hlo : x.exp + (Nat.log2 x.mag : Int) < -126
  · simp [roundEnc, hm, hhi, hlo, Cfg.manual, F32.magBits_mk]
  rw [(decodeM_roundEnc_normal x hm hhi hlo).1, F32.magBits_mk]
  simp only [hm, hhi, hlo, if_false]
  have ⟨s1, s2⟩ := scaleTrunc_norm x.mag hm
  generalize scaleTrunc x.mag (23 - (Nat.log2 x.mag : Int)) = s at s1 s2 ⊢
  simp only [Nat.reducePow] at s1 s2 ⊢
  have : (x.exp + (Nat.log2 x.mag : Int) + 127).toNat < 256 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]


/-- **Rounding is monotone**: `|x| ≤ |y|` implies that the rounded magnitudes are ordered
(as magnitude bits, which for canonical patterns is the value order). -/
theorem roundEnc_mono (x y : Exact) (h : x.absLe y) :
    F32.magBits (roundEnc Cfg.manual x) ≤ F32.magBits (roundEnc Cfg.manual y) := by
  rw [magBits_roundEnc, magBits_roundEnc]
  unfold Exact.absLe at h
  generalize hb : min x.exp y.exp = b at h
  generalize hkx : (x.exp - b).toNat = kx at h
  generalize hky : (y.exp - b).toNat = ky at h
  by_cases hx : x.mag = 0
  · simp [hx]
  have hpx : 0 < 2 ^ kx := Nat.pow_pos (by decide)
  have hpy : 0 < 2 ^ ky := Nat.pow_pos (by decide)
  have hy : y.mag ≠ 0 := by
    intro hy; rw [hy, Nat.zero_mul] at h
    have h0 : x.mag * 2 ^ kx = 0 := by omega
    rcases Nat.mul_eq_zero.mp h0 with h1 | h1
    · exact hx h1
    · omega
  have hX : x.mag * 2 ^ kx ≠ 0 := Nat.mul_ne_zero hx (by omega)
  have hl := log2_mono hX h
  rw [log2_mul_pow _ _ hx, log2_mul_pow _ _ hy] at hl
  have hE : x.exp + (Nat.log2 x.mag : Int) ≤ y.exp + (Nat.log2 y.mag : Int) := by omega
  have ⟨sx1, sx2⟩ := scaleTrunc_norm x.mag hx
  have ⟨sy1, sy2⟩ := scaleTrunc_norm y.mag hy
  -- equal exponents: compare the significands at a common shift
  have hsig : x.exp + (Nat.log2 x.mag : Int) = y.exp + (Nat.log2 y.mag : Int) →
      scaleTrunc x.mag (23 - (Nat.log2 x.mag : Int)) ≤ scaleTrunc y.mag (23 - (Nat.log2 y.mag : Int)) := by
    intro heq
    rw [← scaleTrunc_mul_pow x.mag kx, ← scaleTrunc_mul_pow y.mag ky]
    have : (23 - (Nat.log2 x.mag : Int)) - kx = (23 - (Nat.log2 y.mag : Int)) - ky := by omega
    rw [this]
    exact scaleTrunc_mono _ h
  simp only [hx, hy, if_false]
  generalize scaleTrunc x.mag (23 - (Nat.log2 x.mag : Int)) = sx at sx1 sx2 hsig
  generalize scaleTrunc y.mag (23 - (Nat.log2 y.mag : Int)) = sy at sy1 sy2 hsig
  simp only [Nat.reducePow] at *
  split <;> split <;> (try split) <;> (try split) <;> omega


theorem mulExact_absLe (x y c : Exact) (h : x.absLe y) :
    (mulExact x c).absLe (mulExact y c) := by
  unfold Exact.absLe at *
  simp only [mulExact]
  have e1 : (x.exp + c.exp - min (x.exp + c.exp) (y.exp + c.exp)).toNat
      = (x.exp - min x.exp y.exp).toNat := by omega
  have e2 : (y.exp + c.exp - min (x.exp + c.exp) (y.exp + c.exp)).toNat
      = (y.exp - min x.exp y.exp).toNat := by omega
  rw [e1, e2, Nat.mul_right_comm x.mag, Nat.mul_right_comm y.mag]
  exact Nat.mul_le_mul_right _ h

/-- **`smul` is monotone** in its first operand: `|a₁| ≤ |a₂|` (decoded values) implies
`|smul a₁ b| ≤ |smul a₂ b|` (as magnitude bits; the outputs are canonical). -/
theorem smul_mono (a₁ a₂ b : F32) (h : (decodeM a₁).absLe (decodeM a₂)) :
    F32.magBits (smul Cfg.manual a₁ b) ≤ F32.magBits (smul Cfg.manual a₂ b) := by
  rw [smul_eq_roundEnc, smul_eq_roundEnc]
  exact roundEnc_mono _ _ (mulExact_absLe _ _ _ h)

/-- …and in its second operand. -/
theorem smul_mono_right (a b₁ b₂ : F32) (h : (decodeM b₁).absLe (decodeM b₂)) :
    F32.magBits (smul Cfg.manual a b₁) ≤ F32.magBits (smul Cfg.manual a b₂) := by
  rw [smul_comm _ a, smul_comm _ a]; exact smul_mono _ _ _ h

end Vspa.Arith
