/-
`copyWord` exactly: the AU copy `hfx(x · 1 + 0)` is the identity on half-fixed halfwords except
that −0 (`0x8000`) becomes +0 (+0 + −0 = +0 in the adder).
-/
import VspaModel.Proofs.Copy
import VspaModel.Arith.Theorems
import VspaModel.Arith.LaneLemmas

namespace Vspa.Proofs

open Vspa Vspa.Arith Vspa.Machine
open Vspa.Arith.Lane (Prec srcConv wrConv one zero rmad)

/-! ## Half-fixed halfwords and the type converter -/

def hfx (x : F32) : BitVec 16 := (stHfx Cfg.manual x).bits
def unh (h : BitVec 16) : F32 := ldHfx ⟨h⟩

theorem srcConv_hf (h : BitVec 16) : srcConv .halfFixed (h.setWidth 32) = unh h := by
  simp [srcConv, unh, BitVec.setWidth_setWidth_of_le]

theorem wrConv_hf (v : Word) : (wrConv .halfFixed v).setWidth 16 = hfx v := by
  simp [wrConv, hfx, BitVec.setWidth_setWidth_of_le]

theorem lo_hi (x : Word) :
    (x.setWidth 16).setWidth 32 ||| (((x >>> 16).setWidth 16).setWidth 32 <<< 16) = x := by
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight]
  by_cases h : i < 16
  · simp [h]
    rw [BitVec.getLsbD_eq_getElem hi]
  · simp [h]
    have e : 16 + (i - 16) = i := by omega
    simp [show i - 16 < 16 by omega, e]
    exact BitVec.getLsbD_eq_getElem hi

theorem bit29_q : ∀ q : Fin 15, ((BitVec.ofNat 32 q.val + 112#32) <<< 23).getLsbD 29 = true := by decide

theorem ite_le14 {c : Prop} [Decidable c] (a b : BitVec 32) (ha : a.toNat ≤ 14) (hb : b.toNat ≤ 14) :
    (if c then a else b).toNat ≤ 14 := by split <;> assumption

theorem ldHfx_bit29 (h : BitVec 16) (hm : h.setWidth 32 &&& 0x7FFF#32 ≠ 0#32) :
    (ldHfx ⟨h⟩).getLsbD 29 = true := by
  unfold ldHfx
  rw [if_neg hm]
  generalize hP : (if (h.setWidth 32 &&& 0x7FFF#32).getLsbD 14 = true then (14 : BitVec 32) else _) = p
  have hp : p.toNat ≤ 14 := by
    rw [← hP]
    repeat (first | apply ite_le14 | decide)
  have := bit29_q ⟨p.toNat, by omega⟩
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, this]
  simp

theorem expField_ne (x : F32) (h : x.getLsbD 29 = true) : F32.expField x ≠ 0 := by
  unfold F32.expField
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq] at h
  simp at h
  omega

/-- −0 flushed to +0. -/
def flush0 (h : BitVec 16) : BitVec 16 := if h = 0x8000#16 then 0#16 else h

theorem cpHalf_eq (h : BitVec 16) : cpHalf h = flush0 h := by
  unfold cpHalf flush0
  rw [srcConv_hf, wrConv_hf]
  have hc : Canonical (unh h) := ldHfx_canonical ⟨h⟩
  have e1 : rmad (unh h) one zero = sadd Cfg.manual (F32.mk false 0 0) (unh h) := by
    show sadd Cfg.manual zero (smul Cfg.manual (unh h) 0x3f800000#32) = _
    rw [smul_one _ hc]
    rfl
  rw [e1, sadd_zero_left false _ hc]
  by_cases hm : h.setWidth 32 &&& 0x7FFF#32 = 0#32
  · have h1 := congrArg BitVec.toNat hm
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
    have := h.isLt
    rw [Nat.mod_eq_of_lt (by omega : h.toNat < 2 ^ 32), show (32767 : Nat) % 2 ^ 32 = 2 ^ 15 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod] at h1
    have : h.toNat = 0 ∨ h.toNat = 32768 := by omega
    rcases this with e | e
    · have : h = 0#16 := BitVec.eq_of_toNat_eq (by simp [e])
      subst this; decide
    · have : h = 0x8000#16 := BitVec.eq_of_toNat_eq (by simp [e])
      subst this; decide
  · rw [if_neg (expField_ne (unh h) (ldHfx_bit29 h hm))]
    have hne : h ≠ 0x8000#16 := by intro e; subst e; exact hm (by decide)
    rw [if_neg hne]
    exact congrArg SM16.bits (stHfx_ldHfx ⟨h⟩)

/-- **`copyWord` exactly**: both halfwords pass, −0 becomes +0. -/
theorem copyWord_eq (w : Word) :
    copyWord w = (flush0 (w.setWidth 16)).setWidth 32 ||| ((flush0 ((w >>> 16).setWidth 16)).setWidth 32 <<< 16) := by
  unfold copyWord
  rw [cpHalf_eq, cpHalf_eq]

/-- Without −0 halfwords the copy is the identity. -/
theorem copyWord_id (w : Word) (hlo : w.setWidth 16 ≠ 0x8000#16) (hhi : (w >>> 16).setWidth 16 ≠ 0x8000#16) :
    copyWord w = w := by
  rw [copyWord_eq]
  unfold flush0
  rw [if_neg hlo, if_neg hhi]
  exact lo_hi w

end Vspa.Proofs
