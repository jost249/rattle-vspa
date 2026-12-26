/-
What the chip's data memory asks of a program whose addresses live halved in `a` registers (docs/REGALLOC.md, part 4).

A step of an address register leaves the low `Target.addrBits` bits of the sum (`St.stepA`). So a home that steps stays half of its address only if the address is a place
of the data memory, and `Small` says that of all that the program touches.
-/
import VspaModel.Target
import VspaModel.Backend.Scalar

namespace Vspa.Backend

/-- Every half-word of the guard `Gd` is one of the data memory. -/
def InData (Gd : Nat → Bool) : Prop := ∀ x, Gd x = true → x < Target.dataHalves

/-- **The guard and the stack lie in the data memory.** -/
structure Small (Gd : Nat → Bool) (lim : Word) : Prop where
  guard : InData Gd
  lim : lim.toNat ≤ Target.dataHalves

/-- **A step from a place in the data memory** keeps `a` half of the address: and the sum is far below 2 ^ `Target.addrBits`. -/
theorem Halves.step {a p : Word} (h : Halves a p) (hp : p.toNat / 2 < Target.dataHalves) {k : Nat} (hk : k ≤ 2) :
    Halves (stepA a k) (p + BitVec.ofNat 32 (2 * k)) := by
  have h1 : p.toNat / 2 < 0x4000 := hp
  have := p.isLt
  -- all that is needed of the width
  have h2 : 0x4002 ≤ 2 ^ Target.addrBits := by decide
  have h3 : 2 ^ Target.addrBits ∣ 2 ^ 31 := by decide
  unfold Halves at h ⊢
  have key : (stepA a k).toNat = p.toNat / 2 + k := by
    unfold stepA
    generalize 2 ^ Target.addrBits = w at h2 h3 ⊢
    have e : (a + BitVec.ofNat 32 k).toNat % w = p.toNat / 2 + k := by
      rw [← Nat.mod_mod_of_dvd _ h3, show (a + BitVec.ofNat 32 k).toNat % 2 ^ 31 = p.toNat / 2 + k by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
      exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_ofNat, e]; omega
  rw [key]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

end Vspa.Backend
