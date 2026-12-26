/-
Where the data memory ends (docs/PROOFS.md).

The models give every address its own place. The chip has 32 KiB, and `Vspa.Backend.St.addr` counts modulo 2^31. So a theorem about a
region or a stack beyond the memory would say something about no chip. The last theorems have this premise, and a generated file proves it by evaluation.
-/
import VspaModel.Target
import VspaModel.Pack.ProgPanic
import VspaModel.Backend.InData

namespace Vspa.Pack.ProgPacked

/-- **All that the program touches lies in the data memory**: the region `Gd` with the message, the reply and all other data, and the
stack from below up to its limit and what `rattle_panic` may use behind it. That the stack keeps to its limit is `Room`, a premise of its own. -/
structure InDataMemory (Gd : Nat → Bool) (lim : Word) : Prop where
  region : ∀ x, Gd x = true → x < Target.dataHalves
  stack : lim.toNat + Prg.stackReserve ≤ Target.dataHalves

theorem InDataMemory.small {Gd : Nat → Bool} {lim : Word} (h : InDataMemory Gd lim) : Backend.Small Gd lim :=
  ⟨h.region, Nat.le_trans (Nat.le_add_right _ _) h.stack⟩

/-- The last word of the address space is none of it. -/
theorem InDataMemory.last {Gd : Nat → Bool} {lim : Word} (h : InDataMemory Gd lim) : Gd (2 ^ 31 - 2) = false := by
  cases hg : Gd (2 ^ 31 - 2) with
  | false => rfl
  | true => exact absurd (h.region _ hg) (by decide)

end Vspa.Pack.ProgPacked
