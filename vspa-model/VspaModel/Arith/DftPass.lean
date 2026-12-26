/-
The butterfly network in pieces: `stages` does stages `s0` to `s0 + d - 1` of `Dft.net`, on what the stages before have left. So a transform that is too long for the registers can be done in passes over
memory: the passes one behind the other are the network (`net_stages`, `stages_stages`), rounding included.
-/
import VspaModel.Arith.Dft
namespace Vspa.Arith.Dft
universe u v u' v'

/-- `d` stages of the network of `2 ^ m` points on `z`, the first one with number `s0`. -/
def stages {α : Type u} {β : Type v} (up down : α → β → α → α) (w : Nat → Nat → β) (m s0 : Nat) (z : Nat → α) : Nat → Nat → α
  | 0, k => z k
  | d + 1, k =>
    let s := s0 + d
    let p := 2 ^ s * (k / 2 ^ s / 2) + k % 2 ^ s
    (if k / 2 ^ s % 2 = 0 then up else down) (stages up down w m s0 z d p) (w s p) (stages up down w m s0 z d (p + 2 ^ (m - 1)))

variable {α : Type u} {β : Type v} (up down : α → β → α → α) (w : Nat → Nat → β) (m : Nat)

/-- The whole network is all stages from 0 on. -/
theorem net_stages (x : Nat → α) : ∀ s k, net up down w m x s k = stages up down w m 0 x s k
  | 0, _ => rfl
  | s + 1, k => by
    unfold net stages
    dsimp only
    rw [net_stages x s, net_stages x s, Nat.zero_add]

/-- **Two passes one behind the other are one.** -/
theorem stages_stages (s0 : Nat) (z : Nat → α) (d : Nat) : ∀ d' k, stages up down w m (s0 + d) (stages up down w m s0 z d) d' k = stages up down w m s0 z (d + d') k
  | 0, _ => rfl
  | d' + 1, k => by
    show _ = stages up down w m s0 z ((d + d') + 1) k
    unfold stages
    dsimp only
    rw [stages_stages s0 z d d', stages_stages s0 z d d', Nat.add_assoc]

/-- A pass looks at its `2 ^ m` inputs and at the factors of its stages only. -/
theorem stages_congr {w w' : Nat → Nat → β} {z z' : Nat → α} (s0 : Nat) (hz : ∀ j, j < 2 ^ m → z j = z' j) :
    ∀ d, s0 + d ≤ m → (∀ s p, s0 ≤ s → s < s0 + d → p < 2 ^ (m - 1) → w s p = w' s p) → ∀ k, k < 2 ^ m → stages up down w m s0 z d k = stages up down w' m s0 z' d k
  | 0, _, _, k, hk => hz k hk
  | d + 1, hd, hw, k, hk => by
    obtain ⟨hp, h2⟩ := place_lt (show s0 + d < m by omega) hk
    have ih := stages_congr s0 hz d (by omega) fun s p h1 h2 => hw s p h1 (by omega)
    unfold stages
    dsimp only
    rw [ih _ (by omega), ih _ (by omega), hw _ _ (by omega) (by omega) hp]

/-- A map that goes with the butterflies goes with a pass. -/
theorem stages_map {α' : Type u'} {β' : Type v'} (f : α → α') (g : β → β') {up' down' : α' → β' → α' → α'} (hu : ∀ u w v, f (up u w v) = up' (f u) (g w) (f v)) (hd : ∀ u w v, f (down u w v) = down' (f u) (g w) (f v)) (s0 : Nat) (z : Nat → α) :
    ∀ d k, f (stages up down w m s0 z d k) = stages up' down' (fun s p => g (w s p)) m s0 (fun j => f (z j)) d k
  | 0, _ => rfl
  | d + 1, k => by
    have ih := stages_map f g hu hd s0 z d
    unfold stages
    dsimp only
    rw [← ih, ← ih]
    split
    · exact hu _ _ _
    · exact hd _ _ _
end Vspa.Arith.Dft
