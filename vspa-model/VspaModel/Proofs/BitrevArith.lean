/-
Address arithmetic of `bitrev.sx` (docs/PROOFS.md): the bit-reversed store address and the
memory specification as a chain of point updates.
-/
import VspaModel.Proofs.Tactics

namespace Vspa.Proofs

open Vspa Vspa.Machine

/-! ## Bit reversal -/

/-- The 10-bit reversal of `g` (the `rev` of `brAddr 5`). -/
def rev10 (g : Nat) : Nat := (List.range 10).foldl (fun acc i => acc * 2 + (g >>> i) % 2) 0

set_option maxRecDepth 20000 in
theorem rev10_lt_all : ∀ g, g < 1024 → rev10 g < 1024 := by decide

set_option maxRecDepth 20000 in
theorem rev10_rev10_all : ∀ g, g < 1024 → rev10 (rev10 g) = g := by decide

theorem rev10_lt {g : Nat} (h : g < 1024) : rev10 g < 1024 := rev10_lt_all g h

theorem rev10_inj {g h : Nat} (hg : g < 1024) (hh : h < 1024) (e : rev10 g = rev10 h) : g = h := by
  rw [← rev10_rev10_all g hg, ← rev10_rev10_all h hh, e]

/-- The bit-reversed address of the `g`-th word after a base aligned to 2048 halfwords. -/
theorem brAddr_key (A g : Nat) (hA : A % 2048 = 0) (hg : g < 1024) :
    brAddr 5 (A + 2 * g) = A + 2 * rev10 g := by
  have hf : (A + 2 * g) >>> 1 % 2 ^ (5 + 5) = g := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  have hh : (A + 2 * g) >>> (5 + 5 + 1) <<< (5 + 5 + 1) = A := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
  simp only [brAddr]
  rw [hf, hh]
  unfold rev10
  have h2 : (A + 2 * g) % 2 = 0 := by omega
  rw [h2]
  simp only [Nat.reduceAdd]
  omega

/-- `brAddr` keeps bit 0. -/
theorem brAddr_mod2 (c a : Nat) : brAddr c a % 2 = a % 2 := by
  simp only [brAddr]
  rw [Nat.shiftLeft_eq, Nat.pow_succ, ← Nat.mul_assoc]
  generalize a >>> (5 + c + 1) * 2 ^ (5 + c) = X
  generalize List.foldl _ 0 _ = R
  omega

/-! ## Memory as a chain of point updates -/

/-- `f` with the points `κ j ↦ v j` written for `j < n`, in order. -/
def updChain (f : Nat → Word) (κ : Nat → Nat) (v : Nat → Word) : Nat → Nat → Word
  | 0 => f
  | n + 1 => fun w => if κ n == w then v n else updChain f κ v n w

/-- A DMEM map with the points `κ j ↦ v j` inserted for `j < n`, in order. -/
def insChain (D : Std.HashMap Nat Word) (κ : Nat → Nat) (v : Nat → Word) : Nat → Std.HashMap Nat Word
  | 0 => D
  | n + 1 => (insChain D κ v n).insert (κ n) (v n)

theorem getD_insChain (D : Std.HashMap Nat Word) (κ : Nat → Nat) (v : Nat → Word) (n w : Nat) :
    (insChain D κ v n).getD w 0#32 = updChain (fun w => D.getD w 0#32) κ v n w := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [insChain, updChain, Std.HashMap.getD_insert, ih]

theorem updChain_congr (f : Nat → Word) (κ κ' : Nat → Nat) (v v' : Nat → Word) (n : Nat)
    (h : ∀ j, j < n → κ j = κ' j ∧ v j = v' j) : updChain f κ v n = updChain f κ' v' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨h1, h2⟩ := h n (by omega)
    simp only [updChain, ih (fun j hj => h j (by omega)), h1, h2]

theorem updChain_ext (f f' : Nat → Word) (κ : Nat → Nat) (v : Nat → Word) (n : Nat)
    (h : ∀ w, f w = f' w) : updChain f κ v n = updChain f' κ v n := by
  have : f = f' := funext h
  rw [this]

theorem updChain_add (f : Nat → Word) (κ : Nat → Nat) (v : Nat → Word) (m n : Nat) :
    updChain f κ v (m + n) = updChain (updChain f κ v m) (fun j => κ (m + j)) (fun j => v (m + j)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc]; simp only [updChain, ih]

/-- No point lands on `w`: `w` keeps its value. -/
theorem updChain_miss (f : Nat → Word) (κ : Nat → Nat) (v : Nat → Word) (n w : Nat)
    (h : ∀ j, j < n → κ j ≠ w) : updChain f κ v n w = f w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [updChain]
    rw [if_neg (by simpa using h n (by omega)), ih (fun j hj => h j (by omega))]

/-- Exactly one point, `g`, lands on `w`: `w` holds `v g`. -/
theorem updChain_hit (f : Nat → Word) (κ : Nat → Nat) (v : Nat → Word) (n w g : Nat) (hg : g < n)
    (hk : κ g = w) (h : ∀ j, j < n → j ≠ g → κ j ≠ w) : updChain f κ v n w = v g := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [updChain]
    by_cases e : n = g
    · subst e; simp [hk]
    · rw [if_neg (by simpa using h n (by omega) e), ih (by omega) (fun j hj hne => h j (by omega) hne)]

end Vspa.Proofs
