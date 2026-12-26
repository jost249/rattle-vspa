/-
Unknown flags in the symbolic runs (docs/PROOFS.md, "Known outputs"): `St.memWordU` as an
opaque function of the two maps, the "known" premises in the form a run reads the flags in, the
closed checks a phase lemma proves by `rfl`, and line stores of known words.
-/
import VspaModel.Proofs.BitrevArith

namespace Vspa.Proofs

open Vspa Vspa.Machine

/-! ## Unknown flags

The phase lemmas run on symbolic flags: the caller's VRA flags and the loaded lines' flags are
atoms. Each post states, under the premise that the flags the phase reads are known, that the
flags it leaves are known; the premise is the form the symbolic run reads them in, so `simp`
rewrites the atoms to `false` and the rest evaluates. -/

/-- `St.memWordU` as a function of the two maps (`cbv_opaque`, so a loaded flag stays one atom). -/
def mwU (D : Std.HashMap Nat Word) (U : Std.HashSet Nat) (k : Nat) : Bool := !D.contains k || U.contains k

@[cbv_eval] theorem memWordU_mwU (s : St) (k : Nat) : s.memWordU k = mwU s.dmem s.dmemU k := rfl

attribute [cbv_opaque] mwU

/-- The halves `k` selects are known, in the form the symbolic run reads them. -/
def KnownU (k : Nat → Bool) (U : Array Bool) : Prop :=
  ∀ i, i < 512 → k i = true → @Array.get!Internal Bool ⟨false⟩ U i = false

/-- The same as a closed check of a literal flag array (what a phase lemma proves by `rfl`). -/
def UOk (k : Nat → Bool) (U : Array Bool) : Prop := (List.range 512).all (fun i => !k i || !U[i]!) = true

/-- The first `n` flags of an array (AU lanes, a line in flight) are known. -/
def KnownA (n : Nat) (u : Array Bool) : Prop := ∀ j, j < n → @Array.get!Internal Bool ⟨false⟩ u j = false

/-- The flags of a line in flight are known. -/
def KnownL (u : Array Bool) : Prop := KnownA 32 u

/-- `KnownA` as a closed check of a literal array. -/
def UOkN (n : Nat) (u : Array Bool) : Prop := (List.range n).all (fun i => !u[i]!) = true

/-- The DMEM line at halfword address `ha` is known. -/
def MemOk (D : Std.HashMap Nat Word) (U : Std.HashSet Nat) (ha : Nat) : Prop :=
  ∀ j, j < 32 → mwU D U (Nat.add (Nat.mul (Nat.div ha 64) 32) j) = false

/-- The unknown-word set with the points `κ j` erased for `j < n`, in order (a line store of
known words). -/
def ersChain (U : Std.HashSet Nat) (κ : Nat → Nat) : Nat → Std.HashSet Nat
  | 0 => U
  | n + 1 => (ersChain U κ n).erase (κ n)

/-- The proof of a flag field: rewrite the atoms the premises name, evaluate the rest. -/
macro "mk_flags" : tactic => `(tactic| (
  intros
  simp only [KnownU, KnownL, KnownA, MemOk] at *
  try dsimp only
  simp (disch := decide) only [*, Bool.false_eq_true, ↓reduceIte]
  first | done | rfl))

theorem contains_insChain (D : Std.HashMap Nat Word) (κ : Nat → Nat) (v : Nat → Word) (n w : Nat)
    (h : D.contains w = true) : (insChain D κ v n).contains w = true := by
  induction n with
  | zero => exact h
  | succ n ih => simp only [insChain, Std.HashMap.contains_insert, ih, Bool.or_true]

theorem contains_ersChain (U : Std.HashSet Nat) (κ : Nat → Nat) (n w : Nat)
    (h : U.contains w = false) : (ersChain U κ n).contains w = false := by
  induction n with
  | zero => exact h
  | succ n ih => simp only [ersChain, Std.HashSet.contains_erase, ih, Bool.and_false]

/-- Line stores of known words keep a known word known. -/
theorem mwU_chain (D : Std.HashMap Nat Word) (U : Std.HashSet Nat) (κ : Nat → Nat) (v : Nat → Word)
    (n : Nat) (κ' : Nat → Nat) (m w : Nat) (h : mwU D U w = false) :
    mwU (insChain D κ v n) (ersChain U κ' m) w = false := by
  unfold mwU at h ⊢
  have h1 : D.contains w = true := by revert h; cases D.contains w <;> simp
  have h2 : U.contains w = false := by revert h; cases U.contains w <;> cases D.contains w <;> simp
  rw [contains_insChain D κ v n w h1, contains_ersChain U κ' m w h2]; rfl

theorem UOk.known {k : Nat → Bool} {U : Array Bool} (h : UOk k U) : KnownU k U := by
  intro i hi hk
  have h1 := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  show U.get!Internal i = false
  rw [Array.get!Internal_eq_getElem!]
  simpa [hk] using h1

theorem knownA_of (n : Nat) (f : Nat → Bool) (h : ∀ j, j < n → f j = false) :
    KnownA n ((List.range n).map f).toArray := by
  intro j hj
  show ((List.range n).map f).toArray.get!Internal j = false
  rw [Array.get!Internal_eq_getElem!, List.getElem!_toArray, getElem!_pos _ j (by simp; omega)]
  simp [h j hj]

theorem knownL_of (f : Nat → Bool) (h : ∀ j, j < 32 → f j = false) :
    KnownL ((List.range 32).map f).toArray := knownA_of 32 f h

theorem UOkN.known {n : Nat} {u : Array Bool} (h : UOkN n u) : KnownA n u := by
  intro i hi
  have h1 := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  show u.get!Internal i = false
  rw [Array.get!Internal_eq_getElem!]
  simpa using h1

/-- A line store of known words leaves its own words known. -/
theorem mwU_chain_self (D : Std.HashMap Nat Word) (U : Std.HashSet Nat) (κ : Nat → Nat) (v : Nat → Word)
    (n j : Nat) (hj : j < n) : mwU (insChain D κ v n) (ersChain U κ n) (κ j) = false := by
  have h1 : ∀ m, j < m → (insChain D κ v m).contains (κ j) = true := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      simp only [insChain, Std.HashMap.contains_insert]
      by_cases e : j = m
      · subst e; simp
      · rw [ih (by omega), Bool.or_true]
  have h2 : ∀ m, j < m → (ersChain U κ m).contains (κ j) = false := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      simp only [ersChain, Std.HashSet.contains_erase]
      by_cases e : j = m
      · subst e; simp
      · rw [ih (by omega), Bool.and_false]
  unfold mwU
  rw [h1 n hj, h2 n hj]; rfl

/-- … and every other word as it was. -/
theorem mwU_chain_ne (D : Std.HashMap Nat Word) (U : Std.HashSet Nat) (κ : Nat → Nat) (v : Nat → Word)
    (n w : Nat) (hw : ∀ j, j < n → κ j ≠ w) : mwU (insChain D κ v n) (ersChain U κ n) w = mwU D U w := by
  have h1 : ∀ m, m ≤ n → (insChain D κ v m).contains w = D.contains w := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [insChain, Std.HashMap.contains_insert, ih (by omega)]
      have := hw m (by omega)
      simp [this]
  have h2 : ∀ m, m ≤ n → (ersChain U κ m).contains w = U.contains w := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [ersChain, Std.HashSet.contains_erase, ih (by omega)]
      have := hw m (by omega)
      simp [this]
  unfold mwU
  rw [h1 n (Nat.le_refl _), h2 n (Nat.le_refl _)]

end Vspa.Proofs
