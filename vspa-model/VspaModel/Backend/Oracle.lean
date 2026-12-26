/-
Choosing the callee's outcomes (docs/PROOFS.md, "The kernels in the run").

A deterministic caller runs from call to call. The theorem about it is proved for callees given as
functions of the caller's state at the call, for *every* such function `e` that meets the callee's
contract. The real callee depends on more: a state `m` of its own that the caller does not see.
`joint_of_all` transfers the theorem to the real callee.

Take `e c` to be what the real callee left at the first call with the state `c`. The caller's run
with this `e` ends, so no call state occurs twice in it (from the second time on it would repeat).
So at each call `e` is the outcome of that very call, and the two runs are the same.
-/
namespace Vspa.Backend.Oracle

/-- The least number with a property. -/
theorem least {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ k, k < n → ¬ P k := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hk : ∃ k, k < n ∧ P k
    · obtain ⟨k, h1, h2⟩ := hk; exact ih k h1 h2
    · exact ⟨n, hn, fun k h1 h2 => hk ⟨k, h1, h2⟩⟩

section
/- `X`: the caller's states between calls; `C`: its states at a call; `T`: its ends;
`M`: the callee's own state. -/
variable {X C T M : Type}

/-- The caller's run from `x` to the end `t`, the callee given by `e`. -/
inductive Runs (call : X → C → Prop) (stop : X → T → Prop) (Pre : C → Prop) (e : C → X) :
    X → T → Prop
  | done {x : X} {t : T} (h : stop x t) : Runs call stop Pre e x t
  | call {x : X} {c : C} {t : T} (h : call x c) (hp : Pre c) (rest : Runs call stop Pre e (e c) t) :
      Runs call stop Pre e x t

/-- The caller's run with the real callee: `adv` is what the caller's steps to the next call do to
the callee's state, `real` the call. -/
inductive Joint (call : X → C → Prop) (stop : X → T → Prop) (Pre : C → Prop) (adv : X → M → M)
    (real : C → M → X × M) : X → M → T → Prop
  | done {x : X} {m : M} {t : T} (h : stop x t) : Joint call stop Pre adv real x m t
  | call {x : X} {m : M} {c : C} {t : T} (h : call x c) (hp : Pre c)
      (rest : Joint call stop Pre adv real (real c (adv x m)).1 (real c (adv x m)).2 t) :
      Joint call stop Pre adv real x m t

variable {call : X → C → Prop} {stop : X → T → Prop} {Pre : C → Prop}

open Classical in
/-- The next call, if there is one. -/
noncomputable def nx (call : X → C → Prop) (x : X) : Option C :=
  if h : ∃ c, call x c then some h.choose else none

theorem nx_some (det : ∀ x c c', call x c → call x c' → c = c') {x : X} {c : C} (h : call x c) :
    nx call x = some c := by
  have h' : ∃ c, call x c := ⟨c, h⟩
  unfold nx; rw [dif_pos h']; exact congrArg some (det _ _ _ h'.choose_spec h)

theorem nx_call {x : X} {c : C} (h : nx call x = some c) : call x c := by
  unfold nx at h
  split at h
  · next h' => cases h; exact h'.choose_spec
  · cases h

/-- The states after each call, with `e`. -/
noncomputable def seqE (call : X → C → Prop) (e : C → X) (x : X) : Nat → X
  | 0 => x
  | n + 1 => match nx call (seqE call e x n) with
    | some c => e c
    | none => seqE call e x n

/-- The same with the real callee. -/
noncomputable def seqJ (call : X → C → Prop) (adv : X → M → M) (real : C → M → X × M) (x : X) (m : M) :
    Nat → X × M
  | 0 => (x, m)
  | n + 1 => match nx call (seqJ call adv real x m n).1 with
    | some c => real c (adv (seqJ call adv real x m n).1 (seqJ call adv real x m n).2)
    | none => seqJ call adv real x m n

/-- A run is `n` calls that meet `Pre`, then a stop. -/
theorem Runs.seq (det : ∀ x c c', call x c → call x c' → c = c') {e : C → X} {x : X} {t : T}
    (h : Runs call stop Pre e x t) :
    ∃ n, stop (seqE call e x n) t ∧
      ∀ k, k < n → ∃ c, call (seqE call e x k) c ∧ Pre c := by
  induction h with
  | done h => exact ⟨0, h, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | @call x c t h hp _ ih =>
    obtain ⟨n, h1, h2⟩ := ih
    have sh : ∀ k, seqE call e x (k + 1) = seqE call e (e c) k := by
      intro k
      induction k with
      | zero => simp [seqE, nx_some det h]
      | succ k ih => rw [seqE, ih]; rfl
    refine ⟨n + 1, by rw [sh]; exact h1, fun k hk => ?_⟩
    cases k with
    | zero => exact ⟨c, h, hp⟩
    | succ k => rw [sh]; exact h2 k (by omega)

theorem Joint.ofSeq (det : ∀ x c c', call x c → call x c' → c = c') {adv : X → M → M}
    {real : C → M → X × M} {t : T} : ∀ (n : Nat) (x : X) (m : M),
    stop (seqJ call adv real x m n).1 t →
    (∀ k, k < n → ∃ c, call (seqJ call adv real x m k).1 c ∧ Pre c) →
    Joint call stop Pre adv real x m t
  | 0, _, _, h, _ => .done h
  | n + 1, x, m, h, hc => by
    obtain ⟨c, h1, h2⟩ := hc 0 (by omega)
    have h1 : call x c := h1
    have sh : ∀ k, seqJ call adv real x m (k + 1) =
        seqJ call adv real (real c (adv x m)).1 (real c (adv x m)).2 k := by
      intro k
      induction k with
      | zero => simp [seqJ, nx_some det h1]
      | succ k ih => rw [seqJ, ih]; rfl
    refine .call h1 h2 (Joint.ofSeq det n _ _ (by rw [← sh]; exact h) fun k hk => ?_)
    rw [← sh]; exact hc (k + 1) (by omega)

/-- **From every callee function to the real callee.** `Ok c x`: the contract allows the outcome `x`
for a call at `c`; `Inv`: what the real callee needs of its own state and keeps. If the caller's run
ends well for every `e` that meets the contract, it ends well with the real callee. -/
theorem joint_of_all (det : ∀ x c c', call x c → call x c' → c = c')
    (ends : ∀ x t c, stop x t → ¬ call x c)
    (Ok : C → X → Prop) (Inv : X → M → Prop) (InvC : C → M → Prop) (dflt : C → X) (hd : ∀ c, Pre c → Ok c (dflt c))
    (adv : X → M → M) (real : C → M → X × M)
    (hadv : ∀ x m c, Inv x m → call x c → InvC c (adv x m))
    (hinv : ∀ c m, InvC c m → Inv (real c m).1 (real c m).2)
    (hok : ∀ c m, InvC c m → Pre c → Ok c (real c m).1)
    (Post : T → Prop) (x0 : X) (m0 : M) (h0 : Inv x0 m0)
    (H : ∀ e : C → X, (∀ c, Pre c → Ok c (e c)) → ∃ t, Runs call stop Pre e x0 t ∧ Post t) :
    ∃ t, Joint call stop Pre adv real x0 m0 t ∧ Post t := by
  classical
  let J := seqJ call adv real x0 m0
  have hJ : ∀ n, Inv (J n).1 (J n).2 := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      show Inv (seqJ call adv real x0 m0 (n + 1)).1 (seqJ call adv real x0 m0 (n + 1)).2
      rw [seqJ]
      split
      · next c hc => exact hinv _ _ (hadv _ _ _ ih (nx_call hc))
      · exact ih
  -- the outcome at the first call with the state `c`
  let e : C → X := fun c =>
    if h : ∃ n, nx call (J n).1 = some c then
      (real c (adv (J (least h).choose).1 (J (least h).choose).2)).1
    else dflt c
  have he : ∀ c, Pre c → Ok c (e c) := by
    intro c hc
    show Ok c (dite _ _ _)
    split
    · next h => exact hok _ _ (hadv _ _ _ (hJ _) (nx_call (least h).choose_spec.1)) hc
    · exact hd c hc
  obtain ⟨t, hr, hp⟩ := H e he
  obtain ⟨n, hs, hc⟩ := hr.seq det
  let E := seqE call e x0
  have hEn : nx call (E n) = none := by
    unfold nx; rw [dif_neg]; rintro ⟨c, h⟩; exact ends _ _ _ hs h
  have hEs : ∀ k, k < n → ∃ c, nx call (E k) = some c := fun k hk =>
    let ⟨c, h, _⟩ := hc k hk; ⟨c, nx_some det h⟩
  -- the runs agree up to the end
  have key : ∀ k, k ≤ n → E k = (J k).1 := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro hk
      cases k with
      | zero => rfl
      | succ k =>
        have hkk := ih k (by omega) (by omega)
        obtain ⟨c, hcE⟩ := hEs k (by omega)
        have hcJ : nx call (J k).1 = some c := by rw [← hkk]; exact hcE
        have hE1 : E (k + 1) = e c := by
          show seqE call e x0 (k + 1) = _; rw [seqE]
          rw [show nx call (seqE call e x0 k) = some c from hcE]
        have hJ1 : (J (k + 1)).1 = (real c (adv (J k).1 (J k).2)).1 := by
          show (seqJ call adv real x0 m0 (k + 1)).1 = _; rw [seqJ]
          rw [show nx call (seqJ call adv real x0 m0 k).1 = some c from hcJ]
        have hex : ∃ n, nx call (J n).1 = some c := ⟨k, hcJ⟩
        have hec : e c = (real c (adv (J (least hex).choose).1 (J (least hex).choose).2)).1 := dif_pos hex
        obtain ⟨hq1, hq2⟩ := (least hex).choose_spec
        generalize (least hex).choose = q at hec hq1 hq2
        have hqk : q ≤ k := Nat.le_of_not_lt fun h => hq2 k h hcJ
        rcases Nat.lt_or_eq_of_le hqk with hlt | heq
        · -- a call state seen before: the run would repeat and not end
          exfalso
          have hq : nx call (E q) = some c := by rw [ih q (by omega) (by omega)]; exact hq1
          have hEq1 : E (q + 1) = e c := by
            show seqE call e x0 (q + 1) = _; rw [seqE]
            rw [show nx call (seqE call e x0 q) = some c from hq]
          have rep : ∀ i, E (q + 1 + i) = E (k + 1 + i) := by
            intro i
            induction i with
            | zero => exact hEq1.trans hE1.symm
            | succ i ihi =>
              show seqE call e x0 (q + 1 + i + 1) = seqE call e x0 (k + 1 + i + 1)
              rw [seqE, seqE, show seqE call e x0 (q + 1 + i) = seqE call e x0 (k + 1 + i) from ihi]
          have h1 := rep (n - (k + 1))
          rw [show k + 1 + (n - (k + 1)) = n by omega] at h1
          obtain ⟨c', h2⟩ := hEs (q + 1 + (n - (k + 1))) (by omega)
          rw [h1, hEn] at h2; cases h2
        · rw [hE1, hec, heq, hJ1]
  refine ⟨t, Joint.ofSeq det n x0 m0 ?_ fun k hk => ?_, hp⟩
  · have := key n (Nat.le_refl _); show stop (J n).1 t; rw [← this]; exact hs
  · obtain ⟨c, h1, h2⟩ := hc k hk
    refine ⟨c, ?_, h2⟩
    have := key k (by omega); show call (J k).1 c; rw [← this]; exact h1

end

/-! ## A toy: one call in a loop

The caller counts `i` down from `n` and adds each result to `s`; the callee returns `2 i` and leaves
junk in a register `j`. The real callee's junk is a counter of its own, so it is no function of the
caller's state. -/

namespace Toy

structure X where
  i : Nat
  s : Nat
  j : Nat

/-- The contract: the result is added, `i` is counted down, the junk is anything. -/
def Ok (c x : X) : Prop := x.i = c.i - 1 ∧ x.s = c.s + 2 * c.i

def call (x c : X) : Prop := 0 < x.i ∧ c = x
def stop (x : X) (t : Nat) : Prop := x.i = 0 ∧ t = x.s

theorem all (e : X → X) (he : ∀ c, 0 < c.i → Ok c (e c)) : ∀ (n : Nat) (x : X), x.i = n →
    Runs call stop (fun c => 0 < c.i) e x (x.s + n * (n + 1))
  | 0, x, h => .done ⟨h, by simp⟩
  | n + 1, x, h => by
    obtain ⟨h1, h2⟩ := he x (by omega)
    refine .call (c := x) ⟨by omega, rfl⟩ (by omega) ?_
    have := all e he n (e x) (by omega)
    rw [h2, h] at this
    have e1 : x.s + 2 * (n + 1) + n * (n + 1) = x.s + (n + 1) * (n + 1 + 1) := by
      rw [show n * (n + 1) = n * n + n by rw [Nat.mul_add, Nat.mul_one],
        show (n + 1) * (n + 1 + 1) = n * n + n + 2 * n + 2 by
          simp only [Nat.add_mul, Nat.mul_add]; omega]
      omega
    rwa [e1] at this

def real (c : X) (m : Nat) : X × Nat := (⟨c.i - 1, c.s + 2 * c.i, m⟩, m + 1)

theorem toy (n : Nat) : ∃ t, Joint call stop (fun c => 0 < c.i) (fun _ m => m + 1) real ⟨n, 0, 0⟩ 0 t ∧
    t = n * (n + 1) :=
  joint_of_all (fun _ _ _ h h' => h.2.trans h'.2.symm)
    (fun _ _ _ h h' => by have := h.1; have := h'.1; omega) Ok (fun _ _ => True) (fun _ _ => True)
    (fun c => ⟨c.i - 1, c.s + 2 * c.i, 0⟩) (fun _ _ => ⟨rfl, rfl⟩) _ real
    (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ _ => ⟨rfl, rfl⟩) _ _ _ trivial
    fun e he => ⟨_, all e he n _ rfl, by simp⟩

end Toy
end Vspa.Backend.Oracle
