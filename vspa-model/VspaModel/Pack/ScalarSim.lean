/-
The bundled run of the scalar VCPU computes the timed semantics (docs/PACK.md, step 4).

`Backend.Scalar` runs one op after the other (`step`). A packed program runs bundles: every op
of bundle `K` reads the state before `K`, and the ops write onto it in their order, after the
writes in flight have aged once (`stepB`; with one op per bundle this is `step`). `MS` runs a list
of ops at positions `p` this way, op by op: `feed` closes the bundles before the op's own, then
executes the op into the open one.

`run_final`: for straight-line ops, a quiet start, monotone positions, and no store or `sp`
update in a bundle after an op of the same bundle that writes the same resource, the state after
the run and 8 drain bundles holds, in every resource, the value the timed semantics
(`Timed.valueEnd` of `Timed.log sem`) gives it.

`packed_eq` puts the steps together: positions `p` with the same view as the original
(`Timed.SameView`, which the packer's constraints give through `resCons_order` and
`resCons_visible`) end, in every register, memory, flags and `sp`, with what the original op list
ends with on `runOps`, plus 7 `nop`s for the writes in flight.
-/
import VspaModel.Pack.ScalarSound
import VspaModel.Pack.Visibility

namespace Vspa.Pack.ScalarSim
open Vspa.Backend Vspa.Pack.Timed Vspa.Pack.ScalarSound

/-! ## Lists -/

/-- The last element's image, or `b`. -/
def lastD {α β : Type} (l : List α) (f : α → β) (b : β) : β :=
  match l.getLast? with
  | some x => f x
  | none => b

theorem lastD_nil {α β : Type} (f : α → β) (b : β) : lastD [] f b = b := rfl

theorem lastD_append {α β : Type} (l1 l2 : List α) (f : α → β) (b : β) :
    lastD (l1 ++ l2) f b = lastD l2 f (lastD l1 f b) := by
  unfold lastD
  cases h2 : l2.getLast? with
  | none =>
    have : l2 = [] := List.getLast?_eq_none_iff.mp h2
    subst this; simp
  | some x =>
    rw [List.getLast?_append, h2]; rfl

theorem lastD_cons {α β : Type} (x : α) (l : List α) (f : α → β) (b : β) :
    lastD (x :: l) f b = lastD l f (f x) := by
  have := lastD_append [x] l f b
  simpa [lastD] using this

theorem lastD_map {α γ β : Type} (l : List α) (g : α → γ) (f : γ → β) (b : β) :
    lastD (l.map g) f b = lastD l (f ∘ g) b := by
  unfold lastD; rw [List.getLast?_map]; cases l.getLast? <;> rfl

theorem lastD_comp {α β γ : Type} (l : List α) (f : α → β) (g : β → γ) (b : β) :
    g (lastD l f b) = lastD l (g ∘ f) (g b) := by
  unfold lastD; cases l.getLast? <;> rfl

theorem lastD_congr {α β : Type} (l : List α) (f g : α → β) (b : β) (h : ∀ x ∈ l, f x = g x) :
    lastD l f b = lastD l g b := by
  unfold lastD
  cases hl : l.getLast? with
  | none => rfl
  | some x => exact h x (List.mem_of_getLast? hl)

/-- The last element of a sorted list is above every element. -/
theorem getLast?_max {α : Type} {Rel : α → α → Prop} :
    ∀ {l : List α} {x : α}, l.Pairwise Rel → l.getLast? = some x → ∀ e ∈ l, e = x ∨ Rel e x
  | [], _, _, h, _, _ => by simp at h
  | [y], x, _, h, e, he => by
    simp at h he; left; rw [he, h]
  | y :: z :: zs, x, hp, h, e, he => by
    rw [List.pairwise_cons] at hp
    have h' : (z :: zs).getLast? = some x := by
      rw [List.getLast?_cons_cons] at h; exact h
    have hx : x ∈ z :: zs := List.mem_of_getLast? h'
    rcases List.mem_cons.mp he with h1 | h1
    · subst h1; right; exact hp.1 x hx
    · exact getLast?_max hp.2 h' e h1

/-- On a list sorted by `f`, filtering `f ≤ K` splits into `f < K`, then `f = K`. -/
theorem filter_split {α : Type} (f : α → Nat) (P : α → Bool) (K : Nat) :
    ∀ {l : List α}, l.Pairwise (fun a b => f a ≤ f b) →
      l.filter (fun e => P e && decide (f e ≤ K)) =
        l.filter (fun e => P e && decide (f e < K)) ++ l.filter (fun e => P e && decide (f e = K))
  | [], _ => rfl
  | x :: xs, hp => by
    rw [List.pairwise_cons] at hp
    have ih := filter_split f P K hp.2
    by_cases hx : f x < K
    · have h1 : decide (f x ≤ K) = true := by simp; omega
      have h2 : decide (f x < K) = true := by simp; omega
      have h3 : decide (f x = K) = false := by simp; omega
      simp only [List.filter_cons, h1, h2, h3, Bool.and_true, Bool.and_false]
      cases P x <;> simp [ih]
    · by_cases hk : f x = K
      · -- every later element has `f ≥ K`
        have hlt : xs.filter (fun e => P e && decide (f e < K)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro e he; have := hp.1 e he; simp; omega
        have hle : xs.filter (fun e => P e && decide (f e ≤ K)) =
            xs.filter (fun e => P e && decide (f e = K)) := by
          apply List.filter_congr; intro e he; have := hp.1 e he
          congr 1; simp only [decide_eq_decide]; omega
        have h1 : decide (f x ≤ K) = true := by simp; omega
        have h2 : decide (f x < K) = false := by simp; omega
        have h3 : decide (f x = K) = true := by simp; omega
        simp only [List.filter_cons, h1, h2, h3, Bool.and_true, Bool.and_false]
        rw [hlt] at ih
        cases P x <;> simp [hle, hlt]
      · -- `f x > K`, so every element has `f > K`
        have hall : ∀ e ∈ x :: xs, K < f e := by
          intro e he
          rcases List.mem_cons.mp he with h | h
          · subst h; omega
          · have := hp.1 e h; omega
        have e1 : (x :: xs).filter (fun e => P e && decide (f e ≤ K)) = [] := by
          rw [List.filter_eq_nil_iff]; intro e he; have := hall e he; simp; omega
        have e2 : (x :: xs).filter (fun e => P e && decide (f e < K)) = [] := by
          rw [List.filter_eq_nil_iff]; intro e he; have := hall e he; simp; omega
        have e3 : (x :: xs).filter (fun e => P e && decide (f e = K)) = [] := by
          rw [List.filter_eq_nil_iff]; intro e he; have := hall e he; simp; omega
        rw [e1, e2, e3]; rfl

/-! ## The timed semantics, one bundle further -/

section Backend.step
variable {R V : Type} [DecidableEq R]

/-- The entries of ops before bundle `K`. -/
def before (p : Nat → Nat) (L : List (Entry R V)) (K : Nat) : List (Entry R V) :=
  L.filter fun e => decide (p e.1 < K)

/-- Facts about a log that the simulation uses. -/
structure LogOk (p : Nat → Nat) (L : List (Entry R V)) : Prop where
  sorted : L.Pairwise (fun a b => a.1 ≤ b.1)
  one : ∀ a ∈ L, ∀ b ∈ L, a.1 = b.1 → a.2.1 = b.2.1 → a = b
  lat : ∀ e ∈ L, 1 ≤ e.2.2.2
  mono : ∀ i j, i ≤ j → p i ≤ p j

omit [DecidableEq R] in
theorem LogOk.sortedP {p : Nat → Nat} {L : List (Entry R V)} (h : LogOk p L) :
    L.Pairwise (fun a b => p a.1 ≤ p b.1) :=
  h.sorted.imp fun hab => h.mono _ _ hab

/-- What becomes visible at `K + 1`: the entries of `r` with that visibility. -/
def landing (p : Nat → Nat) (L : List (Entry R V)) (r : R) (K : Nat) : List (Entry R V) :=
  L.filter fun e => decide (p e.1 ≤ K) && decide (e.2.1 = r) && decide (vis p e = K + 1)

/-- A read at `K + 1` sees the last entry landing then, or what a read at `K` saw. -/
theorem valueAt_succ (p : Nat → Nat) (init : R → V) (L : List (Entry R V)) (hL : LogOk p L)
    (r : R) (K : Nat) :
    valueAt p init (before p L (K + 1)) r (K + 1) =
      lastD (landing p L r K) (·.2.2.1) (valueAt p init (before p L K) r K) := by
  have hvis : ∀ e ∈ L, p e.1 < vis p e := by
    intro e he; have := hL.lat e he; unfold vis; omega
  unfold lastD
  cases hN : (landing p L r K).getLast? with
  | none =>
    have hN0 : landing p L r K = [] := List.getLast?_eq_none_iff.mp hN
    unfold valueAt
    have : visibleAt p (before p L (K + 1)) r (K + 1) = visibleAt p (before p L K) r K := by
      unfold visibleAt before
      rw [List.filter_filter, List.filter_filter]
      apply List.filter_congr
      intro e he
      have h1 := hvis e he
      have hn : ¬ (p e.1 ≤ K ∧ e.2.1 = r ∧ vis p e = K + 1) := by
        intro ⟨a, b, c⟩
        have : e ∈ landing p L r K := by
          unfold landing; simp only [List.mem_filter]; exact ⟨he, by simp [a, b, c]⟩
        rw [hN0] at this; simp at this
      by_cases hr : e.2.1 = r
      · simp only [hr, true_and] at hn
        simp only [hr, decide_true, Bool.true_and]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · intro h; constructor <;> omega
        · intro h; constructor <;> omega
      · simp [hr]
    rw [this]
  | some x =>
    have hx : x ∈ landing p L r K := List.mem_of_getLast? hN
    have hxL : x ∈ L := (List.mem_filter.mp hx).1
    have hxP := (List.mem_filter.mp hx).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hxP
    obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hxP
    have hsortN : (landing p L r K).Pairwise (fun a b => a.1 ≤ b.1) := hL.sorted.filter _
    -- `x` is in the visible set and above all of it
    have hxV : x ∈ visibleAt p (before p L (K + 1)) r (K + 1) := by
      unfold visibleAt before
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hxL, by omega⟩, hx2, by omega⟩
    have hmax : ∀ e ∈ visibleAt p (before p L (K + 1)) r (K + 1), KeyLe p e x := by
      intro e he
      unfold visibleAt before at he
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨⟨heL, he1⟩, he2, he3⟩ := he
      unfold KeyLe
      by_cases hv : vis p e = K + 1
      · have heN : e ∈ landing p L r K := by
          unfold landing; simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨heL, ⟨by omega, he2⟩, hv⟩
        rcases getLast?_max hsortN hN e heN with h | h
        · subst h; right; exact ⟨rfl, Nat.le_refl _⟩
        · right; exact ⟨by omega, h⟩
      · left; omega
    unfold valueAt
    have hp := pick_spec p (visibleAt p (before p L (K + 1)) r (K + 1))
    revert hp
    cases hpk : pick p (visibleAt p (before p L (K + 1)) r (K + 1)) with
    | none => intro h; rw [h] at hxV; simp at hxV
    | some m =>
      intro ⟨hm, hmmax⟩
      have k1 := hmax m hm
      have k2 := hmmax x hxV
      have hmL : m ∈ L := by
        unfold visibleAt before at hm; exact (List.mem_filter.mp (List.mem_filter.mp hm).1).1
      have hmr : m.2.1 = r := by
        unfold visibleAt at hm
        have := (List.mem_filter.mp hm).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
      have : m = x := hL.one m hmL x hxL (by unfold KeyLe at k1 k2; omega) (hmr.trans hx2.symm)
      rw [this]

end Backend.step

/-! ## The machine, component by component -/

theorem filter_congr' {α : Type} {l : List α} {P Q : α → Bool}
    (h : ∀ e ∈ l, (P e = true ↔ Q e = true)) : l.filter P = l.filter Q :=
  List.filter_congr fun e he => Bool.eq_iff_iff.mpr (h e he)

/-- A component that each `put` either sets from the write or leaves alone ends with the last
write that sets it. -/
theorem putAll_comp {β : Type} (c : Backend.St → β) (P : R × Val × Nat → Bool) (f : R × Val × Nat → β)
    (h : ∀ t e, c (put t e) = if P e then f e else c t) :
    ∀ (W : List (R × Val × Nat)) (t : Backend.St), c (putAll t W) = lastD (W.filter P) f (c t) := by
  intro W
  induction W with
  | nil => intro t; rfl
  | cons e W ih =>
    intro t
    show c (putAll (put t e) W) = _
    rw [ih, h, List.filter_cons]
    by_cases hp : P e = true
    · simp only [hp, if_true, lastD_cons]
    · simp only [hp, Bool.false_eq_true, if_false]

theorem putAll_g (d : G) : ∀ W t, (putAll t W).g d =
    lastD (W.filter fun e => decide (e.1 = .g d) && decide (e.2.2 - 1 = 0)) (·.2.1.word) (t.g d) :=
  putAll_comp (fun t => t.g d) _ _ fun t e => by
    rcases e with ⟨r, v, L⟩
    cases r with
    | g d' =>
      simp only [put, Backend.St.write]
      by_cases hL : L - 1 = 0
      · simp only [hL, if_true, upd]
        by_cases hd : d = d'
        · subst hd; simp
        · have : d' ≠ d := fun h => hd h.symm
          simp [hd, this]
      · simp [hL]
    | _ => simp [put]

theorem putAll_a (d : A) : ∀ W t, (putAll t W).a d =
    lastD (W.filter fun e => decide (e.1 = .a d)) (·.2.1.word) (t.a d) :=
  putAll_comp (fun t => t.a d) _ _ fun t e => by
    rcases e with ⟨r, v, L⟩
    cases r with
    | g d' => simp only [put, Backend.St.write]; split <;> simp
    | a d' =>
      simp only [put, upd]
      by_cases hd : d = d'
      · subst hd; simp
      · have : d' ≠ d := fun h => hd h.symm
        simp [hd, this]
    | _ => simp [put]

theorem putAll_mem : ∀ W t, (putAll t W).mem =
    lastD (W.filter fun e => decide (e.1 = .mem)) (·.2.1.mem) t.mem :=
  putAll_comp (fun t => t.mem) _ _ fun t e => by
    rcases e with ⟨r, v, L⟩
    cases r with
    | g d' => simp only [put, Backend.St.write]; split <;> simp
    | _ => simp [put]

theorem putAll_sp : ∀ W t, (putAll t W).sp =
    lastD (W.filter fun e => decide (e.1 = .sp)) (·.2.1.word) t.sp :=
  putAll_comp (fun t => t.sp) _ _ fun t e => by
    rcases e with ⟨r, v, L⟩
    cases r with
    | g d' => simp only [put, Backend.St.write]; split <;> simp
    | _ => simp [put]

theorem putAll_flags : ∀ W t, (putAll t W).flags = t.flags := by
  intro W t
  have := putAll_comp (fun t => t.flags) (fun _ => false) (fun _ => ((0 : Word), ((0 : Word) : FlagY)))
    (fun t e => by
      rcases e with ⟨r, v, L⟩
      cases r with
      | g d' => simp only [put, Backend.St.write]; split <;> simp
      | _ => simp [put]) W t
  rw [this]
  have : W.filter (fun _ => false) = [] := by simp
  rw [this]; rfl

theorem putAll_flagsP : ∀ W t, (putAll t W).flagsP =
    lastD (W.filter fun e => decide (e.1 = .flags))
      (fun e => some (e.2.1.flags.1, e.2.1.flags.2, 1)) t.flagsP :=
  putAll_comp (fun t => t.flagsP) _ _ fun t e => by
    rcases e with ⟨r, v, L⟩
    cases r with
    | g d' => simp only [put, Backend.St.write]; split <;> simp
    | _ => simp [put]

/-- The register writes `put` sends into flight. -/
def delayed : R × Val × Nat → Option (G × Word × Nat)
  | (.g d, v, L) => if L - 1 = 0 then none else some (d, v.word, L - 1)
  | _ => none

theorem putAll_pending : ∀ (W : List (R × Val × Nat)) t,
    (putAll t W).pending = t.pending ++ W.filterMap delayed := by
  intro W
  induction W with
  | nil => intro t; simp [putAll]
  | cons e W ih =>
    intro t
    show (putAll (put t e) W).pending = _
    rw [ih]
    rcases e with ⟨r, v, L⟩
    cases r with
    | g d =>
      simp only [put, Backend.St.write, delayed, List.filterMap_cons]
      by_cases hL : L - 1 = 0 <;> simp [hL]
    | _ => simp only [put, List.filterMap_cons]; rfl

theorem fold_upd (d : G) : ∀ (l : List (G × Word × Nat)) (g0 : G → Word),
    (l.foldl (fun g (x : G × Word × Nat) => upd g x.1 x.2.1) g0) d =
      lastD (l.filter fun x => decide (x.1 = d)) (·.2.1) (g0 d) := by
  intro l
  induction l with
  | nil => intro g0; rfl
  | cons x l ih =>
    intro g0
    simp only [List.foldl_cons, List.filter_cons]
    rw [ih]
    by_cases hd : x.1 = d
    · simp [hd, lastD_cons, upd]
    · have : d ≠ x.1 := fun h => hd h.symm
      simp [hd, upd, this]

theorem age_g (s : Backend.St) (d : G) : (age s).g d =
    lastD (s.pending.filter fun x => decide (x.2.2 ≤ 1) && decide (x.1 = d)) (·.2.1) (s.g d) := by
  have := fold_upd d (s.pending.filter fun (_, _, w) => w ≤ 1) s.g
  simp only [age]
  rw [List.filter_filter] at this
  rw [this]
  congr 1
  apply List.filter_congr
  intro x _
  rcases x with ⟨a, b, c⟩
  simp [Bool.and_comm]

/-! ## The invariant -/

/-- The latencies `wrs` gives: register writes 1–7, flags 2, the rest 1. -/
def latOk : R → Nat → Prop
  | .g _, L => 1 ≤ L ∧ L ≤ 7
  | .flags, L => L = 2
  | _, L => L = 1

theorem wrs_latOk (op : Op) (r : R) (L : Nat) (h : (r, L) ∈ wrs op) : latOk r L := by
  have hA : ∀ o : Alu, o.latency ≤ 6 := by intro o; cases o <;> simp [Alu.latency]
  cases op <;> simp only [wrs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  case ldPost | ldhPost | ldhsPost | stPost | sthPost =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [latOk]
  all_goals (try obtain ⟨rfl, rfl⟩ := h)
  all_goals (try simp [latOk])
  all_goals (have := hA ‹Alu›; omega)

def pendOf (p : Nat → Nat) (K : Nat) (e : Entry R Val) : Option (G × Word × Nat) :=
  match e.2.1 with
  | .g d => some (d, e.2.2.1.word, vis p e - K)
  | _ => none

/-- The machine state before bundle `K` against the log `L`: every resource holds what a read
at `K` sees, the writes in flight are the register entries of earlier bundles not yet visible,
in log order, and `flagsP` holds the flags that land at `K + 1`. -/
structure Inv (p : Nat → Nat) (init : R → Val) (L : List (Entry R Val)) (K : Nat) (s : Backend.St) :
    Prop where
  g : ∀ d, s.g d = (valueAt p init (before p L K) (.g d) K).word
  a : ∀ d, s.a d = (valueAt p init (before p L K) (.a d) K).word
  mem : s.mem = (valueAt p init (before p L K) .mem K).mem
  flags : s.flags = (valueAt p init (before p L K) .flags K).flags
  sp : s.sp = (valueAt p init (before p L K) .sp K).word
  pend : s.pending =
    (L.filter fun e => decide (p e.1 < K) && decide (K < vis p e)).filterMap (pendOf p K)
  flagsP : s.flagsP =
    lastD (L.filter fun e => decide (p e.1 < K) && decide (e.2.1 = .flags) && decide (vis p e = K + 1))
      (fun e => some (e.2.2.1.flags.1, e.2.2.1.flags.2, 1)) none

theorem filter_filterMap {α β : Type} (l : List α) (P : α → Bool) (h : α → Option β) :
    (l.filter P).filterMap h = l.filterMap (fun x => if P x then h x else none) := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases hp : P x = true <;> simp [hp, ih, List.filterMap_cons]

theorem filterMap_congr' {α β : Type} {l : List α} {f g : α → Option β}
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.filterMap_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem filterMap_filter_map {α β γ : Type} (l : List α) (f : α → Option β) (Q : β → Bool)
    (g : β → γ) : ((l.filterMap f).filter Q).map g = l.filterMap (fun x => ((f x).filter Q).map g) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.filterMap_cons]
    cases hf : f x with
    | none => simp [ih]
    | some y => by_cases hq : Q y = true <;> simp [hq, ih, Option.filter]

theorem landing_split (p : Nat → Nat) (L : List (Entry R Val)) (hL : LogOk p L) (r : R) (K : Nat) :
    landing p L r K =
      L.filter (fun e => decide (p e.1 < K) && decide (e.2.1 = r) && decide (vis p e = K + 1)) ++
      L.filter (fun e => decide (p e.1 = K) && decide (e.2.1 = r) && decide (vis p e = K + 1)) := by
  have := filter_split (fun e : Entry R Val => p e.1)
    (fun e => decide (e.2.1 = r) && decide (vis p e = K + 1)) K hL.sortedP
  unfold landing
  have e1 : L.filter (fun e => decide (p e.1 ≤ K) && decide (e.2.1 = r) && decide (vis p e = K + 1)) =
      L.filter (fun e => (decide (e.2.1 = r) && decide (vis p e = K + 1)) && decide (p e.1 ≤ K)) :=
    List.filter_congr fun e _ => by
      generalize decide (p e.1 ≤ K) = a; generalize decide (e.2.1 = r) = b
      generalize decide (vis p e = K + 1) = c; cases a <;> cases b <;> cases c <;> rfl
  have e2 : L.filter (fun e => decide (p e.1 < K) && decide (e.2.1 = r) && decide (vis p e = K + 1)) =
      L.filter (fun e => (decide (e.2.1 = r) && decide (vis p e = K + 1)) && decide (p e.1 < K)) :=
    List.filter_congr fun e _ => by
      generalize decide (p e.1 < K) = a; generalize decide (e.2.1 = r) = b
      generalize decide (vis p e = K + 1) = c; cases a <;> cases b <;> cases c <;> rfl
  have e3 : L.filter (fun e => decide (p e.1 = K) && decide (e.2.1 = r) && decide (vis p e = K + 1)) =
      L.filter (fun e => (decide (e.2.1 = r) && decide (vis p e = K + 1)) && decide (p e.1 = K)) :=
    List.filter_congr fun e _ => by
      generalize decide (p e.1 = K) = a; generalize decide (e.2.1 = r) = b
      generalize decide (vis p e = K + 1) = c; cases a <;> cases b <;> cases c <;> rfl
  rw [e1, e2, e3]; exact this

theorem map_filterMap' {α β : Type} (l : List α) (g : α → β) :
    l.map g = l.filterMap (fun x => some (g x)) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.filterMap_cons, ih]

/-- Filtering the bundle's writes is filtering the log. -/
theorem bundle_filter (p : Nat → Nat) (L : List (Entry R Val)) (K : Nat) (P : R × Val × Nat → Bool) :
    ((L.filter fun e => decide (p e.1 = K)).map (·.2)).filter P =
      (L.filter fun e => decide (p e.1 = K) && P e.2).map (·.2) := by
  rw [List.filter_map, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro e _
  exact Bool.and_comm _ _

/-- Both sides as one `filterMap` over the log, compared entry by entry. -/
theorem fm_eq {β : Type} (L : List (Entry R Val)) (f g : Entry R Val → Option β)
    (h : ∀ e ∈ L, f e = g e) : L.filterMap f = L.filterMap g := filterMap_congr' h

section close
variable (p : Nat → Nat) (init : R → Val) (L : List (Entry R Val)) (K : Nat)

theorem close_g (hL : LogOk p L) (hlat : ∀ e ∈ L, latOk e.2.1 e.2.2.2) (s : Backend.St)
    (hI : Inv p init L K s) (d : G) :
    (putAll (age s) ((L.filter fun e => decide (p e.1 = K)).map (·.2))).g d =
      (valueAt p init (before p L (K + 1)) (.g d) (K + 1)).word := by
  rw [putAll_g, age_g, hI.pend, valueAt_succ p init L hL, lastD_comp _ _ Val.word, ← hI.g d,
    landing_split p L hL, lastD_append, bundle_filter, lastD_map]
  have i1 : ((L.filter fun e => decide (p e.1 < K) && decide (K < vis p e)).filterMap (pendOf p K)).filter
      (fun x => decide (x.2.2 ≤ 1) && decide (x.1 = d)) =
      (L.filter fun e => decide (p e.1 < K) && decide (e.2.1 = .g d) && decide (vis p e = K + 1)).map
        (fun e => (d, e.2.2.1.word, 1)) := by
    have := filterMap_filter_map (L.filter fun e => decide (p e.1 < K) && decide (K < vis p e))
      (pendOf p K) (fun x => decide (x.2.2 ≤ 1) && decide (x.1 = d)) id
    rw [List.map_id] at this
    rw [this, filter_filterMap, map_filterMap', filter_filterMap]
    apply fm_eq
    intro e he
    have hl := hlat e he
    rcases e with ⟨i, r, v, Lt⟩
    cases r with
    | g d' =>
      simp only [pendOf, vis, latOk] at hl ⊢
      by_cases h1 : p i < K <;> by_cases h2 : K < p i + Lt <;> by_cases h3 : p i + Lt = K + 1 <;>
        by_cases h4 : d' = d <;> simp [h1, h2, h3, h4, Option.filter] <;> omega
    | _ => simp [pendOf]
  rw [i1, lastD_map]
  have i2 : L.filter (fun e => decide (p e.1 = K) && (decide (e.2.1 = .g d) && decide (e.2.2.2 - 1 = 0))) =
      L.filter (fun e => decide (p e.1 = K) && decide (e.2.1 = .g d) && decide (vis p e = K + 1)) := by
    apply filter_congr'
    intro e he
    have hl := hlat e he
    rcases e with ⟨i, r, v, Lt⟩
    cases r with
    | g d' =>
      simp only [vis, latOk] at hl ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro ⟨h1, h2, h3⟩; refine ⟨⟨h1, h2⟩, ?_⟩; apply decide_eq_true; omega
      · intro ⟨⟨h1, h2⟩, h3⟩; refine ⟨h1, h2, ?_⟩; have := of_decide_eq_true h3; omega
    | _ => simp
  rw [i2]
  rfl

theorem landing_one (_hL : LogOk p L) (r : R) (h1 : ∀ e ∈ L, e.2.1 = r → e.2.2.2 = 1) :
    landing p L r K = L.filter (fun e => decide (p e.1 = K) && decide (e.2.1 = r)) := by
  unfold landing
  apply filter_congr'
  intro e he
  have h1e := h1 e he
  unfold vis
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨⟨a, b⟩, c⟩; have := h1e b; exact ⟨by omega, b⟩
  · intro ⟨a, b⟩; have := h1e b; exact ⟨⟨by omega, b⟩, by omega⟩

theorem close_one {β : Type} (hL : LogOk p L) (s : Backend.St) (r : R) (c : Backend.St → β) (f : Val → β)
    (h1 : ∀ e ∈ L, e.2.1 = r → e.2.2.2 = 1)
    (hput : ∀ W t, c (putAll t W) = lastD (W.filter fun e => decide (e.1 = r)) (fun e => f e.2.1) (c t))
    (hage : c (age s) = c s) (hI : c s = f (valueAt p init (before p L K) r K)) :
    c (putAll (age s) ((L.filter fun e => decide (p e.1 = K)).map (·.2))) =
      f (valueAt p init (before p L (K + 1)) r (K + 1)) := by
  rw [hput, hage, hI, valueAt_succ p init L hL, lastD_comp _ _ f, landing_one p L K hL r h1,
    bundle_filter, lastD_map]
  rfl

theorem age_pending (s : Backend.St) : (age s).pending =
    (s.pending.filter fun x => decide (1 < x.2.2)).map (fun x => (x.1, x.2.1, x.2.2 - 1)) := by
  simp only [age]

theorem age_flags_of {α : Type} (s : Backend.St) (l : List α) (f : α → Word × FlagY)
    (h : s.flagsP = lastD l (fun e => some ((f e).1, (f e).2, 1)) none) :
    (age s).flags = lastD l f s.flags ∧ (age s).flagsP = none := by
  unfold lastD at h ⊢
  cases hl : l.getLast? with
  | none => rw [hl] at h; simp [age, h]
  | some x => rw [hl] at h; simp [age, h]

theorem close_pend (hL : LogOk p L) (hlat : ∀ e ∈ L, latOk e.2.1 e.2.2.2) (s : Backend.St)
    (hI : Inv p init L K s) :
    (putAll (age s) ((L.filter fun e => decide (p e.1 = K)).map (·.2))).pending =
      (L.filter fun e => decide (p e.1 < K + 1) && decide (K + 1 < vis p e)).filterMap
        (pendOf p (K + 1)) := by
  rw [putAll_pending, age_pending, hI.pend]
  have hs := filter_split (fun e : Entry R Val => p e.1) (fun e => decide (K + 1 < vis p e)) K hL.sortedP
  have e0 : L.filter (fun e => decide (p e.1 < K + 1) && decide (K + 1 < vis p e)) =
      L.filter (fun e => decide (K + 1 < vis p e) && decide (p e.1 ≤ K)) := by
    apply filter_congr'; intro e _
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [e0, hs, List.filterMap_append]
  congr 1
  · rw [filterMap_filter_map, filter_filterMap, filter_filterMap]
    apply fm_eq
    intro e he
    have hl := hlat e he
    rcases e with ⟨i, r, v, Lt⟩
    cases r with
    | g d =>
      simp only [pendOf, vis, latOk] at hl ⊢
      by_cases h1 : p i < K <;> by_cases h2 : K < p i + Lt <;> by_cases h3 : K + 1 < p i + Lt <;>
        simp [h1, h2, h3, Option.filter] <;> omega
    | _ => simp [pendOf]
  · rw [List.filterMap_map, filter_filterMap, filter_filterMap]
    apply fm_eq
    intro e he
    have hl := hlat e he
    rcases e with ⟨i, r, v, Lt⟩
    cases r with
    | g d =>
      simp only [pendOf, vis, latOk, Function.comp, delayed] at hl ⊢
      by_cases h1 : p i = K
      · subst h1
        by_cases h3 : Lt - 1 = 0
        · have : ¬ p i + 1 < p i + Lt := by omega
          simp [h3, this]
        · have : p i + 1 < p i + Lt := by omega
          simp [h3, this]; omega
      · simp [h1]
    | _ => simp [Function.comp, delayed, pendOf]

theorem close (hL : LogOk p L) (hlat : ∀ e ∈ L, latOk e.2.1 e.2.2.2) (s : Backend.St)
    (hI : Inv p init L K s) :
    Inv p init L (K + 1) (putAll (age s) ((L.filter fun e => decide (p e.1 = K)).map (·.2))) := by
  have hone : ∀ r, (∀ L', latOk r L' → L' = 1) → ∀ e ∈ L, e.2.1 = r → e.2.2.2 = 1 := by
    intro r h e he hr; have := hlat e he; rw [hr] at this; exact h _ this
  have hflP := hI.flagsP
  obtain ⟨hagef, hagefP⟩ := age_flags_of s _ (fun (e : Entry R Val) => e.2.2.1.flags) hflP
  refine ⟨close_g p init L K hL hlat s hI, ?_, ?_, ?_, ?_, close_pend p init L K hL hlat s hI, ?_⟩
  · intro d
    exact close_one p init L K hL s (.a d) (fun t => t.a d) Val.word
      (hone _ fun _ h => by simpa [latOk] using h) (putAll_a d) rfl (hI.a d)
  · exact close_one p init L K hL s .mem (fun t => t.mem) Val.mem
      (hone _ fun _ h => by simpa [latOk] using h) putAll_mem rfl hI.mem
  · -- flags: what lands at `K + 1` was written by `cmp`s of bundle `K − 1`
    rw [putAll_flags, hagef, hI.flags, valueAt_succ p init L hL, lastD_comp _ _ Val.flags,
      landing_split p L hL]
    have : L.filter (fun e => decide (p e.1 = K) && decide (e.2.1 = .flags) && decide (vis p e = K + 1)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      have hl := hlat e he
      rcases e with ⟨i, r, v, Lt⟩
      cases r with
      | flags =>
        simp only [latOk] at hl
        intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq, vis] at h
        have := of_decide_eq_true h.2
        omega
      | _ => simp
    rw [this, lastD_append, lastD_nil]
    rfl
  · exact close_one p init L K hL s .sp (fun t => t.sp) Val.word
      (hone _ fun _ h => by simpa [latOk] using h) putAll_sp rfl hI.sp
  · rw [putAll_flagsP, hagefP, bundle_filter, lastD_map]
    have : L.filter (fun e => decide (p e.1 = K) && decide (e.2.1 = .flags)) =
        L.filter (fun e => decide (p e.1 < K + 1) && decide (e.2.1 = .flags) && decide (vis p e = K + 1 + 1)) := by
      apply filter_congr'
      intro e he
      have hl := hlat e he
      rcases e with ⟨i, r, v, Lt⟩
      cases r with
      | flags =>
        simp only [latOk] at hl
        subst hl
        unfold vis
        simp only [Bool.and_eq_true, decide_eq_true_iff]
        constructor
        · intro ⟨h1, _⟩; exact ⟨⟨by omega, trivial⟩, by omega⟩
        · intro ⟨⟨_, _⟩, h3⟩; exact ⟨by omega, trivial⟩
      | _ => simp
    rw [this]
    rfl

end close

/-! ## The bundled run -/

/-- A run in progress: `s` is the state before the open bundle `K`, `t` what its ops have
written so far (onto `age s`). -/
structure MS where
  s : Backend.St
  t : Backend.St
  K : Nat

/-- **The bundle step** (the modelling assumption): every op of bundle `b` reads the state `s`
before it; they write, in order, onto `s` after its in-flight writes have aged once. With one op
it is `step`. `Pack/PackedRun.lean` runs programs with it, and the packed backend cases run with
it agree with the ISS (docs/PACK.md). -/
def stepB (s : Backend.St) (b : List Op) : Backend.St := b.foldl (exec s) (age s)

theorem stepB_single (s : Backend.St) (op : Op) : stepB s [op] = Backend.step s op := rfl

/-- Close the open bundle and open the next one. -/
def MS.close (m : MS) : MS := ⟨m.t, age m.t, m.K + 1⟩

def closeN : Nat → MS → MS
  | 0, m => m
  | n + 1, m => closeN n m.close

def MS.start (s0 : Backend.St) : MS := ⟨s0, age s0, 0⟩

/-- Op number `i` runs in bundle `p i`: close the bundles before it, then execute it into the
open one (it reads the state before the bundle). -/
def MS.feed (p : Nat → Nat) (m : MS) (i : Nat) (op : Op) : MS :=
  let m' := closeN (p i - m.K) m
  { m' with t := exec m'.s m'.t op }

def runFrom (p : Nat → Nat) : Nat → List Op → MS → MS
  | _, [], m => m
  | i, op :: ops, m => runFrom p (i + 1) ops (m.feed p i op)

/-- The ops of `xs` at positions `p`, bundled; the last bundle stays open. -/
def runB (p : Nat → Nat) (xs : List Op) (s0 : Backend.St) : MS := runFrom p 0 xs (MS.start s0)

theorem runFrom_snoc (p : Nat → Nat) (op : Op) :
    ∀ (ys : List Op) (i : Nat) (m : MS),
      runFrom p i (ys ++ [op]) m = (runFrom p i ys m).feed p (i + ys.length) op := by
  intro ys
  induction ys with
  | nil => intro i m; rfl
  | cons y ys ih =>
    intro i m
    simp only [List.cons_append, runFrom]
    rw [ih]
    simp only [List.length_cons]
    rw [show i + 1 + ys.length = i + (ys.length + 1) by omega]

theorem runB_snoc (p : Nat → Nat) (xs : List Op) (op : Op) (s0 : Backend.St) :
    runB p (xs ++ [op]) s0 = (runB p xs s0).feed p xs.length op := by
  unfold runB; rw [runFrom_snoc]; simp

/-- Feeding the ops of one bundle into a freshly opened bundle builds `stepB`: the run `MS`
executes exactly the bundle step. -/
theorem feeds_stepB (s : Backend.St) (K : Nat) : ∀ (b : List Op) (t : Backend.St),
    (b.foldl (fun (m : MS) op => { m with t := exec m.s m.t op }) ⟨s, t, K⟩).t = b.foldl (exec s) t := by
  intro b
  induction b with
  | nil => intro t; rfl
  | cons op b ih => intro t; exact ih (exec s t op)

theorem closeN_K : ∀ n (m : MS), (closeN n m).K = m.K + n
  | 0, _ => rfl
  | n + 1, m => by simp only [closeN]; rw [closeN_K n m.close]; simp only [MS.close]; omega

/-! ## The invariant along the run -/

section run
variable (p : Nat → Nat) (init : R → Val)

/-- The run so far against the log so far. -/
structure J (L : List (Entry R Val)) (m : MS) : Prop where
  inv : Inv p init L m.K m.s
  t : m.t = putAll (age m.s) ((L.filter fun e => decide (p e.1 = m.K)).map (·.2))
  le : ∀ e ∈ L, p e.1 ≤ m.K

theorem J.close {L : List (Entry R Val)} {m : MS} (hL : LogOk p L)
    (hlat : ∀ e ∈ L, latOk e.2.1 e.2.2.2) (h : J p init L m) : J p init L m.close := by
  have hnil : L.filter (fun e => decide (p e.1 = m.K + 1)) = [] := by
    rw [List.filter_eq_nil_iff]; intro e he; have := h.le e he; simp; omega
  refine ⟨?_, ?_, ?_⟩
  · show Inv p init L (m.K + 1) m.t
    rw [h.t]; exact ScalarSim.close p init L m.K hL hlat m.s h.inv
  · show age m.t = putAll (age m.t) ((L.filter fun e => decide (p e.1 = m.K + 1)).map (·.2))
    rw [hnil]; rfl
  · intro e he; have := h.le e he; show p e.1 ≤ m.K + 1; omega

theorem J.closeN {L : List (Entry R Val)} (hL : LogOk p L) (hlat : ∀ e ∈ L, latOk e.2.1 e.2.2.2) :
    ∀ n (m : MS), J p init L m → J p init L (closeN n m)
  | 0, _, h => h
  | n + 1, _, h => J.closeN hL hlat n _ (h.close p init hL hlat)

/-- The state's resources, against `valueAt`. -/
def proj : R → Val → Val
  | .g _, v => .w v.word
  | .a _, v => .w v.word
  | .mem, v => .m v.mem
  | .flags, v => .fl v.flags
  | .sp, v => .w v.word

theorem Inv.get {L : List (Entry R Val)} {K : Nat} {s : Backend.St} (h : Inv p init L K s) (r : R) :
    get r s = proj r (valueAt p init (before p L K) r K) := by
  cases r with
  | g d => simp only [ScalarSound.get, proj]; rw [h.g d]
  | a d => simp only [ScalarSound.get, proj]; rw [h.a d]
  | mem => simp only [ScalarSound.get, proj]; rw [h.mem]
  | flags => simp only [ScalarSound.get, proj]; rw [h.flags]
  | sp => simp only [ScalarSound.get, proj]; rw [h.sp]

theorem outs_proj (op : Op) (rd : R → Val) : outs op (fun r => proj r (rd r)) = outs op rd := by
  cases op <;> rfl

theorem Inv.append {L new : List (Entry R Val)} {K : Nat} {s : Backend.St} (hnew : ∀ e ∈ new, K ≤ p e.1)
    (h : Inv p init L K s) : Inv p init (L ++ new) K s := by
  have hb : before p (L ++ new) K = before p L K := by
    unfold before
    rw [List.filter_append]
    have : new.filter (fun e => decide (p e.1 < K)) = [] := by
      rw [List.filter_eq_nil_iff]; intro e he; have := hnew e he; simp; omega
    rw [this, List.append_nil]
  have hp : ∀ (P : Entry R Val → Bool),
      (L ++ new).filter (fun e => decide (p e.1 < K) && P e) = L.filter (fun e => decide (p e.1 < K) && P e) := by
    intro P
    rw [List.filter_append]
    have : new.filter (fun e => decide (p e.1 < K) && P e) = [] := by
      rw [List.filter_eq_nil_iff]; intro e he; have := hnew e he; simp; omega
    rw [this, List.append_nil]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d; rw [hb]; exact h.g d
  · intro d; rw [hb]; exact h.a d
  · rw [hb]; exact h.mem
  · rw [hb]; exact h.flags
  · rw [hb]; exact h.sp
  · rw [h.pend, hp]
  · rw [h.flagsP]
    have := hp (fun e => decide (e.2.1 = .flags) && decide (vis p e = K + 1))
    simp only [Bool.and_assoc] at this ⊢
    rw [this]

/-- A read at `K` sees nothing written in bundle `K` or later. -/
theorem valueAt_before (L : List (Entry R Val)) (hlat : ∀ e ∈ L, 1 ≤ e.2.2.2) (r : R) (K : Nat) :
    valueAt p init (before p L K) r K = valueAt p init L r K := by
  unfold valueAt visibleAt before
  rw [List.filter_filter]
  have : L.filter (fun e => (decide (e.2.1 = r) && decide (vis p e ≤ K)) && decide (p e.1 < K)) =
      L.filter (fun e => decide (e.2.1 = r) && decide (vis p e ≤ K)) := by
    apply filter_congr'; intro e he; have := hlat e he
    simp only [Bool.and_eq_true, decide_eq_true_eq, vis]
    constructor
    · intro h; exact h.1
    · intro h; have h2 := of_decide_eq_true h.2; exact ⟨h, by omega⟩
  rw [this]

theorem putAll_append (t : Backend.St) (W1 W2 : List (R × Val × Nat)) :
    putAll t (W1 ++ W2) = putAll (putAll t W1) W2 := by
  unfold putAll; rw [List.foldl_append]

theorem logOk_of (hmono : ∀ i j, i ≤ j → p i ≤ p j) (xs : List Op) :
    LogOk p (log sem xs p init) := by
  have hw := log_wf sem sem_lawful xs p init
  refine ⟨log_sorted sem p init xs, hw.2, ?_, hmono⟩
  intro e he
  obtain ⟨op, _, h⟩ := hw.1 e he
  exact sem_lawful.lat_pos op _ _ h

theorem latOk_of (xs : List Op) : ∀ e ∈ log sem xs p init, latOk e.2.1 e.2.2.2 := by
  intro e he
  obtain ⟨op, _, h⟩ := (log_wf sem sem_lawful xs p init).1 e he
  exact wrs_latOk op _ _ h

/-- No op of a bundle reads the memory or `sp` after an earlier op of the same bundle wrote it
(the stores and `sp` updates write onto the bundle's state), and the flags have landed for an op that needs them so (`now`). -/
def NoRMW (xs : List Op) : Prop :=
  (∀ i j opi opj, xs[i]? = some opi → xs[j]? = some opj → i < j → p i = p j → ∀ Lt,
    ((R.mem, Lt) ∈ wrs opi → R.mem ∉ rds opj) ∧ ((R.sp, Lt) ∈ wrs opi → R.sp ∉ rds opj)) ∧
  ∀ i j opi opj, xs[i]? = some opi → xs[j]? = some opj → i < j → ∀ Lt,
    (R.flags, Lt) ∈ wrs opi → R.flags ∈ now opj → p i + Lt ≤ p j

theorem feed_J (hmono : ∀ i j, i ≤ j → p i ≤ p j) (ys : List Op) (op : Op) (m : MS)
    (hJ : J p init (log sem ys p init) m) (hK : m.K ≤ p ys.length) (hst : straight op = true)
    (hrmw : ∀ i opi, ys[i]? = some opi → p i = p ys.length → ∀ Lt,
      ((R.mem, Lt) ∈ wrs opi → R.mem ∉ rds op) ∧ ((R.sp, Lt) ∈ wrs opi → R.sp ∉ rds op))
    (hnow : ∀ i opi, ys[i]? = some opi → ∀ Lt, (R.flags, Lt) ∈ wrs opi → R.flags ∈ now op → p i + Lt ≤ p ys.length) :
    J p init (log sem (ys ++ [op]) p init) (m.feed p ys.length op) := by
  have hL := logOk_of p init hmono ys
  have hlat := latOk_of p init ys
  have hJ' := J.closeN p init hL hlat (p ys.length - m.K) m hJ
  have hK' : (closeN (p ys.length - m.K) m).K = p ys.length := by rw [closeN_K]; omega
  unfold MS.feed
  generalize closeN (p ys.length - m.K) m = m' at hJ' hK' ⊢
  rw [log_snoc]
  have hwf := (log_wf sem sem_lawful ys p init).1
  have hnew : ∀ e ∈ newOf sem p init (log sem ys p init) ys.length op, e.1 = ys.length := by
    unfold newOf; intro e he; obtain ⟨x, _, rfl⟩ := List.mem_map.mp he; rfl
  -- no store or `sp` update of this bundle before a reader of them
  have hno : ∀ r, (r = R.mem ∨ r = R.sp) → r ∈ rds op →
      (log sem ys p init).filter (fun e => decide (p e.1 = m'.K) && decide (e.2.1 = r)) = [] := by
    intro r hr hrd
    rw [List.filter_eq_nil_iff]
    intro e he hP
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
    obtain ⟨opi, hi, hw⟩ := hwf e he
    have h := hrmw e.1 opi hi (by rw [hP.1, hK']) e.2.2.2
    rcases hr with hr | hr
    · subst hr; rw [hP.2] at hw; exact h.1 hw hrd
    · subst hr; rw [hP.2] at hw; exact h.2 hw hrd
  have hmem : R.mem ∈ rds op → m'.t.mem = m'.s.mem := by
    intro hrd
    rw [hJ'.t, putAll_mem, bundle_filter, hno _ (Or.inl rfl) hrd]; rfl
  have hsp : R.sp ∈ rds op → m'.t.sp = m'.s.sp := by
    intro hrd
    rw [hJ'.t, putAll_sp, bundle_filter, hno _ (Or.inr rfl) hrd]; rfl
  have hfl : R.flags ∈ now op → m'.t.flags = m'.s.flags := by
    intro hrd
    have hP : m'.s.flagsP = none := by
      rw [hJ'.inv.flagsP, List.filter_eq_nil_iff.mpr]
      · rfl
      · intro e he hP
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
        obtain ⟨opi, hi, hw⟩ := hwf e he
        rw [hP.1.2] at hw
        have := hnow e.1 opi hi e.2.2.2 hw hrd
        have hv := hP.2
        unfold vis at hv
        omega
    rw [hJ'.t, putAll_flags]
    unfold age; rw [hP]
  refine ⟨?_, ?_, ?_⟩
  · exact Inv.append p init (fun e he => by rw [hnew e he, hK']; exact Nat.le_refl _) hJ'.inv
  · show exec m'.s m'.t op = _
    rw [exec_eq m'.s m'.t op hst hmem hsp hfl, List.filter_append, List.map_append, putAll_append,
      ← hJ'.t]
    have hself : (newOf sem p init (log sem ys p init) ys.length op).filter
        (fun e => decide (p e.1 = m'.K)) = newOf sem p init (log sem ys p init) ys.length op :=
      List.filter_eq_self.mpr (fun e he => by simp [hnew e he, hK'])
    rw [hself]
    unfold newOf
    rw [List.map_map]
    have hid : ((fun x : Entry R Val => x.2) ∘ fun e => (ys.length, e)) = id := rfl
    rw [hid, List.map_id]
    congr 1
    have : (fun r => ScalarSound.get r m'.s) =
        fun r => proj r (valueAt p init (log sem ys p init) r (p ys.length)) := by
      funext r
      rw [hJ'.inv.get p init r, valueAt_before p init _ hL.lat, hK']
    show outs op (fun r => ScalarSound.get r m'.s) = _
    rw [this, outs_proj]
    rfl
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact hJ'.le e h
    · rw [hnew e h, hK']; exact Nat.le_refl _

theorem J_start (s0 : Backend.St) (hq : s0.Quiet) :
    J p (fun r => ScalarSound.get r s0) [] (MS.start s0) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, by simp⟩ <;> (try intro) <;>
    simp [MS.start, valueAt, visibleAt, before, pick, ScalarSound.get, Val.word, Val.mem, Val.flags,
      lastD, hq.1, hq.2]

theorem run_J (s0 : Backend.St) (hq : s0.Quiet) (hmono : ∀ i j, i ≤ j → p i ≤ p j) :
    ∀ xs : List Op, (∀ op ∈ xs, straight op = true) → NoRMW p xs →
      J p (fun r => ScalarSound.get r s0) (log sem xs p (fun r => ScalarSound.get r s0)) (runB p xs s0) ∧
      ∀ j, xs.length ≤ j → (runB p xs s0).K ≤ p j := by
  intro xs
  induction xs using snoc_induction with
  | h0 => intro _ _; exact ⟨J_start p s0 hq, fun _ _ => Nat.zero_le _⟩
  | h1 ys y ih =>
    intro hst hrmw
    have hrmw' : NoRMW p ys := by
      have up : ∀ {i : Nat} {op : Op}, ys[i]? = some op → (ys ++ [y])[i]? = some op := fun hi => by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi
      refine ⟨?_, fun i j opi opj hi hj hij => hrmw.2 i j opi opj (up hi) (up hj) hij⟩
      intro i j opi opj hi hj hij hp
      exact hrmw.1 i j opi opj (by rw [List.getElem?_append_left (by
        have := (List.getElem?_eq_some_iff.mp hi).1; exact this)]; exact hi)
        (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]; exact hj) hij hp
    obtain ⟨hJ, hK⟩ := ih (fun op h => hst op (List.mem_append_left _ h)) hrmw'
    rw [runB_snoc]
    refine ⟨feed_J p _ hmono ys y _ hJ (hK _ (Nat.le_refl _)) (hst y (by simp)) ?_ (fun i opi hi => hrmw.2 i ys.length opi y
      (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi) (by simp) (List.getElem?_eq_some_iff.mp hi).1), ?_⟩
    · intro i opi hi hp Lt
      have hlt : i < ys.length := (List.getElem?_eq_some_iff.mp hi).1
      exact hrmw.1 i ys.length opi y (by rw [List.getElem?_append_left hlt]; exact hi) (by simp) hlt hp Lt
    · intro j hj
      simp only [List.length_append, List.length_singleton] at hj
      show (closeN _ _).K ≤ p j
      rw [closeN_K]
      have := hK ys.length (Nat.le_refl _)
      have := hmono ys.length j (by omega)
      omega

/-- **The bundled run computes the timed semantics.** After the last bundle and 8 more (the
longest latency is 7), every resource holds the value `Timed.valueEnd` gives it. -/
theorem run_final (s0 : Backend.St) (hq : s0.Quiet) (hmono : ∀ i j, i ≤ j → p i ≤ p j) (xs : List Op)
    (hst : ∀ op ∈ xs, straight op = true) (hrmw : NoRMW p xs) (r : R) :
    ScalarSound.get r (closeN 8 (runB p xs s0)).s =
      proj r (valueEnd p (fun r => ScalarSound.get r s0)
        (log sem xs p (fun r => ScalarSound.get r s0)) r) := by
  obtain ⟨hJ, _⟩ := run_J p s0 hq hmono xs hst hrmw
  have hL := logOk_of p (fun r => ScalarSound.get r s0) hmono xs
  have hlat := latOk_of p (fun r => ScalarSound.get r s0) xs
  have hJ8 := J.closeN p _ hL hlat 8 _ hJ
  rw [hJ8.inv.get p _ r, closeN_K]
  congr 1
  have hb : before p (log sem xs p (fun r => ScalarSound.get r s0)) ((runB p xs s0).K + 8) =
      log sem xs p (fun r => ScalarSound.get r s0) := by
    unfold before
    apply List.filter_eq_self.mpr
    intro e he; have := hJ.le e he; simp; omega
  rw [hb]
  unfold valueAt valueEnd visibleAt
  congr 2
  apply filter_congr'
  intro e he
  have h1 := hJ.le e he
  have h2 := hlat e he
  have h3 : vis p e ≤ (runB p xs s0).K + 8 := by
    unfold vis
    rcases e with ⟨i, r', v, Lt⟩
    cases r' <;> simp only [latOk] at h2 <;> dsimp only at h1 ⊢ <;> omega
  simp [h3]

/-- Same view as the original gives no store or `sp` update before its reader in a bundle. -/
theorem noRMW_of_view (xs : List Op) (hv : SameView sem xs (fun i => i) p) : NoRMW p xs := by
  refine ⟨?_, fun i j opi opj hi hj hij Lt hw hn => hv.now j opj hj _ hn i opi hi hij Lt hw⟩
  intro i j opi opj hi hj hij hp Lt
  constructor
  · intro hw hr
    have hl : latOk R.mem Lt := wrs_latOk opi _ _ hw
    simp only [latOk] at hl
    have := (hv.reads j opj hj R.mem hr i opi hi hij Lt hw).mp (by omega)
    omega
  · intro hw hr
    have hl : latOk R.sp Lt := wrs_latOk opi _ _ hw
    simp only [latOk] at hl
    have := (hv.reads j opj hj R.sp hr i opi hi hij Lt hw).mp (by omega)
    omega

/-- The original itself, one op a bundle. -/
theorem noRMW_id (xs : List Op) (hv : SameView sem xs (fun i => i) p) : NoRMW (fun i => i) xs :=
  ⟨fun _ _ _ _ _ _ hij hp => absurd hp (Nat.ne_of_lt hij), fun i j opi opj hi hj hij Lt hw hn => by
    have hr : R.flags ∈ rds opj := by cases opj <;> simp [now, rds] at hn ⊢
    exact (hv.reads j opj hj _ hr i opi hi hij Lt hw).mpr (hv.now j opj hj _ hn i opi hi hij Lt hw)⟩

end run

/-! ## The original: one op per bundle is `runOps` -/

theorem runOps_app (a b : List Op) (s : Backend.St) : runOps (a ++ b) s = runOps b (runOps a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons x a ih => exact ih (Backend.step s x)

theorem runOps_snoc (xs : List Op) (op : Op) (s : Backend.St) :
    runOps (xs ++ [op]) s = Backend.step (runOps xs s) op := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (Backend.step s x)

theorem runB_id (s0 : Backend.St) : ∀ xs : List Op, xs ≠ [] →
    runB (fun i => i) xs s0 = ⟨runOps xs.dropLast s0, runOps xs s0, xs.length - 1⟩ := by
  intro xs
  induction xs using snoc_induction with
  | h0 => intro h; exact absurd rfl h
  | h1 ys y ih =>
    intro _
    rw [runB_snoc]
    by_cases hy : ys = []
    · subst hy; rfl
    · rw [ih hy]
      have hl : ys.length - (ys.length - 1) = 1 := by
        have : ys.length ≠ 0 := fun h => hy (List.length_eq_zero_iff.mp h)
        omega
      simp only [MS.feed, hl, closeN, MS.close, List.dropLast_concat, List.length_append,
        List.length_singleton, runOps_snoc]
      have : ys.length - 1 + 1 = ys.length + 1 - 1 := by
        have : ys.length ≠ 0 := fun h => hy (List.length_eq_zero_iff.mp h)
        omega
      rw [this]; rfl

theorem closeN_runOps : ∀ (d : Nat) (b : Backend.St) (k : Nat),
    (closeN d ⟨b, age b, k⟩).s = runOps (List.replicate d .nop) b
  | 0, _, _ => rfl
  | d + 1, b, k => by
    simp only [closeN, MS.close, List.replicate_succ, runOps]
    rw [closeN_runOps d (age b) (k + 1)]
    rfl

/-- **Packed code behaves like the original on the Lean machine.** Straight-line ops of the
backend at positions `p` (monotone, and every read with the same visible writers and every
resource with the same writer order as in the original: `Timed.SameView`, which the packer's
constraints give) end, after 8 drain bundles, with the registers, memory, flags and `sp` that the
original op list ends with on `runOps`, plus 7 `nop`s for the writes still in flight. -/
theorem packed_eq (p : Nat → Nat) (s0 : Backend.St) (hq : s0.Quiet) (xs : List Op) (hne : xs ≠ [])
    (hst : ∀ op ∈ xs, straight op = true) (hmono : ∀ i j, i ≤ j → p i ≤ p j)
    (hv : SameView sem xs (fun i => i) p) (r : R) :
    ScalarSound.get r (closeN 8 (runB p xs s0)).s =
      ScalarSound.get r (runOps (xs ++ List.replicate 7 .nop) s0) := by
  have hid : NoRMW (fun i => i) xs := by
    exact noRMW_id p xs hv
  rw [run_final p s0 hq hmono xs hst (noRMW_of_view p xs hv),
    ← final_congr sem sem_lawful xs (fun i => i) p _ hv,
    ← run_final (fun i => i) s0 hq (fun _ _ h => h) xs hst hid, runB_id s0 xs hne]
  rw [runOps_app]
  rfl

/-! ## The packer's constraints give the same view -/

/-- Op number `j` as an occurrence of the packer's constraint model (one op per position in the
original). -/
def occ (j : Nat) : Occ := ⟨j, 0, j, j, true⟩

/-- The writers of `r` in `xs`, with their latencies (`wrs`). -/
def wsOf (xs : List Op) (r : R) : List (Occ × Nat) :=
  xs.zipIdx.flatMap fun x => ((wrs x.1).filter fun w => decide (w.1 = r)).map fun w => (occ x.2, w.2)

/-- The readers of `r` in `xs` (`rds`). -/
def rsOf (xs : List Op) (r : R) : List (Occ × Option Nat) :=
  xs.zipIdx.flatMap fun x => if r ∈ rds x.1 then [(occ x.2, none)] else []

theorem mem_wsOf (xs : List Op) (r : R) (j : Nat) (op : Op) (L : Nat) (hj : xs[j]? = some op)
    (hw : (r, L) ∈ wrs op) : (occ j, L) ∈ wsOf xs r := by
  unfold wsOf
  refine List.mem_flatMap.mpr ⟨(op, j), List.mk_mem_zipIdx_iff_getElem?.mpr hj, ?_⟩
  exact List.mem_map.mpr ⟨(r, L), List.mem_filter.mpr ⟨hw, by simp⟩, rfl⟩

theorem mem_rsOf (xs : List Op) (r : R) (i : Nat) (op : Op) (hi : xs[i]? = some op)
    (hr : r ∈ rds op) : (occ i, none) ∈ rsOf xs r := by
  unfold rsOf
  refine List.mem_flatMap.mpr ⟨(op, i), List.mk_mem_zipIdx_iff_getElem?.mpr hi, ?_⟩
  simp [hr]

/-- At most one write of each resource (post-modify ops write two different ones). -/
theorem wrs_length (op : Op) (r : R) : ((wrs op).filter fun w => decide (w.1 = r)).length ≤ 1 := by
  cases op <;> simp only [wrs, List.filter_cons, List.filter_nil]
  all_goals (repeat' split)
  all_goals first
    | (simp_all; done)
    | (rename_i h1 h2; have e1 := of_decide_eq_true h1; have e2 := of_decide_eq_true h2
       subst e1; cases e2)

theorem flatMap_sublist_map {α β : Type} (l : List α) (f : α → List β) (g : α → β)
    (h : ∀ x ∈ l, List.Sublist (f x) [g x]) : List.Sublist (l.flatMap f) (l.map g) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.map_cons]
    exact (h x (by simp)).append (ih fun y hy => h y (by simp [hy]))

theorem wsOf_nodup (xs : List Op) (r : R) : ((wsOf xs r).map (·.1.ord)).Nodup := by
  have hsub : List.Sublist ((wsOf xs r).map (·.1.ord)) (xs.zipIdx.map (·.2)) := by
    unfold wsOf
    rw [List.map_flatMap]
    apply flatMap_sublist_map
    intro x _
    have hlen : (((wrs x.1).filter fun w => decide (w.1 = r)).map fun w => (occ x.2, w.2)).length ≤ 1 := by
      simp only [List.length_map]
      exact wrs_length x.1 r
    generalize hl : ((wrs x.1).filter fun w => decide (w.1 = r)).map (fun w => (occ x.2, w.2)) = l at hlen
    have hall : ∀ y ∈ l, y.1.ord = x.2 := by
      intro y hy; rw [← hl] at hy; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hy; rfl
    match l, hlen, hall with
    | [], _, _ => simp
    | [y], _, hall => simp [hall y (by simp)]
  have hnd : (xs.zipIdx.map (·.2)).Nodup := by
    rw [List.zipIdx_eq_zip_range']; simp [List.map_snd_zip]
    exact List.nodup_range'
  exact hnd.sublist hsub

/-- The writes of a resource have landed for every op that needs them so (`now`). -/
def Landed (p : Nat → Nat) (xs : List Op) : Prop :=
  ∀ i opi, xs[i]? = some opi → ∀ r ∈ now opi, ∀ j opj, xs[j]? = some opj → j < i → ∀ L, (r, L) ∈ wrs opj → p j + L ≤ p i

/-- **The packer's constraints give the same view.** Positions `p` that meet, for every resource,
the constraints `resCons` builds from the footprint (`wsOf`, `rsOf`) have the same view as the
original (`Timed.SameView`), by `resCons_order` and `resCons_visible`. -/
theorem sameView_of_resCons (xs : List Op) (p : Nat → Nat)
    (hsat : ∀ r, ∀ c ∈ resCons (wsOf xs r) (rsOf xs r), ((p c.1.ord : Nat) : Int) ≤ p c.2.1.ord + c.2.2)
    (hnow : Landed p xs) :
    SameView sem xs (fun i => i) p := by
  let P : Occ → Int := fun o => p o.ord
  refine ⟨?_, ?_, hnow⟩
  · intro i opi hi r hr j opj hj _ L hw
    have := resCons_visible (wsOf xs r) (rsOf xs r) P (wsOf_nodup xs r) (hsat r) (occ i, none)
      (mem_rsOf xs r i opi hi hr) (occ j, L) (mem_wsOf xs r j opj L hj hw)
    simp only [visAt, origPos, occ, P] at this
    constructor
    · intro h; have := this.mp (by omega); omega
    · intro h; have := this.mpr (by omega); omega
  · intro r j opj Lj k opk Lk hj hwj hk hwk
    have := resCons_order (wsOf xs r) (rsOf xs r) P (wsOf_nodup xs r) (hsat r) (occ j, Lj)
      (mem_wsOf xs r j opj Lj hj hwj) (occ k, Lk) (mem_wsOf xs r k opk Lk hk hwk)
    simp only [keyLe, visAt, origPos, occ, P] at this
    constructor
    · intro h; have := this.mp (by omega); omega
    · intro h; have := this.mpr (by omega); omega

/-- **End to end.** Backend ops at positions that are monotone and meet the packer's constraints
for the machine footprint run, bundled, to the state the original reaches. -/
theorem packed_eq_of_resCons (p : Nat → Nat) (s0 : Backend.St) (hq : s0.Quiet) (xs : List Op)
    (hne : xs ≠ []) (hst : ∀ op ∈ xs, straight op = true) (hmono : ∀ i j, i ≤ j → p i ≤ p j)
    (hsat : ∀ r, ∀ c ∈ resCons (wsOf xs r) (rsOf xs r), ((p c.1.ord : Nat) : Int) ≤ p c.2.1.ord + c.2.2)
    (hnow : Landed p xs)
    (r : R) :
    ScalarSound.get r (closeN 8 (runB p xs s0)).s =
      ScalarSound.get r (runOps (xs ++ List.replicate 7 .nop) s0) :=
  packed_eq p s0 hq xs hne hst hmono (sameView_of_resCons xs p hsat hnow) r

/-! ## Constraints over a larger occurrence list (the packer's real constraints)

`Measure` builds its constraints from the text model over the block *and* its window, with its
own occurrences (positions in the trace, `ord = ordAt …`). `sameView_of_superset` takes any
writer and reader lists that contain the machine footprint's, embedded by `e` (op `j` ↦ `e j`,
position `k0 + j`, `ord` in the order of `j`), with any further writers and readers (window ops,
writes the text model names but the machine does not make) and any exact read distance.
Constraints met over those lists give the same view. -/

theorem sameView_of_superset (xs : List Op) (p : Nat → Nat) (e : Nat → Occ) (k0 c0 : Int)
    (P : Occ → Int)
    (hpos : ∀ j, ((e j).pos : Int) = k0 + j)
    (hord : ∀ i j, (e i).ord ≤ (e j).ord ↔ i ≤ j)
    (hP : ∀ j, P (e j) = (p j : Int) + c0)
    (hsat : ∀ r, ∃ (ws : List (Occ × Nat)) (rs : List (Occ × Option Nat)),
      (∀ x ∈ wsOf xs r, (e x.1.ord, x.2) ∈ ws) ∧ (∀ y ∈ rsOf xs r, ∃ ex, (e y.1.ord, ex) ∈ rs) ∧
      (ws.map (·.1.ord)).Nodup ∧ ∀ c ∈ resCons ws rs, P c.1 ≤ P c.2.1 + c.2.2)
    (hnow : Landed p xs) :
    SameView sem xs (fun i => i) p := by
  refine ⟨?_, ?_, hnow⟩
  · intro i opi hi r hr j opj hj _ L hw
    obtain ⟨ws, rs, hws, hrs, hnd, hc⟩ := hsat r
    obtain ⟨ex, hex⟩ := hrs _ (mem_rsOf xs r i opi hi hr)
    have := resCons_visible ws rs P hnd hc (e i, ex) hex (e j, L)
      (hws _ (mem_wsOf xs r j opj L hj hw))
    simp only [visAt, origPos, hpos, hP] at this
    constructor
    · intro h; have := this.mp (by omega); omega
    · intro h; have := this.mpr (by omega); omega
  · intro r j opj Lj k opk Lk hj hwj hk hwk
    obtain ⟨ws, rs, hws, hrs, hnd, hc⟩ := hsat r
    have := resCons_order ws rs P hnd hc (e j, Lj) (hws _ (mem_wsOf xs r j opj Lj hj hwj))
      (e k, Lk) (hws _ (mem_wsOf xs r k opk Lk hk hwk))
    simp only [keyLe, visAt, origPos, hpos, hP, hord] at this
    constructor
    · intro h; have := this.mp (by omega); omega
    · intro h; have := this.mpr (by omega); omega

end Vspa.Pack.ScalarSim
