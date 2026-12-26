/-
The in-order greedy packetizer (toolchain layer T2; LLVM: Hexagon's `VLIWPacketizerList`), generic
in the op type and the bundle legality test, with its soundness theorem.

Input: a straight-line list of ops, each with its incoming *edges*: "this op sits at least `lo`
and (optionally) at most `hi` bundles after op `src`" (`src` earlier in the list). The timing
rules of the exposed pipeline become such edges (Pack/Deps.lean): a read `K−2` after a write is
`lo = 2`; "the result must still be the newest one" is a `hi`.

Greedy: ops keep their order (positions never decrease). Each op goes to the earliest position its
`lo` edges allow but not before the last bundle; it joins the last bundle if it may (position equal,
`legal (last bundle ++ [op])`), else opens a new bundle at `max(earliest, last+1)`. It fails if a `hi`
edge is broken or the op is illegal even alone. Gaps between positions are empty bundles (nops).

Theorem `pack_sound`: whatever `pack` returns is a schedule with
* one position per op, positions non-decreasing in list order;
* every edge kept (`lo` and `hi`), with `src` before its op;
* every non-empty bundle legal.
-/
namespace Vspa.Pack

/-- "At least `lo`, at most `hi` bundles after op `src`." -/
structure Edge where
  src : Nat
  lo : Nat
  hi : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- The ops (in list order) placed at position `b`. -/
def bundleAt {α : Type} (ops : List α) (ps : List Nat) (b : Nat) : List α :=
  ((ops.zip ps).filter (fun q => q.2 == b)).map (·.1)

/-- Greedy state: positions so far, the ops of the last bundle, the last position. -/
structure St (α : Type) where
  ps : List Nat
  cur : List α
  last : Nat

/-- Earliest position the `lo` edges allow, not before `last`. -/
def earliest (ps : List Nat) (es : List Edge) (last : Nat) : Nat :=
  es.foldl (fun m e => max m (ps.getD e.src 0 + e.lo)) last

def hiOk (ps : List Nat) (es : List Edge) (p : Nat) : Bool :=
  es.all fun e => match e.hi with
    | some h => decide (p ≤ ps.getD e.src 0 + h)
    | none => true

/-- Place one op. -/
def step {α : Type} (legal : List α → Bool) (st : St α) (x : α × List Edge) : Option (St α) :=
  let (op, es) := x
  if !(es.all fun e => decide (e.src < st.ps.length)) then none else
  let b0 := earliest st.ps es st.last
  if b0 = st.last ∧ st.cur ≠ [] ∧ legal (st.cur ++ [op]) = true then
    if hiOk st.ps es st.last then some ⟨st.ps ++ [st.last], st.cur ++ [op], st.last⟩ else none
  else
    let p := if st.cur = [] then b0 else max b0 (st.last + 1)
    if legal [op] ∧ hiOk st.ps es p then some ⟨st.ps ++ [p], [op], p⟩ else none

def go {α : Type} (legal : List α → Bool) : List (α × List Edge) → St α → Option (List Nat)
  | [], st => some st.ps
  | x :: xs, st => match step legal st x with
    | none => none
    | some st' => go legal xs st'

/-- The packetizer: a position per op. -/
def pack {α : Type} (legal : List α → Bool) (xs : List (α × List Edge)) : Option (List Nat) :=
  go legal xs ⟨[], [], 0⟩

/-! ## Specification -/

/-- What a schedule must satisfy. -/
structure Sched {α : Type} (legal : List α → Bool) (xs : List (α × List Edge)) (ps : List Nat) :
    Prop where
  length : ps.length = xs.length
  mono : ps.Pairwise (· ≤ ·)
  edges : ∀ k x, xs[k]? = some x → ∀ e ∈ x.2,
    e.src < k ∧ ps.getD e.src 0 + e.lo ≤ ps.getD k 0 ∧
    ∀ h, e.hi = some h → ps.getD k 0 ≤ ps.getD e.src 0 + h
  legal : ∀ b, bundleAt (xs.map (·.1)) ps b ≠ [] → legal (bundleAt (xs.map (·.1)) ps b) = true

/-- The greedy invariant over the ops placed so far. -/
structure Inv {α : Type} (legal : List α → Bool) (done : List (α × List Edge)) (st : St α) :
    Prop where
  sched : Sched legal done st.ps
  le_last : ∀ a ∈ st.ps, a ≤ st.last
  cur : st.cur = bundleAt (done.map (·.1)) st.ps st.last

/-! ## Lemmas -/

theorem bundleAt_append {α : Type} (ops : List α) (ps : List Nat) (op : α) (p b : Nat)
    (h : ops.length = ps.length) :
    bundleAt (ops ++ [op]) (ps ++ [p]) b =
      bundleAt ops ps b ++ (if p = b then [op] else []) := by
  unfold bundleAt
  rw [List.zip_append h]
  simp only [List.filter_append, List.map_append]
  congr 1
  by_cases hp : p = b <;> simp [hp]

theorem bundleAt_empty_above {α : Type} (ops : List α) (ps : List Nat) (last p : Nat)
    (hle : ∀ a ∈ ps, a ≤ last) (hp : last < p) : bundleAt ops ps p = [] := by
  unfold bundleAt
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro q hq
  have := hle q.2 (List.of_mem_zip hq).2
  simp only [beq_iff_eq]
  omega

theorem bundleAt_empty_ge {α : Type} (ops : List α) (ps : List Nat) (last p : Nat)
    (hle : ∀ a ∈ ps, a ≤ last) (h0 : bundleAt ops ps last = []) (hp : last ≤ p) :
    bundleAt ops ps p = [] := by
  rcases Nat.eq_or_lt_of_le hp with h | h
  · subst h; exact h0
  · exact bundleAt_empty_above ops ps last p hle h

theorem le_earliest_init (ps : List Nat) (es : List Edge) (m : Nat) : m ≤ earliest ps es m := by
  unfold earliest
  induction es generalizing m with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem le_earliest (ps : List Nat) (es : List Edge) (m : Nat) :
    ∀ e ∈ es, ps.getD e.src 0 + e.lo ≤ earliest ps es m := by
  unfold earliest
  induction es generalizing m with
  | nil => simp
  | cons e es ih =>
    intro e' he'
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp he' with h | h
    · subst h
      exact Nat.le_trans (Nat.le_max_right _ _) (le_earliest_init ps es _)
    · exact ih _ e' h

theorem hiOk_spec {ps : List Nat} {es : List Edge} {p : Nat} (h : hiOk ps es p = true) :
    ∀ e ∈ es, ∀ k, e.hi = some k → p ≤ ps.getD e.src 0 + k := by
  intro e he k hk
  unfold hiOk at h
  have := List.all_eq_true.mp h e he
  rw [hk] at this
  simpa using this

theorem getD_append_left (l : List Nat) (a n : Nat) (h : n < l.length) :
    (l ++ [a]).getD n 0 = l.getD n 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_last (l : List Nat) (a : Nat) : (l ++ [a]).getD l.length 0 = a := by
  simp [List.getD_eq_getElem?_getD]

/-- One step keeps the invariant. -/
theorem step_inv {α : Type} (legal : List α → Bool) (done : List (α × List Edge)) (st st' : St α)
    (x : α × List Edge) (hinv : Inv legal done st) (hs : step legal st x = some st') :
    Inv legal (done ++ [x]) st' := by
  obtain ⟨op, es⟩ := x
  obtain ⟨⟨hlen, hmono, hedges, hlegal⟩, hle, hcur⟩ := hinv
  have hlen' : (done.map (·.1)).length = st.ps.length := by simp [hlen]
  unfold step at hs
  simp only at hs
  by_cases hsrc : (es.all fun e => decide (e.src < st.ps.length)) = true
  rotate_left
  · simp [hsrc] at hs
  rw [if_neg (by simp [hsrc])] at hs
  have hsrc' : ∀ e ∈ es, e.src < st.ps.length := by
    intro e he; simpa using List.all_eq_true.mp hsrc e he
  -- the common part: place `op` at `p`, the last bundle becomes `c`
  have place : ∀ p (c : List α), st.last ≤ earliest st.ps es st.last →
      earliest st.ps es st.last ≤ p → hiOk st.ps es p = true →
      c = bundleAt (done.map (·.1)) st.ps p ++ [op] → legal c = true →
      st' = ⟨st.ps ++ [p], c, p⟩ → Inv legal (done ++ [(op, es)]) st' := by
    intro p c _ hb0 hhi hc hlc hst
    subst hst
    have hlp : st.last ≤ p := Nat.le_trans (le_earliest_init _ _ _) hb0
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simp [hlen]
    · rw [List.pairwise_append]
      refine ⟨hmono, by simp, ?_⟩
      intro a ha b hb
      simp at hb; subst hb
      exact Nat.le_trans (hle a ha) hlp
    · intro k y hk e he
      by_cases hkd : k < done.length
      · rw [List.getElem?_append_left hkd] at hk
        obtain ⟨h1, h2, h3⟩ := hedges k y hk e he
        have hk' : k < st.ps.length := by omega
        have hs' : e.src < st.ps.length := by omega
        refine ⟨h1, ?_, ?_⟩
        · rw [getD_append_left _ _ _ hk', getD_append_left _ _ _ hs']; exact h2
        · intro h hh
          rw [getD_append_left _ _ _ hk', getD_append_left _ _ _ hs']; exact h3 h hh
      · have hkl : done.length ≤ k := by omega
        rw [List.getElem?_append_right hkl] at hk
        have hk0 : k - done.length = 0 := by
          cases h : k - done.length with
          | zero => rfl
          | succ n => simp [h] at hk
        rw [hk0] at hk
        simp at hk
        subst hk
        have hkd' : k = st.ps.length := by omega
        subst hkd'
        have hs' := hsrc' e he
        refine ⟨hs', ?_, ?_⟩
        · rw [getD_append_last, getD_append_left _ _ _ hs']
          exact Nat.le_trans (le_earliest _ _ _ e he) hb0
        · intro h hh
          rw [getD_append_last, getD_append_left _ _ _ hs']
          exact hiOk_spec hhi e he h hh
    · intro b hb
      have hmap : (done ++ [(op, es)]).map (·.1) = done.map (·.1) ++ [op] := by simp
      rw [hmap, bundleAt_append _ _ _ _ _ hlen'] at hb ⊢
      by_cases hpb : p = b
      · subst hpb; simp only [if_true]; rw [← hc]; exact hlc
      · simp only [hpb, if_false, List.append_nil] at hb ⊢; exact hlegal b hb
    · intro a ha
      simp at ha
      rcases ha with ha | ha
      · exact Nat.le_trans (hle a ha) hlp
      · simp [ha]
    · simp only
      have hmap : (done ++ [(op, es)]).map (·.1) = done.map (·.1) ++ [op] := by simp
      rw [hmap, bundleAt_append _ _ _ _ _ hlen']
      simp [hc]
  by_cases hj : earliest st.ps es st.last = st.last ∧ st.cur ≠ [] ∧ legal (st.cur ++ [op]) = true
  · rw [if_pos hj] at hs
    by_cases hh : hiOk st.ps es st.last = true
    · rw [if_pos hh] at hs
      obtain ⟨hb, _, hl⟩ := hj
      exact place st.last (st.cur ++ [op]) (le_earliest_init _ _ _) (by omega) hh
        (by rw [hcur]) hl (Option.some.inj hs).symm
    · rw [if_neg hh] at hs; simp at hs
  · rw [if_neg hj] at hs
    by_cases hc : legal [op] = true ∧ hiOk st.ps es
        (if st.cur = [] then earliest st.ps es st.last else max (earliest st.ps es st.last) (st.last + 1)) = true
    · rw [if_pos hc] at hs
      have hb0 := le_earliest_init st.ps es st.last
      by_cases hc0 : st.cur = []
      · simp only [hc0, if_true] at hs hc
        refine place _ [op] hb0 (Nat.le_refl _) hc.2 ?_ hc.1 (Option.some.inj hs).symm
        rw [bundleAt_empty_ge _ _ st.last _ hle (by rw [← hcur, hc0]) hb0]; rfl
      · simp only [hc0, if_false] at hs hc
        refine place _ [op] hb0 (Nat.le_max_left _ _) hc.2 ?_ hc.1 (Option.some.inj hs).symm
        rw [bundleAt_empty_above _ _ st.last _ hle (by omega)]; rfl
    · rw [if_neg hc] at hs; simp at hs

theorem go_sound {α : Type} (legal : List α → Bool) :
    ∀ (rest done : List (α × List Edge)) (st : St α) (ps : List Nat),
      Inv legal done st → go legal rest st = some ps → Sched legal (done ++ rest) ps := by
  intro rest
  induction rest with
  | nil =>
    intro done st ps hinv hg
    simp [go] at hg; subst hg; simpa using hinv.sched
  | cons x xs ih =>
    intro done st ps hinv hg
    simp only [go] at hg
    cases hs : step legal st x with
    | none => rw [hs] at hg; simp at hg
    | some st' =>
      rw [hs] at hg
      have := ih (done ++ [x]) st' ps (step_inv legal done st st' x hinv hs) hg
      simpa using this

/-- **Soundness.** A schedule the packetizer returns keeps every edge, keeps the op order and has
only legal bundles. -/
theorem pack_sound {α : Type} (legal : List α → Bool) (xs : List (α × List Edge)) (ps : List Nat)
    (h : pack legal xs = some ps) : Sched legal xs ps := by
  have h0 : Inv legal [] (⟨[], [], 0⟩ : St α) :=
    ⟨⟨rfl, List.Pairwise.nil, by simp, by simp [bundleAt]⟩, by simp, by simp [bundleAt]⟩
  simpa using go_sound legal xs [] ⟨[], [], 0⟩ ps h0 h

/-! ## Output -/

/-- The bundles of a schedule, gaps included (empty lists: nop bundles). -/
def bundles {α : Type} (ops : List α) (ps : List Nat) : List (List α) :=
  match ps.getLast? with
  | none => []
  | some l => (List.range (l + 1)).map (bundleAt ops ps)

end Vspa.Pack
