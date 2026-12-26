/-
Timed dataflow semantics of a straight-line op list (toolchain layer T2, docs/PACK.md).

An op reads resources at its issue position and writes resources, each with a latency: a write
issued at position `P` with latency `L` is visible from position `P + L` on. A read at `K` sees the
newest visible write: the largest `P + L`, and among equal ones the later op. An op may decide
from what it read not to write a resource it could write (a conditional move).

`Sem` is such an op semantics: `outs op rd` lists the writes (resource, value, latency) of `op`
when its reads give `rd`; `rds` and `wrs` are the resources it may read and write. `log S xs p s0`
runs the ops of `xs` at positions `p` and records every write.

Theorem `log_congr` (the dataflow theorem): two position assignments under which every read has
the same set of visible potential writers, and every resource's potential writers come in the same
order of visibility, give the same writes, values included. With `final_congr`, the resources end
with the same values. Pack/Visibility.lean gives both hypotheses from the packer's constraints
(`resCons`), and a machine semantics is tied to this one per op set (Pack/ScalarSound.lean).
-/

namespace Vspa.Pack.Timed

variable {Op R V : Type}

structure Sem (Op R V : Type) where
  outs : Op → (R → V) → List (R × V × Nat)
  rds : Op → List R
  wrs : Op → List (R × Nat)
  /-- What an op reads with every write before it, visible or not: they have to be visible. -/
  now : Op → List R := fun _ => []

/-- The laws a semantics must satisfy: writes are declared, results depend only on declared
reads, latencies are at least 1, and an op writes a resource at most once. -/
structure Sem.Lawful (S : Sem Op R V) : Prop where
  outs_wrs : ∀ op rd e, e ∈ S.outs op rd → (e.1, e.2.2) ∈ S.wrs op
  outs_rds : ∀ op (rd rd' : R → V), (∀ r ∈ S.rds op, rd r = rd' r) → S.outs op rd = S.outs op rd'
  lat_pos : ∀ op r L, (r, L) ∈ S.wrs op → 1 ≤ L
  outs_nodup : ∀ op rd, ((S.outs op rd).map (·.1)).Nodup

/-- A recorded write: op index, resource, value, latency. -/
abbrev Entry (R V : Type) := Nat × R × V × Nat

def vis (p : Nat → Nat) (e : Entry R V) : Nat := p e.1 + e.2.2.2

/-- `a` is not newer than `b`: smaller visibility, or equal and not a later op. -/
def KeyLe (p : Nat → Nat) (a b : Entry R V) : Prop :=
  vis p a < vis p b ∨ (vis p a = vis p b ∧ a.1 ≤ b.1)

instance (p : Nat → Nat) (a b : Entry R V) : Decidable (KeyLe p a b) := by
  unfold KeyLe; exact inferInstance

def pickStep (p : Nat → Nat) (best : Option (Entry R V)) (e : Entry R V) : Option (Entry R V) :=
  match best with
  | none => some e
  | some b => if KeyLe p b e then some e else some b

/-- The newest entry of a list. -/
def pick (p : Nat → Nat) (l : List (Entry R V)) : Option (Entry R V) :=
  l.foldl (pickStep p) none

theorem KeyLe.trans {p : Nat → Nat} {a b c : Entry R V} (h1 : KeyLe p a b) (h2 : KeyLe p b c) :
    KeyLe p a c := by
  unfold KeyLe at *; omega

theorem KeyLe.refl (p : Nat → Nat) (a : Entry R V) : KeyLe p a a := by
  unfold KeyLe; omega

theorem foldl_pick_none (p : Nat → Nat) :
    ∀ (l : List (Entry R V)) (b0 : Option (Entry R V)),
      l.foldl (pickStep p) b0 = none → b0 = none ∧ l = [] := by
  intro l
  induction l with
  | nil => intro b0 h; exact ⟨h, rfl⟩
  | cons x xs ih =>
    intro b0 h
    have := (ih _ h).1
    cases b0 with
    | none => simp [pickStep] at this
    | some b => by_cases hk : KeyLe p b x <;> simp [pickStep, hk] at this

theorem foldl_pick_some (p : Nat → Nat) :
    ∀ (l : List (Entry R V)) (b0 : Option (Entry R V)) (m : Entry R V),
      l.foldl (pickStep p) b0 = some m →
      (b0 = some m ∨ m ∈ l) ∧ (∀ b, b0 = some b → KeyLe p b m) ∧ ∀ e ∈ l, KeyLe p e m := by
  intro l
  induction l with
  | nil =>
    intro b0 m h
    simp only [List.foldl_nil] at h
    subst h
    exact ⟨Or.inl rfl, fun _ hb => by cases hb; exact KeyLe.refl p _, by simp⟩
  | cons x xs ih =>
    intro b0 m h
    obtain ⟨h1, h2, h3⟩ := ih _ m h
    -- what the first step made of b0 and x
    have hx : KeyLe p x m ∧ ∀ b, b0 = some b → KeyLe p b m := by
      cases b0 with
      | none =>
        simp only [pickStep] at h2
        exact ⟨h2 x rfl, fun _ hb => by cases hb⟩
      | some b =>
        by_cases hk : KeyLe p b x
        · simp only [pickStep, hk, if_true] at h2
          have := h2 x rfl
          exact ⟨this, fun b' hb' => by cases hb'; exact hk.trans this⟩
        · simp only [pickStep, hk, if_false] at h2
          have hbm := h2 b rfl
          have hxb : KeyLe p x b := by unfold KeyLe at hk ⊢; omega
          exact ⟨hxb.trans hbm, fun b' hb' => by cases hb'; exact hbm⟩
    refine ⟨?_, hx.2, ?_⟩
    · rcases h1 with h | h
      · cases b0 with
        | none => simp only [pickStep, Option.some.injEq] at h; subst h; simp
        | some b =>
          by_cases hk : KeyLe p b x
          · simp only [pickStep, hk, if_true, Option.some.injEq] at h; subst h; simp
          · simp only [pickStep, hk, if_false, Option.some.injEq] at h; subst h; exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · intro e he
      rcases List.mem_cons.mp he with h | h
      · subst h; exact hx.1
      · exact h3 e h

/-- `pick` returns a newest element, and only an empty list gives `none`. -/
theorem pick_spec (p : Nat → Nat) (l : List (Entry R V)) :
    match pick p l with
    | none => l = []
    | some m => m ∈ l ∧ ∀ e ∈ l, KeyLe p e m := by
  unfold pick
  cases h : l.foldl (pickStep p) none with
  | none => exact (foldl_pick_none p l none h).2
  | some m =>
    obtain ⟨h1, _, h3⟩ := foldl_pick_some p l none m h
    refine ⟨?_, h3⟩
    rcases h1 with h | h
    · cases h
    · exact h

/-- Two newest-orders that agree on a list with distinct op indices pick the same element. -/
theorem pick_congr (p q : Nat → Nat) (l : List (Entry R V))
    (hord : ∀ a ∈ l, ∀ b ∈ l, (KeyLe p a b ↔ KeyLe q a b))
    (hdist : ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a = b) :
    pick p l = pick q l := by
  have hp := pick_spec p l
  have hq := pick_spec q l
  revert hp hq
  cases hP : pick p l with
  | none =>
    cases hQ : pick q l with
    | none => intros; rfl
    | some m => intro h1 h2; subst h1; exact absurd h2.1 (by simp)
  | some a =>
    cases hQ : pick q l with
    | none => intro h1 h2; subst h2; exact absurd h1.1 (by simp)
    | some b =>
      intro ⟨ha, hpa⟩ ⟨hb, hqb⟩
      have h1 : KeyLe q a b := hqb a ha
      have h2 : KeyLe q b a := (hord b hb a ha).mp (hpa b hb)
      have hab : a.1 = b.1 := by unfold KeyLe at h1 h2; omega
      rw [hdist a ha b hb hab]

/-- The entries of `log` for resource `r` that are visible at `K`. -/
def visibleAt (p : Nat → Nat) (log : List (Entry R V)) (r : R) [DecidableEq R] (K : Nat) :
    List (Entry R V) :=
  log.filter fun e => decide (e.2.1 = r) && decide (vis p e ≤ K)

/-- The value a read of `r` at `K` sees (`init r` when no write is visible). -/
def valueAt [DecidableEq R] (p : Nat → Nat) (init : R → V) (log : List (Entry R V)) (r : R)
    (K : Nat) : V :=
  match pick p (visibleAt p log r K) with
  | some e => e.2.2.1
  | none => init r

/-- The value of `r` once every write is visible. -/
def valueEnd [DecidableEq R] (p : Nat → Nat) (init : R → V) (log : List (Entry R V)) (r : R) : V :=
  match pick p (log.filter fun e => decide (e.2.1 = r)) with
  | some e => e.2.2.1
  | none => init r

/-- Run `xs` (op `i` at position `p i`, indices from `i0`), appending the writes to `acc`. -/
def logFrom [DecidableEq R] (S : Sem Op R V) (p : Nat → Nat) (init : R → V) :
    Nat → List Op → List (Entry R V) → List (Entry R V)
  | _, [], acc => acc
  | i, op :: rest, acc =>
    logFrom S p init (i + 1) rest
      (acc ++ (S.outs op (fun r => valueAt p init acc r (p i))).map fun e => (i, e))

def log [DecidableEq R] (S : Sem Op R V) (xs : List Op) (p : Nat → Nat) (init : R → V) :
    List (Entry R V) :=
  logFrom S p init 0 xs []

/-! ## The log, op by op -/

/-- Induction from the end of a list. -/
theorem snoc_induction {α : Type} {P : List α → Prop} (h0 : P [])
    (h1 : ∀ ys y, P ys → P (ys ++ [y])) : ∀ l, P l := by
  intro l
  have key : ∀ n, ∀ l : List α, l.length = n → P l := by
    intro n
    induction n with
    | zero => intro l hl; rw [List.length_eq_zero_iff.mp hl]; exact h0
    | succ n ih =>
      intro l hl
      have hne : l ≠ [] := by intro h; subst h; simp at hl
      rw [← List.dropLast_concat_getLast hne]
      exact h1 _ _ (ih _ (by simp [List.length_dropLast, hl]))
  exact key _ l rfl

/-- What op number `n` adds to the log `acc` of the ops before it. -/
def newOf [DecidableEq R] (S : Sem Op R V) (p : Nat → Nat) (init : R → V) (acc : List (Entry R V))
    (n : Nat) (op : Op) : List (Entry R V) :=
  (S.outs op (fun r => valueAt p init acc r (p n))).map fun e => (n, e)

theorem logFrom_snoc [DecidableEq R] (S : Sem Op R V) (p : Nat → Nat) (init : R → V) (op : Op) :
    ∀ (ys : List Op) (i : Nat) (acc : List (Entry R V)),
      logFrom S p init i (ys ++ [op]) acc =
        logFrom S p init i ys acc ++ newOf S p init (logFrom S p init i ys acc) (i + ys.length) op := by
  intro ys
  induction ys with
  | nil => intro i acc; simp [logFrom, newOf]
  | cons y ys ih =>
    intro i acc
    simp only [List.cons_append, logFrom]
    rw [ih]
    simp only [List.length_cons]
    rw [show i + 1 + ys.length = i + (ys.length + 1) by omega]

theorem log_snoc [DecidableEq R] (S : Sem Op R V) (xs : List Op) (op : Op) (p : Nat → Nat)
    (init : R → V) :
    log S (xs ++ [op]) p init = log S xs p init ++ newOf S p init (log S xs p init) xs.length op := by
  unfold log
  rw [logFrom_snoc]
  simp

theorem log_nil [DecidableEq R] (S : Sem Op R V) (p : Nat → Nat) (init : R → V) :
    log S [] p init = [] := rfl

/-- Every entry of the log names an op of the list. -/
theorem log_idx [DecidableEq R] (S : Sem Op R V) (p : Nat → Nat) (init : R → V) (xs : List Op) :
    ∀ e ∈ log S xs p init, e.1 < xs.length := by
  induction xs using snoc_induction with
  | h0 => simp [log_nil]
  | h1 ys op ih =>
    intro e he
    rw [log_snoc] at he
    rcases List.mem_append.mp he with h | h
    · have := ih e h; simp; omega
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h; simp

/-- The log is in op order. -/
theorem log_sorted [DecidableEq R] (S : Sem Op R V) (p : Nat → Nat) (init : R → V) (xs : List Op) :
    (log S xs p init).Pairwise (fun a b => a.1 ≤ b.1) := by
  induction xs using snoc_induction with
  | h0 => simp [log_nil]
  | h1 ys op ih =>
    rw [log_snoc]
    refine List.pairwise_append.mpr ⟨ih, ?_, ?_⟩
    · unfold newOf
      refine List.pairwise_map.mpr ?_
      exact List.Pairwise.imp (fun _ => Nat.le_refl _) (List.pairwise_of_forall (fun _ _ => trivial))
    · intro a ha b hb
      have := log_idx S p init ys a ha
      unfold newOf at hb
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
      simp; omega

/-! ## The dataflow theorem -/

theorem mem_nodup_eq {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => absurd ha (by simp)
  | x :: xs, hnd, a, b, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with h1 | h1 <;> rcases List.mem_cons.mp hb with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd (hab ▸ List.mem_map_of_mem h2) hnd.1
    · subst h2; exact absurd (hab.symm ▸ List.mem_map_of_mem h1) hnd.1
    · exact mem_nodup_eq hnd.2 h1 h2 hab

section congr
variable [DecidableEq R] (S : Sem Op R V)

/-- Every entry was written by the op it names, through a declared write. -/
def Wf (xs : List Op) (acc : List (Entry R V)) : Prop :=
  ∀ e ∈ acc, ∃ op, xs[e.1]? = some op ∧ (e.2.1, e.2.2.2) ∈ S.wrs op

/-- Hypotheses on two position assignments, phrased over potential writes (`j` writes `r` with
latency `L`): (1) a read of `r` by op `i` has the same visible writers; (2) the writers of a
resource keep their order of visibility; (3) what an op reads with every write before it has landed in the
second one. -/
structure SameView (xs : List Op) (p q : Nat → Nat) : Prop where
  reads : ∀ i opi, xs[i]? = some opi → ∀ r ∈ S.rds opi, ∀ j opj, xs[j]? = some opj → j < i →
    ∀ L, (r, L) ∈ S.wrs opj → (p j + L ≤ p i ↔ q j + L ≤ q i)
  order : ∀ r j opj Lj k opk Lk, xs[j]? = some opj → (r, Lj) ∈ S.wrs opj →
    xs[k]? = some opk → (r, Lk) ∈ S.wrs opk →
    ((p j + Lj < p k + Lk ∨ (p j + Lj = p k + Lk ∧ j ≤ k)) ↔
     (q j + Lj < q k + Lk ∨ (q j + Lj = q k + Lk ∧ j ≤ k)))
  now : ∀ i opi, xs[i]? = some opi → ∀ r ∈ S.now opi, ∀ j opj, xs[j]? = some opj → j < i →
    ∀ L, (r, L) ∈ S.wrs opj → q j + L ≤ q i

theorem logFrom_congr (hS : S.Lawful) (xs : List Op) (p q : Nat → Nat) (init : R → V)
    (hv : SameView S xs p q) :
    ∀ (rest : List Op) (i : Nat) (acc : List (Entry R V)),
      xs.drop i = rest → Wf S xs acc → (∀ e ∈ acc, e.1 < i) →
      -- one entry per op and resource
      (∀ a ∈ acc, ∀ b ∈ acc, a.1 = b.1 → a.2.1 = b.2.1 → a = b) →
      logFrom S p init i rest acc = logFrom S q init i rest acc := by
  intro rest
  induction rest with
  | nil => intros; rfl
  | cons op rest ih =>
    intro i acc hdrop hwf hlt hone
    have hxi : xs[i]? = some op := by
      have : (xs.drop i)[0]? = some op := by rw [hdrop]; rfl
      simpa using this
    -- the reads see the same values
    have hrd : ∀ r ∈ S.rds op, valueAt p init acc r (p i) = valueAt q init acc r (q i) := by
      intro r hr
      have hfilt : visibleAt p acc r (p i) = visibleAt q acc r (q i) := by
        unfold visibleAt
        apply List.filter_congr
        intro e he
        obtain ⟨opj, hj, hw⟩ := hwf e he
        by_cases her : e.2.1 = r
        · have := hv.reads i op hxi r hr e.1 opj hj (hlt e he) e.2.2.2 (her ▸ hw)
          simp only [her, decide_true, Bool.true_and, vis]
          exact decide_eq_decide.mpr this
        · simp [her]
      unfold valueAt
      rw [hfilt]
      rw [pick_congr p q (visibleAt q acc r (q i))]
      · intro a ha b hb
        rw [← hfilt] at ha hb
        unfold visibleAt at ha hb
        obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
        obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ha2 hb2
        obtain ⟨oa, hoa, hwa⟩ := hwf a ha1
        obtain ⟨ob, hob, hwb⟩ := hwf b hb1
        have := hv.order r a.1 oa a.2.2.2 b.1 ob b.2.2.2 hoa (ha2.1 ▸ hwa) hob (hb2.1 ▸ hwb)
        unfold KeyLe vis; exact this
      · intro a ha b hb hab
        unfold visibleAt at ha hb
        obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
        obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ha2 hb2
        exact hone a ha1 b hb1 hab (ha2.1.trans hb2.1.symm)
    have hout := hS.outs_rds op _ _ hrd
    simp only [logFrom]
    rw [hout]
    apply ih (i + 1)
    · have := congrArg (List.drop 1) hdrop
      simpa [List.drop_drop, Nat.add_comm] using this
    · intro e he
      rcases List.mem_append.mp he with h | h
      · exact hwf e h
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
        exact ⟨op, hxi, hS.outs_wrs op _ x hx⟩
    · intro e he
      rcases List.mem_append.mp he with h | h
      · exact Nat.lt_succ_of_lt (hlt e h)
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
        exact Nat.lt_succ_self i
    · intro a ha b hb h1 h2
      rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
      · exact hone a ha b hb h1 h2
      · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
        exact absurd h1 (Nat.ne_of_lt (hlt a ha))
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
        exact absurd h1.symm (Nat.ne_of_lt (hlt b hb))
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
        have := mem_nodup_eq (hS.outs_nodup op _) hx hy h2
        rw [this]

/-- The log of any run is well formed: declared writes, one entry per op and resource. -/
theorem logFrom_wf (hS : S.Lawful) (xs : List Op) (p : Nat → Nat) (init : R → V) :
    ∀ (rest : List Op) (i : Nat) (acc : List (Entry R V)),
      xs.drop i = rest → Wf S xs acc → (∀ e ∈ acc, e.1 < i) →
      (∀ a ∈ acc, ∀ b ∈ acc, a.1 = b.1 → a.2.1 = b.2.1 → a = b) →
      let out := logFrom S p init i rest acc
      Wf S xs out ∧ (∀ a ∈ out, ∀ b ∈ out, a.1 = b.1 → a.2.1 = b.2.1 → a = b) := by
  intro rest
  induction rest with
  | nil => intro i acc _ hwf _ hone; exact ⟨hwf, hone⟩
  | cons op rest ih =>
    intro i acc hdrop hwf hlt hone
    have hxi : xs[i]? = some op := by
      have : (xs.drop i)[0]? = some op := by rw [hdrop]; rfl
      simpa using this
    simp only [logFrom]
    apply ih (i + 1)
    · have := congrArg (List.drop 1) hdrop
      simpa [List.drop_drop, Nat.add_comm] using this
    · intro e he
      rcases List.mem_append.mp he with h | h
      · exact hwf e h
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
        exact ⟨op, hxi, hS.outs_wrs op _ x hx⟩
    · intro e he
      rcases List.mem_append.mp he with h | h
      · exact Nat.lt_succ_of_lt (hlt e h)
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
        exact Nat.lt_succ_self i
    · intro a ha b hb h1 h2
      rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
      · exact hone a ha b hb h1 h2
      · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
        exact absurd h1 (Nat.ne_of_lt (hlt a ha))
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
        exact absurd h1.symm (Nat.ne_of_lt (hlt b hb))
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
        have := mem_nodup_eq (hS.outs_nodup op _) hx hy h2
        rw [this]

theorem log_wf (hS : S.Lawful) (xs : List Op) (p : Nat → Nat) (init : R → V) :
    Wf S xs (log S xs p init) ∧
    ∀ a ∈ log S xs p init, ∀ b ∈ log S xs p init, a.1 = b.1 → a.2.1 = b.2.1 → a = b :=
  logFrom_wf S hS xs p init xs 0 [] (by simp) (by simp [Wf]) (by simp) (by simp)

/-- **The dataflow theorem.** Under the same view, the two runs write the same. -/
theorem log_congr (hS : S.Lawful) (xs : List Op) (p q : Nat → Nat) (init : R → V)
    (hv : SameView S xs p q) : log S xs p init = log S xs q init :=
  logFrom_congr S hS xs p q init hv xs 0 [] (by simp) (by simp [Wf]) (by simp) (by simp)

/-- ... and every resource ends with the same value. -/
theorem final_congr (hS : S.Lawful) (xs : List Op) (p q : Nat → Nat) (init : R → V)
    (hv : SameView S xs p q) (r : R) :
    valueEnd p init (log S xs p init) r = valueEnd q init (log S xs q init) r := by
  rw [log_congr S hS xs p q init hv]
  obtain ⟨hwf, hone⟩ := log_wf S hS xs q init
  unfold valueEnd
  rw [pick_congr p q]
  · intro a ha b hb
    obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
    obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
    simp only [decide_eq_true_eq] at ha2 hb2
    obtain ⟨oa, hoa, hwa⟩ := hwf a ha1
    obtain ⟨ob, hob, hwb⟩ := hwf b hb1
    have := hv.order r a.1 oa a.2.2.2 b.1 ob b.2.2.2 hoa (ha2 ▸ hwa) hob (hb2 ▸ hwb)
    unfold KeyLe vis; exact this
  · intro a ha b hb hab
    obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
    obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
    simp only [decide_eq_true_eq] at ha2 hb2
    exact hone a ha1 b hb1 hab (ha2.trans hb2.symm)

end congr

end Vspa.Pack.Timed
