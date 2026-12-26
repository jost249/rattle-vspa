/-
Visibility theorem for the dependence edges (toolchain layer T2).

The pipeline model (Pack/Deps.lean): a write `w` with latency `L` issued at position `P(w)`
becomes visible at `P(w) + L`; a read at `P(r)` sees the newest write visible then — the largest
visibility, and between equal visibilities the later one in program order (`ord`). `Sees P ws r w`
says exactly that (`w = none`: no write of `ws` is visible yet).

Theorem `resCons_sees`: if new positions `p` meet every constraint `resCons ws rs` produces, then
every reader of `rs` sees under `p` the same write as under the original positions. Together with
`pack_sound` (the packetizer keeps every edge) this is the statement that the re-packed code reads
what the hand schedule read, for every resource of the timing model.

Assumption: the writes of one resource come from different ops (distinct `ord`), which holds for
the occurrences Measure.lean builds (`ord` = position·64 + phase·16 + slot, `ordAt`; one write
per resource and op).
-/
import VspaModel.Pack.Deps

namespace Vspa.Pack

/-- Visibility of a write under positions `p`. -/
def visAt (p : Occ → Int) (w : Occ × Nat) : Int := p w.1 + w.2

/-- The read at `r` sees write `w` (`none`: none of `ws` is visible) under positions `p`. -/
def Sees (p : Occ → Int) (ws : List (Occ × Nat)) (r : Occ) : Option (Occ × Nat) → Prop
  | none => ∀ x ∈ ws, p r < visAt p x
  | some w => w ∈ ws ∧ visAt p w ≤ p r ∧
      ∀ x ∈ ws, visAt p x ≤ p r →
        visAt p x < visAt p w ∨ (visAt p x = visAt p w ∧ x.1.ord ≤ w.1.ord)

/-- The original positions. -/
def origPos (o : Occ) : Int := o.pos

/-! ## Lemmas -/

theorem wle_trans : ∀ a b c : Occ × Nat, wle a b = true → wle b c = true → wle a c = true := by
  intro a b c h1 h2
  simp only [wle, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

theorem wle_total : ∀ a b : Occ × Nat, (wle a b || wle b a) = true := by
  intro a b
  simp only [wle, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem sorted_ws (ws : List (Occ × Nat)) : (ws.mergeSort wle).Pairwise (fun a b => wle a b = true) :=
  List.pairwise_mergeSort wle_trans wle_total ws

/-- New order: strictly later visibility, or equal visibility and later in program order. -/
def keyLt (p : Occ → Int) (a b : Occ × Nat) : Prop :=
  visAt p a < visAt p b ∨ (visAt p a = visAt p b ∧ a.1.ord < b.1.ord)

theorem keyLt_trans (p : Occ → Int) {a b c : Occ × Nat} (h1 : keyLt p a b) (h2 : keyLt p b c) :
    keyLt p a c := by
  unfold keyLt at *; omega

/-- Satisfied consecutive-writer constraints order the sorted writers strictly under `p`. -/
theorem chain_keyLt (p : Occ → Int) :
    ∀ s : List (Occ × Nat), s.Pairwise (fun a b => wle a b = true) →
      (s.map (·.1.ord)).Nodup →
      (∀ c ∈ chainCons s, p c.1 ≤ p c.2.1 + c.2.2) →
      s.Pairwise (keyLt p) := by
  intro s
  induction s with
  | nil => intros; exact List.Pairwise.nil
  | cons a t ih =>
    intro hs hnd hsat
    rw [List.pairwise_cons] at hs ⊢
    rw [List.map_cons, List.nodup_cons] at hnd
    have hnd' : (t.map (·.1.ord)).Nodup := hnd.2
    cases t with
    | nil => exact ⟨by simp, List.Pairwise.nil⟩
    | cons b t' =>
      have hsat' : ∀ c ∈ chainCons (b :: t'), p c.1 ≤ p c.2.1 + c.2.2 := by
        intro c hc; apply hsat; simp only [chainCons]; exact List.mem_append_right _ hc
      have ih' := ih hs.2 hnd' hsat'
      -- the adjacent pair
      have hab : keyLt p a b := by
        have hw := hs.1 b (by simp)
        have hne : a.1.ord ≠ b.1.ord := by
          intro h
          exact hnd.1 (by simp [h])
        simp only [wle, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
        unfold keyLt visAt
        by_cases hv : visO a = visO b
        · have h1 := hsat (a.1, b.1, (a.1.pos : Int) - b.1.pos) (by simp [chainCons, hv])
          have h2 := hsat (b.1, a.1, (b.1.pos : Int) - a.1.pos) (by simp [chainCons, hv])
          simp only at h1 h2
          simp only [visO] at hv hw
          omega
        · have h1 := hsat (a.1, b.1, (b.2 : Int) - a.2 - 1) (by simp [chainCons, hv])
          simp only [visO] at hv hw
          left; simp only at h1; omega
      refine ⟨?_, ih'⟩
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · subst h; exact hab
      · exact keyLt_trans p hab ((List.pairwise_cons.mp ih').1 x h)

/-- In a pairwise-related list ending in `w`, everything before `w` is related to it. -/
theorem rel_last {α : Type} {R : α → α → Prop} {l : List α} {w : α} (hl : l.Pairwise R)
    (h : l.getLast? = some w) : ∀ x ∈ l, x = w ∨ R x w := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h
  intro x hx
  rw [List.pairwise_append] at hl
  rcases List.mem_append.mp hx with h1 | h1
  · exact Or.inr (hl.2.2 x h1 w (by simp))
  · simp at h1; exact Or.inl h1

/-- The first element satisfying `q` is related to every later element satisfying `q`. -/
theorem rel_find {α : Type} {R : α → α → Prop} {l : List α} {q : α → Bool} {n : α}
    (hl : l.Pairwise R) (h : l.find? q = some n) : ∀ x ∈ l, q x = true → x = n ∨ R n x := by
  obtain ⟨_, as, bs, rfl, has⟩ := List.find?_eq_some_iff_append.mp h
  intro x hx hq
  rw [List.pairwise_append] at hl
  rcases List.mem_append.mp hx with h1 | h1
  · have := has x h1; simp [hq] at this
  · rcases List.mem_cons.mp h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr ((List.pairwise_cons.mp hl.2.1).1 x h2)

/-! ## The theorem -/

/-- **Visibility.** Positions that meet `resCons ws rs` make every reader see the write it sees in
the original schedule. -/
theorem resCons_sees (ws : List (Occ × Nat)) (rs : List (Occ × Option Nat)) (p : Occ → Int)
    (hnd : (ws.map (·.1.ord)).Nodup)
    (hsat : ∀ c ∈ resCons ws rs, p c.1 ≤ p c.2.1 + c.2.2) :
    ∀ r ∈ rs, ∃ w, Sees origPos ws r.1 w ∧ Sees p ws r.1 w := by
  intro ⟨r, ex⟩ hr
  show ∃ w, Sees origPos ws r w ∧ Sees p ws r w
  let s := ws.mergeSort wle
  have hs : s.Pairwise (fun a b => wle a b = true) := sorted_ws ws
  have hmem : ∀ x, x ∈ s ↔ x ∈ ws := fun x => List.mem_mergeSort
  have hnds : (s.map (·.1.ord)).Nodup :=
    (List.Perm.nodup_iff (List.Perm.map _ (List.mergeSort_perm ws wle))).mpr hnd
  have hchain : ∀ c ∈ chainCons s, p c.1 ≤ p c.2.1 + c.2.2 := by
    intro c hc; apply hsat; simp only [resCons]; exact List.mem_append_left _ hc
  have hread : ∀ c ∈ readCons s r ex, p c.1 ≤ p c.2.1 + c.2.2 := by
    intro c hc; apply hsat; simp only [resCons]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(r, ex), hr, hc⟩)
  have hkey := chain_keyLt p s hs hnds hchain
  -- the next writer, if any, stays invisible under p
  have hnext : ∀ x ∈ ws, (r.pos : Int) < visO x → p r < visAt p x := by
    intro x hx hxv
    have hxs := (hmem x).mpr hx
    cases hf : s.find? (fun w => decide ((r.pos : Int) < visO w)) with
    | none =>
      have := List.find?_eq_none.mp hf x hxs
      simp [hxv] at this
    | some n =>
      have hc := hread (r, n.1, (n.2 : Int) - 1) (by
        simp only [readCons, hf]; exact List.mem_append_right _ (by simp))
      have hrel := rel_find (R := keyLt p) hkey hf x hxs (by simp [hxv])
      simp only at hc
      unfold visAt
      rcases hrel with h | h
      · subst h; omega
      · unfold keyLt visAt at h; omega
  cases hl : (s.filter fun w => decide (visO w ≤ r.pos)).getLast? with
  | none =>
    refine ⟨none, ?_, ?_⟩
    · intro x hx
      have hxs := (hmem x).mpr hx
      have : ¬ (visO x ≤ r.pos) := by
        intro hle
        have hin : x ∈ s.filter fun w => decide (visO w ≤ r.pos) := List.mem_filter.mpr ⟨hxs, by simpa using hle⟩
        rw [List.getLast?_eq_none_iff] at hl
        simp [hl] at hin
      unfold visAt origPos; simp only [visO] at this; omega
    · intro x hx
      have hxs := (hmem x).mpr hx
      have : ¬ (visO x ≤ r.pos) := by
        intro hle
        have hin : x ∈ s.filter fun w => decide (visO w ≤ r.pos) := List.mem_filter.mpr ⟨hxs, by simpa using hle⟩
        rw [List.getLast?_eq_none_iff] at hl
        simp [hl] at hin
      exact hnext x hx (by omega)
  | some w =>
    have hwf : w ∈ s.filter fun w => decide (visO w ≤ r.pos) := List.mem_of_getLast? hl
    have hws : w ∈ ws := (hmem w).mp (List.mem_filter.mp hwf).1
    have hwv : visO w ≤ r.pos := by simpa using (List.mem_filter.mp hwf).2
    have hc := hread (w.1, r, -(w.2 : Int)) (by
      simp only [readCons, hl]; exact List.mem_append_left _ (List.mem_append_left _ (by simp)))
    simp only at hc
    have hfs : (s.filter fun w => decide (visO w ≤ r.pos)).Pairwise (fun a b => wle a b = true) :=
      hs.sublist List.filter_sublist
    have hfk : (s.filter fun w => decide (visO w ≤ r.pos)).Pairwise (keyLt p) :=
      hkey.sublist List.filter_sublist
    refine ⟨some w, ⟨hws, ?_, ?_⟩, ⟨hws, ?_, ?_⟩⟩
    · unfold visAt origPos; simp only [visO] at hwv; omega
    · intro x hx _
      by_cases hxv : visO x ≤ r.pos
      · have hin : x ∈ s.filter fun w => decide (visO w ≤ r.pos) :=
          List.mem_filter.mpr ⟨(hmem x).mpr hx, by simpa using hxv⟩
        rcases rel_last hfs hl x hin with h | h
        · subst h; right; exact ⟨rfl, Nat.le_refl _⟩
        · simp only [wle, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
          unfold visAt origPos; simp only [visO] at h; omega
      · unfold visAt origPos at *; simp only [visO] at hxv; omega
    · unfold visAt; omega
    · intro x hx hxp
      by_cases hxv : visO x ≤ r.pos
      · have hin : x ∈ s.filter fun w => decide (visO w ≤ r.pos) :=
          List.mem_filter.mpr ⟨(hmem x).mpr hx, by simpa using hxv⟩
        rcases rel_last hfk hl x hin with h | h
        · subst h; right; exact ⟨rfl, Nat.le_refl _⟩
        · unfold keyLt at h; omega
      · have := hnext x hx (by omega)
        omega

/-! ## Order and visible sets

`resCons_sees` names the newest visible write. The dataflow theorem (Pack/Timed.lean) needs a bit
more: the writers keep their order, and a read has the same set of visible writers. -/

/-- `a` is not newer than `b` under `p`. -/
def keyLe (p : Occ → Int) (a b : Occ × Nat) : Prop :=
  visAt p a < visAt p b ∨ (visAt p a = visAt p b ∧ a.1.ord ≤ b.1.ord)

theorem pairwise_trich {α : Type} {Rel : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise Rel → ∀ {a b : α}, a ∈ l → b ∈ l → a = b ∨ Rel a b ∨ Rel b a
  | [], _, _, _, ha, _ => absurd ha (by simp)
  | x :: xs, hl, a, b, ha, hb => by
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.mp ha with h1 | h1 <;> rcases List.mem_cons.mp hb with h2 | h2
    · left; rw [h1, h2]
    · subst h1; right; left; exact hl.1 b h2
    · subst h2; right; right; exact hl.1 a h1
    · exact pairwise_trich hl.2 h1 h2

/-- Under the constraints, the writers of `ws` come in the same order as in the original. -/
theorem resCons_order (ws : List (Occ × Nat)) (rs : List (Occ × Option Nat)) (p : Occ → Int)
    (hnd : (ws.map (·.1.ord)).Nodup)
    (hsat : ∀ c ∈ resCons ws rs, p c.1 ≤ p c.2.1 + c.2.2) :
    ∀ a ∈ ws, ∀ b ∈ ws, (keyLe origPos a b ↔ keyLe p a b) := by
  let s := ws.mergeSort wle
  have hmem : ∀ x, x ∈ s ↔ x ∈ ws := fun x => List.mem_mergeSort
  have hperm : List.Perm s ws := List.mergeSort_perm ws wle
  have hnds : (s.map (·.1.ord)).Nodup := (List.Perm.nodup_iff (List.Perm.map _ hperm)).mpr hnd
  have hchain : ∀ c ∈ chainCons s, p c.1 ≤ p c.2.1 + c.2.2 := by
    intro c hc; apply hsat; simp only [resCons]; exact List.mem_append_left _ hc
  have hkp : s.Pairwise (keyLt p) := chain_keyLt p s (sorted_ws ws) hnds hchain
  have hne : s.Pairwise (fun a b => a.1.ord ≠ b.1.ord) := List.pairwise_map.mp hnds
  have hko : s.Pairwise (keyLt origPos) := by
    refine ((sorted_ws ws).and hne).imp ?_
    intro a b ⟨h1, h2⟩
    simp only [wle, Bool.or_eq_true, Bool.and_eq_true, visO] at h1
    unfold keyLt visAt origPos
    rcases h1 with h | ⟨h, h'⟩
    · have := of_decide_eq_true h; omega
    · have := of_decide_eq_true h; have := of_decide_eq_true h'; omega
  have hboth := hkp.and hko
  intro a ha b hb
  rcases pairwise_trich hboth ((hmem a).mpr ha) ((hmem b).mpr hb) with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h; unfold keyLe; constructor <;> intro _ <;> right <;> exact ⟨rfl, Nat.le_refl _⟩
  · unfold keyLt at h1 h2; unfold keyLe; constructor <;> intro _ <;> omega
  · unfold keyLt at h1 h2; unfold keyLe; constructor <;> intro h <;> omega

/-- Under the constraints, every reader of `rs` has the same visible writers as in the original. -/
theorem resCons_visible (ws : List (Occ × Nat)) (rs : List (Occ × Option Nat)) (p : Occ → Int)
    (hnd : (ws.map (·.1.ord)).Nodup)
    (hsat : ∀ c ∈ resCons ws rs, p c.1 ≤ p c.2.1 + c.2.2) :
    ∀ r ∈ rs, ∀ x ∈ ws, (visAt origPos x ≤ origPos r.1 ↔ visAt p x ≤ p r.1) := by
  intro r hr x hx
  have hord := resCons_order ws rs p hnd hsat
  obtain ⟨w, hso, hsp⟩ := resCons_sees ws rs p hnd hsat r hr
  cases w with
  | none =>
    have h1 := hso x hx
    have h2 := hsp x hx
    constructor <;> intro h <;> omega
  | some w =>
    obtain ⟨hw, hwo, hallo⟩ := hso
    obtain ⟨_, hwp, hallp⟩ := hsp
    constructor
    · intro h
      have k1 : keyLe origPos x w := hallo x hx h
      have k2 := (hord x hx w hw).mp k1
      unfold keyLe at k2; omega
    · intro h
      have k1 : keyLe p x w := hallp x hx h
      have k2 := (hord x hx w hw).mpr k1
      unfold keyLe at k2; omega

/-! ## From edges back to constraints -/

/-- Edge `e` on node `d` holds under positions `P`. -/
def EdgeHolds (P : Nat → Int) (d : Node) (e : Edge) : Prop :=
  P e.src + e.lo ≤ P d ∧ ∀ h, e.hi = some h → P d ≤ P e.src + h

/-- `toEdge` translates a difference constraint faithfully: with non-decreasing node positions
and its edge (if any) kept, the constraint holds. -/
theorem toEdge_sound (P : Nat → Int) (hmono : ∀ i j, i ≤ j → P i ≤ P j)
    (nx : Node) (offx : Int) (ny : Node) (offy c : Int) (r : Option (Node × Edge))
    (h : toEdge nx offx ny offy c = some r)
    (he : ∀ d e, r = some (d, e) → EdgeHolds P d e) :
    P nx + offx ≤ P ny + offy + c := by
  unfold toEdge at h
  by_cases h1 : nx = ny
  · subst h1
    simp only [beq_self_eq_true, if_true] at h
    by_cases hk : 0 ≤ offy - offx + c
    · omega
    · simp [hk] at h
  · have h1' : (nx == ny) = false := by simp [h1]
    simp only [h1', Bool.false_eq_true, if_false] at h
    by_cases h2 : nx < ny
    · simp only [h2, if_true] at h
      have hm := hmono nx ny (Nat.le_of_lt h2)
      by_cases h3 : -(offy - offx + c) ≤ 0
      · omega
      · simp only [h3, if_false, Option.some.injEq] at h
        have := (he ny ⟨nx, (-(offy - offx + c)).toNat, none⟩ h.symm).1
        simp only at this
        omega
    · simp only [h2, if_false] at h
      by_cases h3 : offy - offx + c < 0
      · simp [h3] at h
      · simp only [h3, if_false, Option.some.injEq] at h
        have := (he nx ⟨ny, 0, some (offy - offx + c).toNat⟩ h.symm).2 _ rfl
        simp only at this
        omega

end Vspa.Pack
