/-
Straight-line code without latencies (docs/PACK.md). `app` runs one op with its writes at once.
`Mach.step`: an op that touches nothing in flight does the same on the machine. So the end of a block
in which no op touches anything in flight (`settled`) is the plain run of its ops one after the other (`settled_run`).
-/
import VspaModel.Pack.BlockEnd

namespace Vspa.Pack.Settled
open Vspa.Backend Vspa.Pack.ScalarSound Vspa.Pack.ScalarSim Vspa.Pack.BlockEnd

/-! ## Resources as numbers -/

def code : R → Nat
  | .g d => d.val
  | .a d => 12 + d.val
  | .mem => 32
  | .flags => 33
  | .sp => 34

theorem code_inj {r r' : R} (h : code r = code r') : r = r' := by
  cases r with
  | g x => cases r' with
    | g y => exact congrArg R.g (Fin.ext h)
    | a y => have := x.isLt; simp only [code] at h; omega
    | _ => have := x.isLt; simp only [code] at h; omega
  | a x => cases r' with
    | g y => have := y.isLt; simp only [code] at h; omega
    | a y => refine congrArg R.a (Fin.ext ?_); simp only [code] at h; omega
    | _ => have := x.isLt; simp only [code] at h; omega
  | _ => cases r' with
    | g y => have := y.isLt; simp only [code] at h; omega
    | a y => have := y.isLt; simp only [code] at h; omega
    | _ => first | rfl | (simp only [code] at h; omega)

/-! ## The run without latencies -/

abbrev Vals := R → Val

/-- The value `W` writes to `r`, or the old one. -/
def pick (W : List (R × Val × Nat)) (r : R) (old : Val) : Val :=
  match W.find? fun e => decide (e.1 = r) with
  | some e => e.2.1
  | none => old

/-- One op, its writes at once. -/
def app (op : Op) (m : Vals) : Vals := fun r => pick (outs op m) r (m r)

/-- What the result of an op depends on: its reads, and for a conditional move the old value. -/
def dep : Op → List R
  | .mvc c d r => .g d :: rds (.mvc c d r)
  | .mvci c d v => .g d :: rds (.mvci c d v)
  | .aluc c o d x y => .g d :: rds (.aluc c o d x y)
  | .aluci c o d x v => .g d :: rds (.aluci c o d x v)
  | op => rds op

theorem rds_dep {op : Op} {r : R} (h : r ∈ rds op) : r ∈ dep op := by
  cases op <;> first | exact h | exact List.mem_cons_of_mem _ h

theorem app_other {op : Op} {m : Vals} {r : R} (h : ∀ L, (r, L) ∉ wrs op) : app op m r = m r := by
  unfold app pick
  rw [List.find?_eq_none.mpr]
  intro e he
  have := sem_lawful.outs_wrs op m e he
  simp only [decide_eq_true_eq]
  rintro rfl
  exact h _ this

/-- Same dependencies, same results. -/
theorem app_dep {op : Op} {m m' : Vals} (h : ∀ r ∈ dep op, m r = m' r) {r : R} {L : Nat}
    (hr : (r, L) ∈ wrs op) : app op m r = app op m' r := by
  have ho : outs op m = outs op m' := sem_lawful.outs_rds op m m' fun q hq => h q (rds_dep hq)
  unfold app
  rw [ho]
  cases op
  case mvc c d x =>
    simp only [wrs, List.mem_singleton, Prod.mk.injEq] at hr
    rw [hr.1, h (.g d) (by simp [dep])]
  case mvci c d x =>
    simp only [wrs, List.mem_singleton, Prod.mk.injEq] at hr
    rw [hr.1, h (.g d) (by simp [dep])]
  case aluc c o d x y =>
    simp only [wrs, List.mem_singleton, Prod.mk.injEq] at hr
    rw [hr.1, h (.g d) (by simp [dep])]
  case aluci c o d x x =>
    simp only [wrs, List.mem_singleton, Prod.mk.injEq] at hr
    rw [hr.1, h (.g d) (by simp [dep])]
  all_goals
    simp only [wrs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
  all_goals (try contradiction)
  all_goals (try (rcases hr with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [pick, outs]; done))
  all_goals (obtain ⟨rfl, -⟩ := hr; simp [pick, outs])

/-- Values of the right kind. -/
def Typed (m : Vals) : Prop := ∀ r, proj r (m r) = m r

theorem typed_get (s : Backend.St) : Typed (fun r => get r s) := by intro r; cases r <;> rfl

theorem typed_app {op : Op} {m : Vals} (h : Typed m) : Typed (app op m) := by
  intro r
  unfold app pick
  split
  · rename_i e he
    have h1 := List.mem_of_find?_eq_some he
    have h2 := List.find?_some he
    simp only [decide_eq_true_eq] at h2
    subst h2
    cases op <;> simp only [outs, List.mem_cons, List.not_mem_nil, or_false] at h1 <;>
      (try split at h1) <;> (try rcases h1 with rfl | rfl) <;> simp_all [proj, Val.word, Val.mem, Val.flags]
  · exact h r

/-! ## The machine follows it, if nothing in flight is touched -/

/-- Association lists from resource codes, the newest entry first. -/
def look (d : Nat) : List (Nat × Nat) → Nat → Nat
  | [], _ => d
  | (c, v) :: l, x => if Nat.beq c x then v else look d l x

def codes : List (R × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (r, L) :: l, i => (code r, i + L) :: codes l i

theorem beq_code_ne {q r : R} (h : q ≠ r) : Nat.beq (code q) (code r) = false := by
  cases hb : Nat.beq (code q) (code r) with
  | false => rfl
  | true => exact absurd (code_inj (Nat.eq_of_beq_eq_true hb)) h

/-- Everything in `rs` has landed when op `i` runs. -/
def landed (l : List (Nat × Nat)) (i : Nat) : List R → Bool
  | [] => true
  | r :: rs => Nat.ble (look 0 l (code r)) i && landed l i rs

def wregs : List (R × Nat) → List R
  | [] => []
  | (r, _) :: l => r :: wregs l

/-- Op `i` touches nothing in flight. -/
def ready (l : List (Nat × Nat)) (i : Nat) (op : Op) : Bool :=
  straight op && landed l i (rds op) && landed l i (wregs (wrs op))

theorem landed_spec {l : List (Nat × Nat)} {i : Nat} : ∀ {rs : List R}, landed l i rs = true →
    ∀ r ∈ rs, look 0 l (code r) ≤ i
  | [], _, _, h => by cases h
  | q :: rs, h, r, hr => by
    simp only [landed, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Nat.le_of_ble_eq_true h.1
    · exact landed_spec h.2 r hr

theorem mem_wregs {ws : List (R × Nat)} {r : R} {L : Nat} (h : (r, L) ∈ ws) : r ∈ wregs ws := by
  induction ws with
  | nil => cases h
  | cons w ws ih =>
    obtain ⟨q, L'⟩ := w
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem look_codes_other (l : List (Nat × Nat)) (i : Nat) (r : R) : ∀ ws : List (R × Nat),
    (∀ L, (r, L) ∉ ws) → look 0 (codes ws i ++ l) (code r) = look 0 l (code r)
  | [], _ => rfl
  | (q, L) :: ws, h => by
    have hne : Nat.beq (code q) (code r) = false :=
      beq_code_ne fun he => h L (he ▸ List.mem_cons_self)
    simp only [codes, List.cons_append, look, hne]
    exact look_codes_other l i r ws fun L' hL => h L' (List.mem_cons_of_mem _ hL)

theorem look_codes_mem (l : List (Nat × Nat)) (i : Nat) (r : R) : ∀ {ws : List (R × Nat)} {L : Nat},
    (r, L) ∈ ws → ∃ L', (r, L') ∈ ws ∧ look 0 (codes ws i ++ l) (code r) = i + L'
  | (q, L0) :: ws, L, h => by
    by_cases hq : q = r
    · subst hq
      exact ⟨L0, List.mem_cons_self, by simp [codes, look]⟩
    · have hne : Nat.beq (code q) (code r) = false := beq_code_ne hq
      rcases List.mem_cons.mp h with h | h
      · exact absurd (Prod.mk.inj h).1.symm hq
      · obtain ⟨L', h1, h2⟩ := look_codes_mem l i r h
        exact ⟨L', List.mem_cons_of_mem _ h1, by simp only [codes, List.cons_append, look, hne]; exact h2⟩

/-- `f` with `v` at `r`. -/
def updR {β : Type} (f : R → β) (r : R) (v : β) : R → β := fun q => if q = r then v else f q

def pend (s : Backend.St) (d : G) : List (G × Word × Nat) := s.pending.filter fun x => decide (x.1 = d)

/-- Before op `i` the state `s` holds the values `m`, but for the writes in flight: `F r` is when the last
write of `r` lands. -/
structure Mach (i : Nat) (F : R → Nat) (s : Backend.St) (m : Vals) : Prop where
  typed : Typed m
  a : ∀ d, s.a d = (m (.a d)).word
  mem : s.mem = (m .mem).mem
  sp : s.sp = (m .sp).word
  g : ∀ d, F (.g d) ≤ i → s.g d = (m (.g d)).word ∧ pend s d = []
  gP : ∀ d, i < F (.g d) → pend s d = [(d, (m (.g d)).word, F (.g d) - i)]
  fl : F .flags ≤ i → s.flags = (m .flags).flags ∧ s.flagsP = none
  flP : i < F .flags → F .flags = i + 1 ∧ s.flagsP = some ((m .flags).flags.1, (m .flags).flags.2, 1)

variable {i : Nat} {F : R → Nat} {s t : Backend.St} {m : Vals}

/-- What has landed reads as `m` says. -/
theorem Mach.get (h : Mach i F s m) {r : R} (hr : F r ≤ i) : ScalarSound.get r s = m r := by
  rw [← h.typed r]
  cases r with
  | g d => simp only [ScalarSound.get, proj, (h.g d hr).1]
  | a d => simp only [ScalarSound.get, proj, h.a d]
  | mem => simp only [ScalarSound.get, proj, h.mem]
  | flags => simp only [ScalarSound.get, proj, (h.fl hr).1]
  | sp => simp only [ScalarSound.get, proj, h.sp]

theorem pend_age (s : Backend.St) (d : G) : pend (age s) d =
    ((pend s d).filter fun x => decide (1 < x.2.2)).map fun x => (x.1, x.2.1, x.2.2 - 1) := by
  unfold pend
  rw [age_pending, List.filter_map, List.filter_filter, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro x _
  simp [Bool.and_comm]

theorem age_g_pend (s : Backend.St) (d : G) : (age s).g d =
    lastD ((pend s d).filter fun x => decide (x.2.2 ≤ 1)) (·.2.1) (s.g d) := by
  rw [age_g]; unfold pend; rw [List.filter_filter]

theorem Mach.age (h : Mach i F s m) : Mach (i + 1) F (Backend.age s) m where
  typed := h.typed
  a := h.a
  mem := h.mem
  sp := h.sp
  g d hd := by
    by_cases h1 : F (.g d) ≤ i
    · obtain ⟨h2, h3⟩ := h.g d h1
      rw [age_g_pend, pend_age, h3]; exact ⟨h2, rfl⟩
    · have h3 := h.gP d (by omega)
      have h4 : F (.g d) - i = 1 := by omega
      rw [age_g_pend, pend_age, h3, h4]; exact ⟨rfl, rfl⟩
  gP d hd := by
    have h3 := h.gP d (by omega)
    rw [pend_age, h3]
    have : 1 < F (.g d) - i := by omega
    simp [this]; omega
  fl hf := by
    by_cases h1 : F .flags ≤ i
    · obtain ⟨h2, h3⟩ := h.fl h1
      simp only [Backend.age, h3, h2, and_self]
    · obtain ⟨-, h3⟩ := h.flP (by omega)
      simp [Backend.age, h3]
  flP hf := by have := (h.flP (by omega)).1; omega

theorem Mach.congr {F' : R → Nat} {m' : Vals} (h : Mach i F s m) (hF : F = F') (hm : m = m') :
    Mach i F' s m' := hF ▸ hm ▸ h

/-- A write that touches nothing in flight. -/
theorem Mach.put (h : Mach (i + 1) F t m) (r : R) (v : Val) (L : Nat) (hv : proj r v = v)
    (hL : latOk r L) (hr : F r ≤ i + 1) :
    Mach (i + 1) (updR F r (i + L)) (ScalarSound.put t (r, v, L)) (updR m r v) := by
  have ht : Typed (updR m r v) := by
    intro q; unfold updR; split
    · rename_i hq; subst hq; exact hv
    · exact h.typed q
  cases r with
  | g d =>
    have hg : ∀ e, pend (ScalarSound.put t (.g d, v, L)) e =
        if L ≤ 1 then pend t e else if e = d then pend t e ++ [(d, v.word, L - 1)] else pend t e := by
      intro e
      simp only [ScalarSound.put, Backend.St.write, pend]
      by_cases h1 : L ≤ 1
      · simp [h1, show L - 1 = 0 by omega]
      · have : ¬ L - 1 = 0 := by omega
        simp only [this, h1, if_false, List.filter_append]
        by_cases he : e = d
        · subst he; simp
        · have : ¬ d = e := fun x => he x.symm
          simp [he, this]
    have hv' : ∀ e, (ScalarSound.put t (.g d, v, L)).g e = if L ≤ 1 ∧ e = d then v.word else t.g e := by
      intro e
      simp only [ScalarSound.put, Backend.St.write]
      by_cases h1 : L ≤ 1
      · simp [show L - 1 = 0 by omega, h1, upd]
      · have : ¬ L - 1 = 0 := by omega
        simp [this, h1]
    have hrest : (ScalarSound.put t (.g d, v, L)).a = t.a ∧ (ScalarSound.put t (.g d, v, L)).mem = t.mem ∧
        (ScalarSound.put t (.g d, v, L)).sp = t.sp ∧ (ScalarSound.put t (.g d, v, L)).flags = t.flags ∧
        (ScalarSound.put t (.g d, v, L)).flagsP = t.flagsP := by
      simp only [ScalarSound.put, Backend.St.write]; split <;> simp
    obtain ⟨r1, r2, r3, r4, r5⟩ := hrest
    obtain ⟨o1, o2⟩ := h.g d hr
    refine ⟨ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e; rw [r1]; simpa [updR] using h.a e
    · rw [r2]; simpa [updR] using h.mem
    · rw [r3]; simpa [updR] using h.sp
    · intro e he
      rw [hg, hv']
      by_cases hed : e = d
      · subst hed
        simp only [updR, if_true] at he ⊢
        have : L ≤ 1 := by omega
        simp [this, o2]
      · have hne : ¬ R.g e = R.g d := fun x => hed (R.g.inj x)
        simp only [updR, hne, if_false] at he ⊢
        simp [hed, h.g e he]
    · intro e he
      rw [hg]
      by_cases hed : e = d
      · subst hed
        simp only [updR, if_true] at he ⊢
        have : ¬ L ≤ 1 := by omega
        simp [this, o2]; omega
      · have hne : ¬ R.g e = R.g d := fun x => hed (R.g.inj x)
        simp only [updR, hne, if_false] at he ⊢
        simp [hed, h.gP e he]
    · intro hf; rw [r4, r5]; simp only [updR, reduceCtorEq, if_false] at hf ⊢; exact h.fl hf
    · intro hf; rw [r5]; simp only [updR, reduceCtorEq, if_false] at hf ⊢; exact h.flP hf
  | flags =>
    have hL2 : L = 2 := hL
    subst hL2
    refine ⟨ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e; simpa [updR, ScalarSound.put] using h.a e
    · simpa [updR, ScalarSound.put] using h.mem
    · simpa [updR, ScalarSound.put] using h.sp
    · intro e he; simp only [updR, reduceCtorEq, if_false] at he ⊢; exact h.g e he
    · intro e he; simp only [updR, reduceCtorEq, if_false] at he ⊢; exact h.gP e he
    · intro hf; simp only [updR, if_true] at hf; omega
    · intro _; simp [updR, ScalarSound.put]
  | _ =>
    have hL1 : L = 1 := hL
    subst hL1
    refine ⟨ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e
      simp only [updR, ScalarSound.put, upd, R.a.injEq, reduceCtorEq, if_false]
      try split
      all_goals first | rfl | exact h.a e
    · simp only [updR, ScalarSound.put, if_true, reduceCtorEq, if_false]; all_goals first | rfl | exact h.mem
    · simp only [updR, ScalarSound.put, if_true, reduceCtorEq, if_false]; all_goals first | rfl | exact h.sp
    · intro e he; simp only [updR, reduceCtorEq, if_false] at he ⊢; exact h.g e he
    · intro e he; simp only [updR, reduceCtorEq, if_false] at he ⊢; exact h.gP e he
    · intro hf; simp only [updR, reduceCtorEq, if_false] at hf ⊢; exact h.fl hf
    · intro hf; simp only [updR, reduceCtorEq, if_false] at hf ⊢; exact h.flP hf

/-- A conditional move that does not write. -/
theorem Mach.skip (h : Mach (i + 1) F t m) (r : R) (hr : F r ≤ i + 1) :
    Mach (i + 1) (updR F r (i + 1)) t m := by
  refine ⟨h.typed, h.a, h.mem, h.sp, ?_, ?_, ?_, ?_⟩
  · intro d hd; refine h.g d ?_; unfold updR at hd; split at hd
    · rename_i hq; rw [hq]; exact hr
    · exact hd
  · intro d hd; unfold updR at hd ⊢; split at hd
    · omega
    · rename_i hq; simp only [hq, if_false]; exact h.gP d hd
  · intro hd; refine h.fl ?_; unfold updR at hd; split at hd
    · rename_i hq; rw [hq]; exact hr
    · exact hd
  · intro hd; unfold updR at hd ⊢; split at hd
    · omega
    · rename_i hq; simp only [hq, if_false]; exact h.flP hd

/-- When the writes of op `i` land. -/
def landF (F : R → Nat) (i : Nat) : List (R × Nat) → R → Nat
  | [] => F
  | (r, L) :: ws => updR (landF F i ws) r (i + L)

theorem look_landF (l : List (Nat × Nat)) (i : Nat) : ∀ ws : List (R × Nat),
    (fun r => look 0 (codes ws i ++ l) (code r)) = landF (fun r => look 0 l (code r)) i ws
  | [] => rfl
  | (q, L) :: ws => by
    funext r
    have ih := congrFun (look_landF l i ws) r
    simp only [codes, List.cons_append, look, landF, updR]
    by_cases h : r = q
    · subst h; simp
    · rw [beq_code_ne fun x => h x.symm]; simpa [h] using ih

theorem typed_outs {op : Op} {m : Vals} {e : R × Val × Nat} (h1 : e ∈ outs op m) : proj e.1 e.2.1 = e.2.1 := by
  cases op <;> simp only [outs, List.mem_cons, List.not_mem_nil, or_false] at h1 <;>
    (try split at h1) <;> (try rcases h1 with rfl | rfl) <;> simp_all [proj, Val.word, Val.mem, Val.flags]

theorem Mach.app {op : Op} (h : Mach (i + 1) F t m) (hst : straight op = true)
    (hw : ∀ r L, (r, L) ∈ wrs op → F r ≤ i) :
    Mach (i + 1) (landF F i (wrs op)) (putAll t (outs op m)) (Settled.app op m) := by
  have one : ∀ r v L, outs op m = [(r, v, L)] → wrs op = [(r, L)] →
      Mach (i + 1) (landF F i (wrs op)) (putAll t (outs op m)) (Settled.app op m) := by
    intro r v L ho hwr
    have hm : (r, L) ∈ wrs op := by rw [hwr]; exact List.mem_cons_self
    have := h.put r v L (typed_outs (op := op) (m := m) (e := (r, v, L)) (by rw [ho]; exact List.mem_cons_self))
      (wrs_latOk op r L hm) (Nat.le_succ_of_le (hw r L hm))
    rw [ho, hwr]
    refine Mach.congr this rfl ?_
    funext q; simp only [updR, Settled.app, pick, ho, List.find?]
    by_cases hq : q = r
    · subst hq; simp
    · have : ¬ r = q := fun x => hq x.symm
      simp [hq, this]
  have two : ∀ r1 v1 L1 r2 v2 L2, r1 ≠ r2 → outs op m = [(r1, v1, L1), (r2, v2, L2)] →
      wrs op = [(r1, L1), (r2, L2)] →
      Mach (i + 1) (landF F i (wrs op)) (putAll t (outs op m)) (Settled.app op m) := by
    intro r1 v1 L1 r2 v2 L2 hne ho hwr
    have m1 : (r1, L1) ∈ wrs op := by rw [hwr]; simp
    have m2 : (r2, L2) ∈ wrs op := by rw [hwr]; simp
    have h1 := h.put r1 v1 L1 (typed_outs (op := op) (m := m) (e := (r1, v1, L1)) (by rw [ho]; simp))
      (wrs_latOk op r1 L1 m1) (Nat.le_succ_of_le (hw r1 L1 m1))
    have h2 := h1.put r2 v2 L2 (typed_outs (op := op) (m := m) (e := (r2, v2, L2)) (by rw [ho]; simp))
      (wrs_latOk op r2 L2 m2) (by
        have : ¬ r2 = r1 := fun x => hne x.symm
        simp only [updR, this, if_false]; exact Nat.le_succ_of_le (hw r2 L2 m2))
    rw [ho, hwr]
    refine Mach.congr h2 ?_ ?_
    · funext q; simp only [landF, updR]
      by_cases a : q = r2
      · have b : ¬ q = r1 := fun x => hne (x.symm.trans a)
        subst a; simp [b]
      · simp [a]
    · funext q; simp only [updR, Settled.app, pick, ho, List.find?]
      by_cases a : q = r2
      · subst a; simp [hne]
      · by_cases b : q = r1
        · subst b; simp [a]
        · have a' : ¬ r2 = q := fun x => a x.symm
          have b' : ¬ r1 = q := fun x => b x.symm
          simp [a, b, a', b']
  have zero : outs op m = [] → Settled.app op m = m := by
    intro ho; funext q; simp [Settled.app, pick, ho]
  cases op
  case nop => exact h.congr rfl (zero rfl).symm
  case mvc c d r =>
    by_cases hc : c.on (m .flags).flags.1 (m .flags).flags.2 = true
    · exact one (.g d) (.w (m (.g r)).word) 1 (by simp [outs, hc]) rfl
    · have ho : outs (.mvc c d r) m = [] := by simp [outs, hc]
      rw [zero ho, ho]
      exact h.skip (.g d) (Nat.le_succ_of_le (hw _ 1 (by simp [wrs])))
  case mvci c d v =>
    by_cases hc : c.on (m .flags).flags.1 (m .flags).flags.2 = true
    · exact one (.g d) (.w v) 1 (by simp [outs, hc]) rfl
    · have ho : outs (.mvci c d v) m = [] := by simp [outs, hc]
      rw [zero ho, ho]
      exact h.skip (.g d) (Nat.le_succ_of_le (hw _ 1 (by simp [wrs])))
  case aluc c o d x y =>
    by_cases hc : c.on (m .flags).flags.1 (m .flags).flags.2 = true
    · exact one (.g d) (.w (o.alu.eval (m (.g x)).word (m (.g y)).word)) 1 (by simp [outs, hc]) rfl
    · have ho : outs (.aluc c o d x y) m = [] := by simp [outs, hc]
      rw [zero ho, ho]
      exact h.skip (.g d) (Nat.le_succ_of_le (hw _ 1 (by simp [wrs])))
  case aluci c o d x v =>
    by_cases hc : c.on (m .flags).flags.1 (m .flags).flags.2 = true
    · exact one (.g d) (.w (o.alu.eval (m (.g x)).word v)) 1 (by simp [outs, hc]) rfl
    · have ho : outs (.aluci c o d x v) m = [] := by simp [outs, hc]
      rw [zero ho, ho]
      exact h.skip (.g d) (Nat.le_succ_of_le (hw _ 1 (by simp [wrs])))
  all_goals (try (simp only [straight, reduceCtorEq] at hst; done))
  all_goals first
    | exact one _ _ _ rfl rfl
    | exact two _ _ _ _ _ _ (by simp) rfl rfl

/-- **One op of the machine is one op without latencies**, if it touches nothing in flight. -/
theorem Mach.step {op : Op} (h : Mach i F s m) (hst : straight op = true) (hr : ∀ r ∈ rds op, F r ≤ i)
    (hw : ∀ r L, (r, L) ∈ wrs op → F r ≤ i) :
    Mach (i + 1) (landF F i (wrs op)) (Backend.step s op) (Settled.app op m) := by
  have hfl : R.flags ∈ now op → (Backend.age s).flags = s.flags := fun hn => by
    have := (h.fl (hr _ (by cases op <;> simp [now, rds] at hn ⊢))).2
    unfold Backend.age; rw [this]
  have h1 : Backend.step s op = putAll (Backend.age s) (outs op m) := by
    unfold Backend.step
    rw [exec_eq s (Backend.age s) op hst (fun _ => rfl) (fun _ => rfl) hfl]
    congr 1
    exact sem_lawful.outs_rds op _ _ fun r hq => h.get (hr r hq)
  rw [h1]
  exact h.age.app hst hw

theorem Mach.ofReady {op : Op} {l : List (Nat × Nat)} (h : Mach i (fun r => look 0 l (code r)) s m)
    (hr : ready l i op = true) :
    Mach (i + 1) (fun r => look 0 (codes (wrs op) i ++ l) (code r)) (Backend.step s op) (Settled.app op m) := by
  simp only [ready, Bool.and_eq_true] at hr
  rw [look_landF]
  exact h.step hr.1.1 (landed_spec hr.1.2) fun r L hL => landed_spec hr.2 r (mem_wregs hL)

theorem Mach.start {s : Backend.St} (hq : s.Quiet) : Mach 0 (fun r => look 0 [] (code r)) s (fun r => ScalarSound.get r s) where
  typed := typed_get s
  a _ := rfl
  mem := rfl
  sp := rfl
  g d _ := ⟨rfl, by unfold pend; rw [hq.1]; rfl⟩
  gP d h := absurd h (Nat.not_lt_zero _)
  fl _ := ⟨rfl, hq.2⟩
  flP h := absurd h (Nat.not_lt_zero _)

/-- Nothing in flight. -/
theorem Mach.quiet (h : Mach i F s m) (hF : ∀ r, F r ≤ i) : s.Quiet := by
  refine ⟨?_, (h.fl (hF _)).2⟩
  cases hp : s.pending with
  | nil => rfl
  | cons x l =>
    have := (h.g x.1 (hF _)).2
    unfold pend at this
    rw [hp] at this
    simp at this

/-! ## A whole block -/

def allR : List R := (List.finRange 12).map .g ++ (List.finRange 20).map .a ++ [.mem, .flags, .sp]

theorem mem_allR (r : R) : r ∈ allR := by
  cases r <;> simp [allR]

/-- No op touches anything in flight: the landing times after the block, from those before op `i`. -/
def settled : Nat → List (Nat × Nat) → List Op → Option (List (Nat × Nat))
  | _, l, [] => some l
  | i, l, op :: ops => if ready l i op then settled (i + 1) (codes (wrs op) i ++ l) ops else none

/-- The ops one after the other, without latencies. -/
def plain (ops : List Op) (m : Vals) : Vals := ops.foldl (fun m op => app op m) m

theorem settled_mach : ∀ {ops : List Op} {i : Nat} {l l' : List (Nat × Nat)} {s : Backend.St} {m : Vals},
    Mach i (fun r => look 0 l (code r)) s m → settled i l ops = some l' →
    Mach (i + ops.length) (fun r => look 0 l' (code r)) (runOps ops s) (plain ops m)
  | [], _, _, _, _, _, h, hs => by obtain rfl := Option.some.inj hs; exact h
  | op :: ops, i, l, l', s, m, h, hs => by
    simp only [settled] at hs
    split at hs
    · rename_i hr
      have := settled_mach (h.ofReady hr) hs
      rwa [show i + 1 + ops.length = i + (op :: ops).length by simp only [List.length_cons]; omega] at this
    · cases hs

/-- **A settled block from a quiet state**: what has landed at its end is the plain run's. -/
theorem settled_get {ops : List Op} {l : List (Nat × Nat)} {s : Backend.St} (hq : s.Quiet)
    (h : settled 0 [] ops = some l) {r : R} (hr : Nat.ble (look 0 l (code r)) ops.length = true) :
    ScalarSound.get r (runOps ops s) = plain ops (fun r => ScalarSound.get r s) r := by
  have := settled_mach (Mach.start hq) h
  exact this.get (by have := Nat.le_of_ble_eq_true hr; omega)

theorem settled_quiet {ops : List Op} {l : List (Nat × Nat)} {s : Backend.St} (hq : s.Quiet)
    (h : settled 0 [] ops = some l) (hl : landed l ops.length allR = true) : (runOps ops s).Quiet :=
  (settled_mach (Mach.start hq) h).quiet fun r => by
    have := landed_spec hl r (mem_allR r); omega

theorem settled_app : ∀ {a b : List Op} {i : Nat} {l l' : List (Nat × Nat)}, settled i l (a ++ b) = some l' →
    ∃ l1, settled i l a = some l1 ∧ settled (i + a.length) l1 b = some l'
  | [], _, _, _, _, h => ⟨_, rfl, h⟩
  | op :: a, b, i, l, l', h => by
    simp only [List.cons_append, settled] at h ⊢
    split at h
    · rename_i hr
      obtain ⟨l1, h1, h2⟩ := settled_app h
      exact ⟨l1, by rw [if_pos hr]; exact h1, by
        rwa [show i + (op :: a).length = i + 1 + a.length by simp only [List.length_cons]; omega]⟩
    · cases h

theorem settled_straight : ∀ {ops : List Op} {i : Nat} {l l' : List (Nat × Nat)}, settled i l ops = some l' →
    ∀ op ∈ ops, straight op = true
  | [], _, _, _, _, op, h => by cases h
  | x :: ops, i, l, l', h, op, ho => by
    simp only [settled] at h
    split at h
    · rename_i hr
      simp only [ready, Bool.and_eq_true] at hr
      rcases List.mem_cons.mp ho with rfl | ho
      · exact hr.1.1
      · exact settled_straight h op ho
    · cases h

end Vspa.Pack.Settled
