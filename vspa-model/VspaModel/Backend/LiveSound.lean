/-
Liveness is sound (Backend/Live.lean): two runs of `execG` whose locals agree on the live ones have the same
end, the same result and the same memory, and agree on what is live where they end (`live_sound`).

So a part of a body may be replaced by another that leaves the live locals and the memory the same.
-/
import VspaModel.Backend.Live
import VspaModel.Backend.TranslationExecG

namespace Vspa.Backend.Mir

open Vspa.Backend

/-! ## One round is enough for a loop -/

theorem LSet.has_zero (i : Nat) : LSet.has 0 i = false := by simp [LSet.has]

theorem has_getD_nil (d i : Nat) : LSet.has (([] : List LSet).getD d 0) i = false := by
  simp [LSet.has]

mutual
/-- More live locals behind a statement (`H`) add at most those before it. -/
theorem Stmt.live_add (dead H : LSet) : ∀ (s : Stmt) (ex ex' : List LSet) (out out' : LSet),
    (∀ d i, LSet.has (ex'.getD d 0) i = true → LSet.has (ex.getD d 0) i = true ∨ H.has i = true) →
    (∀ i, out'.has i = true → out.has i = true ∨ H.has i = true) →
    ∀ i, (Stmt.live dead ex' out' s).has i = true → (Stmt.live dead ex out s).has i = true ∨ H.has i = true
  | .assign l rv, ex, ex', out, out', _, ho, i, h => by
    simp only [Stmt.live] at h ⊢
    split at h
    · rw [if_pos ‹_›]; exact ho i h
    · rw [if_neg ‹_›]
      simp only [LSet.has_or, LSet.has_del, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
      rcases h with ⟨h, h'⟩ | h
      · rcases ho i h with h | h
        · exact Or.inl (Or.inl ⟨h, h'⟩)
        · exact Or.inr h
      · exact Or.inl (Or.inr h)
  | .store w p v, ex, ex', out, out', _, ho, i, h => by
    simp only [Stmt.live] at h ⊢
    rw [LSet.has_or, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · rcases ho i h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · exact Or.inl (Or.inr h)
  | .call l f args, ex, ex', out, out', _, ho, i, h => by
    simp only [Stmt.live] at h ⊢
    rw [LSet.has_or, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · split at h
      · rw [if_pos ‹_›]
        simp only [LSet.has_del, Bool.and_eq_true] at h ⊢
        rcases ho i h.1 with h' | h'
        · exact Or.inl (Or.inl ⟨h', h.2⟩)
        · exact Or.inr h'
      · rw [if_neg ‹_›]
        rcases ho i h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
    · exact Or.inl (Or.inr h)
  | .cond o a b, ex, ex', out, out', hx, ho, i, h => by
    simp only [Stmt.live] at h ⊢
    simp only [LSet.has_or, Bool.or_eq_true] at h ⊢
    rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases Stmt.liveL_add dead H a ex ex' out out' hx ho i h with h | h
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr h
    · rcases Stmt.liveL_add dead H b ex ex' out out' hx ho i h with h | h
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr h
  | .block b, ex, ex', out, out', hx, ho, i, h => by
    simp only [Stmt.live] at h ⊢
    refine Stmt.liveL_add dead H b (out :: ex) (out' :: ex') out out' (fun d i h => ?_) ho i h
    cases d with
    | zero => exact ho i h
    | succ d => exact hx d i h
  | .loop b, ex, ex', out, out', hx, _, i, h => by
    simp only [Stmt.live, loopHead] at h ⊢
    refine Stmt.liveL_add dead H b (0 :: ex) (0 :: ex') 0 0 (fun d i h => ?_) (fun i h => Or.inl h) i h
    cases d with
    | zero => exact Or.inl h
    | succ d => exact hx d i h
  | .exit d, ex, ex', out, out', hx, _, i, h => by simp only [Stmt.live] at h ⊢; exact hx d i h
  | .ret o, ex, ex', out, out', _, _, i, h => by simp only [Stmt.live] at h ⊢; exact Or.inl h
  | .abort, ex, ex', out, out', _, _, i, h => by simp only [Stmt.live] at h ⊢; exact Or.inl h
theorem Stmt.liveL_add (dead H : LSet) : ∀ (ss : List Stmt) (ex ex' : List LSet) (out out' : LSet),
    (∀ d i, LSet.has (ex'.getD d 0) i = true → LSet.has (ex.getD d 0) i = true ∨ H.has i = true) →
    (∀ i, out'.has i = true → out.has i = true ∨ H.has i = true) →
    ∀ i, (Stmt.liveL dead ex' out' ss).has i = true → (Stmt.liveL dead ex out ss).has i = true ∨ H.has i = true
  | [], _, _, _, _, _, ho, i, h => by simp only [Stmt.liveL] at h ⊢; exact ho i h
  | s :: r, ex, ex', out, out', hx, ho, i, h => by
    simp only [Stmt.liveL] at h ⊢
    exact Stmt.live_add dead H s ex ex' _ _ hx (Stmt.liveL_add dead H r ex ex' out out' hx ho) i h
end

/-- **A loop's head set is closed**: with it at the body's end, the body needs no more. -/
theorem loopHead_closed (dead : LSet) (ex : List LSet) (b : List Stmt) (i : Nat)
    (h : (Stmt.liveL dead (loopHead (fun H => Stmt.liveL dead (H :: ex) H b) :: ex)
      (loopHead fun H => Stmt.liveL dead (H :: ex) H b) b).has i = true) :
    (loopHead fun H => Stmt.liveL dead (H :: ex) H b).has i = true := by
  have := Stmt.liveL_add dead (loopHead fun H => Stmt.liveL dead (H :: ex) H b) b (0 :: ex) _ 0 _
    (fun d i h => by
      cases d with
      | zero => exact Or.inr h
      | succ d => exact Or.inl h) (fun i h => Or.inr h) i h
  exact this.elim id id

/-! ## Two runs -/

/-- The locals agree on `S`. -/
def AgreeOn (S : LSet) (e e' : Nat → Word) : Prop := ∀ i, S.has i = true → e i = e' i

/-- What is live where a run ends. -/
def endLive (ex : List LSet) (out : LSet) : Res → LSet
  | .done => out
  | .exit d => ex.getD d 0
  | _ => 0

theorem AgreeOn.zero (e e' : Nat → Word) : AgreeOn 0 e e' := fun i h => by simp [LSet.has] at h

theorem AgreeOn.left {S T : LSet} {e e' : Nat → Word} (h : AgreeOn (S ||| T) e e') : AgreeOn S e e' :=
  fun i hi => h i (by rw [LSet.has_or, hi]; rfl)

theorem AgreeOn.right {S T : LSet} {e e' : Nat → Word} (h : AgreeOn (S ||| T) e e') : AgreeOn T e e' :=
  fun i hi => h i (by rw [LSet.has_or, hi, Bool.or_true])

theorem AgreeOn.set {S : LSet} {l : Nat} {e e' : Nat → Word} (h : AgreeOn (S.del (LSet.one l)) e e') (v : Word) :
    AgreeOn S (setL e l v) (setL e' l v) := by
  intro i hi
  simp only [setL]
  split
  · rfl
  · refine h i ?_
    rw [LSet.has_del, hi, LSet.has_one]
    simp [Ne.symm ‹¬ i = l›]

theorem Operand.val_on {o : Operand} {e e' : Nat → Word} (h : AgreeOn o.uses e e') : o.val e = o.val e' := by
  cases o with
  | loc i => exact h i (by simp [Operand.uses, LSet.has_one])
  | const v => rfl

theorem vals_on : ∀ {os : List Operand} {e e' : Nat → Word}, AgreeOn (usesL os) e e' →
    ∀ o ∈ os, o.val e = o.val e'
  | [], _, _, _, o, ho => by cases ho
  | x :: xs, _, _, h, o, ho => by
    simp only [usesL] at h
    rcases List.mem_cons.mp ho with e | ho
    · subst e; exact Operand.val_on h.left
    · exact vals_on h.right o ho

theorem Rvalue.evalG_on {G : Nat → Bool} {rv : Rvalue} {e e' : Nat → Word} {m : Nat → Half} {top : Nat}
    (h : AgreeOn rv.uses e e') : rv.evalG G e m top = rv.evalG G e' m top := by
  cases rv with
  | use o => simp [Rvalue.evalG, Rvalue.eval, Operand.val_on (o := o) h]
  | unary op o => simp [Rvalue.evalG, Rvalue.eval, Operand.val_on (o := o) h]
  | binary op a b =>
    simp only [Rvalue.uses] at h
    simp [Rvalue.evalG, Rvalue.eval, Operand.val_on h.left, Operand.val_on h.right]
  | elem b i =>
    simp only [Rvalue.uses] at h
    simp [Rvalue.evalG, Rvalue.eval, Operand.val_on h.left, Operand.val_on h.right]
  | elemH x b i =>
    simp only [Rvalue.uses] at h
    simp [Rvalue.evalG, Rvalue.eval, Operand.val_on h.left, Operand.val_on h.right]
  | load w p => cases w <;> simp [Rvalue.evalG, Rvalue.eval, Operand.val_on (o := p) h]
  | addrOf l => simp [Rvalue.evalG, Rvalue.eval]

/-- **Only the live locals matter.** `ss` run from locals that agree on `liveL 0 ex out ss` ends in the same
way, with the same memory, and the locals agree on what is live there. -/
theorem live_sound (G : Nat → Bool) (P : Program) : ∀ f top ss ex out (e e' : Nat → Word) m r e1 m1,
    AgreeOn (Stmt.liveL 0 ex out ss) e e' → execG G P f top ss e m = some (r, e1, m1) →
    ∃ e1', execG G P f top ss e' m = some (r, e1', m1) ∧ AgreeOn (endLive ex out r) e1 e1' := by
  intro f
  induction f with
  | zero => intro top ss ex out e e' m r e1 m1 _ h; simp [execG] at h
  | succ f ih =>
  intro top ss ex out e e' m r e1 m1 ha hx
  cases ss with
  | nil =>
    simp only [execG, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact ⟨e', by simp [execG], ha⟩
  | cons s rest =>
  simp only [Stmt.liveL] at ha
  have go := fun e2 e2' m2 h2 hx2 => ih top rest ex out e2 e2' m2 r e1 m1 h2 hx2
  cases s with
  | assign l rv =>
    simp only [Stmt.live, LSet.has_zero, Bool.false_eq_true, if_false] at ha
    simp only [execG] at hx ⊢
    rw [← Rvalue.evalG_on ha.right]
    cases hv : rv.evalG G e m top with
    | none => rw [hv] at hx; simp at hx
    | some v => rw [hv] at hx; exact go _ _ _ (ha.left.set v) hx
  | store w p v =>
    simp only [Stmt.live] at ha
    simp only [execG] at hx ⊢
    rw [← Operand.val_on ha.right.left, ← Operand.val_on ha.right.right]
    split at hx
    · rw [if_pos ‹_›]; exact go _ _ _ ha.left hx
    · simp at hx
  | call l g args =>
    simp only [Stmt.live] at ha
    have hval := vals_on ha.right
    cases g with
    | fn name =>
      simp only [Callee.writes, if_true] at ha
      simp only [execG] at hx ⊢
      cases hf : P.find? (·.name == name) with
      | none => rw [hf] at hx; simp at hx
      | some fn =>
      rw [hf] at hx; simp only at hx ⊢
      have he0 : (fun i => if h : i < args.length then args[i].val e' else 0#32) =
          (fun i => if h : i < args.length then args[i].val e else 0#32) := by
        funext i
        split
        · exact (hval _ (List.getElem_mem _)).symm
        · rfl
      rw [he0]
      cases hc : called (Stmt.takesAddrL fn.body) G (execG (plus G (fn.arrAt (calleeTop top fn.locals (args.length - 6)))) P f (calleeTop top fn.locals (args.length - 6)) fn.body
          (fun i => if h : i < args.length then args[i].val e else 0#32)) m with
      | none => rw [hc] at hx; simp at hx
      | some y =>
      rw [hc] at hx
      obtain ⟨r1, e2, m2⟩ := y
      cases r1 with
      | ret v => exact go _ _ _ (ha.left.set v) hx
      | abort =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        exact ⟨e', rfl, AgreeOn.zero _ _⟩
      | done => simp at hx
      | exit d => simp at hx
    | foreign g =>
      rw [execG_foreign] at hx ⊢
      have hm : args.map (·.val e') = args.map (·.val e) :=
        List.map_congr_left fun o ho => (hval o ho).symm
      rw [hm]
      split at hx
      · rw [if_pos ‹_›]
        refine go _ _ _ ?_ hx
        have hl := ha.left
        cases hr : g.result with
        | true => simp only [Callee.writes, hr, if_true] at hl; simp only [Foreign.put, hr, if_true]; exact hl.set _
        | false =>
          simp only [Callee.writes, hr, Bool.false_eq_true, if_false] at hl
          simp only [Foreign.put, hr, Bool.false_eq_true, if_false]; exact hl
      · simp at hx
  | cond o a b =>
    simp only [Stmt.live] at ha
    simp only [execG] at hx ⊢
    rw [← Operand.val_on ha.left]
    cases hc : execG G P f top (if o.val e ≠ 0#32 then a else b) e m with
    | none => rw [hc] at hx; simp at hx
    | some y =>
    obtain ⟨r1, e2, m2⟩ := y
    have hab : AgreeOn (Stmt.liveL 0 ex (Stmt.liveL 0 ex out rest) (if o.val e ≠ 0#32 then a else b)) e e' := by
      split
      · exact ha.right.left
      · exact ha.right.right
    obtain ⟨e2', hx', h2⟩ := ih _ _ _ _ _ _ _ _ _ _ hab hc
    rw [hc] at hx; rw [hx']
    cases r1 with
    | done => exact go _ _ _ h2 hx
    | _ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      exact ⟨e2', rfl, h2⟩
  | block b =>
    simp only [Stmt.live] at ha
    simp only [execG] at hx ⊢
    cases hc : execG G P f top b e m with
    | none => rw [hc] at hx; simp at hx
    | some y =>
    obtain ⟨r1, e2, m2⟩ := y
    obtain ⟨e2', hx', h2⟩ := ih _ _ _ _ _ _ _ _ _ _ ha hc
    rw [hc] at hx; rw [hx']
    cases r1 with
    | done => exact go _ _ _ h2 hx
    | exit d =>
      cases d with
      | zero => exact go _ _ _ h2 hx
      | succ d =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        exact ⟨e2', rfl, h2⟩
    | _ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      exact ⟨e2', rfl, h2⟩
  | loop b =>
    have hb : AgreeOn (Stmt.liveL 0 (loopHead (fun H => Stmt.liveL 0 (H :: ex) H b) :: ex)
        (loopHead fun H => Stmt.liveL 0 (H :: ex) H b) b) e e' :=
      fun i hi => ha i (by simp only [Stmt.live]; exact loopHead_closed 0 ex b i hi)
    simp only [execG] at hx ⊢
    cases hc : execG G P f top b e m with
    | none => rw [hc] at hx; simp at hx
    | some y =>
    obtain ⟨r1, e2, m2⟩ := y
    obtain ⟨e2', hx', h2⟩ := ih _ _ _ _ _ _ _ _ _ _ hb hc
    rw [hc] at hx; rw [hx']
    have again : AgreeOn (loopHead fun H => Stmt.liveL 0 (H :: ex) H b) e2 e2' →
        execG G P f top (.loop b :: rest) e2 m2 = some (r, e1, m1) →
        ∃ e1', execG G P f top (.loop b :: rest) e2' m2 = some (r, e1', m1) ∧ AgreeOn (endLive ex out r) e1 e1' :=
      fun h hx2 => ih top (.loop b :: rest) ex out e2 e2' m2 r e1 m1 (by simpa only [Stmt.liveL, Stmt.live] using h) hx2
    cases r1 with
    | done => exact again h2 hx
    | exit d =>
      cases d with
      | zero => exact again h2 hx
      | succ d =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        exact ⟨e2', rfl, h2⟩
    | _ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      exact ⟨e2', rfl, h2⟩
  | exit d =>
    simp only [Stmt.live] at ha
    simp only [execG, Option.some.injEq, Prod.mk.injEq] at hx ⊢
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact ⟨e', ⟨rfl, rfl, rfl⟩, ha⟩
  | ret o =>
    simp only [Stmt.live] at ha
    simp only [execG, Option.some.injEq, Prod.mk.injEq] at hx ⊢
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact ⟨e', ⟨by rw [Operand.val_on ha], rfl, rfl⟩, AgreeOn.zero _ _⟩
  | abort =>
    simp only [execG, Option.some.injEq, Prod.mk.injEq] at hx ⊢
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact ⟨e', ⟨rfl, rfl, rfl⟩, AgreeOn.zero _ _⟩

end Vspa.Backend.Mir
