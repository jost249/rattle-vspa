/-
The step of an address right behind its last access (docs/BACKEND.md).

`p := p + 4` moves up in its statement list, past statements that have nothing to do with `p`, until it stands behind one that has.
There the driver with homes makes one op of the access and the step (`Alloc.postHd`). A branch it passes only falls through or panics
(`Stmt.without`). After a panic `p` has another value than before the pass, which nobody reads (`Eqv`).
-/
import VspaModel.Backend.ProgPass
import VspaModel.Backend.Live

namespace Vspa.Backend.Mir
open Vspa.Backend

/-- `p := p + 4`, or `p := p + 2` for half-words. -/
def Stmt.stepOf : Stmt → Option Nat
  | .assign p (.binary .add (.loc q) (.const c)) => if p = q ∧ (c = 4#32 ∨ c = 2#32) then some p else none
  | _ => none

theorem Stmt.stepOf_some {t : Stmt} {p : Nat} (h : t.stepOf = some p) : ∃ c, t = .assign p (.binary .add (.loc p) (.const c)) := by
  unfold Stmt.stepOf at h
  split at h
  · split at h
    · next h' => obtain ⟨rfl, -⟩ := h'; cases h; exact ⟨_, rfl⟩
    · cases h
  · cases h

mutual
/-- Locals read other than as the address of a word or half-word, or by their own step. -/
def Stmt.values : Stmt → LSet
  | .assign _ (.load .bits32 (.loc _)) | .assign _ (.load .bits16 (.loc _)) => 0
  | .assign _ (.elem (.loc _) i) | .assign _ (.elemH _ (.loc _) i) => i.uses
  | .assign _ (.binary .atWord (.loc _) i) | .assign _ (.binary .atHalf (.loc _) i) => i.uses
  | .assign l (.binary .add (.loc p) (.const c)) => if l = p ∧ (c = 4#32 ∨ c = 2#32) then 0 else LSet.one p
  | .assign _ rv => rv.uses
  | .store .bits32 (.loc _) v | .store .bits16 (.loc _) v => v.uses
  | .store _ a v => a.uses ||| v.uses
  | .call _ _ args => _root_.Vspa.Backend.Mir.usesL args
  | .cond o a b => o.uses ||| (Stmt.valuesL a ||| Stmt.valuesL b)
  | .block b | .loop b => Stmt.valuesL b
  | .ret o => o.uses
  | _ => 0
def Stmt.valuesL : List Stmt → LSet
  | [] => 0
  | s :: r => s.values ||| Stmt.valuesL r
end

mutual
/-- A statement without `p` that falls through or panics. -/
def Stmt.without (p : Nat) : Stmt → Bool
  | .assign l rv => decide (l ≠ p) && !rv.uses.has p
  | .store _ a v => !a.uses.has p && !v.uses.has p
  | .cond o a b => !o.uses.has p && Stmt.withoutL p a && Stmt.withoutL p b
  | .abort => true
  | _ => false
def Stmt.withoutL (p : Nat) : List Stmt → Bool
  | [] => true
  | s :: r => s.without p && Stmt.withoutL p r
end

/-- `s` in front of `r`, but behind the steps `r` starts with that `s` has nothing to do with. -/
def Stmt.push (s : Stmt) : List Stmt → List Stmt
  | [] => [s]
  | t :: r => match t.stepOf with
    | some p => if s.without p then t :: s.push r else s :: t :: r
    | none => s :: t :: r

mutual
def Stmt.near : Stmt → Stmt
  | .cond o a b => .cond o (Stmt.nearL a) (Stmt.nearL b)
  | .block b => .block (Stmt.nearL b)
  | .loop b => .loop (Stmt.nearL b)
  | s => s
def Stmt.nearL : List Stmt → List Stmt
  | [] => []
  | s :: r => s.near.push (Stmt.nearL r)
end

def Fn.near (f : Fn) : Fn := f.keep { f with body := Stmt.nearL f.body }
def Program.near (P : Program) : Program := P.map Fn.near

/-! ## It keeps every run -/

theorem Operand.val_set {p : Nat} {o : Operand} (h : o.uses.has p = false) (e : Nat → Word) (v : Word) :
    o.val (setL e p v) = o.val e := by
  cases o with
  | const c => rfl
  | loc i =>
    simp only [Operand.uses, LSet.has_one, decide_eq_false_iff_not] at h
    simp only [Operand.val, setL, if_neg h]

theorem Rvalue.evalG_set {p : Nat} {rv : Rvalue} (h : rv.uses.has p = false) (G : Nat → Bool) (e : Nat → Word) (v : Word)
    (m : Nat → Half) (top : Nat) : rv.evalG G (setL e p v) m top = rv.evalG G e m top := by
  cases rv with
  | use o => simp only [Rvalue.evalG, Rvalue.eval, Operand.val_set (o := o) h]
  | unary op o => simp only [Rvalue.evalG, Rvalue.eval, Operand.val_set (o := o) h]
  | load w o => cases w <;> simp only [Rvalue.evalG, Rvalue.eval, Operand.val_set (o := o) h]
  | addrOf l => rfl
  | binary op a b =>
    simp only [Rvalue.uses, LSet.has_or, Bool.or_eq_false_iff] at h
    simp only [Rvalue.evalG, Rvalue.eval, Operand.val_set h.1, Operand.val_set h.2]
  | elem a b =>
    simp only [Rvalue.uses, LSet.has_or, Bool.or_eq_false_iff] at h
    simp only [Rvalue.evalG, Rvalue.eval, Operand.val_set h.1, Operand.val_set h.2]
  | elemH x a b =>
    simp only [Rvalue.uses, LSet.has_or, Bool.or_eq_false_iff] at h
    simp only [Rvalue.evalG, Rvalue.eval, Operand.val_set h.1, Operand.val_set h.2]

theorem setL_comm {l p : Nat} (h : l ≠ p) (e : Nat → Word) (v w : Word) : setL (setL e l v) p w = setL (setL e p w) l v := by
  funext i; simp only [setL]; split
  · next h1 => subst h1; rw [if_neg (Ne.symm h)]
  · rfl

/-- The same result, but for the locals after a panic. -/
def Eqv (r r' : Res × (Nat → Word) × (Nat → Half)) : Prop := r'.1 = r.1 ∧ r'.2.2 = r.2.2 ∧ (r.1 ≠ .abort → r'.2.1 = r.2.1)

theorem Eqv.refl (r : Res × (Nat → Word) × (Nat → Half)) : Eqv r r := ⟨rfl, rfl, fun _ => rfl⟩
theorem Eqv.trans {a b c : Res × (Nat → Word) × (Nat → Half)} (h : Eqv a b) (h' : Eqv b c) : Eqv a c :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun q => (h'.2.2 (by rw [h.1]; exact q)).trans (h.2.2 q)⟩

variable {G : Nat → Bool} {P : Program}

/-- Statements without `p` do the same whatever `p` holds, and leave it. -/
theorem without_exec (p : Nat) (v : Word) (top : Nat) : ∀ (f : Nat) (ss : List Stmt) (e : Nat → Word) (m : Nat → Half)
    (r : Res × (Nat → Word) × (Nat → Half)), Stmt.withoutL p ss = true → execG G P f top ss e m = some r →
    execG G P f top ss (setL e p v) m = some (r.1, setL r.2.1 p v, r.2.2) ∧ r.2.1 p = e p ∧ (r.1 = .done ∨ r.1 = .abort)
  | 0, _, _, _, _, _, h => by simp [execG] at h
  | f + 1, [], e, m, r, _, h => by simp only [execG, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, .inl rfl⟩
  | f + 1, s :: ss, e, m, r, hw, h => by
    rw [Stmt.withoutL, Bool.and_eq_true] at hw
    obtain ⟨hs, hss⟩ := hw
    have ih := without_exec p v top f
    cases s with
    | assign l rv =>
      simp only [Stmt.without, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hs
      simp only [execG, Rvalue.evalG_set hs.2] at h ⊢
      cases hv : rv.evalG G e m top with
      | none => rw [hv] at h; cases h
      | some w =>
        rw [hv] at h
        obtain ⟨h1, h2, h3⟩ := ih ss _ m r hss h
        rw [setL_comm hs.1] at h1
        exact ⟨h1, h2.trans (by simp [setL, Ne.symm hs.1]), h3⟩
    | store w a x =>
      simp only [Stmt.without, Bool.and_eq_true, Bool.not_eq_true'] at hs
      simp only [execG, Operand.val_set hs.1, Operand.val_set hs.2] at h ⊢
      split at h
      · next hk => rw [if_pos hk]; exact ih ss e _ r hss h
      · cases h
    | abort => simp only [execG, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, .inr rfl⟩
    | cond o a b =>
      simp only [Stmt.without, Bool.and_eq_true, Bool.not_eq_true'] at hs
      simp only [execG, Operand.val_set hs.1.1] at h ⊢
      have hw : Stmt.withoutL p (if o.val e ≠ 0#32 then a else b) = true := by
        split
        · exact hs.1.2
        · exact hs.2
      cases h1 : execG G P f top (if o.val e ≠ 0#32 then a else b) e m with
      | none => rw [h1] at h; cases h
      | some r1 =>
        obtain ⟨t, e1, m1⟩ := r1
        obtain ⟨k1, k2, k3⟩ := ih _ e m _ hw h1
        rw [h1] at h; rw [k1]
        rcases k3 with k3 | k3 <;> simp only at k3 k2 <;> subst k3
        · obtain ⟨q1, q2, q3⟩ := ih ss e1 m1 r hss h
          exact ⟨q1, q2.trans k2, q3⟩
        · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, k2, .inr rfl⟩
    | _ => simp [Stmt.without] at hs

/-- A statement and the step behind it, the step first. -/
theorem step_first {c : Word} {p f top : Nat} {s : Stmt} {r : List Stmt} (hs : s.without p = true) {e : Nat → Word} {m : Nat → Half}
    {x : Res × (Nat → Word) × (Nat → Half)}
    (h : execG G P f top (s :: .assign p (.binary .add (.loc p) (.const c)) :: r) e m = some x) :
    ∃ x', execG G P f top (s :: r) (setL e p (e p + c)) m = some x' ∧ Eqv x x' := by
  have hst : ∀ {f : Nat} {e : Nat → Word} {m : Nat → Half}, execG G P f top (.assign p (.binary .add (.loc p) (.const c)) :: r) e m = some x →
      execG G P f top r (setL e p (e p + c)) m = some x := by
    intro f e m h
    cases f with
    | zero => simp [execG] at h
    | succ f => rw [execG] at h; exact execG_succ f top r _ m x h
  cases f with
  | zero => simp [execG] at h
  | succ f =>
  cases s with
  | assign l rv =>
    simp only [Stmt.without, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hs
    rw [execG] at h
    cases hv : rv.evalG G e m top with
    | none => rw [hv] at h; cases h
    | some v =>
      rw [hv] at h
      have := hst h
      rw [show setL e l v p = e p by simp [setL, Ne.symm hs.1], setL_comm hs.1] at this
      exact ⟨x, by rw [execG, Rvalue.evalG_set hs.2, hv]; exact this, .refl x⟩
  | store w a v =>
    simp only [Stmt.without, Bool.and_eq_true, Bool.not_eq_true'] at hs
    rw [execG] at h
    split at h
    · next hk => exact ⟨x, by rw [execG, Operand.val_set hs.1, Operand.val_set hs.2, if_pos hk]; exact hst h, .refl x⟩
    · cases h
  | abort =>
    simp only [execG, Option.some.injEq] at h; subst h
    exact ⟨_, rfl, rfl, rfl, fun q => absurd rfl q⟩
  | cond o a b =>
    simp only [Stmt.without, Bool.and_eq_true, Bool.not_eq_true'] at hs
    have hw : Stmt.withoutL p (if o.val e ≠ 0#32 then a else b) = true := by
        split
        · exact hs.1.2
        · exact hs.2
    rw [execG] at h
    cases h1 : execG G P f top (if o.val e ≠ 0#32 then a else b) e m with
    | none => rw [h1] at h; cases h
    | some r1 =>
      obtain ⟨t, e1, m1⟩ := r1
      obtain ⟨k1, k2, k3⟩ := without_exec p (e p + c) top f _ e m _ hw h1
      rw [h1] at h
      rcases k3 with k3 | k3 <;> simp only at k3 k2 <;> subst k3
      · have := hst h
        rw [k2] at this
        exact ⟨x, by rw [execG, Operand.val_set hs.1.1, k1]; exact this, .refl x⟩
      · simp only [Option.some.injEq] at h; subst h
        exact ⟨(.abort, setL e1 p (e p + c), m1), by rw [execG, Operand.val_set hs.1.1, k1], rfl, rfl, fun q => absurd rfl q⟩
  | _ => simp [Stmt.without] at hs

theorem push_exec (top : Nat) (s : Stmt) : ∀ (r : List Stmt) (f : Nat) (e : Nat → Word) (m : Nat → Half)
    (x : Res × (Nat → Word) × (Nat → Half)), execG G P f top (s :: r) e m = some x →
    ∃ f' x', execG G P f' top (s.push r) e m = some x' ∧ Eqv x x'
  | [], f, _, _, x, h => ⟨f, x, h, .refl x⟩
  | t :: r, f, e, m, x, h => by
    unfold Stmt.push
    split
    case h_2 => exact ⟨f, x, h, .refl x⟩
    next p hp =>
    split
    case isFalse => exact ⟨f, x, h, .refl x⟩
    next hw =>
    obtain ⟨c, rfl⟩ := Stmt.stepOf_some hp
    obtain ⟨x1, h1, q1⟩ := step_first hw h
    obtain ⟨f', x', h2, q2⟩ := push_exec top s r f _ m x1 h1
    exact ⟨f' + 1, x', by rw [execG]; exact h2, q1.trans q2⟩

theorem nearL_exec : ∀ (f top : Nat) (ss : List Stmt) (e : Nat → Word) (m : Nat → Half) (x : Res × (Nat → Word) × (Nat → Half)),
    execG G P f top ss e m = some x → ∃ f' x', execG G P f' top (Stmt.nearL ss) e m = some x' ∧ Eqv x x'
  | 0, _, _, _, _, _, h => by simp [execG] at h
  | f + 1, top, [], e, m, x, h => ⟨1, x, by rw [Stmt.nearL]; rw [execG] at h ⊢; exact h, .refl x⟩
  | f + 1, top, s :: r, e, m, x, h => by
    have ih := nearL_exec f
    -- it is enough to run the statement itself in front of the rest
    suffices hk : ∃ f' x', execG G P f' top (s.near :: Stmt.nearL r) e m = some x' ∧ Eqv x x' by
      obtain ⟨f1, x1, h1, q1⟩ := hk
      obtain ⟨f2, x2, h2, q2⟩ := push_exec top s.near (Stmt.nearL r) f1 e m x1 h1
      exact ⟨f2, x2, by rw [Stmt.nearL]; exact h2, q1.trans q2⟩
    -- a part, then what follows it, at one fuel
    have two : ∀ {top1 top2 : Nat} {a b : List Stmt} {e1 e2 : Nat → Word} {m1 m2 : Nat → Half} {x1 x2 : Res × (Nat → Word) × (Nat → Half)},
        (∃ f' x', execG G P f' top1 a e1 m1 = some x' ∧ Eqv x1 x') → (∃ f' x', execG G P f' top2 b e2 m2 = some x' ∧ Eqv x2 x') →
        ∃ f' x' x'', (execG G P f' top1 a e1 m1 = some x' ∧ Eqv x1 x') ∧ execG G P f' top2 b e2 m2 = some x'' ∧ Eqv x2 x'' := by
      intro top1 top2 a b e1 e2 m1 m2 x1 x2 ⟨f1, y1, h1, q1⟩ ⟨f2, y2, h2, q2⟩
      exact ⟨f1 + f2, y1, y2, ⟨execG_add f2 f1 _ _ _ _ _ h1, q1⟩, by rw [Nat.add_comm]; exact execG_add f1 f2 _ _ _ _ _ h2, q2⟩
    have eq3 : ∀ {t : Res} {e1 : Nat → Word} {m1 : Nat → Half} {y : Res × (Nat → Word) × (Nat → Half)}, Eqv (t, e1, m1) y → t ≠ .abort → y = (t, e1, m1) := by
      intro t e1 m1 y q ht; obtain ⟨a, b, c⟩ := y; obtain ⟨q1, q2, q3⟩ := q; simp only at q1 q2 q3; rw [q1, q2, q3 ht]
    cases s with
    | assign l rv =>
      rw [execG] at h
      cases hv : rv.evalG G e m top with
      | none => rw [hv] at h; cases h
      | some v =>
        rw [hv] at h
        obtain ⟨f', x', h1, q⟩ := ih top r _ m x h
        exact ⟨f' + 1, x', by rw [Stmt.near, execG, hv] <;> first | exact h1 | (intros; contradiction), q⟩
    | store w a v =>
      rw [execG] at h
      split at h
      · next hk =>
        obtain ⟨f', x', h1, q⟩ := ih top r _ _ x h
        exact ⟨f' + 1, x', by rw [Stmt.near, execG, if_pos hk] <;> first | exact h1 | (intros; contradiction), q⟩
      · cases h
    | exit d => exact ⟨1, x, h, .refl x⟩
    | ret o => exact ⟨1, x, h, .refl x⟩
    | abort => exact ⟨1, x, h, .refl x⟩
    | cond o a b =>
      have hi : (if o.val e ≠ 0#32 then Stmt.nearL a else Stmt.nearL b) = Stmt.nearL (if o.val e ≠ 0#32 then a else b) := by split <;> rfl
      rw [execG] at h
      cases h1 : execG G P f top (if o.val e ≠ 0#32 then a else b) e m with
      | none => rw [h1] at h; cases h
      | some r1 =>
        obtain ⟨t, e1, m1⟩ := r1
        rw [h1] at h
        have i1 := ih _ _ _ _ _ h1
        cases t with
        | done =>
          obtain ⟨f', y1, y2, ⟨k1, q1⟩, k2, q2⟩ := two i1 (ih top r e1 m1 x h)
          rw [eq3 q1 (by simp)] at k1
          exact ⟨f' + 1, y2, by simp only [Stmt.near, execG, hi, k1]; exact k2, q2⟩
        | _ =>
          simp only [Option.some.injEq] at h; subst h
          obtain ⟨f', y1, k1, q1⟩ := i1
          refine ⟨f' + 1, y1, ?_, q1⟩
          obtain ⟨t', e', m'⟩ := y1
          obtain ⟨rfl, -, -⟩ := q1
          simp only [Stmt.near, execG, hi, k1]
    | block b =>
      rw [execG] at h
      cases h1 : execG G P f top b e m with
      | none => rw [h1] at h; cases h
      | some r1 =>
        obtain ⟨t, e1, m1⟩ := r1
        rw [h1] at h
        have i1 := ih _ _ _ _ _ h1
        have on : ∀ {t}, t ≠ .abort → Eqv (t, e1, m1) (t, e1, m1) := fun _ => .refl _
        cases t with
        | done =>
          obtain ⟨f', y1, y2, ⟨k1, q1⟩, k2, q2⟩ := two i1 (ih top r e1 m1 x h)
          rw [eq3 q1 (by simp)] at k1
          exact ⟨f' + 1, y2, by simp only [Stmt.near, execG, k1]; exact k2, q2⟩
        | exit d =>
          cases d with
          | zero =>
            obtain ⟨f', y1, y2, ⟨k1, q1⟩, k2, q2⟩ := two i1 (ih top r e1 m1 x h)
            rw [eq3 q1 (by simp)] at k1
            exact ⟨f' + 1, y2, by simp only [Stmt.near, execG, k1]; exact k2, q2⟩
          | succ d =>
            simp only [Option.some.injEq] at h; subst h
            obtain ⟨f', y1, k1, q1⟩ := i1
            rw [eq3 q1 (by simp)] at k1
            exact ⟨f' + 1, _, by simp only [Stmt.near, execG, k1], .refl _⟩
        | _ =>
          simp only [Option.some.injEq] at h; subst h
          obtain ⟨f', y1, k1, q1⟩ := i1
          refine ⟨f' + 1, y1, ?_, q1⟩
          obtain ⟨t', e', m'⟩ := y1
          obtain ⟨rfl, -, -⟩ := q1
          simp only [Stmt.near, execG, k1]
    | loop b =>
      rw [execG] at h
      cases h1 : execG G P f top b e m with
      | none => rw [h1] at h; cases h
      | some r1 =>
        obtain ⟨t, e1, m1⟩ := r1
        rw [h1] at h
        have i1 := ih _ _ _ _ _ h1
        have back : execG G P f top (.loop b :: r) e1 m1 = some x →
            ∃ f' x', execG G P f' top (.loop (Stmt.nearL b) :: Stmt.nearL r) e1 m1 = some x' ∧ Eqv x x' := fun h => by
          obtain ⟨f', x', h2, q⟩ := ih top (.loop b :: r) e1 m1 x h
          -- no step passes a loop
          have : Stmt.nearL (.loop b :: r) = .loop (Stmt.nearL b) :: Stmt.nearL r := by
            rw [Stmt.nearL, Stmt.near]
            cases Stmt.nearL r with
            | nil => rfl
            | cons t r' => unfold Stmt.push; split <;> rfl
          rw [this] at h2
          exact ⟨f', x', h2, q⟩
        cases t with
        | done =>
          obtain ⟨f', y1, y2, ⟨k1, q1⟩, k2, q2⟩ := two i1 (back h)
          rw [eq3 q1 (by simp)] at k1
          exact ⟨f' + 1, y2, by simp only [Stmt.near, execG, k1]; exact k2, q2⟩
        | exit d =>
          cases d with
          | zero =>
            obtain ⟨f', y1, y2, ⟨k1, q1⟩, k2, q2⟩ := two i1 (back h)
            rw [eq3 q1 (by simp)] at k1
            exact ⟨f' + 1, y2, by simp only [Stmt.near, execG, k1]; exact k2, q2⟩
          | succ d =>
            simp only [Option.some.injEq] at h; subst h
            obtain ⟨f', y1, k1, q1⟩ := i1
            rw [eq3 q1 (by simp)] at k1
            exact ⟨f' + 1, _, by simp only [Stmt.near, execG, k1], .refl _⟩
        | _ =>
          simp only [Option.some.injEq] at h; subst h
          obtain ⟨f', y1, k1, q1⟩ := i1
          refine ⟨f' + 1, y1, ?_, q1⟩
          obtain ⟨t', e', m'⟩ := y1
          obtain ⟨rfl, -, -⟩ := q1
          simp only [Stmt.near, execG, k1]
    | call l g args =>
      cases g with
      | foreign g =>
        rw [execG_foreign] at h
        split at h
        · next hk =>
          obtain ⟨f', x', h1, q⟩ := ih top r _ _ x h
          exact ⟨f' + 1, x', by rw [Stmt.near, execG_foreign, if_pos hk] <;> first | exact h1 | (intros; contradiction), q⟩
        · cases h
      | fn name =>
        simp only [execG] at h
        cases hg : P.find? (·.name == name) with
        | none => rw [hg] at h; cases h
        | some g =>
        rw [hg] at h; simp only at h
        cases h1 : called (Stmt.takesAddrL g.body) G (execG (plus G (g.arrAt (calleeTop top g.locals (args.length - 6)))) P f
            (calleeTop top g.locals (args.length - 6)) g.body (fun i => if h : i < args.length then args[i].val e else 0#32)) m with
        | none => rw [h1] at h; cases h
        | some r1 =>
          obtain ⟨t, e1, m1⟩ := r1
          rw [h1] at h
          have near : (Stmt.call l (.fn name) args).near = .call l (.fn name) args := by simp [Stmt.near]
          have more := fun k => called_mono (fun _ _ h => execG_add k f _ _ _ _ _ h) h1
          cases t with
          | ret v =>
            obtain ⟨f', x', h2, q⟩ := ih top r _ _ x h
            refine ⟨f + f' + 1, x', ?_, q⟩
            rw [near]; simp only [execG, hg, more f']
            rw [Nat.add_comm]; exact execG_add f f' _ _ _ _ _ h2
          | abort =>
            simp only [Option.some.injEq] at h; subst h
            exact ⟨f + 1, _, by rw [near]; simp only [execG, hg, more 0]; rw [show f = f + 0 from rfl, more 0], .refl _⟩
          | _ => cases h

/-- **The pass keeps every run of a call.** -/
theorem near_exec (f top l : Nat) (g : Callee) (args : List Operand) (e : Nat → Word) (m : Nat → Half)
    (x : Res × (Nat → Word) × (Nat → Half)) (h : execG G P f top [.call l g args] e m = some x) :
    ∃ f', execG G P.near f' top [.call l g args] e m = some x := by
  obtain ⟨f0, h'⟩ := prog_pass (F := Fn.near) (K := fun _ => True) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keeps_keep _ _)
    (fun _ _ _ _ => trivial) false (by simp) (fun g G top e m x _ _ hx => Fn.keep_cases
      (C := fun g => ∃ e1, Runs G (P.map Fn.near) top g.body e m (x.1, e1, x.2.2)) ⟨x.2.1, hx⟩ fun _ => by
        obtain ⟨k, hx⟩ := hx
        obtain ⟨f', ⟨r1, e1, m1⟩, h1, q1, q2, -⟩ := nearL_exec k top _ e m x (hx k (Nat.le_refl _))
        simp only at q1 q2
        subst q1 q2
        exact ⟨e1, .of h1⟩) f G top _ e m x trivial (by simp) h
  exact ⟨f0, h' f0 (Nat.le_refl _)⟩

end Vspa.Backend.Mir
