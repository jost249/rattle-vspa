/-
A test that more than one `if` asks for (docs/BACKEND.md). `c := x == 3; if c …; if c …` would keep `c` as a number 0 or 1 in a register and compare it
with 0 for each `if`. Instead the comparison stands in front of each: `c := x == 3; if c …; c := x == 3; if c …`. Then nobody needs the number, only the flags (`fused`, docs/REGALLOC.md).
-/
import VspaModel.Backend.CondOps

namespace Vspa.Backend.Mir
open Vspa.Backend

/-- `b` holds `op x y`. -/
structure Test where
  b : Nat
  op : Binary
  x : Operand
  y : Operand

def Test.rv (t : Test) : Rvalue := .binary t.op t.x t.y

/-- What the test depends on: nothing of it is written. -/
def Test.free (W : LSet) (t : Test) : Bool := Nat.beq (W &&& (LSet.one t.b ||| (t.x.uses ||| t.y.uses))) 0

/-- What is known behind `s`. -/
def Test.next (F : List Test) (s : Stmt) : List Test :=
  let K := F.filter (Test.free s.writes)
  match s with
  | .assign b (.binary op x y) => if isTest op && !LSet.has (x.uses ||| y.uses) b then ⟨b, op, x, y⟩ :: K else K
  | _ => K

/-- The local that `s` writes. -/
def Stmt.just : Stmt → Option Nat
  | .assign b _ => some b
  | _ => none

/-- The comparison once more in front of `s`, an `if` on a local of `A`; `l` was written right in front of it. -/
def Test.put (A : LSet) (F : List Test) (l : Option Nat) : Stmt → List Stmt
  | .cond (.loc b) _ _ => if l = some b ∨ A.has b = false then [] else match F.find? (fun t => Nat.beq t.b b) with
    | some t => [.assign t.b t.rv]
    | none => []
  | _ => []

mutual
def Stmt.again (A : LSet) (F : List Test) : Stmt → Stmt
  | .cond o a b => .cond o (Stmt.againL A F none a) (Stmt.againL A F none b)
  | .block b => .block (Stmt.againL A F none b)
  | .loop b => .loop (Stmt.againL A (F.filter (Test.free (Stmt.writesL b))) none b)
  | s => s
def Stmt.againL (A : LSet) (F : List Test) (l : Option Nat) : List Stmt → List Stmt
  | [] => []
  | s :: r => Test.put A F l s ++ (Stmt.again A F s :: Stmt.againL A (Test.next F s) s.just r)
end

mutual
/-- Locals that are read other than by an `if` right behind their comparison. -/
def Stmt.lone (l : Option Nat) : Stmt → LSet
  | .assign _ rv => rv.uses
  | .store _ p v => p.uses ||| v.uses
  | .call _ _ args => _root_.Vspa.Backend.Mir.usesL args
  | .cond o a b => (match o with | .loc c => if l = some c then 0 else LSet.one c | _ => 0) ||| (Stmt.loneL none a ||| Stmt.loneL none b)
  | .block b | .loop b => Stmt.loneL none b
  | .ret o => o.uses
  | _ => 0
def Stmt.loneL (l : Option Nat) : List Stmt → LSet
  | [] => 0
  | s :: r => s.lone l ||| Stmt.loneL s.just r
end

/-- Only where it gets rid of the number: every `if` on such a local then has its comparison, and nothing else reads it. -/
def Fn.again (f : Fn) : Fn :=
  let all := 2 ^ f.locals - 1
  let A := LSet.del all (Stmt.loneL none (Stmt.againL all [] none f.body))
  f.keep { f with body := Stmt.againL A [] none f.body }

variable {G : Nat → Bool} {P : Program}

/-! ## What a run does not write -/

theorem setL_out {e : Nat → Word} {l q : Nat} (v : Word) (h : (LSet.one l).has q = false) : setL e l v q = e q := by
  rw [LSet.has_one] at h
  have : q ≠ l := fun h' => by simp [h'] at h
  simp [setL, this]

theorem run_keeps {q : Nat} : ∀ (f : Nat) {top : Nat} {ss : List Stmt} {e : Nat → Word} {m : Nat → Half} {x : Res × (Nat → Word) × (Nat → Half)},
    (Stmt.writesL ss).has q = false → execG G P f top ss e m = some x → x.2.1 q = e q := by
  intro f
  induction f with
  | zero => intro top ss e m x _ h; simp [execG] at h
  | succ f ih =>
  intro top ss e m x hq h
  cases ss with
  | nil => simp only [execG, Option.some.injEq] at h; subst h; rfl
  | cons s rest =>
  simp only [Stmt.writesL, LSet.has_or, Bool.or_eq_false_iff] at hq
  obtain ⟨hs, hr⟩ := hq
  cases s with
  | assign l rv =>
    simp only [execG] at h
    split at h
    · exact (ih hr h).trans (setL_out _ hs)
    · cases h
  | store w p v =>
    simp only [execG] at h
    split at h
    · exact ih hr h
    · cases h
  | call l g args =>
    cases g with
    | foreign g =>
      rw [execG_foreign] at h
      split at h
      · refine (ih hr h).trans ?_
        unfold Foreign.put; split
        · exact setL_out _ hs
        · rfl
      · cases h
    | fn name =>
      simp only [execG] at h
      split at h
      · cases h
      · split at h
        · exact (ih hr h).trans (setL_out _ hs)
        · simp only [Option.some.injEq] at h; subst h; rfl
        · cases h
  | cond o a b =>
    simp only [Stmt.writes, LSet.has_or, Bool.or_eq_false_iff] at hs
    simp only [execG] at h
    have side : (Stmt.writesL (if o.val e ≠ 0#32 then a else b)).has q = false := by
      split
      · exact hs.1
      · exact hs.2
    split at h
    · next h1 => exact (ih hr h).trans (ih side h1)
    · exact ih side h
  | block b =>
    simp only [execG] at h
    split at h
    · next h1 => exact (ih hr h).trans (ih hs h1)
    · next h1 => exact (ih hr h).trans (ih hs h1)
    · next h1 => simp only [Option.some.injEq] at h; subst h; exact (ih hs h1 :)
    · exact ih hs h
  | loop b =>
    have hl : (Stmt.writesL (.loop b :: rest)).has q = false := by simp only [Stmt.writesL, LSet.has_or, Bool.or_eq_false_iff]; exact ⟨hs, hr⟩
    simp only [execG] at h
    split at h
    · next h1 => exact (ih hl h).trans (ih hs h1)
    · next h1 => exact (ih hl h).trans (ih hs h1)
    · next h1 => simp only [Option.some.injEq] at h; subst h; exact (ih hs h1 :)
    · exact ih hs h
  | exit d => simp only [execG, Option.some.injEq] at h; subst h; rfl
  | ret o => simp only [execG, Option.some.injEq] at h; subst h; rfl
  | abort => simp only [execG, Option.some.injEq] at h; subst h; rfl

/-! ## What is known -/

/-- The test holds in `e`. -/
def Test.At (e : Nat → Word) (t : Test) : Prop := isTest t.op = true ∧ e t.b = apply t.op (t.x.val e) (t.y.val e)

theorem Test.free_at {t : Test} {W : LSet} {e e1 : Nat → Word} (hf : t.free W = true) (h : t.At e) (hk : ∀ q, W.has q = false → e1 q = e q) : t.At e1 := by
  have hW : ∀ q, (LSet.one t.b ||| (t.x.uses ||| t.y.uses)).has q = true → e1 q = e q := fun q hq => hk q (by
    have h0 := congrArg (LSet.has · q) (Nat.eq_of_beq_eq_true hf)
    simp only [LSet.has_and, hq, Bool.and_true] at h0
    rw [h0]; exact LSet.not_has_zero q)
  have hx : t.x.val e1 = t.x.val e := Operand.val_on fun q hq => hW q (by simp only [LSet.has_or, hq, Bool.true_or, Bool.or_true])
  have hy : t.y.val e1 = t.y.val e := Operand.val_on fun q hq => hW q (by simp only [LSet.has_or, hq, Bool.or_true])
  refine ⟨h.1, ?_⟩
  rw [hx, hy, hW t.b (by simp [LSet.has_or, LSet.has_one])]; exact h.2

theorem Test.filter_at {F : List Test} {W : LSet} {e e1 : Nat → Word} (h : ∀ t ∈ F, t.At e) (hk : ∀ q, W.has q = false → e1 q = e q) :
    ∀ t ∈ F.filter (Test.free W), t.At e1 := fun t ht => by
  obtain ⟨h1, h2⟩ := List.mem_filter.mp ht
  exact Test.free_at h2 (h t h1) hk

theorem isTest_can {op : Binary} (h : isTest op = true) (y : Word) : canApplyB op y = true := by
  cases op <;> first | (exact absurd h (by decide)) | rfl | (cases h; done)

theorem Test.next_at {F : List Test} {s : Stmt} {f top : Nat} {e e1 : Nat → Word} {m m1 : Nat → Half} (h : ∀ t ∈ F, t.At e)
    (hs : execG G P f top [s] e m = some (.done, e1, m1)) : ∀ t ∈ Test.next F s, t.At e1 := by
  have keep := Test.filter_at (W := s.writes) h fun q hq => run_keeps (q := q) f (by simp only [Stmt.writesL, LSet.has_or, hq, LSet.not_has_zero, Bool.or_false]) hs
  unfold Test.next
  dsimp only
  split
  · next b op x y =>
    split
    · next hc =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', LSet.has_or, Bool.or_eq_false_iff] at hc
      obtain ⟨ho, hx, hy⟩ := hc
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · cases f with
        | zero => simp [execG] at hs
        | succ f =>
        simp only [execG, Rvalue.evalG, Rvalue.eval, isTest_can ho, if_true] at hs
        cases f with
        | zero => simp [execG] at hs
        | succ f =>
        simp only [execG, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨-, rfl, -⟩ := hs
        have on : ∀ o : Operand, o.uses.has b = false → o.val (setL e b (apply op (x.val e) (y.val e))) = o.val e := fun o ho => Operand.val_on fun q hq => by
          have : q ≠ b := fun h' => by rw [h', ho] at hq; cases hq
          simp [setL, this]
        refine ⟨ho, ?_⟩
        dsimp only
        rw [on x hx, on y hy]; simp [setL]
      · exact keep t ht
    · exact keep
  · exact keep

/-- The comparison once more changes nothing. -/
theorem Test.put_runs {A : LSet} {F : List Test} {l : Option Nat} {s : Stmt} {rest : List Stmt} {top : Nat} {e : Nat → Word} {m : Nat → Half} {x}
    (h : ∀ t ∈ F, t.At e) (hr : Runs G P top rest e m x) : Runs G P top (Test.put A F l s ++ rest) e m x := by
  unfold Test.put
  split
  · split
    · exact hr
    · split
      · next t ht =>
        obtain ⟨h1, h2⟩ := h t (List.mem_of_find?_eq_some ht)
        obtain ⟨f0, hr⟩ := hr
        refine .of (f := f0 + 1) ?_
        have he : setL e t.b (apply t.op (t.x.val e) (t.y.val e)) = e := funext fun i => by
          simp only [setL]; split
          · next hi => rw [hi, h2]
          · rfl
        simp only [List.cons_append, List.nil_append, execG, Test.rv, Rvalue.evalG, Rvalue.eval, isTest_can h1, if_true, he]
        exact hr _ (Nat.le_refl _)
      · exact hr
  · exact hr

theorem again_runs (A : LSet) : ∀ (f : Nat) (F : List Test) (l : Option Nat) (top : Nat) (ss : List Stmt) (e : Nat → Word) (m : Nat → Half) (x : Res × (Nat → Word) × (Nat → Half)),
    (∀ t ∈ F, t.At e) → execG G P f top ss e m = some x → Runs G P top (Stmt.againL A F l ss) e m x := by
  intro f
  induction f using Nat.strongRecOn with
  | _ f IH =>
  intro F l top ss e m x hF h
  cases ss with
  | nil => simp only [Stmt.againL]; exact .of h
  | cons s rest =>
  have step : ∀ x, execG G P f top [s] e m = some x → Runs G P top [s.again A F] e m x := by
    intro x h
    cases f with
    | zero => simp [execG] at h
    | succ f =>
    have ih := IH f (Nat.lt_succ_self f)
    have fin : ∀ {e1 m1 r}, execG G P f top [] e1 m1 = some r → r = (.done, e1, m1) := by
      intro e1 m1 r h
      cases f with
      | zero => simp [execG] at h
      | succ f => simp only [execG, Option.some.injEq] at h; exact h.symm
    cases s with
    | cond o a b =>
      simp only [execG] at h
      cases hc : execG G P f top (if o.val e ≠ 0#32 then a else b) e m with
      | none => rw [hc] at h; simp at h
      | some y =>
      have h0 : ∃ f0, ∀ f', f0 ≤ f' → execG G P f' top (if o.val e ≠ 0#32 then Stmt.againL A F none a else Stmt.againL A F none b) e m = some y := by
        have := ih F none top _ e m y hF hc
        split at this <;> next hv => simp only [hv, not_false_eq_true, ne_eq, if_true, if_false]; exact this
      obtain ⟨f0, h0⟩ := h0
      rw [hc] at h
      refine .of (f := f0 + 2) ?_
      simp only [Stmt.again, execG, h0 (f0 + 1) (by omega)]
      obtain ⟨r1, e1, m1⟩ := y
      cases r1 with
      | done => rw [fin h]
      | _ => exact h
    | block b =>
      simp only [execG] at h
      cases hc : execG G P f top b e m with
      | none => rw [hc] at h; simp at h
      | some y =>
      obtain ⟨f0, h0⟩ := ih F none top _ e m y hF hc
      rw [hc] at h
      refine .of (f := f0 + 2) ?_
      simp only [Stmt.again, execG, h0 (f0 + 1) (by omega)]
      obtain ⟨r1, e1, m1⟩ := y
      cases r1 with
      | done => rw [fin h]
      | exit d => cases d with
        | zero => rw [fin h]
        | succ d => exact h
      | _ => exact h
    | loop b =>
      have main : ∀ f0, f0 ≤ f + 1 → ∀ e m, (∀ t ∈ F.filter (Test.free (Stmt.writesL b)), t.At e) → execG G P f0 top [.loop b] e m = some x →
          Runs G P top [.loop (Stmt.againL A (F.filter (Test.free (Stmt.writesL b))) none b)] e m x := by
        intro f0
        induction f0 with
        | zero => intro _ e m _ h; simp [execG] at h
        | succ f0 ihl =>
        intro hle e m hF h
        simp only [execG] at h
        cases hc : execG G P f0 top b e m with
        | none => rw [hc] at h; simp at h
        | some y =>
        obtain ⟨f1, hs⟩ := IH f0 (by omega) _ none top _ e m y hF hc
        rw [hc] at h
        obtain ⟨r1, e1, m1⟩ := y
        have more : execG G P f0 top [.loop b] e1 m1 = some x → Runs G P top [.loop (Stmt.againL A (F.filter (Test.free (Stmt.writesL b))) none b)] e1 m1 x :=
          ihl (by omega) e1 m1 fun t ht => Test.free_at (List.mem_filter.mp ht).2 (hF t ht) fun q hq => run_keeps (q := q) f0 hq hc
        cases r1 with
        | done =>
          obtain ⟨f2, h2⟩ := more h
          exact .of (f := f1 + f2 + 1) (by simp only [execG, hs (f1 + f2) (by omega)]; exact h2 _ (by omega))
        | exit d => cases d with
          | zero =>
            obtain ⟨f2, h2⟩ := more h
            exact .of (f := f1 + f2 + 1) (by simp only [execG, hs (f1 + f2) (by omega)]; exact h2 _ (by omega))
          | succ d => exact .of (f := f1 + 1) (by simp only [execG, hs f1 (Nat.le_refl _)]; exact h)
        | _ => exact .of (f := f1 + 1) (by simp only [execG, hs f1 (Nat.le_refl _)]; exact h)
      exact main (f + 1) (Nat.le_refl _) e m (fun t ht => hF t (List.mem_filter.mp ht).1) h
    | _ => exact .of h
  simp only [Stmt.againL]
  refine Test.put_runs hF ?_
  rcases execG_cons h with ⟨e1, m1, h1, f', hf, h2⟩ | ⟨h1, hr⟩
  · exact (step _ h1).append (ys := Stmt.againL A (Test.next F s) s.just rest) (IH f' hf _ _ _ _ _ _ _ (Test.next_at hF h1) h2)
  · exact (step _ h1).early (ys := Stmt.againL A (Test.next F s) s.just rest) hr

theorem again_carries (G : Nat → Bool) (P : Program) : Carries G P (P.map Fn.again) where
  params name := params_map (F := Fn.again) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keep_params _ _) P name
  run f top l name args e m r _ h := by
    obtain ⟨f0, x⟩ := prog_pass (F := Fn.again) (K := fun _ => True) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keeps_keep _ _)
      (fun _ _ _ _ => trivial) false (by simp) (fun g G top e m x _ _ hx => Fn.keep_cases
        (C := fun g => ∃ e1, Runs G (P.map Fn.again) top g.body e m (x.1, e1, x.2.2)) ⟨x.2.1, hx⟩ fun _ => by
          obtain ⟨k, hx⟩ := hx
          exact ⟨x.2.1, again_runs _ k [] none top g.body e m x (fun _ h => nomatch h) (hx k (Nat.le_refl _))⟩) f G top _ e m r trivial (by simp) h
    exact ⟨f0, x f0 (Nat.le_refl _)⟩

end Vspa.Backend.Mir
