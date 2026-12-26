/-
Assignments that nobody reads (docs/BACKEND.md), dropped from MIR. Unrolled and stepped loops leave many; a local that is read in one
place keeps its register's writes everywhere, and what stands between two uses of an address keeps them from becoming one step.

The pass walks backwards with the live locals. A few locals that nobody reads at all keep one assignment at the start of the body: `Stride` and
`Const` take the names they need from those.
-/
import VspaModel.Backend.Simp

namespace Vspa.Backend.Mir
open Vspa.Backend

def Rvalue.isAddr : Rvalue → Bool | .addrOf _ => true | _ => false

/-- A set that `f` maps into itself, if `n` rounds find one. -/
def dceFix (f : LSet → Option LSet) : Nat → LSet → LSet
  | 0, H => H
  | n + 1, H => match f H with
    | some L => if Nat.beq (H ||| L) H then H else dceFix f n (H ||| L)
    | none => H

mutual
/-- The statement without dead assignments, and the locals live before it: `out` are those behind it, `ex` those where `exit 0`, … go. -/
def Stmt.dce (ex : List LSet) (out : LSet) : Stmt → Option (List Stmt × LSet)
  | .assign l rv => if !out.has l && !rv.isAddr then some ([], out) else some ([.assign l rv], out.del (LSet.one l) ||| rv.uses)
  | .store w p v => some ([.store w p v], out ||| (p.uses ||| v.uses))
  | .call l f args => some ([.call l f args], (if f.writes then out.del (LSet.one l) else out) ||| _root_.Vspa.Backend.Mir.usesL args)
  | .cond o a b => match Stmt.dceL ex out a, Stmt.dceL ex out b with
    | some (a', La), some (b', Lb) => some ([.cond o a' b'], o.uses ||| (La ||| Lb))
    | _, _ => none
  | .block b => match Stmt.dceL (out :: ex) out b with
    | some (b', L) => some ([.block b'], L)
    | none => none
  | .loop b =>
    let H := dceFix (fun H => (Stmt.dceL (H :: ex) H b).map (·.2)) 8 0
    match Stmt.dceL (H :: ex) H b with
    | some (b', L) => if L.sub H then some ([.loop b'], H) else none
    | none => none
  | .exit d => some ([.exit d], ex.getD d 0)
  | .ret o => some ([.ret o], o.uses)
  | .abort => some ([.abort], 0)
def Stmt.dceL (ex : List LSet) (out : LSet) : List Stmt → Option (List Stmt × LSet)
  | [] => some ([], out)
  | s :: r => match Stmt.dceL ex out r with
    | some (r', L) => match s.dce ex L with
      | some (s', L') => some (s' ++ r', L')
      | none => none
    | none => none
end

variable {G : Nat → Bool} {P : Program}

theorem getD_setL {S : LSet} {l : Nat} {e e' : Nat → Word} (h : AgreeOn S e' e) (hl : S.has l = false) (v : Word) :
    AgreeOn S e' (setL e l v) := fun i hi => by
  have : i ≠ l := by rintro rfl; rw [hl] at hi; cases hi
  simp only [setL, if_neg this]; exact h i hi

/-- The run of the new list: it ends as the old one, with the same live locals. -/
def DceOk (G : Nat → Bool) (P : Program) (top : Nat) (ex : List LSet) (out : LSet) (ss' : List Stmt) (e' : Nat → Word) (m : Nat → Half)
    (r : Res × (Nat → Word) × (Nat → Half)) : Prop :=
  ∃ e1, Runs G P top ss' e' m (r.1, e1, r.2.2) ∧ AgreeOn (endLive ex out r.1) e1 r.2.1

theorem dce_exec : ∀ f ex out top ss ss' L e e' m r, AgreeOn L e' e → Stmt.dceL ex out ss = some (ss', L) →
    execG G P f top ss e m = some r → DceOk G P top ex out ss' e' m r := by
  intro f
  induction f using Nat.strongRecOn with
  | _ f IH =>
  intro ex out top ss ss' L e e' m r hA hs h
  cases ss with
  | nil =>
    cases f with
    | zero => simp [execG] at h
    | succ f =>
      simp only [execG, Option.some.injEq] at h; subst h
      simp only [Stmt.dceL, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
      exact ⟨e', .of (f := 1) (by simp only [execG]), hA⟩
  | cons s rest =>
  -- the statement alone
  have step : ∀ r out ss' L, AgreeOn L e' e → s.dce ex out = some (ss', L) → execG G P f top [s] e m = some r → DceOk G P top ex out ss' e' m r := by
    intro r out ss' L hA hs h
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
    | assign l rv =>
      simp only [execG] at h
      cases hv : rv.evalG G e m top with
      | none => rw [hv] at h; simp at h
      | some v =>
      rw [hv] at h; have := fin h; subst this
      simp only [Stmt.dce] at hs
      split at hs
      · rename_i hd
        simp only [Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd
        exact ⟨e', .of (f := 1) (by simp only [execG]), getD_setL hA hd.1 v⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
        refine ⟨setL e' l v, .of (f := 2) (by simp only [execG, Rvalue.evalG_on hA.right, hv]), hA.left.set v⟩
    | store w p v =>
      simp only [Stmt.dce, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
      simp only [execG] at h
      split at h
      · rename_i hs; have := fin h; subst this
        exact ⟨e', .of (f := 2) (by simp only [execG, Operand.val_on hA.right.left, Operand.val_on hA.right.right, hs, if_true]), hA.left⟩
      · simp at h
    | call l g args =>
      simp only [Stmt.dce, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
      have hvs := vals_on hA.right
      have ha : args.map (·.val e') = args.map (·.val e) := List.map_congr_left hvs
      cases g with
      | foreign g =>
        rw [execG_foreign] at h
        split at h
        · rename_i hs; have := fin h; subst this
          refine ⟨g.put e' l (g.sem (args.map (·.val e)) m).1, .of (f := 2) (by rw [execG_foreign, ha, if_pos hs]; simp only [execG]), ?_⟩
          have hl := hA.left
          show AgreeOn out _ (g.put e l _)
          cases hg : g.result with
          | true =>
            simp only [Callee.writes, hg, if_true] at hl
            simp only [Foreign.put, hg, if_true]; exact hl.set _
          | false =>
            simp only [Callee.writes, hg, Bool.false_eq_true, if_false] at hl
            simp only [Foreign.put, hg, Bool.false_eq_true, if_false]; exact hl
        · simp at h
      | fn name =>
        simp only [execG] at h
        cases hf : P.find? (·.name == name) with
        | none => rw [hf] at h; simp at h
        | some fn =>
        rw [hf] at h; simp only at h
        have he : (fun i => if h : i < args.length then args[i].val e' else 0#32) =
            (fun i => if h : i < args.length then args[i].val e else 0#32) := by
          funext i
          split
          · exact hvs _ (List.getElem_mem _)
          · rfl
        rw [← he] at h
        cases hc : called (Stmt.takesAddrL fn.body) G (execG (plus G (fn.arrAt (calleeTop top fn.locals (args.length - 6)))) P f
            (calleeTop top fn.locals (args.length - 6)) fn.body (fun i => if h : i < args.length then args[i].val e' else 0#32)) m with
        | none => rw [hc] at h; simp at h
        | some y =>
        rw [hc] at h
        have hc' := called_more hc
        obtain ⟨r1, e1, m1⟩ := y
        cases r1 with
        | ret v =>
          have := fin h; subst this
          have hl := hA.left
          simp only [Callee.writes, if_true] at hl
          exact ⟨setL e' l v, .callG hf hc' (.of (f := 1) (by simp only [execG])), hl.set v⟩
        | abort =>
          simp only [Option.some.injEq] at h; subst h
          exact ⟨e', .callAbort hf hc', .zero _ _⟩
        | done => simp at h
        | exit d => simp at h
    | cond o a b =>
      simp only [Stmt.dce] at hs
      split at hs
      · rename_i a' La b' Lb ha hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
        simp only [execG] at h
        cases hc : execG G P f top (if o.val e ≠ 0#32 then a else b) e m with
        | none => rw [hc] at h; simp at h
        | some y =>
        rw [hc] at h
        have hy : r = y := by
          obtain ⟨r1, e1, m1⟩ := y
          cases r1 with
          | done => exact fin h
          | _ => simp only [Option.some.injEq] at h; exact h.symm
        subst hy
        have hv : o.val e' = o.val e := Operand.val_on hA.left
        have fold : ∀ e1, Runs G P top (if o.val e ≠ 0#32 then a' else b') e' m (r.1, e1, r.2.2) →
            Runs G P top [.cond o a' b'] e' m (r.1, e1, r.2.2) := by
          intro e1 ⟨f0, h0⟩
          refine .of (f := f0 + 2) ?_
          simp only [execG, hv]
          rw [h0 _ (by omega)]
          obtain ⟨r1, e1, m1⟩ := r
          cases r1 <;> rfl
        by_cases h0 : o.val e ≠ 0#32
        · rw [if_pos h0] at hc
          obtain ⟨e1, x1, x2⟩ := ih _ _ _ _ _ _ _ _ _ _ hA.right.left ha hc
          exact ⟨e1, fold e1 (by rw [if_pos h0]; exact x1), x2⟩
        · rw [if_neg h0] at hc
          obtain ⟨e1, x1, x2⟩ := ih _ _ _ _ _ _ _ _ _ _ hA.right.right hb hc
          exact ⟨e1, fold e1 (by rw [if_neg h0]; exact x1), x2⟩
      · cases hs
    | block b =>
      simp only [Stmt.dce] at hs
      split at hs
      · rename_i b' Lb hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
        simp only [execG] at h
        cases hc : execG G P f top b e m with
        | none => rw [hc] at h; simp at h
        | some y =>
        rw [hc] at h
        obtain ⟨e1', ⟨f0, hs⟩, hR⟩ := ih _ _ _ _ _ _ _ _ _ _ hA hb hc
        obtain ⟨r1, e1, m1⟩ := y
        have hs := hs (f0 + 1) (by omega)
        cases r1 with
        | done => have := fin h; subst this
                  exact ⟨e1', .of (f := f0 + 2) (by simp only [execG, hs]), hR⟩
        | exit d => cases d with
          | zero => have := fin h; subst this
                    exact ⟨e1', .of (f := f0 + 2) (by simp only [execG, hs]), hR⟩
          | succ d => simp only [Option.some.injEq] at h; subst h
                      exact ⟨e1', .of (f := f0 + 2) (by simp only [execG, hs]), hR⟩
        | _ => simp only [Option.some.injEq] at h; subst h
               exact ⟨e1', .of (f := f0 + 2) (by simp only [execG, hs]), hR⟩
      · cases hs
    | loop b =>
      simp only [Stmt.dce] at hs
      generalize dceFix (fun H => (Stmt.dceL (H :: ex) H b).map (·.2)) 8 0 = H at hs
      split at hs
      · rename_i b' Lb hb
        split at hs
        rotate_left
        · cases hs
        rename_i hsub
        simp only [Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
        have main : ∀ f0, f0 ≤ f + 1 → ∀ e e' m, AgreeOn H e' e → execG G P f0 top [.loop b] e m = some r →
            DceOk G P top ex out [.loop b'] e' m r := by
          intro f0
          induction f0 with
          | zero => intro _ e e' m _ h; simp [execG] at h
          | succ f0 ihl =>
          intro hle e e' m hR h
          simp only [execG] at h
          cases hc : execG G P f0 top b e m with
          | none => rw [hc] at h; simp at h
          | some y =>
          rw [hc] at h
          obtain ⟨e1', ⟨f1, hs⟩, hR1⟩ := IH f0 (by omega) _ _ _ _ _ _ _ _ _ _ (fun i hi => hR i (LSet.sub_spec hsub hi)) hb hc
          obtain ⟨r1, e1, m1⟩ := y
          cases r1 with
          | done =>
            obtain ⟨e2, ⟨f2, h1⟩, h2⟩ := ihl (by omega) _ _ _ hR1 h
            exact ⟨e2, .of (f := f1 + f2 + 1) (by simp only [execG, hs (f1 + f2) (by omega)]; exact h1 _ (by omega)), h2⟩
          | exit d => cases d with
            | zero =>
              obtain ⟨e2, ⟨f2, h1⟩, h2⟩ := ihl (by omega) _ _ _ hR1 h
              exact ⟨e2, .of (f := f1 + f2 + 1) (by simp only [execG, hs (f1 + f2) (by omega)]; exact h1 _ (by omega)), h2⟩
            | succ d => simp only [Option.some.injEq] at h; subst h
                        exact ⟨e1', .of (f := f1 + 1) (by simp only [execG, hs f1 (Nat.le_refl _)]), hR1⟩
          | _ => simp only [Option.some.injEq] at h; subst h
                 exact ⟨e1', .of (f := f1 + 1) (by simp only [execG, hs f1 (Nat.le_refl _)]), hR1⟩
        exact main (f + 1) (Nat.le_refl _) e e' m hA h
      · cases hs
    | exit d =>
      simp only [Stmt.dce, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
      simp only [execG, Option.some.injEq] at h; subst h
      exact ⟨e', .of (f := 1) (by simp only [execG]), hA⟩
    | ret o =>
      simp only [Stmt.dce, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
      simp only [execG, Option.some.injEq] at h; subst h
      exact ⟨e', .of (f := 1) (by simp only [execG, Operand.val_on hA]), .zero _ _⟩
    | abort =>
      simp only [Stmt.dce, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
      simp only [execG, Option.some.injEq] at h; subst h
      exact ⟨e', .of (f := 1) (by simp only [execG]), .zero _ _⟩
  simp only [Stmt.dceL] at hs
  split at hs
  rotate_left
  · cases hs
  rename_i r' Lr hr'
  split at hs
  rotate_left
  · cases hs
  rename_i s' Ls hs'
  simp only [Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
  rcases execG_cons h with ⟨e1, m1, h1, f', hf, h2⟩ | ⟨h1, hr⟩
  · obtain ⟨e1', x1, x2⟩ := step _ _ _ _ hA hs' h1
    obtain ⟨e2', y1, y2⟩ := IH f' hf _ _ _ _ _ _ _ _ _ _ x2 hr' h2
    exact ⟨e2', x1.append y1, y2⟩
  · obtain ⟨e1', x1, x2⟩ := step _ _ _ _ hA hs' h1
    refine ⟨e1', x1.early hr, ?_⟩
    have : endLive ex out r.1 = endLive ex Lr r.1 := by
      cases h0 : r.1 with
      | done => exact absurd h0 hr
      | _ => rfl
    rw [this]; exact x2

/-! ## The pass -/

mutual
/-- The locals that assignments write. -/
def Stmt.writeOf : Stmt → LSet
  | .assign l _ => LSet.one l
  | .cond _ a b => Stmt.writesOf a ||| Stmt.writesOf b
  | .block b | .loop b => Stmt.writesOf b
  | _ => 0
def Stmt.writesOf : List Stmt → LSet
  | [] => 0
  | s :: r => s.writeOf ||| Stmt.writesOf r
end

mutual
/-- The locals that are read, and those that calls write. -/
def Stmt.readOf : Stmt → LSet
  | .assign _ rv => rv.uses
  | .store _ p v => p.uses ||| v.uses
  | .call l _ args => LSet.one l ||| _root_.Vspa.Backend.Mir.usesL args
  | .cond o a b => o.uses ||| Stmt.readsOf a ||| Stmt.readsOf b
  | .block b | .loop b => Stmt.readsOf b
  | .ret o => o.uses
  | _ => 0
def Stmt.readsOf : List Stmt → LSet
  | [] => 0
  | s :: r => s.readOf ||| Stmt.readsOf r
end

/-- One assignment for each of `ls`, a local that is not live. -/
def spares (L : LSet) (ls : List Nat) (b : List Stmt) : List Stmt :=
  ls.foldr (fun l b => if L.has l then b else .assign l (.use (.const 0#32)) :: b) b

theorem spares_runs {top : Nat} {b : List Stmt} {L : LSet} {e : Nat → Word} {m : Nat → Half} {r : Res × (Nat → Word) × (Nat → Half)}
    (h : ∀ e', AgreeOn L e' e → ∃ e1, Runs G P top b e' m (r.1, e1, r.2.2)) :
    ∀ (ls : List Nat) (e' : Nat → Word), AgreeOn L e' e → ∃ e1, Runs G P top (spares L ls b) e' m (r.1, e1, r.2.2) := by
  intro ls
  induction ls with
  | nil => exact h
  | cons l ls ih =>
    intro e' he
    show ∃ e1, Runs G P top (if L.has l then spares L ls b else _) e' m _
    split
    · exact ih e' he
    · rename_i hl
      obtain ⟨e1, f0, h0⟩ := ih (setL e' l 0#32) (fun i hi => by
        have : i ≠ l := by rintro rfl; exact hl hi
        simp only [setL, if_neg this]; exact he i hi)
      refine ⟨e1, .step f0 fun f hf => ?_⟩
      simp only [execG, Rvalue.evalG, Rvalue.eval, Operand.val]
      exact h0 f hf

/-- The locals that are written and never read, at most `n`. -/
def Fn.unread (f : Fn) (n : Nat) (writes reads : LSet) : List Nat :=
  ((List.range f.locals).filter fun l => Nat.ble f.params l && writes.has l && !reads.has l).take n

def Fn.dce (n : Nat) (w r : Fn → LSet) (f : Fn) : Fn := match Stmt.dceL [] 0 f.body with
  | some (b, L) => f.keep { f with body := spares L (f.unread n (w f) (r f)) b }
  | none => f

theorem Fn.dce_name {n w r} (f : Fn) : (f.dce n w r).name = f.name := by
  unfold Fn.dce; split
  · exact Fn.keep_name _ _
  · rfl
theorem Fn.dce_params {n w r} (f : Fn) : (f.dce n w r).params = f.params := by
  unfold Fn.dce; split
  · exact Fn.keep_params _ _
  · rfl
theorem Fn.dce_keeps {n w r} (f : Fn) : f.keeps (f.dce n w r) = true := by
  unfold Fn.dce; split
  · exact Fn.keeps_keep _ _
  · exact Fn.keeps_self _

theorem dce_run {n : Nat} {w r : Fn → LSet} {f : Fn} {top : Nat} {e m x} (h : Runs G P top f.body e m x) :
    ∃ e1, Runs G P top (f.dce n w r).body e m (x.1, e1, x.2.2) := by
  unfold Fn.dce
  split
  · rename_i b L hb
    refine Fn.keep_cases (C := fun g => ∃ e1, Runs G P top g.body e m (x.1, e1, x.2.2)) ⟨x.2.1, h⟩ fun _ => ?_
    obtain ⟨f0, h⟩ := h
    exact spares_runs (fun e' he => let ⟨e1, h1, _⟩ := dce_exec f0 _ _ _ _ _ _ _ _ _ _ he hb (h f0 (Nat.le_refl _)); ⟨e1, h1⟩) _ e fun _ _ => rfl
  · exact ⟨x.2.1, h⟩

/-- The program without dead assignments; `n` unread locals of every function keep one. -/
def Program.dce (n : Nat) (P : Program) : Program :=
  P.map (Fn.dce n (fun f => Stmt.writesOf f.body) fun f => Stmt.readsOf f.body)

theorem dce_exec_call (n : Nat) (G : Nat → Bool) (P : Program) (f top l : Nat) (g : Callee) (args : List Operand)
    (e : Nat → Word) (m : Nat → Half) (r : Res × (Nat → Word) × (Nat → Half))
    (h : execG G P f top [.call l g args] e m = some r) :
    ∃ f', execG G (P.dce n) f' top [.call l g args] e m = some r := by
  obtain ⟨f0, x⟩ := prog_pass (F := Fn.dce n _ _) (K := fun _ => True) (fun g => Fn.dce_name g) (fun g => Fn.dce_keeps g)
    (fun _ _ _ _ => trivial) false (by simp) (fun _ _ _ _ _ _ _ _ hx => dce_run hx) f G top _ e m r trivial (by simp) h
  exact ⟨f0, x f0 (Nat.le_refl _)⟩

end Vspa.Backend.Mir
