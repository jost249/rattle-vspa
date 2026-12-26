/-
One operation under a condition (docs/BACKEND.md): `t := x ^ k; if c { l := t }` becomes `t := x ^ k; if c { l := x ^ k }`,
and `t := x ^ k; if c { l := t } else { l := x }` becomes `t := x ^ k; l := x; if c { l := l ^ k }`. `t` goes away if nobody else reads
it (`Program.dce`), and the copy costs nothing where `l` and `x` share a register. The selector has one op for such a `cond`, `xor.ne` (`opOf` in HomeSelect.lean).
-/
import VspaModel.Backend.Ifs
import VspaModel.Backend.Flip

namespace Vspa.Backend.Mir
open Vspa.Backend

/-- `cond o [l := t] []` with the value of `t` written out, either way round. -/
def putIn (t : Nat) (rv : Rvalue) : Stmt → Option Stmt
  | .cond o [.assign l (.use (.loc t'))] [] => if t' = t then some (.cond o [.assign l rv] []) else none
  | .cond o [] [.assign l (.use (.loc t'))] => if t' = t then some (.cond o [] [.assign l rv]) else none
  | _ => none

/-- `op x y` with `l` in place of `x`, if `y` is not `l`. -/
def withL (l x : Nat) : Rvalue → Option Rvalue
  | .binary op (.loc x') y => if x' = x && !y.uses.has l then some (.binary op (.loc l) y) else none
  | _ => none

/-- `o := w; if c { l := t } else { l := x }`, where `t` is an operation on `x`, and the same with the sides exchanged. The copy goes in front
of `o := w`, so that a comparison stays beside its `cond`. -/
def twoIn (t : Nat) (rv : Rvalue) : List Stmt → Option (List Stmt)
  | .assign o w :: .cond c [.assign l (.use (.loc t1))] [.assign l' (.use (.loc t2))] :: r =>
    if l' = l && o != l && o != t && o != t1 && o != t2 && w.total && !w.uses.has l && !c.uses.has l && !rv.uses.has o then
      if t1 = t then (withL l t2 rv).map fun rv' => .assign l (.use (.loc t2)) :: .assign o w :: .cond c [.assign l rv'] [] :: r
      else if t2 = t then (withL l t1 rv).map fun rv' => .assign l (.use (.loc t1)) :: .assign o w :: .cond c [] [.assign l rv'] :: r
      else none
    else none
  | _ => none

/-- `t := rv` in front of `ss`: into the next `cond`, past assignments that change neither `t` nor what `rv` reads. -/
def toCond (t : Nat) (rv : Rvalue) : Nat → List Stmt → Option (List Stmt)
  | 0, _ => none
  | n + 1, ss => match twoIn t rv ss with
    | some out => some out
    | none => match ss with
      | .assign l w :: r => if w.total && l != t && !rv.uses.has l then (toCond t rv n r).map (.assign l w :: ·) else none
      | s :: r => (putIn t rv s).map (· :: r)
      | [] => none

def condHead : List Stmt → List Stmt
  | .assign t (.binary op x y) :: r =>
    if (condOp op).isSome && !(Rvalue.binary op x y).uses.has t then
      match toCond t (.binary op x y) 8 r with
      | some r' => .assign t (.binary op x y) :: r'
      | none => .assign t (.binary op x y) :: r
    else .assign t (.binary op x y) :: r
  | ss => ss

mutual
def Stmt.condOps : Stmt → Stmt
  | .cond o a b => .cond o (Stmt.condOpsL a) (Stmt.condOpsL b)
  | .block b => .block (Stmt.condOpsL b)
  | .loop b => .loop (Stmt.condOpsL b)
  | s => s
def Stmt.condOpsL : List Stmt → List Stmt
  | [] => []
  | s :: r => condHead (s.condOps :: Stmt.condOpsL r)
end

def Fn.condOps (f : Fn) : Fn := f.keep { f with body := Stmt.condOpsL f.body }

variable {G : Nat → Bool} {P : Program}

/-- A `cond` with the value written out runs the same where `t` has that value. -/
theorem putIn_ok {top t : Nat} {rv : Rvalue} (hrv : rv.total = true) {s s' : Stmt} (h : putIn t rv s = some s') {r : List Stmt} {e : Nat → Word}
    (ht : e t = rv.valT e) {m x} (hx : Runs G P top (s :: r) e m x) : Runs G P top (s' :: r) e m x := by
  have hs : ∀ l f, execG G P f top [.assign l (.use (.loc t))] e m = execG G P f top [.assign l rv] e m := fun l f => by
    match f with
    | 0 => rfl
    | f + 1 =>
      have h1 : (Rvalue.use (.loc t)).evalG G e m top = some (rv.valT e) := by rw [← ht]; rfl
      simp only [execG, h1, Rvalue.total_eval hrv]
  obtain ⟨f0, hx⟩ := hx
  refine ⟨f0, fun f hf => ?_⟩
  have hx := hx f hf
  unfold putIn at h
  split at h
  · next o _ _ _ =>
    split at h
    · next he =>
      subst he; cases h
      match f, hx with
      | f + 1, hx =>
        rw [execG] at hx ⊢
        by_cases hz : o.val e = 0#32
        · simp only [hz, ne_eq, not_true_eq_false, if_false] at hx ⊢; first | exact hx | (rw [← hs]; exact hx)
        · simp only [ne_eq, hz, not_false_eq_true, if_true] at hx ⊢; first | exact hx | (rw [← hs]; exact hx)
    · cases h
  · next o _ _ _ =>
    split at h
    · next he =>
      subst he; cases h
      match f, hx with
      | f + 1, hx =>
        rw [execG] at hx ⊢
        by_cases hz : o.val e = 0#32
        · simp only [hz, ne_eq, not_true_eq_false, if_false] at hx ⊢; first | exact hx | (rw [← hs]; exact hx)
        · simp only [ne_eq, hz, not_false_eq_true, if_true] at hx ⊢; first | exact hx | (rw [← hs]; exact hx)
    · cases h
  · cases h

theorem withL_ok {l x : Nat} {rv rv' : Rvalue} (h : withL l x rv = some rv') (hrv : rv.total = true) {e : Nat → Word} {v : Word} (hv : v = e x) :
    rv'.total = true ∧ rv'.valT (setL e l v) = rv.valT e := by
  unfold withL at h
  split at h
  · next op x' y =>
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
      obtain ⟨rfl, hy⟩ := hc
      cases h
      refine ⟨hrv, ?_⟩
      have h1 : y.val (setL e l v) = y.val e := by
        cases y with
        | const v => rfl
        | loc i =>
          refine if_neg fun h => ?_
          subst h; simp [Operand.uses, LSet.has_one] at hy
      simp only [Rvalue.valT, Rvalue.pureVal, h1]
      rw [show (Operand.loc l).val (setL e l v) = (Operand.loc x').val e from (if_pos rfl).trans hv]
    · cases h
  · cases h

/-- One assignment in a `cond`. -/
theorem side_run {top l f : Nat} {rv : Rvalue} (h : rv.total = true) (e : Nat → Word) (m : Nat → Half) :
    execG G P (f + 2) top [.assign l rv] e m = some (.done, setL e l (rv.valT e), m) := by
  simp only [execG, Rvalue.total_eval h]

theorem sideOf_run {top f : Nat} {c : Operand} {a b r : List Stmt} {e e1 : Nat → Word} {m : Nat → Half} {x : Res × (Nat → Word) × (Nat → Half)}
    (h : execG G P (f + 2) top (if c.val e ≠ 0#32 then a else b) e m = some (.done, e1, m)) :
    execG G P (f + 3) top (.cond c a b :: r) e m = some x ↔ execG G P (f + 2) top r e1 m = some x := by
  rw [execG, h]

theorem twoIn_ok {top t : Nat} {rv : Rvalue} (hrv : rv.total = true) {ss out : List Stmt} (h : twoIn t rv ss = some out) {e : Nat → Word} {m x}
    (ht : e t = rv.valT e) (hx : Runs G P top ss e m x) : Runs G P top out e m x := by
  unfold twoIn at h
  split at h
  case h_2 => cases h
  next o w c l t1 l' t2 r =>
  split at h
  case isFalse => cases h
  next hc =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hc
  rw [runs_assign h5] at hx
  -- the environments: in front of the `cond` as it was, and with `l` set already
  have hcv : ∀ v, c.val (setL (setL e l' v) o (w.valT e)) = c.val (setL e o (w.valT e)) := fun v => by
    cases c with
    | const v => rfl
    | loc i =>
      have : i ≠ l' := fun h => by subst h; simp [Operand.uses, LSet.has_one] at h7
      simp only [Operand.val, setL, if_neg this]
  have comm : ∀ v, setL (setL e l' v) o (w.valT e) = setL (setL e o (w.valT e)) l' v := fun v => (setL_two (Ne.symm h1) ..)
  have two : ∀ v v', setL (setL (setL e o (w.valT e)) l' v) l' v' = setL (setL e o (w.valT e)) l' v' := fun v v' => by
    funext i; simp only [setL]; split <;> rfl
  have et1 : ∀ v : Nat, o ≠ v → setL e o (w.valT e) v = e v := fun v h => if_neg (Ne.symm h)
  have hrvo : rv.valT (setL e o (w.valT e)) = rv.valT e := Rvalue.valT_set h8 _ _
  -- the new `cond`, whichever side has the operation
  obtain ⟨f0, hx⟩ := hx
  have hx := hx (f0 + 3) (by omega)
  have use : ∀ v : Nat, (Rvalue.use (.loc v)).total = true := fun _ => rfl
  have uval : ∀ (v : Nat) e', (Rvalue.use (.loc v)).valT e' = e' v := fun _ _ => rfl
  split at h
  · next ht1 =>
    subst ht1
    obtain ⟨rv', hw, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g1, g2⟩ := withL_ok (e := setL e o (w.valT e)) (v := e t2) hw hrv (et1 t2 h4).symm
    rw [runs_assign (use t2), runs_assign h5, uval, Rvalue.valT_set h6, comm]
    refine .of (f := f0 + 3) ?_
    rw [← comm]
    by_cases hz : c.val (setL e o (w.valT e)) = 0#32
    · rw [sideOf_run (e1 := setL (setL e o (w.valT e)) l' (e t2)) (by simp only [hz, ne_eq, not_true_eq_false, if_false]; rw [side_run (use _), uval, et1 _ h4])] at hx
      rw [sideOf_run (e1 := setL (setL e l' (e t2)) o (w.valT e)) (by rw [hcv]; simp only [hz, ne_eq, not_true_eq_false, if_false]; rw [execG]), comm]
      exact hx
    · rw [sideOf_run (e1 := setL (setL e o (w.valT e)) l' (e t1)) (by simp only [hz, ne_eq, not_false_eq_true, if_true]; rw [side_run (use _), uval, et1 _ h3])] at hx
      rw [sideOf_run (e1 := setL (setL e o (w.valT e)) l' (e t1)) (by
        rw [hcv]; simp only [hz, ne_eq, not_false_eq_true, if_true]; rw [side_run g1, comm, two, g2, hrvo, ht])]
      exact hx
  · split at h
    · next ht2 =>
      subst ht2
      obtain ⟨rv', hw, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨g1, g2⟩ := withL_ok (e := setL e o (w.valT e)) (v := e t1) hw hrv (et1 t1 h3).symm
      rw [runs_assign (use t1), runs_assign h5, uval, Rvalue.valT_set h6]
      refine .of (f := f0 + 3) ?_
      by_cases hz : c.val (setL e o (w.valT e)) = 0#32
      · rw [sideOf_run (e1 := setL (setL e o (w.valT e)) l' (e t2)) (by simp only [hz, ne_eq, not_true_eq_false, if_false]; rw [side_run (use _), uval, et1 _ h4])] at hx
        rw [sideOf_run (e1 := setL (setL e o (w.valT e)) l' (e t2)) (by
          rw [hcv]; simp only [hz, ne_eq, not_true_eq_false, if_false]; rw [side_run g1, comm, two, g2, hrvo, ht])]
        exact hx
      · rw [sideOf_run (e1 := setL (setL e o (w.valT e)) l' (e t1)) (by simp only [hz, ne_eq, not_false_eq_true, if_true]; rw [side_run (use _), uval, et1 _ h3])] at hx
        rw [sideOf_run (e1 := setL (setL e l' (e t1)) o (w.valT e)) (by rw [hcv]; simp only [hz, ne_eq, not_false_eq_true, if_true]; rw [execG]), comm]
        exact hx
    · cases h

theorem toCond_ok {top t : Nat} {rv : Rvalue} (hrv : rv.total = true) : ∀ {n : Nat} {ss out : List Stmt} {e : Nat → Word} {m x},
    toCond t rv n ss = some out → e t = rv.valT e → Runs G P top ss e m x → Runs G P top out e m x := by
  intro n
  induction n with
  | zero => intro ss out e m x h; cases h
  | succ n ih =>
    intro ss out e m x h ht hx
    unfold toCond at h
    split at h
    · next h1 => cases h; exact twoIn_ok hrv h1 ht hx
    · split at h
      · rename_i l w r _
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hc
          obtain ⟨⟨h1, h2⟩, h3⟩ := hc
          obtain ⟨out', h4, rfl⟩ := Option.map_eq_some_iff.mp h
          rw [runs_assign h1] at hx ⊢
          refine ih h4 ?_ hx
          rw [Rvalue.valT_set h3]; exact (if_neg (Ne.symm h2)).trans ht
        · cases h
      · obtain ⟨s', h4, rfl⟩ := Option.map_eq_some_iff.mp h
        exact putIn_ok hrv h4 ht hx
      · cases h

theorem condHead_runs {top : Nat} {ss : List Stmt} {e m r} (h : Runs G P top ss e m r) : Runs G P top (condHead ss) e m r := by
  unfold condHead
  split
  · rename_i t op x y r'
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hc.1
      have hrv : (Rvalue.binary op x y).total = true := (condOp_eval ho 0#32 0#32).2
      split
      · rename_i out h4
        rw [runs_assign hrv] at h ⊢
        refine toCond_ok hrv h4 ?_ h
        rw [Rvalue.valT_set hc.2]; exact if_pos rfl
      · exact h
    · exact h
  · exact h

mutual
theorem condOps_sim : ∀ (s : Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (s.live 0 ex out) [s] [s.condOps]
  | .cond _ a b, ex, out => .cond (condOpsL_sim a ex out) (condOpsL_sim b ex out)
  | .block b, ex, out => .block (condOpsL_sim b (out :: ex) out)
  | .loop b, ex, _ => .loop (loopHead_closed 0 ex b) (condOpsL_sim b _ _)
  | .assign l rv, ex, out => SimL.refl ex out [.assign l rv]
  | .store w p v, ex, out => SimL.refl ex out [.store w p v]
  | .call l f args, ex, out => SimL.refl ex out [.call l f args]
  | .exit d, ex, out => SimL.refl ex out [.exit d]
  | .ret o, ex, out => SimL.refl ex out [.ret o]
  | .abort, ex, out => SimL.refl ex out [.abort]
theorem condOpsL_sim : ∀ (ss : List Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (Stmt.liveL 0 ex out ss) ss (Stmt.condOpsL ss)
  | [], ex, out => SimL.refl ex out _
  | s :: r, ex, out => by
    unfold Stmt.condOpsL
    exact (SimL.cons (condOps_sim s ex _) (condOpsL_sim r ex out)).exact condHead_runs
end

/-- Operations in the `cond` that wants them, and what nobody reads any more cleared away. -/
def Program.condOps (P : Program) : Program := Program.dce 16 (P.map Fn.condOps)

theorem condOps1_carries (G : Nat → Bool) (P : Program) : Carries G P (P.map Fn.condOps) where
  params name := params_map (F := Fn.condOps) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keep_params _ _) P name
  run f top l name args e m r _ h := by
    obtain ⟨f0, x⟩ := prog_pass (F := Fn.condOps) (K := fun _ => True) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keeps_keep _ _)
      (fun _ _ _ _ => trivial) false (by simp) (fun g G top e m x _ _ hx => Fn.keep_cases
        (C := fun g => ∃ e1, Runs G (P.map Fn.condOps) top g.body e m (x.1, e1, x.2.2)) ⟨x.2.1, hx⟩ fun _ => by
          obtain ⟨k, hx⟩ := hx
          obtain ⟨e1, h1, -⟩ := condOpsL_sim (G := G) g.body [] 0 k top e e m x (fun _ _ => rfl) (hx k (Nat.le_refl _))
          exact ⟨e1, h1⟩) f G top _ e m r trivial (by simp) h
    exact ⟨f0, x f0 (Nat.le_refl _)⟩

theorem condOps_carries (G : Nat → Bool) (P : Program) : Carries G P P.condOps := (condOps1_carries G P).trans (dce_carries 16 G _)

end Vspa.Backend.Mir
