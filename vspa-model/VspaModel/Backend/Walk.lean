/-
Fields that follow each other (docs/BACKEND.md). `st[1] = x; st[2] = y` gives each address a local of its own, and each access adds, halves and moves.
Here the addresses `b + c`, `b + c + 4`, … take turns in one local, which steps: `Alloc` then keeps it halved in an `a` register, and access and step
are one op (§11.25). A step behind a loop moves in front of it (`Stmt.early`), so that Near.lean can bring it to its access.

`pickSteps` chooses the names and is not trusted: `renameL` (Names.lean) follows them.
-/
import VspaModel.Backend.Flip
import VspaModel.Backend.Near

namespace Vspa.Backend.Mir
open Vspa.Backend

/-! ## One local for addresses that follow each other -/

/-- The names. `C`: the local, base and offset of the last address of each chain. -/
def pickSteps (ex : List LSet) (out : LSet) : List (Nat × Nat × Word) → Names → List Stmt → List (Names × Names)
  | _, _, [] => []
  | C, M, s :: r =>
    let live := Stmt.liveL 0 ex out r
    let M1 := M.filter fun (l, _) => (s.live 0 ex live).has l
    match s with
    | .assign t (.binary .add (.loc b) (.const c)) =>
      let next := C.find? fun (p, b', c') => b' = b ∧ c = c' + 4#32 ∧ t ≠ p ∧ t ≠ b ∧ !live.has p ∧ !(Stmt.writesOf r).has p
      let M2 := M1.filter (·.1 != t)
      let C := C.filter fun (p, b', _) => b' ≠ t ∧ p ≠ t
      match next with
      | some (p, _, _) => let M3 := (t, p) :: M2; (M1, M3) :: pickSteps ex out ((p, b, c) :: C.filter (·.1 != p)) M3 r
      | none => (M1, M2) :: pickSteps ex out (if t = b then C else (t, b, c) :: C) M2 r
    | _ =>
      -- a chain ends where its base or its local gets another value
      let W := Stmt.writesL [s]
      (M1, M1) :: pickSteps ex out (C.filter fun (p, b, _) => !W.has b && !W.has p) M1 r

def Stmt.oneName (ex : List LSet) (out : LSet) (ss : List Stmt) : List Stmt := (renameL ex out (pickSteps ex out [] [] ss) [] ss).getD ss

mutual
def Stmt.walk (ex : List LSet) (out : LSet) : Stmt → Stmt
  | .cond o a b => .cond o (Stmt.oneName ex out (Stmt.walkL ex out a)) (Stmt.oneName ex out (Stmt.walkL ex out b))
  | .block b => .block (Stmt.oneName (out :: ex) out (Stmt.walkL (out :: ex) out b))
  | .loop b =>
    let H := loopHead fun H => Stmt.liveL 0 (H :: ex) H b
    .loop (Stmt.oneName (H :: ex) H (Stmt.walkL (H :: ex) H b))
  | s => s
def Stmt.walkL (ex : List LSet) (out : LSet) : List Stmt → List Stmt
  | [] => []
  | s :: r => s.walk ex (Stmt.liveL 0 ex out r) :: Stmt.walkL ex out r
end

def Fn.walk (f : Fn) : Fn := f.keep { f with body := Stmt.oneName [] 0 (Stmt.walkL [] 0 f.body) }

variable {G : Nat → Bool} {P : Program}

theorem SimL.trans {ex : List LSet} {out L : LSet} {A B C : List Stmt} (h1 : SimL G P ex out L A B) (h2 : SimL G P ex out (Stmt.liveL 0 ex out B) B C) :
    SimL G P ex out L A C := by
  intro f top e e' m r hA h
  obtain ⟨e1, ⟨f1, x1⟩, x2⟩ := h1 f top e e' m r hA h
  obtain ⟨e2, y1, y2⟩ := h2 f1 top e' e' m _ (fun _ _ => rfl) (x1 f1 (Nat.le_refl _))
  exact ⟨e2, y1, fun i hi => (y2 i hi).trans (x2 i hi)⟩

theorem oneName_sim (ex : List LSet) (out : LSet) (ss : List Stmt) : SimL G P ex out (Stmt.liveL 0 ex out ss) ss (Stmt.oneName ex out ss) := by
  unfold Stmt.oneName
  cases hq : renameL ex out (pickSteps ex out [] [] ss) [] ss with
  | none => exact SimL.refl ex out _
  | some ss' => exact fun f top e e' m x hA h => renameL_exec _ _ _ _ hq f top e e' m x (fun l hl => hA l hl) h

mutual
theorem walk_sim : ∀ (s : Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (s.live 0 ex out) [s] [s.walk ex out]
  | .cond _ a b, ex, out => .cond ((walkL_sim a ex out).trans (oneName_sim ex out _)) ((walkL_sim b ex out).trans (oneName_sim ex out _))
  | .block b, ex, out => .block ((walkL_sim b (out :: ex) out).trans (oneName_sim _ out _))
  | .loop b, ex, _ => .loop (loopHead_closed 0 ex b) ((walkL_sim b _ _).trans (oneName_sim _ _ _))
  | .assign l rv, ex, out => SimL.refl ex out [.assign l rv]
  | .store w p v, ex, out => SimL.refl ex out [.store w p v]
  | .call l f args, ex, out => SimL.refl ex out [.call l f args]
  | .exit d, ex, out => SimL.refl ex out [.exit d]
  | .ret o, ex, out => SimL.refl ex out [.ret o]
  | .abort, ex, out => SimL.refl ex out [.abort]
theorem walkL_sim : ∀ (ss : List Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (Stmt.liveL 0 ex out ss) ss (Stmt.walkL ex out ss)
  | [], ex, out => SimL.refl ex out _
  | s :: r, ex, out => .cons (walk_sim s ex _) (walkL_sim r ex out)
end

/-- A pass whose bodies run as the old ones up to the locals. -/
theorem sim_carries {F : Fn → Fn} {B : Fn → List Stmt} (hF : ∀ f, F f = f.keep { f with body := B f })
    (h : ∀ (G : Nat → Bool) (P : Program) f, SimL G P [] 0 (Stmt.liveL 0 [] 0 f.body) f.body (B f)) (G : Nat → Bool) (P : Program) : Carries G P (P.map F) := by
  have hn : ∀ g, (F g).name = g.name := fun g => by rw [hF]; exact Fn.keep_name _ _
  refine ⟨fun name => params_map (F := F) hn (fun g => by rw [hF]; exact Fn.keep_params _ _) P name, fun f top l name args e m r _ hr => ?_⟩
  obtain ⟨f0, x⟩ := prog_pass (F := F) (K := fun _ => True) hn (fun g => by rw [hF]; exact Fn.keeps_keep _ _)
    (fun _ _ _ _ => trivial) false (by simp) (fun g G top e m x _ _ hx => by
      rw [hF]
      exact Fn.keep_cases (C := fun g => ∃ e1, Runs G (P.map F) top g.body e m (x.1, e1, x.2.2)) ⟨x.2.1, hx⟩ fun _ => by
        obtain ⟨k, hx⟩ := hx
        obtain ⟨e1, h1, -⟩ := h G (P.map F) g k top e e m x (fun _ _ => rfl) (hx k (Nat.le_refl _))
        exact ⟨e1, h1⟩) f G top _ e m r trivial (by simp) hr
  exact ⟨f0, x f0 (Nat.le_refl _)⟩

/-! ## A step in front of the loop that it stands behind -/

mutual
/-- A statement without `p` that ends in front of the next one, or with a panic, and leaves at most `d` blocks and loops around it. -/
def Stmt.free (p d : Nat) : Stmt → Bool
  | .assign l rv => decide (l ≠ p) && !rv.uses.has p
  | .store _ a v => !a.uses.has p && !v.uses.has p
  | .cond o a b => !o.uses.has p && Stmt.freeL p d a && Stmt.freeL p d b
  | .block b | .loop b => Stmt.freeL p (d + 1) b
  | .exit k => decide (k < d)
  | .abort => true
  | _ => false
def Stmt.freeL (p d : Nat) : List Stmt → Bool
  | [] => true
  | s :: r => s.free p d && Stmt.freeL p d r
end

/-- `s` in front of `r`, but behind the steps `r` starts with, where `s` is a branch, a block or a loop that has nothing to do with them. -/
def Stmt.under (s : Stmt) : List Stmt → List Stmt
  | [] => [s]
  | t :: r => match t.stepOf with
    | some p => if s.free p 0 then t :: s.under r else s :: t :: r
    | none => s :: t :: r

mutual
def Stmt.early : Stmt → Stmt
  | .cond o a b => .cond o (Stmt.earlyL a) (Stmt.earlyL b)
  | .block b => .block (Stmt.earlyL b)
  | .loop b => .loop (Stmt.earlyL b)
  | s => s
def Stmt.earlyL : List Stmt → List Stmt
  | [] => []
  | s :: r => match s with
    | .assign l rv => .assign l rv :: Stmt.earlyL r
    | .store w a v => .store w a v :: Stmt.earlyL r
    | s => s.early.under (Stmt.earlyL r)
end

def Fn.early (f : Fn) : Fn := f.keep { f with body := Stmt.earlyL f.body }

/-- How such a statement can end. -/
def Ends (d : Nat) (r : Res) : Prop := r = .done ∨ r = .abort ∨ ∃ k, k < d ∧ r = .exit k

/-- It does the same whatever `p` holds, and leaves it. -/
theorem free_exec (p : Nat) (v : Word) (top : Nat) : ∀ (f d : Nat) (ss : List Stmt) (e : Nat → Word) (m : Nat → Half)
    (r : Res × (Nat → Word) × (Nat → Half)), Stmt.freeL p d ss = true → execG G P f top ss e m = some r →
    execG G P f top ss (setL e p v) m = some (r.1, setL r.2.1 p v, r.2.2) ∧ r.2.1 p = e p ∧ Ends d r.1
  | 0, _, _, _, _, _, _, h => by simp [execG] at h
  | f + 1, d, [], e, m, r, _, h => by simp only [execG, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, .inl rfl⟩
  | f + 1, d, s :: ss, e, m, r, hw, h => by
    have hw0 := hw
    rw [Stmt.freeL, Bool.and_eq_true] at hw
    obtain ⟨hs, hss⟩ := hw
    have ih := free_exec p v top f
    cases s with
    | assign l rv =>
      simp only [Stmt.free, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hs
      simp only [execG, Rvalue.evalG_set hs.2] at h ⊢
      cases hv : rv.evalG G e m top with
      | none => rw [hv] at h; cases h
      | some w =>
        rw [hv] at h
        obtain ⟨h1, h2, h3⟩ := ih d ss _ m r hss h
        rw [setL_comm hs.1] at h1
        exact ⟨h1, h2.trans (by simp [setL, Ne.symm hs.1]), h3⟩
    | store w a x =>
      simp only [Stmt.free, Bool.and_eq_true, Bool.not_eq_true'] at hs
      simp only [execG, Operand.val_set hs.1, Operand.val_set hs.2] at h ⊢
      split at h
      · next hk => rw [if_pos hk]; exact ih d ss e _ r hss h
      · cases h
    | abort => simp only [execG, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, .inr (.inl rfl)⟩
    | exit k => simp only [execG, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, .inr (.inr ⟨k, of_decide_eq_true hs, rfl⟩)⟩
    | cond o a b =>
      simp only [Stmt.free, Bool.and_eq_true, Bool.not_eq_true'] at hs
      simp only [execG, Operand.val_set hs.1.1] at h ⊢
      have hw : Stmt.freeL p d (if o.val e ≠ 0#32 then a else b) = true := by
        split
        · exact hs.1.2
        · exact hs.2
      cases h1 : execG G P f top (if o.val e ≠ 0#32 then a else b) e m with
      | none => rw [h1] at h; cases h
      | some r1 =>
        obtain ⟨t, e1, m1⟩ := r1
        obtain ⟨k1, k2, k3⟩ := ih d _ e m _ hw h1
        rw [h1] at h; rw [k1]
        rcases k3 with k3 | k3 | ⟨k, hk, k3⟩ <;> simp only at k3 k2 <;> subst k3
        · obtain ⟨q1, q2, q3⟩ := ih d ss e1 m1 r hss h
          exact ⟨q1, q2.trans k2, q3⟩
        · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, k2, .inr (.inl rfl)⟩
        · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, k2, .inr (.inr ⟨k, hk, rfl⟩)⟩
    | block b =>
      simp only [Stmt.free] at hs
      simp only [execG] at h ⊢
      cases h1 : execG G P f top b e m with
      | none => rw [h1] at h; cases h
      | some r1 =>
        obtain ⟨t, e1, m1⟩ := r1
        obtain ⟨k1, k2, k3⟩ := ih (d + 1) _ e m _ hs h1
        rw [h1] at h; rw [k1]
        rcases k3 with k3 | k3 | ⟨k, hk, k3⟩ <;> simp only at k3 k2 <;> subst k3
        · obtain ⟨q1, q2, q3⟩ := ih d ss e1 m1 r hss h
          exact ⟨q1, q2.trans k2, q3⟩
        · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, k2, .inr (.inl rfl)⟩
        · cases k with
          | zero =>
            obtain ⟨q1, q2, q3⟩ := ih d ss e1 m1 r hss h
            exact ⟨q1, q2.trans k2, q3⟩
          | succ k => simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, k2, .inr (.inr ⟨k, by omega, rfl⟩)⟩
    | loop b =>
      simp only [Stmt.free] at hs
      simp only [execG] at h ⊢
      cases h1 : execG G P f top b e m with
      | none => rw [h1] at h; cases h
      | some r1 =>
        obtain ⟨t, e1, m1⟩ := r1
        obtain ⟨k1, k2, k3⟩ := ih (d + 1) _ e m _ hs h1
        rw [h1] at h; rw [k1]
        rcases k3 with k3 | k3 | ⟨k, hk, k3⟩ <;> simp only at k3 k2 <;> subst k3
        · obtain ⟨q1, q2, q3⟩ := ih d (.loop b :: ss) e1 m1 r hw0 h
          exact ⟨q1, q2.trans k2, q3⟩
        · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, k2, .inr (.inl rfl)⟩
        · cases k with
          | zero =>
            obtain ⟨q1, q2, q3⟩ := ih d (.loop b :: ss) e1 m1 r hw0 h
            exact ⟨q1, q2.trans k2, q3⟩
          | succ k => simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, k2, .inr (.inr ⟨k, by omega, rfl⟩)⟩
    | _ => simp [Stmt.free] at hs

theorem execG_same {f1 f2 top : Nat} {ss : List Stmt} {e : Nat → Word} {m : Nat → Half} {x y : Res × (Nat → Word) × (Nat → Half)}
    (h1 : execG G P f1 top ss e m = some x) (h2 : execG G P f2 top ss e m = some y) : x = y := by
  have a := execG_add f2 f1 _ _ _ _ _ h1
  have b := execG_add f1 f2 _ _ _ _ _ h2
  rw [Nat.add_comm] at b
  exact Option.some.inj (a.symm.trans b)

/-- Such a statement and the step behind it, the step first. -/
theorem SimL.swap {c : Word} {ex : List LSet} {out : LSet} {s : Stmt} {p : Nat} {r : List Stmt} (hs : s.free p 0 = true) :
    let t := Stmt.assign p (.binary .add (.loc p) (.const c))
    SimL G P ex out (Stmt.liveL 0 ex out (s :: t :: r)) (s :: t :: r) (t :: s :: r) := by
  intro t f top e e' m x hA h
  obtain ⟨e2, ⟨f1, h1⟩, h2⟩ := SimL.refl ex out _ f top e e' m x hA h
  have h1 := h1 f1 (Nat.le_refl _)
  have one : ∀ (e : Nat → Word) m, execG G P 2 top [t] e m = some (.done, setL e p (e p + c), m) := fun e m => by
    simp only [t, execG, Rvalue.evalG, Rvalue.eval, canApplyB, if_true, apply, Operand.val]
  have two : ∀ {y}, Runs G P top (s :: r) (setL e' p (e' p + c)) m y → Runs G P top (t :: s :: r) e' m y := fun h =>
    Runs.append (xs := [t]) (.of (one e' m)) h
  rcases execG_cons h1 with ⟨e1, m1, h3, f', -, h4⟩ | ⟨h3, hr⟩
  · obtain ⟨k1, k2, -⟩ := free_exec p (e' p + c) top _ 0 [s] _ _ _ (by rw [Stmt.freeL, hs]; rfl) h3
    refine ⟨e2, two (Runs.append (xs := [s]) (.of k1) ?_), h2⟩
    rcases execG_cons h4 with ⟨e3, m3, h5, f'', -, h6⟩ | ⟨h5, hr⟩
    · have := execG_same h5 (one e1 m1)
      simp only [Prod.mk.injEq] at this
      obtain ⟨-, rfl, rfl⟩ := this
      rw [show e1 p = e' p from k2] at h6
      exact .of h6
    · have := execG_same h5 (one e1 m1)
      rw [this] at hr; exact absurd rfl hr
  · obtain ⟨k1, -, k3⟩ := free_exec p (e' p + c) top _ 0 [s] _ _ _ (by rw [Stmt.freeL, hs]; rfl) h3
    refine ⟨_, two (Runs.early (xs := [s]) (.of k1) hr), fun i hi => ?_⟩
    rcases k3 with k3 | k3 | ⟨k, hk, -⟩
    · exact absurd k3 hr
    · simp only at k3; rw [k3] at hi; exact absurd hi (by simp [endLive, LSet.has])
    · omega

theorem under_sim (s : Stmt) : ∀ (r : List Stmt) (ex : List LSet) (out : LSet),
    SimL G P ex out (Stmt.liveL 0 ex out (s :: r)) (s :: r) (s.under r)
  | [], ex, out => SimL.refl ex out _
  | t :: r, ex, out => by
    unfold Stmt.under
    split
    case h_2 => exact SimL.refl ex out _
    next p hp =>
    split
    case isFalse => exact SimL.refl ex out _
    next hw =>
    obtain ⟨c, rfl⟩ := Stmt.stepOf_some hp
    exact (SimL.swap hw).trans (.cons (s' := [_]) (SimL.refl ex _ [_]) (under_sim s r ex out))

mutual
theorem early_sim : ∀ (s : Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (s.live 0 ex out) [s] [s.early]
  | .cond _ a b, ex, out => .cond (earlyL_sim a ex out) (earlyL_sim b ex out)
  | .block b, ex, out => .block (earlyL_sim b (out :: ex) out)
  | .loop b, ex, _ => .loop (loopHead_closed 0 ex b) (earlyL_sim b _ _)
  | .assign l rv, ex, out => SimL.refl ex out [.assign l rv]
  | .store w p v, ex, out => SimL.refl ex out [.store w p v]
  | .call l f args, ex, out => SimL.refl ex out [.call l f args]
  | .exit d, ex, out => SimL.refl ex out [.exit d]
  | .ret o, ex, out => SimL.refl ex out [.ret o]
  | .abort, ex, out => SimL.refl ex out [.abort]
theorem earlyL_sim : ∀ (ss : List Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (Stmt.liveL 0 ex out ss) ss (Stmt.earlyL ss)
  | [], ex, out => SimL.refl ex out _
  | s :: r, ex, out => by
    have h : SimL G P ex out (Stmt.liveL 0 ex out (s :: r)) (s :: r) (s.early :: Stmt.earlyL r) := .cons (early_sim s ex _) (earlyL_sim r ex out)
    have u := h.trans (under_sim s.early _ ex out)
    cases s with
    | assign l rv => exact h
    | store w a v => exact h
    | _ => exact u
end

/-! ## The base itself as the first of its fields -/

/-- `p := b + 4`. -/
def Stmt.fieldOf (b : Nat) : Stmt → Option Nat
  | .assign p (.binary .add (.loc b') (.const c)) => if b' = b ∧ c = 4#32 ∧ p ≠ b then some p else none
  | _ => none

/-- An assignment or a store that `p := b + 4` can pass. -/
def Stmt.plain (p b : Nat) : Stmt → Bool
  | .assign l rv => decide (l ≠ p) && decide (l ≠ b) && !rv.uses.has p
  | .store _ a v => !a.uses.has p && !v.uses.has p
  | _ => false

/-- The first `p := b + 4`, taken out of the list, if it can move to its front. -/
def takeField (b : Nat) : List Stmt → Option (Nat × List Stmt)
  | [] => none
  | s :: r => match s.fieldOf b with
    | some p => some (p, r)
    | none => match takeField b r with
      | some (p, r') => if s.plain p b then some (p, s :: r') else none
      | none => none

/-- `s :: r`; where `s` is an access at `b` and a later statement is `p := b + 4`, the access goes through `p`, which then steps. `V`: no such `p`. -/
def Stmt.zero (V : LSet) (s : Stmt) (r : List Stmt) : List Stmt :=
  let go := fun (b : Nat) (no : Nat → Bool) (s' : Nat → Stmt) => match takeField b r with
    | some (p, r') => if V.has p || no p then s :: r else
      .assign p (.use (.loc b)) :: s' p :: .assign p (.binary .add (.loc p) (.const 4#32)) :: r'
    | none => s :: r
  match s with
  | .assign l (.load .bits32 (.loc b)) => if l = b then s :: r else go b (fun p => decide (l = p)) fun p => .assign l (.load .bits32 (.loc p))
  | .store .bits32 (.loc b) v => go b (fun p => v.uses.has p) fun p => .store .bits32 (.loc p) v
  | s => s :: r

/-- An access at `b`, through `p` instead. -/
def Stmt.atBase (p b : Nat) : Stmt → Option Stmt
  | .assign l (.load .bits32 (.loc b')) => if b' = b ∧ l ≠ p then some (.assign l (.load .bits32 (.loc p))) else none
  | .store .bits32 (.loc b') v => if b' = b ∧ v.uses.has p = false then some (.store .bits32 (.loc p) v) else none
  | _ => none

/-- `r` behind `p := b; p := p + 4`, for a place behind `p := b` alone: the first access at `b` goes through `p`, which steps behind it. -/
def lateStep (p b : Nat) : List Stmt → Option (List Stmt)
  | [] => none
  | s :: r => match s.atBase p b with
    | some s' => some (s' :: .assign p (.binary .add (.loc p) (.const 4#32)) :: r)
    | none => if s.plain p b then (lateStep p b r).map (s :: ·) else none

/-- `r` behind `p := b`: the first access at `b` goes through `p`. -/
def viaCopy (p b : Nat) : List Stmt → Option (List Stmt)
  | [] => none
  | s :: r => match s.atBase p b with
    | some s' => some (s' :: r)
    | none => if s.plain p b then (viaCopy p b r).map (s :: ·) else none

/-- The same where the address starts at `b` in front of the access: `p := b; p := p + 4; … load b`, or `p := b; … load b`, where the step comes later. -/
def Stmt.lead (V : LSet) (s : Stmt) (r : List Stmt) : List Stmt := match s, r with
  | .assign p (.use (.loc b)), .assign p' (.binary .add (.loc p'') (.const c)) :: r' =>
    if p' = p ∧ p'' = p ∧ c = 4#32 ∧ p ≠ b ∧ V.has p = false then match lateStep p b r' with
      | some r1 => s :: r1
      | none => s :: r
    else s :: r
  | .assign p (.use (.loc b)), r => if p ≠ b ∧ V.has p = false then match viaCopy p b r with
      | some r1 => s :: r1
      | none => s :: r
    else s :: r
  | _, _ => s :: r

mutual
def Stmt.zeros (V : LSet) : Stmt → Stmt
  | .cond o a b => .cond o (Stmt.zerosL V a) (Stmt.zerosL V b)
  | .block b => .block (Stmt.zerosL V b)
  | .loop b => .loop (Stmt.zerosL V b)
  | s => s
def Stmt.zerosL (V : LSet) : List Stmt → List Stmt
  | [] => []
  | s :: r => match (s.zeros V).zero V (Stmt.zerosL V r) with
    | s' :: r' => s'.lead V r'
    | [] => []
end

/-- Not with a call: no `a` register is kept over it, and then `p` is no better than the sum. -/
def Fn.zeros (f : Fn) : Fn := f.keep { f with body := if Stmt.callsL f.body then f.body else Stmt.zerosL (Stmt.valuesL f.body) f.body }

theorem Runs.asg {top l : Nat} {rv : Rvalue} {v : Word} {rest : List Stmt} {e : Nat → Word} {m : Nat → Half} {x : Res × (Nat → Word) × (Nat → Half)}
    (hv : rv.evalG G e m top = some v) (h : Runs G P top rest (setL e l v) m x) : Runs G P top (.assign l rv :: rest) e m x := by
  obtain ⟨k, h⟩ := h
  exact .step k fun f hf => by simp only [execG, hv]; exact h f hf

theorem takeField_runs {b top : Nat} : ∀ {r r' : List Stmt} {p : Nat} {e : Nat → Word} {m : Nat → Half} {x : Res × (Nat → Word) × (Nat → Half)},
    takeField b r = some (p, r') → Runs G P top r e m x → p ≠ b ∧ Runs G P top r' (setL e p (e b + 4#32)) m x
  | [], _, _, _, _, _, h, _ => by cases h
  | s :: r, r', p, e, m, x, h, hr => by
    unfold takeField at h
    split at h
    · next p' hp =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold Stmt.fieldOf at hp
      split at hp
      · split at hp
        · next hc =>
          obtain ⟨rfl, rfl, hne⟩ := hc
          cases hp
          obtain ⟨k, hr⟩ := hr
          refine ⟨hne, k, fun f hf => ?_⟩
          have := hr (f + 1) (by omega)
          simpa only [execG, Rvalue.evalG, Rvalue.eval, canApplyB, if_true, apply, Operand.val] using this
        · cases hp
      · cases hp
    · split at h
      · next p' r1 ht =>
        split at h
        case isFalse => cases h
        next hs =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨k, hr⟩ := hr
        have hr1 := hr (k + 1) (by omega)
        cases s with
        | assign l rv =>
          simp only [Stmt.plain, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hs
          simp only [execG] at hr1
          cases hv : rv.evalG G e m top with
          | none => rw [hv] at hr1; cases hr1
          | some v =>
            rw [hv] at hr1
            obtain ⟨h1, h2⟩ := takeField_runs ht (.of hr1)
            rw [show setL e l v b = e b by simp [setL, Ne.symm hs.1.2], setL_comm hs.1.1] at h2
            exact ⟨h1, .asg (by rw [Rvalue.evalG_set hs.2]; exact hv) h2⟩
        | store w a v =>
          simp only [Stmt.plain, Bool.and_eq_true, Bool.not_eq_true'] at hs
          simp only [execG] at hr1
          split at hr1
          case isFalse => cases hr1
          next hk =>
          obtain ⟨h1, f0, h2⟩ := takeField_runs ht (.of hr1)
          exact ⟨h1, .step f0 fun f hf => by simp only [execG, Operand.val_set hs.1, Operand.val_set hs.2, if_pos hk]; exact h2 f hf⟩
        | _ => cases hs
      · cases h

theorem zero_runs {top : Nat} {V : LSet} {s : Stmt} {r : List Stmt} {e : Nat → Word} {m : Nat → Half} {x : Res × (Nat → Word) × (Nat → Half)}
    (h : Runs G P top (s :: r) e m x) : Runs G P top (s.zero V r) e m x := by
  have hstep : ∀ {p : Nat} {r' : List Stmt} {e1 : Nat → Word} {m1 : Nat → Half}, Runs G P top r' (setL e1 p (e1 p + 4#32)) m1 x →
      Runs G P top (.assign p (.binary .add (.loc p) (.const 4#32)) :: r') e1 m1 x := fun h => .asg rfl h
  have hat : ∀ (p b : Nat) (e : Nat → Word), (Operand.loc p).val (setL e p (e b)) = (Operand.loc b).val e := fun p b e => by simp [Operand.val, setL]
  unfold Stmt.zero
  dsimp only
  split
  · next l b =>
    split
    · exact h
    next hlb =>
    split
    case h_2 => exact h
    next p r' ht =>
    split
    · exact h
    next hc =>
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
    have hlp := hc.2
    obtain ⟨k, h⟩ := h
    have h1 := h (k + 1) (by omega)
    simp only [execG] at h1
    cases hv : (Rvalue.load .bits32 (.loc b)).evalG G e m top with
    | none => rw [hv] at h1; cases h1
    | some v =>
    rw [hv] at h1
    obtain ⟨hne, h2⟩ := takeField_runs ht (.of h1)
    refine .asg (v := e b) rfl (.asg (v := v) ?_ (hstep ?_))
    · refine Eq.trans ?_ hv
      simp only [Rvalue.evalG, Rvalue.eval, hat p b e]
    · have a : setL (setL e p (e b)) l v p = e b := by simp [setL, Ne.symm hlp]
      rw [show setL e l v b = e b by simp [setL, Ne.symm hlb]] at h2
      rw [a, show setL (setL (setL e p (e b)) l v) p (e b + 4#32) = setL (setL e l v) p (e b + 4#32) by
        funext i; simp only [setL]; split <;> rfl]
      exact h2
  · next b v =>
    split
    case h_2 => exact h
    next p r' ht =>
    split
    · exact h
    next hc =>
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    obtain ⟨k, h⟩ := h
    have h1 := h (k + 1) (by omega)
    simp only [execG] at h1
    by_cases hk : storeOk G .bits32 ((Operand.loc b).val e) = true
    case neg => rw [if_neg hk] at h1; cases h1
    rw [if_pos hk] at h1
    obtain ⟨hne, f0, h2⟩ := takeField_runs ht (.of h1)
    refine .asg (v := e b) rfl (.step (f0 + 1) fun f hf => ?_)
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have two : setL (setL e p (e b)) p (e b + 4#32) = setL e p (e b + 4#32) := by funext i; simp only [setL]; split <;> rfl
    simp only [execG, Operand.val_set hc.2, hat p b e, if_pos hk, Rvalue.evalG, Rvalue.eval, canApplyB, if_true, apply]
    exact (congrArg (fun E => execG G P f top r' E _) two).trans (h2 f (by omega))
  · exact h

theorem lateStep_runs {p b top : Nat} (hpb : p ≠ b) : ∀ {r r' : List Stmt} {e : Nat → Word} {m : Nat → Half} {x : Res × (Nat → Word) × (Nat → Half)},
    lateStep p b r = some r' → Runs G P top r (setL e p (e b + 4#32)) m x → Runs G P top r' (setL e p (e b)) m x
  | [], _, _, _, _, h, _ => by cases h
  | s :: r, r', e, m, x, h, hr => by
    have hb : ∀ w, (Operand.loc b).val (setL e p w) = e b := fun w => by simp [Operand.val, setL, Ne.symm hpb]
    have hp : ∀ w, (Operand.loc p).val (setL e p w) = w := fun w => by simp [Operand.val, setL]
    obtain ⟨k, hr⟩ := hr
    have hr1 := hr (k + 1) (by omega)
    unfold lateStep at h
    split at h
    · next s' hs =>
      cases h
      unfold Stmt.atBase at hs
      split at hs
      · split at hs
        case isFalse => cases hs
        next l b' hc =>
        obtain ⟨rfl, hl⟩ := hc
        cases hs
        simp only [execG] at hr1
        cases hv : (Rvalue.load .bits32 (.loc b')).evalG G (setL e p (e b' + 4#32)) m top with
        | none => rw [hv] at hr1; cases hr1
        | some v =>
          rw [hv] at hr1
          refine .asg (v := v) ?_ (.asg rfl ?_)
          · refine Eq.trans ?_ hv
            simp only [Rvalue.evalG, Rvalue.eval, hb, hp]
          · have a : apply .add ((Operand.loc p).val (setL (setL e p (e b')) l v)) ((Operand.const 4#32).val (setL (setL e p (e b')) l v)) = e b' + 4#32 := by
              simp [Operand.val, setL, Ne.symm hl, apply]
            rw [a, show setL (setL (setL e p (e b')) l v) p (e b' + 4#32) = setL (setL e p (e b' + 4#32)) l v by
              rw [setL_comm hl]; funext i; simp only [setL]; split <;> (try split) <;> simp_all]
            exact .of hr1
      · split at hs
        case isFalse => cases hs
        next b' v hc =>
        obtain ⟨rfl, hv⟩ := hc
        cases hs
        simp only [execG] at hr1
        split at hr1
        case isFalse => cases hr1
        next hk =>
        rw [hb] at hk
        simp only [hb, Operand.val_set hv] at hr1
        obtain ⟨f0, h2⟩ := Runs.of hr1
        refine .step (f0 + 1) fun f hf => ?_
        obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
        have two : setL (setL e p (e b')) p (e b' + 4#32) = setL e p (e b' + 4#32) := by funext i; simp only [setL]; split <;> rfl
        simp only [execG, Operand.val_set hv, hp, if_pos hk, Rvalue.evalG, Rvalue.eval, canApplyB, if_true, apply]
        exact (congrArg (fun E => execG G P f top r E _) two).trans (h2 f (by omega))
      · cases hs
    · split at h
      case isFalse => cases h
      next hs =>
      cases ht : lateStep p b r with
      | none => rw [ht] at h; cases h
      | some r1 =>
      rw [ht] at h; cases h
      cases s with
      | assign l rv =>
        simp only [Stmt.plain, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hs
        simp only [execG] at hr1
        cases hv : rv.evalG G (setL e p (e b + 4#32)) m top with
        | none => rw [hv] at hr1; cases hr1
        | some v =>
          rw [hv] at hr1
          have hr1 := Runs.of hr1
          rw [← setL_comm hs.1.1, show e b = setL e l v b by simp [setL, Ne.symm hs.1.2]] at hr1
          have h2 := lateStep_runs hpb ht hr1
          rw [setL_comm hs.1.1, show setL e l v b = e b by simp [setL, Ne.symm hs.1.2]] at h2
          rw [Rvalue.evalG_set hs.2] at hv
          exact .asg (by rw [Rvalue.evalG_set hs.2]; exact hv) h2
      | store w a v =>
        simp only [Stmt.plain, Bool.and_eq_true, Bool.not_eq_true'] at hs
        simp only [execG, Operand.val_set hs.1, Operand.val_set hs.2] at hr1
        split at hr1
        case isFalse => cases hr1
        next hk =>
        obtain ⟨f0, h2⟩ := lateStep_runs hpb ht (.of hr1)
        exact .step f0 fun f hf => by simp only [execG, Operand.val_set hs.1, Operand.val_set hs.2, if_pos hk]; exact h2 f hf
      | _ => cases hs

theorem viaCopy_runs {p b top : Nat} (hpb : p ≠ b) : ∀ {r r' : List Stmt} {e : Nat → Word} {m : Nat → Half} {x : Res × (Nat → Word) × (Nat → Half)},
    viaCopy p b r = some r' → Runs G P top r (setL e p (e b)) m x → Runs G P top r' (setL e p (e b)) m x
  | [], _, _, _, _, h, _ => by cases h
  | s :: r, r', e, m, x, h, hr => by
    have hs1 : ∀ w, (Operand.loc p).val (setL e p w) = w := fun w => by simp [Operand.val, setL]
    have hs2 : ∀ w, (Operand.loc b).val (setL e p w) = e b := fun w => by simp [Operand.val, setL, Ne.symm hpb]
    unfold viaCopy at h
    split at h
    · next s' hs =>
      cases h
      obtain ⟨k, hr⟩ := hr
      refine ⟨k + 1, fun f hf => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have hr1 := hr (f + 1) (by omega)
      unfold Stmt.atBase at hs
      split at hs
      · split at hs
        case isFalse => cases hs
        next hc =>
        obtain ⟨rfl, -⟩ := hc
        cases hs
        simpa only [execG, Rvalue.evalG, Rvalue.eval, hs1, hs2] using hr1
      · split at hs
        case isFalse => cases hs
        next hc =>
        obtain ⟨rfl, -⟩ := hc
        cases hs
        simpa only [execG, hs1, hs2] using hr1
      · cases hs
    · split at h
      case isFalse => cases h
      next hs =>
      cases ht : viaCopy p b r with
      | none => rw [ht] at h; cases h
      | some r1 =>
      rw [ht] at h; cases h
      obtain ⟨k, hr⟩ := hr
      have hr1 := hr (k + 1) (by omega)
      cases s with
      | assign l rv =>
        simp only [Stmt.plain, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hs
        simp only [execG] at hr1
        cases hv : rv.evalG G (setL e p (e b)) m top with
        | none => rw [hv] at hr1; cases hr1
        | some v =>
          rw [hv] at hr1
          have hr1 := Runs.of hr1
          rw [← setL_comm hs.1.1, show e b = setL e l v b by simp [setL, Ne.symm hs.1.2]] at hr1
          have h2 := viaCopy_runs hpb ht hr1
          rw [setL_comm hs.1.1, show setL e l v b = e b by simp [setL, Ne.symm hs.1.2]] at h2
          exact .asg hv h2
      | store w a v =>
        simp only [execG] at hr1
        split at hr1
        case isFalse => cases hr1
        next hk =>
        obtain ⟨f0, h2⟩ := viaCopy_runs hpb ht (.of hr1)
        exact .step f0 fun f hf => by simp only [execG, if_pos hk]; exact h2 f hf
      | _ => cases hs

theorem lead_runs {top : Nat} {V : LSet} {s : Stmt} {r : List Stmt} {e : Nat → Word} {m : Nat → Half} {x : Res × (Nat → Word) × (Nat → Half)}
    (h : Runs G P top (s :: r) e m x) : Runs G P top (s.lead V r) e m x := by
  unfold Stmt.lead
  split
  · next p b p' p'' c r' =>
    split
    case isFalse => exact h
    next hc =>
    obtain ⟨rfl, rfl, rfl, hpb, -⟩ := hc
    split
    case h_2 => exact h
    next r1 ht =>
    obtain ⟨k, h⟩ := h
    have h1 := h (k + 2) (by omega)
    simp only [execG, Rvalue.evalG, Rvalue.eval, canApplyB, if_true, apply] at h1
    have h2 : Runs G P top r' (setL e p'' (e b + 4#32)) m x := by
      refine .of (f := k) (Eq.trans ?_ h1)
      congr 1
      funext i; simp only [setL, Operand.val]; split <;> simp_all
    exact .asg (v := e b) rfl (lateStep_runs hpb ht h2)
  · next p b _ =>
    split
    case isFalse => exact h
    next hc =>
    split
    case h_2 => exact h
    next r1 ht =>
    obtain ⟨k, h⟩ := h
    have h1 := h (k + 1) (by omega)
    simp only [execG, Rvalue.evalG, Rvalue.eval] at h1
    exact .asg (v := e b) rfl (viaCopy_runs hc.1 ht (.of h1))
  · exact h

mutual
theorem zeros_sim (V : LSet) : ∀ (s : Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (s.live 0 ex out) [s] [s.zeros V]
  | .cond _ a b, ex, out => .cond (zerosL_sim V a ex out) (zerosL_sim V b ex out)
  | .block b, ex, out => .block (zerosL_sim V b (out :: ex) out)
  | .loop b, ex, _ => .loop (loopHead_closed 0 ex b) (zerosL_sim V b _ _)
  | .assign l rv, ex, out => SimL.refl ex out [.assign l rv]
  | .store w p v, ex, out => SimL.refl ex out [.store w p v]
  | .call l f args, ex, out => SimL.refl ex out [.call l f args]
  | .exit d, ex, out => SimL.refl ex out [.exit d]
  | .ret o, ex, out => SimL.refl ex out [.ret o]
  | .abort, ex, out => SimL.refl ex out [.abort]
theorem zerosL_sim (V : LSet) : ∀ (ss : List Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (Stmt.liveL 0 ex out ss) ss (Stmt.zerosL V ss)
  | [], ex, out => SimL.refl ex out _
  | s :: r, ex, out => (SimL.cons (s' := [s.zeros V]) (zeros_sim V s ex _) (zerosL_sim V r ex out)).exact fun h => by
      rw [Stmt.zerosL]
      have h1 : Runs G P _ ((s.zeros V).zero V (Stmt.zerosL V r)) _ _ _ := zero_runs h
      split
      · next s' r' hs => rw [hs] at h1; exact lead_runs h1
      · next hs => rw [hs] at h1; exact h1
end

/-! ## A word of an array by its index -/

/-- `r` without the extension of the sign of `d` in it, where nothing in front of that has to do with `d`. -/
def signOf (d : Nat) : List Stmt → Option (List Stmt)
  | .assign x (.unary (.signExtendFrom .bits16) (.loc y)) :: r =>
    if x = d ∧ y = d then some r else if x = d ∨ y = d then none
    else (signOf d r).map (.assign x (.unary (.signExtendFrom .bits16) (.loc y)) :: ·)
  | .assign x rv :: r => if x = d ∨ rv.uses.has d = true then none else (signOf d r).map (.assign x rv :: ·)
  | .store w p v :: r => if p.uses.has d = true ∨ v.uses.has d = true then none else (signOf d r).map (.store w p v :: ·)
  | _ => none

/-- The word with its sign may as well stand in `d` from the start. -/
theorem signOf_exec {G : Nat → Bool} {P : Program} {d top : Nat} : ∀ (r r' : List Stmt), signOf d r = some r' → ∀ (f : Nat) (e : Nat → Word) (m : Nat → Half)
    (x : Res × (Nat → Word) × (Nat → Half)), (∀ g, f ≤ g → execG G P g top r e m = some x) →
    ∀ g, f ≤ g → execG G P g top r' (setL e d (applyUnary (.signExtendFrom .bits16) (e d))) m = some x := by
  -- a statement that has nothing to do with `d`
  have other : ∀ {y : Nat} {rv : Rvalue} {r r0 : List Stmt}, y ≠ d → rv.uses.has d = false →
      (∀ (f : Nat) (e : Nat → Word) (m : Nat → Half) (x : Res × (Nat → Word) × (Nat → Half)), (∀ g, f ≤ g → execG G P g top r e m = some x) →
        ∀ g, f ≤ g → execG G P g top r0 (setL e d (applyUnary (.signExtendFrom .bits16) (e d))) m = some x) →
      ∀ (f : Nat) (e : Nat → Word) (m : Nat → Half) (x : Res × (Nat → Word) × (Nat → Half)), (∀ g, f ≤ g → execG G P g top (.assign y rv :: r) e m = some x) →
        ∀ g, f ≤ g → execG G P g top (.assign y rv :: r0) (setL e d (applyUnary (.signExtendFrom .bits16) (e d))) m = some x := by
    intro y rv r r0 hy hu ih f e m x h g hg
    match g, hg with
    | 0, hg => exact absurd (h 0 hg) (by simp [execG])
    | g + 1, hg =>
      rw [execG, Rvalue.evalG_set hu]
      cases hv : rv.evalG G e m top with
      | none => have := h (g + 1) hg; rw [execG, hv] at this; cases this
      | some v =>
        simp only
        rw [setL_comm (Ne.symm hy)]
        have hd : e d = setL e y v d := by simp [setL, Ne.symm hy]
        rw [hd]
        refine ih (f - 1) (setL e y v) m x (fun g' hg' => ?_) g (by omega)
        have := h (g' + 1) (by omega)
        rw [execG, hv] at this; exact this
  intro r
  induction r with
  | nil => intro r' h; cases h
  | cons s r ih =>
    intro r' h
    unfold signOf at h
    split at h
    · next x y r1 he =>
      cases he
      split at h
      · next hc =>
        obtain ⟨rfl, rfl⟩ := hc
        cases h
        intro f e m x h g hg
        have h := h (g + 1) (by omega)
        rw [execG] at h
        simpa only [Rvalue.evalG, Rvalue.eval, Operand.val] using h
      · split at h
        · cases h
        · next hc =>
          obtain ⟨h1, h2⟩ := not_or.mp hc
          obtain ⟨r0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
          exact other h1 (by simpa only [Rvalue.uses, Operand.uses, LSet.has_one, decide_eq_false_iff_not] using h2) (ih r0 h0)
    · next x rv r1 _ he =>
      cases he
      split at h
      · cases h
      · next hc =>
        obtain ⟨h1, h2⟩ := not_or.mp hc
        obtain ⟨r0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
        exact other h1 (by simpa using h2) (ih r0 h0)
    · next w p v r1 he =>
      cases he
      split at h
      · cases h
      · next hc =>
        obtain ⟨h1, h2⟩ := not_or.mp hc
        have h1 : p.uses.has d = false := by simpa using h1
        have h2 : v.uses.has d = false := by simpa using h2
        obtain ⟨r0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
        intro f e m x h g hg
        match g, hg with
        | 0, hg => exact absurd (h 0 hg) (by simp [execG])
        | g + 1, hg =>
          rw [execG, Operand.val_set h1, Operand.val_set h2]
          have hs := h (g + 1) hg
          rw [execG] at hs
          split at hs
          · next hok =>
            rw [if_pos hok]
            refine ih r0 h0 (f - 1) e _ x (fun g' hg' => ?_) g (by omega)
            have := h (g' + 1) (by omega)
            rw [execG, if_pos hok] at this; exact this
          · cases hs
    · cases h

/-- `d` gets half-word `i` of the array at `b`; `r` follows. Where it extends the sign, the load does that too (`ldh.s`). -/
def signed (d : Nat) (b i : Operand) (r : List Stmt) : List Stmt := match signOf d r with
  | some r' => .assign d (.elemH true b i) :: r'
  | none => .assign d (.elemH false b i) :: r

theorem signed_exec {G : Nat → Bool} {P : Program} {d : Nat} {b i : Operand} {r : List Stmt} {top f : Nat} {e : Nat → Word} {m : Nat → Half}
    {x : Res × (Nat → Word) × (Nat → Half)} (h : ∀ g, f ≤ g → execG G P (g + 1) top (.assign d (.elemH false b i) :: r) e m = some x) :
    ∀ g, f + 1 ≤ g → execG G P (g + 1) top (signed d b i r) e m = some x := by
  intro g hg
  unfold signed
  split
  · next r' hr =>
    have he : (Rvalue.elemH true b i).evalG G e m top =
        ((Rvalue.elemH false b i).evalG G e m top).map (applyUnary (.signExtendFrom .bits16)) := by
      simp only [Rvalue.evalG]; split <;> rfl
    rw [execG, he]
    cases hv : (Rvalue.elemH false b i).evalG G e m top with
    | none => have := h g (by omega); rw [execG, hv] at this; cases this
    | some v =>
      have := signOf_exec r r' hr f (setL e d v) m x (fun g' hg' => by have := h g' hg'; rw [execG, hv] at this; exact this) g (by omega)
      rw [show ∀ a b, setL (setL e d a) d b = setL e d b from fun a b => by funext i; simp only [setL]; split <;> rfl,
        show setL e d v d = v by simp [setL]] at this
      exact this
  · exact h g (by omega)

/-- `s :: r`; a load at `b + 4 * i` as one that takes `b` and `i` (`Rvalue.elem`), where nobody else reads the sum. What only led to it goes with `dce`. -/
def Stmt.index (ex : List LSet) (out : LSet) (s : Stmt) (r : List Stmt) : List Stmt := match s, r with
  | .assign q (.binary .shiftLeft (.loc i) (.const c)), .assign p (.binary .add (.loc b) (.loc q')) :: .assign d (.load .bits32 (.loc p')) :: r' =>
    if q' = q ∧ p' = p ∧ c = 2#32 ∧ b ≠ q ∧ b ≠ p ∧ i ≠ q ∧ i ≠ p ∧ (d = p ∨ (Stmt.liveL 0 ex out r').has p = false) then
      .assign q (.binary .shiftLeft (.loc i) (.const 2#32)) :: .assign p (.binary .add (.loc b) (.loc q)) :: .assign d (.elem (.loc b) (.loc i)) :: r'
    else s :: r
  | .assign q (.binary .shiftLeft (.loc i) (.const c)), .assign p (.binary .add (.loc b) (.loc q')) :: .assign d (.load .bits16 (.loc p')) :: r' =>
    if q' = q ∧ p' = p ∧ c = 1#32 ∧ b ≠ q ∧ b ≠ p ∧ i ≠ q ∧ i ≠ p ∧ (d = p ∨ (Stmt.liveL 0 ex out r').has p = false) then
      .assign q (.binary .shiftLeft (.loc i) (.const 1#32)) :: .assign p (.binary .add (.loc b) (.loc q)) :: signed d (.loc b) (.loc i) r'
    else s :: r
  | .assign p (.binary .add (.loc b) (.const c)), .assign d (.load .bits16 (.loc p')) :: r' =>
    if p' = p ∧ b ≠ p ∧ (c >>> 1) <<< 1 = c ∧ Nat.blt c.toNat 256 = true ∧ (d = p ∨ (Stmt.liveL 0 ex out r').has p = false) then
      .assign p (.binary .add (.loc b) (.const c)) :: signed d (.loc b) (.const (c >>> 1)) r'
    else s :: r
  | .assign p (.binary .add (.loc b) (.const c)), .assign d (.load .bits32 (.loc p')) :: r' =>
    if p' = p ∧ b ≠ p ∧ (c >>> 2) <<< 2 = c ∧ Nat.blt c.toNat 512 = true ∧ (d = p ∨ (Stmt.liveL 0 ex out r').has p = false) then
      .assign p (.binary .add (.loc b) (.const c)) :: .assign d (.elem (.loc b) (.const (c >>> 2))) :: r'
    else s :: r
  | .assign q (.binary .shiftLeft (.loc i) (.const c)), .assign p (.binary .add (.loc b) (.loc q')) :: .store .bits32 (.loc p') v :: r' =>
    if q' = q ∧ p' = p ∧ c = 2#32 ∧ b ≠ q ∧ i ≠ q ∧ v.uses.has p = false ∧ (Stmt.liveL 0 ex out r').has p = false then
      .assign q (.binary .shiftLeft (.loc i) (.const 2#32)) :: .assign p (.binary .atWord (.loc b) (.loc i)) :: .store .bits32 (.loc p) v :: r'
    else s :: r
  | .assign q (.binary .shiftLeft (.loc i) (.const c)), .assign p (.binary .add (.loc b) (.loc q')) :: .store .bits16 (.loc p') v :: r' =>
    if q' = q ∧ p' = p ∧ c = 1#32 ∧ b ≠ q ∧ i ≠ q ∧ v.uses.has p = false ∧ (Stmt.liveL 0 ex out r').has p = false then
      .assign q (.binary .shiftLeft (.loc i) (.const 1#32)) :: .assign p (.binary .atHalf (.loc b) (.loc i)) :: .store .bits16 (.loc p) v :: r'
    else s :: r
  | .assign p (.binary .add (.loc b) (.const c)), .store .bits16 (.loc p') v :: r' =>
    if p' = p ∧ (c >>> 1) <<< 1 = c ∧ Nat.blt c.toNat 256 = true ∧ v.uses.has p = false ∧ (Stmt.liveL 0 ex out r').has p = false then
      .assign p (.binary .atHalf (.loc b) (.const (c >>> 1))) :: .store .bits16 (.loc p) v :: r'
    else s :: r
  | .assign p (.binary .add (.loc b) (.const c)), .store .bits32 (.loc p') v :: r' =>
    if p' = p ∧ (c >>> 2) <<< 2 = c ∧ Nat.blt c.toNat 512 = true ∧ v.uses.has p = false ∧ (Stmt.liveL 0 ex out r').has p = false then
      .assign p (.binary .atWord (.loc b) (.const (c >>> 2))) :: .store .bits32 (.loc p) v :: r'
    else s :: r
  | s, r => s :: r

mutual
def Stmt.indexed (ex : List LSet) (out : LSet) : Stmt → Stmt
  | .cond o a b => .cond o (Stmt.indexedL ex out a) (Stmt.indexedL ex out b)
  | .block b => .block (Stmt.indexedL (out :: ex) out b)
  | .loop b => let H := loopHead fun H => Stmt.liveL 0 (H :: ex) H b; .loop (Stmt.indexedL (H :: ex) H b)
  | s => s
def Stmt.indexedL (ex : List LSet) (out : LSet) : List Stmt → List Stmt
  | [] => []
  | s :: r => (s.indexed ex (Stmt.liveL 0 ex out r)).index ex out (Stmt.indexedL ex out r)
end

def Fn.indexed (f : Fn) : Fn := f.keep { f with body := Stmt.indexedL [] 0 f.body }

theorem index_runs {top : Nat} {ex : List LSet} {out : LSet} {s : Stmt} {r : List Stmt} {e : Nat → Word} {m : Nat → Half}
    {x : Res × (Nat → Word) × (Nat → Half)} (h : Runs G P top (s :: r) e m x) : Runs G P top (s.index ex out r) e m x := by
  unfold Stmt.index
  split
  · next q i c p b q' d p' r' =>
    split
    · next hc =>
      obtain ⟨rfl, rfl, rfl, h1, h2, h3, h4, -⟩ := hc
      obtain ⟨k, h⟩ := h
      refine ⟨k + 3, fun f hf => ?_⟩
      have h := h f (by omega)
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 3 := ⟨f - 3, by omega⟩
      -- the two loads read the same word
      have hv : ∀ e' : Nat → Word, e' = setL (setL e q' (e i <<< 2)) p' (e b + e i <<< 2) →
          (Rvalue.elem (.loc b) (.loc i)).evalG G e' m top = (Rvalue.load .bits32 (.loc p')).evalG G e' m top := by
        rintro e' rfl
        have hb : setL (setL e q' (e i <<< 2)) p' (e b + e i <<< 2) b = e b := by simp [setL, h1, h2]
        have hi : setL (setL e q' (e i <<< 2)) p' (e b + e i <<< 2) i = e i := by simp [setL, h3, h4]
        have hp : setL (setL e q' (e i <<< 2)) p' (e b + e i <<< 2) p' = elemAddr (e b) (e i) := by simp [setL, elemAddr, BitVec.add_comm]
        simp only [Rvalue.evalG, Rvalue.eval, Operand.val, hb, hi, hp]
      have h0 : (setL e q' (e i <<< 2)) b = e b := by simp [setL, h1]
      have h0' : (setL e q' (e i <<< 2)) q' = e i <<< 2 := by simp [setL]
      have hs : apply .shiftLeft (e i) 2#32 = e i <<< 2 := rfl
      have ha : apply .add (e b) (e i <<< 2) = e b + e i <<< 2 := rfl
      have he : ∀ rv : Rvalue, execG G P (f + 3) top (.assign q' (.binary .shiftLeft (.loc i) (.const 2#32)) :: .assign p' (.binary .add (.loc b) (.loc q')) ::
          .assign d rv :: r') e m = execG G P (f + 1) top (.assign d rv :: r') (setL (setL e q' (e i <<< 2)) p' (e b + e i <<< 2)) m := by
        intro rv
        simp only [execG, Rvalue.evalG, Rvalue.eval, canApplyB, if_true, Operand.val, hs, h0, h0', ha]
      rw [he] at h ⊢
      rw [execG] at h ⊢
      rw [hv _ rfl]; exact h
    · exact h
  · next q i c p b q' d p' r' =>
    split
    · next hc =>
      obtain ⟨rfl, rfl, rfl, h1, h2, h3, h4, -⟩ := hc
      obtain ⟨k, h⟩ := h
      have he : ∀ (T : List Stmt) f, execG G P (f + 3) top (.assign q' (.binary .shiftLeft (.loc i) (.const 1#32)) :: .assign p' (.binary .add (.loc b) (.loc q')) :: T) e m =
          execG G P (f + 1) top T (setL (setL e q' (e i <<< 1)) p' (e b + e i <<< 1)) m := by
        intro T f
        have h0 : (setL e q' (e i <<< 1)) b = e b := by simp [setL, h1]
        have h0' : (setL e q' (e i <<< 1)) q' = e i <<< 1 := by simp [setL]
        simp only [execG, Rvalue.evalG, Rvalue.eval, canApplyB, if_true, Operand.val, show apply .shiftLeft (e i) 1#32 = e i <<< 1 from rfl, h0, h0',
          show apply .add (e b) (e i <<< 1) = e b + e i <<< 1 from rfl]
      have hv : (Rvalue.elemH false (.loc b) (.loc i)).evalG G (setL (setL e q' (e i <<< 1)) p' (e b + e i <<< 1)) m top =
          (Rvalue.load .bits16 (.loc p')).evalG G (setL (setL e q' (e i <<< 1)) p' (e b + e i <<< 1)) m top := by
        have hb : setL (setL e q' (e i <<< 1)) p' (e b + e i <<< 1) b = e b := by simp [setL, h1, h2]
        have hi : setL (setL e q' (e i <<< 1)) p' (e b + e i <<< 1) i = e i := by simp [setL, h3, h4]
        have hp : setL (setL e q' (e i <<< 1)) p' (e b + e i <<< 1) p' = halfAddr (e b) (e i) := by simp [setL, halfAddr, BitVec.add_comm]
        simp only [Rvalue.evalG, Rvalue.eval, Operand.val, hb, hi, hp, withSign, Bool.false_eq_true, if_false]
      refine ⟨k + 4, fun f hf => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 3 := ⟨f - 3, by omega⟩
      rw [he]
      refine signed_exec (f := k) (fun g hg => ?_) f (by omega)
      have h := h (g + 3) (by omega)
      rw [he, execG] at h
      rw [execG, hv]; exact h
    · exact h
  · next p b c d p' r' =>
    split
    · next hc =>
      obtain ⟨rfl, h1, h2, -⟩ := hc
      obtain ⟨k, h⟩ := h
      have he : ∀ (T : List Stmt) f, execG G P (f + 2) top (.assign p' (.binary .add (.loc b) (.const c)) :: T) e m = execG G P (f + 1) top T (setL e p' (e b + c)) m := by
        intro T f
        rw [execG]
        simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, Operand.val, show apply .add (e b) c = e b + c from rfl]
      have hv : (Rvalue.elemH false (.loc b) (.const (c >>> 1))).evalG G (setL e p' (e b + c)) m top = (Rvalue.load .bits16 (.loc p')).evalG G (setL e p' (e b + c)) m top := by
        have hb : setL e p' (e b + c) b = e b := by simp [setL, h1]
        have hp : setL e p' (e b + c) p' = halfAddr (e b) (c >>> 1) := by simp only [setL, if_true, halfAddr, h2, BitVec.add_comm]
        simp only [Rvalue.evalG, Rvalue.eval, Operand.val, hb, hp, withSign, Bool.false_eq_true, if_false]
      refine ⟨k + 3, fun f hf => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
      rw [he]
      refine signed_exec (f := k) (fun g hg => ?_) f (by omega)
      have h := h (g + 2) (by omega)
      rw [he, execG] at h
      rw [execG, hv]; exact h
    · exact h
  · next p b c d p' r' =>
    split
    · next hc =>
      obtain ⟨rfl, h1, h2, -⟩ := hc
      obtain ⟨k, h⟩ := h
      refine ⟨k + 2, fun f hf => ?_⟩
      have h := h f (by omega)
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
      have hv : (Rvalue.elem (.loc b) (.const (c >>> 2))).evalG G (setL e p' (e b + c)) m top = (Rvalue.load .bits32 (.loc p')).evalG G (setL e p' (e b + c)) m top := by
        have hb : setL e p' (e b + c) b = e b := by simp [setL, h1]
        have hp : setL e p' (e b + c) p' = elemAddr (e b) (c >>> 2) := by simp only [setL, if_true, elemAddr, h2, BitVec.add_comm]
        simp only [Rvalue.evalG, Rvalue.eval, Operand.val, hb, hp]
      have he : ∀ rv : Rvalue, execG G P (f + 2) top (.assign p' (.binary .add (.loc b) (.const c)) :: .assign d rv :: r') e m =
          execG G P (f + 1) top (.assign d rv :: r') (setL e p' (e b + c)) m := by
        intro rv
        rw [execG]
        simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, Operand.val, show apply .add (e b) c = e b + c from rfl]
      rw [he] at h ⊢
      rw [execG] at h ⊢
      rw [hv]; exact h
    · exact h
  · next q i c p b q' p' v r' =>
    split
    · next hc =>
      obtain ⟨rfl, rfl, rfl, h1, h2, -, -⟩ := hc
      obtain ⟨k, h⟩ := h
      refine ⟨k + 3, fun f hf => ?_⟩
      have h := h f (by omega)
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 3 := ⟨f - 3, by omega⟩
      have hb : setL e q' (e i <<< 2) b = e b := by simp [setL, h1]
      have hi : setL e q' (e i <<< 2) i = e i := by simp [setL, h2]
      have hq : setL e q' (e i <<< 2) q' = e i <<< 2 := by simp [setL]
      have hs : apply .shiftLeft (e i) 2#32 = e i <<< 2 := rfl
      have ha : apply .add (e b) (e i <<< 2) = apply .atWord (e b) (e i) := rfl
      simpa only [execG, Rvalue.evalG, Rvalue.eval, canApplyB, if_true, Operand.val, hs, hb, hi, hq, ha] using h
    · exact h
  · next q i c p b q' p' v r' =>
    split
    · next hc =>
      obtain ⟨rfl, rfl, rfl, h1, h2, -, -⟩ := hc
      obtain ⟨k, h⟩ := h
      refine ⟨k + 3, fun f hf => ?_⟩
      have h := h f (by omega)
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 3 := ⟨f - 3, by omega⟩
      have hb : setL e q' (e i <<< 1) b = e b := by simp [setL, h1]
      have hi : setL e q' (e i <<< 1) i = e i := by simp [setL, h2]
      have hq : setL e q' (e i <<< 1) q' = e i <<< 1 := by simp [setL]
      have hs : apply .shiftLeft (e i) 1#32 = e i <<< 1 := rfl
      have ha : apply .add (e b) (e i <<< 1) = apply .atHalf (e b) (e i) := rfl
      simpa only [execG, Rvalue.evalG, Rvalue.eval, canApplyB, if_true, Operand.val, hs, hb, hi, hq, ha] using h
    · exact h
  · next p b c p' v r' =>
    split
    · next hc =>
      obtain ⟨rfl, h1, -⟩ := hc
      obtain ⟨k, h⟩ := h
      refine ⟨k + 1, fun f hf => ?_⟩
      have h := h f (by omega)
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have ha : (Rvalue.binary .atHalf (.loc b) (.const (c >>> 1))).evalG G e m top = (Rvalue.binary .add (.loc b) (.const c)).evalG G e m top := by
        simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, Operand.val, show apply .atHalf (e b) (c >>> 1) = e b + (c >>> 1) <<< 1 from rfl, h1,
          show apply .add (e b) c = e b + c from rfl]
      rw [execG] at h ⊢
      rw [ha]; exact h
    · exact h
  · next p b c p' v r' =>
    split
    · next hc =>
      obtain ⟨rfl, h1, -⟩ := hc
      obtain ⟨k, h⟩ := h
      refine ⟨k + 1, fun f hf => ?_⟩
      have h := h f (by omega)
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have ha : (Rvalue.binary .atWord (.loc b) (.const (c >>> 2))).evalG G e m top = (Rvalue.binary .add (.loc b) (.const c)).evalG G e m top := by
        simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, Operand.val, show apply .atWord (e b) (c >>> 2) = e b + (c >>> 2) <<< 2 from rfl, h1,
          show apply .add (e b) c = e b + c from rfl]
      rw [execG] at h ⊢
      rw [ha]; exact h
    · exact h
  · exact h

mutual
theorem indexed_sim : ∀ (s : Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (s.live 0 ex out) [s] [s.indexed ex out]
  | .cond _ a b, ex, out => .cond (indexedL_sim a ex out) (indexedL_sim b ex out)
  | .block b, ex, out => .block (indexedL_sim b (out :: ex) out)
  | .loop b, ex, _ => .loop (loopHead_closed 0 ex b) (indexedL_sim b _ _)
  | .assign l rv, ex, out => SimL.refl ex out [.assign l rv]
  | .store w p v, ex, out => SimL.refl ex out [.store w p v]
  | .call l f args, ex, out => SimL.refl ex out [.call l f args]
  | .exit d, ex, out => SimL.refl ex out [.exit d]
  | .ret o, ex, out => SimL.refl ex out [.ret o]
  | .abort, ex, out => SimL.refl ex out [.abort]
theorem indexedL_sim : ∀ (ss : List Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (Stmt.liveL 0 ex out ss) ss (Stmt.indexedL ex out ss)
  | [], ex, out => SimL.refl ex out _
  | s :: r, ex, out => (SimL.cons (s' := [s.indexed ex (Stmt.liveL 0 ex out r)]) (indexed_sim s ex _) (indexedL_sim r ex out)).exact index_runs
end

/-! ## The sign with the load -/

/-- `s :: r`; a half-word whose sign is extended somewhere behind comes with it (`ldh.s`). -/
def Stmt.sign (s : Stmt) (r : List Stmt) : List Stmt := match s with
  | .assign d (.load .bits16 (.loc p)) => match signOf d r with
    | some r' => .assign d (.elemH true (.loc p) (.const 0#32)) :: r'
    | none => s :: r
  | s => s :: r

mutual
def Stmt.signs : Stmt → Stmt
  | .cond o a b => .cond o (Stmt.signsL a) (Stmt.signsL b)
  | .block b => .block (Stmt.signsL b)
  | .loop b => .loop (Stmt.signsL b)
  | s => s
def Stmt.signsL : List Stmt → List Stmt
  | [] => []
  | s :: r => s.signs.sign (Stmt.signsL r)
end

def Fn.signs (f : Fn) : Fn := f.keep { f with body := Stmt.signsL f.body }

theorem sign_runs {top : Nat} {s : Stmt} {r : List Stmt} {e : Nat → Word} {m : Nat → Half}
    {x : Res × (Nat → Word) × (Nat → Half)} (h : Runs G P top (s :: r) e m x) : Runs G P top (s.sign r) e m x := by
  unfold Stmt.sign
  split
  · next d p =>
    split
    · next r' hr =>
      obtain ⟨k, h⟩ := h
      have hv : (Rvalue.elemH false (.loc p) (.const 0#32)).evalG G e m top = (Rvalue.load .bits16 (.loc p)).evalG G e m top := by
        have ha : halfAddr (e p) 0#32 = e p := by simp [halfAddr]
        simp only [Rvalue.evalG, Rvalue.eval, Operand.val, ha, withSign, Bool.false_eq_true, if_false]
        rfl
      refine ⟨k + 2, fun f hf => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have := signed_exec (d := d) (b := .loc p) (i := .const 0#32) (r := r) (f := k) (x := x) (fun g hg => by
        have h := h (g + 1) (by omega)
        rw [execG] at h ⊢
        rw [hv]; exact h) f (by omega)
      unfold signed at this
      rw [hr] at this; exact this
    · exact h
  · exact h

mutual
theorem signs_sim : ∀ (s : Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (s.live 0 ex out) [s] [s.signs]
  | .cond _ a b, ex, out => .cond (signsL_sim a ex out) (signsL_sim b ex out)
  | .block b, ex, out => .block (signsL_sim b (out :: ex) out)
  | .loop b, ex, _ => .loop (loopHead_closed 0 ex b) (signsL_sim b _ _)
  | .assign l rv, ex, out => SimL.refl ex out [.assign l rv]
  | .store w p v, ex, out => SimL.refl ex out [.store w p v]
  | .call l f args, ex, out => SimL.refl ex out [.call l f args]
  | .exit d, ex, out => SimL.refl ex out [.exit d]
  | .ret o, ex, out => SimL.refl ex out [.ret o]
  | .abort, ex, out => SimL.refl ex out [.abort]
theorem signsL_sim : ∀ (ss : List Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (Stmt.liveL 0 ex out ss) ss (Stmt.signsL ss)
  | [], ex, out => SimL.refl ex out _
  | s :: r, ex, out => (SimL.cons (s' := [s.signs]) (signs_sim s ex _) (signsL_sim r ex out)).exact sign_runs
end

/-! ## A pointer that goes on in another -/

mutual
/-- `p` is the address of a load or store. -/
def Stmt.goesTo (p : Nat) : Stmt → Bool
  | .assign _ (.load _ (.loc q)) | .store _ (.loc q) _ => q == p
  | .cond _ a b => Stmt.goesToL p a || Stmt.goesToL p b
  | .block b | .loop b => Stmt.goesToL p b
  | _ => false
def Stmt.goesToL (p : Nat) : List Stmt → Bool
  | [] => false
  | s :: r => s.goesTo p || Stmt.goesToL p r
end

mutual
/-- Locals that are read other than as an address, in a step `p := p + c` or in a copy. Those of a sum `q := p + c` only with `y`. -/
def Stmt.sums (y : Bool) : Stmt → LSet
  | .assign _ (.load _ (.loc _)) | .assign _ (.use _) => 0
  | .assign _ (.elem (.loc _) i) | .assign _ (.elemH _ (.loc _) i) | .assign _ (.binary .atWord (.loc _) i) | .assign _ (.binary .atHalf (.loc _) i) => i.uses
  | .assign q (.binary .add (.loc p) (.const _)) => if p = q || !y then 0 else LSet.one p
  | .assign _ rv => rv.uses
  | .store _ (.loc _) v => v.uses
  | .store _ p v => p.uses ||| v.uses
  | .call _ _ args => _root_.Vspa.Backend.Mir.usesL args
  | .cond o a b => o.uses ||| Stmt.sumsL y a ||| Stmt.sumsL y b
  | .block b | .loop b => Stmt.sumsL y b
  | .ret o => o.uses
  | _ => 0
def Stmt.sumsL (y : Bool) : List Stmt → LSet
  | [] => 0
  | s :: r => s.sums y ||| Stmt.sumsL y r
end

mutual
/-- How often `p` is read in a sum `q := p + c` or a copy `q := p`. -/
def Stmt.addsOf (p : Nat) : Stmt → Nat
  | .assign q (.binary .add (.loc p') (.const _)) => if p' = p ∧ q ≠ p then 1 else 0
  | .assign q (.use (.loc p')) => if p' = p ∧ q ≠ p then 1 else 0
  | .cond _ a b => Stmt.addsOfL p a + Stmt.addsOfL p b
  | .block b | .loop b => Stmt.addsOfL p b
  | _ => 0
def Stmt.addsOfL (p : Nat) : List Stmt → Nat
  | [] => 0
  | s :: r => s.addsOf p + Stmt.addsOfL p r
end

mutual
/-- Locals that a call crosses. -/
def Stmt.cross (ex : List LSet) (out : LSet) : Stmt → LSet
  | .call l _ _ => out.del (LSet.one l)
  | .cond _ a b => Stmt.crossL ex out a ||| Stmt.crossL ex out b
  | .block b => Stmt.crossL (out :: ex) out b
  | .loop b => let H := loopHead fun H => Stmt.liveL 0 (H :: ex) H b; Stmt.crossL (H :: ex) H b
  | _ => 0
def Stmt.crossL (ex : List LSet) (out : LSet) : List Stmt → LSet
  | [] => 0
  | s :: r => s.cross ex (Stmt.liveL 0 ex out r) ||| Stmt.crossL ex out r
end

/-- The names for `q := p + 4` and `q := p` where `p` ends: `q` goes on in `p`, which then is only read through and stepped. `S`: those that cannot live in an `a` register
for another reason. For a sum, `p` may also be a local from `n` on. -/
def pickJoin (n : Nat) (S : LSet) (ex : List LSet) (out : LSet) : Names → List Stmt → List (Names × Names)
  | _, [] => []
  | M, s :: r =>
    let live := Stmt.liveL 0 ex out r
    let M1 := M.filter fun (l, _) => (s.live 0 ex live).has l
    let ends := fun (q p : Nat) => q ≠ p ∧ !live.has p ∧ !(Stmt.writesOf r).has p ∧ Stmt.goesToL q r
    match s with
    | .assign q (.binary .add (.loc p) (.const c)) =>
      -- a step of `q` itself: it steps on under its new name
      if q = p then (M1, M1) :: pickJoin n S ex out M1 r else
      let M2 := M1.filter (·.1 != q)
      let M2 := if c = 4#32 ∧ (n ≤ p ∨ !S.has p) ∧ ends q p then (q, p) :: M2 else M2
      (M1, M2) :: pickJoin n S ex out M2 r
    | .assign q (.use (.loc p)) =>
      let M2 := M1.filter (·.1 != q)
      let M2 := if !S.has p ∧ !S.has q ∧ ends q p then (q, p) :: M2 else M2
      (M1, M2) :: pickJoin n S ex out M2 r
    | _ => (M1, M1) :: pickJoin n S ex out M1 r

def joinName (n : Nat) (S : LSet) (ex : List LSet) (out : LSet) (ss : List Stmt) : List Stmt := (renameL ex out (pickJoin n S ex out [] ss) [] ss).getD ss

theorem joinName_sim (n : Nat) (S : LSet) (ex : List LSet) (out : LSet) (ss : List Stmt) : SimL G P ex out (Stmt.liveL 0 ex out ss) ss (joinName n S ex out ss) := by
  unfold joinName
  cases hq : renameL ex out (pickJoin n S ex out [] ss) [] ss with
  | none => exact SimL.refl ex out _
  | some ss' => exact fun f top e e' m x hA h => renameL_exec _ _ _ _ hq f top e e' m x (fun l hl => hA l hl) h

/-- Without the copies `l := l` that the new names leave. -/
def noSelf : List Stmt → List Stmt
  | [] => []
  | .assign l (.use (.loc l')) :: r => if l = l' then noSelf r else .assign l (.use (.loc l')) :: noSelf r
  | s :: r => s :: noSelf r

theorem noSelf_sim (ex : List LSet) (out : LSet) : ∀ ss : List Stmt, SimL G P ex out (Stmt.liveL 0 ex out ss) ss (noSelf ss)
  | [] => SimL.refl ex out _
  | s :: r => by
    have keep : SimL G P ex out (Stmt.liveL 0 ex out (s :: r)) (s :: r) (s :: noSelf r) := .cons (s' := [s]) (SimL.refl ex _ [s]) (noSelf_sim ex out r)
    unfold noSelf
    split
    · next h => cases h
    · next l l' r' h =>
      cases h
      split
      · next hl =>
        subst hl
        refine keep.exact fun {top e m x} hx => ?_
        obtain ⟨k, hx⟩ := hx
        have hx := hx (k + 1) (by omega)
        simp only [execG, Rvalue.evalG, Rvalue.eval, Operand.val] at hx
        rw [show setL e l (e l) = e from funext fun i => by simp only [setL]; split <;> simp_all] at hx
        exact .of hx
      · exact keep
    · next h => cases h; exact keep

/-- `joinName`, then `noSelf`. -/
def joinIn (S : LSet) (ex : List LSet) (out : LSet) (ss : List Stmt) : List Stmt := noSelf (joinName (2 ^ 32) S ex out ss)

theorem joinIn_sim (S : LSet) (ex : List LSet) (out : LSet) (ss : List Stmt) : SimL G P ex out (Stmt.liveL 0 ex out ss) ss (joinIn S ex out ss) :=
  (joinName_sim _ S ex out ss).trans (noSelf_sim ex out _)

mutual
def Stmt.joins (S : LSet) (ex : List LSet) (out : LSet) : Stmt → Stmt
  | .cond o a b => .cond o (joinIn S ex out (Stmt.joinsL S ex out a)) (joinIn S ex out (Stmt.joinsL S ex out b))
  | .block b => .block (joinIn S (out :: ex) out (Stmt.joinsL S (out :: ex) out b))
  | .loop b => let H := loopHead fun H => Stmt.liveL 0 (H :: ex) H b; .loop (joinIn S (H :: ex) H (Stmt.joinsL S (H :: ex) H b))
  | s => s
def Stmt.joinsL (S : LSet) (ex : List LSet) (out : LSet) : List Stmt → List Stmt
  | [] => []
  | s :: r => s.joins S ex (Stmt.liveL 0 ex out r) :: Stmt.joinsL S ex out r
end

/-- Copies of pointers whose original ends there. -/
def Fn.joins (f : Fn) : Fn :=
  -- a call, or a place on the stack, keeps a local out of the `a` registers, and so does a second sum or copy of `p`
  let S := Stmt.sumsL false f.body ||| Stmt.crossL [] 0 f.body ||| LSet.del (2 ^ f.params - 1) (2 ^ 6 - 1)
  let S := (List.range f.locals).foldl (fun S p => if Nat.blt 1 (Stmt.addsOfL p f.body) then S ||| LSet.one p else S) S
  f.keep { f with body := joinIn S [] 0 (Stmt.joinsL S [] 0 f.body) }

mutual
theorem joins_sim (S : LSet) : ∀ (s : Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (s.live 0 ex out) [s] [s.joins S ex out]
  | .cond _ a b, ex, out => .cond ((joinsL_sim S a ex out).trans (joinIn_sim S ex out _)) ((joinsL_sim S b ex out).trans (joinIn_sim S ex out _))
  | .block b, ex, out => .block ((joinsL_sim S b (out :: ex) out).trans (joinIn_sim S _ out _))
  | .loop b, ex, _ => .loop (loopHead_closed 0 ex b) ((joinsL_sim S b _ _).trans (joinIn_sim S _ _ _))
  | .assign l rv, ex, out => SimL.refl ex out [.assign l rv]
  | .store w p v, ex, out => SimL.refl ex out [.store w p v]
  | .call l f args, ex, out => SimL.refl ex out [.call l f args]
  | .exit d, ex, out => SimL.refl ex out [.exit d]
  | .ret o, ex, out => SimL.refl ex out [.ret o]
  | .abort, ex, out => SimL.refl ex out [.abort]
theorem joinsL_sim (S : LSet) : ∀ (ss : List Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (Stmt.liveL 0 ex out ss) ss (Stmt.joinsL S ex out ss)
  | [], ex, out => SimL.refl ex out _
  | s :: r, ex, out => .cons (joins_sim S s ex _) (joinsL_sim S r ex out)
end

/-- Words of arrays by their index. Behind `walks`, which steps addresses where it can. -/
def Program.indexes (P : Program) : Program := Program.dce 8 (List.map Fn.indexed P)

theorem indexes_carries (G : Nat → Bool) (P : Program) : Carries G P P.indexes :=
  (sim_carries (F := Fn.indexed) (fun _ => rfl) (fun _ _ f => indexedL_sim f.body [] 0) G P).trans (dce_carries 8 G _)

/-- Half-words with their sign in one op. Behind the passes that look for a plain load (`roundsBy`). -/
def Program.signs (P : Program) : Program := P.map Fn.signs

theorem signs_carries (G : Nat → Bool) (P : Program) : Carries G P P.signs :=
  sim_carries (F := Fn.signs) (fun _ => rfl) (fun _ _ f => signsL_sim f.body [] 0) G P

theorem joins_carries (G : Nat → Bool) (P : Program) : Carries G P (P.map Fn.joins) :=
  sim_carries (F := Fn.joins) (fun _ => rfl) (fun _ _ f => (joinsL_sim _ f.body [] 0).trans (joinIn_sim _ [] 0 _)) G P

/-! ## The pass -/

/-- Fields that follow each other, through one address that steps, and steps in front of loops. -/
def Program.walks (P : Program) : Program :=
  List.map Fn.zeros <| List.map Fn.early ((Program.simpWith chaining (List.map Fn.walk P)).dce 8).near

theorem walks_carries (G : Nat → Bool) (P : Program) : Carries G P P.walks :=
  (((((sim_carries (F := Fn.walk) (fun _ => rfl) (fun _ _ f => (walkL_sim f.body [] 0).trans (oneName_sim [] 0 _)) G P).trans
    (simpWith_carries chaining_ok G _)).trans (dce_carries 8 G _)).trans (near_carries G _)).trans
    (sim_carries (F := Fn.early) (fun _ => rfl) (fun _ _ f => earlyL_sim f.body [] 0) G _)).trans
    (sim_carries (F := Fn.zeros) (fun _ => rfl) (fun _ _ f => by
      split
      · exact SimL.refl [] 0 _
      · exact zerosL_sim _ f.body [] 0) G _)

end Vspa.Backend.Mir
