/-
The start of a loop's counter, right in front of the loop (docs/BACKEND.md). `for i in 0..32` arrives as `i := 0`, a block, some values that the
loop needs, and the loop. Here `i := 0` goes down to the loop, so that the code of the loop can use that it starts at 0 (`Stmt.codeHL`).
Nothing else changes: the statements in between neither read nor write `i`.
-/
import VspaModel.Backend.Ifs
import VspaModel.Backend.Flip
import VspaModel.Backend.Walk

namespace Vspa.Backend.Mir
open Vspa.Backend

/-- The loop's test reads `i`. -/
def testsFirst (i : Nat) : List Stmt → Bool
  | .assign _ (.binary _ (.loc j) _) :: _ => j == i
  | _ => false

/-- `i := k` in front of `ss`, moved down to the loop that counts with it, into blocks as well; `none` if there is none, or something in the way. -/
def toLoop (i : Nat) (k : Word) : Nat → List Stmt → Option (List Stmt)
  | 0, _ => none
  | _ + 1, .loop b :: r => if testsFirst i b then some (.assign i (.use (.const k)) :: .loop b :: r) else none
  | n + 1, .block b :: r => (toLoop i k n b).map fun b' => .block b' :: r
  | n + 1, .assign l rv :: r => if l != i && !rv.uses.has i then (toLoop i k n r).map (.assign l rv :: ·) else none
  | _ + 1, _ => none

def enterHead : List Stmt → List Stmt
  | .assign i (.use (.const k)) :: r => (toLoop i k 32 r).getD (.assign i (.use (.const k)) :: r)
  | ss => ss

mutual
def Stmt.enter : Stmt → Stmt
  | .cond o a b => .cond o (Stmt.enterL a) (Stmt.enterL b)
  | .block b => .block (Stmt.enterL b)
  | .loop b => .loop (Stmt.enterL b)
  | s => s
def Stmt.enterL : List Stmt → List Stmt
  | [] => []
  | s :: r => enterHead (s.enter :: Stmt.enterL r)
end

def Fn.enter (f : Fn) : Fn := f.keep { f with body := Stmt.enterL f.body }

variable {G : Nat → Bool} {P : Program}

theorem toLoop_ok {top i : Nat} {k : Word} : ∀ {n : Nat} {ss out : List Stmt} {e : Nat → Word} {m : Nat → Half} {x : Res × (Nat → Word) × (Nat → Half)},
    toLoop i k n ss = some out → Runs G P top (.assign i (.use (.const k)) :: ss) e m x → Runs G P top out e m x := by
  intro n
  induction n with
  | zero => intro ss out e m x h; cases h
  | succ n ih =>
    intro ss out e m x h hx
    unfold toLoop at h
    split at h
    · cases ‹_ = 0›
    · split at h
      · cases h; exact hx
      · cases h
    · rename_i n' b r hn
      cases hn
      obtain ⟨b', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [runs_assign rfl] at hx
      obtain ⟨f0, hx⟩ := hx
      have hx := hx (f0 + 1) (by omega)
      simp only [execG] at hx
      cases hb : execG G P f0 top b (setL e i (Rvalue.valT e (.use (.const k)))) m with
      | none => rw [hb] at hx; cases hx
      | some y =>
        obtain ⟨f1, h2⟩ := ih h1 ((runs_assign rfl).mpr (.of hb))
        rw [hb] at hx
        refine .of (f := f0 + f1 + 1) ?_
        simp only [execG]
        rw [h2 (f0 + f1) (by omega)]
        obtain ⟨r1, e1, m1⟩ := y
        rcases r1 with _ | d | v | _
        · exact execG_add f1 _ _ _ _ _ _ hx
        · cases d with
          | zero => exact execG_add f1 _ _ _ _ _ _ hx
          | succ d => exact hx
        · exact hx
        · exact hx
    · rename_i n' l rv r hn
      cases hn
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hc
        obtain ⟨h2, h3⟩ := hc
        obtain ⟨out', h4, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [runs_assign rfl] at hx
        obtain ⟨f0, hx⟩ := hx
        have hx := hx (f0 + 1) (by omega)
        simp only [execG, Rvalue.evalG_set h3] at hx
        cases hv : rv.evalG G e m top with
        | none => rw [hv] at hx; cases hx
        | some v =>
          rw [hv] at hx
          dsimp only at hx
          rw [setL_two (Ne.symm h2)] at hx
          exact .asg hv (ih h4 ((runs_assign rfl).mpr (.of hx)))
      · cases h
    · cases h

theorem enterHead_runs {top : Nat} {ss : List Stmt} {e m r} (h : Runs G P top ss e m r) : Runs G P top (enterHead ss) e m r := by
  unfold enterHead
  split
  · rename_i i k r'
    cases ht : toLoop i k 32 r' with
    | none => exact h
    | some out => exact toLoop_ok ht h
  · exact h

mutual
theorem enter_sim : ∀ (s : Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (s.live 0 ex out) [s] [s.enter]
  | .cond _ a b, ex, out => .cond (enterL_sim a ex out) (enterL_sim b ex out)
  | .block b, ex, out => .block (enterL_sim b (out :: ex) out)
  | .loop b, ex, _ => .loop (loopHead_closed 0 ex b) (enterL_sim b _ _)
  | .assign l rv, ex, out => SimL.refl ex out [.assign l rv]
  | .store w p v, ex, out => SimL.refl ex out [.store w p v]
  | .call l f args, ex, out => SimL.refl ex out [.call l f args]
  | .exit d, ex, out => SimL.refl ex out [.exit d]
  | .ret o, ex, out => SimL.refl ex out [.ret o]
  | .abort, ex, out => SimL.refl ex out [.abort]
theorem enterL_sim : ∀ (ss : List Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (Stmt.liveL 0 ex out ss) ss (Stmt.enterL ss)
  | [], ex, out => SimL.refl ex out _
  | s :: r, ex, out => by
    unfold Stmt.enterL
    exact (SimL.cons (enter_sim s ex _) (enterL_sim r ex out)).exact enterHead_runs
end

/-- Counters that start right in front of their loops. -/
def Program.starts (P : Program) : Program := P.map Fn.enter

/-- And without the values that nobody reads (`spares`): they would stand between a start and its loop. Copies of pointers go last (`Fn.joins`): with one name for both, `roundsBy` would step what it also
adds to. -/
def Program.enters (P : Program) : Program := Program.starts ((P.dce 0).map Fn.joins)

theorem starts_carries (G : Nat → Bool) (P : Program) : Carries G P P.starts where
  params name := params_map (F := Fn.enter) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keep_params _ _) P name
  run f top l name args e m r _ h := by
    obtain ⟨f0, x⟩ := prog_pass (F := Fn.enter) (K := fun _ => True) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keeps_keep _ _)
      (fun _ _ _ _ => trivial) false (by simp) (fun g G top e m x _ _ hx => Fn.keep_cases
        (C := fun g => ∃ e1, Runs G (P.map Fn.enter) top g.body e m (x.1, e1, x.2.2)) ⟨x.2.1, hx⟩ fun _ => by
          obtain ⟨k, hx⟩ := hx
          obtain ⟨e1, h1, -⟩ := enterL_sim (G := G) g.body [] 0 k top e e m x (fun _ _ => rfl) (hx k (Nat.le_refl _))
          exact ⟨e1, h1⟩) f G top _ e m r trivial (by simp) h
    exact ⟨f0, x f0 (Nat.le_refl _)⟩

theorem enters_carries (G : Nat → Bool) (P : Program) : Carries G P P.enters := ((dce_carries 0 G P).trans (joins_carries G _)).trans (starts_carries G _)

end Vspa.Backend.Mir
