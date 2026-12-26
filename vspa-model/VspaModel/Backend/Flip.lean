/-
A negated test (docs/BACKEND.md). `!c` is `c xor 1` in MIR, so `if !(x == 0)` compares, makes a word of the result, negates it and compares again.
Here the sides of the `cond` change places instead, and the test of `x` is the only one. The local keeps the value it had, as a constant on each side; where
nobody reads it `Program.dce` drops that.
-/
import VspaModel.Backend.Names

namespace Vspa.Backend.Mir
open Vspa.Backend

def flipHead : List Stmt → List Stmt
  | .assign l (.binary op x y) :: .assign l' (.binary .xor (.loc q) (.const c)) :: .cond (.loc t) a b :: r =>
    if isTest op && Nat.beq l' l && Nat.beq q l && Nat.beq t l && c == 1#32 then
      .assign l (.binary op x y) :: .cond (.loc l) (.assign l (.use (.const 0#32)) :: b) (.assign l (.use (.const 1#32)) :: a) :: r
    else .assign l (.binary op x y) :: .assign l' (.binary .xor (.loc q) (.const c)) :: .cond (.loc t) a b :: r
  | ss => ss

mutual
def Stmt.flip : Stmt → Stmt
  | .cond o a b => .cond o (Stmt.flipL a) (Stmt.flipL b)
  | .block b => .block (Stmt.flipL b)
  | .loop b => .loop (Stmt.flipL b)
  | s => s
def Stmt.flipL : List Stmt → List Stmt
  | [] => []
  | s :: r => flipHead (s.flip :: Stmt.flipL r)
end

def Fn.flip (f : Fn) : Fn := f.keep { f with body := Stmt.flipL f.body }

variable {G : Nat → Bool} {P : Program}

theorem test_bit {op : Binary} (h : isTest op = true) (x y : Word) : apply op x y = 0#32 ∨ apply op x y = 1#32 := by
  cases op <;> simp only [isTest, Bool.false_eq_true] at h <;> simp only [apply, bit] <;> split <;> simp

theorem flipHead_runs {top : Nat} {ss : List Stmt} {e m r} (h : Runs G P top ss e m r) : Runs G P top (flipHead ss) e m r := by
  unfold flipHead
  split
  rotate_left
  · exact h
  rename_i l op x y l' q c t a b rest
  split
  rotate_left
  · exact h
  rename_i hc
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hop, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hc
  obtain ⟨f0, h⟩ := h
  have h := h (f0 + 3) (by omega)
  refine .of (f := f0 + 4) ?_
  cases hv : (Rvalue.binary op x y).evalG G e m top with
  | none => simp only [execG, hv] at h; cases h
  | some v =>
  have hb : v = 0#32 ∨ v = 1#32 := by
    simp only [Rvalue.evalG, Rvalue.eval] at hv
    split at hv
    · simp only [Option.some.injEq] at hv; subst hv; exact test_bit hop _ _
    · cases hv
  simp only [execG, hv] at h ⊢
  simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, Operand.val] at h ⊢
  have more : ∀ k {ss e m r}, execG G P f0 top ss e m = some r → execG G P (f0 + k) top ss e m = some r := fun k => execG_add k _ _ _ _ _ _
  have fin : ∀ {ss : List Stmt} {e1 : Nat → Word}, (match execG G P f0 top ss e1 m with
      | some (.done, e', m') => execG G P f0 top rest e' m'
      | r => r) = some r → (match execG G P (f0 + 1) top ss e1 m with
      | some (.done, e', m') => execG G P (f0 + 2) top rest e' m'
      | r => r) = some r := by
    intro ss e1 h
    cases hs : execG G P f0 top ss e1 m with
    | none => rw [hs] at h; cases h
    | some y =>
      rw [hs] at h; rw [more 1 hs]
      obtain ⟨r1, e2, m2⟩ := y
      cases r1 with
      | done => exact more 2 h
      | _ => exact h
  rcases hb with rfl | rfl
  · have h1 : (0#32 ^^^ 1#32 : Word) = 1#32 := by decide
    have h2 : (1#32 : Word) ≠ 0#32 := by decide
    simp only [setL, if_true, apply, h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, if_false] at h ⊢
    exact fin h
  · have h1 : (1#32 ^^^ 1#32 : Word) = 0#32 := by decide
    have h2 : (1#32 : Word) ≠ 0#32 := by decide
    simp only [setL, if_true, apply, h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, if_false] at h ⊢
    exact fin h

theorem SimL.exact {ex : List LSet} {out L : LSet} {ss s1 s2 : List Stmt} (h : SimL G P ex out L ss s1)
    (hx : ∀ {top e m r}, Runs G P top s1 e m r → Runs G P top s2 e m r) : SimL G P ex out L ss s2 := by
  intro f top e e' m r hA hr
  obtain ⟨e1, h1, h2⟩ := h f top e e' m r hA hr
  exact ⟨e1, hx h1, h2⟩

mutual
theorem flip_sim : ∀ (s : Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (s.live 0 ex out) [s] [s.flip]
  | .cond _ a b, ex, out => .cond (flipL_sim a ex out) (flipL_sim b ex out)
  | .block b, ex, out => .block (flipL_sim b (out :: ex) out)
  | .loop b, ex, _ => .loop (loopHead_closed 0 ex b) (flipL_sim b _ _)
  | .assign l rv, ex, out => SimL.refl ex out [.assign l rv]
  | .store w p v, ex, out => SimL.refl ex out [.store w p v]
  | .call l f args, ex, out => SimL.refl ex out [.call l f args]
  | .exit d, ex, out => SimL.refl ex out [.exit d]
  | .ret o, ex, out => SimL.refl ex out [.ret o]
  | .abort, ex, out => SimL.refl ex out [.abort]
theorem flipL_sim : ∀ (ss : List Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (Stmt.liveL 0 ex out ss) ss (Stmt.flipL ss)
  | [], ex, out => SimL.refl ex out _
  | s :: r, ex, out => by
    unfold Stmt.flipL
    exact (SimL.cons (flip_sim s ex _) (flipL_sim r ex out)).exact flipHead_runs
end

theorem flip_carries (G : Nat → Bool) (P : Program) : Carries G P (P.map Fn.flip) where
  params name := params_map (F := Fn.flip) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keep_params _ _) P name
  run f top l name args e m r _ h := by
    obtain ⟨f0, x⟩ := prog_pass (F := Fn.flip) (K := fun _ => True) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keeps_keep _ _)
      (fun _ _ _ _ => trivial) false (by simp) (fun g G top e m x _ _ hx => Fn.keep_cases
        (C := fun g => ∃ e1, Runs G (P.map Fn.flip) top g.body e m (x.1, e1, x.2.2)) ⟨x.2.1, hx⟩ fun _ => by
          obtain ⟨k, hx⟩ := hx
          obtain ⟨e1, h1, -⟩ := flipL_sim (G := G) g.body [] 0 k top e e m x (fun _ _ => rfl) (hx k (Nat.le_refl _))
          exact ⟨e1, h1⟩) f G top _ e m r trivial (by simp) h
    exact ⟨f0, x f0 (Nat.le_refl _)⟩

/-- Tests without a negation behind them. -/
def Program.flips (P : Program) : Program := Program.dce 16 (P.map Fn.flip)

theorem flips_carries (G : Nat → Bool) (P : Program) : Carries G P P.flips := (flip_carries G P).trans (dce_carries 16 G _)

end Vspa.Backend.Mir
