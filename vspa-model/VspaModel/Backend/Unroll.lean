/-
Unrolling (docs/BACKEND.md), a MIR → MIR pass after `Program.simp`. The loops of `FromRattle` test their counter before every
round, `c := i < n`, and leave the `block` around them if it fails. Two forms:

* **peeled**: a loop of a few rounds from a constant to a constant becomes its rounds one behind the other, each in its `block`, and the
  loop behind them. The simplifier then knows the counter in every round, decides its tests, and drops the loop.
* **copied**: in a longer loop `k` rounds stand behind one test, if `k` divides the counter at the entry and the bound: between two
  multiples of `k` no test can fail.

The counter keeps its values: what a round reads of it is what it read before. The proof needs no bound on the size; `limit` keeps the code
small.
-/
import VspaModel.Backend.Simp
import VspaModel.Backend.Dead

namespace Vspa.Backend.Mir
open Vspa.Backend

/-! ## The new loops -/

/-- `k` rounds of `D` behind each other. -/
def reps : Nat → List Stmt → List Stmt
  | 0, _ => []
  | k + 1, D => D ++ reps k D

/-- A loop's test: `c := i < n`, and where the rounds are, if it fails the loop ends. -/
structure LoopTest where
  c : Nat
  i : Nat
  n : Operand
  a : List Stmt
  rest : List Stmt

def LoopTest.round (H : LoopTest) : List Stmt := H.a ++ H.rest
def LoopTest.body (H : LoopTest) : List Stmt := .assign H.c (.binary .isBelow (.loc H.i) H.n) :: .cond (.loc H.c) H.a [.exit 1] :: H.rest

def loopTest? : List Stmt → Option LoopTest
  | .assign c (.binary .isBelow (.loc i) n) :: .cond (.loc c') a [.exit 1] :: rest => if c' = c then some ⟨c, i, n, a, rest⟩ else none
  | _ => none

/-- One step `i := i + 1`, not inside a statement, and no other write of `i`; `W` holds what must stay besides. -/
def oneStep (i : Nat) (W : LSet) : List Stmt → Bool
  | [] => false
  | .assign l rv :: r => if l = i ∧ rv = .binary .add (.loc i) (.const 1#32) then LSet.disj (Stmt.writesL r) (LSet.one i ||| W)
      else !Nat.beq l i && LSet.disj (LSet.one l) W && oneStep i W r
  | s :: r => LSet.disj s.writes (LSet.one i ||| W) && oneStep i W r

/-- `k` rounds may stand behind one test. -/
def LoopTest.copies (H : LoopTest) (k : Nat) : Bool :=
  oneStep H.i (LSet.one H.c ||| H.n.uses) H.round && !Stmt.exitsL 0 H.round && !Nat.beq H.c H.i && !H.n.uses.has H.c

/-- `o` is known to be a multiple of `k`, a divisor of `2^32`. -/
def SFacts.multOf (F : SFacts) (k : Nat) (o : Operand) : Bool := match F.sub o with
  | .const v => Nat.beq (v.toNat % k) 0
  | .loc l => F.any fun
    | (l', .is (.binary .multiply _ (.const c))) => Nat.beq l' l && Nat.beq (c.toNat % k) 0
    | _ => false

def LoopTest.copied (H : LoopTest) (k : Nat) : List Stmt :=
  [.loop [.assign H.c (.binary .isBelow (.loc H.i) H.n), .cond (.loc H.c) (reps k H.round) [.exit 1]]]

mutual
/-- The statements of a list that make code. -/
def Stmt.size : Stmt → Nat
  | .cond _ a b => 1 + Stmt.sizeL a + Stmt.sizeL b
  | .block b | .loop b => 1 + Stmt.sizeL b
  | _ => 1
def Stmt.sizeL : List Stmt → Nat
  | [] => 0
  | s :: r => s.size + Stmt.sizeL r
end

/-- Straight code, with a store in it: rounds of such a loop cannot overlap, as nobody knows whether the next one loads what this one stores, and
a hardware loop (HomeLoop.lean) does better. -/
def storesFlat (ss : List Stmt) : Bool :=
  let low : Stmt → Bool := fun | .assign .. | .store .. | .abort => true | _ => false
  ss.all (fun | .cond _ a b => a.all low && b.all low | s => low s) && ss.any fun | .store .. => true | _ => false

/-- Straight code without a load or a store, whose branches only choose a value: its rounds have nothing to wait for, so copies gain only the test
between them, which a hardware loop does not have either. -/
def valuesFlat (ss : List Stmt) : Bool :=
  let pick : List Stmt → Bool := fun | [] | [.assign _ (.use _)] => true | _ => false
  ss.all fun | .assign _ (.load ..) | .assign _ (.elem ..) | .assign _ (.elemH ..) => false | .assign .. => true | .cond _ a b => pick a && pick b | _ => false

/-- Straight code: no loops, blocks or calls. -/
def Stmt.flat : Stmt → Bool
  | .assign .. | .store .. | .ret _ | .exit _ | .abort => true
  | .cond _ a b => a.all (fun | .assign .. | .store .. | .abort => true | _ => false) && b.all (fun | .assign .. | .store .. | .abort => true | _ => false)
  | _ => false

/-- Straight code with more than one load and no store: its loads can stand before the work on what they load. -/
def overlaps (ss : List Stmt) : Bool :=
  let loads : Stmt → Nat := fun | .assign _ (.load ..) | .assign _ (.elem ..) | .assign _ (.elemH ..) => 1 | _ => 0
  ss.all (fun s => s.flat && match s with | .store .. => false | .cond _ a b => (a ++ b).all (fun | .store .. => false | _ => true) | _ => true) &&
    2 ≤ (ss.map loads).sum

mutual
def Stmt.wide : Stmt → Bool
  | .cond _ a b => Stmt.wideL a || Stmt.wideL b
  | .block b | .loop b => Stmt.wideL b
  | _ => false
/-- Whether there is such code. -/
def Stmt.wideL : List Stmt → Bool
  | [] => false
  | s :: r => overlaps (s :: r) || s.wide || Stmt.wideL r
end

/-- The most rounds that are peeled, the numbers of copies to try, and the most statements a loop may become. -/
structure Limits where
  peel : Nat := 8
  copies : List Nat := [8, 4, 2]
  size : Nat := 256
  /-- Copy loops of straight code with a store, too. -/
  stores : Bool := false

/-- For small code: only loops of at most one round. -/
def Limits.small : Limits := { peel := 1, copies := [] }

def SFacts.unroll (L : Limits) (F : SFacts) (b : List Stmt) : List Stmt := match loopTest? b with
  | none => [.loop b]
  | some H =>
    let size := Stmt.sizeL b
    let rounds : Option Nat := match F.sub (.loc H.i), F.sub H.n with
      | .const a, .const n => some (n.toNat - a.toNat)
      | _, _ => none
    match rounds.filter fun r => Nat.ble r L.peel && Nat.ble (r * size) L.size with
    | some r => List.replicate (r + 1) (.block b) ++ [.loop b]
    | none => match L.copies.find? fun k => (L.stores || !(storesFlat H.round || valuesFlat H.round)) && Nat.ble 2 k && Nat.beq (2 ^ 32 % k) 0 && Nat.ble (k * size) L.size &&
        F.multOf k (.loc H.i) && F.multOf k H.n && H.copies k with
      | some k => H.copied k
      | none => [.loop b]

/-! ## Peeled -/

variable {G : Nat → Bool} {P : Program} {top : Nat}

theorem peel_runs {b : List Stmt} : ∀ n {e m r}, Runs G P top [.loop b] e m r → Runs G P top (List.replicate n (.block b) ++ [.loop b]) e m r := by
  intro n
  induction n with
  | zero => intro e m r h; exact h
  | succ n ih =>
    intro e m r ⟨f0, h⟩
    have h1 := h (f0 + 1) (by omega)
    simp only [execG] at h1
    cases hc : execG G P f0 top b e m with
    | none => rw [hc] at h1; simp at h1
    | some y =>
    rw [hc] at h1
    obtain ⟨r1, e1, m1⟩ := y
    have next : execG G P f0 top [.loop b] e1 m1 = some r → Runs G P top (List.replicate n (.block b) ++ [.loop b]) e1 m1 r :=
      fun h => ih (.of h)
    have bl := fun f => execG_add f _ _ _ _ _ _ hc
    rw [List.replicate_succ, List.cons_append]
    cases r1 with
    | done =>
      obtain ⟨f1, h2⟩ := next h1
      refine .of (f := f0 + f1 + 1) ?_
      simp only [execG, bl f1]
      exact h2 _ (by omega)
    | exit d => cases d with
      | zero =>
        obtain ⟨f1, h2⟩ := next h1
        refine .of (f := f0 + f1 + 1) ?_
        simp only [execG, bl f1]
        exact h2 _ (by omega)
      | succ d => simp only [Option.some.injEq] at h1; subst h1
                  exact .of (f := f0 + 1) (by simp only [execG, hc])
    | _ => simp only [Option.some.injEq] at h1; subst h1
           exact .of (f := f0 + 1) (by simp only [execG, hc])

/-! ## Copied -/

theorem loopTest_spec {b : List Stmt} {H : LoopTest} (h : loopTest? b = some H) : b = H.body := by
  unfold loopTest? at h
  split at h
  · split at h
    · rename_i hc; subst hc; simp only [Option.some.injEq] at h; subst h; rfl
    · cases h
  · cases h

/-- What a whole round does with the counter and what must stay. -/
theorem oneStep_spec {i : Nat} {W : LSet} (hW : W.has i = false) : ∀ (D : List Stmt), oneStep i W D = true →
    ∀ {f e m e1 m1}, execG G P f top D e m = some (.done, e1, m1) → e1 i = e i + 1#32 ∧ ∀ j, W.has j = true → e1 j = e j := by
  intro D
  induction D with
  | nil => intro h; simp [oneStep] at h
  | cons s r ih =>
  intro h f e m e1 m1 hr
  rcases execG_cons hr with ⟨e2, m2, h1, f', -, h2⟩ | ⟨-, h2⟩
  rotate_left
  · exact absurd rfl h2
  have other : LSet.disj s.writes (LSet.one i ||| W) = true → oneStep i W r = true →
      e1 i = e i + 1#32 ∧ ∀ j, W.has j = true → e1 j = e j := by
    intro hs hr'
    have hk := execG_kept G P _ _ _ _ _ _ _ _ h1
    have hn : ∀ j, (LSet.one i ||| W).has j = true → e2 j = e j := fun j hj => hk j (by
      cases hw : LSet.has (Stmt.writesL [s]) j with
      | false => rfl
      | true =>
        have hw' : s.writes.has j = true := by
          have h0 : Stmt.writesL [s] = s.writes := by simp only [Stmt.writesL]; exact Nat.or_zero _
          rwa [h0] at hw
        rw [LSet.disj_spec hs hw'] at hj; cases hj)
    obtain ⟨x1, x2⟩ := ih hr' h2
    exact ⟨by rw [x1, hn i (by simp [LSet.has_or, LSet.has_one])], fun j hj => by
      rw [x2 j hj, hn j (by simp [LSet.has_or, hj])]⟩
  unfold oneStep at h
  split at h
  · rename_i heq; cases heq
  · rename_i l rv r' heq
    cases heq
    split at h
    · rename_i hl
      obtain ⟨rfl, rfl⟩ := hl
      have hk := execG_kept G P _ _ _ _ _ _ _ _ h2
      have hn : ∀ j, (LSet.one l ||| W).has j = true → e1 j = e2 j := fun j hj => hk j (by
        cases hw : LSet.has (Stmt.writesL r) j with
        | false => rfl
        | true => rw [LSet.disj_spec h hw] at hj; cases hj)
      have h2' : e2 = setL e l (e l + 1#32) := by
        cases f with
        | zero => simp [execG] at h1
        | succ f =>
          simp only [execG, Rvalue.evalG, Rvalue.eval, canApplyB, if_true, apply, Operand.val] at h1
          cases f with
          | zero => simp [execG] at h1
          | succ f => simp only [execG, Option.some.injEq, Prod.mk.injEq] at h1; exact h1.2.1.symm
      refine ⟨by rw [hn l (by simp [LSet.has_or, LSet.has_one]), h2']; simp [setL], fun j hj => ?_⟩
      rw [hn j (by simp [LSet.has_or, hj]), h2']
      have : j ≠ l := by rintro rfl; rw [hW] at hj; cases hj
      simp [setL, this]
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨h3, h4⟩, h5⟩ := h
      refine other ?_ h5
      have : LSet.disj (LSet.one l) (LSet.one i ||| W) = true := by
        unfold LSet.disj at h4 ⊢
        rw [Nat.and_or_distrib_left, Nat.eq_of_beq_eq_true h4, Nat.or_zero]
        have hne : l ≠ i := fun h => by rw [h, Nat.beq_refl] at h3; cases h3
        refine Nat.beq_eq.mpr (Nat.eq_of_testBit_eq fun j => ?_)
        simp only [LSet.one, Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hj : l = j
        · subst hj; simp [Ne.symm hne]
        · simp [hj]
      exact this
  · rename_i heq
    cases heq
    simp only [Bool.and_eq_true] at h
    exact other h.1 h.2

theorem locVal (e : Nat → Word) (i : Nat) : (Operand.loc i).val e = e i := rfl

/-- One round of the loop as it was. -/
theorem body_run {H : LoopTest} {f : Nat} {e m r} (h : execG G P f top H.body e m = some r) :
    ((e H.i).ult (H.n.val e) = false ∧ r = (.exit 1, setL e H.c 0#32, m)) ∨
    ((e H.i).ult (H.n.val e) = true ∧ Runs G P top H.round (setL e H.c 1#32) m r) := by
  cases f with
  | zero => simp [execG] at h
  | succ f =>
  simp only [LoopTest.body, execG, Rvalue.evalG, Rvalue.eval, canApplyB, if_true, apply, locVal] at h
  cases f with
  | zero => simp [execG] at h
  | succ f =>
  cases hb : (e H.i).ult (H.n.val e) with
  | false =>
    refine .inl ⟨rfl, ?_⟩
    rw [hb] at h
    simp only [execG, locVal, setL, bit, if_true, ne_eq, not_true_eq_false, if_false, Bool.false_eq_true] at h
    cases f with
    | zero => simp [execG] at h
    | succ f => simp only [execG, Option.some.injEq] at h; exact h.symm
  | true =>
    refine .inr ⟨rfl, ?_⟩
    rw [hb] at h
    simp only [execG, locVal, bit, if_true] at h
    rw [if_pos (show setL e H.c 1#32 H.c ≠ 0#32 by simp [setL])] at h
    cases hc : execG G P f top H.a (setL e H.c 1#32) m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    obtain ⟨r1, e1, m1⟩ := y
    cases r1 with
    | done => exact (Runs.of hc).append (.of h)
    | _ => simp only [Option.some.injEq] at h; subst h; exact (Runs.of hc).early (by simp)

/-- How the loop goes on after a round that ended as `y`. -/
def Goes (G : Nat → Bool) (P : Program) (top : Nat) (L : List Stmt) (y r : Res × (Nat → Word) × (Nat → Half)) : Prop := match y.1 with
  | .done => Runs G P top L y.2.1 y.2.2 r
  | .exit 0 => False
  | .exit (d + 1) => r = (.exit d, y.2)
  | _ => r = y

/-- One round of the new loop. -/
theorem copied_go {H : LoopTest} {k f1 : Nat} {e m z r} (hb : (e H.i).ult (H.n.val e) = true)
    (z1 : ∀ f, f1 ≤ f → execG G P f top (reps k H.round) (setL e H.c 1#32) m = some z)
    (z2 : Goes G P top (H.copied k) z r) : Runs G P top (H.copied k) e m r := by
  have test : ∀ f, f1 ≤ f → execG G P (f + 3) top [.assign H.c (.binary .isBelow (.loc H.i) H.n), .cond (.loc H.c) (reps k H.round) [.exit 1]] e m =
      some z := by
    intro f hf
    have hx : execG G P (f + 1) top (if (Operand.loc H.c).val (setL e H.c 1#32) ≠ 0#32 then reps k H.round else [.exit 1]) (setL e H.c 1#32) m = some z := by
      rw [if_pos (by simp [setL, locVal])]; exact z1 _ (by omega)
    rw [execG]
    simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, apply, locVal, hb, bit]
    rw [execG, hx]
    obtain ⟨r1, e1, m1⟩ := z
    cases r1 <;> simp only [execG]
  obtain ⟨r1, e1, m1⟩ := z
  cases r1 with
  | done =>
    obtain ⟨f2, z2⟩ := z2
    refine .of (f := f1 + f2 + 4) ?_
    rw [LoopTest.copied, execG, test _ (by omega)]
    exact z2 _ (by omega)
  | exit d => cases d with
    | zero => exact z2.elim
    | succ d =>
      refine .of (f := f1 + 4) ?_
      rw [LoopTest.copied, execG, test _ (Nat.le_refl _)]
      simp only [Goes] at z2; rw [z2]
  | _ =>
    refine .of (f := f1 + 4) ?_
    rw [LoopTest.copied, execG, test _ (Nat.le_refl _)]
    simp only [Goes] at z2; rw [z2]

theorem copied_runs {H : LoopTest} {k : Nat} (hk : 2 ≤ k) (h : H.copies k = true) : ∀ f j e m r, j < k →
    (∃ q n, (e H.i).toNat + j = k * q ∧ (H.n.val e).toNat = k * n ∧ (0 < j → q ≤ n ∧ e H.c = 1#32)) →
    execG G P f top [.loop H.body] e m = some r →
    ∃ y, Runs G P top (reps j H.round) e m y ∧ Goes G P top (H.copied k) y r := by
  simp only [LoopTest.copies, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hci : H.c ≠ H.i := fun h => by rw [h, Nat.beq_refl] at h3; cases h3
  -- a constant bound or a local that is not the counter
  intro f
  induction f with
  | zero => intro j e m r _ _ h; simp [execG] at h
  | succ f ih =>
  intro j e m r hj ⟨q, n, hq, hn, hm⟩ h
  simp only [execG] at h
  cases hc : execG G P f top H.body e m with
  | none => rw [hc] at h; simp at h
  | some y =>
  rw [hc] at h
  have hlt := (e H.i).isLt
  by_cases hin : H.n.uses.has H.i = true
  · -- the counter is its own bound: the test fails at once
    have hne : (e H.i).ult (H.n.val e) = false := by
      cases ho : H.n with
      | const v => rw [ho] at hin; simp [Operand.uses, LSet.has] at hin
      | loc l =>
        rw [ho] at hin
        simp only [Operand.uses, LSet.has_one, decide_eq_true_eq] at hin
        subst hin; simp [Operand.val, BitVec.ult]
    rcases body_run hc with ⟨-, hy⟩ | ⟨hy, -⟩
    rotate_left
    · rw [hne] at hy; cases hy
    subst hy
    simp only [Option.some.injEq] at h; subst h
    have hj0 : j = 0 := by
      cases ho : H.n with
      | const v => rw [ho] at hin; simp [Operand.uses, LSet.has] at hin
      | loc l =>
        rw [ho] at hin hn
        simp only [Operand.uses, LSet.has_one, decide_eq_true_eq] at hin
        subst hin
        simp only [Operand.val] at hn
        rw [hn] at hq
        have : k ∣ j := (Nat.dvd_add_right (Nat.dvd_mul_right k n)).mp ⟨q, hq⟩
        exact Nat.eq_zero_of_dvd_of_lt this hj
    subst hj0
    refine ⟨(.done, e, m), .of (f := 1) (by simp only [reps, execG]), .of (f := 5) ?_⟩
    simp only [LoopTest.copied, execG, Rvalue.evalG, Rvalue.eval, canApplyB, if_true, apply, locVal, hne, bit, setL,
      ne_eq, not_true_eq_false, if_false, Bool.false_eq_true]
  have hin : H.n.uses.has H.i = false := by simpa using hin
  have hW : LSet.has (LSet.one H.c ||| H.n.uses) H.i = false := by
    rw [LSet.has_or, LSet.has_one, hin]; simp [hci]
  have hset : ∀ v, H.n.val (setL e H.c v) = H.n.val e := fun v => Operand.val_on fun i hi => by
    have : i ≠ H.c := by rintro rfl; rw [h4] at hi; cases hi
    simp [setL, this]
  -- a round, and the loop behind it
  have goes : ∀ y', Runs G P top H.round (setL e H.c 1#32) m y' → y' = y → (e H.i).toNat + 1 ≤ (H.n.val e).toNat →
      ∀ j', j' < k → (∃ q', (e H.i).toNat + 1 + j' = k * q' ∧ (0 < j' → q' ≤ n)) →
      ∃ z, Runs G P top (reps (j' + 1) H.round) (setL e H.c 1#32) m z ∧ Goes G P top (H.copied k) z r := by
    intro y' hy' he hle j' hj' ⟨q', hq', hm'⟩
    subst he
    obtain ⟨r1, e1, m1⟩ := y'
    cases r1 with
    | done =>
      obtain ⟨f1, hy1⟩ := id hy'
      obtain ⟨x1, x2⟩ := oneStep_spec hW _ h1 (hy1 f1 (Nat.le_refl _))
      have hi : (e1 H.i).toNat = (e H.i).toNat + 1 := by
        have hb := (H.n.val e).isLt
        rw [x1]; simp only [setL, if_neg (Ne.symm hci), BitVec.toNat_add]
        have : (1#32).toNat = 1 := rfl
        omega
      have hn1 : H.n.val e1 = H.n.val e := by
        rw [← hset 1#32]
        exact Operand.val_on fun i hi => x2 i (by rw [LSet.has_or, hi, Bool.or_true])
      obtain ⟨z, z1, z2⟩ := ih j' e1 m1 r hj' ⟨q', n, by rw [hi]; exact hq', by rw [hn1]; exact hn, fun h0 => ⟨hm' h0, by
        rw [x2 H.c (by simp [LSet.has_or, LSet.has_one])]; simp [setL]⟩⟩ h
      exact ⟨z, hy'.append z1, z2⟩
    | exit d => cases d with
      | zero =>
        obtain ⟨f1, hy1⟩ := id hy'
        exact absurd rfl (lower_exec G P f1 0 top _ _ m _ h2 (hy1 f1 (Nat.le_refl _))).2
      | succ d => simp only [Option.some.injEq] at h; subst h; exact ⟨_, hy'.early (by simp), rfl⟩
    | _ => simp only [Option.some.injEq] at h; subst h; exact ⟨_, hy'.early (by simp), rfl⟩
  cases j with
  | zero =>
    refine ⟨(.done, e, m), .of (f := 1) (by simp only [reps, execG]), ?_⟩
    show Runs G P top (H.copied k) e m r
    rcases body_run hc with ⟨hb, hy⟩ | ⟨hb, hy⟩
    · subst hy
      simp only [Option.some.injEq] at h; subst h
      refine .of (f := 5) ?_
      simp only [LoopTest.copied, execG, Rvalue.evalG, Rvalue.eval, canApplyB, if_true, apply, locVal, hb, bit, setL,
        ne_eq, not_true_eq_false, if_false, Bool.false_eq_true]
    · have hlt' : (e H.i).toNat < (H.n.val e).toNat := by simpa [BitVec.ult] using hb
      have hqn : q + 1 ≤ n := by
        have : k * q < k * n := by omega
        exact Nat.lt_of_mul_lt_mul_left this
      obtain ⟨z, ⟨f1, z1⟩, z2⟩ := goes y hy rfl hlt' (k - 1) (by omega) ⟨q + 1, by rw [Nat.mul_add]; omega, fun _ => hqn⟩
      rw [show k - 1 + 1 = k by omega] at z1
      exact copied_go hb z1 z2
  | succ j =>
    obtain ⟨hqn, hc1⟩ := hm (by omega)
    have hle : k * q ≤ k * n := Nat.mul_le_mul_left k hqn
    have hset1 : setL e H.c 1#32 = e := by
      funext i; simp only [setL]; split
      · rename_i hi; subst hi; exact hc1.symm
      · rfl
    rcases body_run hc with ⟨hb, -⟩ | ⟨-, hy⟩
    · have : ¬ (e H.i).toNat < (H.n.val e).toNat := by simpa [BitVec.ult] using hb
      omega
    · have := goes y hy rfl (by omega) j (by omega) ⟨q, by omega, fun _ => hqn⟩
      rwa [hset1] at this

theorem multOf_spec {F : SFacts} {e : Nat → Word} (hF : F.Hold e) {k : Nat} (hk : Nat.beq (2 ^ 32 % k) 0 = true) {o : Operand}
    (h : F.multOf k o = true) : ∃ q, (o.val e).toNat = k * q := by
  rw [← SFacts.sub_val hF o]
  unfold SFacts.multOf at h
  have hd : k ∣ 2 ^ 32 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hk)
  split at h
  · rename_i v hv
    rw [hv]
    exact Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)
  · rename_i l hl
    rw [hl]
    rw [List.any_eq_true] at h
    obtain ⟨⟨l', fx⟩, hx, h⟩ := h
    have hv := hF _ hx
    split at h
    · rename_i l'' x c heq
      cases heq
      simp only [Bool.and_eq_true] at h
      obtain rfl := Nat.eq_of_beq_eq_true h.1
      simp only [SFact.Holds, Rvalue.pureVal, canApplyB, if_true, apply, Option.some.injEq, Operand.val] at hv
      simp only [Operand.val]
      rw [← hv, BitVec.toNat_mul]
      exact (Nat.dvd_mod_iff hd).mpr (Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h.2)) _)
    · cases h

/-- **A loop unrolled ends as the loop.** -/
theorem unroll_runs (L : Limits) {F : SFacts} {b : List Stmt} {e m r} (hF : F.Hold e) (h : Runs G P top [.loop b] e m r) :
    Runs G P top (F.unroll L b) e m r := by
  unfold SFacts.unroll
  split
  · exact h
  · rename_i H hH
    simp only
    split
    · exact peel_runs _ h
    · split
      · rename_i k hk
        have hk := List.find?_some hk
        simp only [Bool.and_eq_true] at hk
        obtain ⟨⟨⟨⟨⟨⟨-, h1⟩, h2⟩, -⟩, h3⟩, h4⟩, h5⟩ := hk
        have h1 := Nat.ble_eq.mp h1
        obtain ⟨q, hq⟩ := multOf_spec hF h2 h3
        obtain ⟨n, hn⟩ := multOf_spec hF h2 h4
        obtain ⟨f0, h⟩ := h
        rw [loopTest_spec hH] at h
        obtain ⟨y, ⟨f1, y1⟩, y2⟩ := copied_runs h1 h5 f0 0 e m r (by omega) ⟨q, n, hq, hn, fun h => by omega⟩ (h f0 (Nat.le_refl _))
        have := y1 (f1 + 1) (by omega)
        simp only [reps, execG, Option.some.injEq] at this
        subst this
        exact y2
      · exact h

/-! ## The pass -/

/-- `c = 2^k`. -/
def isPow2 (c : Word) : Bool := decide (c = 1#32 <<< c.toNat.log2) && Nat.blt c.toNat.log2 32

/-- `x * 2^k` and `x / 2^k` as shifts, `x % 2^k` as a mask: `Stride` steps addresses that are a base and a shifted index, and a division takes long. -/
def Rvalue.shifted : Rvalue → Rvalue
  | .binary .multiply (.loc x) (.const c) =>
    if isPow2 c then .binary .shiftLeft (.loc x) (.const (BitVec.ofNat 32 c.toNat.log2)) else .binary .multiply (.loc x) (.const c)
  | .binary .divide (.loc x) (.const c) =>
    if isPow2 c then .binary .shiftRight (.loc x) (.const (BitVec.ofNat 32 c.toNat.log2)) else .binary .divide (.loc x) (.const c)
  | .binary .remainder (.loc x) (.const c) =>
    if isPow2 c then .binary .and (.loc x) (.const (c - 1#32)) else .binary .remainder (.loc x) (.const c)
  | rv => rv

/-- What `apply` makes of a shift count below 32, and the divisor as a number. -/
theorem isPow2_spec {c : Word} (h : isPow2 c = true) : ∃ s, s < 32 ∧ c.toNat.log2 = s ∧ (BitVec.ofNat 32 s).toNat % 32 = s ∧ c = 1#32 <<< s ∧ c.toNat = 2 ^ s := by
  simp only [isPow2, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h2 : c.toNat.log2 < 32 := Nat.blt_eq.mp h2
  refine ⟨c.toNat.log2, h2, rfl, ?_, h1, ?_⟩
  · rw [BitVec.toNat_ofNat]; omega
  · have hp : 2 ^ c.toNat.log2 < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) h2
    have := congrArg BitVec.toNat h1
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at this
    refine this.trans ?_
    rw [show (1#32).toNat = 1 from rfl, Nat.one_mul, Nat.mod_eq_of_lt hp]

theorem shifted_val {rv : Rvalue} {e m v} (h : rv.evalG G e m top = some v) : rv.shifted.evalG G e m top = some v := by
  unfold Rvalue.shifted
  split
  · rename_i x c
    split
    · rename_i hc
      obtain ⟨s, h1, h2, h3, h4, -⟩ := isPow2_spec hc
      simp only [Rvalue.evalG, Rvalue.eval, canApplyB, apply, if_true, Operand.val, Option.some.injEq] at h ⊢
      rw [← h, h2, h3, h4, BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow, BitVec.one_mul]
    · exact h
  · rename_i x c
    split
    · rename_i hc
      obtain ⟨s, h1, h2, h3, -, h5⟩ := isPow2_spec hc
      simp only [Rvalue.evalG, Rvalue.eval] at h ⊢
      split at h
      case isFalse => cases h
      simp only [canApplyB, apply, if_true, Operand.val, Option.some.injEq] at h ⊢
      rw [← h, h2, h3]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_udiv, h5, Nat.shiftRight_eq_div_pow]
    · exact h
  · rename_i x c
    split
    · rename_i hc
      obtain ⟨s, h1, -, -, -, h5⟩ := isPow2_spec hc
      simp only [Rvalue.evalG, Rvalue.eval] at h ⊢
      split at h
      case isFalse => cases h
      simp only [canApplyB, apply, if_true, Operand.val, Option.some.injEq] at h ⊢
      rw [← h]
      apply BitVec.eq_of_toNat_eq
      have hp : 0 < 2 ^ s := Nat.two_pow_pos s
      have hm : (c - 1#32).toNat = 2 ^ s - 1 := by
        have := c.isLt
        rw [BitVec.toNat_sub, h5]; simp only [BitVec.toNat_ofNat]; omega
      rw [BitVec.toNat_and, BitVec.toNat_umod, hm, h5, Nat.and_two_pow_sub_one_eq_mod]
    · exact h
  · exact h

def unrolling (L : Limits) : SimpWith := { rv := fun _ _ => Rvalue.shifted, loop := SFacts.unroll L }

theorem unrolling_ok (L : Limits) : (unrolling L).Ok := ⟨fun _ h => h, fun _ => shifted_val, unroll_runs L⟩

/-- `d`, if `l` is known to hold `b + d`. -/
def SFacts.from (F : SFacts) (l b : Nat) : Option Word := F.findSome? fun
  | (l', .is (.binary .add (.loc b') (.const d))) => if l' = l ∧ b' = b then some d else none
  | (l', .is (.use (.loc b'))) => if l' = l ∧ b' = b then some 0#32 else none
  | _ => none

/-- `l := b + c` as a step of `l`, where `l` holds `b + d` still: the addresses of peeled rounds follow each other. A step that no access makes along
(`[aB]+1`, `[aB]+2`) stays a sum where the offset can stand in the op, `[aB+n]`. -/
def SFacts.chain (F : SFacts) (l : Nat) : Rvalue → Rvalue
  | .binary .add (.loc b) (.const c) => match F.from l b with
    | some d => if c - d = 2#32 ∨ c - d = 4#32 ∨ c - d = 0#32 ∨ Nat.ble 256 c.toNat = true then .binary .add (.loc l) (.const (c - d)) else .binary .add (.loc b) (.const c)
    | none => if c = 0#32 then .use (.loc b) else .binary .add (.loc b) (.const c)
  | rv => rv

theorem from_spec {F : SFacts} {e : Nat → Word} (hF : F.Hold e) {l b : Nat} {d : Word} (h : F.from l b = some d) : e l = e b + d := by
  obtain ⟨⟨l', fx⟩, hx, hs⟩ := List.exists_of_findSome?_eq_some h
  have hv := hF _ hx
  split at hs
  · rename_i heq
    cases heq
    split at hs
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
      simp only [Option.some.injEq] at hs; subst hs
      simp only [SFact.Holds, Rvalue.pureVal, canApplyB, if_true, apply, Option.some.injEq, Operand.val] at hv
      exact hv.symm
    · cases hs
  · rename_i heq
    cases heq
    split at hs
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
      simp only [Option.some.injEq] at hs; subst hs
      simp only [SFact.Holds, Rvalue.pureVal, Option.some.injEq, Operand.val] at hv
      rw [← hv, BitVec.add_zero]
    · cases hs
  · cases hs

theorem chain_val {F : SFacts} {l : Nat} {rv : Rvalue} {e m v} (hF : F.Hold e) (h : rv.evalG G e m top = some v) :
    (F.chain l rv).evalG G e m top = some v := by
  unfold SFacts.chain
  split
  · rename_i b c
    simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, apply, Operand.val, Option.some.injEq] at h
    split
    · rename_i d hd
      split
      · simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, apply, Operand.val, Option.some.injEq]
        rw [from_spec hF hd, ← h, BitVec.add_assoc, BitVec.add_comm d, BitVec.sub_add_cancel]
      · simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, apply, Operand.val, Option.some.injEq]; exact h
    · split
      · rename_i h0; subst h0
        simp only [Rvalue.evalG, Rvalue.eval, Operand.val, Option.some.injEq]
        rw [← h, BitVec.add_zero]
      · simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, apply, Operand.val, Option.some.injEq]; exact h
  · exact h

def chaining : SimpWith := { rv := SFacts.chain }

theorem chaining_ok : chaining.Ok := ⟨fun _ h => h, chain_val, fun _ h => h⟩

/-- Unroll, simplify the rounds, and drop what nobody reads. -/
def Program.unroll (L : Limits) (P : Program) : Program := ((P.simpWith (unrolling L)).simp).dce 16

/-- Behind the other passes: drop what nobody reads, and step the addresses that follow each other. -/
def Program.tidy (P : Program) : Program := (P.dce 16).simpWith chaining

end Vspa.Backend.Mir
