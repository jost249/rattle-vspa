/-
The test of one bit (docs/BACKEND.md). `t := x & 4; c := t == 4; if c …` becomes `t := x & 4; if t …`: the word of the `if` is then the test
of a bit, which the selector takes as `btst` (`testBit` in Home.lean). And `t := x & 1; l := x >> 1; if t { l := l ^ k }` becomes
`t := x & 1; if t { l := x >> 1; l := l ^ k } else { l := x >> 1 }`: the test stands beside its `if`, and the selector puts what both sides
start with behind the test, where a `nop` would be (`twoStep` in HomeSelect.lean).
-/
import VspaModel.Backend.Again

namespace Vspa.Backend.Mir
open Vspa.Backend

/-- Behind `t := x & v` with one bit in `v`: `c := t == v; if c` as `if t`, and `c := t == 0; if c` with the sides exchanged. -/
def toTest (t : Nat) (v : Word) : Nat → List Stmt → Option (List Stmt)
  | 0, _ => none
  | n + 1, ss => match ss with
    | .assign c (.binary .isEqual (.loc t') (.const w)) :: .cond (.loc c') a b :: r =>
      if t' = t ∧ c' = c ∧ c ≠ t then
        if w = v then some (.assign c (.binary .isEqual (.loc t') (.const w)) :: .cond (.loc t) a b :: r)
        else if w = 0#32 then some (.assign c (.binary .isEqual (.loc t') (.const w)) :: .cond (.loc t) b a :: r)
        else none
      else none
    | .assign l w :: r => if w.total && l != t then (toTest t v n r).map (.assign l w :: ·) else none
    | _ => none

def testHead : List Stmt → List Stmt
  | .assign t (.binary .and x (.const v)) :: r => match bitOf v, toTest t v 8 r with
    | some _, some r' => .assign t (.binary .and x (.const v)) :: r'
    | _, _ => .assign t (.binary .and x (.const v)) :: r
  | ss => ss

/-- `s := rv; l := s; if t …` or `l := rv; if t …` behind the test `t`: the assignment to `l` on both sides, if the selector takes that. -/
def toSides (t : Nat) : List Stmt → Option (List Stmt)
  | .assign s rv :: .assign l (.use (.loc s')) :: .cond (.loc t') a b :: r =>
    if t' = t ∧ s' = s ∧ l ≠ t ∧ s ≠ t ∧ rv.total ∧ rv.uses.has s = false ∧ (twoStep (.assign l rv :: a) (.assign l rv :: b)).isSome then
      some (.assign s rv :: .cond (.loc t) (.assign l rv :: a) (.assign l rv :: b) :: r)
    else none
  | .assign l rv :: .cond (.loc t') a b :: r =>
    if t' = t ∧ l ≠ t ∧ rv.total ∧ (twoStep (.assign l rv :: a) (.assign l rv :: b)).isSome then
      some (.cond (.loc t) (.assign l rv :: a) (.assign l rv :: b) :: r)
    else none
  | _ => none

def sinkHead : List Stmt → List Stmt
  | .assign t (.binary .and x (.const v)) :: r => match bitOf v, toSides t r with
    | some _, some r' => .assign t (.binary .and x (.const v)) :: r'
    | _, _ => .assign t (.binary .and x (.const v)) :: r
  | ss => ss

variable (H : List Stmt → List Stmt)

mutual
/-- `H` at every place of a body, from the end. -/
def Stmt.heads : Stmt → Stmt
  | .cond o a b => .cond o (Stmt.headsL a) (Stmt.headsL b)
  | .block b => .block (Stmt.headsL b)
  | .loop b => .loop (Stmt.headsL b)
  | s => s
def Stmt.headsL : List Stmt → List Stmt
  | [] => []
  | s :: r => H (Stmt.heads s :: Stmt.headsL r)
end

def Fn.heads (f : Fn) : Fn := f.keep { f with body := Stmt.headsL H f.body }

/-- The tests of bits, each beside its `if`, a comparison for each `if` (Again.lean), and what nobody reads any more cleared away. -/
def Program.bits (P : Program) : Program :=
  Program.dce 16 ((Program.dce 16 ((Program.dce 16 (P.map (Fn.heads testHead))).map (Fn.heads sinkHead))).map Fn.again)

variable {G : Nat → Bool} {P : Program}

theorem cond_same {top : Nat} {c t : Operand} {a b r : List Stmt} {e : Nat → Word} {m x} (h : c.val e = 0#32 ↔ t.val e = 0#32)
    (hx : Runs G P top (.cond c a b :: r) e m x) : Runs G P top (.cond t a b :: r) e m x := by
  obtain ⟨f0, hx⟩ := hx
  refine ⟨f0, fun f hf => ?_⟩
  have hx := hx f hf
  match f, hx with
  | 0, hx => simp [execG] at hx
  | f + 1, hx =>
    rw [execG] at hx ⊢
    rwa [show (if t.val e ≠ 0#32 then a else b) = if c.val e ≠ 0#32 then a else b by
      by_cases hz : c.val e = 0#32
      · rw [if_neg (not_not_intro hz), if_neg (not_not_intro (h.mp hz))]
      · rw [if_pos hz, if_pos fun hh => hz (h.mpr hh)]]

theorem cond_flip {top : Nat} {c t : Operand} {a b r : List Stmt} {e : Nat → Word} {m x} (h : c.val e = 0#32 ↔ t.val e ≠ 0#32)
    (hx : Runs G P top (.cond c a b :: r) e m x) : Runs G P top (.cond t b a :: r) e m x := by
  obtain ⟨f0, hx⟩ := hx
  refine ⟨f0, fun f hf => ?_⟩
  have hx := hx f hf
  match f, hx with
  | 0, hx => simp [execG] at hx
  | f + 1, hx =>
    rw [execG] at hx ⊢
    rwa [show (if t.val e ≠ 0#32 then b else a) = if c.val e ≠ 0#32 then a else b by
      by_cases hz : c.val e = 0#32
      · rw [if_neg (not_not_intro hz), if_pos (h.mp hz)]
      · rw [if_pos hz, if_neg fun hh => hz (h.mpr hh)]]

theorem toTest_ok {top t : Nat} {v : Word} (hv : v ≠ 0#32) : ∀ {n : Nat} {ss out : List Stmt} {e : Nat → Word} {m x},
    toTest t v n ss = some out → e t = 0#32 ∨ e t = v → Runs G P top ss e m x → Runs G P top out e m x := by
  intro n
  induction n with
  | zero => intro ss out e m x h; cases h
  | succ n ih =>
    intro ss out e m x h ht hx
    unfold toTest at h
    split at h
    · next c t' w c' a b r =>
      split at h
      case isFalse => cases h
      next hc =>
      obtain ⟨rfl, rfl, hct⟩ := hc
      have tot : (Rvalue.binary .isEqual (.loc t') (.const w)).total = true := rfl
      have val : (Rvalue.binary .isEqual (.loc t') (.const w)).valT e = bit (e t' == w) := rfl
      have ec : (Operand.loc c').val (setL e c' (bit (e t' == w))) = bit (e t' == w) := if_pos rfl
      have et : (Operand.loc t').val (setL e c' (bit (e t' == w))) = e t' := if_neg (Ne.symm hct)
      split at h
      · next hw =>
        subst hw; cases h
        rw [runs_assign tot, val] at hx ⊢
        refine cond_same ?_ hx
        rw [ec, et]
        rcases ht with ht | ht
        · rw [ht]; simp [bit, Ne.symm hv]
        · rw [ht]; simp [bit, hv]
      · split at h
        · next hw =>
          subst hw; cases h
          rw [runs_assign tot, val] at hx ⊢
          refine cond_flip ?_ hx
          rw [ec, et]
          by_cases hz : e t' = 0#32 <;> simp [bit, hz]
        · cases h
    · next l w r _ =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, bne_iff_ne] at hc
        obtain ⟨out', h4, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [runs_assign hc.1] at hx ⊢
        refine ih h4 ?_ hx
        rw [show setL e l (w.valT e) t = e t from if_neg (Ne.symm hc.2)]; exact ht
      · cases h
    · cases h

theorem and_bit (x : Word) (n : Nat) : x &&& 1#32 <<< n = 0#32 ∨ x &&& 1#32 <<< n = 1#32 <<< n := by
  by_cases h : x.getLsbD n = true
  · right
    ext i hi
    by_cases e : i = n
    · subst e; simp [BitVec.getLsbD_eq_getElem hi] at h; simp [h]
    · simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_one]
      by_cases h1 : i < n
      · simp [h1]
      · simp [h1, show i - n ≠ 0 by omega]
  · left
    ext i hi
    by_cases e : i = n
    · subst e; simp [BitVec.getLsbD_eq_getElem hi] at h; simp [h]
    · simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_one, BitVec.getElem_zero]
      by_cases h1 : i < n
      · simp [h1]
      · simp [h1, show i - n ≠ 0 by omega]

theorem bitOf_ne {v : Word} {n : Nat} (h : bitOf v = some n) : v ≠ 0#32 := by
  have hn : n < 32 := List.mem_range.mp (List.mem_of_find?_eq_some h)
  rw [bitOf_eq h]
  have : ∀ n : Fin 32, (1#32 <<< n.val) ≠ 0#32 := by decide
  exact this ⟨n, hn⟩

theorem testHead_runs {top : Nat} {ss : List Stmt} {e m r} (h : Runs G P top ss e m r) : Runs G P top (testHead ss) e m r := by
  unfold testHead
  split
  · next t x v r' =>
    split
    · next n out hb h4 =>
      have tot : (Rvalue.binary .and x (.const v)).total = true := rfl
      rw [runs_assign tot] at h ⊢
      refine toTest_ok (bitOf_ne hb) h4 ?_ h
      rw [show setL e t _ t = (Rvalue.binary .and x (.const v)).valT e from if_pos rfl, show (Rvalue.binary .and x (.const v)).valT e = x.val e &&& v from rfl,
        bitOf_eq hb]
      exact and_bit _ _
    · exact h
  · exact h

/-- The assignment in front of a `cond` on both of its sides. -/
theorem sides_run {top l : Nat} {c : Operand} {rv : Rvalue} (hrv : rv.total = true) {a b r : List Stmt} {e : Nat → Word} {m x}
    (hc : c.val (setL e l (rv.valT e)) = c.val e) (hx : Runs G P top (.cond c a b :: r) (setL e l (rv.valT e)) m x) :
    Runs G P top (.cond c (.assign l rv :: a) (.assign l rv :: b) :: r) e m x := by
  obtain ⟨f0, hx⟩ := hx
  have hx := hx (f0 + 2) (by omega)
  refine .of (f := f0 + 3) ?_
  rw [execG] at hx ⊢
  have side : execG G P (f0 + 2) top (if c.val e ≠ 0#32 then .assign l rv :: a else .assign l rv :: b) e m =
      execG G P (f0 + 1) top (if c.val (setL e l (rv.valT e)) ≠ 0#32 then a else b) (setL e l (rv.valT e)) m := by
    rw [hc]
    by_cases hz : c.val e = 0#32
    · rw [if_neg (not_not_intro hz), if_neg (not_not_intro hz)]; simp only [execG, Rvalue.total_eval hrv]
    · rw [if_pos hz, if_pos hz]; simp only [execG, Rvalue.total_eval hrv]
  rw [side]
  revert hx
  generalize execG G P (f0 + 1) top _ (setL e l (rv.valT e)) m = y
  intro hx
  match y, hx with
  | some (.done, e2, m2), hx => exact execG_add 1 _ _ _ _ _ _ hx
  | some (.exit _, _, _), hx => exact hx
  | some (.ret _, _, _), hx => exact hx
  | some (.abort, _, _), hx => exact hx
  | none, hx => cases hx

theorem toSides_ok {top t : Nat} {ss out : List Stmt} (h : toSides t ss = some out) {e : Nat → Word} {m x} (hx : Runs G P top ss e m x) :
    Runs G P top out e m x := by
  unfold toSides at h
  split at h
  · next s rv l s' t' a b r =>
    split at h
    · next hc =>
      obtain ⟨rfl, rfl, h1, h2, h3, h4, -⟩ := hc
      cases h
      rw [runs_assign h3] at hx ⊢
      rw [runs_assign (rv := .use (.loc s')) rfl] at hx
      have hv : (Rvalue.use (.loc s')).valT (setL e s' (rv.valT e)) = rv.valT (setL e s' (rv.valT e)) := by
        rw [Rvalue.valT_set h4]; exact if_pos rfl
      rw [hv] at hx
      exact sides_run h3 (if_neg (Ne.symm h1)) hx
    · cases h
  · next l rv t' a b r _ =>
    split at h
    · next hc =>
      obtain ⟨rfl, h1, h3, -⟩ := hc
      cases h
      rw [runs_assign h3] at hx
      exact sides_run h3 (if_neg (Ne.symm h1)) hx
    · cases h
  · cases h

theorem sinkHead_runs {top : Nat} {ss : List Stmt} {e m r} (h : Runs G P top ss e m r) : Runs G P top (sinkHead ss) e m r := by
  unfold sinkHead
  split
  · next t x v r' =>
    split
    · next n out _ h4 =>
      rw [runs_assign (rv := .binary .and x (.const v)) rfl] at h ⊢
      exact toSides_ok h4 h
    · exact h
  · exact h

section
variable {H : List Stmt → List Stmt} (hH : ∀ {G : Nat → Bool} {P : Program} {top : Nat} {ss : List Stmt} {e m r}, Runs G P top ss e m r → Runs G P top (H ss) e m r)
include hH

mutual
theorem heads_sim : ∀ (s : Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (s.live 0 ex out) [s] [s.heads H]
  | .cond _ a b, ex, out => .cond (headsL_sim a ex out) (headsL_sim b ex out)
  | .block b, ex, out => .block (headsL_sim b (out :: ex) out)
  | .loop b, ex, _ => .loop (loopHead_closed 0 ex b) (headsL_sim b _ _)
  | .assign l rv, ex, out => SimL.refl ex out [.assign l rv]
  | .store w p v, ex, out => SimL.refl ex out [.store w p v]
  | .call l f args, ex, out => SimL.refl ex out [.call l f args]
  | .exit d, ex, out => SimL.refl ex out [.exit d]
  | .ret o, ex, out => SimL.refl ex out [.ret o]
  | .abort, ex, out => SimL.refl ex out [.abort]
theorem headsL_sim : ∀ (ss : List Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (Stmt.liveL 0 ex out ss) ss (Stmt.headsL H ss)
  | [], ex, out => SimL.refl ex out _
  | s :: r, ex, out => by
    unfold Stmt.headsL
    exact (SimL.cons (heads_sim s ex _) (headsL_sim r ex out)).exact hH
end

theorem heads_carries (G : Nat → Bool) (P : Program) : Carries G P (P.map (Fn.heads H)) where
  params name := params_map (F := Fn.heads H) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keep_params _ _) P name
  run f top l name args e m r _ h := by
    obtain ⟨f0, x⟩ := prog_pass (F := Fn.heads H) (K := fun _ => True) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keeps_keep _ _)
      (fun _ _ _ _ => trivial) false (by simp) (fun g G top e m x _ _ hx => Fn.keep_cases
        (C := fun g => ∃ e1, Runs G (P.map (Fn.heads H)) top g.body e m (x.1, e1, x.2.2)) ⟨x.2.1, hx⟩ fun _ => by
          obtain ⟨k, hx⟩ := hx
          obtain ⟨e1, h1, -⟩ := headsL_sim hH (G := G) g.body [] 0 k top e e m x (fun _ _ => rfl) (hx k (Nat.le_refl _))
          exact ⟨e1, h1⟩) f G top _ e m r trivial (by simp) h
    exact ⟨f0, x f0 (Nat.le_refl _)⟩
end

theorem bits_carries (G : Nat → Bool) (P : Program) : Carries G P P.bits :=
  ((((heads_carries testHead_runs G P).trans (dce_carries 16 G _)).trans (heads_carries sinkHead_runs G _)).trans (dce_carries 16 G _)).trans
    ((again_carries G _).trans (dce_carries 16 G _))

end Vspa.Backend.Mir
