/-
Addresses that step along with a loop (docs/REGALLOC.md, part 4): a MIR → MIR pass behind `Simp.lean`.

In a loop that reads `base[i]`, every pass through it computes `base + (i << 2)` anew. Here a local `p` holds that address:
it is set in front of the loop, every `i := i + c` in the loop is followed by `p := p + (c << 2)`, and where the address was computed
stands `p`. Nothing is assumed about overflow: the two sides are equal modulo 2^32.

An index at a fixed distance, `j := i - 8` and then `base[j]`, gives a local of its own that steps with `i`: `p` holds `base + ((i + d) << 2)`.

`p` is a local of the function that nobody reads (`Simp.lean` leaves many), so the frame does not grow. Its old
assignments go.

`stride_exec`: where `execG` gives a call in the old program a result, it gives the call in the new one the same result, locals
and memory. There is no premise.
-/
import VspaModel.Backend.Simp
import VspaModel.Backend.Layout

namespace Vspa.Backend.Mir
open Vspa.Backend

/-- In a loop, local `p` holds `b + ((i + d) << k)`. -/
structure Ptr where
  p : Nat
  i : Nat
  b : Operand
  k : Word
  d : Word
  /-- The addresses at another fixed distance are taken from it as well, `p + c`. -/
  wide : Bool
  deriving DecidableEq

/-- What `p` holds. -/
def Ptr.at (P : Ptr) (e : Nat → Word) : Word := apply .add (P.b.val e) (apply .shiftLeft (apply .add (e P.i) P.d) P.k)

/-- `p` in front of the loop. -/
def Ptr.init (P : Ptr) : List Stmt :=
  (if P.d = 0#32 then [.assign P.p (.binary .shiftLeft (.loc P.i) (.const P.k))]
    else [.assign P.p (.binary .add (.loc P.i) (.const P.d)), .assign P.p (.binary .shiftLeft (.loc P.p) (.const P.k))]) ++
  [.assign P.p (.binary .add P.b (.loc P.p))]

/-- `skip`: the function keeps its code. `off`: outside the loops that `P` serves; `on`: inside one. -/
inductive Mode where
  | skip | off | on
  deriving DecidableEq

def Operand.isLoc (o : Operand) (l : Nat) : Bool := o.uses.has l

/-- `p` is not among the locals read. -/
def Mode.free (M : Mode) (P : Ptr) (U : LSet) : Bool := decide (M = .skip) || !U.has P.p

/-- A call may write `l`. -/
def Mode.dest (M : Mode) (P : Ptr) (l : Nat) : Bool := match M with
  | .skip => true
  | .off => l != P.p
  | .on => l != P.p && l != P.i && !P.b.isLoc l

/-- What `i := rv` adds to `i`. -/
def SFacts.step (F : SFacts) (i : Nat) : Rvalue → Option Word
  | .binary .add (.loc j) (.const c) => if j = i then some c else none
  | .use (.loc n) => F.findSome? fun
    | (l, .is (.binary .add (.loc j) (.const c))) => if l = n ∧ j = i then some c else none
    | _ => none
  | _ => none

/-- Local `j` holds `i + d`. -/
def SFacts.isIdx (F : SFacts) (P : Ptr) (j : Nat) : Bool :=
  (decide (j = P.i) && decide (P.d = 0#32)) || F.any fun
    | (l, .is (.binary .add (.loc i) (.const c))) => decide (l = j) && decide (i = P.i) && decide (c = P.d)
    | (l, .is (.binary .subtract (.loc i) (.const c))) => decide (l = j) && decide (i = P.i) && decide (0#32 - c = P.d)
    | _ => false

/-- `rv` is the address that `p` holds. -/
def SFacts.isPtr (F : SFacts) (P : Ptr) : Rvalue → Bool
  | .binary .add b (.loc t) => decide (b = P.b) && (F.any fun
    | (l, .is (.binary .shiftLeft (.loc j) (.const k))) => decide (l = t) && decide (k = P.k) && F.isIdx P j
    | _ => false)
  | _ => false

/-- What `j` is more than `i`. -/
def SFacts.idxAt (F : SFacts) (P : Ptr) (j : Nat) : Option Word :=
  if j = P.i then some 0#32 else F.findSome? fun
    | (l, .is (.binary .add (.loc i) (.const c))) => if l = j ∧ i = P.i then some c else none
    | (l, .is (.binary .subtract (.loc i) (.const c))) => if l = j ∧ i = P.i then some (0#32 - c) else none
    | _ => none

/-- `rv` is an address at a fixed distance from the one that `p` holds. -/
def SFacts.isNear (F : SFacts) (P : Ptr) : Rvalue → Option Word
  | .binary .add b (.loc t) => if P.wide = true ∧ b = P.b then F.findSome? fun
      | (l, .is (.binary .shiftLeft (.loc j) (.const k))) => if l = t ∧ k = P.k then (F.idxAt P j).map fun d => apply .shiftLeft (apply .subtract d P.d) P.k else none
      | _ => none
    else none
  | _ => none

/-- `rv` with the help of `p`. -/
def SFacts.via (F : SFacts) (P : Ptr) (rv : Rvalue) : Rvalue :=
  if F.isPtr P rv then .use (.loc P.p) else match F.isNear P rv with
    | some c => .binary .add (.loc P.p) (.const c)
    | none => rv

mutual
/-- Whether a statement computes the address of `P` somewhere. -/
def Stmt.hasPtr (P : Ptr) (F : SFacts) : Stmt → Bool × SFacts
  | .assign l rv => (F.isPtr P rv, F.put l rv)
  | .call l _ _ => (false, F.drop (LSet.one l))
  | .cond o a b => ((Stmt.hasPtrL P (F.yes o) a).1 || (Stmt.hasPtrL P (F.no o) b).1, F.drop (Stmt.writesL a ||| Stmt.writesL b))
  | .block b => ((Stmt.hasPtrL P F b).1, F.drop (Stmt.writesL b))
  | .loop b => ((Stmt.hasPtrL P (F.drop (Stmt.writesL b)) b).1, [])
  | _ => (false, F)
def Stmt.hasPtrL (P : Ptr) (F : SFacts) : List Stmt → Bool × SFacts
  | [] => (false, F)
  | s :: r =>
    let (x, F1) := s.hasPtr P F
    let (y, F2) := Stmt.hasPtrL P F1 r
    (x || y, F2)
end

mutual
/-- The new statement, and what is known after it; `none` if `P` does not fit. -/
def Stmt.str (P : Ptr) (M : Mode) (F : SFacts) : Stmt → Option (List Stmt × SFacts)
  | .assign l rv => if M.free P rv.uses then match M with
      | .skip => some ([.assign l rv], F.put l rv)
      | .off => some (if l = P.p then [] else [.assign l rv], F.put l rv)
      | .on =>
        if l = P.p then some ([], F.put l rv)
        else if P.b.isLoc l then none
        else if l = P.i then match F.step l rv with
          | some c => some ([.assign l rv, .assign P.p (.binary .add (.loc P.p) (.const (apply .shiftLeft c P.k)))], F.put l rv)
          | none => none
        else some ([.assign l (F.via P rv)], F.put l rv)
    else none
  | .store w a v => if M.free P (a.uses ||| v.uses) then some ([.store w a v], F) else none
  | .call l g args => if M.free P (_root_.Vspa.Backend.Mir.usesL args) && M.dest P l then some ([.call l g args], F.drop (LSet.one l)) else none
  | .cond o a b => if M.free P o.uses then match Stmt.strL P M (F.yes o) a, Stmt.strL P M (F.no o) b with
      | some (a', _), some (b', _) => some ([.cond o a' b'], F.drop (Stmt.writesL a ||| Stmt.writesL b))
      | _, _ => none
    else none
  | .block b => match Stmt.strL P M F b with
    | some (b', _) => some ([.block b'], F.drop (Stmt.writesL b))
    | none => none
  | .loop b =>
    match (if M = .off ∧ P.i ≠ P.p ∧ P.b.isLoc P.p = false ∧ (Stmt.hasPtrL P (F.drop (Stmt.writesL b)) b).1 = true then
        Stmt.strL P .on (F.drop (Stmt.writesL b)) b else none) with
    | some (b', _) => some (P.init ++ [.loop b'], [])
    | none => match Stmt.strL P M (F.drop (Stmt.writesL b)) b with
      | some (b', _) => some ([.loop b'], [])
      | none => none
  | .ret o => if M.free P o.uses then some ([.ret o], []) else none
  | .exit d => some ([.exit d], [])
  | .abort => some ([.abort], [])
def Stmt.strL (P : Ptr) (M : Mode) (F : SFacts) : List Stmt → Option (List Stmt × SFacts)
  | [] => some ([], F)
  | s :: r => match s.str P M F with
    | some (s', F1) => match Stmt.strL P M F1 r with
      | some (r', F2) => some (s' ++ r', F2)
      | none => none
    | none => none
end

/-! ## The values -/

def Off (P : Ptr) (e e' : Nat → Word) : Prop := ∀ j, j ≠ P.p → e' j = e j

/-- The locals of the old run and of the new. -/
def Mode.Rel (M : Mode) (P : Ptr) (e e' : Nat → Word) : Prop := match M with
  | .skip => e' = e
  | .off => Off P e e'
  | .on => Off P e e' ∧ e' P.p = P.at e ∧ P.i ≠ P.p ∧ P.b.isLoc P.p = false

theorem Mode.Rel.refl {M : Mode} {P : Ptr} (h : M ≠ .on) (e : Nat → Word) : M.Rel P e e := by
  cases M with
  | skip => rfl
  | off => exact fun _ _ => rfl
  | on => exact absurd rfl h

theorem Mode.Rel.agree {M : Mode} {P : Ptr} {e e' : Nat → Word} {U : LSet} (h : M.Rel P e e') (hu : M.free P U = true) :
    AgreeOn U e' e := by
  intro i hi
  have ne : ∀ {M : Mode}, M ≠ .skip → M.free P U = true → i ≠ P.p := by
    intro M hM hu hp
    subst hp
    simp only [Mode.free, hM, decide_false, Bool.false_or, Bool.not_eq_true'] at hu
    rw [hu] at hi; cases hi
  cases M with
  | skip => exact congrFun h i
  | off => exact h i (ne (by simp) hu)
  | on => exact h.1 i (ne (by simp) hu)

theorem Mode.Rel.val {M : Mode} {P : Ptr} {e e' : Nat → Word} {o : Operand} (h : M.Rel P e e') (hu : M.free P o.uses = true) :
    o.val e' = o.val e := Operand.val_on (h.agree hu)

theorem isLoc_val {o : Operand} {l : Nat} (h : o.isLoc l = false) (e : Nat → Word) (v : Word) : o.val (setL e l v) = o.val e :=
  Operand.val_on fun i hi => by
    have : i ≠ l := by rintro rfl; unfold Operand.isLoc at h; rw [h] at hi; cases hi
    simp [setL, this]

/-- The step of the address. -/
theorem step_shift (b x c d k : Word) :
    apply .add b (apply .shiftLeft (apply .add (apply .add x c) d) k) =
      apply .add (apply .add b (apply .shiftLeft (apply .add x d) k)) (apply .shiftLeft c k) := by
  simp only [apply, BitVec.shiftLeft_eq_mul_twoPow, BitVec.add_mul, BitVec.add_assoc]
  rw [BitVec.add_comm (d * _)]

/-- `at` reads `b` and `i` only. -/
theorem Ptr.at_on {P : Ptr} {e e' : Nat → Word} (hb : P.b.val e' = P.b.val e) (hi : e' P.i = e P.i) : P.at e' = P.at e := by
  simp only [Ptr.at, hb, hi]

theorem SFacts.step_spec {F : SFacts} {e : Nat → Word} (hF : F.Hold e) {i : Nat} {rv : Rvalue} {c : Word}
    (h : F.step i rv = some c) {G : Nat → Bool} {m : Nat → Half} {top : Nat} {v : Word} (hv : rv.evalG G e m top = some v) :
    v = apply .add (e i) c := by
  unfold SFacts.step at h
  split at h
  · split at h
    · rename_i hj; subst hj
      obtain rfl := Option.some.inj h
      simpa [Rvalue.evalG, Rvalue.eval, canApplyB, Operand.val] using hv.symm
    · cases h
  · obtain ⟨⟨l, f⟩, hx, hy⟩ := List.exists_of_findSome?_eq_some h
    split at hy
    · rename_i l j c' heq
      split at hy
      · rename_i hj
        obtain ⟨rfl, rfl⟩ := hj
        obtain rfl := Option.some.inj hy
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have := hF _ hx
        simp only [SFact.Holds, Rvalue.pureVal, canApplyB, if_true, Option.some.injEq, Operand.val] at this
        simp only [Rvalue.evalG, Rvalue.eval, Operand.val, Option.some.injEq] at hv
        rw [← hv, ← this]
      · cases hy
    · cases hy
  · cases h

theorem SFacts.isIdx_spec {F : SFacts} {e : Nat → Word} (hF : F.Hold e) {P : Ptr} {j : Nat} (h : F.isIdx P j = true) :
    e j = apply .add (e P.i) P.d := by
  unfold SFacts.isIdx at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ⟨rfl, h⟩ | ⟨⟨l, f⟩, hx, hy⟩
  · simp [h, apply]
  · split at hy
    · rename_i l i c heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hy
      have := hF _ hx
      simp only [SFact.Holds, Rvalue.pureVal, canApplyB, if_true, Option.some.injEq, Operand.val] at this
      exact this.symm
    · rename_i l i c heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
      obtain ⟨⟨rfl, rfl⟩, h⟩ := hy
      have := hF _ hx
      simp only [SFact.Holds, Rvalue.pureVal, canApplyB, if_true, Option.some.injEq, Operand.val] at this
      rw [← this, ← h]
      simp only [apply]
      rw [BitVec.zero_sub, BitVec.sub_eq_add_neg]
    · cases hy

theorem SFacts.isPtr_spec {F : SFacts} {e : Nat → Word} (hF : F.Hold e) {P : Ptr} {rv : Rvalue} (h : F.isPtr P rv = true)
    {G : Nat → Bool} {m : Nat → Half} {top : Nat} {v : Word} (hv : rv.evalG G e m top = some v) :
    v = P.at e := by
  unfold SFacts.isPtr at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨rfl, ⟨l, f⟩, hx, hy⟩ := h
    split at hy
    · rename_i l j k heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
      obtain ⟨⟨rfl, rfl⟩, hj⟩ := hy
      have := hF _ hx
      simp only [SFacts.isIdx_spec hF hj, SFact.Holds, Rvalue.pureVal, canApplyB, if_true, Option.some.injEq, Operand.val] at this
      simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, Option.some.injEq] at hv
      rw [← hv, Operand.val, ← this]; rfl
    · cases hy
  · cases h

theorem SFacts.idxAt_spec {F : SFacts} {e : Nat → Word} (hF : F.Hold e) {P : Ptr} {j : Nat} {d : Word} (h : F.idxAt P j = some d) :
    e j = apply .add (e P.i) d := by
  unfold SFacts.idxAt at h
  split at h
  · rename_i hj; subst hj; cases h; simp [apply]
  · obtain ⟨⟨l, f⟩, hx, hy⟩ := List.exists_of_findSome?_eq_some h
    split at hy
    · rename_i l i c heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      split at hy
      · rename_i hc
        obtain ⟨rfl, rfl⟩ := hc
        cases hy
        have := hF _ hx
        simp only [SFact.Holds, Rvalue.pureVal, canApplyB, if_true, Option.some.injEq, Operand.val] at this
        exact this.symm
      · cases hy
    · rename_i l i c heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      split at hy
      · rename_i hc
        obtain ⟨rfl, rfl⟩ := hc
        cases hy
        have := hF _ hx
        simp only [SFact.Holds, Rvalue.pureVal, canApplyB, if_true, Option.some.injEq, Operand.val] at this
        rw [← this]
        simp only [apply]
        rw [BitVec.zero_sub, BitVec.sub_eq_add_neg]
      · cases hy
    · cases hy

theorem SFacts.isNear_spec {F : SFacts} {e : Nat → Word} (hF : F.Hold e) {P : Ptr} {rv : Rvalue} {c : Word} (h : F.isNear P rv = some c)
    {G : Nat → Bool} {m : Nat → Half} {top : Nat} {v : Word} (hv : rv.evalG G e m top = some v) :
    v = apply .add (P.at e) c := by
  unfold SFacts.isNear at h
  split at h
  · split at h
    · rename_i t hb
      obtain ⟨-, rfl⟩ := hb
      obtain ⟨⟨l, f⟩, hx, hy⟩ := List.exists_of_findSome?_eq_some h
      split at hy
      · rename_i l j k heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        split at hy
        · rename_i hc
          obtain ⟨rfl, rfl⟩ := hc
          obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hy
          have := hF _ hx
          simp only [SFacts.idxAt_spec hF hd, SFact.Holds, Rvalue.pureVal, canApplyB, if_true, Option.some.injEq, Operand.val] at this
          simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, Option.some.injEq] at hv
          rw [← hv, Operand.val, ← this, Ptr.at, ← step_shift]
          congr 2
          simp only [apply]
          rw [BitVec.add_assoc, BitVec.sub_add_cancel]
        · cases hy
      · cases hy
    · cases h
  · cases h

/-- The facts after an assignment. -/
theorem SFacts.put_holds {F : SFacts} {e : Nat → Word} (hF : F.Hold e) {G : Nat → Bool} {m : Nat → Half} {top l : Nat}
    {rv : Rvalue} {v : Word} (hv : rv.evalG G e m top = some v) : (F.put l rv).Hold (setL e l v) := SFacts.put_hold hF hv

/-! ## The runs -/

/-- What takes the place of a run with result `r`. -/
def StrOk (G : Nat → Bool) (P' : Program) (P : Ptr) (M : Mode) (top : Nat) (out : List Stmt × SFacts) (e' : Nat → Word)
    (m : Nat → Half) (r : Res × (Nat → Word) × (Nat → Half)) : Prop :=
  ∃ e1, Runs G P' top out.1 e' m (r.1, e1, r.2.2) ∧ M.Rel P r.2.1 e1 ∧ (r.1 = .done → out.2.Hold r.2.1)

theorem setL_twice (e : Nat → Word) (l : Nat) (v w : Word) : setL (setL e l v) l w = setL e l w := by
  funext j; simp only [setL]; split <;> rfl

/-- `p` gets its value in front of the loop. -/
theorem Ptr.init_runs (P : Ptr) (G : Nat → Bool) (Q : Program) (top : Nat) {e e' : Nat → Word} {m : Nat → Half}
    (hb : ∀ v, P.b.val (setL e' P.p v) = P.b.val e) (hi : e' P.i = e P.i) (h1 : P.i ≠ P.p) (h2 : P.b.isLoc P.p = false) :
    Runs G Q top P.init e' m (.done, setL e' P.p (P.at e), m) := by
  have last : ∀ v : Word, (Rvalue.binary .add P.b (.loc P.p)).evalG G (setL e' P.p v) m top = some (apply .add (P.b.val e) v) := fun v => by
    simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, hb]
    simp [Operand.val, setL]
  unfold Ptr.init
  by_cases hd : P.d = 0#32
  · have s1 : (Rvalue.binary .shiftLeft (.loc P.i) (.const P.k)).evalG G e' m top = some (apply .shiftLeft (e P.i) P.k) := by
      simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, Operand.val, hi]
    refine .of (f := 3) ?_
    rw [if_pos hd, List.cons_append, List.nil_append, execG]; simp only [s1]
    rw [execG]; simp only [last]
    rw [execG, setL_twice, Ptr.at, hd]; simp [apply]
  · have s1 : (Rvalue.binary .add (.loc P.i) (.const P.d)).evalG G e' m top = some (apply .add (e P.i) P.d) := by
      simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, Operand.val, hi]
    have s2 : ∀ v, (Rvalue.binary .shiftLeft (.loc P.p) (.const P.k)).evalG G (setL e' P.p v) m top = some (apply .shiftLeft v P.k) := fun v => by
      simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, Operand.val]
      simp [setL]
    refine .of (f := 4) ?_
    rw [if_neg hd, List.cons_append, List.cons_append, List.nil_append, execG]; simp only [s1]
    rw [execG]; simp only [s2]
    rw [execG]; simp only [setL_twice, last]
    rw [execG]; rfl

theorem str_exec (G : Nat → Bool) {Q : Program} : ∀ f (P : Ptr) (M : Mode) F top ss out e e' m r,
    F.Hold e → M.Rel P e e' → Stmt.strL P M F ss = some out → execG G Q f top ss e m = some r →
    StrOk G Q P M top out e' m r := by
  intro f
  induction f using Nat.strongRecOn with
  | _ f IH =>
  intro P M F top ss out e e' m r hF hR hs h
  cases ss with
  | nil =>
    cases f with
    | zero => simp [execG] at h
    | succ f =>
      simp only [execG, Option.some.injEq] at h; subst h
      simp only [Stmt.strL, Option.some.injEq] at hs; subst hs
      exact ⟨e', .of (f := 1) (by simp only [execG]), hR, fun _ => hF⟩
  | cons s rest =>
  -- the statement alone
  have step : ∀ r out, s.str P M F = some out → execG G Q f top [s] e m = some r → StrOk G Q P M top out e' m r := by
    intro r out hs h
    cases f with
    | zero => simp [execG] at h
    | succ f =>
    have ih := IH f (Nat.lt_succ_self f)
    have fin : ∀ {e1 m1 r}, execG G Q f top [] e1 m1 = some r → r = (.done, e1, m1) := by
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
      have hput := SFacts.put_holds (l := l) hF hv
      simp only [Stmt.str] at hs
      split at hs
      · rename_i hu
        have hv' : rv.evalG G e' m top = some v := by rw [Rvalue.evalG_on (hR.agree hu)]; exact hv
        have one : ∀ rv', rv'.evalG G e' m top = some v → Runs G Q top [.assign l rv'] e' m (.done, setL e' l v, m) :=
          fun rv' h => .of (f := 2) (by simp only [execG, h])
        have off : Off P e e' → Off P (setL e l v) (setL e' l v) := fun h j hj => by
          by_cases hl : j = l
          · simp [setL, hl]
          · simp [setL, hl, h j hj]
        have gone : l = P.p → Off P e e' → Off P (setL e l v) e' := fun hl h j hj => by
          rw [h j hj, hl]; simp [setL, hj]
        split at hs
        · obtain rfl := Option.some.inj hs
          cases hR
          exact ⟨_, one rv hv', rfl, fun _ => hput⟩
        · obtain rfl := Option.some.inj hs
          by_cases hl : l = P.p
          · exact ⟨e', .of (f := 1) (by simp only [hl, if_true, execG]), gone hl hR, fun _ => hput⟩
          · exact ⟨_, by simp only [hl, if_false]; exact one rv hv', off hR, fun _ => hput⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hR
          split at hs
          · rename_i hl
            -- the old value of `p`: nobody reads it
            obtain rfl := Option.some.inj hs
            refine ⟨e', .of (f := 1) (by simp only [execG]), ⟨gone hl h1, ?_, h3, h4⟩, fun _ => hput⟩
            show e' P.p = P.at (setL e l v)
            rw [hl, Ptr.at_on (isLoc_val h4 e v) (by simp [setL, h3]), h2]
          · rename_i hl
            split at hs
            · cases hs
            · rename_i hb
              have hb : P.b.isLoc l = false := by simpa using hb
              split at hs
              · rename_i hi
                split at hs
                · rename_i c hc
                  obtain rfl := Option.some.inj hs
                  have hc := SFacts.step_spec hF hc hv
                  refine ⟨setL (setL e' l v) P.p (apply .add (e' P.p) (apply .shiftLeft c P.k)), .of (f := 3) ?_, ⟨?_, ?_, h3, h4⟩, fun _ => hput⟩
                  · have : (setL e' l v) P.p = e' P.p := by simp [setL, Ne.symm hl]
                    have s2 : (Rvalue.binary .add (.loc P.p) (.const (apply .shiftLeft c P.k))).evalG G (setL e' l v) m top =
                        some (apply .add (e' P.p) (apply .shiftLeft c P.k)) := by
                      simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, Operand.val, this]
                    rw [execG]; simp only [hv']
                    rw [execG]; simp only [s2]
                    rw [execG]
                  · intro j hj
                    have := off h1 j hj
                    simp only [setL, hj, if_false] at this ⊢; exact this
                  · show _ = P.at (setL e l v)
                    rw [Ptr.at, isLoc_val hb, show setL e l v P.i = v by simp [setL, hi], hc, hi, step_shift, ← Ptr.at, ← h2]
                    simp [setL]
                · cases hs
              · rename_i hi
                obtain rfl := Option.some.inj hs
                refine ⟨_, one _ ?_, ⟨off h1, ?_, h3, h4⟩, fun _ => hput⟩
                · unfold SFacts.via
                  split
                  · rename_i hp
                    rw [SFacts.isPtr_spec hF hp hv, ← h2]; rfl
                  · split
                    · rename_i c hp
                      rw [SFacts.isNear_spec hF hp hv, ← h2]; rfl
                    · exact hv'
                · show setL e' l v P.p = P.at (setL e l v)
                  rw [Ptr.at_on (isLoc_val hb e v) (by simp [setL, Ne.symm hi]),
                    show setL e' l v P.p = e' P.p by simp [setL, Ne.symm hl], h2]
      · cases hs
    | store w p v =>
      simp only [Stmt.str] at hs
      split at hs
      · rename_i hu
        obtain rfl := Option.some.inj hs
        have ha := hR.agree hu
        have h1 : p.val e' = p.val e := Operand.val_on ha.left
        have h2 : v.val e' = v.val e := Operand.val_on ha.right
        simp only [execG] at h
        split at h
        · rename_i hs; have := fin h; subst this
          exact ⟨e', .of (f := 2) (by simp only [execG, h1, h2, hs, if_true]), hR, fun _ => hF⟩
        · simp at h
      · cases hs
    | call l g args =>
      simp only [Stmt.str] at hs
      split at hs
      · rename_i hu
        obtain rfl := Option.some.inj hs
        simp only [Bool.and_eq_true] at hu
        obtain ⟨hu, hd⟩ := hu
        have hvs := vals_on (hR.agree hu)
        have ha : args.map (·.val e') = args.map (·.val e) := List.map_congr_left hvs
        -- the result's place
        have put : ∀ v, M.Rel P (setL e l v) (setL e' l v) := by
          intro v
          have off : l ≠ P.p → Off P e e' → Off P (setL e l v) (setL e' l v) := fun _ h j hj => by
            by_cases hl : j = l
            · simp [setL, hl]
            · simp [setL, hl, h j hj]
          cases M with
          | skip => cases hR; rfl
          | off => simp only [Mode.dest, bne_iff_ne] at hd; exact off hd hR
          | on =>
            simp only [Mode.dest, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hd
            obtain ⟨⟨d1, d2⟩, d3⟩ := hd
            refine ⟨off d1 hR.1, ?_, hR.2.2⟩
            show setL e' l v P.p = P.at (setL e l v)
            rw [Ptr.at_on (isLoc_val d3 e v) (by simp [setL, Ne.symm d2]),
              show setL e' l v P.p = e' P.p by simp [setL, Ne.symm d1], hR.2.1]
        cases g with
        | foreign g =>
          rw [execG_foreign] at h
          split at h
          · rename_i hs; have := fin h; subst this
            refine ⟨g.put e' l (g.sem (args.map (·.val e)) m).1, .of (f := 2) (by rw [execG_foreign, ha, if_pos hs]; simp only [execG]), ?_, fun _ => ?_⟩
            · unfold Foreign.put; split
              · exact put _
              · exact hR
            · refine SFacts.drop_hold hF fun i hi => ?_
              show Foreign.put g e l _ i = e i
              unfold Foreign.put; split
              · exact setL_other i hi
              · rfl
          · simp at h
        | fn name =>
          simp only [execG] at h
          cases hf : Q.find? (·.name == name) with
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
          cases hc : called (Stmt.takesAddrL fn.body) G (execG (plus G (fn.arrAt (calleeTop top fn.locals (args.length - 6)))) Q f
              (calleeTop top fn.locals (args.length - 6)) fn.body (fun i => if h : i < args.length then args[i].val e' else 0#32)) m with
          | none => rw [hc] at h; simp at h
          | some y =>
          rw [hc] at h
          have hc' := called_more hc
          obtain ⟨r1, e1, m1⟩ := y
          cases r1 with
          | ret v =>
            have := fin h; subst this
            exact ⟨setL e' l v, .callG hf hc' (.of (f := 1) (by simp only [execG])), put v,
              fun _ => SFacts.drop_hold hF (setL_other (v := v))⟩
          | abort =>
            simp only [Option.some.injEq] at h; subst h
            exact ⟨e', .callAbort hf hc', hR, fun h => by simp at h⟩
          | done => simp at h
          | exit d => simp at h
      · cases hs
    | cond o a b =>
      simp only [Stmt.str] at hs
      split at hs
      · rename_i hu
        split at hs
        · rename_i a' Fa b' Fb ha hb
          obtain rfl := Option.some.inj hs
          simp only [execG] at h
          cases hc : execG G Q f top (if o.val e ≠ 0#32 then a else b) e m with
          | none => rw [hc] at h; simp at h
          | some y =>
          rw [hc] at h
          have hy : r = y := by
            obtain ⟨r1, e1, m1⟩ := y
            cases r1 with
            | done => exact fin h
            | _ => simp only [Option.some.injEq] at h; exact h.symm
          subst hy
          have hv := hR.val hu
          have hk := execG_kept G Q _ _ _ _ _ r.1 r.2.1 r.2.2 hc
          have out : ∀ e1, Runs G Q top (if o.val e ≠ 0#32 then a' else b') e' m (r.1, e1, r.2.2) →
              Runs G Q top [.cond o a' b'] e' m (r.1, e1, r.2.2) := by
            intro e1 ⟨f0, h0⟩
            refine .of (f := f0 + 2) ?_
            simp only [execG, hv]
            rw [h0 _ (by omega)]
            obtain ⟨r1, e1, m1⟩ := r
            cases r1 <;> rfl
          by_cases h0 : o.val e ≠ 0#32
          · rw [if_pos h0] at hc hk
            obtain ⟨e1, x1, x2, -⟩ := ih P M _ _ _ _ _ _ _ _ (SFacts.yes_hold hF h0) hR ha hc
            exact ⟨e1, out e1 (by rw [if_pos h0]; exact x1), x2, fun _ =>
              SFacts.drop_hold hF fun i hi => hk i (LSet.has_writes_left hi)⟩
          · rw [if_neg h0] at hc hk
            obtain ⟨e1, x1, x2, -⟩ := ih P M _ _ _ _ _ _ _ _ (SFacts.no_hold hF (Classical.not_not.mp h0)) hR hb hc
            exact ⟨e1, out e1 (by rw [if_neg h0]; exact x1), x2, fun _ =>
              SFacts.drop_hold hF fun i hi => hk i (LSet.has_writes_right hi)⟩
        · cases hs
      · cases hs
    | block b =>
      simp only [Stmt.str] at hs
      split at hs
      · rename_i b' Fb hb
        obtain rfl := Option.some.inj hs
        simp only [execG] at h
        cases hc : execG G Q f top b e m with
        | none => rw [hc] at h; simp at h
        | some y =>
        rw [hc] at h
        obtain ⟨e1', ⟨f0, hs⟩, hR1, -⟩ := ih P M _ _ _ _ _ _ _ _ hF hR hb hc
        have hk : ∀ i, (Stmt.writesL b).has i = false → y.2.1 i = e i :=
          execG_kept G Q _ _ _ _ _ y.1 y.2.1 y.2.2 hc
        obtain ⟨r1, e1, m1⟩ := y
        have hs := hs (f0 + 1) (by omega)
        cases r1 with
        | done => have := fin h; subst this
                  exact ⟨e1', .of (f := f0 + 2) (by simp only [execG, hs]), hR1, fun _ => SFacts.drop_hold hF hk⟩
        | exit d => cases d with
          | zero => have := fin h; subst this
                    exact ⟨e1', .of (f := f0 + 2) (by simp only [execG, hs]), hR1, fun _ => SFacts.drop_hold hF hk⟩
          | succ d => simp only [Option.some.injEq] at h; subst h
                      exact ⟨e1', .of (f := f0 + 2) (by simp only [execG, hs]), hR1, fun h => by simp at h⟩
        | _ => simp only [Option.some.injEq] at h; subst h
               exact ⟨e1', .of (f := f0 + 2) (by simp only [execG, hs]), hR1, fun h => by simp at h⟩
      · cases hs
    | loop b =>
      have main : ∀ (M : Mode) b' Fb, Stmt.strL P M (F.drop (Stmt.writesL b)) b = some (b', Fb) → ∀ f0, f0 ≤ f + 1 →
          ∀ e e' m, (F.drop (Stmt.writesL b)).Hold e → M.Rel P e e' → execG G Q f0 top [.loop b] e m = some r →
          ∃ e1, Runs G Q top [.loop b'] e' m (r.1, e1, r.2.2) ∧ M.Rel P r.2.1 e1 ∧ r.1 ≠ .done := by
        intro M b' Fb hb f0
        induction f0 with
        | zero => intro _ e e' m _ _ h; simp [execG] at h
        | succ f0 ihl =>
        intro hle e e' m hD hR h
        simp only [execG] at h
        cases hc : execG G Q f0 top b e m with
        | none => rw [hc] at h; simp at h
        | some y =>
        rw [hc] at h
        obtain ⟨e1', ⟨f1, hs⟩, hR1, -⟩ := IH f0 (by omega) P M _ _ _ _ _ _ _ _ hD hR hb hc
        have hk : ∀ i, (Stmt.writesL b).has i = false → y.2.1 i = e i :=
          execG_kept G Q _ _ _ _ _ y.1 y.2.1 y.2.2 hc
        obtain ⟨r1, e1, m1⟩ := y
        have again : execG G Q f0 top [.loop b] e1 m1 = some r →
            ∃ e2, Runs G Q top [.loop b'] e1' m1 (r.1, e2, r.2.2) ∧ M.Rel P r.2.1 e2 ∧ r.1 ≠ .done := by
          refine ihl (by omega) _ _ _ ?_ hR1
          intro x hx
          have hx' := hx
          simp only [SFacts.drop, List.mem_filter] at hx'
          exact SFact.holds_on (fun i hi => (hk i (LSet.disj_spec hx'.2 hi)).symm) (hD x hx)
        cases r1 with
        | done =>
          obtain ⟨e2, ⟨f2, h1⟩, h2, h3⟩ := again h
          exact ⟨e2, .of (f := f1 + f2 + 1) (by simp only [execG, hs (f1 + f2) (by omega)]; exact h1 _ (by omega)), h2, h3⟩
        | exit d => cases d with
          | zero =>
            obtain ⟨e2, ⟨f2, h1⟩, h2, h3⟩ := again h
            exact ⟨e2, .of (f := f1 + f2 + 1) (by simp only [execG, hs (f1 + f2) (by omega)]; exact h1 _ (by omega)), h2, h3⟩
          | succ d => simp only [Option.some.injEq] at h; subst h
                      exact ⟨e1', .of (f := f1 + 1) (by simp only [execG, hs f1 (Nat.le_refl _)]), hR1, by simp⟩
        | _ => simp only [Option.some.injEq] at h; subst h
               exact ⟨e1', .of (f := f1 + 1) (by simp only [execG, hs f1 (Nat.le_refl _)]), hR1, by simp⟩
      have hD : (F.drop (Stmt.writesL b)).Hold e := SFacts.drop_hold hF fun _ _ => rfl
      simp only [Stmt.str] at hs
      split at hs
      · rename_i b' Fb hb
        obtain rfl := Option.some.inj hs
        split at hb
        · rename_i hc
          obtain ⟨rfl, h1, h2, -⟩ := hc
          -- the two assignments in front of the loop
          have hR : Off P e e' := hR
          let e2 := setL e' P.p (P.at e)
          have hb' : ∀ v, P.b.val (setL e' P.p v) = P.b.val e := fun v => by
            rw [isLoc_val h2]
            exact Operand.val_on fun i hi => hR i (by rintro rfl; unfold Operand.isLoc at h2; rw [h2] at hi; cases hi)
          have hR2 : Mode.on.Rel P e e2 := ⟨fun j hj => by simp [e2, setL, hj, hR j hj], by simp [e2, setL], h1, h2⟩
          obtain ⟨e1, ⟨f1, x1⟩, x2, x3⟩ := main .on b' Fb hb (f + 1) (Nat.le_refl _) e e2 m hD hR2 h
          refine ⟨e1, .append (P.init_runs G Q top hb' (hR _ h1) h1 h2) ⟨f1, x1⟩, x2.1, fun hd => absurd hd x3⟩
        · cases hb
      · split at hs
        · rename_i b' Fb hb
          obtain rfl := Option.some.inj hs
          obtain ⟨e1, x1, x2, x3⟩ := main M b' Fb hb (f + 1) (Nat.le_refl _) e e' m hD hR h
          exact ⟨e1, x1, x2, fun hd => absurd hd x3⟩
        · cases hs
    | exit d =>
      simp only [execG, Option.some.injEq] at h; subst h
      simp only [Stmt.str, Option.some.injEq] at hs; subst hs
      exact ⟨e', .of (f := 1) (by simp only [execG]), hR, fun h => by simp at h⟩
    | ret o =>
      simp only [execG, Option.some.injEq] at h; subst h
      simp only [Stmt.str] at hs
      split at hs
      · rename_i hu
        obtain rfl := Option.some.inj hs
        exact ⟨e', .of (f := 1) (by simp only [execG, hR.val hu]), hR, fun h => by simp at h⟩
      · cases hs
    | abort =>
      simp only [execG, Option.some.injEq] at h; subst h
      simp only [Stmt.str, Option.some.injEq] at hs; subst hs
      exact ⟨e', .of (f := 1) (by simp only [execG]), hR, fun h => by simp at h⟩
  simp only [Stmt.strL] at hs
  split at hs
  · rename_i s' F1 hs1
    split at hs
    · rename_i r' F2 hs2
      obtain rfl := Option.some.inj hs
      rcases execG_cons h with ⟨e1, m1, h1, f', hf, h2⟩ | ⟨h1, hr⟩
      · obtain ⟨e1', x1, x2, x3⟩ := step _ _ hs1 h1
        obtain ⟨e2', y1, y2, y3⟩ := IH f' hf P M _ _ _ _ _ _ _ _ (x3 rfl) x2 hs2 h2
        exact ⟨e2', x1.append y1, y2, y3⟩
      · obtain ⟨e1', x1, x2, -⟩ := step _ _ hs1 h1
        exact ⟨e1', x1.early hr, x2, fun hd => absurd hd hr⟩
    · cases hs
  · cases hs

/-! ## The pass -/

mutual
theorem Stmt.str_skip (P : Ptr) : ∀ (s : Stmt) (F : SFacts), ∃ F', s.str P .skip F = some ([s], F')
  | .assign _ _, _ | .store _ _ _, _ | .call _ _ _, _ | .ret _, _ | .exit _, _ | .abort, _ =>
    ⟨_, by simp only [Stmt.str, Mode.free, Mode.dest, decide_true, Bool.true_or, Bool.true_and, if_true]; rfl⟩
  | .cond o a b, F => by
    obtain ⟨x, hx⟩ := Stmt.strL_skip P a (F.yes o)
    obtain ⟨y, hy⟩ := Stmt.strL_skip P b (F.no o)
    exact ⟨_, by simp only [Stmt.str, Mode.free, decide_true, Bool.true_or, if_true, hx, hy]; rfl⟩
  | .block b, F => by
    obtain ⟨x, hx⟩ := Stmt.strL_skip P b F
    exact ⟨_, by simp only [Stmt.str, hx]; rfl⟩
  | .loop b, F => by
    obtain ⟨x, hx⟩ := Stmt.strL_skip P b (F.drop (Stmt.writesL b))
    exact ⟨[], by simp [Stmt.str, hx]⟩
theorem Stmt.strL_skip (P : Ptr) : ∀ (ss : List Stmt) (F : SFacts), ∃ F', Stmt.strL P .skip F ss = some (ss, F')
  | [], F => ⟨F, rfl⟩
  | s :: r, F => by
    obtain ⟨x, hx⟩ := Stmt.str_skip P s F
    obtain ⟨y, hy⟩ := Stmt.strL_skip P r x
    exact ⟨y, by simp [Stmt.strL, hx, hy]⟩
end

/-- One address in one function; the function as it is if there is none, or if it does not fit. -/
def Fn.str (c : Option Ptr) (f : Fn) : Fn := match c with
  | some P => match Stmt.strL P .off [] f.body with
    | some o => { f with body := o.1 }
    | none => f
  | none => f

theorem Fn.str_spec (c : Option Ptr) (f : Fn) :
    ∃ P M out, M ≠ .on ∧ Stmt.strL P M [] f.body = some out ∧ (f.str c).body = out.1 := by
  obtain ⟨F, h⟩ := Stmt.strL_skip ⟨0, 0, .const 0#32, 0#32, 0#32, false⟩ f.body []
  unfold Fn.str
  split
  · split
    · rename_i o ho; exact ⟨_, .off, o, by simp, ho, rfl⟩
    · exact ⟨_, .skip, _, by simp, h, rfl⟩
  · exact ⟨_, .skip, _, by simp, h, rfl⟩

theorem Fn.str_kept (c : Option Ptr) (f : Fn) : (f.str c).name = f.name ∧ (f.str c).params = f.params ∧ (f.str c).locals = f.locals := by
  unfold Fn.str; split
  · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- The program with one address in each function that `c` names one for. -/
def Program.strideOnce (c : Fn → Option Ptr) (P : Program) : Program := P.map fun f => f.keep (f.str (c f))

/-- **The pass keeps every run of a call**, whatever `c` chooses. -/
theorem strideOnce_exec (c : Fn → Option Ptr) (G : Nat → Bool) (P : Program) (f top l : Nat) (g : Callee) (args : List Operand)
    (e : Nat → Word) (m : Nat → Half) (r : Res × (Nat → Word) × (Nat → Half))
    (h : execG G P f top [.call l g args] e m = some r) :
    ∃ f', execG G (P.strideOnce c) f' top [.call l g args] e m = some r := by
  obtain ⟨f0, x⟩ := prog_pass (F := fun f => f.keep (f.str (c f))) (K := fun _ => True) (fun _ => Fn.keep_name _ _)
    (fun _ => Fn.keeps_keep _ _) (fun _ _ _ _ => trivial) false (by simp) (fun g G top e m x _ _ hx => Fn.keep_cases
      (C := fun g => ∃ e1, Runs G (P.map fun f => f.keep (f.str (c f))) top g.body e m (x.1, e1, x.2.2)) ⟨x.2.1, hx⟩ fun _ => by
        obtain ⟨k, hx⟩ := hx
        obtain ⟨S, M, out, hM, h1, h2⟩ := Fn.str_spec (c g) g
        obtain ⟨e1, h3, -, -⟩ := str_exec G k S M [] top g.body out e e m x (SFacts.hold_nil e) (Mode.Rel.refl hM e) h1 (hx k (Nat.le_refl _))
        exact ⟨e1, by rw [h2]; exact h3⟩) f G top _ e m r trivial (by simp) h
  exact ⟨f0, x f0 (Nat.le_refl _)⟩

/-- The addresses `cs`, one after the other, each in the function named with it. -/
def Program.strideBy (cs : List (String × Ptr)) (P : Program) : Program :=
  cs.foldl (fun P (n, p) => P.strideOnce fun f => if f.name == n then some p else none) P

/-! The choice of the addresses: nothing here is trusted. -/

mutual
def Stmt.reads : Stmt → LSet
  | .assign _ rv => rv.uses
  | .store _ p v => p.uses ||| v.uses
  | .call _ _ args => _root_.Vspa.Backend.Mir.usesL args
  | .cond o a b => o.uses ||| Stmt.readsL a ||| Stmt.readsL b
  | .block b | .loop b => Stmt.readsL b
  | .ret o => o.uses
  | _ => 0
def Stmt.readsL : List Stmt → LSet
  | [] => 0
  | s :: r => s.reads ||| Stmt.readsL r
end

mutual
/-- The locals that calls write. -/
def Stmt.dests : Stmt → LSet
  | .call l _ _ => LSet.one l
  | .cond _ a b => Stmt.destsL a ||| Stmt.destsL b
  | .block b | .loop b => Stmt.destsL b
  | _ => 0
def Stmt.destsL : List Stmt → LSet
  | [] => 0
  | s :: r => s.dests ||| Stmt.destsL r
end

mutual
/-- Every index, base, shift and distance in a loop, those of inner loops first. -/
def Stmt.addrs (F : SFacts) : Stmt → List (Nat × Operand × Word × Word) × SFacts
  | .assign l rv => (match rv with
      | .binary .add b (.loc t) => F.flatMap fun
        | (l', .is (.binary .shiftLeft (.loc j) (.const k))) => if l' = t then (j, b, k, 0#32) :: F.filterMap fun
            | (l, .is (.binary .add (.loc i) (.const c))) => if l = j then some (i, b, k, c) else none
            | (l, .is (.binary .subtract (.loc i) (.const c))) => if l = j then some (i, b, k, 0#32 - c) else none
            | _ => none
          else []
        | _ => []
      | _ => [], F.put l rv)
  | .call l _ _ => ([], F.drop (LSet.one l))
  | .cond o a b => ((Stmt.addrsL (F.yes o) a).1 ++ (Stmt.addrsL (F.no o) b).1, F.drop (Stmt.writesL a ||| Stmt.writesL b))
  | .block b => ((Stmt.addrsL F b).1, F.drop (Stmt.writesL b))
  | .loop b => ((Stmt.addrsL (F.drop (Stmt.writesL b)) b).1, [])
  | _ => ([], F)
def Stmt.addrsL (F : SFacts) : List Stmt → List (Nat × Operand × Word × Word) × SFacts
  | [] => ([], F)
  | s :: r => let (x, F1) := s.addrs F; let (y, F2) := Stmt.addrsL F1 r; (x ++ y, F2)
end

mutual
def Stmt.inLoops : Stmt → List (Nat × Operand × Word × Word)
  | .cond _ a b => Stmt.inLoopsL a ++ Stmt.inLoopsL b
  | .block b => Stmt.inLoopsL b
  | .loop b => Stmt.inLoopsL b ++ (Stmt.addrsL [] b).1
  | _ => []
def Stmt.inLoopsL : List Stmt → List (Nat × Operand × Word × Word)
  | [] => []
  | s :: r => s.inLoops ++ Stmt.inLoopsL r
end

/-- The next address of the function that a loop can step, in a local that nothing reads. In a function with stack arrays it has to be one
that is written: the others may be words of an array. -/
def Fn.nextPtr (f : Fn) : Option Ptr := do
  let used := Stmt.readsL f.body ||| Stmt.destsL f.body
  let p ← (List.range f.locals).find? fun l => ((Stmt.writesL f.body).has l || !Stmt.takesAddrL f.body) && !used.has l && f.params ≤ l
  let all := (Stmt.inLoopsL f.body).eraseDups
  all.findSome? fun (i, b, k, d) => do
    -- three or more addresses at fixed distances: one pointer at the lowest, the others stand in the ops (`[aB+n]`)
    let ds := all.filterMap fun (i', b', k', d') => if i' = i ∧ b' = b ∧ k' = k then some d'.toInt else none
    let lo := ds.foldl min d.toInt
    let wide := ds.length ≥ 3 && (k == 1#32 || k == 2#32) && ds.all fun x => (x - lo) * 2 ^ k.toNat < 256
    let P : Ptr := ⟨p, i, b, k, if wide then BitVec.ofInt 32 lo else d, wide⟩
    let o ← Stmt.strL P .off [] f.body
    -- it is used somewhere
    if (Stmt.readsL o.1).has p then some P else none

/-- The addresses to step, at most `n` in a function. -/
def Fn.ptrs : Nat → Fn → List Ptr
  | 0, _ => []
  | n + 1, f => match f.nextPtr with
    | some p => p :: Fn.ptrs n (f.str (some p))
    | none => []

def Program.ptrs (P : Program) : List (String × Ptr) := P.flatMap fun f => (f.ptrs 32).map (f.name, ·)

def Program.stride (P : Program) : Program := P.strideBy P.ptrs

end Vspa.Backend.Mir
