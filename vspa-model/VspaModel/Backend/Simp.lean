/-
Simplifying MIR with what is known of its locals (docs/BACKEND.md), a MIR → MIR pass after
`Program.fill`. `FromRattle` names every intermediate value and checks every index and every sum, often
the same one twice. The pass walks forward with facts (`SFact`): a local is a constant, a copy of another
local, the value of an expression, or below a bound. With them it

* reads the original in place of a copy, and the constant in place of a local that holds it;
* computes constant expressions, and takes a value that a local already holds from there;
* decides comparisons from known bounds: `i < n` after the loop's own test, no overflow in `i + 1` where
  `i < n`, `n - i ≥ 1` where `i < n`;
* tests a product `x * c` for overflow by `x ≤ (2^32 - 1) / c`, where Rattle divides the product again;
* puts only the side of a decided `cond` in its place.

Every assignment stays, so all locals keep their values: `simp_exec` says what `fill_exec` says. The
assignments that nobody reads any more cost nothing in functions whose locals have homes (`Alloc.dead`).
-/
import VspaModel.Backend.ProgPass
import VspaModel.Backend.LiveSound

namespace Vspa.Backend.Mir

open Vspa.Backend

deriving instance DecidableEq for Operand, Rvalue

/-! ## Facts -/

inductive SFact where
  /-- The local has the value of this expression, which reads no memory. -/
  | is (rv : Rvalue)
  /-- The local is below this operand (unsigned). -/
  | below (y : Operand)

abbrev SFacts := List (Nat × SFact)

def SFact.uses : SFact → LSet
  | .is rv => rv.uses
  | .below y => y.uses

/-- The value of an expression that reads no memory. -/
def Rvalue.pureVal (e : Nat → Word) : Rvalue → Option Word
  | .use o => some (o.val e)
  | .unary op o => some (applyUnary op (o.val e))
  | .binary op a b => if canApplyB op (b.val e) then some (apply op (a.val e) (b.val e)) else none
  | _ => none

def SFact.Holds (e : Nat → Word) (l : Nat) : SFact → Prop
  | .is rv => rv.pureVal e = some (e l)
  | .below y => (e l).ult (y.val e) = true

def SFacts.Hold (F : SFacts) (e : Nat → Word) : Prop := ∀ x ∈ F, x.2.Holds e x.1

/-- The facts that name no local of `W`. -/
def SFacts.drop (F : SFacts) (W : LSet) : SFacts :=
  F.filter fun x => LSet.disj (LSet.one x.1 ||| x.2.uses) W

/-! ## Values -/

/-- The constant or the original that local `i` is known to equal. -/
def SFacts.origin (F : SFacts) (i : Nat) : Option Operand := F.findSome? fun
  | (l, .is (.use o)) => if l = i then some o else none
  | _ => none

def SFacts.sub (F : SFacts) : Operand → Operand
  | .const v => .const v
  | .loc i => (F.origin i).getD (.loc i)

def Rvalue.subst (F : SFacts) : Rvalue → Rvalue
  | .use o => .use (F.sub o)
  | .unary op o => .unary op (F.sub o)
  | .binary op a b => .binary op (F.sub a) (F.sub b)
  | .load w p => .load w (F.sub p)
  | .elem b i => .elem (F.sub b) (F.sub i)
  | .elemH x b i => .elemH x (F.sub b) (F.sub i)
  | .addrOf l => .addrOf l

def boundLe : Operand → Operand → Bool
  | .const a, .const b => a.ule b
  | x, y => x == y

/-- `x < y` is known. -/
def SFacts.isBelow (F : SFacts) (x y : Operand) : Bool := F.any fun
  | (l, .below z) => x == .loc l && boundLe z y
  | _ => false

/-- `x < y` is known to be false: `y` is 0; `x` is `y + 1` with `y` below something; or `y` is 1 and
`x` is a difference `n - i` with `i < n`. -/
def SFacts.notBelow (F : SFacts) (x y : Operand) : Bool :=
  y == .const 0#32 || F.any fun
    | (l, .is (.binary .add a (.const c))) => x == .loc l && a == y && c == 1#32 &&
        F.any fun | (l', .below _) => y == .loc l' | _ => false
    | (l, .is (.binary .subtract n i)) => x == .loc l && y == .const 1#32 && F.isBelow i n
    | _ => false

/-- A constant on the left goes to the right, where the operator commutes. -/
def swapConst : Rvalue → Rvalue
  | .binary op (.const a) (.loc i) => match op with
    | .add | .multiply | .and | .or | .xor => .binary op (.loc i) (.const a)
    | _ => .binary op (.const a) (.loc i)
  | rv => rv

/-- A local that holds the value of `rv` already. -/
def SFacts.held (F : SFacts) (rv : Rvalue) : Option Nat := F.findSome? fun
  | (l, .is rv') => if rv' = rv then some l else none
  | _ => none

def SFacts.fold (F : SFacts) (rv : Rvalue) : Rvalue := match rv with
  | .use _ | .load .. | .elem .. | .elemH .. | .addrOf _ => rv
  | .unary op (.const a) => .use (.const (applyUnary op a))
  | .binary op a b =>
    let known : Option Word := match op, a, b with
      | op, .const x, .const y => if canApplyB op y then some (apply op x y) else none
      | .isBelow, a, b => if F.isBelow a b then some 1#32 else if F.notBelow a b then some 0#32 else none
      | _, _, _ => none
    match known with
    | some v => .use (.const v)
    | none => match F.held (.binary op a b) with
      | some l => .use (F.sub (.loc l))
      | none => .binary op a b
  | .unary op o => match F.held (.unary op o) with
    | some l => .use (F.sub (.loc l))
    | none => .unary op o

/-- The largest `x` for which `x * c` does not overflow, plus 1. -/
def mulBound (c : Word) : Word := BitVec.ofNat 32 ((2 ^ 32 - 1) / c.toNat + 1)

/-- `x * c / x = c` and `x * c / c = x` ask whether `x * c` overflows; a comparison answers that without a division. -/
def SFacts.mulCheck (F : SFacts) (rv : Rvalue) : Rvalue := match rv with
  | .binary .isEqual (.loc d) y => match F.findSome? (fun
      | (l, .is (.binary .divide (.loc t) z)) => if l = d then some (t, z) else none
      | _ => none) with
    | none => rv
    | some (t, z) => match F.findSome? (fun
        | (l, .is (.binary .multiply x (.const c))) => if l = t ∧ 2 ≤ c.toNat ∧ (z = x ∧ y = .const c ∨ z = .const c ∧ y = x) then some (x, c) else none
        | _ => none) with
      | some (x, c) => .binary .isBelow x (.const (mulBound c))
      | none => rv
  | _ => rv

/-- The value of an assignment, simplified. -/
def SFacts.norm (F : SFacts) (rv : Rvalue) : Rvalue := F.fold (F.mulCheck (swapConst (rv.subst F)))

/-- The facts after `l := rv`. -/
def SFacts.put (F : SFacts) (l : Nat) (rv : Rvalue) : SFacts :=
  let F' := F.drop (LSet.one l)
  match rv with
  | .load .. | .elem .. | .elemH .. | .addrOf _ => F'
  | _ => if rv.uses.has l then F' else (l, .is rv) :: F'

def isTest : Binary → Bool
  | .isEqual | .isBelow | .isLess => true
  | _ => false

/-- What a `cond` on `o` adds on its first side. -/
def SFacts.yes (F : SFacts) : Operand → SFacts
  | .const _ => F
  | .loc t => (F.flatMap fun
      | (l, .is (.binary op a b)) => if l = t && isTest op then
          (t, .is (.use (.const 1#32))) :: match op, a with
            | .isBelow, .loc i => [(i, .below b)]
            | _, _ => []
        else []
      | _ => []) ++ F

/-- And on its second. -/
def SFacts.no (F : SFacts) : Operand → SFacts
  | .const _ => F
  | .loc t => (t, .is (.use (.const 0#32))) :: F

/-! ## Statements -/

mutual
/-- The locals that a statement may write. -/
def Stmt.writes : Stmt → LSet
  | .assign l _ | .call l _ _ => LSet.one l
  | .cond _ a b => Stmt.writesL a ||| Stmt.writesL b
  | .block b | .loop b => Stmt.writesL b
  | _ => 0
def Stmt.writesL : List Stmt → LSet
  | [] => 0
  | s :: r => s.writes ||| Stmt.writesL r
end

/-- Whether control can come out at the end of a list. -/
def falls : List Stmt → Bool
  | [] => true
  | [.exit _] | [.ret _] | [.abort] => false
  | _ :: r => falls r

mutual
/-- Whether an `exit` leaves for level `d` (0: the innermost `block` or `loop` around the statement). -/
def Stmt.exits (d : Nat) : Stmt → Bool
  | .exit n => Nat.beq n d
  | .cond _ a b => Stmt.exitsL d a || Stmt.exitsL d b
  | .block b | .loop b => Stmt.exitsL (d + 1) b
  | _ => false
def Stmt.exitsL (d : Nat) : List Stmt → Bool
  | [] => false
  | s :: r => s.exits d || Stmt.exitsL d r
end

mutual
/-- The statement without the `block` at level `k` around it. -/
def Stmt.lower (k : Nat) : Stmt → Stmt
  | .exit n => .exit (if Nat.blt k n then n - 1 else n)
  | .cond o a b => .cond o (Stmt.lowerL k a) (Stmt.lowerL k b)
  | .block b => .block (Stmt.lowerL (k + 1) b)
  | .loop b => .loop (Stmt.lowerL (k + 1) b)
  | s => s
def Stmt.lowerL (k : Nat) : List Stmt → List Stmt
  | [] => []
  | s :: r => s.lower k :: Stmt.lowerL k r
end

/-- The list before the `exit 0` at its end. -/
def beforeExit : List Stmt → Option (List Stmt)
  | [] => none
  | [.exit 0] => some []
  | s :: r => (beforeExit r).map (s :: ·)

/-- `s` and `r` behind it. A side of a `cond` that ends with `exit 0` does not need it if `r` goes to the end of the other side. -/
def intoCond (s : Stmt) (r : List Stmt) : List Stmt := match s with
  | .cond o a b => match beforeExit b with
    | some b' => [.cond o (a ++ r) b']
    | none => match beforeExit a with
      | some a' => [.cond o a' (b ++ r)]
      | none => .cond o a b :: r
  | s => s :: r

/-- `s :: r` from the parts: `s'` is `s` as the last statement, `r'` is the rest. -/
def endCons (s s' : Stmt) (r r' : List Stmt) : List Stmt := match r with
  | [] => match s with
    | .exit 0 => []
    | _ => [s']
  | _ :: _ => intoCond s r'

mutual
/-- The last statement of such a list. -/
def Stmt.dropEnd : Stmt → Stmt
  | .cond o a b => .cond o (dropEnd a) (dropEnd b)
  | s => s
/-- The body of a `block`, where an `exit 0` goes to the end: without those that are not needed for that. -/
def dropEnd : List Stmt → List Stmt
  | [] => []
  | s :: r => endCons s s.dropEnd r (dropEnd r)
end

/-- `block b`; only `b`, if nothing leaves the block from inside. -/
def unblock (b : List Stmt) : List Stmt :=
  if Stmt.exitsL 0 (dropEnd b) then [.block b] else Stmt.lowerL 0 (dropEnd b)

/-- `cond o a b`. The code behind a branch that does not come out at its end goes behind the `cond`: that saves the jump around it, and
nobody jumps to a place where nothing is left to do. -/
def splitCond (o : Operand) (a b : List Stmt) : List Stmt :=
  if !b.isEmpty && !falls a then .cond o a [] :: b
  else if !a.isEmpty && !falls b then .cond o [] b :: a
  else [.cond o a b]

/-- What a caller of the simplifier adds (Unroll.lean): another form of the value that goes to a local, and another form of a loop; both get what
is known there. The simplifier goes on with the form that `norm` gives, and writes that of `rv`. -/
structure SimpWith where
  norm : SFacts → Rvalue → Rvalue := fun _ rv => rv
  rv : SFacts → Nat → Rvalue → Rvalue := fun _ _ rv => rv
  loop : SFacts → List Stmt → List Stmt := fun _ b => [.loop b]

mutual
/-- The simplified statement, and what is known after it. -/
def Stmt.simp (H : SimpWith) (F : SFacts) : Stmt → List Stmt × SFacts
  | .assign l rv => let rv := H.norm F (F.norm rv); ([.assign l (H.rv F l rv)], F.put l rv)
  | .store w p v => ([.store w (F.sub p) (F.sub v)], F)
  | .call l f args => ([.call l f (args.map F.sub)], F.drop (LSet.one l))
  | .cond o a b => match F.sub o with
    | .const k => if k ≠ 0#32 then Stmt.simpL H F a else Stmt.simpL H F b
    | .loc t =>
      let (a', Fa) := Stmt.simpL H (F.yes (.loc t)) a
      let (b', Fb) := Stmt.simpL H (F.no (.loc t)) b
      (splitCond (.loc t) a' b', if !falls b then Fa else if !falls a then Fb
        else F.drop (Stmt.writesL a ||| Stmt.writesL b))
  | .block b =>
    let (b', Fb) := Stmt.simpL H F b
    (unblock b', if Stmt.exitsL 0 b' then F.drop (Stmt.writesL b) else Fb)
  | .loop b => (H.loop F (Stmt.simpL H (F.drop (Stmt.writesL b)) b).1, [])
  | .ret o => ([.ret (F.sub o)], [])
  | .exit d => ([.exit d], [])
  | .abort => ([.abort], [])
def Stmt.simpL (H : SimpWith) (F : SFacts) : List Stmt → List Stmt × SFacts
  | [] => ([], F)
  | s :: r =>
    let (s', F1) := s.simp H F
    if falls s' then
      let (r', F2) := Stmt.simpL H F1 r
      (s' ++ r', F2)
    else (s', F1)
end

def Fn.simpWith (H : SimpWith) (f : Fn) : Fn := f.keep { f with body := (Stmt.simpL H [] f.body).1 }
def Program.simpWith (H : SimpWith) (P : Program) : Program := P.map (Fn.simpWith H)
def Fn.simp (f : Fn) : Fn := f.simpWith {}
def Program.simp (P : Program) : Program := P.map Fn.simp

/-! ## Facts are sound -/

theorem LSet.has_writes_left {S T : LSet} {i : Nat} (h : LSet.has (S ||| T) i = false) : S.has i = false := by
  rw [LSet.has_or, Bool.or_eq_false_iff] at h; exact h.1
theorem LSet.has_writes_right {S T : LSet} {i : Nat} (h : LSet.has (S ||| T) i = false) : T.has i = false := by
  rw [LSet.has_or, Bool.or_eq_false_iff] at h; exact h.2

theorem Rvalue.pureVal_on {rv : Rvalue} {e e' : Nat → Word} (h : AgreeOn rv.uses e e') :
    rv.pureVal e = rv.pureVal e' := by
  cases rv with
  | use o => simp [Rvalue.pureVal, Operand.val_on (o := o) h]
  | unary op o => simp [Rvalue.pureVal, Operand.val_on (o := o) h]
  | binary op a b =>
    simp only [Rvalue.uses] at h
    simp [Rvalue.pureVal, Operand.val_on h.left, Operand.val_on h.right]
  | load w p => rfl
  | elem b i => rfl
  | elemH x b i => rfl
  | addrOf l => rfl

theorem SFact.holds_on {x : SFact} {l : Nat} {e e' : Nat → Word} (h : AgreeOn (LSet.one l ||| x.uses) e e')
    (hx : x.Holds e l) : x.Holds e' l := by
  have hl : e l = e' l := h.left l (by simp [LSet.has_one])
  cases x with
  | is rv => simp only [SFact.Holds] at hx ⊢; rw [← Rvalue.pureVal_on h.right, ← hl]; exact hx
  | below y => simp only [SFact.Holds] at hx ⊢; rw [← Operand.val_on (o := y) h.right, ← hl]; exact hx

/-- Facts that name nothing of `W` survive any change of `W`. -/
theorem SFacts.drop_hold {F : SFacts} {e e' : Nat → Word} {W : LSet} (h : F.Hold e)
    (hW : ∀ i, W.has i = false → e' i = e i) : (F.drop W).Hold e' := by
  intro x hx
  simp only [SFacts.drop, List.mem_filter] at hx
  exact SFact.holds_on (fun i hi => (hW i (LSet.disj_spec hx.2 hi)).symm) (h x hx.1)

theorem SFacts.sub_val {F : SFacts} {e : Nat → Word} (h : F.Hold e) (o : Operand) :
    (F.sub o).val e = o.val e := by
  cases o with
  | const v => rfl
  | loc i =>
    show ((F.origin i).getD (.loc i)).val e = e i
    cases hf : F.origin i with
    | none => rfl
    | some o' =>
      obtain ⟨⟨l, fx⟩, hx, hs⟩ := List.exists_of_findSome?_eq_some hf
      have := h _ hx
      cases fx with
      | below y => simp at hs
      | is rv =>
        cases rv <;> simp at hs
        obtain ⟨rfl, rfl⟩ := hs
        simpa only [SFact.Holds, Rvalue.pureVal, Option.some.injEq, Option.getD_some] using this

theorem Rvalue.evalG_subst {F : SFacts} {e : Nat → Word} (h : F.Hold e) (G : Nat → Bool) (m : Nat → Half)
    (top : Nat) (rv : Rvalue) : (rv.subst F).evalG G e m top = rv.evalG G e m top := by
  cases rv with
  | load w p => cases w <;> simp [Rvalue.subst, Rvalue.evalG, Rvalue.eval, SFacts.sub_val h]
  | _ => simp [Rvalue.subst, Rvalue.evalG, Rvalue.eval, SFacts.sub_val h]

theorem Rvalue.evalG_swap (G : Nat → Bool) (e : Nat → Word) (m : Nat → Half) (top : Nat) (rv : Rvalue) :
    (swapConst rv).evalG G e m top = rv.evalG G e m top := by
  unfold swapConst
  split
  · split <;> simp [Rvalue.evalG, Rvalue.eval, canApplyB, apply, BitVec.add_comm, BitVec.mul_comm,
      BitVec.and_comm, BitVec.or_comm, BitVec.xor_comm]
  · rfl

/-- An expression that reads no memory. -/
def Rvalue.isPure : Rvalue → Bool
  | .load .. | .elem .. | .elemH .. | .addrOf _ => false
  | _ => true

theorem Rvalue.evalG_pure {G : Nat → Bool} {e : Nat → Word} {m : Nat → Half} {top : Nat} {rv : Rvalue}
    (h : rv.isPure = true) : rv.evalG G e m top = rv.pureVal e := by
  cases rv <;> simp_all [Rvalue.isPure, Rvalue.evalG, Rvalue.eval, Rvalue.pureVal]

theorem boundLe_spec {a b : Operand} {e : Nat → Word} {x : Word} (h : boundLe a b = true)
    (hx : x.ult (a.val e) = true) : x.ult (b.val e) = true := by
  unfold boundLe at h
  split at h
  · simp only [Operand.val] at hx ⊢
    simp only [BitVec.ule, BitVec.ult, decide_eq_true_eq] at *; omega
  · rw [beq_iff_eq] at h; subst h; exact hx

theorem SFacts.isBelow_spec {F : SFacts} {e : Nat → Word} (h : F.Hold e) {x y : Operand}
    (hb : F.isBelow x y = true) : (x.val e).ult (y.val e) = true := by
  simp only [SFacts.isBelow, List.any_eq_true] at hb
  obtain ⟨⟨l, fx⟩, hx, hb⟩ := hb
  have := h _ hx
  cases fx with
  | is rv => simp at hb
  | below z =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    obtain ⟨rfl, hb⟩ := hb
    exact boundLe_spec hb this

theorem SFacts.notBelow_spec {F : SFacts} {e : Nat → Word} (h : F.Hold e) {x y : Operand}
    (hb : F.notBelow x y = true) : (x.val e).ult (y.val e) = false := by
  simp only [SFacts.notBelow, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hb
  rcases hb with rfl | ⟨⟨l, fx⟩, hx, hb⟩
  · simp [Operand.val, BitVec.ult]
  · have hv := h _ hx
    split at hb
    · rename_i a c heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hb
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, ⟨l', fy⟩, hy, hl⟩ := hb
      have hy := h _ hy
      cases fy with
      | is rv => simp at hl
      | below z =>
        simp only [beq_iff_eq] at hl
        subst hl
        simp only [SFact.Holds, Rvalue.pureVal, canApplyB, if_true, apply, Option.some.injEq, Operand.val] at hv hy ⊢
        rw [← hv]
        simp only [BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not, BitVec.toNat_add] at *
        have := (z.val e).isLt
        have h1 : (1#32).toNat = 1 := rfl
        rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
    · rename_i n i heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      obtain ⟨⟨rfl, rfl⟩, hi⟩ := hb
      have hi := SFacts.isBelow_spec h hi
      simp only [SFact.Holds, Rvalue.pureVal, canApplyB, if_true, apply, Option.some.injEq] at hv
      simp only [Operand.val] at hv hi ⊢
      rw [← hv]
      simp only [BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not, BitVec.toNat_sub] at *
      have h1 : (1#32).toNat = 1 := rfl
      omega
    · simp at hb

theorem SFacts.held_spec {F : SFacts} {e : Nat → Word} (h : F.Hold e) {rv : Rvalue} {l : Nat}
    (hl : F.held rv = some l) : rv.pureVal e = some (e l) := by
  obtain ⟨⟨l', fx⟩, hx, hs⟩ := List.exists_of_findSome?_eq_some hl
  have := h _ hx
  cases fx with
  | below y => simp at hs
  | is rv' =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact this

theorem SFacts.fold_val {F : SFacts} {e : Nat → Word} (h : F.Hold e) {G : Nat → Bool} {m : Nat → Half}
    {top : Nat} {rv : Rvalue} {v : Word} (hv : rv.evalG G e m top = some v) :
    (F.fold rv).evalG G e m top = some v := by
  have use : ∀ o : Operand, o.val e = v → (Rvalue.use o).evalG G e m top = some v := fun o ho => by
    simp [Rvalue.evalG, Rvalue.eval, ho]
  unfold SFacts.fold
  split
  · exact hv
  · exact hv
  · exact hv
  · exact hv
  · exact hv
  · exact use _ (by simpa [Rvalue.evalG, Rvalue.eval, Operand.val] using hv)
  · rename_i op a b
    have hp : (Rvalue.binary op a b).pureVal e = some v := by rw [← Rvalue.evalG_pure rfl]; exact hv
    simp only
    split
    · rename_i w hk
      refine use _ ?_
      simp only [Operand.val]
      split at hk
      · rename_i x y
        have hp : (if canApplyB op y then some (apply op x y) else none) = some v := hp
        split at hk
        · rename_i hc
          rw [if_pos hc] at hp
          simp only [Option.some.injEq] at hk hp; rw [← hk, hp]
        · simp at hk
      · simp only [Rvalue.pureVal, canApplyB, if_true, apply, Option.some.injEq] at hp
        split at hk
        · rename_i hb
          rw [SFacts.isBelow_spec h hb] at hp
          simp only [Option.some.injEq] at hk; rw [← hk, ← hp]; rfl
        · split at hk
          · rename_i hb
            rw [SFacts.notBelow_spec h hb] at hp
            simp only [Option.some.injEq] at hk; rw [← hk, ← hp]; rfl
          · simp at hk
      · simp at hk
    · split
      · rename_i l hl
        have := SFacts.held_spec h hl
        rw [hp] at this
        exact use _ (by rw [SFacts.sub_val h]; simp only [Option.some.injEq] at this; exact this.symm)
      · exact hv
  · rename_i op o _
    have hp : (Rvalue.unary op o).pureVal e = some v := by rw [← Rvalue.evalG_pure rfl]; exact hv
    split
    · rename_i l hl
      have := SFacts.held_spec h hl
      rw [hp] at this
      exact use _ (by rw [SFacts.sub_val h]; simp only [Option.some.injEq] at this; exact this.symm)
    · exact hv

theorem mulBound_toNat {c : Word} (hc : 2 ≤ c.toNat) : (mulBound c).toNat = (2 ^ 32 - 1) / c.toNat + 1 := by
  have : (2 ^ 32 - 1) / c.toNat ≤ (2 ^ 32 - 1) / 2 := Nat.div_le_div_left hc (by decide)
  simp only [mulBound, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- The product fits if and only if `x` is below the bound. -/
theorem mulBound_spec {x c : Word} (hc : 2 ≤ c.toNat) : x.ult (mulBound c) = decide (x.toNat * c.toNat < 2 ^ 32) := by
  have h0 : 0 < c.toNat := by omega
  rw [BitVec.ult, mulBound_toNat hc]
  refine decide_eq_decide.mpr ?_
  rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le h0]
  omega

theorem mul_div_left {x c : Word} (hx : x ≠ 0#32) : (x * c / x == c) = decide (x.toNat * c.toNat < 2 ^ 32) := by
  have h0 : 0 < x.toNat := Nat.pos_of_ne_zero fun h => hx (BitVec.eq_of_toNat_eq h)
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_udiv, BitVec.toNat_mul]
  constructor
  · intro h
    refine Decidable.byContradiction fun hn => ?_
    have h1 : x.toNat * c.toNat % 2 ^ 32 < x.toNat * c.toNat := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.not_lt.mp hn)
    have h2 := Nat.div_lt_of_lt_mul h1
    omega
  · intro h; rw [Nat.mod_eq_of_lt h, Nat.mul_div_cancel_left _ h0]

theorem SFacts.mulCheck_val {F : SFacts} {e : Nat → Word} (h : F.Hold e) {G : Nat → Bool} {m : Nat → Half}
    {top : Nat} {rv : Rvalue} {v : Word} (hv : rv.evalG G e m top = some v) : (F.mulCheck rv).evalG G e m top = some v := by
  unfold SFacts.mulCheck
  split
  · rename_i d y
    split
    · exact hv
    · rename_i t z hd
      split
      · rename_i x c ht
        obtain ⟨⟨l, f⟩, hl, hf⟩ := List.exists_of_findSome?_eq_some hd
        split at hf
        · rename_i l' t' z' heq
          split at hf
          · rename_i hld
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hf.symm)
            subst hld
            obtain ⟨⟨l2, f2⟩, hl2, hf2⟩ := List.exists_of_findSome?_eq_some ht
            split at hf2
            · rename_i l3 x' c' heq2
              split at hf2
              · rename_i hcond
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hf2.symm)
                obtain ⟨rfl, hc, hor⟩ := hcond
                have e1 : (if canApplyB .divide (z.val e) then some (apply .divide (e l2) (z.val e)) else none) = some (e l) := h _ hl
                have e2 : some (apply .multiply (x.val e) c) = some (e l2) := h _ hl2
                have e2 := Option.some.inj e2
                by_cases hz : z.val e = 0#32
                · rw [hz] at e1; simp [canApplyB] at e1
                · rw [if_pos (by simp [canApplyB, hz])] at e1
                  have e1 := Option.some.inj e1
                  simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, Option.some.injEq, Operand.val, apply] at hv e1 e2 ⊢
                  rw [← hv, ← e1, ← e2, mulBound_spec hc]
                  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact congrArg bit (mul_div_left hz).symm
                  · have := mul_div_left (x := c) (c := y.val e) hz
                    rw [BitVec.mul_comm, Nat.mul_comm] at this
                    exact congrArg bit this.symm
              · cases hf2
            · cases hf2
          · cases hf
        · cases hf
      · exact hv
  · exact hv

theorem SFacts.norm_val {F : SFacts} {e : Nat → Word} (h : F.Hold e) {G : Nat → Bool} {m : Nat → Half}
    {top : Nat} {rv : Rvalue} {v : Word} (hv : rv.evalG G e m top = some v) :
    (F.norm rv).evalG G e m top = some v :=
  SFacts.fold_val h (SFacts.mulCheck_val h (by rw [Rvalue.evalG_swap, Rvalue.evalG_subst h]; exact hv))

theorem setL_other {e : Nat → Word} {l : Nat} {v : Word} (i : Nat) (hi : (LSet.one l).has i = false) :
    setL e l v i = e i := by
  simp only [LSet.has_one, decide_eq_false_iff_not] at hi
  simp only [setL, if_neg (Ne.symm hi)]

theorem SFacts.put_hold {F : SFacts} {e : Nat → Word} (h : F.Hold e) {G : Nat → Bool} {m : Nat → Half}
    {top l : Nat} {rv : Rvalue} {v : Word} (hv : rv.evalG G e m top = some v) :
    (F.put l rv).Hold (setL e l v) := by
  have hd : (F.drop (LSet.one l)).Hold (setL e l v) := SFacts.drop_hold h (setL_other (v := v))
  have key : rv.isPure = true → ((if rv.uses.has l then F.drop (LSet.one l)
      else (l, .is rv) :: F.drop (LSet.one l) : SFacts)).Hold (setL e l v) := by
    intro hp
    split
    · exact hd
    · rename_i hu
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [SFact.Holds]
        rw [← Rvalue.pureVal_on (e := e) (fun i hi => (setL_other (l := l) i (by
          rw [LSet.has_one, decide_eq_false_iff_not]; rintro rfl; exact hu hi)).symm),
          ← Rvalue.evalG_pure hp, hv]
        simp [setL]
      · exact hd x hx
  unfold SFacts.put
  cases rv with
  | load w p => exact hd
  | elem b i => exact hd
  | elemH x b i => exact hd
  | addrOf k => exact hd
  | _ => exact key rfl

theorem bit_ne {b : Bool} (h : bit b ≠ 0#32) : b = true := by cases b <;> simp_all [bit]

theorem SFacts.yes_hold {F : SFacts} {e : Nat → Word} (h : F.Hold e) {o : Operand} (ho : o.val e ≠ 0#32) :
    (F.yes o).Hold e := by
  cases o with
  | const v => exact h
  | loc t =>
    intro x hx
    simp only [SFacts.yes, List.mem_append, List.mem_flatMap] at hx
    rcases hx with ⟨⟨l, fx⟩, hf, hx⟩ | hx
    · have hv := h _ hf
      split at hx
      · rename_i op a b heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        split at hx
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨rfl, ht⟩ := hc
          simp only [SFact.Holds, Rvalue.pureVal] at hv
          simp only [Operand.val] at ho
          rcases List.mem_cons.mp hx with rfl | hx
          · simp only [SFact.Holds, Rvalue.pureVal, Operand.val, Option.some.injEq]
            cases op <;> simp only [isTest, Bool.false_eq_true] at ht <;>
              (simp only [canApplyB, if_true, apply, Option.some.injEq] at hv
               rw [← hv] at ho ⊢; rw [bit_ne ho]; rfl)
          · split at hx
            · simp only [List.mem_singleton] at hx
              subst hx
              simp only [canApplyB, if_true, apply, Option.some.injEq] at hv
              rw [← hv] at ho
              exact bit_ne ho
            · simp at hx
        · simp at hx
      · simp at hx
    · exact h x hx

theorem SFacts.no_hold {F : SFacts} {e : Nat → Word} (h : F.Hold e) {o : Operand} (ho : o.val e = 0#32) :
    (F.no o).Hold e := by
  cases o with
  | const v => exact h
  | loc t =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [SFact.Holds, Rvalue.pureVal, Operand.val, Option.some.injEq] at ho ⊢; exact ho.symm
    · exact h x hx

/-! ## What a run leaves alone -/

/-- A run changes only the locals it may write. -/
theorem execG_kept (G : Nat → Bool) (P : Program) : ∀ f top ss e m r e1 m1,
    execG G P f top ss e m = some (r, e1, m1) → ∀ i, (Stmt.writesL ss).has i = false → e1 i = e i := by
  intro f
  induction f with
  | zero => intro top ss e m r e1 m1 h; simp [execG] at h
  | succ f ih =>
  intro top ss e m r e1 m1 h i hi
  cases ss with
  | nil => simp only [execG, Option.some.injEq, Prod.mk.injEq] at h; rw [h.2.1]
  | cons s rest =>
  have hs := LSet.has_writes_left (S := s.writes) (T := Stmt.writesL rest) hi
  have hr := LSet.has_writes_right (S := s.writes) (T := Stmt.writesL rest) hi
  cases s with
  | assign l rv =>
    simp only [execG] at h
    cases hv : rv.evalG G e m top with
    | none => rw [hv] at h; simp at h
    | some v => rw [hv] at h; rw [ih _ _ _ _ _ _ _ h i hr]; exact setL_other i hs
  | store w p v =>
    simp only [execG] at h
    split at h
    · exact ih _ _ _ _ _ _ _ h i hr
    · simp at h
  | call l g args =>
    cases g with
    | foreign g =>
      simp only [execG] at h
      split at h
      · rw [ih _ _ _ _ _ _ _ h i hr]
        unfold Foreign.put; split
        · exact setL_other i hs
        · rfl
      · simp at h
    | fn name =>
      simp only [execG] at h
      cases hf : P.find? (·.name == name) with
      | none => rw [hf] at h; simp at h
      | some fn =>
      rw [hf] at h; simp only at h
      cases hc : called (Stmt.takesAddrL fn.body) G (execG (plus G (fn.arrAt (calleeTop top fn.locals (args.length - 6)))) P f (calleeTop top fn.locals (args.length - 6)) fn.body
          (fun i => if h : i < args.length then args[i].val e else 0#32)) m with
      | none => rw [hc] at h; simp at h
      | some y =>
      rw [hc] at h
      obtain ⟨r1, e2, m2⟩ := y
      cases r1 with
      | ret v => rw [ih _ _ _ _ _ _ _ h i hr]; exact setL_other i hs
      | abort => simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [h.2.1]
      | done => simp at h
      | exit d => simp at h
  | cond o a b =>
    simp only [execG] at h
    cases hc : execG G P f top (if o.val e ≠ 0#32 then a else b) e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    obtain ⟨r1, e2, m2⟩ := y
    have h2 : e2 i = e i := by
      refine ih _ _ _ _ _ _ _ hc i ?_
      split
      · exact LSet.has_writes_left hs
      · exact LSet.has_writes_right hs
    cases r1 with
    | done => rw [ih _ _ _ _ _ _ _ h i hr, h2]
    | _ => simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2.1, h2]
  | block b =>
    simp only [execG] at h
    cases hc : execG G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    obtain ⟨r1, e2, m2⟩ := y
    have h2 : e2 i = e i := ih _ _ _ _ _ _ _ hc i hs
    cases r1 with
    | done => rw [ih _ _ _ _ _ _ _ h i hr, h2]
    | exit d => cases d with
      | zero => rw [ih _ _ _ _ _ _ _ h i hr, h2]
      | succ d => simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2.1, h2]
    | _ => simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2.1, h2]
  | loop b =>
    simp only [execG] at h
    cases hc : execG G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    obtain ⟨r1, e2, m2⟩ := y
    have h2 : e2 i = e i := ih _ _ _ _ _ _ _ hc i hs
    cases r1 with
    | done => rw [ih _ _ _ _ _ _ _ h i hi, h2]
    | exit d => cases d with
      | zero => rw [ih _ _ _ _ _ _ _ h i hi, h2]
      | succ d => simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2.1, h2]
    | _ => simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2.1, h2]
  | exit d => simp only [execG, Option.some.injEq, Prod.mk.injEq] at h; rw [h.2.1]
  | ret o => simp only [execG, Option.some.injEq, Prod.mk.injEq] at h; rw [h.2.1]
  | abort => simp only [execG, Option.some.injEq, Prod.mk.injEq] at h; rw [h.2.1]

/-- `s` alone, then the rest, or `s` ends it: a run of `s :: rest` seen in two steps. -/
theorem execG_cons {G : Nat → Bool} {P : Program} : ∀ {f top s rest e m r},
    execG G P f top (s :: rest) e m = some r →
      (∃ e1 m1, execG G P f top [s] e m = some (.done, e1, m1) ∧ ∃ f', f' < f ∧ execG G P f' top rest e1 m1 = some r) ∨
      (execG G P f top [s] e m = some r ∧ r.1 ≠ .done) := by
  intro f
  induction f with
  | zero => intro top s rest e m r h; simp [execG] at h
  | succ f ih =>
  intro top s rest e m r h
  have one : ∀ e1 m1, execG G P f top rest e1 m1 = some r → execG G P f top [] e1 m1 = some (.done, e1, m1) := by
    intro e1 m1 h
    cases f with
    | zero => simp [execG] at h
    | succ f => rfl
  cases s with
  | loop b =>
    simp only [execG] at h ⊢
    cases hc : execG G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    obtain ⟨r1, e2, m2⟩ := y
    have again : execG G P f top (.loop b :: rest) e2 m2 = some r →
        (∃ e1 m1, execG G P f top [.loop b] e2 m2 = some (.done, e1, m1) ∧
          ∃ f', f' < f + 1 ∧ execG G P f' top rest e1 m1 = some r) ∨
        (execG G P f top [.loop b] e2 m2 = some r ∧ r.1 ≠ .done) := fun h => by
      rcases ih h with ⟨e1, m1, h1, f', hf, h2⟩ | h1
      · exact .inl ⟨e1, m1, h1, f', by omega, h2⟩
      · exact .inr h1
    cases r1 with
    | done => exact again h
    | exit d => cases d with
      | zero => exact again h
      | succ d => simp only [Option.some.injEq] at h; subst h; exact .inr ⟨rfl, by simp⟩
    | _ => simp only [Option.some.injEq] at h; subst h; exact .inr ⟨rfl, by simp⟩
  | assign l rv =>
    simp only [execG] at h ⊢
    cases hv : rv.evalG G e m top with
    | none => rw [hv] at h; simp at h
    | some v => rw [hv] at h; exact .inl ⟨_, _, one _ _ h, f, by omega, h⟩
  | store w p v =>
    simp only [execG] at h ⊢
    split at h
    · rw [if_pos ‹_›]; exact .inl ⟨_, _, one _ _ h, f, by omega, h⟩
    · simp at h
  | call l g args =>
    cases g with
    | foreign g =>
      simp only [execG] at h ⊢
      split at h
      · rw [if_pos ‹_›]; exact .inl ⟨_, _, one _ _ h, f, by omega, h⟩
      · simp at h
    | fn name =>
      simp only [execG] at h ⊢
      cases hf : P.find? (·.name == name) with
      | none => rw [hf] at h; simp at h
      | some fn =>
      rw [hf] at h; simp only at h ⊢
      cases hc : called (Stmt.takesAddrL fn.body) G (execG (plus G (fn.arrAt (calleeTop top fn.locals (args.length - 6)))) P f (calleeTop top fn.locals (args.length - 6)) fn.body
          (fun i => if h : i < args.length then args[i].val e else 0#32)) m with
      | none => rw [hc] at h; simp at h
      | some y =>
      rw [hc] at h
      obtain ⟨r1, e2, m2⟩ := y
      cases r1 with
      | ret v => exact .inl ⟨_, _, one _ _ h, f, by omega, h⟩
      | abort => simp only [Option.some.injEq] at h; subst h; exact .inr ⟨rfl, by simp⟩
      | done => simp at h
      | exit d => simp at h
  | cond o a b =>
    simp only [execG] at h ⊢
    cases hc : execG G P f top (if o.val e ≠ 0#32 then a else b) e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    obtain ⟨r1, e2, m2⟩ := y
    cases r1 with
    | done => exact .inl ⟨_, _, one _ _ h, f, by omega, h⟩
    | _ => simp only [Option.some.injEq] at h; subst h; exact .inr ⟨rfl, by simp⟩
  | block b =>
    simp only [execG] at h ⊢
    cases hc : execG G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    obtain ⟨r1, e2, m2⟩ := y
    cases r1 with
    | done => exact .inl ⟨_, _, one _ _ h, f, by omega, h⟩
    | exit d => cases d with
      | zero => exact .inl ⟨_, _, one _ _ h, f, by omega, h⟩
      | succ d => simp only [Option.some.injEq] at h; subst h; exact .inr ⟨rfl, by simp⟩
    | _ => simp only [Option.some.injEq] at h; subst h; exact .inr ⟨rfl, by simp⟩
  | exit d => simp only [execG, Option.some.injEq] at h; subst h; exact .inr ⟨rfl, by simp⟩
  | ret o => simp only [execG, Option.some.injEq] at h; subst h; exact .inr ⟨rfl, by simp⟩
  | abort => simp only [execG, Option.some.injEq] at h; subst h; exact .inr ⟨rfl, by simp⟩

/-- A list that does not fall through does not end in `done`. -/
theorem falls_spec {G : Nat → Bool} {P : Program} : ∀ (ss : List Stmt), falls ss = false → ∀ {f top e m r},
    execG G P f top ss e m = some r → r.1 ≠ .done := by
  intro ss
  induction ss with
  | nil => intro h; simp [falls] at h
  | cons s rest ih =>
    intro h f top e m r hr
    rcases execG_cons hr with ⟨e1, m1, h1, f', -, h2⟩ | ⟨-, h2⟩
    · by_cases hrest : falls rest = false
      · exact ih hrest h2
      · exfalso
        unfold falls at h
        split at h
        · simp at h
        · rename_i heq; simp only [List.cons.injEq] at heq; obtain ⟨rfl, -⟩ := heq
          cases f <;> simp [execG] at h1
        · rename_i heq; simp only [List.cons.injEq] at heq; obtain ⟨rfl, -⟩ := heq
          cases f <;> simp [execG] at h1
        · rename_i heq; simp only [List.cons.injEq] at heq; obtain ⟨rfl, -⟩ := heq
          cases f <;> simp [execG] at h1
        · rename_i heq; simp only [List.cons.injEq] at heq; obtain ⟨-, rfl⟩ := heq
          exact hrest h
    · exact h2

/-- A run that ends early ends there with more statements behind it, too. -/
theorem execG_early {G : Nat → Bool} {P : Program} (ys : List Stmt) : ∀ f top xs e m r,
    execG G P f top xs e m = some r → r.1 ≠ .done → execG G P f top (xs ++ ys) e m = some r := by
  intro f
  induction f with
  | zero => intro top xs e m r h; simp [execG] at h
  | succ f ih =>
  intro top xs e m r h hr
  cases xs with
  | nil => simp only [execG, Option.some.injEq] at h; subst h; exact absurd rfl hr
  | cons s rest =>
  rw [List.cons_append]
  cases s with
  | assign l rv =>
    simp only [execG] at h ⊢
    cases hv : rv.evalG G e m top with
    | none => rw [hv] at h; simp at h
    | some v => rw [hv] at h; exact ih _ _ _ _ _ h hr
  | store w p v =>
    simp only [execG] at h ⊢
    split at h
    · rw [if_pos ‹_›]; exact ih _ _ _ _ _ h hr
    · simp at h
  | call l g args =>
    cases g with
    | foreign g =>
      simp only [execG] at h ⊢
      split at h
      · rw [if_pos ‹_›]; exact ih _ _ _ _ _ h hr
      · simp at h
    | fn name =>
      simp only [execG] at h ⊢
      cases hf : P.find? (·.name == name) with
      | none => rw [hf] at h; simp at h
      | some fn =>
      rw [hf] at h; simp only at h ⊢
      cases hc : called (Stmt.takesAddrL fn.body) G (execG (plus G (fn.arrAt (calleeTop top fn.locals (args.length - 6)))) P f (calleeTop top fn.locals (args.length - 6)) fn.body
          (fun i => if h : i < args.length then args[i].val e else 0#32)) m with
      | none => rw [hc] at h; simp at h
      | some y =>
      rw [hc] at h
      obtain ⟨r1, e2, m2⟩ := y
      cases r1 with
      | ret v => exact ih _ _ _ _ _ h hr
      | abort => exact h
      | done => simp at h
      | exit d => simp at h
  | cond o a b =>
    simp only [execG] at h ⊢
    cases hc : execG G P f top (if o.val e ≠ 0#32 then a else b) e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    obtain ⟨r1, e2, m2⟩ := y
    cases r1 with
    | done => exact ih _ _ _ _ _ h hr
    | _ => exact h
  | block b =>
    simp only [execG] at h ⊢
    cases hc : execG G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    obtain ⟨r1, e2, m2⟩ := y
    cases r1 with
    | done => exact ih _ _ _ _ _ h hr
    | exit d => cases d with
      | zero => exact ih _ _ _ _ _ h hr
      | succ d => exact h
    | _ => exact h
  | loop b =>
    simp only [execG] at h ⊢
    cases hc : execG G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    obtain ⟨r1, e2, m2⟩ := y
    cases r1 with
    | done => exact ih _ (.loop b :: rest) _ _ _ h hr
    | exit d => cases d with
      | zero => exact ih _ (.loop b :: rest) _ _ _ h hr
      | succ d => exact h
    | _ => exact h
  | exit d => simpa only [execG] using h
  | ret o => simpa only [execG] using h
  | abort => simpa only [execG] using h

theorem Runs.early {G : Nat → Bool} {P : Program} {top : Nat} {xs ys : List Stmt} {e : Nat → Word}
    {m : Nat → Half} {r : Res × (Nat → Word) × (Nat → Half)} (h : Runs G P top xs e m r) (hr : r.1 ≠ .done) :
    Runs G P top (xs ++ ys) e m r := by
  obtain ⟨f0, h⟩ := h
  exact ⟨f0, fun f hf => execG_early ys _ _ _ _ _ _ (h f hf) hr⟩

/-! ## Blocks that nothing leaves -/

def Res.lower (k : Nat) : Res → Res
  | .exit n => .exit (if Nat.blt k n then n - 1 else n)
  | r => r

theorem lower_exec (G : Nat → Bool) (P : Program) : ∀ f k top ss e m r, Stmt.exitsL k ss = false →
    execG G P f top ss e m = some r →
    execG G P f top (Stmt.lowerL k ss) e m = some (r.1.lower k, r.2) ∧ r.1 ≠ .exit k := by
  intro f
  induction f with
  | zero => intro k top ss e m r _ h; simp [execG] at h
  | succ f ih =>
  intro k top ss e m r hx h
  cases ss with
  | nil => simp only [execG, Option.some.injEq] at h; subst h; exact ⟨by simp only [Stmt.lowerL, execG, Res.lower], by simp⟩
  | cons s rest =>
  simp only [Stmt.exitsL, Bool.or_eq_false_iff] at hx
  obtain ⟨hs, hrest⟩ := hx
  -- what is behind a `block`, a `cond` or a `loop`
  have ends : ∀ (b : List Stmt) (q : Option (Res × (Nat → Word) × (Nat → Half))) (y : Res × (Nat → Word) × (Nat → Half)),
      Stmt.exitsL (k + 1) b = false → execG G P f top b e m = some y →
      execG G P f top (Stmt.lowerL (k + 1) b) e m = some (y.1.lower (k + 1), y.2) ∧
      ∀ d, y.1 = .exit (d + 1) → d ≠ k ∧ (y.1.lower (k + 1)) = .exit ((if Nat.blt k d then d - 1 else d) + 1) := by
    intro b q y hb hy
    obtain ⟨h1, h2⟩ := ih (k + 1) top b e m y hb hy
    refine ⟨h1, fun d hd => ?_⟩
    rw [hd] at h2 ⊢
    refine ⟨fun h => h2 (by rw [h]), ?_⟩
    simp only [Res.lower, Res.exit.injEq]
    by_cases hk : k < d
    · rw [if_pos (Nat.blt_eq.mpr (by omega)), if_pos (Nat.blt_eq.mpr hk)]; omega
    · rw [if_neg (fun h => by have := Nat.blt_eq.mp h; omega), if_neg (fun h => hk (Nat.blt_eq.mp h))]
  cases s with
  | assign l rv =>
    simp only [Stmt.lowerL, Stmt.lower, execG] at h ⊢
    cases hv : rv.evalG G e m top with
    | none => rw [hv] at h; simp at h
    | some v => rw [hv] at h; exact ih k _ _ _ _ _ hrest h
  | store w p v =>
    simp only [Stmt.lowerL, Stmt.lower, execG] at h ⊢
    split at h
    · rename_i hs; rw [if_pos hs]; exact ih k _ _ _ _ _ hrest h
    · simp at h
  | call l g args =>
    cases g with
    | foreign g =>
      simp only [Stmt.lowerL, Stmt.lower, execG] at h ⊢
      split at h
      · rename_i hs; rw [if_pos hs]; exact ih k _ _ _ _ _ hrest h
      · simp at h
    | fn name =>
      simp only [Stmt.lowerL, Stmt.lower, execG] at h ⊢
      cases hf : P.find? (·.name == name) with
      | none => rw [hf] at h; simp at h
      | some fn =>
      rw [hf] at h; simp only at h ⊢
      cases hc : called (Stmt.takesAddrL fn.body) G (execG (plus G (fn.arrAt (calleeTop top fn.locals (args.length - 6)))) P f (calleeTop top fn.locals (args.length - 6)) fn.body
          (fun i => if h : i < args.length then args[i].val e else 0#32)) m with
      | none => rw [hc] at h; simp at h
      | some y =>
      rw [hc] at h
      obtain ⟨r1, e1, m1⟩ := y
      cases r1 with
      | ret v => exact ih k _ _ _ _ _ hrest h
      | abort => simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, by simp⟩
      | done => simp at h
      | exit d => simp at h
  | cond o a b =>
    simp only [Stmt.exits, Bool.or_eq_false_iff] at hs
    simp only [Stmt.lowerL, Stmt.lower, execG] at h ⊢
    cases hc : execG G P f top (if o.val e ≠ 0#32 then a else b) e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    have hy : execG G P f top (if o.val e ≠ 0#32 then Stmt.lowerL k a else Stmt.lowerL k b) e m = some (y.1.lower k, y.2) ∧ y.1 ≠ .exit k := by
      by_cases h0 : o.val e ≠ 0#32
      · rw [if_pos h0] at hc ⊢; exact ih k _ _ _ _ _ hs.1 hc
      · rw [if_neg h0] at hc ⊢; exact ih k _ _ _ _ _ hs.2 hc
    rw [hy.1]
    obtain ⟨r1, e1, m1⟩ := y
    cases r1 with
    | done => exact ih k _ _ _ _ _ hrest h
    | _ => simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, hy.2⟩
  | block b =>
    simp only [Stmt.exits] at hs
    simp only [Stmt.lowerL, Stmt.lower, execG] at h ⊢
    cases hc : execG G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    obtain ⟨h1, h2⟩ := ends b none y hs hc
    rw [h1]
    obtain ⟨r1, e1, m1⟩ := y
    cases r1 with
    | done => exact ih k _ _ _ _ _ hrest h
    | exit d => cases d with
      | zero => exact ih k _ _ _ _ _ hrest h
      | succ d =>
        obtain ⟨h3, h4⟩ := h2 d rfl
        simp only at h4 ⊢
        rw [h4]
        simp only [Option.some.injEq] at h; subst h
        exact ⟨rfl, by simpa using h3⟩
    | _ => simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, by simp⟩
  | loop b =>
    have hl := hs
    simp only [Stmt.exits] at hs
    simp only [Stmt.lowerL, Stmt.lower, execG] at h ⊢
    cases hc : execG G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    obtain ⟨h1, h2⟩ := ends b none y hs hc
    rw [h1]
    obtain ⟨r1, e1, m1⟩ := y
    have again := fun h => ih k top (.loop b :: rest) e1 m1 r (by simp only [Stmt.exitsL, hl, hrest, Bool.or_false]) h
    simp only [Stmt.lowerL, Stmt.lower] at again
    cases r1 with
    | done => exact again h
    | exit d => cases d with
      | zero => exact again h
      | succ d =>
        obtain ⟨h3, h4⟩ := h2 d rfl
        simp only at h4 ⊢
        rw [h4]
        simp only [Option.some.injEq] at h; subst h
        exact ⟨rfl, by simpa using h3⟩
    | _ => simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, by simp⟩
  | exit d =>
    simp only [Stmt.exits] at hs
    simp only [Stmt.lowerL, Stmt.lower, execG, Option.some.injEq] at h ⊢
    subst h
    exact ⟨rfl, fun h => by rw [Res.exit.inj h, Nat.beq_refl] at hs; cases hs⟩
  | ret o => simp only [Stmt.lowerL, Stmt.lower, execG, Option.some.injEq] at h ⊢; subst h; exact ⟨rfl, by simp⟩
  | abort => simp only [Stmt.lowerL, Stmt.lower, execG, Option.some.injEq] at h ⊢; subst h; exact ⟨rfl, by simp⟩

theorem cond_runs {G : Nat → Bool} {P : Program} {top : Nat} {o : Operand} {a b : List Stmt} {e m r}
    (ha : o.val e ≠ 0#32 → Runs G P top a e m r) (hb : o.val e = 0#32 → Runs G P top b e m r) : Runs G P top [.cond o a b] e m r := by
  have h : Runs G P top (if o.val e ≠ 0#32 then a else b) e m r := by
    split
    · rename_i h; exact ha h
    · rename_i h; exact hb (Classical.not_not.mp h)
  obtain ⟨f0, h0⟩ := h
  refine .of (f := f0 + 2) ?_
  simp only [execG]
  rw [h0 _ (by omega)]
  obtain ⟨r1, e1, m1⟩ := r
  cases r1 <;> rfl

theorem cond_inv {G : Nat → Bool} {P : Program} {f top : Nat} {o : Operand} {a b : List Stmt} {e m r}
    (h : execG G P f top [.cond o a b] e m = some r) : ∃ f', execG G P f' top (if o.val e ≠ 0#32 then a else b) e m = some r := by
  cases f with
  | zero => simp [execG] at h
  | succ f =>
  simp only [execG] at h
  refine ⟨f, ?_⟩
  cases hc : execG G P f top (if o.val e ≠ 0#32 then a else b) e m with
  | none => rw [hc] at h; simp at h
  | some y =>
    rw [hc] at h
    obtain ⟨r1, e1, m1⟩ := y
    cases r1 with
    | done => cases f with
      | zero => simp [execG] at h
      | succ f => simpa only [execG] using h
    | _ => exact h

/-- How a run ends if the `exit 0`s that end the list are gone. -/
def EndOk (G : Nat → Bool) (P : Program) (top : Nat) (ss : List Stmt) (e : Nat → Word) (m : Nat → Half) (r : Res × (Nat → Word) × (Nat → Half)) : Prop :=
  ∃ q, Runs G P top ss e m (q, r.2) ∧ (q = r.1 ∨ r.1 = .exit 0 ∧ q = .done)

theorem beforeExit_exec {G : Nat → Bool} {P : Program} : ∀ (b b' : List Stmt), beforeExit b = some b' → ∀ {f top e m r},
    execG G P f top b e m = some r → EndOk G P top b' e m r ∧ r.1 ≠ .done := by
  intro b
  induction b with
  | nil => intro b' hb; simp [beforeExit] at hb
  | cons s rest ih =>
    intro b' hb f top e m r h
    unfold beforeExit at hb
    split at hb
    · rename_i heq; cases heq
    · rename_i heq
      cases heq
      simp only [Option.some.injEq] at hb; subst hb
      cases f with
      | zero => simp [execG] at h
      | succ f =>
        simp only [execG, Option.some.injEq] at h; subst h
        exact ⟨⟨.done, .of (f := 1) (by simp only [execG]), .inr ⟨rfl, rfl⟩⟩, by simp⟩
    · rename_i heq
      cases heq
      cases hr : beforeExit rest with
      | none => rw [hr] at hb; cases hb
      | some r0 =>
        rw [hr] at hb; simp only [Option.map_some, Option.some.injEq] at hb; subst hb
        rcases execG_cons h with ⟨e1, m1, h1, f', -, h2⟩ | ⟨h1, hn⟩
        · obtain ⟨⟨q, x1, x2⟩, x3⟩ := ih _ hr h2
          exact ⟨⟨q, (Runs.of h1).append x1, x2⟩, x3⟩
        · exact ⟨⟨r.1, (Runs.of h1).early hn, .inl rfl⟩, hn⟩

/-- `r` behind a side of a `cond`. -/
theorem side_runs {G : Nat → Bool} {P : Program} {a r' : List Stmt} {f top : Nat} {e m r y} (ha : execG G P f top a e m = some y)
    (hd : y.1 = .done → EndOk G P top r' y.2.1 y.2.2 r) (hn : y.1 ≠ .done → r = y) : EndOk G P top (a ++ r') e m r := by
  by_cases h : y.1 = .done
  · obtain ⟨q, x1, x2⟩ := hd h
    obtain ⟨y1, e1, m1⟩ := y
    simp only at h; subst h
    exact ⟨q, (Runs.of ha).append x1, x2⟩
  · rw [hn h]; exact ⟨y.1, (Runs.of ha).early h, .inl rfl⟩

theorem intoCond_exec {G : Nat → Bool} {P : Program} {s : Stmt} {r' : List Stmt} {f top : Nat} {e m r y} (hs : execG G P f top [s] e m = some y)
    (hd : y.1 = .done → EndOk G P top r' y.2.1 y.2.2 r) (hn : y.1 ≠ .done → r = y) : EndOk G P top (intoCond s r') e m r := by
  have plain : EndOk G P top (s :: r') e m r := side_runs (a := [s]) hs hd hn
  unfold intoCond
  split
  · rename_i o a b
    obtain ⟨f1, hc⟩ := cond_inv hs
    have one : ∀ {a' b' : List Stmt}, (o.val e ≠ 0#32 → EndOk G P top a' e m r) → (o.val e = 0#32 → EndOk G P top b' e m r) →
        EndOk G P top [.cond o a' b'] e m r := by
      intro a' b' h1 h2
      by_cases h0 : o.val e = 0#32
      · obtain ⟨q, x1, x2⟩ := h2 h0; exact ⟨q, cond_runs (fun h => absurd h0 h) fun _ => x1, x2⟩
      · obtain ⟨q, x1, x2⟩ := h1 h0; exact ⟨q, cond_runs (fun _ => x1) fun h => absurd h h0, x2⟩
    split
    · rename_i b' hb
      refine one (fun h => ?_) fun h => ?_
      · rw [if_pos h] at hc; exact side_runs hc hd hn
      · rw [if_neg (fun h' => h' h)] at hc
        obtain ⟨x1, x2⟩ := beforeExit_exec b b' hb hc
        rw [hn x2]; exact x1
    · split
      · rename_i a' ha
        refine one (fun h => ?_) fun h => ?_
        · rw [if_pos h] at hc
          obtain ⟨x1, x2⟩ := beforeExit_exec a a' ha hc
          rw [hn x2]; exact x1
        · rw [if_neg (fun h' => h' h)] at hc; exact side_runs hc hd hn
      · exact plain
  · exact plain

mutual
theorem Stmt.dropEnd_exec {G : Nat → Bool} {P : Program} : ∀ (s : Stmt) {f top e m r}, execG G P f top [s] e m = some r → EndOk G P top [s.dropEnd] e m r
  | .cond o a b, f, top, e, m, r, h => by
    obtain ⟨f1, hc⟩ := cond_inv h
    unfold Stmt.dropEnd
    by_cases h0 : o.val e = 0#32
    · rw [if_neg (fun h' => h' h0)] at hc
      obtain ⟨q, x1, x2⟩ := Mir.dropEnd_exec b hc; exact ⟨q, cond_runs (fun h => absurd h0 h) fun _ => x1, x2⟩
    · rw [if_pos h0] at hc
      obtain ⟨q, x1, x2⟩ := Mir.dropEnd_exec a hc; exact ⟨q, cond_runs (fun _ => x1) fun h => absurd h h0, x2⟩
  | .assign l rv, _, _, _, _, r, h => ⟨r.1, .of (ss := [.assign l rv]) h, .inl rfl⟩
  | .store w p v, _, _, _, _, r, h => ⟨r.1, .of (ss := [.store w p v]) h, .inl rfl⟩
  | .call l g args, _, _, _, _, r, h => ⟨r.1, .of (ss := [.call l g args]) h, .inl rfl⟩
  | .block b, _, _, _, _, r, h => ⟨r.1, .of (ss := [.block b]) h, .inl rfl⟩
  | .loop b, _, _, _, _, r, h => ⟨r.1, .of (ss := [.loop b]) h, .inl rfl⟩
  | .exit d, _, _, _, _, r, h => ⟨r.1, .of (ss := [.exit d]) h, .inl rfl⟩
  | .ret o, _, _, _, _, r, h => ⟨r.1, .of (ss := [.ret o]) h, .inl rfl⟩
  | .abort, _, _, _, _, r, h => ⟨r.1, .of (ss := [.abort]) h, .inl rfl⟩
theorem dropEnd_exec {G : Nat → Bool} {P : Program} : ∀ (b : List Stmt) {f top e m r}, execG G P f top b e m = some r →
    EndOk G P top (dropEnd b) e m r
  | [], _, _, _, _, r, h => ⟨r.1, .of h, .inl rfl⟩
  | [s], f, top, e, m, r, h => by
    unfold dropEnd endCons
    dsimp only
    split
    · exact (beforeExit_exec [.exit 0] [] rfl h).1
    · exact Stmt.dropEnd_exec s h
  | s :: t :: r', f, top, e, m, r, h => by
    unfold dropEnd endCons
    dsimp only
    rcases execG_cons h with ⟨e1, m1, h1, f', -, h2⟩ | ⟨h1, hr⟩
    · exact intoCond_exec h1 (fun _ => dropEnd_exec (t :: r') h2) fun h => absurd rfl h
    · exact intoCond_exec h1 (fun h => absurd h hr) fun _ => rfl
end

/-- `r`, if `block b` ends so and `b` as `y`. -/
def blockEnd : Res → Res
  | .exit 0 => .done
  | .exit (d + 1) => .exit d
  | r => r

theorem unblock_runs {G : Nat → Bool} {P : Program} {b : List Stmt} {top : Nat} {e : Nat → Word} {m : Nat → Half}
    {y : Res × (Nat → Word) × (Nat → Half)} (h : Runs G P top b e m y) :
    Runs G P top (unblock b) e m (blockEnd y.1, y.2) := by
  obtain ⟨f0, h⟩ := h
  unfold unblock
  split
  · refine .of (f := f0 + 2) ?_
    simp only [execG, h (f0 + 1) (by omega)]
    obtain ⟨r1, e1, m1⟩ := y
    cases r1 with
    | exit d => cases d <;> rfl
    | _ => rfl
  · rename_i hx
    obtain ⟨q, ⟨f1, h1⟩, h2⟩ := dropEnd_exec b (h f0 (Nat.le_refl _))
    obtain ⟨h3, h4⟩ := lower_exec G P f1 0 top _ e m _ (Bool.eq_false_iff.mpr hx) (h1 f1 (Nat.le_refl _))
    have : Res.lower 0 q = blockEnd y.1 := by
      rcases h2 with h2 | ⟨h2, h5⟩
      · simp only at h2 h4; subst h2
        cases hq : y.1 with
        | exit d => cases d with
          | zero => exact absurd hq h4
          | succ d => simp [Res.lower, blockEnd, Nat.blt]
        | _ => rfl
      · rw [h2, h5]; rfl
    exact .of (by rw [← this]; exact h3)

/-! ## The pass keeps every run -/

theorem SFacts.hold_nil (e : Nat → Word) : SFacts.Hold [] e := fun x hx => by simp at hx

/-- What one induction step shows of a statement or a list `ss'` that takes the place of a run with
result `r`, and of the facts `F'` after it. -/
def SimpOk (G : Nat → Bool) (P : Program) (top : Nat) (out : List Stmt × SFacts) (e : Nat → Word)
    (m : Nat → Half) (r : Res × (Nat → Word) × (Nat → Half)) : Prop :=
  Runs G P top out.1 e m r ∧ (r.1 = .done → out.2.Hold r.2.1)

/-- What the proof needs of the added forms. -/
structure SimpWith.Ok (H : SimpWith) : Prop where
  norm : ∀ {G F rv e m top v}, SFacts.Hold F e → Rvalue.evalG G e m top rv = some v → Rvalue.evalG G e m top (H.norm F rv) = some v
  rv : ∀ {G F l rv e m top v}, SFacts.Hold F e → Rvalue.evalG G e m top rv = some v → Rvalue.evalG G e m top (H.rv F l rv) = some v
  loop : ∀ {G P F b top e m r}, SFacts.Hold F e → Runs G P top [.loop b] e m r → Runs G P top (H.loop F b) e m r

theorem SimpWith.ok_none : SimpWith.Ok {} := ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem splitCond_runs {G : Nat → Bool} {P : Program} {top : Nat} {o : Operand} {a b : List Stmt} {e m r}
    (ha : o.val e ≠ 0#32 → Runs G P top a e m r) (hb : o.val e = 0#32 → Runs G P top b e m r) : Runs G P top (splitCond o a b) e m r := by
  have nil : Runs G P top [] e m (.done, e, m) := .of (f := 1) (by simp only [execG])
  unfold splitCond
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    by_cases h0 : o.val e = 0#32
    · exact Runs.append (xs := [.cond o a []]) (cond_runs (fun h => absurd h0 h) fun _ => nil) (hb h0)
    · obtain ⟨f0, hr⟩ := ha h0
      exact Runs.early (xs := [.cond o a []]) (cond_runs (fun _ => ⟨f0, hr⟩) fun h => absurd h h0) (falls_spec a h.2 (hr f0 (Nat.le_refl _)))
  · split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      by_cases h0 : o.val e = 0#32
      · obtain ⟨f0, hr⟩ := hb h0
        exact Runs.early (xs := [.cond o [] b]) (cond_runs (fun h => absurd h0 h) fun _ => ⟨f0, hr⟩) (falls_spec b h.2 (hr f0 (Nat.le_refl _)))
      · exact Runs.append (xs := [.cond o [] b]) (cond_runs (fun _ => nil) fun h => absurd h h0) (ha h0)
    · exact cond_runs ha hb

theorem simp_exec_map {H : SimpWith} (hH : H.Ok) (G : Nat → Bool) (P : Program) : ∀ f F top ss e m r, F.Hold e →
    execG G P f top ss e m = some r → SimpOk G P top (Stmt.simpL H F ss) e m r := by
  intro f
  induction f using Nat.strongRecOn with
  | _ f IH =>
  intro F top ss e m r hF h
  cases ss with
  | nil =>
    cases f with
    | zero => simp [execG] at h
    | succ f =>
      simp only [execG, Option.some.injEq] at h; subst h
      exact ⟨.of (f := 1) (by simp only [Stmt.simpL, execG]), fun _ => hF⟩
  | cons s rest =>
  -- the statement alone
  have step : ∀ r, execG G P f top [s] e m = some r → SimpOk G P top (s.simp H F) e m r := by
    intro r h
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
        have hn := hH.norm hF (SFacts.norm_val hF hv)
        exact ⟨.of (f := 2) (by simp only [Stmt.simp, execG, hH.rv hF hn]), fun _ => SFacts.put_hold hF hn⟩
    | store w p v =>
      simp only [execG] at h
      split at h
      · rename_i hs; have := fin h; subst this
        exact ⟨.of (f := 2) (by simp only [Stmt.simp, execG, SFacts.sub_val hF, hs, if_true]), fun _ => hF⟩
      · simp at h
    | call l g args =>
      have ha : (args.map F.sub).map (·.val e) = args.map (·.val e) := by
        rw [List.map_map]; exact List.map_congr_left fun o _ => SFacts.sub_val hF o
      cases g with
      | foreign g =>
        simp only [execG] at h
        split at h
        · rename_i hs; have := fin h; subst this
          refine ⟨.of (f := 2) (by simp only [Stmt.simp]; rw [execG_foreign, ha, if_pos hs]; simp only [execG]), fun _ => ?_⟩
          refine SFacts.drop_hold hF fun i hi => ?_
          show Foreign.put g e l _ i = e i
          unfold Foreign.put; split
          · exact setL_other i hi
          · rfl
        · simp at h
      | fn name =>
        simp only [execG] at h
        cases hf : P.find? (·.name == name) with
        | none => rw [hf] at h; simp at h
        | some fn =>
        rw [hf] at h; simp only at h
        have he : (fun i => if h : i < (args.map F.sub).length then (args.map F.sub)[i].val e else 0#32) =
            (fun i => if h : i < args.length then args[i].val e else 0#32) := by
          funext i
          simp only [List.length_map, List.getElem_map, SFacts.sub_val hF]
        cases hc : called (Stmt.takesAddrL fn.body) G (execG (plus G (fn.arrAt (calleeTop top fn.locals (args.length - 6)))) P f (calleeTop top fn.locals (args.length - 6)) fn.body
            (fun i => if h : i < args.length then args[i].val e else 0#32)) m with
        | none => rw [hc] at h; simp at h
        | some y =>
        rw [hc] at h
        obtain ⟨r1, e1, m1⟩ := y
        cases r1 with
        | ret v =>
          have := fin h; subst this
          refine ⟨?_, fun _ => SFacts.drop_hold hF (setL_other (v := v))⟩
          simp only [Stmt.simp]
          exact .callG hf (by rw [he, List.length_map]; exact called_more hc) (.of (f := 1) (by simp only [execG]))
        | abort =>
          simp only [Option.some.injEq] at h; subst h
          refine ⟨?_, fun h => by simp at h⟩
          simp only [Stmt.simp]
          exact .callAbort hf (by rw [he, List.length_map]; exact called_more hc)
        | done => simp at h
        | exit d => simp at h
    | cond o a b =>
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
      have hv := SFacts.sub_val hF o
      simp only [Stmt.simp]
      split
      · rename_i k hk
        rw [hk] at hv
        have hv : k = o.val e := hv
        rw [← hv] at hc
        split
        · rename_i h0; rw [if_pos h0] at hc; exact ih _ _ _ _ _ _ hF hc
        · rename_i h0; rw [if_neg h0] at hc; exact ih _ _ _ _ _ _ hF hc
      · rename_i t hk
        rw [hk] at hv
        have hkept : ∀ W : LSet, (∀ i, W.has i = false →
            (Stmt.writesL (if o.val e ≠ 0#32 then a else b)).has i = false) → (F.drop W).Hold r.2.1 :=
          fun W hW => SFacts.drop_hold hF fun i hi =>
            execG_kept G P _ _ _ _ _ r.1 r.2.1 r.2.2 hc i (hW i hi)
        have hrun : ∀ ss' : List Stmt, Runs G P top ss' e m r →
            ss' = (if o.val e ≠ 0#32 then (Stmt.simpL H (F.yes (.loc t)) a).1 else (Stmt.simpL H (F.no (.loc t)) b).1) →
            Runs G P top (splitCond (.loc t) (Stmt.simpL H (F.yes (.loc t)) a).1 (Stmt.simpL H (F.no (.loc t)) b).1) e m r := by
          intro ss' h0 hs
          refine splitCond_runs (fun h => ?_) fun h => ?_
          · rw [hs, if_pos (by rw [← hv]; exact h)] at h0; exact h0
          · rw [hs, if_neg (by rw [← hv]; exact fun h' => h' h)] at h0; exact h0
        by_cases h0 : o.val e ≠ 0#32
        · rw [if_pos h0] at hc
          have hs := ih _ _ _ _ _ _ (SFacts.yes_hold hF (o := .loc t) (by rw [hv]; exact h0)) hc
          refine ⟨hrun _ hs.1 (by rw [if_pos h0]), fun hd => ?_⟩
          show SFacts.Hold (if _ then _ else _) _
          split
          · exact hs.2 hd
          · split
            · rename_i hfa
              exact absurd hd (falls_spec a (by simpa using hfa) hc)
            · exact hkept _ fun i hi => by rw [if_pos h0]; exact LSet.has_writes_left hi
        · rw [if_neg h0] at hc
          have h0' : o.val e = 0#32 := Classical.not_not.mp h0
          have hs := ih _ _ _ _ _ _ (SFacts.no_hold hF (o := .loc t) (by rw [hv]; exact h0')) hc
          refine ⟨hrun _ hs.1 (by rw [if_neg h0]), fun hd => ?_⟩
          show SFacts.Hold (if _ then _ else _) _
          split
          · rename_i hfb
            exact absurd hd (falls_spec b (by simpa using hfb) hc)
          · split
            · exact hs.2 hd
            · exact hkept _ fun i hi => by rw [if_neg h0]; exact LSet.has_writes_right hi
    | block b =>
      simp only [execG] at h
      cases hc : execG G P f top b e m with
      | none => rw [hc] at h; simp at h
      | some y =>
      rw [hc] at h
      obtain ⟨hs, hf⟩ := ih _ _ _ _ _ _ hF hc
      have hk : ∀ i, (Stmt.writesL b).has i = false → y.2.1 i = e i :=
        execG_kept G P _ _ _ _ _ y.1 y.2.1 y.2.2 hc
      have hr : r = (blockEnd y.1, y.2) := by
        obtain ⟨r1, e1, m1⟩ := y
        cases r1 with
        | done => exact fin h
        | exit d => cases d with
          | zero => exact fin h
          | succ d => simp only [Option.some.injEq] at h; exact h.symm
        | _ => simp only [Option.some.injEq] at h; exact h.symm
      subst hr
      refine ⟨unblock_runs hs, fun hd => ?_⟩
      show SFacts.Hold (if _ then _ else _) _
      split
      · exact SFacts.drop_hold hF hk
      · rename_i hx
        obtain ⟨f1, h1⟩ := hs
        have hn := (lower_exec G P f1 0 top _ e m y (Bool.eq_false_iff.mpr hx) (h1 f1 (Nat.le_refl _))).2
        refine hf ?_
        cases hy : y.1 with
        | done => rfl
        | exit d => cases d with
          | zero => exact absurd hy hn
          | succ d => simp only [hy, blockEnd] at hd; cases hd
        | _ => simp only [hy, blockEnd] at hd; cases hd
    | loop b =>
      have main : ∀ f, (∀ f' < f, ∀ F top ss e m r, F.Hold e → execG G P f' top ss e m = some r →
            SimpOk G P top (Stmt.simpL H F ss) e m r) → ∀ e m, (F.drop (Stmt.writesL b)).Hold e →
          execG G P f top [.loop b] e m = some r →
          Runs G P top [.loop (Stmt.simpL H (F.drop (Stmt.writesL b)) b).1] e m r ∧ r.1 ≠ .done := by
        intro f
        induction f with
        | zero => intro _ e m _ h; simp [execG] at h
        | succ f ihl =>
        intro IH e m hD h
        simp only [execG] at h
        cases hc : execG G P f top b e m with
        | none => rw [hc] at h; simp at h
        | some y =>
        rw [hc] at h
        obtain ⟨⟨f0, hs⟩, -⟩ := IH f (by omega) _ _ _ _ _ _ hD hc
        have hk : ∀ i, (Stmt.writesL b).has i = false → y.2.1 i = e i :=
          execG_kept G P _ _ _ _ _ y.1 y.2.1 y.2.2 hc
        obtain ⟨r1, e1, m1⟩ := y
        have again : execG G P f top [.loop b] e1 m1 = some r →
            Runs G P top [.loop (Stmt.simpL H (F.drop (Stmt.writesL b)) b).1] e1 m1 r ∧ r.1 ≠ .done := by
          refine ihl (fun f' hf => IH f' (by omega)) _ _ ?_
          intro x hx
          have hx' := hx
          simp only [SFacts.drop, List.mem_filter] at hx'
          exact SFact.holds_on (fun i hi => (hk i (LSet.disj_spec hx'.2 hi)).symm) (hD x hx)
        cases r1 with
        | done =>
          obtain ⟨⟨f1, h1⟩, h2⟩ := again h
          exact ⟨.of (f := f0 + f1 + 1) (by simp only [execG, hs (f0 + f1) (by omega)]; exact h1 _ (by omega)), h2⟩
        | exit d => cases d with
          | zero =>
            obtain ⟨⟨f1, h1⟩, h2⟩ := again h
            exact ⟨.of (f := f0 + f1 + 1) (by simp only [execG, hs (f0 + f1) (by omega)]; exact h1 _ (by omega)), h2⟩
          | succ d => simp only [Option.some.injEq] at h; subst h
                      exact ⟨.of (f := f0 + 1) (by simp only [execG, hs f0 (Nat.le_refl _)]), by simp⟩
        | _ => simp only [Option.some.injEq] at h; subst h
               exact ⟨.of (f := f0 + 1) (by simp only [execG, hs f0 (Nat.le_refl _)]), by simp⟩
      have := main (f + 1) IH e m (SFacts.drop_hold hF fun _ _ => rfl) h
      exact ⟨hH.loop hF this.1, fun hd => absurd hd this.2⟩
    | exit d =>
      simp only [execG, Option.some.injEq] at h; subst h
      exact ⟨.of (f := 1) (by simp only [Stmt.simp, execG]), fun h => by simp at h⟩
    | ret o =>
      simp only [execG, Option.some.injEq] at h; subst h
      exact ⟨.of (f := 1) (by simp only [Stmt.simp, execG, SFacts.sub_val hF]), fun h => by simp at h⟩
    | abort =>
      simp only [execG, Option.some.injEq] at h; subst h
      exact ⟨.of (f := 1) (by simp only [Stmt.simp, execG]), fun h => by simp at h⟩
  simp only [Stmt.simpL]
  rcases execG_cons h with ⟨e1, m1, h1, f', hf, h2⟩ | ⟨h1, hr⟩
  · have hs := step _ h1
    split
    · have hr := IH f' hf _ _ _ _ _ _ (hs.2 rfl) h2
      exact ⟨hs.1.append hr.1, hr.2⟩
    · rename_i hx
      obtain ⟨f1, h3⟩ := hs.1
      exact absurd rfl (falls_spec _ (Bool.eq_false_iff.mpr hx) (h3 f1 (Nat.le_refl _)))
  · split
    · exact ⟨(step _ h1).1.early hr, fun hd => absurd hd hr⟩
    · exact step _ h1

/-- **The pass keeps every run of a call.** Where the guarded interpreter gives a call in the old
program a result, it gives the call in the new one the same result, locals and memory. -/
theorem simpWith_exec {H : SimpWith} (hH : H.Ok) (G : Nat → Bool) (P : Program) (f top l : Nat) (g : Callee) (args : List Operand)
    (e : Nat → Word) (m : Nat → Half) (r : Res × (Nat → Word) × (Nat → Half))
    (h : execG G P f top [.call l g args] e m = some r) :
    ∃ f', execG G (P.simpWith H) f' top [.call l g args] e m = some r := by
  obtain ⟨f0, h'⟩ := prog_pass (F := Fn.simpWith H) (K := fun _ => True) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keeps_keep _ _)
    (fun _ _ _ _ => trivial) false (by simp) (fun g G top e m x _ _ hx => ⟨x.2.1, Fn.keep_cases
      (C := fun g => Runs G (P.map (Fn.simpWith H)) top g.body e m x) hx fun _ => by
        obtain ⟨k, hx⟩ := hx
        exact (simp_exec_map hH G _ k [] top _ e m x (SFacts.hold_nil e) (hx k (Nat.le_refl _))).1⟩) f G top _ e m r trivial (by simp) h
  exact ⟨f0, h' f0 (Nat.le_refl _)⟩

theorem simp_exec (G : Nat → Bool) (P : Program) (f top l : Nat) (g : Callee) (args : List Operand)
    (e : Nat → Word) (m : Nat → Half) (r : Res × (Nat → Word) × (Nat → Half))
    (h : execG G P f top [.call l g args] e m = some r) :
    ∃ f', execG G P.simp f' top [.call l g args] e m = some r :=
  simpWith_exec SimpWith.ok_none G P f top l g args e m r h

end Vspa.Backend.Mir
