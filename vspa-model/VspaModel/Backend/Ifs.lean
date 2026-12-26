/-
A small `if` without a jump (docs/BACKEND.md): a MIR → MIR pass behind `Simp.lean`.

Where the branches of a `cond` only assign, and nothing in them reads memory or can fault, both are computed, into locals that nobody
else reads. What stays of the `cond` sets one local, and that becomes a conditional move (`HomeSelect.lean`). Such a loop body has no
branch, so the loop can run in hardware (`HomeLoop.lean`). A comparison in front goes behind the computed values, to its `cond`:
there it stays in the flags.

`X` is the set of the locals whose value is given up: outside the branches nobody reads them (`Stmt.ifs` refuses otherwise).
`ifs_exec`: every run of a call keeps its result, locals and memory. There is no premise.
-/
import VspaModel.Backend.Const
import VspaModel.Backend.HomeSelect

namespace Vspa.Backend.Mir
open Vspa.Backend

/-! ## Assignments that always have a value -/

/-- It reads no memory and has a value for all locals. -/
def Rvalue.total : Rvalue → Bool
  | .use _ | .unary _ _ => true
  | .binary op _ _ => canApplyB op 0#32
  | _ => false

def Rvalue.valT (e : Nat → Word) (rv : Rvalue) : Word := (rv.pureVal e).getD 0#32

/-- What a new local gets: a value, or one of two by a test. -/
inductive Item where
  | val (rv : Rvalue)
  | sel (o a b : Operand)

def Item.valT (e : Nat → Word) : Item → Word
  | .val rv => rv.valT e
  | .sel o a b => if o.val e ≠ 0#32 then a.val e else b.val e

def Item.uses : Item → LSet
  | .val rv => rv.uses
  | .sel o a b => o.uses ||| (a.uses ||| b.uses)

def Item.total : Item → Bool
  | .val rv => rv.total
  | .sel .. => true

def Item.stmt (l : Nat) : Item → Stmt
  | .val rv => .assign l rv
  | .sel o a b => .cond o [.assign l (.use a)] [.assign l (.use b)]

abbrev Items := List (Nat × Item)

def Items.stmts (as : Items) : List Stmt := as.map fun a => a.2.stmt a.1

def Items.run : Items → (Nat → Word) → (Nat → Word)
  | [], e => e
  | (l, x) :: r, e => Items.run r (setL e l (x.valT e))

/-! ## Where the values of a branch are -/

/-- Behind a branch that was computed elsewhere: local `l` has the value of this operand. -/
abbrev Whr := List (Nat × Operand)

def Whr.get : Whr → Nat → Operand
  | [], l => .loc l
  | (k, o) :: R, l => if k = l then o else Whr.get R l

def Whr.dom : Whr → LSet
  | [] => 0
  | (k, _) :: R => LSet.one k ||| Whr.dom R

def Whr.uses : Whr → LSet
  | [] => 0
  | (_, o) :: R => o.uses ||| Whr.uses R

def Operand.at_ (R : Whr) : Operand → Operand
  | .loc i => R.get i
  | .const v => .const v

def Rvalue.at_ (R : Whr) : Rvalue → Rvalue
  | .use o => .use (o.at_ R)
  | .unary op o => .unary op (o.at_ R)
  | .binary op a b => .binary op (a.at_ R) (b.at_ R)
  | rv => rv

/-- A local of `X` that is not in `avoid`, `l` if it can be. -/
def temp (X avoid : LSet) (pool : List Nat) (l : Nat) : Option Nat := (l :: pool).find? fun t => X.has t && !avoid.has t

/-- For each local of `ls`, its value from `A` or from `B`, by the test `o`, in a new local. -/
def sels (X : LSet) (pool : List Nat) (o : Operand) (A B R : Whr) (avoid : LSet) : List Nat → Option (Items × Whr)
  | [] => some ([], R)
  | l :: ls => match temp X avoid pool l with
    | some t => match sels X pool o A B R (avoid ||| LSet.one t) ls with
      | some (H, R') => some ((t, .sel o (A.get l) (B.get l)) :: H, (l, .loc t) :: R')
      | none => none
    | none => none

def setOf : List Nat → LSet
  | [] => 0
  | l :: ls => LSet.one l ||| setOf ls

mutual
/-- The locals that a statement writes, in order. -/
def Stmt.targets : Stmt → List Nat
  | .assign l _ => [l]
  | .cond _ a b => Stmt.targetsL a ++ Stmt.targetsL b
  | _ => []
def Stmt.targetsL : List Stmt → List Nat
  | [] => []
  | s :: r => s.targets ++ Stmt.targetsL r
end

/-- A branch with the results in locals of `X`, and where they are; `none` if it has more than assignments that always have a value,
and `cond`s of such (at most as many statements as the number says). `keep` stays as it is. -/
def hoist (X : LSet) (pool : List Nat) : Nat → LSet → Whr → List Stmt → Option (Items × Whr)
  | 0, _, _, _ => none
  | _ + 1, _, R, [] => some ([], R)
  | n + 1, keep, R, .assign l rv :: r =>
    if rv.total && LSet.disj (rv.uses.del R.dom) X then
      match rv.at_ R with
      | .use o => hoist X pool n keep ((l, o) :: R) r
      | rv' => match temp X (R.uses ||| keep) pool l with
        | some t => match hoist X pool n keep ((l, .loc t) :: R) r with
          | some (H, R') => some ((t, .val rv') :: H, R')
          | none => none
        | none => none
    else none
  | n + 1, keep, R, .cond o a b :: r =>
    if LSet.disj (o.uses.del R.dom) X then
      match hoist X pool n (keep ||| (o.at_ R).uses) R a with
      | some (H1, A) => match hoist X pool n (keep ||| (o.at_ R).uses ||| A.uses) R b with
        | some (H2, B) =>
          let ls := (Stmt.targetsL a ++ Stmt.targetsL b).eraseDups.filter fun l => !X.has l || R.dom.has l
          if LSet.sub ((Stmt.writesL a ||| Stmt.writesL b).del (X.del R.dom)) (setOf ls) then
            match sels X pool (o.at_ R) A B R (R.uses ||| keep ||| (o.at_ R).uses ||| A.uses ||| B.uses) ls with
            | some (H3, R3) => match hoist X pool n keep R3 r with
              | some (H4, R4) => some (H1 ++ (H2 ++ (H3 ++ H4)), R4)
              | none => none
            | none => none
          else none
        | none => none
      | none => none
    else none
  | _ + 1, _, _, _ => none

/-! ## The new `cond` -/

/-- `cond o` for each local of `ls`: its value from `A` or from `B`. -/
def lasts (o : Operand) (A B : Whr) (ls : List Nat) : Items := ls.map fun l => (l, .sel o (A.get l) (B.get l))

/-- No local is written before it is read. -/
def lastsOk (o : Operand) (A B : Whr) : List Nat → Bool
  | [] => true
  | l :: ls => !o.uses.has l && ls.all (fun k => k != l && !(A.get k).uses.has l && !(B.get k).uses.has l) && lastsOk o A B ls

/-- At most this many ops of a branch are computed for nothing. -/
def ifsMax : Nat := 6

/-- How the pass works on a function. -/
structure Plan where
  /-- the locals given up -/
  X : LSet
  /-- those of them to compute in -/
  pool : List Nat
  /-- the locals that comparisons read: set last, where two are set -/
  late : LSet

/-- What takes the place of `cond o a b`. -/
def chooseOf (W : Plan) (o : Operand) (a b : List Stmt) : Option (List Stmt) :=
  match hoist W.X W.pool 32 0 [] a with
  | some (H1, A) => match hoist W.X W.pool 32 A.uses [] b with
    | some (H2, B) =>
      let ls := (Stmt.targetsL a ++ Stmt.targetsL b).eraseDups.filter fun l => !W.X.has l
      let ls := ls.filter (!W.late.has ·) ++ ls.filter (W.late.has ·)
      if LSet.disj o.uses W.X && LSet.sub ((Stmt.writesL a ||| Stmt.writesL b).del W.X) (setOf ls) && lastsOk o A B ls &&
        (Nat.ble ls.length 2 && Nat.ble H1.length ifsMax && Nat.ble H2.length ifsMax && (selectOf a b).isNone) then
        some (Items.stmts (H1 ++ (H2 ++ lasts o A B ls))) else none
    | none => none
  | none => none

/-- `s` as an item. -/
def Stmt.item : Stmt → Option (Nat × Item)
  | .assign l rv => some (l, .val rv)
  | .cond o [.assign l (.use a)] [.assign l' (.use b)] => if l = l' then some (l, .sel o a b) else none
  | _ => none

/-- `rest` starts with a second `cond` on `c`: `c := rv` stands again in front of it, where `s` changes nothing of that. -/
def again (c : Nat) (rv : Rvalue) (s : Stmt) : List Stmt → List Stmt
  | .cond (.loc c') a b :: r => match s.item with
    | some (l, x) => if c' = c && rv.total && x.total && l != c && !rv.uses.has l && !rv.uses.has c then .assign c rv :: .cond (.loc c') a b :: r
      else .cond (.loc c') a b :: r
    | none => .cond (.loc c') a b :: r
  | r => r

/-- A `cond` on local `c`. -/
def Stmt.onLoc (c : Nat) : Stmt → Bool
  | .cond (.loc c') _ _ => c' == c
  | _ => false

/-- `c := rv` in front of `ss`, moved down to the `cond` that reads `c`; `none` if something is in the way. -/
def sink (c : Nat) (rv : Rvalue) : List Stmt → Option (List Stmt)
  | [] => none
  | s :: r => if s.onLoc c then some (.assign c rv :: s :: again c rv s r) else
    match s.item with
    | some (t, x) => if rv.total && x.total && t != c && !rv.uses.has t && !x.uses.has c then (sink c rv r).map (s :: ·) else none
    | none => none

def isTestOf : Rvalue → Bool
  | .binary op _ _ => isTest op
  | _ => false

/-- `l := l`. -/
def Stmt.isSelf : Stmt → Bool
  | .assign l (.use (.loc l')) => l == l'
  | _ => false

/-- `s` in front of `r`; a comparison goes to its `cond`. -/
def joinS (s r : List Stmt) : List Stmt := match s with
  | [.assign c rv] => if isTestOf rv then (sink c rv r).getD (s ++ r) else s ++ r
  | _ => s ++ r

mutual
/-- The new statements; `none` if one that stays reads a local of `X`. -/
def Stmt.ifs (W : Plan) : Stmt → Option (List Stmt)
  | .assign l rv => if (Stmt.assign l rv).isSelf then some [] else if LSet.disj rv.uses W.X then some [.assign l rv] else none
  | .store w p v => if LSet.disj (p.uses ||| v.uses) W.X then some [.store w p v] else none
  | .call l g args => if LSet.disj (_root_.Vspa.Backend.Mir.usesL args) W.X then some [.call l g args] else none
  | .cond o a b => match chooseOf W o a b with
    | some ss => some ss
    | none => if LSet.disj o.uses W.X then match Stmt.ifsL W a, Stmt.ifsL W b with
        | some a', some b' => some [.cond o a' b']
        | _, _ => none
      else none
  | .block b => match Stmt.ifsL W b with
    | some b' => some [.block b']
    | none => none
  | .loop b => match Stmt.ifsL W b with
    | some b' => some [.loop b']
    | none => none
  | .ret o => if LSet.disj o.uses W.X then some [.ret o] else none
  | .exit d => some [.exit d]
  | .abort => some [.abort]
def Stmt.ifsL (W : Plan) : List Stmt → Option (List Stmt)
  | [] => some []
  | s :: r => match s.ifs W with
    | some s' => match Stmt.ifsL W r with
      | some r' => some (joinS s' r')
      | none => none
    | none => none
end

/-! The choice of `X`: nothing here is trusted. -/

mutual
/-- What a branch reads before it has set it, and what is set behind it. -/
def Stmt.exposed (S : LSet) : Stmt → LSet × LSet
  | .assign l rv => (rv.uses.del S, S ||| LSet.one l)
  | .cond o a b =>
    let (U, S1) := Stmt.exposedL S a
    let (V, S2) := Stmt.exposedL S b
    (o.uses.del S ||| (U ||| V), S1 &&& S2)
  | _ => (0, S)
def Stmt.exposedL (S : LSet) : List Stmt → LSet × LSet
  | [] => (0, S)
  | s :: r =>
    let (U, S1) := s.exposed S
    let (V, S2) := Stmt.exposedL S1 r
    (U ||| V, S2)
end

mutual
/-- Whether `hoist` knows all of it. -/
def Stmt.movable : Stmt → Bool
  | .assign _ rv => rv.total
  | .cond _ a b => Stmt.movableL a && Stmt.movableL b
  | _ => false
def Stmt.movableL : List Stmt → Bool
  | [] => true
  | s :: r => s.movable && Stmt.movableL r
end

mutual
/-- The locals whose value is needed, if the `cond`s that `chooseOf` takes go. -/
def Stmt.needs (W : Plan) : Stmt → LSet
  | .assign l rv => if (Stmt.assign l rv).isSelf then 0 else rv.uses
  | .store _ p v => p.uses ||| v.uses
  | .call _ _ args => _root_.Vspa.Backend.Mir.usesL args
  | .cond o a b =>
    let all := o.uses ||| (Stmt.needsL W a ||| Stmt.needsL W b)
    if (chooseOf W o a b).isSome then o.uses else if Stmt.movableL a && Stmt.movableL b then
        let U := o.uses ||| ((Stmt.exposedL 0 a).1 ||| (Stmt.exposedL 0 b).1)
        if LSet.disj U W.X then all else U
      else all
  | .block b | .loop b => Stmt.needsL W b
  | .ret o => o.uses
  | .exit _ | .abort => 0
def Stmt.needsL (W : Plan) : List Stmt → LSet
  | [] => 0
  | s :: r => s.needs W ||| Stmt.needsL W r
end

mutual
/-- Whether `chooseOf` takes a `cond` of it. -/
def Stmt.hasIf (W : Plan) : Stmt → Bool
  | .cond o a b => (chooseOf W o a b).isSome || Stmt.hasIfL W a || Stmt.hasIfL W b
  | .block b | .loop b => Stmt.hasIfL W b
  | _ => false
def Stmt.hasIfL (W : Plan) : List Stmt → Bool
  | [] => false
  | s :: r => s.hasIf W || Stmt.hasIfL W r
end

mutual
/-- What the comparisons read. -/
def Stmt.tested : Stmt → LSet
  | .assign _ rv => if isTestOf rv then rv.uses else 0
  | .cond _ a b => Stmt.testedL a ||| Stmt.testedL b
  | .block b | .loop b => Stmt.testedL b
  | _ => 0
def Stmt.testedL : List Stmt → LSet
  | [] => 0
  | s :: r => s.tested ||| Stmt.testedL r
end

def Fn.shrink (f : Fn) : Nat → Plan → Plan
  | 0, W => W
  | n + 1, W => let Y := W.X.del (Stmt.needsL W f.body); if Y = W.X then W else Fn.shrink f n { W with X := Y }

def Fn.ifsPlan (f : Fn) : Plan :=
  let own := (List.range f.locals).filter fun l => f.params ≤ l && ((Stmt.writesL f.body).has l || !Stmt.takesAddrL f.body)
  let pool := (own.filter fun l => !(Stmt.readsL f.body).has l).take 12
  f.shrink 24 { X := setOf own, pool, late := Stmt.testedL f.body }

def Fn.ifs (f : Fn) : Fn :=
  let W := f.ifsPlan
  if Stmt.hasIfL W f.body then match Stmt.ifsL W f.body with
    | some b => { f with body := b }
    | none => f
  else f

def Program.ifs (P : Program) : Program := P.map fun f => f.keep f.ifs

/-! ## Runs of assignments -/

theorem canApply_all {op : Binary} (h : canApplyB op 0#32 = true) (b : Word) : canApplyB op b = true := by
  cases op <;> simp_all [canApplyB]

theorem Rvalue.total_eval {rv : Rvalue} (h : rv.total = true) (G : Nat → Bool) (e : Nat → Word) (m : Nat → Half) (top : Nat) :
    rv.evalG G e m top = some (rv.valT e) := by
  cases rv with
  | use o => rfl
  | unary op o => rfl
  | binary op a b =>
    have := canApply_all h (b.val e)
    rw [Rvalue.evalG_pure (by rfl)]
    simp [Rvalue.valT, Rvalue.pureVal, this]
  | _ => cases h

theorem Rvalue.valT_on {rv : Rvalue} {e e' : Nat → Word} (h : AgreeOn rv.uses e e') : rv.valT e = rv.valT e' := by
  unfold Rvalue.valT; rw [Rvalue.pureVal_on h]

theorem Item.valT_on {x : Item} {e e' : Nat → Word} (h : AgreeOn x.uses e e') : x.valT e = x.valT e' := by
  cases x with
  | val rv => exact Rvalue.valT_on h
  | sel o a b => simp only [Item.valT, Operand.val_on h.left, Operand.val_on h.right.left, Operand.val_on h.right.right]

theorem Items.run_append : ∀ (a b : Items) (e : Nat → Word), Items.run (a ++ b) e = Items.run b (Items.run a e)
  | [], _, _ => rfl
  | (_, _) :: a, b, _ => Items.run_append a b _

theorem runs_assign {G : Nat → Bool} {Q : Program} {top l : Nat} {rv : Rvalue} {r : List Stmt} {e : Nat → Word} {m : Nat → Half}
    {x : Res × (Nat → Word) × (Nat → Half)} (h : rv.total = true) :
    Runs G Q top (.assign l rv :: r) e m x ↔ Runs G Q top r (setL e l (rv.valT e)) m x := by
  constructor
  · intro ⟨f0, h0⟩
    refine ⟨f0, fun f hf => ?_⟩
    have := h0 (f + 1) (by omega)
    simpa only [execG, Rvalue.total_eval h] using this
  · intro ⟨f0, h0⟩
    exact .of (f := f0 + 1) (by simp only [execG, Rvalue.total_eval h]; exact h0 _ (Nat.le_refl _))

theorem runs_item {G : Nat → Bool} {Q : Program} {top l : Nat} {y : Item} {r : List Stmt} {e : Nat → Word} {m : Nat → Half}
    {x : Res × (Nat → Word) × (Nat → Half)} (h : y.total = true) :
    Runs G Q top (y.stmt l :: r) e m x ↔ Runs G Q top r (setL e l (y.valT e)) m x := by
  cases y with
  | val rv => exact runs_assign h
  | sel o a b =>
    simp only [Item.stmt, Item.valT]
    constructor
    · intro ⟨f0, h0⟩
      refine ⟨f0 + 2, fun f hf => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
      have := h0 (f + 3) (by omega)
      by_cases h1 : o.val e ≠ 0#32
      · simpa only [execG, if_pos h1, Rvalue.evalG, Rvalue.eval] using this
      · simpa only [execG, if_neg h1, Rvalue.evalG, Rvalue.eval] using this
    · intro ⟨f0, h0⟩
      refine .of (f := f0 + 3) ?_
      have := h0 (f0 + 2) (by omega)
      by_cases h1 : o.val e ≠ 0#32
      · simpa only [execG, if_pos h1, Rvalue.evalG, Rvalue.eval] using this
      · simpa only [execG, if_neg h1, Rvalue.evalG, Rvalue.eval] using this

theorem runs_stmts {G : Nat → Bool} {Q : Program} {top : Nat} {r : List Stmt} {m : Nat → Half}
    {x : Res × (Nat → Word) × (Nat → Half)} : ∀ {as : Items} {e : Nat → Word}, (∀ a ∈ as, a.2.total = true) →
    (Runs G Q top (as.stmts ++ r) e m x ↔ Runs G Q top r (as.run e) m x)
  | [], _, _ => Iff.rfl
  | (l, y) :: as, e, h =>
    (runs_item (h _ (List.mem_cons_self ..))).trans (runs_stmts (as := as) fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- Results of a run are the same however long it may take. -/
theorem Runs.unique {G : Nat → Bool} {Q : Program} {top : Nat} {ss : List Stmt} {e : Nat → Word} {m : Nat → Half}
    {x y : Res × (Nat → Word) × (Nat → Half)} (hx : Runs G Q top ss e m x) (hy : Runs G Q top ss e m y) : x = y := by
  obtain ⟨f, hx⟩ := hx; obtain ⟨f', hy⟩ := hy
  have := (hx (f + f') (by omega)).symm.trans (hy (f + f') (by omega))
  exact Option.some.inj this

/-! ## The comparison goes down -/

theorem setL_two {e : Nat → Word} {a b : Nat} (h : a ≠ b) (v w : Word) : setL (setL e a v) b w = setL (setL e b w) a v := by
  funext i
  simp only [setL]
  split
  · split
    · subst_vars; exact absurd rfl h
    · rfl
  · rfl

theorem Rvalue.valT_set {rv : Rvalue} {l : Nat} (h : rv.uses.has l = false) (e : Nat → Word) (v : Word) : rv.valT (setL e l v) = rv.valT e :=
  Rvalue.valT_on fun i hi => by
    have : i ≠ l := fun hl => by subst hl; rw [h] at hi; cases hi
    simp [setL, this]

theorem Item.valT_set {x : Item} {l : Nat} (h : x.uses.has l = false) (e : Nat → Word) (v : Word) : x.valT (setL e l v) = x.valT e :=
  Item.valT_on fun i hi => by
    have : i ≠ l := fun hl => by subst hl; rw [h] at hi; cases hi
    simp [setL, this]

theorem Stmt.item_spec {s : Stmt} {l : Nat} {x : Item} (h : s.item = some (l, x)) : s = x.stmt l := by
  unfold Stmt.item at h
  split at h
  · cases h; rfl
  · split at h
    · rename_i hl; subst hl; cases h; rfl
    · cases h
  · cases h

theorem again_ok {G : Nat → Bool} {Q : Program} {top c : Nat} {rv : Rvalue} {s : Stmt} {r : List Stmt} {m : Nat → Half}
    {x : Res × (Nat → Word) × (Nat → Half)} {e : Nat → Word} (hc : e c = rv.valT e) (h : Runs G Q top (s :: r) e m x) :
    Runs G Q top (s :: again c rv s r) e m x := by
  unfold again
  split
  · rename_i c' a b r
    split
    · rename_i l y hi
      split
      · rename_i hh
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', decide_eq_true_eq] at hh
        obtain ⟨⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hh
        rw [Stmt.item_spec hi, runs_item h2] at h ⊢
        rw [runs_assign h1]
        have : setL (setL e l (y.valT e)) c (rv.valT (setL e l (y.valT e))) = setL e l (y.valT e) := by
          rw [Rvalue.valT_set h4]
          funext i
          simp only [setL]
          split
          · rename_i hi; subst hi; rw [if_neg (Ne.symm h3)]; exact hc.symm
          · rfl
        rw [this]; exact h
      · exact h
    · exact h
  · exact h

theorem sink_ok {G : Nat → Bool} {Q : Program} {top c : Nat} {rv : Rvalue} {m : Nat → Half} {x : Res × (Nat → Word) × (Nat → Half)} :
    ∀ {ss out : List Stmt} {e : Nat → Word}, sink c rv ss = some out → Runs G Q top (.assign c rv :: ss) e m x → Runs G Q top out e m x
  | [], _, _, h, _ => by cases h
  | s :: r, out, e, h, hx => by
    simp only [sink] at h
    split at h
    · cases h
      by_cases ht : (rv.total && !rv.uses.has c) = true
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at ht
        rw [runs_assign ht.1] at hx ⊢
        exact again_ok (by rw [Rvalue.valT_set ht.2]; simp [setL]) hx
      · have : again c rv s r = r := by
          unfold again
          split
          · split
            · split
              · rename_i hh
                simp only [Bool.and_eq_true] at hh
                exact absurd (by simp [hh.1.1.1.1.2, hh.2]) ht
              · rfl
            · rfl
          · rfl
        rw [this]; exact hx
    · split at h
      · rename_i t y hi
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hc
          obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
          obtain ⟨out', h6, rfl⟩ := Option.map_eq_some_iff.mp h
          rw [Stmt.item_spec hi] at hx ⊢
          rw [runs_assign h1, runs_item h2, Item.valT_set h5, setL_two (Ne.symm h3)] at hx
          rw [runs_item h2]
          refine sink_ok h6 ?_
          rw [runs_assign h1, Rvalue.valT_set h4]
          exact hx
        · cases h
      · cases h

theorem Operand.val_put {o : Operand} {l : Nat} (h : o.uses.has l = false) (e : Nat → Word) (v : Word) : o.val (setL e l v) = o.val e :=
  Operand.val_on fun i hi => by
    have : i ≠ l := fun hl => by subst hl; rw [h] at hi; cases hi
    simp [setL, this]

theorem Stmt.isSelf_spec {l : Nat} {rv : Rvalue} (h : (Stmt.assign l rv).isSelf = true) : rv = .use (.loc l) := by
  unfold Stmt.isSelf at h
  split at h
  · rename_i l1 l2 hh
    cases hh
    rw [beq_iff_eq.mp h]
  · cases h

theorem joinS_ok {G : Nat → Bool} {Q : Program} {top : Nat} {s r : List Stmt} {e : Nat → Word} {m : Nat → Half}
    {x : Res × (Nat → Word) × (Nat → Half)} (h : Runs G Q top (s ++ r) e m x) : Runs G Q top (joinS s r) e m x := by
  unfold joinS
  split
  · split
    · cases hs : sink _ _ r with
      | none => exact h
      | some out => exact sink_ok hs h
    · exact h
  · exact h

/-! ## The values of a branch -/

theorem setOf_has : ∀ {ls : List Nat} {l : Nat}, (setOf ls).has l = true → l ∈ ls
  | [], _, h => by simp [setOf, LSet.has_zero] at h
  | k :: ls, l, h => by
    simp only [setOf, LSet.has_or, Bool.or_eq_true, LSet.has_one, decide_eq_true_eq] at h
    rcases h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (setOf_has h)


theorem Whr.get_off : ∀ {R : Whr} {l : Nat}, R.dom.has l = false → R.get l = .loc l
  | [], _, _ => rfl
  | (k, o) :: R, l, h => by
    simp only [Whr.dom, LSet.has_or, Bool.or_eq_false_iff, LSet.has_one, decide_eq_false_iff_not] at h
    simp only [Whr.get, if_neg h.1]
    exact Whr.get_off h.2

theorem Whr.get_uses : ∀ {R : Whr} {l i : Nat}, R.dom.has l = true → (R.get l).uses.has i = true → R.uses.has i = true
  | [], l, _, h, _ => by simp [Whr.dom, LSet.has_zero] at h
  | (k, o) :: R, l, i, h, hi => by
    simp only [Whr.get] at hi
    simp only [Whr.uses, LSet.has_or, Bool.or_eq_true]
    split at hi
    · exact .inl hi
    · rename_i hk
      simp only [Whr.dom, LSet.has_or, Bool.or_eq_true, LSet.has_one, decide_eq_true_eq] at h
      exact .inr (Whr.get_uses (h.resolve_left hk) hi)

/-- `e` is what the branch has computed; `e'` has it where `R` says, and all of it but `X` elsewhere. -/
def Whr.Inv (X : LSet) (R : Whr) (e e' : Nat → Word) : Prop :=
  ∀ l, R.dom.has l = true ∨ X.has l = false → (R.get l).val e' = e l

theorem Operand.at_val {X : LSet} {R : Whr} {e e' : Nat → Word} (h : R.Inv X e e') {o : Operand}
    (ho : ∀ i, o.uses.has i = true → R.dom.has i = true ∨ X.has i = false) : (o.at_ R).val e' = o.val e := by
  cases o with
  | const v => rfl
  | loc i => exact h i (ho i (by simp [Operand.uses, LSet.has_one]))

theorem Rvalue.at_val {X : LSet} {R : Whr} {e e' : Nat → Word} (h : R.Inv X e e') {rv : Rvalue} (ht : rv.total = true)
    (ho : ∀ i, rv.uses.has i = true → R.dom.has i = true ∨ X.has i = false) :
    (rv.at_ R).valT e' = rv.valT e ∧ (rv.at_ R).total = true := by
  cases rv with
  | use o => exact ⟨by simp [Rvalue.at_, Rvalue.valT, Rvalue.pureVal, Operand.at_val h ho], rfl⟩
  | unary op o => exact ⟨by simp [Rvalue.at_, Rvalue.valT, Rvalue.pureVal, Operand.at_val h ho], rfl⟩
  | binary op a b =>
    have ha := Operand.at_val h (o := a) fun i hi => ho i (by simp [Rvalue.uses, LSet.has_or, hi])
    have hb := Operand.at_val h (o := b) fun i hi => ho i (by simp [Rvalue.uses, LSet.has_or, hi])
    exact ⟨by simp [Rvalue.at_, Rvalue.valT, Rvalue.pureVal, ha, hb], ht⟩
  | _ => cases ht

/-- A new local gets a value that `R` does not need. -/
theorem Whr.Inv.temp {X : LSet} {R : Whr} {e e' : Nat → Word} (h : R.Inv X e e') {t : Nat} (ht : X.has t = true) (hu : R.uses.has t = false)
    (v : Word) : R.Inv X e (setL e' t v) := by
  intro l hl
  rw [← h l hl]
  refine Operand.val_on fun i hi => ?_
  have : i ≠ t := by
    rintro rfl
    by_cases hd : R.dom.has l = true
    · rw [Whr.get_uses hd hi] at hu; cases hu
    · rw [Whr.get_off (by simpa using hd)] at hi
      simp only [Operand.uses, LSet.has_one, decide_eq_true_eq] at hi
      subst hi
      rw [hl.resolve_left hd] at ht; cases ht
  simp [setL, this]

theorem Whr.Inv.put {X : LSet} {R : Whr} {e e' : Nat → Word} (h : R.Inv X e e') {l : Nat} {o : Operand} {v : Word} (hv : o.val e' = v) :
    Whr.Inv X ((l, o) :: R) (setL e l v) e' := by
  intro k hk
  simp only [Whr.get, setL]
  by_cases hl : l = k
  · rw [if_pos hl, if_pos hl.symm]; exact hv
  · rw [if_neg hl, if_neg (Ne.symm hl)]
    refine h k (hk.imp_left fun hk => ?_)
    simpa [Whr.dom, LSet.has_or, LSet.has_one, hl] using hk

/-- Items whose locals `R` does not need. -/
theorem Whr.Inv.run {X : LSet} {R : Whr} {e : Nat → Word} : ∀ {H : Items} {e' : Nat → Word},
    (∀ a ∈ H, X.has a.1 = true ∧ R.uses.has a.1 = false) → R.Inv X e e' → R.Inv X e (H.run e')
  | [], _, _, h => h
  | (t, _) :: H, _, hH, h => by
    obtain ⟨h1, h2⟩ := hH _ (List.mem_cons_self ..)
    exact Whr.Inv.run (H := H) (fun a ha => hH a (List.mem_cons_of_mem _ ha)) (h.temp h1 h2 _)

/-- A local that no item sets. -/
theorem Items.run_other : ∀ {H : Items} {e : Nat → Word} {i : Nat}, (∀ a ∈ H, a.1 ≠ i) → H.run e i = e i
  | [], _, _, _ => rfl
  | (t, x) :: H, e, i, h => by
    show Items.run H _ i = _
    rw [Items.run_other (H := H) fun a ha => h a (List.mem_cons_of_mem _ ha)]
    simp [setL, Ne.symm (h _ (List.mem_cons_self ..))]

theorem Items.run_val {H : Items} {e : Nat → Word} {o : Operand} (h : ∀ a ∈ H, o.uses.has a.1 = false) : o.val (H.run e) = o.val e :=
  Operand.val_on fun i hi => Items.run_other fun a ha hh => by have := h a ha; rw [hh, hi] at this; cases this

theorem temp_spec {X avoid : LSet} {pool : List Nat} {l t : Nat} (h : temp X avoid pool l = some t) : X.has t = true ∧ avoid.has t = false := by
  have := List.find?_some h
  simpa only [Bool.and_eq_true, Bool.not_eq_true'] using this

theorem Whr.at_uses {X : LSet} {R : Whr} {l t : Nat} (h : X.has l = false ∨ R.dom.has l = true) (ht : X.has t = true) (hu : R.uses.has t = false) :
    (R.get l).uses.has t = false := by
  cases hd : R.dom.has l with
  | true =>
    cases hc : (R.get l).uses.has t with
    | false => rfl
    | true => rw [Whr.get_uses hd hc] at hu; cases hu
  | false =>
    rw [Whr.get_off hd]
    have : l ≠ t := by rintro rfl; rw [h.resolve_right (by simp [hd])] at ht; cases ht
    simp [Operand.uses, LSet.has_one, this]

/-- Each local of `ls` has the chosen value where the new map says; the others are where they were. -/
theorem sels_ok {X : LSet} {pool : List Nat} {o : Operand} {A B R : Whr} : ∀ {ls : List Nat} {avoid : LSet} {H : Items} {R' : Whr},
    sels X pool o A B R avoid ls = some (H, R') →
    (∀ i, avoid.has i = false → o.uses.has i = false ∧ A.uses.has i = false ∧ B.uses.has i = false) →
    (∀ l ∈ ls, (X.has l = false ∨ A.dom.has l = true) ∧ (X.has l = false ∨ B.dom.has l = true)) →
    (∀ a ∈ H, a.2.total = true) ∧ (∀ a ∈ H, X.has a.1 = true ∧ avoid.has a.1 = false) ∧
    (∀ i, R'.dom.has i = true ↔ i ∈ ls ∨ R.dom.has i = true) ∧ (∀ i, R.uses.has i = true → R'.uses.has i = true) ∧
    ∀ (e' : Nat → Word) (i : Nat), (R'.get i).val (H.run e') =
      if i ∈ ls then ((if o.val e' ≠ 0#32 then A else B).get i).val e' else (R.get i).val (H.run e')
  | [], avoid, H, R', h, _, _ => by
    cases h
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), fun i => by simp, fun _ h => h, fun e' i => by simp⟩
  | l :: ls, avoid, H, R', h, hav, hd => by
    simp only [sels] at h
    split at h
    · rename_i t ht
      obtain ⟨ht, hta⟩ := temp_spec ht
      split at h
      · rename_i H1 R1 h1
        cases h
        have hav' : ∀ i, LSet.has (avoid ||| LSet.one t) i = false → avoid.has i = false := fun i hi => LSet.has_writes_left hi
        obtain ⟨s1, s2, s3, s4, s5⟩ := sels_ok h1 (fun i hi => hav i (hav' i hi)) fun k hk => hd k (List.mem_cons_of_mem _ hk)
        obtain ⟨no, na, nb⟩ := hav t hta
        refine ⟨?_, ?_, fun i => ?_, fun i hi => ?_, fun e' i => ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · rfl
          · exact s1 a ha
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact ⟨ht, hta⟩
          · exact ⟨(s2 a ha).1, hav' _ (s2 a ha).2⟩
        · simp only [Whr.dom, LSet.has_or, Bool.or_eq_true, LSet.has_one, decide_eq_true_eq, s3 i, List.mem_cons, or_assoc, eq_comm (a := l)]
        · simp only [Whr.uses, LSet.has_or, s4 i hi, Bool.or_true]
        · let v := (Item.sel o (A.get l) (B.get l)).valT e'
          show (Whr.get ((l, .loc t) :: R1) i).val (Items.run H1 (setL e' t v)) = _
          simp only [Whr.get]
          by_cases hl : l = i
          · subst hl
            rw [if_pos rfl, if_pos (List.mem_cons_self ..)]
            show Items.run H1 (setL e' t v) t = _
            rw [Items.run_other fun a ha hh => by
              have := (s2 a ha).2; rw [hh, LSet.has_or, LSet.has_one] at this; simp at this]
            simp only [setL, if_true, v, Item.valT]
            split <;> rfl
          · rw [if_neg hl, s5 (setL e' t v) i, Operand.val_put no]
            have hm : i ∈ l :: ls ↔ i ∈ ls := by simp [Ne.symm hl]
            simp only [hm]
            split
            · rename_i hi
              have := hd i (List.mem_cons_of_mem _ hi)
              split
              · exact Operand.val_put (Whr.at_uses this.1 ht na) _ _
              · exact Operand.val_put (Whr.at_uses this.2 ht nb) _ _
            · rfl
      · cases h
    · cases h

/-! ## A branch computed elsewhere -/

theorem has_or_false {S T : LSet} {i : Nat} : LSet.has (S ||| T) i = false ↔ S.has i = false ∧ T.has i = false := by
  rw [LSet.has_or, Bool.or_eq_false_iff]

/-- What `hoist` gives, whatever runs. -/
theorem hoist_static {X : LSet} {pool : List Nat} : ∀ (n : Nat) (ss : List Stmt) (keep : LSet) (R : Whr) (H : Items) (R' : Whr),
    hoist X pool n keep R ss = some (H, R') →
    (∀ a ∈ H, a.2.total = true) ∧ (∀ a ∈ H, X.has a.1 = true ∧ keep.has a.1 = false ∧ R.uses.has a.1 = false) ∧
    (∀ i, R.dom.has i = true → R'.dom.has i = true)
  | 0, _, _, _, _, _, h => by simp [hoist] at h
  | n + 1, [], keep, R, H, R', h => by
    simp only [hoist, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), fun _ h => h⟩
  | n + 1, .assign l rv :: r, keep, R, H, R', h => by
    have grow : ∀ {o : Operand} {i : Nat}, (Whr.uses ((l, o) :: R)).has i = false → R.uses.has i = false := fun h => (has_or_false.mp h).2
    have dom : ∀ {o : Operand} {i : Nat}, R.dom.has i = true → (Whr.dom ((l, o) :: R)).has i = true := fun h => by
      simp only [Whr.dom, LSet.has_or, h, Bool.or_true]
    simp only [hoist] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      split at h
      · obtain ⟨h1, h2, h3⟩ := hoist_static n r _ _ _ _ h
        exact ⟨h1, fun a ha => ⟨(h2 a ha).1, (h2 a ha).2.1, grow (h2 a ha).2.2⟩, fun i hi => h3 i (dom hi)⟩
      · split at h
        · rename_i t ht
          obtain ⟨ht, hta⟩ := temp_spec ht
          split at h
          · rename_i H1 R1 h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨h1, h2, h3⟩ := hoist_static n r _ _ _ _ h1
            refine ⟨?_, ?_, fun i hi => h3 i (dom hi)⟩ <;> intro a ha <;> rcases List.mem_cons.mp ha with rfl | ha
            · show (rv.at_ R).total = true
              have := hc.1
              cases rv <;> first | rfl | exact this | cases this
            · exact h1 a ha
            · exact ⟨ht, (has_or_false.mp hta).2, (has_or_false.mp hta).1⟩
            · exact ⟨(h2 a ha).1, (h2 a ha).2.1, grow (h2 a ha).2.2⟩
          · cases h
        · cases h
    · cases h
  | n + 1, .cond o a b :: r, keep, R, H, R', h => by
    simp only [hoist] at h
    split at h
    · split at h
      · rename_i H1 A h1
        split at h
        · rename_i H2 B h2
          split at h
          · split at h
            · rename_i H3 R3 h3
              split at h
              · rename_i H4 R4 h4
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨a1, a2, a3⟩ := hoist_static n a _ _ _ _ h1
                obtain ⟨b1, b2, b3⟩ := hoist_static n b _ _ _ _ h2
                obtain ⟨c1, c2, c3, c4, -⟩ := sels_ok h3 (fun i hi => by simp only [has_or_false] at hi; exact ⟨hi.1.1.2, hi.1.2, hi.2⟩) fun l hl => by
                  have := (List.mem_filter.mp hl).2
                  simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
                  exact ⟨this.imp_right (a3 l), this.imp_right (b3 l)⟩
                obtain ⟨d1, d2, d3⟩ := hoist_static n r _ _ _ _ h4
                refine ⟨?_, ?_, fun i hi => d3 i ((c3 i).mpr (.inr hi))⟩ <;> intro x hx <;>
                  simp only [List.mem_append] at hx <;> rcases hx with hx | hx | hx | hx
                · exact a1 x hx
                · exact b1 x hx
                · exact c1 x hx
                · exact d1 x hx
                · have := a2 x hx; simp only [has_or_false] at this; exact ⟨this.1, this.2.1.1, this.2.2⟩
                · have := b2 x hx; simp only [has_or_false] at this; exact ⟨this.1, this.2.1.1.1, this.2.2⟩
                · have := c2 x hx; simp only [has_or_false] at this; exact ⟨this.1, this.2.1.1.1.2, this.2.1.1.1.1⟩
                · refine ⟨(d2 x hx).1, (d2 x hx).2.1, ?_⟩
                  cases hu : R.uses.has x.1 with
                  | false => rfl
                  | true => have := (d2 x hx).2.2; rw [c4 _ hu] at this; cases this
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  | _ + 1, .store .. :: _, _, _, _, _, h | _ + 1, .call .. :: _, _, _, _, _, h | _ + 1, .block _ :: _, _, _, _, _, h | _ + 1, .loop _ :: _, _, _, _, _, h
  | _ + 1, .exit _ :: _, _, _, _, _, h | _ + 1, .ret _ :: _, _, _, _, _, h | _ + 1, .abort :: _, _, _, _, _, h => by simp [hoist] at h

theorem readable {X : LSet} {R : Whr} {U : LSet} (h : LSet.disj (U.del R.dom) X = true) :
    ∀ i, U.has i = true → R.dom.has i = true ∨ X.has i = false := by
  intro i hi
  cases hR : R.dom.has i with
  | true => exact .inl rfl
  | false => exact .inr (LSet.disj_spec h (by rw [LSet.has_del, hi, hR]; rfl))

/-- **A run of the branch**: it ends behind its last statement, and its values are where the map says. -/
theorem hoist_run {G : Nat → Bool} {Q : Program} {X : LSet} {pool : List Nat} : ∀ (n : Nat) (ss : List Stmt) (keep : LSet) (R : Whr) (H : Items) (R' : Whr)
    (f top : Nat) (e e' : Nat → Word) (m : Nat → Half) (r : Res × (Nat → Word) × (Nat → Half)),
    hoist X pool n keep R ss = some (H, R') → R.Inv X e e' → execG G Q f top ss e m = some r →
    ∃ es, r = (.done, es, m) ∧ R'.Inv X es (H.run e')
  | 0, _, _, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [hoist] at h
  | n + 1, [], keep, R, H, R', f, top, e, e', m, r, h, hI, hx => by
    simp only [hoist, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases f with
    | zero => simp [execG] at hx
    | succ f => simp only [execG, Option.some.injEq] at hx; exact ⟨e, hx.symm, hI⟩
  | n + 1, .assign l rv :: rest, keep, R, H, R', f, top, e, e', m, r, h, hI, hx => by
    simp only [hoist] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hv, -⟩ := Rvalue.at_val hI hc.1 (readable hc.2)
      cases f with
      | zero => simp [execG] at hx
      | succ f =>
      simp only [execG, Rvalue.total_eval hc.1] at hx
      split at h
      · rename_i o ho
        refine hoist_run n rest _ _ _ _ _ _ _ _ _ _ h (hI.put ?_) hx
        rw [ho] at hv; exact hv
      · split at h
        · rename_i t ht
          obtain ⟨ht, hta⟩ := temp_spec ht
          split at h
          · rename_i H1 R1 h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact hoist_run n rest _ _ _ _ _ _ _ (setL e' t ((rv.at_ R).valT e')) _ _ h1
              ((hI.temp ht (has_or_false.mp hta).1 ((rv.at_ R).valT e')).put (l := l) (o := .loc t) (v := rv.valT e) (by simp [Operand.val, setL, hv])) hx
          · cases h
        · cases h
    · cases h
  | n + 1, .cond o a b :: rest, keep, R, H, R', f, top, e, e', m, r, h, hI, hx => by
    simp only [hoist] at h
    split at h
    · rename_i hu
      split at h
      · rename_i H1 A h1
        split at h
        · rename_i H2 B h2
          split at h
          · rename_i hw
            split at h
            · rename_i H3 R3 h3
              split at h
              · rename_i H4 R4 h4
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨-, a2, a3⟩ := hoist_static n a _ _ _ _ h1
                obtain ⟨-, b2, b3⟩ := hoist_static n b _ _ _ _ h2
                have hls : ∀ l, l ∈ ((Stmt.targetsL a ++ Stmt.targetsL b).eraseDups.filter fun l => !X.has l || R.dom.has l) →
                    X.has l = false ∨ R.dom.has l = true := fun l hl => by
                  have := (List.mem_filter.mp hl).2
                  simpa only [Bool.or_eq_true, Bool.not_eq_true'] using this
                obtain ⟨-, c2, c3, -, c5⟩ := sels_ok h3 (fun i hi => by simp only [has_or_false] at hi; exact ⟨hi.1.1.2, hi.1.2, hi.2⟩)
                  fun l hl => ⟨(hls l hl).imp_right (a3 l), (hls l hl).imp_right (b3 l)⟩
                simp only [has_or_false] at a2 b2 c2
                -- the branch that runs
                have hov : (o.at_ R).val e' = o.val e := Operand.at_val hI (readable hu)
                have hov2 : (o.at_ R).val (H2.run (H1.run e')) = o.val e := by
                  rw [Items.run_val fun x hx => (b2 x hx).2.1.1.2, Items.run_val fun x hx => (a2 x hx).2.1.2, hov]
                have IR1 : R.Inv X e (H1.run e') := hI.run fun x hx => ⟨(a2 x hx).1, (a2 x hx).2.2⟩
                have IR2 : R.Inv X e (H2.run (H1.run e')) := IR1.run fun x hx => ⟨(b2 x hx).1, (b2 x hx).2.2⟩
                have IR3 : R.Inv X e (H3.run (H2.run (H1.run e'))) := IR2.run fun x hx => ⟨(c2 x hx).1, (c2 x hx).2.1.1.1.1⟩
                have branch : ∀ f' r1, execG G Q f' top (if o.val e ≠ 0#32 then a else b) e m = some r1 →
                    ∃ es, r1 = (.done, es, m) ∧ R3.Inv X es (H3.run (H2.run (H1.run e'))) := by
                  intro f' r1 hb
                  have key : ∃ es, r1 = (.done, es, m) ∧ (if o.val e ≠ 0#32 then A else B).Inv X es (H2.run (H1.run e')) := by
                    by_cases h0 : o.val e ≠ 0#32
                    · rw [if_pos h0] at hb ⊢
                      obtain ⟨es, x1, x2⟩ := hoist_run n a _ _ _ _ _ _ _ _ _ _ h1 hI hb
                      exact ⟨es, x1, x2.run fun x hx => ⟨(b2 x hx).1, (b2 x hx).2.1.2⟩⟩
                    · rw [if_neg h0] at hb ⊢
                      exact hoist_run n b _ _ _ _ _ _ _ _ _ _ h2 IR1 hb
                  obtain ⟨es, rfl, hT⟩ := key
                  refine ⟨es, rfl, fun i hi => ?_⟩
                  rw [c5, hov2]
                  split
                  · rename_i hil
                    refine hT i ?_
                    rcases hls i hil with h | h
                    · exact .inr h
                    · refine .inl ?_
                      split
                      · exact a3 i h
                      · exact b3 i h
                  · rename_i hil
                    have hi' : R.dom.has i = true ∨ X.has i = false := hi.imp_left fun h => ((c3 i).mp h).resolve_left hil
                    have hnw : LSet.has (Stmt.writesL a ||| Stmt.writesL b) i = false := by
                      cases hwi : LSet.has (Stmt.writesL a ||| Stmt.writesL b) i with
                      | false => rfl
                      | true =>
                        refine absurd (setOf_has (LSet.sub_spec hw ?_)) hil
                        rw [LSet.has_del, LSet.has_del, hwi]
                        rcases hi' with h | h <;> simp [h]
                    rw [IR3 i hi']
                    refine (execG_kept G Q _ _ _ _ _ _ _ _ hb i ?_).symm
                    split
                    · exact LSet.has_writes_left hnw
                    · exact LSet.has_writes_right hnw
                -- then the rest
                rw [Items.run_append, Items.run_append, Items.run_append]
                cases f with
                | zero => simp [execG] at hx
                | succ f =>
                simp only [execG] at hx
                cases hb : execG G Q f top (if o.val e ≠ 0#32 then a else b) e m with
                | none => rw [hb] at hx; simp at hx
                | some y =>
                rw [hb] at hx
                obtain ⟨es, rfl, hI3⟩ := branch _ _ hb
                exact hoist_run n rest _ _ _ _ _ _ _ _ _ _ h4 hI3 hx
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  | _ + 1, .store .. :: _, _, _, _, _, _, _, _, _, _, _, h, _, _ | _ + 1, .call .. :: _, _, _, _, _, _, _, _, _, _, _, h, _, _
  | _ + 1, .block _ :: _, _, _, _, _, _, _, _, _, _, _, h, _, _ | _ + 1, .loop _ :: _, _, _, _, _, _, _, _, _, _, _, h, _, _
  | _ + 1, .exit _ :: _, _, _, _, _, _, _, _, _, _, _, h, _, _ | _ + 1, .ret _ :: _, _, _, _, _, _, _, _, _, _, _, h, _, _
  | _ + 1, .abort :: _, _, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [hoist] at h

/-! ## The new `cond` -/

theorem lasts_total {o : Operand} {A B : Whr} {ls : List Nat} : ∀ a ∈ lasts o A B ls, a.2.total = true := by
  intro a ha
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp ha
  rfl

theorem lasts_ok {o : Operand} {A B : Whr} : ∀ {ls : List Nat} {e : Nat → Word}, lastsOk o A B ls = true →
    ∀ i, (lasts o A B ls).run e i = if i ∈ ls then ((if o.val e ≠ 0#32 then A else B).get i).val e else e i
  | [], e, _ => fun i => by simp [lasts, Items.run]
  | l :: ls, e, h => fun i => by
    simp only [lastsOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, bne_iff_ne] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    let v := (Item.sel o (A.get l) (B.get l)).valT e
    show (lasts o A B ls).run (setL e l v) i = _
    rw [lasts_ok h3 i, Operand.val_put h1]
    by_cases hi : i ∈ ls
    · obtain ⟨⟨h4, h5⟩, h6⟩ := h2 i hi
      rw [if_pos hi, if_pos (List.mem_cons_of_mem _ hi)]
      split
      · exact Operand.val_put h5 e v
      · exact Operand.val_put h6 e v
    · rw [if_neg hi]
      by_cases hl : i = l
      · subst hl
        simp only [setL, if_true, List.mem_cons_self, v, Item.valT]
        split <;> rfl
      · rw [if_neg (by simp [hl, hi])]; simp [setL, hl]

/-- The locals but `X` are the same. -/
def OffS (X : LSet) (e e' : Nat → Word) : Prop := ∀ i, X.has i = false → e' i = e i

theorem OffS.set {X : LSet} {e e' : Nat → Word} (h : OffS X e e') (l : Nat) (v : Word) : OffS X (setL e l v) (setL e' l v) := fun i hi => by
  simp only [setL]; split
  · rfl
  · exact h i hi

theorem OffS.agree {X U : LSet} {e e' : Nat → Word} (h : OffS X e e') (hu : LSet.disj U X = true) : AgreeOn U e' e :=
  fun i hi => h i (LSet.disj_spec hu hi)

/-- What takes the place of a run with result `r`. -/
def IfsOk (G : Nat → Bool) (Q : Program) (X : LSet) (top : Nat) (out : List Stmt) (e' : Nat → Word)
    (m : Nat → Half) (r : Res × (Nat → Word) × (Nat → Half)) : Prop :=
  ∃ e1, Runs G Q top out e' m (r.1, e1, r.2.2) ∧ OffS X r.2.1 e1

theorem choose_ok {G : Nat → Bool} {Q : Program} {W : Plan} {top f : Nat} {o : Operand} {a b out : List Stmt}
    {e e' : Nat → Word} {m : Nat → Half} {r : Res × (Nat → Word) × (Nat → Half)} (hs : chooseOf W o a b = some out)
    (hR : OffS W.X e e') (h : execG G Q f top (if o.val e ≠ 0#32 then a else b) e m = some r) : IfsOk G Q W.X top out e' m r := by
  unfold chooseOf at hs
  split at hs
  · rename_i H1 A h1
    split at hs
    · rename_i H2 B h2
      simp only at hs
      split at hs
      · rename_i hc
        obtain rfl := Option.some.inj hs
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨hu, hw⟩, hl⟩, -⟩ := hc
        obtain ⟨t1, k1, -⟩ := hoist_static _ a _ _ _ _ h1
        obtain ⟨t2, k2, -⟩ := hoist_static _ b _ _ _ _ h2
        have I0 : ∀ {x y : Nat → Word}, OffS W.X x y → Whr.Inv W.X [] x y := fun h i hi =>
          h i (hi.resolve_left (by simp [Whr.dom, LSet.has_zero]))
        have off : ∀ {H : Items} {x : Nat → Word}, (∀ a ∈ H, W.X.has a.1 = true) → OffS W.X e x → OffS W.X e (H.run x) := by
          intro H x hH hx i hi
          rw [Items.run_other fun a ha hh => by have := hH a ha; rw [hh, hi] at this; cases this]
          exact hx i hi
        have R1 : OffS W.X e (H1.run e') := off (fun a ha => (k1 a ha).1) hR
        have R2 : OffS W.X e (H2.run (H1.run e')) := off (fun a ha => (k2 a ha).1) R1
        have ho : o.val (H2.run (H1.run e')) = o.val e := Operand.val_on (R2.agree hu)
        have key : ∃ es, r = (.done, es, m) ∧ (if o.val e ≠ 0#32 then A else B).Inv W.X es (H2.run (H1.run e')) := by
          by_cases h0 : o.val e ≠ 0#32
          · rw [if_pos h0] at h ⊢
            obtain ⟨es, x1, x2⟩ := hoist_run _ a _ _ _ _ _ _ _ _ _ _ h1 (I0 hR) h
            exact ⟨es, x1, x2.run fun x hx => ⟨(k2 x hx).1, (k2 x hx).2.1⟩⟩
          · rw [if_neg h0] at h ⊢
            exact hoist_run _ b _ _ _ _ _ _ _ _ _ _ h2 (I0 R1) h
        obtain ⟨es, rfl, hT⟩ := key
        have tt : ∀ ls, ∀ x ∈ H1 ++ (H2 ++ lasts o A B ls), x.2.total = true := by
          intro ls x hx
          simp only [List.mem_append] at hx
          rcases hx with hx | hx | hx
          · exact t1 x hx
          · exact t2 x hx
          · exact lasts_total x hx
        have run0 : ∀ ls, Runs G Q top (Items.stmts (H1 ++ (H2 ++ lasts o A B ls))) e' m (.done, Items.run (H1 ++ (H2 ++ lasts o A B ls)) e', m) := fun ls => by
          have := (runs_stmts (G := G) (Q := Q) (top := top) (r := []) (m := m) (e := e')
            (x := (.done, Items.run (H1 ++ (H2 ++ lasts o A B ls)) e', m)) (tt ls)).mpr (.of (f := 1) (by simp only [execG]))
          rwa [List.append_nil] at this
        refine ⟨_, run0 _, fun i hi => ?_⟩
        rw [Items.run_append, Items.run_append, lasts_ok hl, ho]
        split
        · exact hT i (.inr hi)
        · rename_i hn
          rw [R2 i hi]
          refine (execG_kept G Q _ _ _ _ _ _ _ _ h i ?_).symm
          have hnw : LSet.has (Stmt.writesL a ||| Stmt.writesL b) i = false := by
            cases hwi : LSet.has (Stmt.writesL a ||| Stmt.writesL b) i with
            | false => rfl
            | true => exact absurd (setOf_has (LSet.sub_spec hw (by rw [LSet.has_del, hwi, hi]; rfl))) hn
          split
          · exact LSet.has_writes_left hnw
          · exact LSet.has_writes_right hnw
      · cases hs
    · cases hs
  · cases hs

/-! ## The pass keeps every run -/

theorem ifs_exec_list (G : Nat → Bool) {Q : Program} (W : Plan) : ∀ f top ss out e e' m r,
    OffS W.X e e' → Stmt.ifsL W ss = some out → execG G Q f top ss e m = some r → IfsOk G Q W.X top out e' m r := by
  intro f
  induction f using Nat.strongRecOn with
  | _ f IH =>
  intro top ss out e e' m r hR hs h
  cases ss with
  | nil =>
    cases f with
    | zero => simp [execG] at h
    | succ f =>
      simp only [execG, Option.some.injEq] at h; subst h
      simp only [Stmt.ifsL, Option.some.injEq] at hs; subst hs
      exact ⟨e', .of (f := 1) (by simp only [execG]), hR⟩
  | cons s rest =>
  have step : ∀ r out, s.ifs W = some out → execG G Q f top [s] e m = some r → IfsOk G Q W.X top out e' m r := by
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
      simp only [Stmt.ifs] at hs
      split at hs
      · rename_i hu
        obtain rfl := Option.some.inj hs
        obtain rfl := Stmt.isSelf_spec hu
        simp only [Rvalue.evalG, Rvalue.eval, Option.some.injEq] at hv; subst hv
        refine ⟨e', .of (f := 1) (by simp only [execG]), fun i hi => ?_⟩
        show e' i = if i = l then e l else e i
        split
        · rename_i h; subst h; exact hR i hi
        · exact hR i hi
      split at hs
      · rename_i hu
        obtain rfl := Option.some.inj hs
        have hv' : rv.evalG G e' m top = some v := by rw [Rvalue.evalG_on (hR.agree hu)]; exact hv
        exact ⟨_, .of (f := 2) (by simp only [execG, hv']), hR.set l v⟩
      · cases hs
    | store w p v =>
      simp only [Stmt.ifs] at hs
      split at hs
      · rename_i hu
        obtain rfl := Option.some.inj hs
        have ha := hR.agree hu
        have h1 : p.val e' = p.val e := Operand.val_on ha.left
        have h2 : v.val e' = v.val e := Operand.val_on ha.right
        simp only [execG] at h
        split at h
        · rename_i hs; have := fin h; subst this
          exact ⟨e', .of (f := 2) (by simp only [execG, h1, h2, hs, if_true]), hR⟩
        · simp at h
      · cases hs
    | call l g args =>
      simp only [Stmt.ifs] at hs
      split at hs
      · rename_i hu
        obtain rfl := Option.some.inj hs
        have hvs := vals_on (hR.agree hu)
        have ha : args.map (·.val e') = args.map (·.val e) := List.map_congr_left hvs
        cases g with
        | foreign g =>
          rw [execG_foreign] at h
          split at h
          · rename_i hs; have := fin h; subst this
            refine ⟨g.put e' l (g.sem (args.map (·.val e)) m).1, .of (f := 2) (by rw [execG_foreign, ha, if_pos hs]; simp only [execG]), ?_⟩
            unfold Foreign.put; split
            · exact hR.set l _
            · exact hR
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
            exact ⟨setL e' l v, .callG hf hc' (.of (f := 1) (by simp only [execG])), hR.set l v⟩
          | abort =>
            simp only [Option.some.injEq] at h; subst h
            exact ⟨e', .callAbort hf hc', hR⟩
          | done => simp at h
          | exit d => simp at h
      · cases hs
    | cond o a b =>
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
      simp only [Stmt.ifs] at hs
      split at hs
      · rename_i ss hsel
        obtain rfl := Option.some.inj hs
        exact choose_ok hsel hR hc
      · split at hs
        · rename_i hu
          split at hs
          · rename_i a' b' ha hb
            obtain rfl := Option.some.inj hs
            have hv : o.val e' = o.val e := Operand.val_on (hR.agree hu)
            have out : ∀ e1, Runs G Q top (if o.val e ≠ 0#32 then a' else b') e' m (r.1, e1, r.2.2) →
                Runs G Q top [.cond o a' b'] e' m (r.1, e1, r.2.2) := by
              intro e1 ⟨f0, h0⟩
              refine .of (f := f0 + 2) ?_
              simp only [execG, hv]
              rw [h0 _ (by omega)]
              obtain ⟨r1, e1, m1⟩ := r
              cases r1 <;> rfl
            by_cases h0 : o.val e ≠ 0#32
            · rw [if_pos h0] at hc
              obtain ⟨e1, x1, x2⟩ := ih _ _ _ _ _ _ _ hR ha hc
              exact ⟨e1, out e1 (by rw [if_pos h0]; exact x1), x2⟩
            · rw [if_neg h0] at hc
              obtain ⟨e1, x1, x2⟩ := ih _ _ _ _ _ _ _ hR hb hc
              exact ⟨e1, out e1 (by rw [if_neg h0]; exact x1), x2⟩
          · cases hs
        · cases hs
    | block b =>
      simp only [Stmt.ifs] at hs
      split at hs
      · rename_i b' hb
        obtain rfl := Option.some.inj hs
        simp only [execG] at h
        cases hc : execG G Q f top b e m with
        | none => rw [hc] at h; simp at h
        | some y =>
        rw [hc] at h
        obtain ⟨e1', ⟨f0, hs⟩, hR1⟩ := ih _ _ _ _ _ _ _ hR hb hc
        obtain ⟨r1, e1, m1⟩ := y
        have hs := hs (f0 + 1) (by omega)
        cases r1 with
        | done => have := fin h; subst this
                  exact ⟨e1', .of (f := f0 + 2) (by simp only [execG, hs]), hR1⟩
        | exit d => cases d with
          | zero => have := fin h; subst this
                    exact ⟨e1', .of (f := f0 + 2) (by simp only [execG, hs]), hR1⟩
          | succ d => simp only [Option.some.injEq] at h; subst h
                      exact ⟨e1', .of (f := f0 + 2) (by simp only [execG, hs]), hR1⟩
        | _ => simp only [Option.some.injEq] at h; subst h
               exact ⟨e1', .of (f := f0 + 2) (by simp only [execG, hs]), hR1⟩
      · cases hs
    | loop b =>
      simp only [Stmt.ifs] at hs
      split at hs
      · rename_i b' hb
        obtain rfl := Option.some.inj hs
        have main : ∀ f0, f0 ≤ f + 1 → ∀ e e' m, OffS W.X e e' → execG G Q f0 top [.loop b] e m = some r → IfsOk G Q W.X top [.loop b'] e' m r := by
          intro f0
          induction f0 with
          | zero => intro _ e e' m _ h; simp [execG] at h
          | succ f0 ihl =>
          intro hle e e' m hR h
          simp only [execG] at h
          cases hc : execG G Q f0 top b e m with
          | none => rw [hc] at h; simp at h
          | some y =>
          rw [hc] at h
          obtain ⟨e1', ⟨f1, hs⟩, hR1⟩ := IH f0 (by omega) _ _ _ _ _ _ _ hR hb hc
          obtain ⟨r1, e1, m1⟩ := y
          have again : execG G Q f0 top [.loop b] e1 m1 = some r → IfsOk G Q W.X top [.loop b'] e1' m1 r :=
            ihl (by omega) _ _ _ hR1
          cases r1 with
          | done =>
            obtain ⟨e2, ⟨f2, h1⟩, h2⟩ := again h
            exact ⟨e2, .of (f := f1 + f2 + 1) (by simp only [execG, hs (f1 + f2) (by omega)]; exact h1 _ (by omega)), h2⟩
          | exit d => cases d with
            | zero =>
              obtain ⟨e2, ⟨f2, h1⟩, h2⟩ := again h
              exact ⟨e2, .of (f := f1 + f2 + 1) (by simp only [execG, hs (f1 + f2) (by omega)]; exact h1 _ (by omega)), h2⟩
            | succ d => simp only [Option.some.injEq] at h; subst h
                        exact ⟨e1', .of (f := f1 + 1) (by simp only [execG, hs f1 (Nat.le_refl _)]), hR1⟩
          | _ => simp only [Option.some.injEq] at h; subst h
                 exact ⟨e1', .of (f := f1 + 1) (by simp only [execG, hs f1 (Nat.le_refl _)]), hR1⟩
        exact main (f + 1) (Nat.le_refl _) e e' m hR h
      · cases hs
    | exit d =>
      simp only [execG, Option.some.injEq] at h; subst h
      simp only [Stmt.ifs, Option.some.injEq] at hs; subst hs
      exact ⟨e', .of (f := 1) (by simp only [execG]), hR⟩
    | ret o =>
      simp only [execG, Option.some.injEq] at h; subst h
      simp only [Stmt.ifs] at hs
      split at hs
      · rename_i hu
        obtain rfl := Option.some.inj hs
        have hv : o.val e' = o.val e := Operand.val_on (hR.agree hu)
        exact ⟨e', .of (f := 1) (by simp only [execG, hv]), hR⟩
      · cases hs
    | abort =>
      simp only [execG, Option.some.injEq] at h; subst h
      simp only [Stmt.ifs, Option.some.injEq] at hs; subst hs
      exact ⟨e', .of (f := 1) (by simp only [execG]), hR⟩
  simp only [Stmt.ifsL] at hs
  split at hs
  · rename_i s' hs1
    split at hs
    · rename_i r' hs2
      obtain rfl := Option.some.inj hs
      rcases execG_cons h with ⟨e1, m1, h1, f', hf, h2⟩ | ⟨h1, hr⟩
      · obtain ⟨e1', x1, x2⟩ := step _ _ hs1 h1
        obtain ⟨e2', y1, y2⟩ := IH f' hf _ _ _ _ _ _ _ x2 hs2 h2
        exact ⟨e2', joinS_ok (x1.append y1), y2⟩
      · obtain ⟨e1', x1, x2⟩ := step _ _ hs1 h1
        exact ⟨e1', joinS_ok (x1.early hr), x2⟩
    · cases hs
  · cases hs

/-- **The pass keeps every run of a call.** -/
theorem ifs_exec (G : Nat → Bool) (P : Program) (f top l : Nat) (g : Callee) (args : List Operand)
    (e : Nat → Word) (m : Nat → Half) (r : Res × (Nat → Word) × (Nat → Half))
    (h : execG G P f top [.call l g args] e m = some r) :
    ∃ f', execG G P.ifs f' top [.call l g args] e m = some r := by
  obtain ⟨f0, x⟩ := prog_pass (F := fun f => f.keep f.ifs) (K := fun _ => True) (fun _ => Fn.keep_name _ _)
    (fun _ => Fn.keeps_keep _ _) (fun _ _ _ _ => trivial) false (by simp) (fun g G top e m x _ _ hx => Fn.keep_cases
      (C := fun g => ∃ e1, Runs G (P.map fun f => f.keep f.ifs) top g.body e m (x.1, e1, x.2.2)) ⟨x.2.1, hx⟩ fun _ => by
        unfold Fn.ifs
        simp only
        split
        · split
          · rename_i b hb
            obtain ⟨k, hx⟩ := hx
            obtain ⟨e1, h3, -⟩ := ifs_exec_list G _ k top g.body b e e m x (fun _ _ => rfl) hb (hx k (Nat.le_refl _))
            exact ⟨e1, h3⟩
          · exact ⟨x.2.1, hx⟩
        · exact ⟨x.2.1, hx⟩) f G top _ e m r trivial (by simp) h
  exact ⟨f0, x f0 (Nat.le_refl _)⟩

end Vspa.Backend.Mir
