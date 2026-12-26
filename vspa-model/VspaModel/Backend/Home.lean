/-
Homes (docs/REGALLOC.md): where a function's locals live, the certificate the allocator
hands over (`Alloc`), and the check that it is good for a body (`Alloc.ok`). The driver forms, the
theorem and the measurements all use these definitions.

The live sets are in Backend/Live.lean.
-/
import VspaModel.Backend.Live
import VspaModel.Backend.TranslationProofs

namespace Vspa.Backend.Mir

open Vspa.Backend

/-! ## The certificate -/

/-- What the allocator hands over for one function. A local in none of the sets lives in its frame word, as
today (`slot l`), which `[sp-k]` must reach (`maxNear`). -/
structure Alloc where
  /-- `regs[r]`: the locals whose home is `g r`. Missing entries are empty. -/
  regs : List LSet := []
  /-- Locals nobody reads after they are written: their assignments make no code. -/
  dead : LSet := 0
  /-- Part 2. Locals that are only the word of the `cond` right behind their comparison: they live in the flags. -/
  fused : LSet := 0
  /-- `(j, n)`: the caller's `g (8 + j)` is kept in the frame word of local `n`, which must live elsewhere. -/
  saves : List (Nat × Nat) := []
  /-- The locals whose frame words belong to stack arrays, as the front end laid them out. That the
  guard meets this frame only in these words is a premise of the theorem, not checked here. -/
  arrays : LSet := 0
  /-- Part 4. `adrs[a]`: the locals whose home is `a a`, which holds the address halved. Such a local is only
  read by a load or store of a word with the step `p := p + 4` right behind it. -/
  adrs : List LSet := []
  /-- Counted loops run in hardware (`hwOk`). -/
  hw : Bool := false
  /-- Counters of such loops that nobody reads but the loop's own test: in hardware their steps make no code (`Alloc.cut`). -/
  free : LSet := 0
  deriving Repr

/-- Where a local lives. An `a` register holds an address halved. -/
inductive Home where
  | frame
  | reg (r : G)
  | dead
  | fused
  | adr (a : A)
  deriving Repr, DecidableEq

/-- The scratch registers of the driver forms. They are no home, and hold nothing between statements. -/
def scr0 : G := 6
def scr1 : G := 5

/-- The certificate for the body of a loop in hardware whose counter `i` nobody reads: `i` is dead there. -/
def Alloc.cut (al : Alloc) (i : Nat) : Alloc :=
  { al with regs := al.regs.map (·.del (LSet.one i)), dead := al.dead ||| LSet.one i }

def Alloc.inReg (al : Alloc) (r : Nat) : LSet := al.regs.getD r 0

def findReg (l : Nat) : List LSet → Nat → Option G
  | [], _ => none
  | S :: Ss, r => if S.has l then (if h : r < 12 then some ⟨r, h⟩ else none) else findReg l Ss (r + 1)

/-- `a0` to `a9`: `ta` is the driver's own, and the frame's links keep `a12` and up. -/
def findAdr (l : Nat) : List LSet → Nat → Option A
  | [], _ => none
  | S :: Ss, r => if S.has l then (if h : r < 10 then some ⟨r, by omega⟩ else none) else findAdr l Ss (r + 1)

def Alloc.inAdr (al : Alloc) (a : Nat) : LSet := al.adrs.getD a 0

def Alloc.home (al : Alloc) (l : Nat) : Home :=
  match findReg l al.regs 0 with
  | some r => .reg r
  | none => if al.dead.has l then .dead else if al.fused.has l then .fused else
    match findAdr l al.adrs 0 with
    | some a => .adr a
    | none => .frame

/-- The locals with a home in `g a` to `g (b - 1)`. -/
def Alloc.inRange (al : Alloc) (a b : Nat) : LSet :=
  ((al.regs.take b).drop a).foldr (· ||| ·) 0

/-- The locals with a home in an `a` register. -/
def Alloc.inAdrs (al : Alloc) : LSet := al.adrs.foldr (· ||| ·) 0

/-- The locals a call destroys: those in `g0` to `g7` and in the `a` registers. -/
def Alloc.caller (al : Alloc) : LSet := al.inRange 0 8 ||| al.inAdrs

/-! ## The check -/

/-- The highest local whose frame word `[sp-k]` reaches: `2 * (l + 2) ≤ spMax`. -/
def maxNear : Nat := 135

/-- The operand has a value in its home. -/
def Alloc.reads (al : Alloc) : Operand → Bool
  | .const _ => true
  | .loc i => match al.home i with
    | .frame => Nat.ble i maxNear
    | .reg _ => true
    | _ => false

/-- How many half-words an access takes, and its address steps (not for bytes). -/
def _root_.Vspa.Backend.Width.halves : Width → Nat
  | .bits32 => 2
  | _ => 1

/-- That step in bytes. -/
def _root_.Vspa.Backend.Width.step (w : Width) : Word := BitVec.ofNat 32 (2 * w.halves)

/-- The `a` register that holds the address of a word or half-word at `p`, halved. -/
def Alloc.adrIn (al : Alloc) (w : Width) (p : Operand) : Option A :=
  match w, p with
  | .bits8, _ | _, .const _ => none
  | _, .loc i => match al.home i with | .adr a => some a | _ => none

/-- An access has its address: in its home as a value, or halved in an `a` register. -/
def Alloc.readsAt (al : Alloc) (w : Width) (p : Operand) : Bool := al.reads p || (al.adrIn w p).isSome

/-- Writing local `l` with `out` live behind it hurts no other live local. `same` is the source of a
copy `l := i`: it may share the register. -/
def Alloc.writes (al : Alloc) (out same : LSet) (l : Nat) : Bool :=
  !al.arrays.has l && match al.home l with
    | .frame => Nat.ble l maxNear
    | .reg r => LSet.sub (out &&& al.inReg r.val) (LSet.one l ||| same)
    | .dead => !out.has l
    | .fused => false
    | .adr a => LSet.sub (out &&& al.inAdr a.val) (LSet.one l)

def Rvalue.source : Rvalue → LSet
  | .use o => o.uses
  | _ => 0

def Rvalue.reads (al : Alloc) : Rvalue → Bool
  | .use o | .unary _ o => al.reads o
  | .load w o => al.readsAt w o
  | .elem b i => al.readsAt .bits32 b && al.reads i
  | .elemH _ b i => al.readsAt .bits16 b && al.reads i
  | .binary _ a b => al.reads a && al.reads b
  | .addrOf _ => true

/-- The arguments can be moved to `g0`, `g1`, … one after the other: none is read from a register
that an earlier one was moved to. (Stack arguments, from the 7th on, are stored first.) -/
def Alloc.argsOk (al : Alloc) : Nat → List Operand → Bool
  | _, [] => true
  | i, o :: os => al.reads o && LSet.disj o.uses (al.inRange 0 (min i 6)) && al.argsOk (i + 1) os

/-- The integer arguments of a C routine, in order: they go to `g0`, `g1`, …. -/
def intArgs : List CArg → List Operand → List Operand
  | .int :: ks, o :: os => o :: intArgs ks os
  | _ :: ks, _ :: os => intArgs ks os
  | _, _ => []

/-- The number of the one bit of `v`. -/
def bitOf (v : Word) : Option Nat := (List.range 32).find? fun n => v == 1#32 <<< n

theorem bitOf_eq {v : Word} {n : Nat} (h : bitOf v = some n) : v = 1#32 <<< n := by
  have := List.find?_some h
  simpa using this

/-- The bit that `x op y` looks at: `x & (1 << n)`. -/
def testBit : Binary → Operand → Option Nat
  | .and, .const v => bitOf v
  | _, _ => none

/-- A comparison or the test of a bit, whose word a `cond` can take from the flags. -/
def Rvalue.compares : Rvalue → Bool
  | .binary .and _ (.const v) => (bitOf v).isSome
  | .binary .isEqual _ _ | .binary .isBelow _ _ | .binary .isLess _ _ => true
  | _ => false

/-- `q := q + 4` behind a word, `q := q + 2` behind a half-word, for a `q` that lives in an `a` register: that register. -/
def Alloc.stepOf (al : Alloc) (w : Width) (p : Operand) (q : Nat) (rv : Rvalue) : Option A :=
  match p, rv, al.home q with
  | .loc p, .binary .add (.loc q') (.const c), .adr a =>
    if Nat.beq p q && Nat.beq q' q && decide (c = w.step ∧ w ≠ .bits8) then some a else none
  | _, _, _ => none

/-- A load or store at `q` and the step of `q` right behind it: one op does both. -/
def Alloc.postHd (al : Alloc) : List Stmt → Option A
  | .assign _ (.load w p) :: .assign q rv :: _ => al.stepOf w p q rv
  | .assign _ (.elemH true p (.const i)) :: .assign q rv :: _ => if i = 0#32 then al.stepOf .bits16 p q rv else none
  | .store w p _ :: .assign q rv :: _ => al.stepOf w p q rv
  | _ => none

/-- The operator, the width and the address of a store by index, for a half-word (`h`) or a word. -/
def idxOp (h : Bool) : Binary := if h then .atHalf else .atWord
def idxW (h : Bool) : Width := if h then .bits16 else .bits32
def idxAddr (h : Bool) (b i : Word) : Word := if h then halfAddr b i else elemAddr b i

/-- `q := address of b[i]` and the store of a word there, for a `q` that has no home: one op does both (`st.x2`); the same for a
half-word (`sth`). Whether it is one, the base and the index. -/
def Alloc.idxHd (al : Alloc) : List Stmt → Option (Bool × Operand × Operand)
  | .assign q (.binary .atWord b i) :: .store .bits32 (.loc q') _ :: _ => if al.fused.has q && Nat.beq q' q then some (false, b, i) else none
  | .assign q (.binary .atHalf b i) :: .store .bits16 (.loc q') _ :: _ => if al.fused.has q && Nat.beq q' q then some (true, b, i) else none
  | _ => none

/-- A home that a load can write. -/
def Home.holdsWord : Home → Bool
  | .frame | .reg _ => true
  | _ => false

mutual
def Alloc.okS (al : Alloc) (ex : List LSet) (out : LSet) : Stmt → Bool
  | .assign l rv => match al.home l with
    | .dead => al.writes out 0 l
    | _ => rv.reads al && al.writes out rv.source l
  | .store w p v => al.readsAt w p && al.reads v
  | .call l f args =>
    let kept := if f.writes then out.del (LSet.one l) else out
    (match f with
      | .fn _ => al.argsOk 0 args
      | .foreign g => args.all al.reads && al.argsOk 0 (intArgs g.kinds args)) &&
    LSet.disj kept al.caller && (!f.writes || al.writes out 0 l)
  | .cond o a b => al.reads o && al.okL ex out a && al.okL ex out b
  | .block b => al.okL (out :: ex) out b
  | .loop b =>
    let H := loopHead fun H => Stmt.liveL al.dead (H :: ex) H b
    LSet.sub (Stmt.liveL al.dead (H :: ex) H b) H && al.okL (H :: ex) H b &&
      -- the body once more without its counter, if that is to have no code
      match b with
      | .assign l (.binary _ (.loc i) _) :: .cond _ a [.exit (d + 1)] :: r =>
        if al.free.has i then
          let K := H.del (LSet.one l ||| LSet.one i)
          let R := Stmt.liveL (al.cut i).dead (K :: ex) K r
          !al.fused.has i && !(ex.getD d 0).has i && LSet.sub (Stmt.liveL (al.cut i).dead (K :: ex) R a) K &&
            (al.cut i).okL (K :: ex) R a && (al.cut i).okL (K :: ex) K r
        else true
      | _ => true
  | .exit d => Nat.blt d ex.length
  | .ret o => al.reads o
  | .abort => true
def Alloc.okL (al : Alloc) (ex : List LSet) (out : LSet) : List Stmt → Bool
  | [] => true
  | .assign l rv :: .cond o a b :: r =>
    if al.fused.has l then
      let after := Stmt.liveL al.dead ex out r
      let behind := Stmt.liveL al.dead ex after a ||| Stmt.liveL al.dead ex after b
      -- part 2: the comparison and the branch as one form
      rv.compares && rv.reads al && Nat.beq o.uses (LSet.one l) && !behind.has l && !al.arrays.has l &&
        al.okL ex after a && al.okL ex after b && al.okL ex out r
    else al.okS ex (Stmt.liveL al.dead ex out (.cond o a b :: r)) (.assign l rv) &&
      (al.okS ex (Stmt.liveL al.dead ex out r) (.cond o a b) && al.okL ex out r)
  | .assign l rv :: .assign q rv' :: r =>
    let after := Stmt.liveL al.dead ex out r
    if (al.postHd (.assign l rv :: .assign q rv' :: r)).isSome then
      -- part 4: the load and the step as one op
      !Nat.beq l q && (al.home l).holdsWord && al.writes after 0 l && al.writes after 0 q && al.okL ex out r
    else al.okS ex (Stmt.liveL al.dead ex out (.assign q rv' :: r)) (.assign l rv) &&
      al.okL ex out (.assign q rv' :: r)
  | .assign l rv :: .store w p v :: r =>
    match al.idxHd (.assign l rv :: .store w p v :: r) with
    | some (h, b, i) => al.readsAt (idxW h) b && al.reads i && al.reads v && !v.uses.has l && !(Stmt.liveL al.dead ex out r).has l &&
        al.okL ex out r
    | none => al.okS ex (Stmt.liveL al.dead ex out (.store w p v :: r)) (.assign l rv) && al.okL ex out (.store w p v :: r)
  | .store w p v :: .assign q rv' :: r =>
    let after := Stmt.liveL al.dead ex out r
    if (al.postHd (.store w p v :: .assign q rv' :: r)).isSome then
      al.reads v && al.writes after 0 q && al.okL ex out r
    else al.okS ex (Stmt.liveL al.dead ex out (.assign q rv' :: r)) (.store w p v) &&
      al.okL ex out (.assign q rv' :: r)
  | s :: r => al.okS ex (Stmt.liveL al.dead ex out r) s && al.okL ex out r
end

/-- The sets are pairwise disjoint: a local has one home. -/
def disjAll : LSet → List LSet → Bool
  | _, [] => true
  | S, T :: Ts => LSet.disj S T && disjAll (S ||| T) Ts

/-- The parameters can be moved to their homes one after the other, from `g0`, `g1`, …: a home
is no register that a later parameter still arrives in. No parameter arrives in an `a` register (a leaf called from C apart: Pack/BareLeaf.lean). -/
def Alloc.paramsOk (al : Alloc) (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, i =>
    (match al.home i with
      | .reg r => Nat.ble r.val i || Nat.ble n r.val
      | .fused => false
      | _ => true) && al.paramsOk n k (i + 1)

/-- No two parameters share a register. -/
def Alloc.paramsApart (al : Alloc) (params : Nat) : Bool :=
  (al.regs ++ al.adrs).all fun S => let P := S &&& (2 ^ params - 1); Nat.beq (P &&& (P - 1)) 0

/-- The kept registers: every used one of `g8` to `g11` has a word of its own, a frame word that no
frame local, array or other save uses. -/
def Alloc.savesOk (al : Alloc) (locals : Nat) : Bool :=
  (List.range 4).all (fun j => Nat.beq (al.inReg (8 + j)) 0 || (al.saves.lookup j).isSome) &&
  al.saves.all (fun (j, n) => Nat.blt j 4 && Nat.blt n locals && Nat.ble n maxNear && !al.arrays.has n &&
    (match al.home n with | .frame => false | _ => true)) &&
  disjAll 0 (al.saves.map fun (_, n) => LSet.one n) && disjAll 0 (al.saves.map fun (j, _) => LSet.one j)

/-- No home in `a0` to `a3`: only for these four does `set.range` make `[aX]+n` circular, and the model has no
ranges. No theorem needs this; it keeps the assumption "their ranges are off" away from the generated code. -/
def Alloc.noRing (al : Alloc) : Bool := (al.adrs.take 4).all fun x => Nat.beq x 0

/-- **The allocation is good for the function.** `scr0`, `scr1` are no homes, and `g7` only where the link is
in the frame. At most the parameters are live at the start, so no premise on other locals (`Indep`) is needed. -/
def Alloc.ok (al : Alloc) (f : Fn) : Bool :=
  Nat.ble al.regs.length 12 &&
  Nat.beq (al.inReg scr0.val) 0 && Nat.beq (al.inReg scr1.val) 0 &&
  (Nat.beq (al.inReg 7) 0 || Stmt.callsL f.body) &&
  LSet.disj al.dead al.fused && disjAll (al.dead ||| al.fused) (al.regs ++ al.adrs) &&
  al.savesOk f.locals &&
  al.paramsOk (min f.params 6) (min f.params 6) 0 && al.paramsApart f.params &&
  LSet.sub (Stmt.liveL al.dead [] 0 f.body) (2 ^ f.params - 1) &&
  al.okL [] 0 f.body && al.noRing

/-! ## The relation -/

/-- **Every live local has its value in its home.** Replaces `Holds`, which speaks of all locals. -/
def HoldsAt (al : Alloc) (S : LSet) (e : Nat → Word) (s : St) : Prop :=
  ∀ l, S.has l = true → match al.home l with
    | .frame => readWord s.mem (slotH s.sp l) = e l
    | .reg r => s.g r = e l
    | .adr a => Halves (s.a a) (e l)
    | _ => False

/-- The caller's `g8` to `g11` are in their words. -/
def SavesAt (al : Alloc) (g0 : G → Word) (s : St) : Prop :=
  ∀ j n, (j, n) ∈ al.saves → ∀ h : 8 + j < 12, readWord s.mem (slotH s.sp n) = g0 ⟨8 + j, h⟩

theorem HoldsAt.mono {al : Alloc} {S T : LSet} {e : Nat → Word} {s : St} (h : HoldsAt al T e s)
    (hs : S.sub T = true) : HoldsAt al S e s := fun l hl => h l (LSet.sub_spec hs hl)

end Vspa.Backend.Mir
