/-
Live locals of MIR (docs/REGALLOC.md): which locals may still be read from a place on, as a computable
set. Only MIR is used, no registers and no driver.

`Stmt.liveL 0 ex out ss`: the locals live before `ss`, if `out` are live behind it and `ex` where `exit 0`,
`exit 1`, … go. For a whole body `ex` is `[]` and `out` is `0`. The first argument is a set of locals whose
assignments do not count, because no code is made for them; `0` for plain liveness.

Sets of locals are bit masks in `Nat` (bit `l` is local `l`): the kernel computes `|||`, `&&&`,
`^^^`, `2 ^ l` and `==` on literals directly.
-/
import VspaModel.Backend.Mir

namespace Vspa.Backend.Mir

open Vspa.Backend

/-! ## Sets of locals -/

abbrev LSet := Nat

def LSet.one (l : Nat) : LSet := 2 ^ l
def LSet.del (S T : LSet) : LSet := S ^^^ (S &&& T)
def LSet.sub (S T : LSet) : Bool := Nat.beq (S ||| T) T
def LSet.disj (S T : LSet) : Bool := Nat.beq (S &&& T) 0
def LSet.has (S : LSet) (l : Nat) : Bool := Nat.testBit S l

theorem LSet.has_one (l i : Nat) : (LSet.one l).has i = decide (l = i) := by
  simp [LSet.has, LSet.one, Nat.testBit_two_pow]

theorem LSet.has_or (S T : LSet) (i : Nat) : LSet.has (S ||| T) i = (S.has i || T.has i) := by
  simp [LSet.has]

theorem LSet.has_and (S T : LSet) (i : Nat) : LSet.has (S &&& T) i = (S.has i && T.has i) := by
  simp [LSet.has]

theorem LSet.has_del (S T : LSet) (i : Nat) : (S.del T).has i = (S.has i && !T.has i) := by
  simp only [LSet.has, LSet.del, Nat.testBit_xor, Nat.testBit_and]
  cases S.testBit i <;> cases T.testBit i <;> rfl

theorem LSet.sub_spec {S T : LSet} (h : S.sub T = true) {i : Nat} (hi : S.has i = true) : T.has i = true := by
  have h' : S ||| T = T := Nat.eq_of_beq_eq_true h
  have := LSet.has_or S T i
  rw [h', hi] at this; simpa using this

theorem LSet.disj_spec {S T : LSet} (h : S.disj T = true) {i : Nat} (hi : S.has i = true) : T.has i = false := by
  have h' : S &&& T = 0 := Nat.eq_of_beq_eq_true h
  have := LSet.has_and S T i
  rw [h', hi] at this
  simpa [LSet.has] using this.symm

/-! ## Live sets -/

def Operand.uses : Operand → LSet
  | .loc i => LSet.one i
  | .const _ => 0

def Rvalue.uses : Rvalue → LSet
  | .use o | .unary _ o | .load _ o => o.uses
  | .binary _ a b | .elem a b | .elemH _ a b => a.uses ||| b.uses
  | .addrOf _ => 0

def usesL : List Operand → LSet
  | [] => 0
  | o :: os => o.uses ||| usesL os

/-- Whether a call writes its local (`Foreign.put`). -/
def Callee.writes : Callee → Bool
  | .fn _ => true
  | .foreign g => g.result

/-- The locals live before a loop whose body's live set is `f H` for `H` at its end: `f 0`. More rounds
do not add to it, as `f` only takes locals out of `H` and adds fixed ones; `Alloc.okS` checks it. -/
def loopHead (f : LSet → LSet) : LSet := f 0

mutual
/-- The locals live before a statement: `out` are those live behind it, `ex` those live where
`exit 0`, `exit 1`, … go. -/
def Stmt.live (dead : LSet) (ex : List LSet) (out : LSet) : Stmt → LSet
  | .assign l rv => if dead.has l then out else out.del (LSet.one l) ||| rv.uses
  | .store _ p v => out ||| (p.uses ||| v.uses)
  | .call l f args => (if f.writes then out.del (LSet.one l) else out) ||| usesL args
  | .cond o a b => o.uses ||| (Stmt.liveL dead ex out a ||| Stmt.liveL dead ex out b)
  | .block b => Stmt.liveL dead (out :: ex) out b
  | .loop b => loopHead fun H => Stmt.liveL dead (H :: ex) H b
  | .exit d => ex.getD d 0
  | .ret o => o.uses
  | .abort => 0
def Stmt.liveL (dead : LSet) (ex : List LSet) (out : LSet) : List Stmt → LSet
  | [] => out
  | s :: r => Stmt.live dead ex (Stmt.liveL dead ex out r) s
end

end Vspa.Backend.Mir
