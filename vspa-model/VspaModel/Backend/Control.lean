/-
Control flow inside a function body (docs/BACKEND.md): the VSPA counterpart of the bootstrap
backend's `branch` (`Commands.antt` `command_code`) and of `block`, `loop` and `exit`
(`Control.antt` `run_statement`: every `exit` jumps forward to the end of an enclosing block or
past an enclosing loop, a loop's end jumps back to its start).

Jump targets are op indices, so the code of a construct is made for its position `at_` and for
the positions its `exit`s go to (`exits`, innermost first). Every jump's two delay ops are
`nop`s, and a conditional jump waits one op for the flags of its `cmp` (Scalar.lean header).
-/
import VspaModel.Backend.Commands

namespace Vspa.Backend

/-- A function body with control flow. -/
inductive Ctl where
  /-- Straight-line commands. -/
  | cmd (c : Cmd)
  | seq (a b : Ctl)
  /-- `if test ≠ 0 then a else b` (bootstrap `branch`). -/
  | branch (test : Expr) (a b : Ctl)
  /-- `exit 0` inside goes to the block's end. -/
  | block (body : Ctl)
  /-- Runs `body` again and again; `exit 0` inside leaves the loop. -/
  | loop (body : Ctl)
  /-- Leaves `depth + 1` enclosing blocks or loops. -/
  | exit (depth : Nat)
  deriving Repr

/-- How a piece of control ends: at its end, or by leaving `d` more enclosing constructs. -/
inductive Out where
  | done (m : Nat → Half)
  | exit (d : Nat) (m : Nat → Half)

def Out.mem : Out → Nat → Half
  | .done m => m
  | .exit _ m => m

/-- The meaning, with `fuel` bounding the nesting of steps (a loop iteration takes one); `none`
when the fuel runs out or a word or command has no value (a division by zero). -/
def Ctl.eval (sp : Word) : Nat → Ctl → (Nat → Half) → Option Out
  | 0, _, _ => none
  | _ + 1, .cmd c, m => (c.eval sp m).map .done
  | n + 1, .seq a b, m => match a.eval sp n m with
    | some (.done m') => b.eval sp n m'
    | r => r
  | n + 1, .branch t a b, m => match t.eval sp m with
    | some v => if v ≠ 0#32 then a.eval sp n m else b.eval sp n m
    | none => none
  | n + 1, .block b, m => match b.eval sp n m with
    | some (.exit 0 m') => some (.done m')
    | some (.exit (d + 1) m') => some (.exit d m')
    | r => r
  | n + 1, .loop b, m => match b.eval sp n m with
    | some (.done m') => (Ctl.loop b).eval sp n m'
    | some (.exit 0 m') => some (.done m')
    | some (.exit (d + 1) m') => some (.exit d m')
    | none => none
  | _ + 1, .exit d, m => some (.exit d m)

/-- Registers it takes. -/
def Ctl.need : Ctl → Nat
  | .cmd c => c.need
  | .seq a b => max a.need b.need
  | .branch t a b => max (max t.need 2) (max a.need b.need)
  | .block b => b.need
  | .loop b => b.need
  | .exit _ => 0

/-- The length of its code (independent of where it is placed). -/
def Ctl.len : Ctl → Nat
  | .cmd c => (cmdCode c).length
  | .seq a b => a.len + b.len
  | .branch t a b => (into t 0).length + 6 + a.len + 3 + b.len
  | .block b => b.len
  | .loop b => b.len + 3
  | .exit _ => 3

/-- The test of a branch: `g0 = test`, `g1 = 0`, compare, one op for the flags, and the jump to
the `else` code when `g0 = 0`. -/
def testCode (t : Expr) (elseAt : Nat) : List Op :=
  into t 0 ++ [.mvi (wr 1) 0#32, .cmp (wr 0) (wr 1), .nop, .jmpc .eq elseAt, .nop, .nop]

/-- Code for `c` placed at op index `at_`, with `exits` the targets of `exit 0`, `exit 1`, … -/
def ctlCode (at_ : Nat) (exits : List Nat) : Ctl → List Op
  | .cmd c => cmdCode c
  | .seq a b => ctlCode at_ exits a ++ ctlCode (at_ + a.len) exits b
  | .branch t a b =>
    let thenAt := at_ + (into t 0).length + 6
    let elseAt := thenAt + a.len + 3
    testCode t elseAt ++ ctlCode thenAt exits a ++ [.jmp (elseAt + b.len), .nop, .nop] ++
      ctlCode elseAt exits b
  | .block b => ctlCode at_ ((at_ + b.len) :: exits) b
  | .loop b => ctlCode at_ ((at_ + b.len + 3) :: exits) b ++ [.jmp at_, .nop, .nop]
  | .exit d => [.jmp (exits.getD d 0), .nop, .nop]

theorem testCode_length (t : Expr) (e : Nat) : (testCode t e).length = (into t 0).length + 6 := by
  simp [testCode]

theorem ctlCode_length (c : Ctl) (at_ : Nat) (exits : List Nat) :
    (ctlCode at_ exits c).length = c.len := by
  induction c generalizing at_ exits with
  | cmd c => rfl
  | seq a b iha ihb => simp [ctlCode, Ctl.len, iha, ihb]
  | branch t a b iha ihb => simp [ctlCode, Ctl.len, iha, ihb, testCode]; omega
  | block b ih => simp [ctlCode, Ctl.len, ih]
  | loop b ih => simp [ctlCode, Ctl.len, ih]
  | exit d => rfl

/-- A function whose body has control flow. -/
def ctlFunction (l : Link) (f : Frame) (at_ : Nat) (body : Ctl) (result : Expr) : List Op :=
  prologue l f ++ ctlCode (at_ + (prologue l f).length) [] body ++ epilogue l f result

/-- A function with the stack-limit check at its entry where `ck` (docs/BACKEND.md): the six
ops of `stackCheck`, then `ctlFunction`; without `ck`, `ctlFunction` alone. -/
def checkedFunction (l : Link) (f : Frame) (at_ : Nat) (lim : Word) (overflowAt : Nat) (body : Ctl)
    (result : Expr) (ck : Bool := true) (extra : Nat := 0) : List Op :=
  chkCode ck f lim overflowAt extra ++ ctlFunction l f (at_ + chkLen ck) body result

end Vspa.Backend
