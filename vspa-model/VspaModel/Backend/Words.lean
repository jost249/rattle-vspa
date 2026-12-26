/-
The operations that instruction selection implements: the word operators of Rattle's bootstrap
backend (`rattle/bootstrap/backend/src/Words.antt`, meaning in
`rattle/bootstrap/proof/src/Machine/Meaning.antt`, `apply`/`apply_unary`), at 32 bits.

The bootstrap lowers every MIR integer operation to these, on 64-bit words; the VSPA target is
`bits32`, so a word is 32 bits here and MIR's 64-bit integers become pairs (as the bootstrap's
`Number` pairs two words for 128 bits). Shifts take their amount modulo the width, a test gives
0 or 1, `divide`/`remainder` are unsigned and need a nonzero divisor (`CanApply`).
-/
import VspaModel.Basic

namespace Vspa.Backend

/-- Widths of memory accesses and extensions (`Rattle.assembler.specs.Instructions.Width`,
without `Bits64`). -/
inductive Width where
  | bits8 | bits16 | bits32
  deriving Repr, BEq, DecidableEq, Inhabited

def Width.bits : Width → Nat
  | .bits8 => 8 | .bits16 => 16 | .bits32 => 32

def Width.bytes : Width → Nat
  | .bits8 => 1 | .bits16 => 2 | .bits32 => 4

/-- `Words.Unary` (counting ops left out: no measured VCPU instruction yet). -/
inductive Unary where
  | zeroExtend (w : Width)
  | signExtendFrom (w : Width)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `Words.Binary` (`multiply_high` left out: no 32×32→64 instruction is in the description). -/
inductive Binary where
  | add | subtract | multiply | divide | remainder
  | and | or | xor | shiftLeft | shiftRight | shiftRightSigned
  | isEqual | isBelow | isLess
  /-- The address of word `b` of the array at `a`. Not of Rattle: only the backend's passes make it (docs/BACKEND.md). -/
  | atWord
  /-- The same for a half-word. -/
  | atHalf
  deriving Repr, BEq, DecidableEq, Inhabited

def Binary.all : List Binary :=
  [.add, .subtract, .multiply, .divide, .remainder, .and, .or, .xor, .shiftLeft, .shiftRight,
   .shiftRightSigned, .isEqual, .isBelow, .isLess, .atWord, .atHalf]

def Unary.all : List Unary :=
  [.zeroExtend .bits8, .zeroExtend .bits16, .zeroExtend .bits32,
   .signExtendFrom .bits8, .signExtendFrom .bits16, .signExtendFrom .bits32]

def bit (b : Bool) : Word := if b then 1#32 else 0#32

/-- `apply_unary` at 32 bits. -/
def applyUnary : Unary → Word → Word
  | .zeroExtend w, a => a &&& (BitVec.allOnes w.bits).setWidth 32
  | .signExtendFrom w, a => (a.setWidth w.bits).signExtend 32

/-- `apply` at 32 bits. -/
def apply : Binary → Word → Word → Word
  | .add, a, b => a + b
  | .subtract, a, b => a - b
  | .multiply, a, b => a * b
  | .divide, a, b => a / b
  | .remainder, a, b => a % b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shiftLeft, a, b => a <<< (b.toNat % 32)
  | .shiftRight, a, b => a >>> (b.toNat % 32)
  | .shiftRightSigned, a, b => a.sshiftRight (b.toNat % 32)
  | .isEqual, a, b => bit (a == b)
  | .isBelow, a, b => bit (a.ult b)
  | .isLess, a, b => bit (a.slt b)
  | .atWord, a, b => a + b <<< 2
  | .atHalf, a, b => a + b <<< 1

/-- `CanApply`: the divisor of `divide` and `remainder` is not zero. -/
def CanApply : Binary → Word → Prop
  | .divide, b => b ≠ 0
  | .remainder, b => b ≠ 0
  | _, _ => True

/-- The operators whose instruction takes any 32-bit constant as its second operand. `or` does too, but only onto its own first operand. -/
def Binary.wideImm : Binary → Bool
  | .add | .subtract | .multiply | .and | .xor | .isEqual | .isBelow | .isLess => true
  | _ => false

end Vspa.Backend
