/-
Instruction selection for 32-bit words (toolchain layer T3, prototype): each word operator of
`Backend.Words` as a VCPU op sequence of `Backend.Scalar` (docs/BACKEND.md).

Conventions:
* A value is a 32-bit word in a `g` register. `tmp` (and `tmp2`, `tmp3`) are scratch registers the
  caller gives; `ta` is a scratch address register.
* A Rattle pointer is a *byte* address held in a `g` register (docs/BACKEND.md); the
  half-word address is `p >>> 1`, byte `p % 2` is the low (0) or high (1) byte of that half-word.
* Code is unscheduled: latencies are covered with `nop`s, so every sequence leaves the state
  `Quiet` (nothing in flight). Packing ops into bundles and filling the `nop`s is layer T2.
-/
import VspaModel.Backend.Words
import VspaModel.Backend.Scalar

namespace Vspa.Backend

def nops (n : Nat) : List Op := List.replicate n .nop

/-- A test as a 0/1 word: `cmp`, two ops of flag latency, a conditional move. `tmp ≠ d`. -/
def selTest (c : Cond) (d x y tmp : G) : List Op :=
  [.cmp x y, .mvi tmp 1#32, .mvi d 0#32, .mvc c d tmp]

def selBinary (op : Binary) (d x y tmp : G) : List Op :=
  match op with
  | .add => [.alu .add d x y]
  | .subtract => [.alu .sub d x y]
  | .multiply => .alu .mpy d x y :: nops 3
  | .divide => .alu .div d x y :: nops 6
  | .remainder => .alu .mod d x y :: nops 6
  | .and => [.alu .and d x y]
  | .or => [.alu .or d x y]
  | .xor => [.alu .xor d x y]
  | .shiftLeft => [.alu .sl d x y]
  | .shiftRight => [.alu .sr d x y]
  | .shiftRightSigned => [.alu .srs d x y]
  | .isEqual => selTest .eq d x y tmp
  | .isBelow => selTest .lo d x y tmp
  | .isLess => selTest .lt d x y tmp
  | .atWord => [.alui .sl tmp y 2#32, .alu .add d x tmp]
  | .atHalf => [.alui .sl tmp y 1#32, .alu .add d x tmp]

def selUnary (op : Unary) (d x : G) : List Op :=
  match op with
  | .zeroExtend .bits8 => [.alui .and d x 0xFF#32]
  | .zeroExtend .bits16 => [.alui .and d x 0xFFFF#32]
  | .zeroExtend .bits32 => [.mv d x]
  | .signExtendFrom .bits8 => [.alui .sl d x 24#32, .alui .srs d d 24#32]
  | .signExtendFrom .bits16 => [.alui .sl d x 16#32, .alui .srs d d 16#32]
  | .signExtendFrom .bits32 => [.mv d x]

/-- `number v`. -/
def selNumber (d : G) (v : Word) : List Op := [.mvi d v]

/-! ## Memory, at Rattle byte addresses -/

/-- `ta := p >>> 1` (the half-word address). -/
def selAddress (p tmp : G) (ta : A) : List Op := [.alui .sr tmp p 1#32, .toA ta tmp]

/-- `load w p`. A 16-bit load needs `p % 2 = 0`, a 32-bit one `p % 4 = 0` (MIR's alignment).
`tmp ≠ p` and, for 8 bits, `tmp ≠ d`. For 8 bits the byte's shift is taken from `p` before the
`ldh`: `d` may be `p`, and no op reads a register in the three ops after a load into it (the
checker's `T12-lds-use`, an error under `vspa-check --strict`). -/
def selLoad (w : Width) (d p tmp : G) (ta : A) : List Op :=
  match w with
  | .bits32 => selAddress p tmp ta ++ .ld d ta 0 :: nops 3
  | .bits16 => selAddress p tmp ta ++ .ldh d ta 0 :: nops 3
  | .bits8 =>
    selAddress p tmp ta ++
      [.alui .and tmp p 1#32, .ldh d ta 0, .alui .sl tmp tmp 3#32, .nop, .nop,
       .alu .sr d d tmp, .alui .and d d 0xFF#32]

/-- `store w p v`. An 8-bit store reads, merges and writes back its half-word. The scratch
registers are distinct from each other and from `p` and `v`. -/
def selStore (w : Width) (p v tmp tmp2 tmp3 : G) (ta : A) : List Op :=
  match w with
  | .bits32 => selAddress p tmp ta ++ [.st ta 0 v]
  | .bits16 => selAddress p tmp ta ++ [.sth ta 0 v]
  | .bits8 =>
    selAddress p tmp ta ++
      [.ldh tmp2 ta 0, .alui .and tmp p 1#32, .alui .sl tmp tmp 3#32,
       .mvi tmp3 0xFF#32, .alu .sl tmp3 tmp3 tmp, .not tmp3 tmp3,
       .alu .and tmp2 tmp2 tmp3, .alui .and tmp3 v 0xFF#32, .alu .sl tmp3 tmp3 tmp,
       .alu .or tmp2 tmp2 tmp3, .sth ta 0 tmp2]

/-! ## Control -/

/-- The condition that fails exactly when `c` holds, among those with a `jmp.<c>` form. -/
def Cond.negJmp : Cond → Option Cond
  | .eq => some .ne | .ne => some .eq | .lt => some .ge | .ge => some .lt
  | .le => some .gt | .gt => some .le | .lo => some .hs | .hs => some .lo
  | .hi => some .ls | .ls => some .hi | .cs => some .hs | .mi => none | .pl => some .mi | .vs => some .vc | .vc => some .vs

/-- `if c(x, y) then thn else els`, placed at op index `base`: a conditional jump over the `then`
code to the `else` code; the delay ops are `nop`s. Layout:
`cmp; nop; jmp.!c ELSE; nop; nop; THEN…; jmp END; nop; nop; ELSE…; END`. -/
def selIf (c : Cond) (x y : G) (thn els : List Op) (base : Nat) : Option (List Op) := do
  let n ← c.negJmp
  let elseAt := base + 5 + thn.length + 3
  let endAt := elseAt + els.length
  return [.cmp x y, .nop, .jmpc n elseAt, .nop, .nop] ++ thn ++ [.jmp endAt, .nop, .nop] ++ els

end Vspa.Backend
