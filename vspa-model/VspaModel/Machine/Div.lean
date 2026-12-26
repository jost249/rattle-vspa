/-
The scalar divider: `div`, `div.s`, `mod`, `mod.s` gD, gX, gY and the immediate forms
`div`/`mod` gD, #n and `div.z` gD, #n (docs/MACHINE.md, "Scalar divider").

🧪 ccssim2 ISS, 2026-12-22 (tests/machine/vspa/divmod.sx through tests/machine/diff_td.py):
* `div`/`mod` are unsigned, `div.s`/`mod.s` signed; the signed ones truncate towards zero and the
  remainder has the sign of the dividend.
* `x / 0` is all ones unsigned; signed it is −1 for x ≥ 0 and 1 for x < 0. `x mod 0` is x in both.
  `INT_MIN / −1` is `INT_MIN` (and `INT_MIN mod −1` is 0). The ISS warns on a zero divisor.
* `div`/`mod gD, #n`: n in −32768..32767 is a signed op by n sign-extended; n in 32768..65535
  (the assembler's other encoding) an unsigned op by n. `div.z gD, #n` (0..65535) is unsigned.
* The result is seen from the 7th bundle after the op (the six bundles in between read the old
  value); the operands are read in the op's own bundle. Divider ops can follow each other
  bundle by bundle, each with its own latency.
-/
import VspaModel.Basic

namespace Vspa.Machine

/-- The divider's result for `x` (dividend) and `y` (divisor). -/
def divmodEval (signed isMod : Bool) (x y : Word) : Word :=
  if isMod then
    if signed then x.srem y else x.umod y
  else if y = 0 then
    (if signed && x.msb then 1#32 else BitVec.allOnes 32)
  else if signed then x.sdiv y else x.udiv y

/-- `INT_MIN / −1` wraps to `INT_MIN`; the zero-divisor cases. -/
example : divmodEval true false 0x80000000#32 (BitVec.allOnes 32) = 0x80000000#32 := by decide
example : divmodEval true true 0x80000000#32 (BitVec.allOnes 32) = 0#32 := by decide
example : divmodEval true false 0xFFFFFFAD#32 0#32 = 1#32 := by decide
example : divmodEval true false 5#32 0#32 = BitVec.allOnes 32 := by decide
example : divmodEval false false 0xFFFFFFAD#32 0#32 = BitVec.allOnes 32 := by decide
example : divmodEval true true 0xFFFFFFB7#32 0#32 = 0xFFFFFFB7#32 := by decide
/-- Signed: truncation towards zero, remainder with the dividend's sign (ISS values). -/
example : divmodEval true false 0x7FFFFFFF#32 0xFFFFFFF9#32 = 0xEDB6DB6E#32 := by decide
example : divmodEval true true 0x8EAC18F7#32 32767#32 = 0xFFFFB64E#32 := by decide
example : divmodEval false true 0xCF899ACF#32 40000#32 = 0x550F#32 := by decide

/-- The divider's latency: the result lands 6 bundles after the op (seen from the 7th). -/
def divLatency : Nat := 6

end Vspa.Machine
