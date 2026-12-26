/-
The machine's divider (`Machine.divmodEval`, Machine/Div.lean) and the backend's scalar ALU
(`Backend.Alu.eval`, Backend/Scalar.lean) give the same results for the ops both have, and the
same latency: `div` and `mod` (unsigned) are the machine's `divmodEval false false` /
`divmodEval false true`, results usable from the 7th op / bundle after the op.
-/
import VspaModel.Machine.Div
import VspaModel.Backend.Scalar

namespace Vspa.Proofs

open Vspa.Machine (divmodEval divLatency)
open Vspa.Backend (Alu)

theorem div_agrees (x y : Word) : divmodEval false false x y = Alu.eval .div x y := by
  unfold divmodEval Alu.eval
  by_cases h : y = 0 <;> simp [h] <;> rfl

theorem mod_agrees (x y : Word) : divmodEval false true x y = Alu.eval .mod x y := rfl

theorem div_latency_agrees : divLatency = Alu.latency .div ∧ divLatency = Alu.latency .mod :=
  ⟨rfl, rfl⟩

end Vspa.Proofs
