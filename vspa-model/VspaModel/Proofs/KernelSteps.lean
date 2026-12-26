/-
How far the kernels step their address registers (docs/MACHINE.md, "Bits of an address"): `StepsFit` for each of them, from room behind its buffers.

The bound is on what a step WRITES. The kernels load up to six lines behind an input before they stop, so the last value is that far behind the buffer. `bitrev` has nested loops and is
in BitrevStores.lean.
-/
import VspaModel.Proofs.AddrSteps

namespace Vspa.Proofs
open Vspa.Machine Vspa.Machine.Walk Vspa.Proofs.Programs

/-- The kernels with one line a round: the output at `a0`, and the inputs `regs`. -/
def stepPlan (starts : List Nat) (regs : List Reg) : Plan :=
  ⟨some (rG 0), regs ++ [rG 0], starts.flatMap fun x => regs.map fun r => (x, r, (64 : Int)), [], false⟩

def timeStarts : List Nat := timedomainLoopEnd.map (·.1)

theorem copy_steps_ok : okSteps timedomainCode timedomainLoopEnd (stepPlan timeStarts [rA 0, rA 1]) 55 [⟨rA 0, 0, 64⟩, ⟨rA 1, 384, 64⟩] = true := by decide +kernel
theorem add_steps_ok : okSteps timedomainCode timedomainLoopEnd (stepPlan timeStarts [rA 0, rA 1, rA 2]) 27 [⟨rA 0, 0, 64⟩, ⟨rA 1, 320, 64⟩, ⟨rA 2, 320, 64⟩] = true := by decide +kernel
theorem mul_steps_ok : okSteps timedomainCode timedomainLoopEnd (stepPlan timeStarts [rA 0, rA 1, rA 2]) 0 [⟨rA 0, 0, 64⟩, ⟨rA 1, 320, 64⟩, ⟨rA 2, 320, 64⟩] = true := by decide +kernel
theorem sumLo2_steps_ok : okSteps timedomainCode timedomainLoopEnd ⟨none, [rA 0], [], [rG 3, rG 4], false⟩ 79 [⟨rA 0, 64, 0⟩] = true := by decide +kernel
theorem copybits_steps_ok : okSteps copybitsCode copybitsLoopEnd (stepPlan [5] [rA 0, rA 1, rA 2]) 0 [⟨rA 0, 0, 64⟩, ⟨rA 1, 0, 64⟩] = true := by decide +kernel
end Vspa.Proofs
