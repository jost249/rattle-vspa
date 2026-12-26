/-
The Lean machine run over calls of proved kernels (`runK`): at the `jsrExt` of a known kernel the
run goes on with the kernel's effect on the scalar state (`sumLo2Eff`, `copyEff`,
`copybitsEff`, `bitrevEff`, `vecAddEff`, `vecMulEff`, each proved to agree with the kernel's contract:
`sumLo2Eff_ok`, `copyEff_ok` and so on).
-/
import VspaModel.Backend.Copybits
import VspaModel.Backend.VecKernels

namespace Vspa.Backend

open Vspa.Proofs

/-- The kernels the Lean runs know, by the symbol `jsrExt` names. -/
def knownKernels : List (String × (St → St)) :=
  [(kernelSym sumLo2Kernel, sumLo2Eff), (kernelSym copyKernel, copyEff),
   (kernelSym copybitsKernel, copybitsEff),
   (kernelSym bitrevKernel, bitrevEff), (kernelSym addKernel, vecAddEff), (kernelSym mulKernel, vecMulEff)]

/-- `run`, going on over calls of known kernels (at most `n`): at the `jsrExt` of one, its two
delay ops run, then its effect, then control goes on after them. As for `jsr L`, an entry of the return stack has to be
free. A call of anything else, or with 16 entries in use, stops the run as in `run`. -/
def runK (prog : Array Op) (fuel : Nat) : Nat → St → St
  | 0, s => run prog fuel s
  | n + 1, s =>
    let t := run prog fuel s
    if t.trap then
      match prog[t.pc - 1]? with
      | some (.jsrExt name) =>
        match knownKernels.lookup name with
        | some eff =>
          let u := runOps [.nop, .nop] { t with trap := false, jump := none }
          if t.rs.length < 16 then runK prog fuel n { eff u with pc := t.pc + 2 } else t
        | none => t
      | _ => t
    else t

/-- `runK` on `run0`, the machine without the check of register jumps. -/
def runK0 (prog : Array Op) (fuel : Nat) : Nat → St → St
  | 0, s => run0 prog fuel s
  | n + 1, s =>
    let t := run0 prog fuel s
    if t.trap then
      match prog[t.pc - 1]? with
      | some (.jsrExt name) =>
        match knownKernels.lookup name with
        | some eff =>
          let u := runOps [.nop, .nop] { t with trap := false, jump := none }
          if t.rs.length < 16 then runK0 prog fuel n { eff u with pc := t.pc + 2 } else t
        | none => t
      | _ => t
    else t

end Vspa.Backend
