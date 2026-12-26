/-
A project's own kernels that are proved on `Machine/Step.lean` (`FullKernel`), as the generated program files use them (docs/OWN_KERNELS.md).

One entry gives both kinds of theorem. For those up to the packed code, where a call is one step, it is an `OwnKernel` (`FullKernel.toOwn`); for those
on `Machine/Full.lean`, where the kernel's own text runs, the list is the instance `Own` and the kernel is `Ker.own i`.
-/
import VspaModel.Pack.OwnKernel

namespace Vspa.Backend
open Mir

/-- The entry as one step: the call ends in the state that the meaning gives. That the text does this is `FullKernel.run`. -/
def FullKernel.toOwn (k : FullKernel) : OwnKernel where
  g := k.g
  conds := k.conds
  covers := k.covers
  Runs := fun u t => t = k.eff u
  reads := k.reads
  det := fun _ _ _ h h' => h.trans h'.symm
  contract := fun vs u h => by
    have e : k.vals u = vs := k.vals_eq ⟨h.len, h.regs, h.pre⟩
    refine ⟨_, rfl, ⟨h.quiet, rfl, rfl, ?_, fun hr => ?_, fun j hj => ?_, fun _ _ => rfl⟩⟩
    · show applyWrites u.mem (k.g.sem (k.vals u) u.mem).2 = _
      rw [e]
    · show (if k.g.result then upd u.g 0 (k.g.sem (k.vals u) u.mem).1 else u.g) 0 = _
      rw [if_pos hr, e]; exact if_pos rfl
    · show (if k.g.result then upd u.g 0 _ else u.g) j = _
      split
      · exact if_neg (by intro h; rw [h] at hj; exact absurd hj (by decide))
      · rfl
  fixed := k.fixed
  source := k.source

/-- The instance for a list that a program reads at run time. -/
def Own.of? (L : List FullKernel) : Option Own :=
  if h : (L.map (·.g.sym)).Nodup ∧ (L.map (·.g.sym)).all (fun n => !takenNames.contains n) = true then some ⟨L, h.1, h.2⟩ else Option.none

end Vspa.Backend
