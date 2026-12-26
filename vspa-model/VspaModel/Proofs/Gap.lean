/-
The scalar gap between two kernel calls (docs/PROOFS.md, "After another routine";
docs/TRANSLATION.md).

Between two kernels the backend runs scalar code only (Backend/Scalar.lean `Op`): moves, ALU,
compares, scalar loads and stores, jumps, `sp` operations, `jsr`/`rts`. None of them touches the
AU, the VRA, the S-mode and precision registers, the RAG, hardware loops or the NCO. But every
bundle runs `age` (Machine/Run.lean): snapshots and V records grow older, the NCO moves on. So
over a gap of `n` bundles the AU part of the machine is the old one aged by `n`, not the old one.

`Gap F n s t` states this: the AU part of `t` is that of `s` aged `n` times, and memory words
outside the footprint `F` (word addresses, as `St.memWord`) are kept, with their unknown flags
(`St.memWordU`). The scalar fields (`a`,
`g`, `pc`, control state, scalar loads, loads in flight, notes) are free; the backend fixes the
ones it sees through `Stands`. The vector load data register is free too: a scalar load also puts
its memory line there (docs/MACHINE.md), and a kernel loads before it reads it.
`ScalarStep F s t` hides `n`: AU kernels do not depend on it,
because ages only grow.
-/
import VspaModel.Machine.Run

namespace Vspa.Proofs

open Vspa Vspa.Machine

/-- The NCO after `n` bundles. -/
def ncoAgeN : Nat → Nco → Nco
  | 0, c => c
  | n + 1, c => ncoAgeN n c.age

/-- `n` bundles of scalar code from `s` to `t`, writing memory only inside `F`. -/
structure Gap (F : Nat → Prop) (n : Nat) (s t : St) : Prop where
  snaps   : t.snaps = s.snaps.map (·.map fun sn => { sn with age := sn.age + n })
  ops     : t.ops = s.ops.map fun o => { o with age := o.age + n }
  vra     : t.vra = s.vra
  vraU    : t.vraU = s.vraU
  rag     : t.rag = s.rag
  sprec   : t.sprec = s.sprec
  auPrec  : t.auPrec = s.auPrec
  vPrec   : t.vPrec = s.vPrec
  mode    : t.mode = s.mode
  creg    : t.creg = s.creg
  nco     : t.nco = ncoAgeN n s.nco
  mem     : ∀ w, ¬ F w → t.memWord w = s.memWord w
  /-- Words outside `F` keep their unknown flag too (inside `F` it is free). -/
  memU    : ∀ w, ¬ F w → t.memWordU w = s.memWordU w

/-- A scalar gap of some length. -/
def ScalarStep (F : Nat → Prop) (s t : St) : Prop := ∃ n, Gap F n s t

/-- The empty gap. -/
theorem Gap.refl (F : Nat → Prop) (s : St) : Gap F 0 s s where
  snaps := by simp
  ops := by simp
  vra := rfl
  vraU := rfl
  rag := rfl
  sprec := rfl
  auPrec := rfl
  vPrec := rfl
  mode := rfl
  creg := rfl
  nco := rfl
  mem := fun _ _ => rfl
  memU := fun _ _ => rfl

end Vspa.Proofs
