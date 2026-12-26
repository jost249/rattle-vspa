/-
**A kernel's machine code stores in its output only** (docs/PROOFS.md, "Inside a kernel"), for the six kernels at once: `Proofs/KernelStores.lean` has it kernel by
kernel in words of the machine's memory, `outAt` is the output in half-words, by the registers of the scalar state.
-/
import VspaModel.Backend.KernelMachine
import VspaModel.Backend.FullStep
import VspaModel.Proofs.BitrevStores

variable [Vspa.Backend.Own]

namespace Vspa.Pack.FullRun
open Vspa.Backend Vspa.Backend.FullStep Vspa.Proofs
open Vspa.Machine (StoresIn)
open Vspa.Machine.Full (halfAt)

/-- What `ker_stores` asks of the machine at the entry. -/
structure Rest (m : MSt) : Prop where
  a_size : m.a.size = 20
  g_size : m.g.size = 12
  halted : m.halted = false
  jump : m.jump = none
  loops : m.loops = []
  sload : m.sload = []

theorem outAt_ker (u : Backend.St) (x : Nat) : ∀ k : Ker, outAt k.sym u x = match k with
    | .sumLo2 => False
    | .copy | .copybits | .vecAdd | .vecMul => linesH (u.a 0) (u.g 0).toNat x
    | .bitrev => linesH (u.a 0) 32 x
    | .own i => Own.list[i].out u x := by
  intro k
  have e : ∀ {n : String}, k.known = some n → outAt k.sym u x = outAt n u x := fun h => by rw [(Ker.sym_known h).1]
  cases k with
  | sumLo2 => exact propext ⟨fun h => outAt_taken (name := "pf_sum_lo2_sx") (by decide) (by decide) u x (by rw [e rfl] at h; exact h), False.elim⟩
  | own i => exact propext (by rw [Ker.sym_own]; exact Own.outAt i u x)
  | _ => rw [e rfl]; simp [outAt]

omit [Vspa.Backend.Own] in
theorem linesH_word {Y : Word} (hY : Y.toNat % 64 = 0) (n w : Nat) : linesH Y n (2 * w) ↔ Vspa.Proofs.linesAt Y n w := by
  unfold linesH Vspa.Proofs.linesAt; omega

omit [Vspa.Backend.Own] in
theorem linesH_half {Y : Word} (hY : Y.toNat % 64 = 0) (n x : Nat) (h : linesH Y n (2 * (x / 2))) : linesH Y n x := by
  unfold linesH at h ⊢; omega

/-- The output is whole words. -/
theorem outAt_even {k : Ker} {u : Backend.St} (hp : k.pre u) (x : Nat) (h : outAt k.sym u (2 * (x / 2))) : outAt k.sym u x := by
  rw [outAt_ker] at h ⊢
  cases k with
  | sumLo2 => exact h
  | copy => exact linesH_half (CpPre.y_align hp) _ _ h
  | copybits => exact linesH_half (CbPre.y_align hp) _ _ h
  | vecAdd => exact linesH_half (AdPre.y_align hp) _ _ h
  | vecMul => exact linesH_half (MuPre.y_align hp) _ _ h
  | bitrev => exact linesH_half (by have : (u.a 0).toNat % 2048 = 0 := Pre.a_align hp; omega) _ _ h
  | own i =>
    have h : WordIn _ (2 * (x / 2) / 2) := h
    rw [Nat.mul_div_cancel_left (x / 2) (by decide : 0 < 2)] at h; exact h

/-- **Every bundle of a kernel, between its entry and its return, stores in the kernel's output only.** -/
theorem ker_stores (I : Image) (k : Ker) (u : Backend.St) (m : MSt) (e : Nat) (he : (I.prog k).labels.lookup k.spec.entry = some e) (hpc : m.pc = e)
    (hr : Regs u m) (h : Rest m) (hp : k.pre u) : StoresIn (I.prog k) (fun w => outAt k.sym u (2 * w)) m := by
  have ok := I.ok k
  simp only [Prod.mk.injEq] at ok
  obtain ⟨o1, o2, o3⟩ := ok
  rw [o2] at he
  have E : Entered (I.prog k) k.spec.code k.spec.loopEnd e m := ⟨o1, o3, h.a_size, h.g_size, h.halted, h.jump, h.loops, h.sload, hpc⟩
  have a0 : m.reg (rA 0) = u.a 0 := hr.a 0
  have a2 : m.reg (rA 2) = u.a 2 := hr.a 2
  have g0 : m.reg (rG 0) = u.g 0 := hr.g 0
  have to : ∀ {R R' : Nat → Prop}, StoresIn (I.prog k) R m → (∀ w, R w → R' w) → StoresIn (I.prog k) R' m := fun ⟨S, s0, hS⟩ hR =>
    ⟨S, s0, fun X hX => ⟨fun w hw => (hS X hX).1 w fun q => hw (hR w q), fun Y hY => ⟨fun w hw => ((hS X hX).2 Y hY).1 w fun q => hw (hR w q), ((hS X hX).2 Y hY).2⟩⟩⟩
  cases k with
  | sumLo2 =>
    obtain rfl : 79 = e := Option.some.inj he
    exact to (none_ok E) fun _ h => False.elim h
  | copy =>
    obtain rfl : 55 = e := Option.some.inj he
    have hp : CpPre (u.a 1) (u.a 0) (u.g 0).toNat := hp
    have := hp.y_range
    refine to (lines_ok E copy_walk (by rw [g0]; exact hp.n_pos) (by rw [a0]; exact hp.y_align) (by rw [a0, g0]; omega)) fun w q => ?_
    rw [a0, g0] at q; rw [outAt_ker]; exact (linesH_word hp.y_align _ w).mpr q
  | vecAdd =>
    obtain rfl : 27 = e := Option.some.inj he
    have hp : AdPre (u.a 1) (u.a 2) (u.a 0) (u.g 0).toNat := hp
    have := hp.y_range
    refine to (lines_ok E add_walk (by rw [g0]; exact hp.n_pos) (by rw [a0]; exact hp.y_align) (by rw [a0, g0]; omega)) fun w q => ?_
    rw [a0, g0] at q; rw [outAt_ker]; exact (linesH_word hp.y_align _ w).mpr q
  | vecMul =>
    obtain rfl : 0 = e := Option.some.inj he
    have hp : MuPre (u.a 1) (u.a 2) (u.a 0) (u.g 0).toNat := hp
    have := hp.y_range
    refine to (lines_ok E mul_walk (by rw [g0]; exact hp.n_pos) (by rw [a0]; exact hp.y_align) (by rw [a0, g0]; omega)) fun w q => ?_
    rw [a0, g0] at q; rw [outAt_ker]; exact (linesH_word hp.y_align _ w).mpr q
  | copybits =>
    obtain rfl : 0 = e := Option.some.inj he
    have hp : CbPre (u.a 1) (u.a 0) (u.g 0).toNat := hp
    refine to (copybits_ok E (by rw [g0]; exact hp.n_pos) (by rw [a0]; exact hp.y_align) (by rw [a0, g0]; exact hp.y_range)) fun w q => ?_
    rw [a0, g0] at q; rw [outAt_ker]; exact (linesH_word hp.y_align _ w).mpr q
  | bitrev =>
    obtain rfl : 0 = e := Option.some.inj he
    have hp : Vspa.Proofs.Pre (u.a 0) (u.a 1) := hp
    refine to (bitrev_ok E (by rw [a0]; exact hp.a_align) (by rw [a0]; exact hp.a_range)) fun w q => ?_
    rw [a0] at q; rw [outAt_ker]; exact (linesH_word (by have := hp.a_align; omega) _ w).mpr q
  | own i =>
    refine to (Own.list[i].stores _ m e _ u he E ⟨hr.a, hr.g⟩ hp) fun w q => ?_
    rw [outAt_ker]; show WordIn _ (2 * w / 2)
    rw [Nat.mul_div_cancel_left w (by decide : 0 < 2)]; exact q

/-- The same in half-words. -/
theorem half_out {k : Ker} {u : Backend.St} (hp : k.pre u) {m m' : MSt} (h : ∀ w, ¬ outAt k.sym u (2 * w) → m'.dmem.getD w 0#32 = m.dmem.getD w 0#32) :
    SameOut (outAt k.sym u) (halfAt m) (halfAt m') := fun x hx => by
  have e : m'.memWord (x / 2) = m.memWord (x / 2) := h _ fun q => hx (outAt_even hp x q)
  unfold halfAt; rw [e]

end Vspa.Pack.FullRun
