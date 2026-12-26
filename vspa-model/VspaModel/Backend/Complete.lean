/-
The two platform calls of a Rattle `main` on the chip (docs/BACKEND.md).

`receive` is no code: the M4 has written the message before it wakes the VSPA, so there is nothing to prove but that memory stays.

`complete(reply, request, status, result)` writes three words from `reply` on: `result`, `status`, `answer`, where `answer := request`. The
M4 waits until `answer` is its request, so `answer` has to come last: `answer_last`. The routine is six ops. Here are its meaning in the MIR
(`Mir.complete`, an ordinary C routine for the translation proof: `complete_fok`) and its run op by op (`complete_plain`). The packed
routine is in `Pack/CompletePacked.lean`.

The caller's own stores, to the pool for example, are before the call. A call ends a block and the routine starts after its delay slots,
so they come before `result`, whatever the packer does inside the blocks.
-/
import VspaModel.Backend.TranslationStmts
import VspaModel.Backend.CompleteRoutine

variable [Vspa.Backend.Outs]

namespace Vspa.Backend
open Mir

omit [Vspa.Backend.Outs] in
/-- **`answer` comes last**: if the M4 finds its request in `answer`, which was not there before, then all three words are written:
`result` and `status` hold the reply, and every other half-word is as it was at the call. -/
theorem answer_last (m : Nat → Half) (h : Nat) (hh : h % 2 = 0) (hb : h + 6 ≤ 2 ^ 31) (request status result : Word) (i : Nat)
    (hold : readWord m (h + 4) ≠ request) (hnew : readWord (replyAfter m h request status result i) (h + 4) = request) :
    readWord (replyAfter m h request status result i) h = result ∧
    readWord (replyAfter m h request status result i) (h + 2) = status ∧
    ∀ x, x < h ∨ h + 6 ≤ x → replyAfter m h request status result i x = m x := by
  have r0 : (h + 0) % 2 ^ 31 = h := Nat.mod_eq_of_lt (by omega)
  have r2 : (h + 2) % 2 ^ 31 = h + 2 := Nat.mod_eq_of_lt (by omega)
  have r4 : (h + 4) % 2 ^ 31 = h + 4 := Nat.mod_eq_of_lt (by omega)
  have ne1 : ∀ m v, readWord (writeWord m h v) (h + 4) = readWord m (h + 4) := fun m v => readWord_writeWord_ne m h (h + 4) v (by omega)
  have ne2 : ∀ m v, readWord (writeWord m (h + 2) v) (h + 4) = readWord m (h + 4) := fun m v => readWord_writeWord_ne m (h + 2) (h + 4) v (by omega)
  rcases i with _ | _ | _ | i
  · exact absurd hnew hold
  · exact absurd ((ne1 m result).symm.trans (by simpa only [replyAfter, r0] using hnew)) hold
  · exact absurd ((ne1 m result).symm.trans ((ne2 _ status).symm.trans (by simpa only [replyAfter, r0, r2] using hnew))) hold
  · clear hnew
    simp only [replyAfter, r0, r2, r4]
    refine ⟨?_, ?_, fun x hx => ?_⟩
    · exact (readWord_writeWord_ne _ (h + 4) h _ (by omega)).trans ((readWord_writeWord_ne _ (h + 2) h _ (by omega)).trans (readWord_writeWord _ _ _))
    · exact (readWord_writeWord_ne _ (h + 4) (h + 2) _ (by omega)).trans (readWord_writeWord _ _ _)
    · exact (writeWord_other _ (h + 4) x _ (by omega)).trans ((writeWord_other _ (h + 2) x _ (by omega)).trans (writeWord_other _ h x _ (by omega)))

omit [Vspa.Backend.Outs] in
/-- Until then `answer` is as it was. -/
theorem answer_until (m : Nat → Half) (h : Nat) (hh : h % 2 = 0) (hb : h + 6 ≤ 2 ^ 31) (request status result : Word) (i : Nat) (hi : i < 3) :
    readWord (replyAfter m h request status result i) (h + 4) = readWord m (h + 4) := by
  have r0 : (h + 0) % 2 ^ 31 = h := Nat.mod_eq_of_lt (by omega)
  have r2 : (h + 2) % 2 ^ 31 = h + 2 := Nat.mod_eq_of_lt (by omega)
  have r4 : (h + 4) % 2 ^ 31 = h + 4 := Nat.mod_eq_of_lt (by omega)
  have ne1 : ∀ m v, readWord (writeWord m h v) (h + 4) = readWord m (h + 4) := fun m v => readWord_writeWord_ne m h (h + 4) v (by omega)
  rcases i with _ | _ | _ | i
  · rfl
  · simp only [replyAfter, r0]; exact ne1 m result
  · simp only [replyAfter, r0, r2]; exact (readWord_writeWord_ne _ (h + 2) (h + 4) _ (by omega)).trans (ne1 m result)
  · omega

/-! ## The routine -/

omit [Vspa.Backend.Outs] in
/-- **The routine op by op**: after `k` ops memory has the first `k` of the three stores, and after all six control is at the
return address with the effect `completeEff`. -/
theorem complete_plain (s : St) (hq : s.Quiet) (hpc : s.pc = 0) (hj : s.jump = none) (ht : s.trap = false) (ret : Nat) (rest : List Nat)
    (hrs : s.rs = ret :: rest) :
    (∀ k, k ≤ 6 → (run0 completeCode.toArray k s).mem = replyAfter s.mem (s.a 0).toNat (s.g (wr 0)) (s.g (wr 1)) (s.g (wr 2)) (min k 3)) ∧
    run0 completeCode.toArray 6 s = { completeEff s with pc := ret, rs := rest } := by
  obtain ⟨hp, hf⟩ := hq
  obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap⟩ := s
  simp only at hp hf hpc hj ht hrs; subst hp hf hpc hj ht hrs
  constructor
  · intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases this with h | h | h | h | h | h | h <;> subst h <;> simp [run0, completeCode, step, exec, age, advance, replyAfter, St.addr]
  · simp [run0, completeCode, step, exec, age, advance, replyAfter, St.addr, completeEff]

/-! ## The call in the MIR -/

omit [Vspa.Backend.Outs] in
theorem complete_writes (m : Nat → Half) (p request status result : Word) :
    applyWrites m (Mir.complete.sem [p, request, status, result] m).2 = replyAfter m (p.toNat / 2) request status result 3 := rfl

/-- **`complete` is a routine as the translation proof wants it**, for every `ks` that names this effect. So the program theorems
(`Prg.packed_source`) cover a `main` that calls it. -/
theorem complete_fok {ks : List (String × (St → St))} (hks : ks.lookup completeSym = some completeEff) : FOk ks Mir.complete := by
  refine ⟨⟨⟨fun _ _ _ _ h => h, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ u _ _ x h => (outAt_taken (name := completeSym) (by decide) (by decide) u x h).elim⟩, fun vals hl s _ _ => ⟨completeEff, hks, ?_⟩⟩
  match vals, hl with
  | [p, request, status, result], _ =>
    intro u hu har
    have har : ArgRegs [p] [request, status, result] u := har
    have h0 : u.a 0 = p >>> 1 := har.1 0 (by simp) 0 rfl
    have g0 : u.g (wr 0) = request := har.2 0 (by simp)
    have g1 : u.g (wr 1) = status := har.2 1 (by simp)
    have g2 : u.g (wr 2) = result := har.2 2 (by simp)
    rw [kentry_eq u hu.quiet]
    refine ⟨⟨hu.quiet, hu.sp, hu.keeps.rs, ?_, fun h => absurd h (by decide), fun j hj => hu.g8 j hj,
      fun x hx => hu.a10 x (by omega) (a12_ne_ta x hx)⟩, rfl, rfl⟩
    rw [complete_writes]
    show replyAfter u.mem (u.a 0).toNat (u.g (wr 0)) (u.g (wr 1)) (u.g (wr 2)) 3 = _
    rw [h0, g0, g1, g2, toNat_shr1, hu.mem]

end Vspa.Backend
