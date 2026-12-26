/-
`pf_bitrev_sx`, `pf_add_sx` and `pf_mul_sx` at the scalar level, as `copybitsEff` is for `pf_copybits_sx`
(Backend/Copybits.lean): precondition and read footprint on Rattle's byte arguments, the effect as a function on
scalar states (`bitrevEff`, `vecAddEff`, `vecMulEff`), and the effect's agreement with the machine run (`*Eff_ok`).
-/
import VspaModel.Backend.Copybits

namespace Vspa.Backend

open Vspa.Proofs

/-! ## `pf_bitrev_sx` -/

/-- `pf_bitrev_sx(dst, src)`: `bitrevKernel`'s precondition on the half-word addresses. -/
def bitrevPreB (args : List Word) : Prop :=
  Vspa.Proofs.Pre ((args.headD 0#32) >>> 1) ((args.getD 1 0#32) >>> 1) ∧
    (args.headD 0#32).toNat % 2 = 0 ∧ (args.getD 1 0#32).toNat % 2 = 0

/-- The half-words it reads: the 1024 words of `src`. -/
def bitrevReads (args : List Word) (h : Nat) : Prop :=
  (args.getD 1 0#32).toNat / 2 ≤ h ∧ h < (args.getD 1 0#32).toNat / 2 + 2048

/-- DMEM by word after `pf_bitrev_sx(a0, a1)`: word `i` of `dst` is word `rev10 i` of `src`. The contract has
`dst[rev10 g] = src[g]`; `rev10` is its own inverse. -/
def bitrevMemW (s : St) (w : Nat) : Word :=
  if (s.a 0).toNat / 2 ≤ w ∧ w < (s.a 0).toNat / 2 + 1024 then
    readWord s.mem (2 * ((s.a 1).toNat / 2 + rev10 (w - (s.a 0).toNat / 2)))
  else readWord s.mem (2 * w)

/-- `pf_bitrev_sx` as a function on scalar states. -/
def bitrevEff (s : St) : St := { poisonRegs s bitrevKernel.clobA [] with mem := halves (bitrevMemW s) }

/-- **`bitrevEff` agrees with the contract** on everything it fixes: memory, the kept registers,
`sp`, the return stack and the control state. -/
theorem bitrevEff_ok (p : Vspa.Machine.MProg)
    (hp : (p.code, p.labels, p.loopEnd) = (bitrevKernel.code, bitrevKernel.labels, bitrevKernel.loopEnd))
    (s : St) (m : Vspa.Machine.St) (hm : Fresh m) (hau : AuReady m) (hs : Stands m s)
    (hpre : Vspa.Proofs.Pre (s.a 0) (s.a 1)) :
    ∃ t, Vspa.Machine.run p bitrevKernel.entry m = .ok t ∧ ∀ fl : Word × FlagY,
      (bitrevEff s).mem = (s.afterKernel t.view fl).mem ∧
      (∀ i : G, (bitrevEff s).g i = (s.afterKernel t.view fl).g i) ∧
      (∀ i : A, i.val ∉ bitrevKernel.clobA → (bitrevEff s).a i = (s.afterKernel t.view fl).a i) ∧
      (bitrevEff s).sp = (s.afterKernel t.view fl).sp ∧
      (bitrevEff s).rs = (s.afterKernel t.view fl).rs ∧
      Keeps (s.afterKernel t.view fl) (bitrevEff s) := by
  have e0 : s.kview.a 0 = s.a 0 := kview_a s 0 (by decide)
  have e1 : s.kview.a 1 = s.a 1 := kview_a s 1 (by decide)
  obtain ⟨t, hrun, hpost, hstep⟩ :=
    kernel_step bitrevKernel bitrevKernel_holds p hp s m hm (fun _ => hau) hs
      (by show Vspa.Proofs.Pre (s.kview.a 0) (s.kview.a 1)
          rw [e0, e1]; exact hpre)
  obtain ⟨hY, hfr, -⟩ := hpost
  dsimp only at hY hfr
  rw [e0, e1] at hY
  rw [e0] at hfr
  refine ⟨t, hrun, fun fl => ?_⟩
  obtain ⟨_, _, hgk, haK, hgK, _, _, hsp, hrs, hkeep, _⟩ := hstep fl
  refine ⟨?_, fun i => ?_, fun i hi => ?_, hsp.symm, hrs.symm, ⟨hrs, hkeep.pc, hkeep.jump, hkeep.trap, hkeep.lc⟩⟩
  · show halves (bitrevMemW s) = halves t.view.mem
    congr 1
    funext w
    unfold bitrevMemW
    split
    · rename_i h
      have hlt : w - (s.a 0).toNat / 2 < 1024 := by omega
      have := hY (rev10 (w - (s.a 0).toNat / 2)) (rev10_lt hlt)
      rw [rev10_rev10_all _ hlt, show (s.a 0).toNat / 2 + (w - (s.a 0).toNat / 2) = w by omega] at this
      rw [this]
      rfl
    · rename_i h
      rw [hfr w (by omega)]
      rfl
  · rw [hgK i (by simp [bitrevKernel])]
    show (if i.val ∈ ([] : List Nat) then poison else s.g i) = s.g i
    rw [if_neg (by simp)]
  · rw [haK i hi]
    show (if i.val ∈ bitrevKernel.clobA then poison else s.a i) = s.a i
    rw [if_neg hi]

/-! ## `pf_add_sx` and `pf_mul_sx` -/

/-- The half-words the meanings of the two read: the `n` lines of X and the `n` lines of B. (The routines load
four lines more of each, which never reach Y.) -/
def twoReads (args : List Word) (h : Nat) : Prop :=
  ((args.getD 1 0#32).toNat / 2 ≤ h ∧ h < (args.getD 1 0#32).toNat / 2 + 64 * (args.getD 3 0#32).toNat) ∨
    ((args.getD 2 0#32).toNat / 2 ≤ h ∧ h < (args.getD 2 0#32).toNat / 2 + 64 * (args.getD 3 0#32).toNat)

/-- DMEM by word after a routine that writes `f x b` for each word of X (`a1`) and B (`a2`) to Y (`a0`),
`g0` lines. -/
def twoMemW (f : Word → Word → Word) (s : St) (w : Nat) : Word :=
  if (s.a 0).toNat / 2 ≤ w ∧ w < (s.a 0).toNat / 2 + 32 * (s.g 0).toNat then
    f (readWord s.mem (2 * ((s.a 1).toNat / 2 + (w - (s.a 0).toNat / 2))))
      (readWord s.mem (2 * ((s.a 2).toNat / 2 + (w - (s.a 0).toNat / 2))))
  else readWord s.mem (2 * w)

/-- `pf_add_sx(y, x, b, n)`: `addKernel`'s precondition on the half-word addresses. -/
def vecAddPreB (args : List Word) : Prop :=
  AdPre ((args.getD 1 0#32) >>> 1) ((args.getD 2 0#32) >>> 1) ((args.headD 0#32) >>> 1) (args.getD 3 0#32).toNat ∧
    (args.headD 0#32).toNat % 2 = 0 ∧ (args.getD 1 0#32).toNat % 2 = 0 ∧ (args.getD 2 0#32).toNat % 2 = 0

/-- `pf_add_sx` as a function on scalar states. -/
def vecAddEff (s : St) : St := { poisonRegs s addKernel.clobA [] with mem := halves (twoMemW addWord s) }

/-- **`vecAddEff` agrees with the contract** on everything it fixes. -/
theorem vecAddEff_ok (p : Vspa.Machine.MProg)
    (hp : (p.code, p.labels, p.loopEnd) = (addKernel.code, addKernel.labels, addKernel.loopEnd))
    (s : St) (m : Vspa.Machine.St) (hm : Fresh m) (hau : AuReady m) (hs : Stands m s)
    (hpre : AdPre (s.a 1) (s.a 2) (s.a 0) (s.g 0).toNat) :
    ∃ t, Vspa.Machine.run p addKernel.entry m = .ok t ∧ ∀ fl : Word × FlagY,
      (vecAddEff s).mem = (s.afterKernel t.view fl).mem ∧
      (∀ i : G, (vecAddEff s).g i = (s.afterKernel t.view fl).g i) ∧
      (∀ i : A, i.val ∉ addKernel.clobA → (vecAddEff s).a i = (s.afterKernel t.view fl).a i) ∧
      (vecAddEff s).sp = (s.afterKernel t.view fl).sp ∧
      (vecAddEff s).rs = (s.afterKernel t.view fl).rs ∧
      Keeps (s.afterKernel t.view fl) (vecAddEff s) := by
  have e0 : s.kview.a 0 = s.a 0 := kview_a s 0 (by decide)
  have e1 : s.kview.a 1 = s.a 1 := kview_a s 1 (by decide)
  have e2 : s.kview.a 2 = s.a 2 := kview_a s 2 (by decide)
  have eg : s.kview.g 0 = s.g 0 := kview_g s 0 (by decide)
  obtain ⟨t, hrun, hpost, hstep⟩ :=
    kernel_step addKernel addKernel_holds p hp s m hm (fun _ => hau) hs
      (by show AdPre (s.kview.a 1) (s.kview.a 2) (s.kview.a 0) (s.kview.g 0).toNat
          rw [e0, e1, e2, eg]; exact hpre)
  obtain ⟨hY, hfr, -⟩ := hpost
  dsimp only at hY hfr
  rw [e0, e1, e2, eg] at hY
  rw [e0, eg] at hfr
  refine ⟨t, hrun, fun fl => ?_⟩
  obtain ⟨_, _, hgk, haK, hgK, _, _, hsp, hrs, hkeep, _⟩ := hstep fl
  refine ⟨?_, fun i => ?_, fun i hi => ?_, hsp.symm, hrs.symm, ⟨hrs, hkeep.pc, hkeep.jump, hkeep.trap, hkeep.lc⟩⟩
  · show halves (twoMemW addWord s) = halves t.view.mem
    congr 1
    funext w
    unfold twoMemW
    split
    · rename_i h
      have := hY (w - (s.a 0).toNat / 2) (by omega)
      rw [show (s.a 0).toNat / 2 + (w - (s.a 0).toNat / 2) = w by omega] at this
      rw [this]
      rfl
    · rename_i h
      rw [hfr w (by omega)]
      rfl
  · rw [hgK i (by simp [addKernel])]
    show (if i.val ∈ ([] : List Nat) then poison else s.g i) = s.g i
    rw [if_neg (by simp)]
  · rw [haK i hi]
    show (if i.val ∈ addKernel.clobA then poison else s.a i) = s.a i
    rw [if_neg hi]

/-- `pf_mul_sx(y, x, b, n)`: `mulKernel`'s precondition on the half-word addresses. -/
def vecMulPreB (args : List Word) : Prop :=
  MuPre ((args.getD 1 0#32) >>> 1) ((args.getD 2 0#32) >>> 1) ((args.headD 0#32) >>> 1) (args.getD 3 0#32).toNat ∧
    (args.headD 0#32).toNat % 2 = 0 ∧ (args.getD 1 0#32).toNat % 2 = 0 ∧ (args.getD 2 0#32).toNat % 2 = 0

/-- `pf_mul_sx` as a function on scalar states. -/
def vecMulEff (s : St) : St := { poisonRegs s mulKernel.clobA [] with mem := halves (twoMemW mulWord s) }

/-- **`vecMulEff` agrees with the contract** on everything it fixes. -/
theorem vecMulEff_ok (p : Vspa.Machine.MProg)
    (hp : (p.code, p.labels, p.loopEnd) = (mulKernel.code, mulKernel.labels, mulKernel.loopEnd))
    (s : St) (m : Vspa.Machine.St) (hm : Fresh m) (hau : AuReady m) (hs : Stands m s)
    (hpre : MuPre (s.a 1) (s.a 2) (s.a 0) (s.g 0).toNat) :
    ∃ t, Vspa.Machine.run p mulKernel.entry m = .ok t ∧ ∀ fl : Word × FlagY,
      (vecMulEff s).mem = (s.afterKernel t.view fl).mem ∧
      (∀ i : G, (vecMulEff s).g i = (s.afterKernel t.view fl).g i) ∧
      (∀ i : A, i.val ∉ mulKernel.clobA → (vecMulEff s).a i = (s.afterKernel t.view fl).a i) ∧
      (vecMulEff s).sp = (s.afterKernel t.view fl).sp ∧
      (vecMulEff s).rs = (s.afterKernel t.view fl).rs ∧
      Keeps (s.afterKernel t.view fl) (vecMulEff s) := by
  have e0 : s.kview.a 0 = s.a 0 := kview_a s 0 (by decide)
  have e1 : s.kview.a 1 = s.a 1 := kview_a s 1 (by decide)
  have e2 : s.kview.a 2 = s.a 2 := kview_a s 2 (by decide)
  have eg : s.kview.g 0 = s.g 0 := kview_g s 0 (by decide)
  obtain ⟨t, hrun, hpost, hstep⟩ :=
    kernel_step mulKernel mulKernel_holds p hp s m hm (fun _ => hau) hs
      (by show MuPre (s.kview.a 1) (s.kview.a 2) (s.kview.a 0) (s.kview.g 0).toNat
          rw [e0, e1, e2, eg]; exact hpre)
  obtain ⟨hY, hfr, -⟩ := hpost
  dsimp only at hY hfr
  rw [e0, e1, e2, eg] at hY
  rw [e0, eg] at hfr
  refine ⟨t, hrun, fun fl => ?_⟩
  obtain ⟨_, _, hgk, haK, hgK, _, _, hsp, hrs, hkeep, _⟩ := hstep fl
  refine ⟨?_, fun i => ?_, fun i hi => ?_, hsp.symm, hrs.symm, ⟨hrs, hkeep.pc, hkeep.jump, hkeep.trap, hkeep.lc⟩⟩
  · show halves (twoMemW mulWord s) = halves t.view.mem
    congr 1
    funext w
    unfold twoMemW
    split
    · rename_i h
      have := hY (w - (s.a 0).toNat / 2) (by omega)
      rw [show (s.a 0).toNat / 2 + (w - (s.a 0).toNat / 2) = w by omega] at this
      rw [this]
      rfl
    · rename_i h
      rw [hfr w (by omega)]
      rfl
  · rw [hgK i (by simp [mulKernel])]
    show (if i.val ∈ ([] : List Nat) then poison else s.g i) = s.g i
    rw [if_neg (by simp)]
  · rw [haK i hi]
    show (if i.val ∈ mulKernel.clobA then poison else s.a i) = s.a i
    rw [if_neg hi]

end Vspa.Backend
