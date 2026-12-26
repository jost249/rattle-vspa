/-
`pf_add_sx` after another routine (docs/PROOFS.md, "After another routine"): the contract under
`AuReady`, as `CopyFree.lean` does it for `pf_copy_sx`. The prologue (bundles 27–48) reads
the caller's records at the `rmad` of bundle 39 (snapshots) and the `wr` of bundles 37, 40
(the caller's V record) and 43 (the result of the `rmad` at 39); the step equations of
`AuFree.lean` are turned on for exactly these bundles.
-/
import VspaModel.Proofs.Add
import VspaModel.Proofs.AuFree

namespace Vspa.Proofs

open Vspa Vspa.Machine Vspa.Proofs.Programs
open Vspa.Arith.Lane (Prec)

/-- The entry normal form with the caller's AU state. -/
def adEntryF (s : St) (ops : List OpRes) (l0 l1 l2 : List Snap) (d : Option Landing) (Y X A G : Word) : St :=
  { adEntry s Y X A G with
    ops := ops
    dataReg := d
    snaps := #[l0, l1, l2] }

theorem adEntryF_eq (s : St) (hs : Fresh s) (hau : AuReady s) :
    { s with pc := 27 } =
      adEntryF s s.ops s.snaps[0]! s.snaps[1]! s.snaps[2]! s.dataReg (s.a[0]!) (s.a[1]!) (s.a[2]!) (s.g[0]!) := by
  have ha := Array.eq_lit20 s.a hs.a_size
  have hg := Array.eq_lit12 s.g hs.g_size
  have hmd := Array.eq_lit3 s.mode hau.mode_size
  have hsn := Array.eq_lit3 s.snaps hs.snaps_size
  have hv := hs.vra_size
  have hu := hs.vraU_size
  have e1 : (⟨(s.mode[1]!).mode, {}⟩ : PortMode) = s.mode[1]! := by rw [← hau.sign1]
  have e2 : (⟨(s.mode[2]!).mode, {}⟩ : PortMode) = s.mode[2]! := by rw [← hau.sign2]
  rcases s with ⟨a, g, creg, vra, vraU, rag, sprec, auPrec, vPrec, mode, snaps, ops, inflight, sload,
    dataReg, dmem, dmemU, loops, br, rot, loopCnt, pc0, k, jump, halted, notes, fault, nco⟩
  obtain ⟨_, _, _, hh, hj, hl, hsl, hi, hf, _, _⟩ := hs
  simp only at hh hj hl hsl hi hf ha hg hmd hsn e1 e2 hv hu ⊢
  subst hh hj hl hsl hi hf
  simp only [adEntryF, adEntry, lit_eq _ _ hv, lit_eq _ _ hu]
  rw [e1, e2, ← hmd, ← ha, ← hg, ← hsn]

/-! ## The prologue on a caller's AU state -/

theorem auOp_39 (s : St) :
    auOp s .rmad 39 = auOpRmad s.snaps[0]! s.snaps[1]! s.snaps[2]! s.vPrec 39 := auOp_rmad s 39
theorem doWr_37 (s : St) (ops : List OpRes) (r : Nat) : doWr s ops .straight r 37 = doWrS s ops r 37 :=
  doWr_straight s ops r 37
theorem doWr_40 (s : St) (ops : List OpRes) (r : Nat) : doWr s ops .straight r 40 = doWrS s ops r 40 :=
  doWr_straight s ops r 40
theorem doWr_43 (s : St) (ops : List OpRes) (r : Nat) : doWr s ops .straight r 43 = doWrS s ops r 43 :=
  doWr_straight s ops r 43

attribute [local cbv_opaque] auSrc auLanes auFlags auVp auNotes auNotesApp wrWordAny wrFlagAny
attribute [local cbv_eval] auOp_39 doWr_37 doWr_40 doWr_43 append_auNotes ldR_normal

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **The prologue** with V empty; snapshot lists and data register the caller's. -/
theorem ad_pro_empty (file : String) (bundles : Array Bundle) (s : St) (l0 l1 l2 : List Snap)
    (d : Option Landing) (Y X A : Word) (m : Nat) (hm : Nat.succ m < 2 ^ 32) :
    OkWith (AdPro s Y X A (BitVec.ofFin ⟨Nat.succ m, hm⟩) m)
      (steps (tdProg file bundles) 22
        (adEntryF s [] l0 l1 l2 d Y X A (BitVec.ofFin ⟨Nat.succ m, hm⟩))) := by
  have h : steps (tdProg file bundles) 22
        (adEntryF s [] l0 l1 l2 d Y X A (BitVec.ofFin ⟨Nat.succ m, hm⟩)) =
      steps (tdProg file bundles) 22
        (adEntryF s [] l0 l1 l2 d Y X A (BitVec.ofFin ⟨Nat.succ m, hm⟩)) := rfl
  cases s
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, ⟨_, _, _, _, rfl, by ad_flags⟩, ⟨_, _, rfl, by ad_flags⟩, ⟨_, rfl⟩, ⟨_, _, rfl, by ad_flags⟩,
    ⟨_, _, _, rfl, by ad_flags⟩, rfl, rfl, by ad_flags⟩

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **The prologue** with V's newest record a real result. -/
theorem ad_pro_real (file : String) (bundles : Array Bundle) (s : St) (l0 l1 l2 : List Snap)
    (d : Option Landing) (a : Nat) (v : Lanes) (vp : Prec) (l : Nat) (u : Array Bool)
    (ro : List OpRes) (Y X A : Word) (m : Nat) (hm : Nat.succ m < 2 ^ 32) :
    OkWith (AdPro s Y X A (BitVec.ofFin ⟨Nat.succ m, hm⟩) m)
      (steps (tdProg file bundles) 22
        (adEntryF s (⟨a, v, .real, vp, l, u⟩ :: ro) l0 l1 l2 d Y X A (BitVec.ofFin ⟨Nat.succ m, hm⟩))) := by
  have h : steps (tdProg file bundles) 22
        (adEntryF s (⟨a, v, .real, vp, l, u⟩ :: ro) l0 l1 l2 d Y X A (BitVec.ofFin ⟨Nat.succ m, hm⟩)) =
      steps (tdProg file bundles) 22
        (adEntryF s (⟨a, v, .real, vp, l, u⟩ :: ro) l0 l1 l2 d Y X A (BitVec.ofFin ⟨Nat.succ m, hm⟩)) := rfl
  cases s
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, ⟨_, _, _, _, rfl, by ad_flags⟩, ⟨_, _, rfl, by ad_flags⟩, ⟨_, rfl⟩, ⟨_, _, rfl, by ad_flags⟩,
    ⟨_, _, _, rfl, by ad_flags⟩, rfl, rfl, by ad_flags⟩

/-- **`pf_add_sx` after any routine that leaves `AuReady`**: the contract of `add_contract`,
and `AuRest` for the next routine. -/
theorem add_ready (p : MProg)
    (hp : (p.code, p.labels, p.loopEnd) = (timedomainCode, timedomainLabels, timedomainLoopEnd))
    (s : St) (hs : Fresh s) (hau : AuReady s) (hpre : AdPre (s.a[1]!) (s.a[2]!) (s.a[0]!) (s.g[0]!).toNat) :
    ∃ t, run p "_pf_add_sx" s = .ok t ∧
      (∀ g, g < 32 * (s.g[0]!).toNat →
        t.memWord ((s.a[0]!).toNat / 2 + g) =
          addWord (s.memWord ((s.a[1]!).toNat / 2 + g)) (s.memWord ((s.a[2]!).toNat / 2 + g))) ∧
      (∀ w, (w < (s.a[0]!).toNat / 2 ∨ (s.a[0]!).toNat / 2 + 32 * (s.g[0]!).toNat ≤ w) →
        t.memWord w = s.memWord w) ∧
      kept [0, 1, 2] 20 t.a = kept [0, 1, 2] 20 s.a ∧ kept [] 12 t.g = kept [] 12 s.g ∧ t.sload = [] ∧
      t.halted = true ∧ t.fault = none ∧ AuRest t ∧
      (AdKnown (s.a[1]!) (s.a[2]!) (s.g[0]!).toNat s.memWordU →
        (∀ g, g < 32 * (s.g[0]!).toNat → t.memWordU ((s.a[0]!).toNat / 2 + g) = false) ∧
        (∀ w, (w < (s.a[0]!).toNat / 2 ∨ (s.a[0]!).toNat / 2 + 32 * (s.g[0]!).toNat ≤ w) →
          t.memWordU w = s.memWordU w)) := by
  have hE := adEntryF_eq s hs hau
  rcases hau.ops with h0 | ⟨⟨a, v, k, vp, l, u⟩, ro, h0, hk⟩
  · conv at hE => rhs; rw [h0]
    exact add_core p hp s hs hpre (adEntryF s [] s.snaps[0]! s.snaps[1]! s.snaps[2]! s.dataReg) hE
      (fun file bundles Y X A m hm => ad_pro_empty file bundles s _ _ _ _ Y X A m hm)
  · simp only at hk
    subst hk
    conv at hE => rhs; rw [h0]
    exact add_core p hp s hs hpre
      (adEntryF s (⟨a, v, .real, vp, l, u⟩ :: ro) s.snaps[0]! s.snaps[1]! s.snaps[2]! s.dataReg) hE
      (fun file bundles Y X A m hm => ad_pro_real file bundles s _ _ _ _ a v vp l u ro Y X A m hm)

end Vspa.Proofs
