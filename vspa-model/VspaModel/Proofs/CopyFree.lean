/-
`pf_copy_sx` after another routine (docs/PROOFS.md, "Stale AU records"): the contract under
`AuReady` instead of `AuIdle`, and `pf_copy_sx` twice in a row.

`AuIdle` asks for an empty AU pipeline at entry. What a routine leaves is not empty: its last
snapshots and results, the data register of its last load. `AuReady` asks only that V's newest
record, if there is one, is a real result (`wr.straight` of a `cmad` record faults); snapshots
and data register are arbitrary. The prologue runs on such a state with the three equations of
`AuFree.lean` as local `cbv_eval` rules, so the caller's records stay symbolic: they reach only
VRA words that the prologue overwrites before it reads them, and records the loop never
reaches. `pf_copy_sx` itself leaves a state that meets `AuReady` (`AuRest`), so calls chain.
-/
import VspaModel.Proofs.Copy
import VspaModel.Proofs.AuFree

namespace Vspa.Proofs

open Vspa Vspa.Machine Vspa.Proofs.Programs
open Vspa.Arith.Lane (Prec)

/-- The entry normal form with the caller's AU state: V records `ops`, the three snapshot
lists and the data register as they are. -/
def cpEntryF (s : St) (ops : List OpRes) (l0 l1 l2 : List Snap) (d : Option Landing) (Y X G : Word) : St :=
  { cpEntry s Y X G with
    ops := ops
    dataReg := d
    snaps := #[l0, l1, l2] }

theorem cpEntryF_eq (s : St) (hs : Fresh s) (hau : AuReady s) :
    { s with pc := 55 } =
      cpEntryF s s.ops s.snaps[0]! s.snaps[1]! s.snaps[2]! s.dataReg (s.a[0]!) (s.a[1]!) (s.g[0]!) := by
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
  simp only [cpEntryF, cpEntry, lit_eq _ _ hv, lit_eq _ _ hu]
  rw [e1, e2, ← hmd, ← ha, ← hg, ← hsn]

/-! ## The prologue on a caller's AU state

Three bundles read the caller's records: the `rmad` at 64 (the caller's snapshots), the `wr` at
64 and 66 (the caller's V record) and the `wr` at 68 (the result of the `rmad` at 64). The
step equations of `AuFree.lean` are turned on for exactly these bundles, so every other bundle
runs as in `cp_pro`. `ld.normal` at 65 reads the caller's data register; `ldR_normal` covers
every `ld.normal`. The functions of the caller's records are opaque to `cbv`, so they stay atoms;
`append_auNotes` keeps `notes ++ auNotes …` one atom too, because `Array.append` loops over
its second argument. -/

theorem auOp_64 (s : St) :
    auOp s .rmad 64 = auOpRmad s.snaps[0]! s.snaps[1]! s.snaps[2]! s.vPrec 64 := auOp_rmad s 64
theorem doWr_64 (s : St) (ops : List OpRes) (r : Nat) : doWr s ops .straight r 64 = doWrS s ops r 64 :=
  doWr_straight s ops r 64
theorem doWr_66 (s : St) (ops : List OpRes) (r : Nat) : doWr s ops .straight r 66 = doWrS s ops r 66 :=
  doWr_straight s ops r 66
theorem doWr_68 (s : St) (ops : List OpRes) (r : Nat) : doWr s ops .straight r 68 = doWrS s ops r 68 :=
  doWr_straight s ops r 68

attribute [local cbv_opaque] auSrc auLanes auFlags auVp auNotes auNotesApp wrWordAny wrFlagAny
attribute [local cbv_eval] auOp_64 append_auNotes doWr_64 doWr_66 doWr_68 ldR_normal

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **The prologue** with V empty; snapshot lists and data register the caller's. -/
theorem cp_pro_empty (file : String) (bundles : Array Bundle) (s : St) (l0 l1 l2 : List Snap)
    (d : Option Landing) (Y X : Word) (m : Nat) (hm : Nat.succ m < 2 ^ 32) :
    OkWith (CpPro s Y X (BitVec.ofFin ⟨Nat.succ m, hm⟩) m)
      (steps (tdProg file bundles) 19 (cpEntryF s [] l0 l1 l2 d Y X (BitVec.ofFin ⟨Nat.succ m, hm⟩))) := by
  have h : steps (tdProg file bundles) 19 (cpEntryF s [] l0 l1 l2 d Y X (BitVec.ofFin ⟨Nat.succ m, hm⟩)) =
      steps (tdProg file bundles) 19 (cpEntryF s [] l0 l1 l2 d Y X (BitVec.ofFin ⟨Nat.succ m, hm⟩)) := rfl
  cases s
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, ⟨_, _, rfl, by cp_flags⟩, ⟨_, _, rfl, by cp_flags⟩, ⟨_, rfl⟩, ⟨_, rfl⟩,
    ⟨_, _, _, rfl, by cp_flags⟩, rfl, rfl, rfl, by cp_flags⟩

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **The prologue** with V's newest record a real result (any age, lanes, `Vprec`, flags). -/
theorem cp_pro_real (file : String) (bundles : Array Bundle) (s : St) (l0 l1 l2 : List Snap)
    (d : Option Landing) (a : Nat) (v : Lanes) (vp : Prec) (l : Nat) (u : Array Bool) (ro : List OpRes)
    (Y X : Word) (m : Nat) (hm : Nat.succ m < 2 ^ 32) :
    OkWith (CpPro s Y X (BitVec.ofFin ⟨Nat.succ m, hm⟩) m)
      (steps (tdProg file bundles) 19
        (cpEntryF s (⟨a, v, .real, vp, l, u⟩ :: ro) l0 l1 l2 d Y X (BitVec.ofFin ⟨Nat.succ m, hm⟩))) := by
  have h : steps (tdProg file bundles) 19
        (cpEntryF s (⟨a, v, .real, vp, l, u⟩ :: ro) l0 l1 l2 d Y X (BitVec.ofFin ⟨Nat.succ m, hm⟩)) =
      steps (tdProg file bundles) 19
        (cpEntryF s (⟨a, v, .real, vp, l, u⟩ :: ro) l0 l1 l2 d Y X (BitVec.ofFin ⟨Nat.succ m, hm⟩)) := rfl
  cases s
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, ⟨_, _, rfl, by cp_flags⟩, ⟨_, _, rfl, by cp_flags⟩, ⟨_, rfl⟩, ⟨_, rfl⟩,
    ⟨_, _, _, rfl, by cp_flags⟩, rfl, rfl, rfl, by cp_flags⟩

/-! ## The contract under `AuReady` -/

/-- **`pf_copy_sx` after any routine that leaves `AuReady`**: the contract of `copy_contract`,
and `AuRest` (so `AuReady` again) for the next routine. -/
theorem copy_ready (p : MProg)
    (hp : (p.code, p.labels, p.loopEnd) = (timedomainCode, timedomainLabels, timedomainLoopEnd))
    (s : St) (hs : Fresh s) (hau : AuReady s) (hpre : CpPre (s.a[1]!) (s.a[0]!) (s.g[0]!).toNat) :
    ∃ t, run p "_pf_copy_sx" s = .ok t ∧
      (∀ g, g < 32 * (s.g[0]!).toNat →
        t.memWord ((s.a[0]!).toNat / 2 + g) = copyWord (s.memWord ((s.a[1]!).toNat / 2 + g))) ∧
      (∀ w, (w < (s.a[0]!).toNat / 2 ∨ (s.a[0]!).toNat / 2 + 32 * (s.g[0]!).toNat ≤ w) →
        t.memWord w = s.memWord w) ∧
      kept [0, 1] 20 t.a = kept [0, 1] 20 s.a ∧ kept [] 12 t.g = kept [] 12 s.g ∧ t.sload = [] ∧
      t.halted = true ∧ t.fault = none ∧ AuRest t ∧
      (CpKnown (s.a[1]!) (s.g[0]!).toNat s.memWordU →
        (∀ g, g < 32 * (s.g[0]!).toNat → t.memWordU ((s.a[0]!).toNat / 2 + g) = false) ∧
        (∀ w, (w < (s.a[0]!).toNat / 2 ∨ (s.a[0]!).toNat / 2 + 32 * (s.g[0]!).toNat ≤ w) →
          t.memWordU w = s.memWordU w)) := by
  have hE := cpEntryF_eq s hs hau
  rcases hau.ops with h0 | ⟨⟨a, v, k, vp, l, u⟩, ro, h0, hk⟩
  · conv at hE => rhs; rw [h0]
    exact copy_core p hp s hs hpre (cpEntryF s [] s.snaps[0]! s.snaps[1]! s.snaps[2]! s.dataReg) hE
      (fun file bundles Y X m hm => cp_pro_empty file bundles s _ _ _ _ Y X m hm)
  · simp only at hk
    subst hk
    conv at hE => rhs; rw [h0]
    exact copy_core p hp s hs hpre
      (cpEntryF s (⟨a, v, .real, vp, l, u⟩ :: ro) s.snaps[0]! s.snaps[1]! s.snaps[2]! s.dataReg) hE
      (fun file bundles Y X m hm => cp_pro_real file bundles s _ _ _ _ a v vp l u ro Y X m hm)

/-- **`pf_copy_sx` twice.** The first call starts from `AuReady` (in particular from `AuIdle`);
the caller then sets new arguments in `a` and `g` and calls again on the AU state the first call
left. Both calls meet the copy contract, the second one on the memory the first one left. -/
theorem copy_copy (p : MProg)
    (hp : (p.code, p.labels, p.loopEnd) = (timedomainCode, timedomainLabels, timedomainLoopEnd))
    (s : St) (hs : Fresh s) (hau : AuReady s) (hpre : CpPre (s.a[1]!) (s.a[0]!) (s.g[0]!).toNat)
    (a' : Array Word) (g' : Array Word) (ha' : a'.size = 20) (hg' : g'.size = 12)
    (hpre' : CpPre (a'[1]!) (a'[0]!) (g'[0]!).toNat) :
    ∃ t1 t2, run p "_pf_copy_sx" s = .ok t1 ∧
      run p "_pf_copy_sx" { t1 with halted := false, a := a', g := g' } = .ok t2 ∧
      (∀ g, g < 32 * (s.g[0]!).toNat →
        t1.memWord ((s.a[0]!).toNat / 2 + g) = copyWord (s.memWord ((s.a[1]!).toNat / 2 + g))) ∧
      (∀ w, (w < (s.a[0]!).toNat / 2 ∨ (s.a[0]!).toNat / 2 + 32 * (s.g[0]!).toNat ≤ w) →
        t1.memWord w = s.memWord w) ∧
      (∀ g, g < 32 * (g'[0]!).toNat →
        t2.memWord ((a'[0]!).toNat / 2 + g) = copyWord (t1.memWord ((a'[1]!).toNat / 2 + g))) ∧
      (∀ w, (w < (a'[0]!).toNat / 2 ∨ (a'[0]!).toNat / 2 + 32 * (g'[0]!).toNat ≤ w) →
        t2.memWord w = t1.memWord w) ∧
      t2.halted = true ∧ t2.fault = none ∧ AuRest t2 := by
  obtain ⟨t1, h1, m1, o1, -, -, hsl, -, hf, R, -⟩ := copy_ready p hp s hs hau hpre
  have F := R.fresh hf hsl
  have A := R.ready
  have hs2 : Fresh { t1 with halted := false, a := a', g := g' } :=
    { F with a_size := ha', g_size := hg' }
  have hau2 : AuReady { t1 with halted := false, a := a', g := g' } :=
    ⟨A.ops, A.mode_size, A.sign1, A.sign2, A.sprec_size⟩
  obtain ⟨t2, h2, m2, o2, -, -, -, hh2, hf2, R2, -⟩ :=
    copy_ready p hp { t1 with halted := false, a := a', g := g' } hs2 hau2 hpre'
  exact ⟨t1, t2, h1, h2, m1, o1, m2, o2, hh2, hf2, R2⟩

end Vspa.Proofs
