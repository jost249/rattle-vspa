/-
`pf_sum_lo2_sx` leaves the AU alone: after it the machine is as ready for the next routine as
before (docs/PROOFS.md, "After another routine"). It has no AU instruction, so V's records and the
snapshots only grow older; modes, precisions and the VRA are untouched, and the control state is at
rest. `KernelSpec.rest` asks for a V record that is a real result; this routine leaves one only if
it found one, so the statement is `AuReady` before → `AuReady` after.
-/
import VspaModel.Proofs.SumLo2
import VspaModel.Proofs.Gap
import VspaModel.Proofs.Copy

namespace Vspa.Proofs

open Vspa Vspa.Machine Vspa.Proofs.Programs

-- the memory line a scalar load brings along stays two atoms, as in SumLo2.lean
attribute [local cbv_opaque] lineWs lineUs
attribute [local cbv_eval] memLine_atoms

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- What the routine leaves of the state its contract does not speak of, from an entry whose
snapshot lists are written out and whose V records are none, or a newest one and the rest. -/
theorem sumLo2_leaves (p : MProg)
    (hp : (p.code, p.labels, p.loopEnd) = (timedomainCode, timedomainLabels, timedomainLoopEnd))
    (s : St) (hs : Fresh s) (l0 l1 l2 : List Snap) (hsn : s.snaps = #[l0, l1, l2])
    (ops : List OpRes) (hops : s.ops = ops) (k : Option OpKind)
    (hk : (ops = [] ∧ k = none) ∨ ∃ o r, ops = o :: r ∧ k = some o.kind)
    (ha : (s.a[0]!).toNat % 2 = 0) (hb : (s.a[0]!).toNat + 64 ≤ 2 ^ 32) :
    ∃ t, run p "_pf_sum_lo2_sx" s = .ok t ∧
      t.loops = [] ∧ t.jump = none ∧ t.inflight = [] ∧ t.a.size = 20 ∧ t.g.size = 12 ∧
      t.vra = s.vra ∧ t.vraU = s.vraU ∧ t.mode = s.mode ∧ t.sprec = s.sprec ∧
      t.ops.head?.map (·.kind) = k ∧ t.snaps.size = 3 := by
  obtain ⟨file, bundles, code, labels, loopEnd⟩ := p
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl, rfl⟩ := hp
  suffices h : (run ⟨file, bundles, _, _, _⟩ "_pf_sum_lo2_sx" s).map
      (fun t : St => (t.loops, t.jump, t.inflight, t.a.size, t.g.size, t.vra, t.vraU, t.mode, t.sprec,
        t.ops.head?.map (·.kind), t.snaps.size)) =
      .ok ([], none, [], 20, 12, s.vra, s.vraU, s.mode, s.sprec, k, 3) by
    obtain ⟨t, h1, h2⟩ := Except.exists_of_map h
    simp only [Prod.mk.injEq] at h2
    exact ⟨t, h1, h2⟩
  rw [run_eq _ _ _ 79 (by rfl), hs.eq]
  generalize hA : s.a[0]! = A at ha hb ⊢
  have ha' : Nat.mod A.toNat 2 = 0 := ha
  simp only [freshSt]
  rw [hA, hsn, hops]
  have hmod : ∀ c : Word, c.toNat < 64 →
      Nat.mod (BitVec.toNat (BitVec.add A c)) 2 = Nat.mod c.toNat 2 :=
    fun c hc => addr_mod2 A c ha (by omega)
  rcases hk with ⟨rfl, rfl⟩ | ⟨o, r, rfl, rfl⟩
  all_goals
    conv => lhs; cbv
    simp (config := { maxSteps := 10000000 }) only [hmod, ha', BitVec.toNat_ofFin, Nat.reduceLT]
    conv => lhs; cbv

/-- **Ready before, ready after.** -/
theorem sumLo2_keeps_ready (p : MProg)
    (hp : (p.code, p.labels, p.loopEnd) = (timedomainCode, timedomainLabels, timedomainLoopEnd))
    (s : St) (hs : Fresh s) (hau : AuReady s)
    (ha : (s.a[0]!).toNat % 2 = 0) (hb : (s.a[0]!).toNat + 64 ≤ 2 ^ 32) (t : St)
    (ht : run p "_pf_sum_lo2_sx" s = .ok t) (hf : t.fault = none) (hsl : t.sload = []) :
    Fresh { t with halted := false } ∧ AuReady t := by
  obtain ⟨k, hk, hk'⟩ : ∃ k : Option OpKind, ((s.ops = [] ∧ k = none) ∨ ∃ o r, s.ops = o :: r ∧ k = some o.kind) ∧
      (k = none ∨ k = some .real) := by
    rcases hau.ops with h | ⟨o, r, h, hr⟩
    · exact ⟨none, .inl ⟨h, rfl⟩, .inl rfl⟩
    · exact ⟨some o.kind, .inr ⟨o, r, h, rfl⟩, .inr (by rw [hr])⟩
  obtain ⟨t', h, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    sumLo2_leaves p hp s hs _ _ _ (Array.eq_lit3 _ hs.snaps_size) s.ops rfl k hk ha hb
  have e : t = t' := by injection ht.symm.trans h
  subst e
  exact ⟨⟨h4, h5, h11, rfl, h2, h1, hsl, h3,
      hf, by show t.vra.size = 256; rw [h6]; exact hs.vra_size,
      by show t.vraU.size = 512; rw [h7]; exact hs.vraU_size⟩,
    ⟨by
      cases ho : t.ops with
      | nil => exact .inl rfl
      | cons o r =>
        rw [ho] at h10
        rcases hk' with e | e <;> rw [e] at h10 <;> simp at h10
        exact .inr ⟨o, r, rfl, h10⟩, by rw [h8]; exact hau.mode_size,
      by rw [h8]; exact hau.sign1, by rw [h8]; exact hau.sign2, by rw [h9]; exact hau.sprec_size⟩⟩

end Vspa.Proofs
