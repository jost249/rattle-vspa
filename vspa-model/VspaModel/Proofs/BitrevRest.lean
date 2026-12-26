/-
`pf_bitrev_sx` leaves the AU alone, as `pf_sum_lo2_sx` does (SumLo2Rest.lean): after it the machine is as
ready for the next routine as before (docs/PROOFS.md, "After another routine").

`step_au` is about any text without AU ops: a bundle of it leaves V's newest record its kind, and the modes,
the precisions and the size of the `g` file as they are. It goes through the phases of `Machine.step`, as
`Machine/Modes.lean` does for the control registers. The rest is the end of the run in `Bitrev.lean`.
-/
import VspaModel.Proofs.Bitrev
import VspaModel.Proofs.Copy
import VspaModel.Machine.Modes

namespace Vspa.Proofs

open Vspa Vspa.Machine Vspa.Proofs.Programs
open Vspa.Machine.Modes (bind_ok)

/-! ## A text without AU ops -/

/-- An op of the memory, the scalar unit or the loops that `step_au` is proved for. -/
def quietI : Instr → Bool
  | .nop | .fnop | .mv .. | .add .. | .setBr .. | .stW .. | .setRot .. | .ror | .clrVRA | .setLoop .. | .loopBegin | .loopEnd
  | .ldV .. | .ldR .. | .rts => true
  | _ => false

/-- What such a text leaves alone. -/
def auOf (t : St) : Option OpKind × Array PortMode × Array Vspa.Arith.Lane.Prec × Nat :=
  (t.ops.head?.map (·.kind), t.mode, t.sprec, t.g.size)

theorem foldl_au {β : Type} (f : St → β → St) (h : ∀ t x, auOf (f t x) = auOf t) :
    ∀ (l : List β) (t : St), auOf (l.foldl f t) = auOf t
  | [], _ => rfl
  | x :: l, t => (foldl_au f h l _).trans (h t x)

theorem foldlM_au (f : St → Instr → M St) (h : ∀ t x u, quietI x = true → f t x = .ok u → auOf u = auOf t) :
    ∀ (l : List Instr) (t u : St), l.all quietI = true → l.foldlM f t = .ok u → auOf u = auOf t
  | [], t, u, _, e => by cases e; rfl
  | x :: l, t, u, hp, e => by
    rw [List.all_cons, Bool.and_eq_true] at hp
    rw [List.foldlM_cons] at e
    cases hx : f t x with
    | error => rw [hx] at e; cases e
    | ok v =>
      rw [hx] at e
      exact (foldlM_au f h l v u hp.2 e).trans (h t x v hp.1 hx)

theorem setReg_au (t : St) (r : Reg) (v : Word) : auOf (t.setReg r v) = auOf t := by
  unfold St.setReg auOf; split
  · rfl
  · simp

theorem commitLd_au (t : St) (l : Landing) (m : LdMode) (r : Nat) : auOf (commitLd t l m r) = auOf t := by
  unfold commitLd; dsimp only
  cases m
  case l2h_h2l | h2l_l2h => refine (foldl_au _ (fun _ _ => ?_) _ _).trans (foldl_au _ (fun _ _ => ?_) _ _) <;> rfl
  all_goals (refine foldl_au _ (fun _ _ => ?_) _ _; rfl)

theorem rorR0R1_au (s t : St) : auOf (rorR0R1 s t) = auOf t := by
  unfold rorR0R1; refine foldl_au _ (fun _ _ => ?_) _ _; rfl

theorem rorR2R3_au (s t : St) : auOf (rorR2R3 s t) = auOf t := by
  unfold rorR2R3; refine foldl_au _ (fun _ _ => ?_) _ _; rfl

theorem mode_au {c : Ctx} {t u : St} {i : Instr} (hq : quietI i = true) (h : phaseMode c t i = .ok u) : auOf u = auOf t := by
  cases i <;> first | (cases hq; done) | (cases h; rfl)

theorem rd_au {c : Ctx} {t u : St} {i : Instr} (hq : quietI i = true) (h : phaseRd c t i = .ok u) : auOf u = auOf t := by
  cases i <;> first | (cases hq; done) | (cases h; rfl)

theorem phaseAU_au {c : Ctx} {t u : St} {i : Instr} (hq : quietI i = true) (h : phaseAU c t i = .ok u) : auOf u = auOf t := by
  cases i <;> first | (cases hq; done) | (cases h; rfl)

theorem vra_au {c : Ctx} {l : List Instr} {t u : St} {i : Instr} (hq : quietI i = true) (h : phaseVra c l t i = .ok u) :
    auOf u = auOf t := by
  cases i with
  | ror =>
    unfold phaseVra at h
    try dsimp only at h
    split at h
    · cases h
    · cases h; rfl
  | ldR md r =>
    unfold phaseVra at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · rw [← Except.ok.inj h]; exact commitLd_au _ _ _ _
    · rw [← Except.ok.inj h]
      show auOf (ite _ _ _ : St) = _
      split
      · exact (commitLd_au _ _ _ _).trans (commitLd_au _ _ _ _)
      · exact commitLd_au _ _ _ _
  | _ => first | (cases hq; done) | (cases h; rfl)

theorem mem_au {c : Ctx} {t u : St} {i : Instr} (hq : quietI i = true) (h : phaseMem c t i = .ok u) : auOf u = auOf t := by
  cases i with
  | stW r pm b =>
    unfold phaseMem at h
    obtain ⟨⟨t1, a⟩, h1, h⟩ := bind_ok h
    have e : auOf t1 = auOf t := by
      split at h1
      · split at h1
        · cases h1; rfl
        · cases h1
      · cases h1; rfl
    rw [← Except.ok.inj h]; exact (setReg_au _ _ _).trans e
  | ldV r pm => rw [← Except.ok.inj h]; exact setReg_au _ _ _
  | _ => first | (cases hq; done) | (cases h; rfl)

theorem scalar_au {c : Ctx} {t u : St} {i : Instr} (hq : quietI i = true) (h : phaseScalar c t i = .ok u) : auOf u = auOf t := by
  cases i with
  | mv d x => rw [← Except.ok.inj h]; exact setReg_au _ _ _
  | add d x y s => rw [← Except.ok.inj h]; exact setReg_au _ _ _
  | ror =>
    unfold phaseScalar at h
    try dsimp only at h
    split at h
    · split at h
      · cases h
      · rw [← Except.ok.inj h]; exact rorR2R3_au _ _
    · rw [← Except.ok.inj h]; exact rorR0R1_au _ _
  | _ => first | (cases hq; done) | (cases h; rfl)

theorem nco_au {c : Ctx} {l : List Instr} {t u : St} {i : Instr} (hq : quietI i = true) (h : phaseNco c l t i = .ok u) :
    auOf u = auOf t := by
  cases i <;> first | (cases hq; done) | (cases h; rfl)

theorem dataPath_au {p : MProg} {pc : Nat} {l : List Instr} {s u : St} (hq : l.all quietI = true)
    (h : dataPath p pc l s = .ok u) : auOf u = auOf s := by
  unfold dataPath at h
  obtain ⟨a1, h1, h⟩ := bind_ok h
  obtain ⟨a2, h2, h⟩ := bind_ok h
  obtain ⟨a3, h3, h⟩ := bind_ok h
  obtain ⟨a4, h4, h⟩ := bind_ok h
  obtain ⟨a5, h5, h⟩ := bind_ok h
  obtain ⟨a6, h6, h⟩ := bind_ok h
  obtain ⟨a7, h7, h⟩ := bind_ok h
  have e1 := foldlM_au _ (fun _ _ _ hq h => mode_au hq h) l _ _ hq h1
  have e2 := foldlM_au _ (fun _ _ _ hq h => rd_au hq h) l _ _ hq h2
  have e3 := foldlM_au _ (fun _ _ _ hq h => phaseAU_au hq h) l _ _ hq h3
  have e4 := foldlM_au _ (fun _ _ _ hq h => vra_au hq h) l _ _ hq h4
  have e5 := foldlM_au _ (fun _ _ _ hq h => mem_au hq h) l _ _ hq h5
  have e6 := foldlM_au _ (fun _ _ _ hq h => scalar_au hq h) l _ _ hq h6
  have e7 := foldlM_au _ (fun _ _ _ hq h => nco_au hq h) l _ _ hq h7
  have e : auOf a7 = auOf s := by rw [e7, e6, e5, e4, e3, e2, e1]
  obtain ⟨_, -, h⟩ := bind_ok h
  repeat' split at h
  all_goals first | (cases h; exact e) | cases h

theorem landScalar_au (l : List Instr) (t : St) : auOf (landScalar l t) = auOf t := by
  unfold landScalar
  dsimp only
  generalize (t.sload.partition (·.1 == 0)) = q
  refine (foldl_au _ (fun t x => ?_) _ _).trans rfl
  generalize (if x.2.1 ≥ 100 then (⟨false, x.2.1 - 100⟩ : Reg) else ⟨true, x.2.1⟩) = r
  split
  · rfl
  · exact setReg_au _ _ _

theorem age_au (t : St) : auOf (age t) = auOf t := by
  unfold auOf age
  cases t.ops <;> rfl

/-- Every result of `x` has `c` for its `auOf`. -/
def HasAu (c : Option OpKind × Array PortMode × Array Vspa.Arith.Lane.Prec × Nat) (x : M St) : Prop := ∀ u, x = .ok u → auOf u = c

theorem HasAu.pure {c} {u : St} (h : auOf u = c) : HasAu c (pure u) := fun _ e => by rw [← Except.ok.inj e]; exact h
theorem HasAu.throw (c) (m : String) : HasAu c (throw m) := fun _ e => nomatch e
theorem HasAu.bind {α : Type} {c} {x : M α} {f : α → M St} (h : ∀ a, x = .ok a → HasAu c (f a)) : HasAu c (x >>= f) :=
  fun u e => by obtain ⟨a, ha, e⟩ := bind_ok e; exact h a ha u e
theorem HasAu.ite {c} {b : Prop} [Decidable b] {x y : M St} (h1 : HasAu c x) (h2 : HasAu c y) : HasAu c (if b then x else y) := by
  split
  · exact h1
  · exact h2

set_option maxHeartbeats 1000000 in
/-- **A bundle without AU ops leaves `auOf` alone.** -/
theorem step_au {p : MProg} {s : St} (hq : ∀ l, p.code[s.pc]? = some l → l.all quietI = true) :
    HasAu (auOf s) (step p s) := by
  unfold step
  dsimp only
  cases hl : p.code[s.pc]? with
  | none => exact HasAu.throw _ _
  | some l =>
    have hq := hq l hl
    dsimp only
    generalize l.any (fun | .fnop => true | _ => false) = nop
    generalize l.any (fun | .loopBegin => true | _ => false) = lb
    generalize l.any (fun | .rts => true | _ => false) = rt
    have hs (t : St) (h : auOf t = auOf s) (l' : List Instr) : auOf (landScalar l' t) = auOf s :=
      (landScalar_au l' t).trans h
    have h1 (t : St) (h : (Pure.pure (landNco (landData s)) : M St) = .ok t) := hs t (by rw [← Except.ok.inj h]; rfl)
    have h2 (t : St) (h : dataPath p s.pc l (landNco (landData s)) = .ok t) := hs t ((dataPath_au hq h).trans rfl)
    repeat' first
      | exact HasAu.throw _ _
      | exact HasAu.pure ((age_au _).trans (hd _))
      | (refine HasAu.bind fun t ht => ?_; have hd := h1 t ht)
      | (refine HasAu.bind fun t ht => ?_; have hd := h2 t ht)
      | refine HasAu.ite ?_ ?_
      | split

theorem runFuel_au {p : MProg} (hq : ∀ (i : Nat) (l : List Instr), p.code[i]? = some l → l.all quietI = true) :
    ∀ (n : Nat) (s t : St), runFuel p n s = .ok t → auOf t = auOf s
  | 0, _, _, h => by cases h
  | n + 1, s, t, h => by
    unfold runFuel at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · obtain ⟨u, h1, h⟩ := bind_ok h
      exact (runFuel_au hq n u t h).trans (step_au (hq _) u h1)

/-! ## `pf_bitrev_sx` -/

theorem bitrev_quiet : ∀ (i : Nat) (l : List Instr), bitrevCode[i]? = some l → l.all quietI = true := by
  have h : bitrevCode.toList.all (fun l => l.all quietI) = true := by decide
  intro i l hl
  exact List.all_eq_true.mp h l (by
    rw [← Array.getElem?_toList] at hl
    exact List.mem_of_getElem? hl)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- What the last five bundles leave of the control state and of the VRA. -/
theorem epilogue_rest (file : String) (bundles : Array Bundle) (t : St) :
    OkWith (fun t' => t'.halted = true ∧ t'.fault = none ∧ t'.loops = [] ∧ t'.jump = none ∧ t'.inflight = [] ∧
      t'.sload = [] ∧ t'.a = t.a ∧ t'.vra = t.vra ∧ t'.vraU = t.vraU ∧ t'.snaps.size = 3)
      (steps (bitrevProg file bundles) 5 (epiSt t)) := by
  have h : steps (bitrevProg file bundles) 5 (epiSt t) = steps (bitrevProg file bundles) 5 (epiSt t) := rfl
  conv at h => rhs; cbv
  exact ⟨_, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Ready before, ready after.** -/
theorem bitrev_keeps_ready (p : MProg)
    (hp : (p.code, p.labels, p.loopEnd) = (bitrevCode, bitrevLabels, bitrevLoopEnd))
    (s : St) (hs : Fresh s) (hau : AuReady s) (hpre : Pre (s.a[0]!) (s.a[1]!)) (u : St)
    (hu : run p "_pf_bitrev_sx" s = .ok u) : Fresh { u with halted := false } ∧ AuReady u := by
  rw [prog_eq p hp] at hu
  generalize p.file = file at hu
  generalize p.bundles = bundles at hu
  rw [run_eq _ _ _ 0 rfl] at hu
  have hK : auOf u = auOf s := (runFuel_au (p := bitrevProg file bundles) bitrev_quiet _ _ _ hu).trans rfl
  rw [proSt_eq s hs] at hu
  -- the run, as in `bitrev_contract`
  obtain ⟨t0, h0, I0⟩ := prologue file bundles s hpre
  obtain ⟨t31, h31, I31⟩ := iterate (p := bitrevProg file bundles) (I := Inv (s.a[0]!) (s.a[1]!) s.memWord s.memWordU (kept bitrevClobA 20 s.a) (kept [] 12 s.g))
    (L := 36) (N := 31) (fun i hi t hI => by
      have := iter_step file bundles _ _ _ _ _ _ hpre i (by omega) t hI
      rwa [if_pos hi] at this) 31 (Nat.le_refl _) t0 I0
  obtain ⟨t32, h32, I32⟩ := iter_step file bundles _ _ _ _ _ _ hpre 31 (by omega) t31 I31
  rw [if_neg (by decide)] at h32
  obtain ⟨t', h', hh, hf, hl, hj, hi, hsl, hea, hv, hvu, hsn⟩ := epilogue_rest file bundles t32
  rw [← epiSt_eq _ _ _ _ _ _ t32 I32] at h'
  have hall := steps_trans (steps_trans (steps_trans h0 h31) h32) h'
  rw [show (10000000 : Nat) = (8 + 31 * 36 + 35 + 5) + (10000000 - 1164 - 1 + 1) by rfl,
    runFuel_of_steps hall, runFuel_halted _ _ _ hh hf] at hu
  obtain rfl : t' = u := Except.ok.inj hu
  simp only [auOf, Prod.mk.injEq] at hK
  obtain ⟨k1, k2, k3, k4⟩ := hK
  refine ⟨⟨?_, k4.trans hs.g_size, hsn, rfl, hj, hl, hsl, hi, hf, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · show t'.a.size = 20; rw [hea]; exact I32.a_size
  · show t'.vra.size = 256; rw [hv]; exact I32.vra_size
  · show t'.vraU.size = 512; rw [hvu]; exact I32.vraU_size
  · cases ho : t'.ops with
    | nil => exact .inl rfl
    | cons o r =>
      rw [ho] at k1
      rcases hau.ops with e | ⟨o', r', e, hr⟩
      · rw [e] at k1; cases k1
      · rw [e] at k1; exact .inr ⟨o, r, rfl, (Option.some.inj k1).trans hr⟩
  · rw [k2]; exact hau.mode_size
  · rw [k2]; exact hau.sign1
  · rw [k2]; exact hau.sign2
  · rw [k3]; exact hau.sprec_size

end Vspa.Proofs
