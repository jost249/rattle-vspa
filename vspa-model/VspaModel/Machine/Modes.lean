/-
Control registers 4, 22 and 15 across a kernel. `Full.step` stops when one of them is not 0 (`Full.modeClash`; for 15 it
knows some ops), so the proofs need that a kernel leaves them alone: `Machine.step` writes a control register only in a bundle
with a `set.creg` for it.
-/
import VspaModel.Machine.Run

namespace Vspa.Machine.Modes

/-- `i` does not write control register `n`. -/
def keepsI (n : Nat) : Instr → Bool
  | .setCreg k _ => !(k == n)
  | _ => true

/-- The text writes none of the control registers 4, 22 and 15. -/
def keeps (code : Array (List Instr)) : Bool := code.toList.all fun ins => ins.all fun i => keepsI 4 i && keepsI 22 i && keepsI 15 i

theorem foldl_creg {β : Type} (f : St → β → St) (h : ∀ t x, (f t x).creg = t.creg) :
    ∀ (l : List β) (t : St), (l.foldl f t).creg = t.creg
  | [], _ => rfl
  | x :: l, t => (foldl_creg f h l _).trans (h t x)

theorem foldlM_creg {β : Type} (n : Nat) (f : St → β → M St) (P : β → Bool)
    (h : ∀ t x u, P x = true → f t x = .ok u → u.cregD n = t.cregD n) :
    ∀ (l : List β) (t u : St), l.all P = true → l.foldlM f t = .ok u → u.cregD n = t.cregD n
  | [], t, u, _, e => by cases e; rfl
  | x :: l, t, u, hp, e => by
    rw [List.all_cons, Bool.and_eq_true] at hp
    rw [List.foldlM_cons] at e
    cases hx : f t x with
    | error => rw [hx] at e; cases e
    | ok v =>
      rw [hx] at e
      exact (foldlM_creg n f P h l v u hp.2 e).trans (h t x v hp.1 hx)

/-- The result of a phase that is a fold over updates of other fields. -/
theorem ok_fold {β : Type} (f : St → β → St) (h : ∀ t x, (f t x).creg = t.creg) {l : List β} {t u : St}
    (e : (Except.ok (l.foldl f t) : M St) = .ok u) : u.creg = t.creg := by
  rw [← Except.ok.inj e]; exact foldl_creg f h l t

theorem setReg_creg (t : St) (r : Reg) (v : Word) : (t.setReg r v).creg = t.creg := by
  unfold St.setReg; split <;> rfl

theorem setMemLine_creg (t : St) (a : Nat) (w : Array Word) (u : Array Bool) : (t.setMemLine a w u).creg = t.creg := by
  unfold St.setMemLine; dsimp only; refine foldl_creg _ (fun _ _ => ?_) _ _; rfl

theorem commitLd_creg (t : St) (l : Landing) (m : LdMode) (r : Nat) : (commitLd t l m r).creg = t.creg := by
  unfold commitLd; dsimp only
  cases m
  case l2h_h2l | h2l_l2h => refine (foldl_creg _ (fun _ _ => ?_) _ _).trans (foldl_creg _ (fun _ _ => ?_) _ _) <;> rfl
  all_goals (refine foldl_creg _ (fun _ _ => ?_) _ _; rfl)

/-- What holds of every result of `f` holds of the result of `x >>= f`. -/
theorem bind_ok {α β : Type} {x : M α} {f : α → M β} {u : β} (h : (x >>= f) = .ok u) : ∃ a, x = .ok a ∧ f a = .ok u := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem of_creg {t u : St} (n : Nat) (h : u.creg = t.creg) : u.cregD n = t.cregD n := by
  unfold St.cregD; rw [h]

/-- Every result of `x` has `t`'s control registers. -/
def Same (t : St) (x : M St) : Prop := ∀ u, x = .ok u → u.creg = t.creg

theorem Same.pure {t u : St} (h : u.creg = t.creg) : Same t (pure u) := fun _ e => by rw [← Except.ok.inj e]; exact h
theorem Same.throw (t : St) (m : String) : Same t (throw m) := fun _ e => nomatch e
theorem Same.bind {α : Type} {t : St} {x : M α} {f : α → M St} (h : ∀ a, Same t (f a)) : Same t (x >>= f) := fun u e => by
  obtain ⟨a, -, e⟩ := bind_ok e; exact h a u e
theorem Same.ite {t : St} {c : Prop} [Decidable c] {x y : M St} (h1 : Same t x) (h2 : Same t y) : Same t (if c then x else y) := by
  split
  · exact h1
  · exact h2

theorem doWr_same (t : St) (ops : List OpRes) (m : WrMode) (r pc : Nat) : Same t (doWr t ops m r pc) := by
  unfold doWr
  repeat' first
    | exact Same.throw _ _
    | (refine Same.pure (foldl_creg _ ?_ _ _); intro _ _; rfl)
    | refine Same.ite ?_ ?_
    | refine Same.bind fun _ => ?_
    | split
    | dsimp only

theorem doWrHl_same (t : St) (ops : List OpRes) (r k pc : Nat) : Same t (doWrHl t ops r k pc) := by
  unfold doWrHl
  repeat' first
    | (refine Same.pure (foldl_creg _ ?_ _ _); intro _ _; rfl)
    | split
    | dsimp only

theorem applySmode_creg {t u : St} {its : List String} (h : applySmode t its = .ok u) : u.creg = t.creg := by
  unfold applySmode at h
  dsimp only at h
  obtain ⟨a, -, h⟩ := bind_ok h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

theorem mode_creg {c : Ctx} {t u : St} {i : Instr} (h : phaseMode c t i = .ok u) : u.creg = t.creg := by
  unfold phaseMode at h
  split at h
  · cases h; rfl
  · split at h
    · next hx => rw [← Except.ok.inj h]; exact applySmode_creg hx
    · cases h
  · cases h; rfl

theorem rd_creg {c : Ctx} {t u : St} {i : Instr} (h : phaseRd c t i = .ok u) : u.creg = t.creg := by
  unfold phaseRd at h
  split at h
  · dsimp only at h
    split at h
    · split at h <;> (cases h; rfl)
    · cases h
  · cases h; rfl

theorem au_creg {c : Ctx} {t u : St} {i : Instr} (h : phaseAU c t i = .ok u) : u.creg = t.creg := by
  unfold phaseAU at h
  split at h
  all_goals first | (cases h; rfl) | (split at h <;> first | (cases h; rfl) | cases h)

theorem wrFft_creg {s u : St} {ops : List OpRes} {line : Bool} {n r h pc : Nat} (e : doWrFft s ops line n r h pc = .ok u) : u.creg = s.creg := by
  unfold doWrFft at e
  split at e
  · dsimp only at e
    split at e
    · cases e
    split at e
    · cases e
    rw [← Except.ok.inj e]
    refine foldl_creg _ (fun t j => ?_) _ _
    split <;> rfl
  · cases e

theorem fillLine_creg (t : St) (r : Nat) (w : Word) : (fillLine t r w).creg = t.creg := by
  unfold fillLine; refine foldl_creg _ (fun _ _ => ?_) _ _; rfl

theorem unknown_creg (r : Nat) (l : List Nat) (t : St) :
    (l.foldl (fun t i => t.setVraWord r i 0#32 true) t).creg = t.creg := by
  refine foldl_creg _ ?_ _ _; intro _ _; rfl

theorem note_creg (t : St) (b : Bool) (m : String) (x : Nco) : ({ t.noteIf b m with nco := x } : St).creg = t.creg := rfl

theorem vra_creg {c : Ctx} {l : List Instr} {t u : St} {i : Instr} (h : phaseVra c l t i = .ok u) : u.creg = t.creg := by
  unfold phaseVra at h
  split at h
  · dsimp only at h
    split at h
    · next hx => rw [← Except.ok.inj h]; exact doWrHl_same _ _ _ _ _ _ hx
    · cases h
  · dsimp only at h
    split at h
    · next hx => rw [← Except.ok.inj h]; exact wrFft_creg hx
    · cases h
  · split at h
    · next hx => rw [← Except.ok.inj h]; exact doWr_same _ _ _ _ _ _ hx
    · cases h
  · split at h
    · split at h
      · cases h
      · rw [← Except.ok.inj h]; exact commitLd_creg _ _ _ _
    · dsimp only at h
      rw [← Except.ok.inj h]
      show (ite _ _ _ : St).creg = _
      split
      · exact (commitLd_creg _ _ _ _).trans (commitLd_creg _ _ _ _)
      · exact commitLd_creg _ _ _ _
  · split at h
    · cases h
    · replace h := Except.ok.inj h
      rw [← h]; exact (note_creg _ _ _ _).trans (unknown_creg _ _ _)
  · rw [← Except.ok.inj h]; exact fillLine_creg _ _ _
  · dsimp only at h
    split at h
    · cases h
    · cases h; rfl
  · split at h
    · cases h
    · cases h; rfl
  · cases h; rfl

theorem mem_creg {c : Ctx} {t u : St} {i : Instr} (h : phaseMem c t i = .ok u) : u.creg = t.creg := by
  unfold phaseMem at h
  split at h
  · rw [← Except.ok.inj h]; exact (setReg_creg _ _ _).trans (setMemLine_creg _ _ _ _)
  · obtain ⟨⟨t1, a⟩, h1, h⟩ := bind_ok h
    have e : t1.creg = t.creg := by
      split at h1
      · split at h1
        · cases h1; rfl
        · cases h1
      · cases h1; rfl
    rw [← Except.ok.inj h]; exact (setReg_creg _ _ _).trans e
  · rw [← Except.ok.inj h]; exact setReg_creg _ _ _
  · rw [← Except.ok.inj h]; exact setReg_creg _ _ _
  · cases h; rfl

theorem rorR0R1_creg (s t : St) : (rorR0R1 s t).creg = t.creg := by
  unfold rorR0R1; refine foldl_creg _ (fun _ _ => ?_) _ _; rfl

theorem rorR2R3_creg (s t : St) : (rorR2R3 s t).creg = t.creg := by
  unfold rorR2R3; refine foldl_creg _ (fun _ _ => ?_) _ _; rfl

theorem ipReadOp_creg (c : Ctx) (t : St) (d : Reg) (x m : Src) : (ipReadOp c t d x m).creg = t.creg := by
  unfold ipReadOp ipIndex
  dsimp only
  split
  · rfl
  · split
    · rfl
    · exact setReg_creg _ _ _

theorem scalar_creg {n : Nat} {c : Ctx} {t u : St} {i : Instr} (hk : keepsI n i = true) (h : phaseScalar c t i = .ok u) :
    u.cregD n = t.cregD n := by
  unfold phaseScalar at h
  split at h
  · rw [← Except.ok.inj h]; exact of_creg n (setReg_creg _ _ _)
  · rw [← Except.ok.inj h]; exact of_creg n (setReg_creg _ _ _)
  · rw [← Except.ok.inj h]; exact of_creg n (setReg_creg _ _ _)
  · next k v =>
    split at h
    · cases h
    cases h
    have hk : (k == n) = false := by simpa [keepsI] using hk
    show (t.creg.insert k _).getD n 0 = t.creg.getD n 0
    rw [Std.HashMap.getD_insert, hk]; rfl
  · cases h; rfl
  · cases h; rfl
  · split at h
    · split at h
      · cases h
      · rw [← Except.ok.inj h]; exact of_creg n (rorR2R3_creg _ _)
    · rw [← Except.ok.inj h]; exact of_creg n (rorR0R1_creg _ _)
  · cases h; rfl
  · cases h; rfl
  · rw [← Except.ok.inj h]; exact of_creg n (ipReadOp_creg _ _ _ _ _)
  · cases h; rfl
  · cases h; rfl

theorem nco_creg {c : Ctx} {l : List Instr} {t u : St} {i : Instr} (h : phaseNco c l t i = .ok u) : u.creg = t.creg := by
  unfold phaseNco at h
  split at h <;> cases h
  all_goals first | rfl | exact setReg_creg _ _ _

theorem all_true {β : Type} (l : List β) : l.all (fun _ => true) = true := by simp

theorem dataPath_creg {n : Nat} {p : MProg} {pc : Nat} {l : List Instr} {s u : St} (hk : l.all (keepsI n) = true)
    (h : dataPath p pc l s = .ok u) : u.cregD n = s.cregD n := by
  unfold dataPath at h
  obtain ⟨a1, h1, h⟩ := bind_ok h
  obtain ⟨a2, h2, h⟩ := bind_ok h
  obtain ⟨a3, h3, h⟩ := bind_ok h
  obtain ⟨a4, h4, h⟩ := bind_ok h
  obtain ⟨a5, h5, h⟩ := bind_ok h
  obtain ⟨a6, h6, h⟩ := bind_ok h
  obtain ⟨a7, h7, h⟩ := bind_ok h
  have e1 := foldlM_creg n _ (fun _ => true) (fun _ _ _ _ h => of_creg n (mode_creg h)) l _ _ (all_true l) h1
  have e2 := foldlM_creg n _ (fun _ => true) (fun _ _ _ _ h => of_creg n (rd_creg h)) l _ _ (all_true l) h2
  have e3 := foldlM_creg n _ (fun _ => true) (fun _ _ _ _ h => of_creg n (au_creg h)) l _ _ (all_true l) h3
  have e4 := foldlM_creg n _ (fun _ => true) (fun _ _ _ _ h => of_creg n (vra_creg h)) l _ _ (all_true l) h4
  have e5 := foldlM_creg n _ (fun _ => true) (fun _ _ _ _ h => of_creg n (mem_creg h)) l _ _ (all_true l) h5
  have e6 := foldlM_creg n _ (keepsI n) (fun _ _ _ hk h => scalar_creg hk h) l _ _ hk h6
  have e7 := foldlM_creg n _ (fun _ => true) (fun _ _ _ _ h => of_creg n (nco_creg h)) l _ _ (all_true l) h7
  have e : a7.cregD n = s.cregD n := by rw [e7, e6, e5, e4, e3, e2, e1]
  obtain ⟨_, -, h⟩ := bind_ok h
  repeat' split at h
  all_goals first | (cases h; exact e) | cases h

theorem landScalar_creg (l : List Instr) (t : St) : (landScalar l t).creg = t.creg := by
  unfold landScalar
  dsimp only
  generalize (t.sload.partition (·.1 == 0)) = q
  refine (foldl_creg _ (fun t x => ?_) _ _).trans rfl
  generalize (if x.2.1 ≥ 100 then (⟨false, x.2.1 - 100⟩ : Reg) else ⟨true, x.2.1⟩) = r
  split
  · rfl
  · exact setReg_creg _ _ _

/-- Every result of `x` has `c` in control register `n`. -/
def Has (n c : Nat) (x : M St) : Prop := ∀ u, x = .ok u → u.cregD n = c

theorem Has.pure {n c : Nat} {u : St} (h : u.cregD n = c) : Has n c (pure u) := fun _ e => by rw [← Except.ok.inj e]; exact h
theorem Has.throw (n c : Nat) (m : String) : Has n c (throw m) := fun _ e => nomatch e
theorem Has.bind {α : Type} {n c : Nat} {x : M α} {f : α → M St} (h : ∀ a, x = .ok a → Has n c (f a)) : Has n c (x >>= f) :=
  fun u e => by obtain ⟨a, ha, e⟩ := bind_ok e; exact h a ha u e
theorem Has.ite {n c : Nat} {b : Prop} [Decidable b] {x y : M St} (h1 : Has n c x) (h2 : Has n c y) : Has n c (if b then x else y) := by
  split
  · exact h1
  · exact h2

set_option maxHeartbeats 1000000 in
/-- **A bundle without a `set.creg n` leaves control register `n` alone.** -/
theorem step_creg {n : Nat} {p : MProg} {s : St} (hk : ∀ l, p.code[s.pc]? = some l → l.all (keepsI n) = true) :
    Has n (s.cregD n) (step p s) := by
  unfold step
  dsimp only
  cases hl : p.code[s.pc]? with
  | none => exact Has.throw _ _ _
  | some l =>
    have hk := hk l hl
    dsimp only
    generalize l.any (fun | .fnop => true | _ => false) = nop
    generalize l.any (fun | .loopBegin => true | _ => false) = lb
    generalize l.any (fun | .rts => true | _ => false) = rt
    have hs (t : St) (h : t.cregD n = s.cregD n) (l' : List Instr) : (landScalar l' t).cregD n = s.cregD n :=
      (of_creg n (landScalar_creg l' t)).trans h
    have h1 (t : St) (h : (Pure.pure (landNco (landData s)) : M St) = .ok t) := hs t (by rw [← Except.ok.inj h]; rfl)
    have h2 (t : St) (h : dataPath p s.pc l (landNco (landData s)) = .ok t) := hs t ((dataPath_creg hk h).trans rfl)
    repeat' first
      | exact Has.throw _ _ _
      | exact Has.pure (hd _)
      | (refine Has.bind fun t ht => ?_; have hd := h1 t ht)
      | (refine Has.bind fun t ht => ?_; have hd := h2 t ht)
      | refine Has.ite ?_ ?_
      | split

end Vspa.Machine.Modes
