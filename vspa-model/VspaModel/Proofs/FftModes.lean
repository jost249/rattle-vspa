/-
FFT kernels on the whole machine. `Full.step` stops when a switch of control register 15 is on and an op of the bundle is not among those it knows then (`Full.modeClash`). A kernel without
`set.creg 15` never gets there (`Machine/Modes.lean`). For one with it, `okModes` follows the register and the S-modes over the text, and `modes_checked` says that they are so in every run.
-/
import VspaModel.Proofs.OwnStores
import VspaModel.Proofs.LineStep
import VspaModel.Machine.Modes
import VspaModel.Machine.AddrBits

namespace Vspa.Machine.ModesKept
open Vspa.Machine.Modes (bind_ok)

theorem foldl_mode {β : Type} (f : St → β → St) (h : ∀ t x, (f t x).mode = t.mode) :
    ∀ (l : List β) (t : St), (l.foldl f t).mode = t.mode
  | [], _ => rfl
  | x :: l, t => (foldl_mode f h l _).trans (h t x)

theorem foldlM_mode {β : Type} (f : St → β → M St) (h : ∀ t x u, f t x = .ok u → u.mode = t.mode) :
    ∀ (l : List β) (t u : St), l.foldlM f t = .ok u → u.mode = t.mode
  | [], t, u, e => by cases e; rfl
  | x :: l, t, u, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨v, hx, e⟩ := bind_ok e
    exact (foldlM_mode f h l v u e).trans (h t x v hx)

/-- The result of a phase that is a fold over updates of other fields. -/
theorem ok_fold {β : Type} (f : St → β → St) (h : ∀ t x, (f t x).mode = t.mode) {l : List β} {t u : St}
    (e : (Except.ok (l.foldl f t) : M St) = .ok u) : u.mode = t.mode := by
  rw [← Except.ok.inj e]; exact foldl_mode f h l t

theorem setReg_mode (t : St) (r : Reg) (v : Word) : (t.setReg r v).mode = t.mode := by
  unfold St.setReg; split <;> rfl

theorem setMemLine_mode (t : St) (a : Nat) (w : Array Word) (u : Array Bool) : (t.setMemLine a w u).mode = t.mode := by
  unfold St.setMemLine; dsimp only; refine foldl_mode _ (fun _ _ => ?_) _ _; rfl

theorem commitLd_mode (t : St) (l : Landing) (m : LdMode) (r : Nat) : (commitLd t l m r).mode = t.mode := by
  unfold commitLd; dsimp only
  cases m
  case l2h_h2l | h2l_l2h => refine (foldl_mode _ (fun _ _ => ?_) _ _).trans (foldl_mode _ (fun _ _ => ?_) _ _) <;> rfl
  all_goals (refine foldl_mode _ (fun _ _ => ?_) _ _; rfl)

/-- Every result of `x` has `t`'s S-modes. -/
def Same (t : St) (x : M St) : Prop := ∀ u, x = .ok u → u.mode = t.mode

theorem Same.pure {t u : St} (h : u.mode = t.mode) : Same t (pure u) := fun _ e => by rw [← Except.ok.inj e]; exact h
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
    | (refine Same.pure (foldl_mode _ ?_ _ _); intro _ _; rfl)
    | refine Same.ite ?_ ?_
    | refine Same.bind fun _ => ?_
    | split
    | dsimp only

theorem doWrHl_same (t : St) (ops : List OpRes) (r k pc : Nat) : Same t (doWrHl t ops r k pc) := by
  unfold doWrHl
  repeat' first
    | (refine Same.pure (foldl_mode _ ?_ _ _); intro _ _; rfl)
    | split
    | dsimp only

theorem rd_mode {c : Ctx} {t u : St} {i : Instr} (h : phaseRd c t i = .ok u) : u.mode = t.mode := by
  unfold phaseRd at h
  split at h
  · dsimp only at h
    split at h
    · split at h <;> (cases h; rfl)
    · cases h
  · cases h; rfl

theorem au_mode {c : Ctx} {t u : St} {i : Instr} (h : phaseAU c t i = .ok u) : u.mode = t.mode := by
  unfold phaseAU at h
  split at h
  all_goals first | (cases h; rfl) | (split at h <;> first | (cases h; rfl) | cases h)

theorem wrFft_mode {s u : St} {ops : List OpRes} {line : Bool} {n r h pc : Nat} (e : doWrFft s ops line n r h pc = .ok u) : u.mode = s.mode := by
  unfold doWrFft at e
  split at e
  · dsimp only at e
    split at e
    · cases e
    split at e
    · cases e
    rw [← Except.ok.inj e]
    refine foldl_mode _ (fun t j => ?_) _ _
    split <;> rfl
  · cases e

theorem fillLine_mode (t : St) (r : Nat) (w : Word) : (fillLine t r w).mode = t.mode := by
  unfold fillLine; refine foldl_mode _ (fun _ _ => ?_) _ _; rfl

theorem unknown_mode (r : Nat) (l : List Nat) (t : St) :
    (l.foldl (fun t i => t.setVraWord r i 0#32 true) t).mode = t.mode := by
  refine foldl_mode _ ?_ _ _; intro _ _; rfl

theorem note_mode (t : St) (b : Bool) (m : String) (x : Nco) : ({ t.noteIf b m with nco := x } : St).mode = t.mode := rfl

theorem vra_mode {c : Ctx} {l : List Instr} {t u : St} {i : Instr} (h : phaseVra c l t i = .ok u) : u.mode = t.mode := by
  unfold phaseVra at h
  split at h
  · dsimp only at h
    split at h
    · next hx => rw [← Except.ok.inj h]; exact doWrHl_same _ _ _ _ _ _ hx
    · cases h
  · dsimp only at h
    split at h
    · next hx => rw [← Except.ok.inj h]; exact wrFft_mode hx
    · cases h
  · split at h
    · next hx => rw [← Except.ok.inj h]; exact doWr_same _ _ _ _ _ _ hx
    · cases h
  · split at h
    · split at h
      · cases h
      · rw [← Except.ok.inj h]; exact commitLd_mode _ _ _ _
    · dsimp only at h
      rw [← Except.ok.inj h]
      show (ite _ _ _ : St).mode = _
      split
      · exact (commitLd_mode _ _ _ _).trans (commitLd_mode _ _ _ _)
      · exact commitLd_mode _ _ _ _
  · split at h
    · cases h
    · replace h := Except.ok.inj h
      rw [← h]; exact (note_mode _ _ _ _).trans (unknown_mode _ _ _)
  · rw [← Except.ok.inj h]; exact fillLine_mode _ _ _
  · dsimp only at h
    split at h
    · cases h
    · cases h; rfl
  · split at h
    · cases h
    · cases h; rfl
  · cases h; rfl

theorem mem_mode {c : Ctx} {t u : St} {i : Instr} (h : phaseMem c t i = .ok u) : u.mode = t.mode := by
  unfold phaseMem at h
  split at h
  · rw [← Except.ok.inj h]; exact (setReg_mode _ _ _).trans (setMemLine_mode _ _ _ _)
  · obtain ⟨⟨t1, a⟩, h1, h⟩ := bind_ok h
    have e : t1.mode = t.mode := by
      split at h1
      · split at h1
        · cases h1; rfl
        · cases h1
      · cases h1; rfl
    rw [← Except.ok.inj h]; exact (setReg_mode _ _ _).trans e
  · rw [← Except.ok.inj h]; exact setReg_mode _ _ _
  · rw [← Except.ok.inj h]; exact setReg_mode _ _ _
  · cases h; rfl

theorem rorR0R1_mode (s t : St) : (rorR0R1 s t).mode = t.mode := by
  unfold rorR0R1; refine foldl_mode _ (fun _ _ => ?_) _ _; rfl

theorem rorR2R3_mode (s t : St) : (rorR2R3 s t).mode = t.mode := by
  unfold rorR2R3; refine foldl_mode _ (fun _ _ => ?_) _ _; rfl

theorem ipReadOp_mode (c : Ctx) (t : St) (d : Reg) (x m : Src) : (ipReadOp c t d x m).mode = t.mode := by
  unfold ipReadOp ipIndex
  dsimp only
  split
  · rfl
  · split
    · rfl
    · exact setReg_mode _ _ _

theorem scalar_mode {c : Ctx} {t u : St} {i : Instr} (h : phaseScalar c t i = .ok u) :
    u.mode = t.mode := by
  unfold phaseScalar at h
  split at h
  · rw [← Except.ok.inj h]; exact (setReg_mode _ _ _)
  · rw [← Except.ok.inj h]; exact (setReg_mode _ _ _)
  · rw [← Except.ok.inj h]; exact (setReg_mode _ _ _)
  · split at h
    · cases h
    · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · split at h
    · split at h
      · cases h
      · rw [← Except.ok.inj h]; exact (rorR2R3_mode _ _)
    · rw [← Except.ok.inj h]; exact (rorR0R1_mode _ _)
  · cases h; rfl
  · cases h; rfl
  · rw [← Except.ok.inj h]; exact (ipReadOp_mode _ _ _ _ _)
  · cases h; rfl
  · cases h; rfl

theorem nco_mode {c : Ctx} {l : List Instr} {t u : St} {i : Instr} (h : phaseNco c l t i = .ok u) : u.mode = t.mode := by
  unfold phaseNco at h
  split at h <;> cases h
  all_goals first | rfl | exact setReg_mode _ _ _

/-- After a bundle's data path the S-modes are those that its `set.Smode`s give. -/
theorem dataPath_mode {p : MProg} {pc : Nat} {l : List Instr} {s u : St} (h : dataPath p pc l s = .ok u) :
    ∃ t, l.foldlM (phaseMode ⟨p, pc, s, s⟩) s = .ok t ∧ u.mode = t.mode := by
  unfold dataPath at h
  obtain ⟨a1, h1, h⟩ := bind_ok h
  obtain ⟨a2, h2, h⟩ := bind_ok h
  obtain ⟨a3, h3, h⟩ := bind_ok h
  obtain ⟨a4, h4, h⟩ := bind_ok h
  obtain ⟨a5, h5, h⟩ := bind_ok h
  obtain ⟨a6, h6, h⟩ := bind_ok h
  obtain ⟨a7, h7, h⟩ := bind_ok h
  have e2 := foldlM_mode _ (fun _ _ _ h => rd_mode h) l _ _ h2
  have e3 := foldlM_mode _ (fun _ _ _ h => au_mode h) l _ _ h3
  have e4 := foldlM_mode _ (fun _ _ _ h => vra_mode h) l _ _ h4
  have e5 := foldlM_mode _ (fun _ _ _ h => mem_mode h) l _ _ h5
  have e6 := foldlM_mode _ (fun _ _ _ h => scalar_mode h) l _ _ h6
  have e7 := foldlM_mode _ (fun _ _ _ h => nco_mode h) l _ _ h7
  have e : a7.mode = a1.mode := by rw [e7, e6, e5, e4, e3, e2]
  refine ⟨a1, h1, ?_⟩
  obtain ⟨_, -, h⟩ := bind_ok h
  repeat' split at h
  all_goals first | (cases h; exact e) | cases h

theorem landScalar_mode (l : List Instr) (t : St) : (landScalar l t).mode = t.mode := by
  unfold landScalar
  dsimp only
  generalize (t.sload.partition (·.1 == 0)) = q
  refine (foldl_mode _ (fun t x => ?_) _ _).trans rfl
  generalize (if x.2.1 ≥ 100 then (⟨false, x.2.1 - 100⟩ : Reg) else ⟨true, x.2.1⟩) = r
  split
  · rfl
  · exact setReg_mode _ _ _

end Vspa.Machine.ModesKept

namespace Vspa.Machine.Walk
open Vspa.Proofs Vspa.Machine.Modes
open Vspa.Arith.Lane (SignMod)

/-! ## A bundle -/

/-- Every result of `x` satisfies `P`. -/
def Ev (P : St → Prop) (x : M St) : Prop := ∀ u, x = .ok u → P u

theorem Ev.pure {P : St → Prop} {u : St} (h : P u) : Ev P (pure u) := fun _ e => by rw [← Except.ok.inj e]; exact h
theorem Ev.throw (P : St → Prop) (m : String) : Ev P (throw m) := fun _ e => nomatch e
theorem Ev.bind {α : Type} {P : St → Prop} {x : M α} {f : α → M St} (h : ∀ a, x = .ok a → Ev P (f a)) : Ev P (x >>= f) :=
  fun u e => by obtain ⟨a, ha, e⟩ := bind_ok e; exact h a ha u e
theorem Ev.ite {P : St → Prop} {b : Prop} [Decidable b] {x y : M St} (h1 : Ev P x) (h2 : Ev P y) : Ev P (if b then x else y) := by
  split
  · exact h1
  · exact h2

/-- What the data path of a bundle leaves. -/
def AfterPath (p : MProg) (s : St) (v : St) : Prop := ∃ l t, p.code[s.pc]? = some l ∧
    (if isFnop l then t = landNco (landData s) else dataPath p s.pc l (landNco (landData s)) = .ok t) ∧ v.mode = t.mode ∧ v.creg = t.creg

set_option maxHeartbeats 1000000 in
/-- What a bundle leaves in the S-modes and in the control registers comes from its data path. -/
theorem step_path (p : MProg) (s : St) : Ev (AfterPath p s) (step p s) := by
  unfold step
  dsimp only
  cases hl : p.code[s.pc]? with
  | none => exact Ev.throw _ _
  | some l =>
    have h1 (hf : isFnop l = true) (t : St) (h : (Pure.pure (landNco (landData s)) : M St) = .ok t) (l' : List Instr) (v : St) (e1 : v.mode = (landScalar l' t).mode) (e2 : v.creg = (landScalar l' t).creg) :
        AfterPath p s v := ⟨l, t, hl, by rw [if_pos hf]; exact (Except.ok.inj h).symm, e1.trans (ModesKept.landScalar_mode l' t), e2.trans (landScalar_creg l' t)⟩
    have h2 (hf : isFnop l = false) (t : St) (h : dataPath p s.pc l (landNco (landData s)) = .ok t) (l' : List Instr) (v : St) (e1 : v.mode = (landScalar l' t).mode) (e2 : v.creg = (landScalar l' t).creg) :
        AfterPath p s v := ⟨l, t, hl, by rw [if_neg (by rw [hf]; decide)]; exact h, e1.trans (ModesKept.landScalar_mode l' t), e2.trans (landScalar_creg l' t)⟩
    unfold isFnop at h1 h2
    dsimp only
    generalize l.any (fun | .fnop => true | _ => false) = nop at h1 h2 ⊢
    generalize l.any (fun | .loopBegin => true | _ => false) = lb
    generalize l.any (fun | .rts => true | _ => false) = rt
    generalize AfterPath p s = P at h1 h2 ⊢
    cases nop with
    | true =>
      have h1 := h1 rfl
      clear h2
      repeat' first
        | exact Ev.throw _ _
        | exact Ev.pure (hd _ _ rfl rfl)
        | (refine Ev.bind fun t ht => ?_; have hd := h1 t ht)
        | refine Ev.bind fun _ _ => ?_
        | refine Ev.ite ?_ ?_
        | split
    | false =>
      have h2 := h2 rfl
      clear h1
      repeat' first
        | exact Ev.throw _ _
        | exact Ev.pure (hd _ _ rfl rfl)
        | (refine Ev.bind fun t ht => ?_; have hd := h2 t ht)
        | refine Ev.bind fun _ _ => ?_
        | refine Ev.ite ?_ ?_
        | split

/-- Control register 15 after a bundle. -/
def cregOf (c : Nat) : Instr → Nat
  | .setCreg 15 v => fftSet c v
  | _ => c
def cregAfter (c : Nat) (ins : List Instr) : Nat := ins.foldl cregOf c

theorem scalar_15 {c : Ctx} {t u : St} {i : Instr} (h : phaseScalar c t i = .ok u) : u.cregD 15 = cregOf (t.cregD 15) i := by
  unfold cregOf
  split
  · rename_i v
    unfold phaseScalar at h
    split at h
    · cases h
    cases h
    show (t.creg.insert 15 (fftSet (t.cregD 15) v)).getD 15 0 = _
    rw [Std.HashMap.getD_insert_self]
  · rename_i hn
    refine scalar_creg ?_ h
    cases i <;> first | rfl | skip
    rename_i n v
    show (!(n == 15)) = true
    rw [Bool.not_eq_true', beq_eq_false_iff_ne]
    intro e; subst e; exact hn v rfl

theorem dataPath_15 {p : MProg} {pc : Nat} {l : List Instr} {s u : St} (h : dataPath p pc l s = .ok u) : u.cregD 15 = cregAfter (s.cregD 15) l := by
  unfold dataPath at h
  obtain ⟨a1, h1, h⟩ := bind_ok h
  obtain ⟨a2, h2, h⟩ := bind_ok h
  obtain ⟨a3, h3, h⟩ := bind_ok h
  obtain ⟨a4, h4, h⟩ := bind_ok h
  obtain ⟨a5, h5, h⟩ := bind_ok h
  obtain ⟨a6, h6, h⟩ := bind_ok h
  obtain ⟨a7, h7, h⟩ := bind_ok h
  have e1 := foldlM_creg 15 _ (fun _ => true) (fun _ _ _ _ h => of_creg 15 (mode_creg h)) l _ _ (all_true l) h1
  have e2 := foldlM_creg 15 _ (fun _ => true) (fun _ _ _ _ h => of_creg 15 (rd_creg h)) l _ _ (all_true l) h2
  have e3 := foldlM_creg 15 _ (fun _ => true) (fun _ _ _ _ h => of_creg 15 (au_creg h)) l _ _ (all_true l) h3
  have e4 := foldlM_creg 15 _ (fun _ => true) (fun _ _ _ _ h => of_creg 15 (vra_creg h)) l _ _ (all_true l) h4
  have e5 := foldlM_creg 15 _ (fun _ => true) (fun _ _ _ _ h => of_creg 15 (mem_creg h)) l _ _ (all_true l) h5
  have e7 := foldlM_creg 15 _ (fun _ => true) (fun _ _ _ _ h => of_creg 15 (nco_creg h)) l _ _ (all_true l) h7
  have e6 : ∀ (c : Ctx) (l : List Instr) (t u : St), l.foldlM (phaseScalar c) t = .ok u → u.cregD 15 = cregAfter (t.cregD 15) l := by
    intro c l
    induction l with
    | nil => intro t u h; cases h; rfl
    | cons i l ih =>
      intro t u h
      rw [List.foldlM_cons] at h
      obtain ⟨v, h1, h⟩ := bind_ok h
      rw [ih v u h, scalar_15 h1]; rfl
  have e : a7.cregD 15 = cregAfter (s.cregD 15) l := by rw [e7, e6 _ _ _ _ h6, e5, e4, e3, e2, e1]
  obtain ⟨_, -, h⟩ := bind_ok h
  repeat' split at h
  all_goals first | (cases h; exact e) | cases h

/-! ## The S-modes -/

/-- What is known of the modes of the three ports. -/
abbrev Known := List (Option SMode)

def itemAfter (md : Known) (it : String) : Known := match parseSmodeItem it with
  | .ok (some (p, m), _) => md.set p (some m)
  | _ => md
def modesOf (md : Known) : Instr → Known
  | .setSmode its => its.foldl itemAfter md
  | _ => md
def modesAfter (md : Known) (ins : List Instr) : Known := ins.foldl modesOf md

def ModesOk (md : Known) (a : Array PortMode) : Prop := a.size = 3 ∧ md.length = 3 ∧ ∀ q m, q < 3 → md[q]?.getD none = some m → a[q]!.mode = m

theorem ModesOk.set {md : Known} {a : Array PortMode} (h : ModesOk md a) (p : Nat) (m : SMode) (sg : SignMod) : ModesOk (md.set p (some m)) (a.set! p { mode := m, sign := sg }) := by
  refine ⟨by simp [h.1], by simp [h.2.1], fun q m' hq hm => ?_⟩
  by_cases e : p = q
  · subst e
    rw [List.getElem?_set_self (by rw [h.2.1]; exact hq)] at hm
    cases hm
    rw [Vspa.Machine.Lines.set_get _ _ _ _ (by rw [h.1]; exact hq), if_pos rfl]
  · rw [List.getElem?_set_ne e] at hm
    rw [Array.set!_eq_setIfInBounds, getElem!_def, Array.getElem?_setIfInBounds_ne e, ← getElem!_def]
    exact h.2.2 q m' hq hm

theorem ModesOk.sign {md : Known} {a : Array PortMode} (h : ModesOk md a) (sg : SignMod) : ModesOk md (a.set! 0 { (a[0]!) with sign := sg }) := by
  refine ⟨by simp [h.1], h.2.1, fun q m hq hm => ?_⟩
  by_cases e : 0 = q
  · subst e
    rw [Vspa.Machine.Lines.set_get _ _ _ _ (by rw [h.1]; exact hq), if_pos rfl]
    exact h.2.2 0 m hq hm
  · rw [Array.set!_eq_setIfInBounds, getElem!_def, Array.getElem?_setIfInBounds_ne e, ← getElem!_def]
    exact h.2.2 q m hq hm

theorem smode_ok {s u : St} {its : List String} {md : Known} (h : ModesOk md s.mode) (hu : applySmode s its = .ok u) : ModesOk (its.foldl itemAfter md) u.mode := by
  rw [Vspa.Machine.Lines.applySmode_eq] at hu
  obtain ⟨x, hx, hu⟩ := bind_ok hu
  have items : ∀ (its : List String) (md : Known) (y x : Array PortMode × SignMod × Bool × Bool), ModesOk md y.1 → its.foldlM Vspa.Machine.Lines.smItem y = .ok x → ModesOk (its.foldl itemAfter md) x.1 := by
    intro its
    induction its with
    | nil => intro md y x h e; cases e; exact h
    | cons it its ih =>
      intro md y x h e
      rw [List.foldlM_cons] at e
      obtain ⟨z, hz, e⟩ := bind_ok e
      refine ih _ z x ?_ e
      unfold Vspa.Machine.Lines.smItem at hz
      obtain ⟨⟨pm, sg⟩, hp, hz⟩ := bind_ok hz
      unfold itemAfter
      rw [hp]
      dsimp only at hz ⊢
      cases pm with
      | none =>
        dsimp only at hz ⊢
        repeat' split at hz
        all_goals first | (cases hz; exact h) | cases hz
      | some pm =>
        dsimp only at hz ⊢
        repeat' split at hz
        all_goals first | (cases hz; exact h.set _ _ _) | cases hz
  have hk := items its md _ x h hx
  repeat' split at hu
  all_goals first | (cases hu; done) | skip
  all_goals (cases hu; first | exact hk.sign _ | exact hk)

theorem modes_after {c : Ctx} : ∀ (l : List Instr) {s u : St} {md : Known}, ModesOk md s.mode → l.foldlM (phaseMode c) s = .ok u → ModesOk (modesAfter md l) u.mode
  | [], s, u, md, h, e => by cases e; exact h
  | i :: l, s, u, md, h, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨v, hv, e⟩ := bind_ok e
    refine modes_after l (md := modesOf md i) ?_ e
    unfold modesOf
    unfold phaseMode at hv
    split at hv
    · cases hv; exact h
    · split at hv
      · rename_i hx; rw [← Except.ok.inj hv]; exact smode_ok h hx
      · cases hv
    · rename_i hn
      cases hv
      split
      · exact absurd rfl (hn _)
      · exact h

/-! ## The check -/

/-- What is known in front of a bundle: control register 15 and the S-modes. -/
structure Lab where
  creg : Nat
  modes : Known
  deriving DecidableEq, Repr, Inhabited

def Lab.after (a : Lab) (ins : List Instr) : Lab := if isFnop ins then a else ⟨cregAfter a.creg ins, modesAfter a.modes ins⟩

/-- `fftOps`, by what is known. -/
def Lab.ops (a : Lab) (ins : List Instr) : Bool :=
  !(ins.any (fun | .setSmode _ => true | _ => false) && ins.any (fun | .rd _ => true | _ => false)) &&
  ins.all fun
    | .rd p => a.creg % 2 != 1 || decide (p < 3) && (match a.modes[p]?.getD none with | some (.fft _) => p != 1 | some .hlinecplx => p == 1 | _ => false)
    | .rmad | .rmac | .cmac | .mads | .maf | .wr .straight | .wrFn => false
    | .wr .hlinecplx => a.creg / 4 % 2 != 1
    | .wr (.fft _) => a.creg % 2 == 1
    | _ => true

/-- The bundle is one at which the whole machine does not stop. -/
def Lab.fine (a : Lab) (ins : List Instr) : Bool := a.creg == 0 || a.ops ins || ins.all fun | .setCreg _ _ | .nop => true | _ => false

/-- The nodes that can be reached, with what is known there. -/
def label (p : MProg) (q : Plan) : Nat → List (Node × Lab) → List (Node × Lab) → List (Node × Lab)
  | 0, seen, _ => seen
  | _, seen, [] => seen
  | f + 1, seen, (n, a) :: todo =>
    if seen.any (fun x => x.1 == n && x.2 == a) then label p q f seen todo
    else label p q f ((n, a) :: seen) (((next p q n).getD []).map (·, a.after (p.code[n.pc]?.getD [])) ++ todo)

/-- `L` covers every way through the text that starts in it, the whole machine stops at none of its bundles, and the switches are off where the routine returns. -/
def labelled (p : MProg) (q : Plan) (L : List (Node × Lab)) : Bool :=
  L.all fun (n, a) =>
    let ins := p.code[n.pc]?.getD []
    ins.all (simple q.late) && ins.all (fun i => keepsI 4 i && keepsI 22 i) && a.fine ins && (n.jump != some 0 || (a.after ins).creg == 0) && match next p q n with
      | some l => l.all fun x => L.any fun y => y.1 == x && y.2 == a.after ins
      | none => false

def okModes (code : Array (List Instr)) (le : List (Nat × Nat)) (q : Plan) (pc : Nat) : Bool :=
  let p := Vspa.Proofs.bareProg code le
  let L := label p q 1000 [] [(start q pc, ⟨0, [none, none, none]⟩)]
  L.any (fun x => x.1 == start q pc && x.2 == ⟨0, [none, none, none]⟩) && labelled p q L

/-- With a switch of control register 15 on, only what the whole machine knows then; and both off at the return, with 4 and 22 still at 0. -/
structure FftModes (p : MProg) (s : St) : Prop where
  on_way : ∀ X, Bundles p s X → X.cregD 4 = 0 ∧ X.cregD 22 = 0 ∧
    (X.cregD 15 = 0 ∨ fftOps X (p.code[X.pc]?.getD []) = true ∨ ((p.code[X.pc]?.getD []).all fun | .setCreg _ _ | .nop => true | _ => false) = true)
  ends : ∀ (f : Nat) (r : St), runFuel p f s = .ok r → r.cregD 4 = 0 ∧ r.cregD 22 = 0 ∧ r.cregD 15 = 0

theorem Lab.ops_ok {a : Lab} {X : St} (h15 : X.cregD 15 = a.creg) (hm : ModesOk a.modes X.mode) {ins : List Instr} (h : a.ops ins = true) : fftOps X ins = true := by
  unfold Lab.ops at h
  unfold fftOps
  rw [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, List.all_eq_true.mpr fun i hi => ?_⟩
  have := List.all_eq_true.mp h.2 i hi
  cases i <;> first | exact this | skip
  case wr md =>
    cases md with
    | straight => exact this
    | hlinecplx => dsimp only at this ⊢; unfold St.fftLine; rw [h15]; simpa using this
    | fft n => dsimp only at this ⊢; unfold St.fftOn; rw [h15]; exact this
  rename_i q
  dsimp only at this ⊢
  rw [Bool.or_eq_true] at this ⊢
  rcases this with h | h
  · refine .inl ?_
    unfold St.fftOn; rw [h15]; simpa using h
  · rw [Bool.and_eq_true] at h
    refine .inr ?_
    cases hk : a.modes[q]?.getD none with
    | none => rw [hk] at h; cases h.2
    | some m =>
      rw [hk] at h
      rw [hm.2.2 q m (by simpa using h.1) hk]
      cases m <;> first | exact h.2 | cases h.2

/-- **What the check gives**, for every call with the control registers at 0. -/
theorem modes_checked {p : MProg} {code : Array (List Instr)} {le : List (Nat × Nat)} {q : Plan} {pc : Nat} {s : St} (h : Entered p code le pc s) (hk : okModes code le q pc = true)
    (h0 : 0 < q.m s) (hmo : s.mode.size = 3) (h4 : s.cregD 4 = 0) (h22 : s.cregD 22 = 0) (h15 : s.cregD 15 = 0) : FftModes p s := by
  unfold okModes at hk
  dsimp only at hk
  generalize label (bareProg code le) q 1000 [] [(start q pc, ⟨0, [none, none, none]⟩)] = L at hk
  rw [Bool.and_eq_true] at hk
  obtain ⟨hs, hc⟩ := hk
  have hc : labelled p q L = true := by
    have : labelled p q L = labelled (bareProg p.code p.loopEnd) q L := rfl
    rw [this, h.code, h.loopEnd]; exact hc
  let I : St → Prop := fun X => (∃ x ∈ L, (∃ d, Holds (slim s) (q.m s) x.1 d (slim X)) ∧ X.cregD 15 = x.2.creg ∧ ModesOk x.2.modes X.mode) ∧ Late q.late X ∧ X.cregD 4 = 0 ∧ X.cregD 22 = 0
  have start_ : I s := by
    obtain ⟨x, hx, e⟩ := List.any_eq_true.mp hs
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at e
    refine ⟨⟨x, hx, ⟨0, ?_⟩, by rw [e.2, h15], by rw [e.2]; exact ⟨hmo, rfl, fun q m hq hm => by
      match q, hq with
      | 0, _ | 1, _ | 2, _ => cases hm⟩⟩, (fun x hx => by rw [h.sload] at hx; cases hx), h4, h22⟩
    rw [e.1]
    refine ⟨h.a_size, h.g_size, h.halted, h.pc, h.jump, (fun N h => nomatch h), ⟨rfl, h.loops⟩, (fun h => nomatch h), ?_⟩
    intro r l h
    have : l = ⟨some r, 0, 0, 0⟩ := by
      revert h
      show getR (q.regs.map fun r => (r, _)) r = some l → _
      generalize q.regs = rs
      induction rs with
      | nil => intro h; cases h
      | cons k rs ih =>
        intro h
        rw [List.map_cons, getR_cons] at h
        by_cases e : r = k
        · rw [if_pos e] at h; cases h; rw [e]
        · rw [if_neg e] at h; exact ih h
    subst this
    unfold Lin.val
    dsimp only
    rw [Int.zero_mul, Int.zero_mul]
    exact (BitVec.add_zero _).symm
  have go : ∀ X, I X → (X.cregD 4 = 0 ∧ X.cregD 22 = 0 ∧
      (X.cregD 15 = 0 ∨ fftOps X (p.code[X.pc]?.getD []) = true ∨ ((p.code[X.pc]?.getD []).all fun | .setCreg _ _ | .nop => true | _ => false) = true)) ∧
      ∀ Y, step p X = .ok Y → (Y.halted = true ∧ Y.cregD 4 = 0 ∧ Y.cregD 22 = 0 ∧ Y.cregD 15 = 0) ∨ (Y.halted = false ∧ I Y) := by
    intro X ⟨⟨⟨n, a⟩, hx, ⟨d, hh⟩, k15, km⟩, hl, k4, k22⟩
    have hpc : X.pc = n.pc := hh.pc
    have hcn := List.all_eq_true.mp hc _ hx
    dsimp only at hcn k15 km hh
    simp only [Bool.and_eq_true] at hcn
    obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hcn
    refine ⟨⟨k4, k22, ?_⟩, fun Y hY => ?_⟩
    · rw [hpc]
      unfold Lab.fine at c3
      rw [Bool.or_eq_true, Bool.or_eq_true] at c3
      rcases c3 with (c3 | c3) | c3
      · exact .inl (by rw [k15]; simpa using c3)
      · exact .inr (.inl (Lab.ops_ok k15 km c3))
      · exact .inr (.inr c3)
    · obtain ⟨⟨ws, hws, a1⟩, a2, -⟩ := step_late p X Y (by rw [hpc]; exact c1) hl hY
      -- the register and the modes
      obtain ⟨l, t, l1, l2, l3, l4⟩ := step_path p X Y hY
      have el : p.code[n.pc]?.getD [] = l := by rw [← hpc, l1]; rfl
      rw [el] at c1 c2 c3 c4 c5
      have kY : Y.cregD 15 = (a.after l).creg ∧ ModesOk (a.after l).modes Y.mode := by
        unfold Lab.after
        rw [l3, show Y.cregD 15 = t.cregD 15 from of_creg 15 l4]
        cases hf : isFnop l with
        | true =>
          rw [hf] at l2
          simp only [if_true] at l2 ⊢
          subst l2; exact ⟨k15, km⟩
        | false =>
          rw [hf] at l2
          simp only [Bool.false_eq_true, if_false] at l2 ⊢
          refine ⟨(dataPath_15 l2).trans (congrArg (cregAfter · l) k15), ?_⟩
          obtain ⟨u, u1, u2⟩ := ModesKept.dataPath_mode l2
          rw [u2]
          exact modes_after l (s := landNco (landData X)) km u1
      have keep : ∀ n, l.all (keepsI n) = true → Y.cregD n = X.cregD n := fun n hn => step_creg (fun l' hl' => by rw [l1] at hl'; cases hl'; exact hn) Y hY
      have c2' := List.all_eq_true.mp c2
      have y4 := (keep 4 (List.all_eq_true.mpr fun i hi => ((Bool.and_eq_true _ _).mp (c2' i hi)).1)).trans k4
      have y22 := (keep 22 (List.all_eq_true.mpr fun i hi => ((Bool.and_eq_true _ _).mp (c2' i hi)).2)).trans k22
      cases hnx : next p q n with
      | none => rw [hnx] at c5; cases c5
      | some l' =>
        rw [hnx] at c5
        rcases step_goes (E := slim s) p q (fun r hr => by unfold Plan.m; rw [hr]; rfl) h0 hh l' hnx ws hws with ⟨g1, g2⟩ | ⟨n', hn', d', _, h'⟩
        · refine .inl ⟨(congrArg St.halted a1).trans g2, y4, y22, ?_⟩
          rw [g1] at c4
          rw [kY.1]; simpa using c4
        · have hY' : Holds (slim s) (q.m s) n' d' (slim Y) := a1 ▸ h'
          refine .inr ⟨hY'.halted, ⟨?_, a2, y4, y22⟩⟩
          obtain ⟨y, hy, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp c5 n' hn')
          rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at e
          exact ⟨y, hy, ⟨d', by rw [e.1]; exact hY'⟩, by rw [e.2]; exact kY.1, by rw [e.2]; exact kY.2⟩
  refine ⟨fun X hX => ?_, ?_⟩
  · suffices I X from (go X this).1
    induction hX with
    | refl => exact start_
    | tail _ e hu ih =>
      rcases (go _ ih).2 _ e with ⟨g, _⟩ | ⟨_, g⟩
      · rw [hu] at g; cases g
      · exact g
  · suffices ∀ (f : Nat) (X r : St), (X.halted = true ∧ X.cregD 4 = 0 ∧ X.cregD 22 = 0 ∧ X.cregD 15 = 0) ∨ I X → runFuel p f X = .ok r → r.cregD 4 = 0 ∧ r.cregD 22 = 0 ∧ r.cregD 15 = 0 from fun f r hr => this f s r (.inr start_) hr
    intro f
    induction f with
    | zero => intro X r _ hr; cases hr
    | succ f ih =>
      intro X r hX hr
      unfold runFuel at hr
      split at hr
      · rename_i hhal
        split at hr
        · cases hr
          rcases hX with ⟨_, g⟩ | ⟨⟨x, _, ⟨d, hh⟩, _⟩, _⟩
          · exact g
          · have : X.halted = false := hh.halted
            rw [this] at hhal; cases hhal
        · cases hr
      · rename_i hhal
        obtain ⟨Y, hY, hr⟩ := bind_ok hr
        rcases hX with ⟨g, _⟩ | g
        · exact absurd g hhal
        · refine ih Y r ?_ hr
          rcases (go X g).2 Y hY with g | ⟨_, g⟩
          · exact .inl g
          · exact .inr g

end Vspa.Machine.Walk
