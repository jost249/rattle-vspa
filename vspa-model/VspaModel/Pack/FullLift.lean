/-
A call within a larger run (docs/PROOFS.md, "The kernels in the run"). `full_runL` speaks of a program that C calls: its run ends when the
return stack is empty. `Through.lift`: the same run with a caller that is part of the program goes on behind the call.
-/
import VspaModel.Pack.FullPanic

namespace Vspa.Pack.FullRun
open Vspa.Backend Vspa.Backend.FullStep
open Vspa.Machine.Full (SOp Tgt exec control goto ageFlags)
open Vspa.Machine (Instr)

/-! ## `Full.step` in its parts -/

/-- The state before the scalar ops of the bundle, `m` being the kernel machine's after it. -/
def mid (F : FSt) (m : MSt) : FSt := { ageFlags F with m := m, gPrev := F.m.g, odd := (F.odd.map (· + 1)).filter (· < 3) }

/-- None of the machine's rules stops the bundle. -/
def runs (F : FSt) (ins : List Instr) (xs : List SOp) : Bool :=
  !Vspa.Machine.Full.jumpClash F ins xs && !Vspa.Machine.Full.h2lClash F ins && !Vspa.Machine.Full.halfAu ins xs && !Vspa.Machine.Full.modeClash F ins xs

theorem step_of {P : Vspa.Machine.Full.Prog} {F t F' : FSt} {sg : Vspa.Machine.Full.Seg} {m : MSt} (hs : P.segs[F.seg]? = some sg)
    (hr : runs F (sg.p.code[F.m.pc]?.getD []) (sg.ext[F.m.pc]?.getD []) = true) (hm : Vspa.Machine.step sg.p F.m = .ok m)
    (hx : (sg.ext[F.m.pc]?.getD []).foldlM (exec P F) (mid F m) = .ok t) (hc : control F t = .ok F') :
    Vspa.Machine.Full.step P F = .ok F' := by
  simp only [runs, Bool.and_eq_true, Bool.not_eq_true'] at hr
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hr
  unfold Vspa.Machine.Full.step
  simp only [hs, h1, h2, h3, h4, hm, Bool.false_eq_true, if_false]
  show ((sg.ext[F.m.pc]?.getD []).foldlM (exec P F) (mid F m) >>= control F) = _
  rw [hx]; exact hc

theorem step_split {P : Vspa.Machine.Full.Prog} {F F' : FSt} (h : Vspa.Machine.Full.step P F = .ok F') :
    ∃ sg m t, P.segs[F.seg]? = some sg ∧ runs F (sg.p.code[F.m.pc]?.getD []) (sg.ext[F.m.pc]?.getD []) = true ∧
      Vspa.Machine.step sg.p F.m = .ok m ∧ (sg.ext[F.m.pc]?.getD []).foldlM (exec P F) (mid F m) = .ok t ∧ control F t = .ok F' := by
  unfold Vspa.Machine.Full.step at h
  cases hs : P.segs[F.seg]? with
  | none => rw [hs] at h; cases h
  | some sg =>
    simp only [hs] at h
    cases h1 : Vspa.Machine.Full.jumpClash F (sg.p.code[F.m.pc]?.getD []) (sg.ext[F.m.pc]?.getD []) with
    | true => simp only [h1, if_true] at h; cases h
    | false =>
    cases h2 : Vspa.Machine.Full.h2lClash F (sg.p.code[F.m.pc]?.getD []) with
    | true => simp only [h1, h2, Bool.false_eq_true, if_false, if_true] at h; cases h
    | false =>
    cases h3 : Vspa.Machine.Full.halfAu (sg.p.code[F.m.pc]?.getD []) (sg.ext[F.m.pc]?.getD []) with
    | true => simp only [h1, h2, h3, Bool.false_eq_true, if_false, if_true] at h; cases h
    | false =>
    cases h4 : Vspa.Machine.Full.modeClash F (sg.p.code[F.m.pc]?.getD []) (sg.ext[F.m.pc]?.getD []) with
    | true => simp only [h1, h2, h3, h4, Bool.false_eq_true, if_false, if_true] at h; cases h
    | false =>
    simp only [h1, h2, h3, h4, Bool.false_eq_true, if_false] at h
    cases h5 : Vspa.Machine.step sg.p F.m with
    | error => rw [h5] at h; cases h
    | ok m =>
      rw [h5] at h
      have h : ((sg.ext[F.m.pc]?.getD []).foldlM (exec P F) (mid F m) >>= control F) = .ok F' := h
      cases h6 : (sg.ext[F.m.pc]?.getD []).foldlM (exec P F) (mid F m) with
      | error => rw [h6] at h; cases h
      | ok t => rw [h6] at h; exact ⟨sg, m, t, rfl, by simp [runs, h1, h2, h3, h4], h5, h6, h⟩

/-! ## What the ops leave alone -/

/-- What no scalar op changes, and what only a `cmp` does. -/
structure Outer (t t' : FSt) : Prop where
  below : t'.below = t.below
  halted : t'.halted = t.halted
  win : (∀ x y w, t.flagsP = some (x, y, w) → w ≤ 1) → ∀ x y w, t'.flagsP = some (x, y, w) → w ≤ 1

theorem Outer.refl (t : FSt) : Outer t t := ⟨rfl, rfl, id⟩
theorem Outer.trans {a b c : FSt} (h : Outer a b) (k : Outer b c) : Outer a c := ⟨k.below.trans h.below, k.halted.trans h.halted, k.win ∘ h.win⟩

/-- With a caller below: the return addresses `R` and `b` more entries under the program's own. -/
def lift (R : List (Nat × Nat)) (b : Nat) (F : FSt) : FSt := { F with rs := F.rs ++ R, below := b }

theorem exec_lift (P : Vspa.Machine.Full.Prog) (R : List (Nat × Nat)) (b : Nat) {F t t' : FSt} {x : SOp} (hb : F.below = R.length + b)
    (h : exec P F t x = .ok t') : exec P (lift R b F) (lift R b t) x = .ok (lift R b t') ∧ Outer t t' := by
  have o : ∀ {t' : FSt}, t'.below = t.below → t'.halted = t.halted → t'.flagsP = t.flagsP → Outer t t' :=
    fun h1 h2 h3 => ⟨h1, h2, fun h => by rw [h3]; exact h⟩
  cases x with
  | mv | not | addSp | fromSp | toSp => cases h; exact ⟨rfl, o rfl rfl rfl⟩
  | ld => cases h; exact ⟨rfl, o rfl rfl rfl⟩
  | cmp x y => cases h; exact ⟨rfl, rfl, rfl, fun _ a b w e => by cases e; exact Nat.le_refl 1⟩
  | btst x n => cases h; exact ⟨rfl, rfl, rfl, fun _ a b w e => by cases e; exact Nat.le_refl 1⟩
  | alu op d x y =>
    unfold Vspa.Machine.Full.exec at h ⊢
    simp only at h ⊢
    split at h
    · cases h
    · next hc => cases h; exact ⟨if_neg hc, o rfl rfl rfl⟩
  | mvc c d x =>
    have e : t' = if F.holds c then { t with m := t.m.setReg d (F.m.src x) } else t := (Except.ok.inj h).symm
    subst e
    by_cases hc : F.holds c = true
    · rw [if_pos hc]; exact ⟨congrArg Except.ok (if_pos hc), o rfl rfl rfl⟩
    · rw [if_neg hc]; exact ⟨congrArg Except.ok (if_neg hc), .refl _⟩
  | aluc c k d x y =>
    have e : t' = if F.holds c then { t with m := t.m.setReg d (k.alu.eval (F.m.src x) (F.m.src y)) } else t := (Except.ok.inj h).symm
    subst e
    by_cases hc : F.holds c = true
    · rw [if_pos hc]; exact ⟨congrArg Except.ok (if_pos hc), o rfl rfl rfl⟩
    · rw [if_neg hc]; exact ⟨congrArg Except.ok (if_neg hc), .refl _⟩
  | st half m r =>
    unfold Vspa.Machine.Full.exec at h ⊢
    simp only at h ⊢
    split at h
    · next hc => cases h; exact ⟨if_pos hc, o rfl rfl rfl⟩
    · next hc => cases h; exact ⟨if_neg hc, o rfl rfl rfl⟩
  | stAbs a x =>
    unfold Vspa.Machine.Full.exec at h ⊢
    simp only at h ⊢
    split at h
    · next hc => cases h; exact ⟨if_pos hc, o rfl rfl rfl⟩
    · cases h
  | jmp c x =>
    have e : t' = if (c.map F.holds).getD true then { t with jump := some (1, x) } else t := (Except.ok.inj h).symm
    subst e
    by_cases hc : (c.map F.holds).getD true = true
    · rw [if_pos hc]; exact ⟨congrArg Except.ok (if_pos hc), o rfl rfl rfl⟩
    · rw [if_neg hc]; exact ⟨congrArg Except.ok (if_neg hc), .refl _⟩
  | jmpR r =>
    unfold Vspa.Machine.Full.exec at h ⊢
    simp only at h ⊢
    show (match P.find (F.gPrev[r.n]!).toNat with | some x => _ | none => _) = _ ∧ _
    split at h
    · next hc => cases h; rw [hc]; exact ⟨rfl, o rfl rfl rfl⟩
    · cases h
  | jsr x =>
    unfold Vspa.Machine.Full.exec at h ⊢
    simp only at h ⊢
    split at h
    · next hc =>
      cases h
      refine ⟨if_pos ?_, o rfl rfl rfl⟩
      show (F.rs ++ R).length + b < 16
      rw [List.length_append]; omega
    · cases h
  | done =>
    unfold Vspa.Machine.Full.exec at h ⊢
    simp only at h ⊢
    split at h
    · cases h
    · next h1 =>
      split at h
      · cases h
      · next h2 => cases h; exact ⟨(if_neg h1).trans (if_neg h2), o rfl rfl rfl⟩

theorem execs_lift (P : Vspa.Machine.Full.Prog) (R : List (Nat × Nat)) (b : Nat) {F : FSt} (hb : F.below = R.length + b) :
    ∀ (xs : List SOp) {t t' : FSt}, xs.foldlM (exec P F) t = .ok t' →
      xs.foldlM (exec P (lift R b F)) (lift R b t) = .ok (lift R b t') ∧ Outer t t'
  | [], t, t', h => by cases h; exact ⟨rfl, .refl _⟩
  | x :: xs, t, t', h => by
    rw [List.foldlM_cons] at h
    cases h1 : exec P F t x with
    | error => rw [h1] at h; cases h
    | ok t1 =>
      rw [h1] at h
      obtain ⟨a1, a2⟩ := exec_lift P R b hb h1
      obtain ⟨b1, b2⟩ := execs_lift P R b hb xs (t := t1) h
      exact ⟨by rw [List.foldlM_cons, a1]; exact b1, a2.trans b2⟩

theorem mid_lift (R : List (Nat × Nat)) (b : Nat) (F : FSt) (m : MSt) : mid (lift R b F) m = lift R b (mid F m) := by
  unfold mid lift ageFlags
  obtain ⟨m0, seg, sp, flags, flagsP, rs, below, jump, gPrev, odd, out, halted⟩ := F
  rcases flagsP with _ | ⟨x, y, w⟩
  · rfl
  · dsimp only; split <;> rfl

theorem mid_outer (F : FSt) (m : MSt) : (mid F m).below = F.below ∧ (mid F m).halted = F.halted ∧
    ((∀ x y w, F.flagsP = some (x, y, w) → w ≤ 1) → (mid F m).flagsP = none) := by
  refine ⟨(ageFlags_ctl F).2.2.1, (ageFlags_ctl F).2.2.2.2.2, fun h => ?_⟩
  show (ageFlags F).flagsP = none
  unfold ageFlags
  cases hf : F.flagsP with
  | none => exact hf
  | some p => obtain ⟨x, y, w⟩ := p; dsimp only; rw [if_pos (h x y w hf)]

/-! ## A bundle, and a run -/

/-- The flags of a compare are at most one bundle away. -/
def WinF (F : FSt) : Prop := ∀ x y w, F.flagsP = some (x, y, w) → w ≤ 1

/-- Behind a call at the segment and the bundle `i`, `pc`. -/
def back (i pc : Nat) (R : List (Nat × Nat)) (b : Nat) (F : FSt) : FSt :=
  { F with halted := false, seg := i, rs := R, below := b, m := { F.m with pc := pc, halted := false } }

theorem goto_keeps {t F' : FSt} {x : Tgt} (h : goto t x = .ok F') : F'.below = t.below ∧ F'.halted = t.halted ∧ F'.flagsP = t.flagsP := by
  unfold goto at h
  split at h
  · cases h
  · cases x <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem goto_lift (R : List (Nat × Nat)) (b : Nat) {t F' : FSt} {x : Tgt} (h : goto t x = .ok F') : goto (lift R b t) x = .ok (lift R b F') := by
  unfold goto at h ⊢
  split at h
  · cases h
  · next hc =>
    have hc' : ¬ ((!(lift R b t).m.loops.isEmpty) = true) := hc
    rw [if_neg hc']
    cases x <;> cases h <;> rfl

theorem step_lift (P : Vspa.Machine.Full.Prog) (i pc : Nat) (R : List (Nat × Nat)) (b : Nat) {F F' : FSt} (hb : F.below = R.length + 1 + b)
    (hh : F.halted = false) (h : Vspa.Machine.Full.step P F = .ok F') :
    F'.below = F.below ∧ (WinF F → WinF F') ∧
    (F'.halted = false → Vspa.Machine.Full.step P (lift ((i, pc) :: R) b F) = .ok (lift ((i, pc) :: R) b F')) ∧
    (F'.halted = true → F'.m.loops = [] → Vspa.Machine.Full.step P (lift ((i, pc) :: R) b F) = .ok (back i pc R b F')) := by
  obtain ⟨sg, m, t, h1, h2, h3, h4, h5⟩ := step_split h
  obtain ⟨m1, m2, m3⟩ := mid_outer F m
  obtain ⟨x1, x2⟩ := execs_lift P ((i, pc) :: R) b (by rw [hb]; simp) _ h4
  rw [← mid_lift] at x1
  have ht : t.halted = false := x2.halted.trans (m2.trans hh)
  have go : ∀ {G}, control (lift ((i, pc) :: R) b F) (lift ((i, pc) :: R) b t) = .ok G →
      Vspa.Machine.Full.step P (lift ((i, pc) :: R) b F) = .ok G := fun hc => step_of h1 h2 h3 x1 hc
  have hwin : WinF F → WinF t := fun hw => x2.win fun x y w e => by rw [m3 hw] at e; cases e
  have hbel : t.below = F.below := x2.below.trans m1
  unfold Vspa.Machine.Full.control at h5
  cases hj : F.jump with
  | some p =>
    obtain ⟨n, x⟩ := p
    cases n with
    | zero =>
      rw [hj] at h5
      simp only at h5
      obtain ⟨g1, g2, g3⟩ := goto_keeps h5
      have hF : F'.halted = false := g2.trans ht
      refine ⟨g1.trans hbel, fun hw x y w e => hwin hw x y w (g3 ▸ e), fun _ => go ?_, fun h => by rw [hF] at h; cases h⟩
      unfold Vspa.Machine.Full.control
      show (match F.jump with | some (0, x) => _ | some (n + 1, x) => _ | none => _) = _
      rw [hj]; exact goto_lift _ b h5
    | succ n =>
      rw [hj] at h5
      have h5 := Except.ok.inj h5; subst h5
      refine ⟨hbel, hwin, fun _ => go ?_, fun h => by rw [show _ = t.halted from rfl, ht] at h; cases h⟩
      unfold Vspa.Machine.Full.control
      show (match F.jump with | some (0, x) => _ | some (n + 1, x) => _ | none => _) = _
      rw [hj]; rfl
  | none =>
    rw [hj] at h5
    simp only at h5
    cases hm : t.m.halted with
    | false =>
      rw [hm] at h5
      have h5 := Except.ok.inj h5; subst h5
      refine ⟨hbel, hwin, fun _ => go ?_, fun h => by rw [ht] at h; cases h⟩
      unfold Vspa.Machine.Full.control
      show (match F.jump with | some (0, x) => _ | some (n + 1, x) => _ | none => _) = _
      rw [hj]; show (if t.m.halted then _ else _) = _; rw [hm]; rfl
    | true =>
      rw [hm] at h5
      simp only [if_true] at h5
      cases hr : t.rs with
      | cons q rs =>
        obtain ⟨q1, q2⟩ := q
        rw [hr] at h5
        simp only at h5
        obtain ⟨g1, g2, g3⟩ := goto_keeps h5
        have hF : F'.halted = false := g2.trans ht
        refine ⟨g1.trans hbel, fun hw x y w e => hwin hw x y w (g3 ▸ e), fun _ => go ?_, fun h => by rw [hF] at h; cases h⟩
        unfold Vspa.Machine.Full.control
        show (match F.jump with | some (0, x) => _ | some (n + 1, x) => _ | none => _) = _
        rw [hj]; show (if t.m.halted then match t.rs ++ _ with | (i, pc) :: rest => _ | [] => _ else _) = _
        rw [hm, hr]
        exact goto_lift ((i, pc) :: R) b h5
      | nil =>
        rw [hr] at h5
        have h5 := Except.ok.inj h5; subst h5
        refine ⟨hbel, hwin, fun (h : true = false) => (nomatch h), fun _ hl => go ?_⟩
        have hl : t.m.loops = [] := hl
        unfold Vspa.Machine.Full.control
        show (match F.jump with | some (0, x) => _ | some (n + 1, x) => _ | none => _) = _
        rw [hj]; show (if t.m.halted then match t.rs ++ _ with | (i, pc) :: rest => _ | [] => _ else _) = _
        rw [hm, hr]
        unfold goto
        have hc : (!t.m.loops.isEmpty) = false := by rw [hl]; rfl
        simp only [if_true, List.nil_append, lift, hc, Bool.false_eq_true, if_false]
        unfold back
        clear hwin hbel x1 x2 go h4 hm hr h hc hl
        obtain ⟨tm, ts, tsp, tf, tfp, trs, tb, tj, tg, to, tout, th⟩ := t
        have ht : th = false := ht
        subst ht; rfl

/-- **The run of a call goes on behind the call**, and its states are those of the call, with the caller below them. -/
theorem Through.lift {P : Vspa.Machine.Full.Prog} {V : FSt → Prop} (i pc : Nat) (R : List (Nat × Nat)) (b : Nat) {F F' : FSt} (h : Through P V F F')
    (h0 : F.halted = false) (hb : F.below = R.length + 1 + b) (hh : F'.halted = true) (hl : F'.m.loops = []) (hw : WinF F) :
    Through P (fun X => ∃ Y, V Y ∧ X = FullRun.lift ((i, pc) :: R) b Y) (FullRun.lift ((i, pc) :: R) b F) (back i pc R b F') ∧ WinF F' := by
  induction h with
  | refl F => rw [h0] at hh; cases hh
  | @step F F1 F' v g r ih =>
    obtain ⟨a1, a2, a3, a4⟩ := step_lift P i pc R b hb h0 g.2.2
    cases h1 : F1.halted with
    | false =>
      obtain ⟨r1, w1⟩ := ih h1 (a1.trans hb) hh hl (a2 hw)
      exact ⟨.step ⟨F, v, rfl⟩ ⟨h0, g.2.1, a3 h1⟩ r1, w1⟩
    | true =>
      cases r with
      | step _ g' _ => rw [g'.1] at h1; cases h1
      | refl => exact ⟨.step ⟨F, v, rfl⟩ ⟨h0, g.2.1, a4 h1 hl⟩ (.refl _), a2 hw⟩

/-- A run of `Full.runFuel` as a sequence of bundles. -/
theorem Reach.of_fuel {P : Vspa.Machine.Full.Prog} : ∀ (n : Nat) {F F' : FSt}, Vspa.Machine.Full.runFuel P n F = .ok F' → Reach P F F'
  | 0, _, _, h => by cases h
  | n + 1, F, F', h => by
    unfold Vspa.Machine.Full.runFuel at h
    cases hc : (F.halted || F.out.isSome) with
    | true =>
      rw [hc] at h
      cases hf : F.m.fault with
      | none => simp only [if_true, hf] at h; cases h; exact .refl _
      | some => simp only [if_true, hf] at h; cases h
    | false =>
      rw [hc] at h
      simp only [Bool.false_eq_true, if_false] at h
      rw [Bool.or_eq_false_iff] at hc
      cases hs : Vspa.Machine.Full.step P F with
      | error => rw [hs] at h; cases h
      | ok F1 =>
        rw [hs] at h
        exact .step ⟨hc.1, Option.isSome_eq_false_iff.mp hc.2 |> Option.isNone_iff_eq_none.mp, hs⟩ (Reach.of_fuel n h)

/-- `Reach.fuel` for a run that ends with a `done`. -/
theorem Reach.fuelOut {P : Vspa.Machine.Full.Prog} {F F' : FSt} (h : Reach P F F') (hh : F'.out.isSome = true)
    (hf : F'.m.fault = none) : ∃ n, ∀ fuel, n ≤ fuel → Vspa.Machine.Full.runFuel P fuel F = .ok F' := by
  induction h with
  | refl F =>
    refine ⟨1, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    unfold Vspa.Machine.Full.runFuel; simp only [hh, Bool.or_true, if_true, hf]; rfl
  | @step F F1 F' g _ ih =>
    obtain ⟨n, hn⟩ := ih hh hf
    refine ⟨n + 1, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    unfold Vspa.Machine.Full.runFuel
    simp only [g.1, g.2.1, Option.isSome_none, Bool.or_false, Bool.false_eq_true, if_false, g.2.2]
    exact hn k (by omega)

end Vspa.Pack.FullRun
