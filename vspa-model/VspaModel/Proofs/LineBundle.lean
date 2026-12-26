/-
One whole bundle of a line kernel (docs/PROOFS.md, "Line kernels"): if `bundleD` and the address check take it, the machine's step does not stop, and what both say is true
of the state after it.
-/
import VspaModel.Proofs.LineMem

namespace Vspa.Machine.Lines
open Vspa.Proofs
open Vspa.Machine.Walk
open Vspa.Arith.Lane (Prec SignMod wrConv cmadLane zero)

/-! ## Scalar ops -/

/-- `ror`: the words of R0 and R1 move by one, and nothing else changes. -/
theorem ror_word (s t : St) (h1 : t.vra.size = 256) (h2 : t.vraU.size = 512) : VraOnly t (rorR0R1 s t) ∧
    ∀ r w, r < 8 → w < 32 → (rorR0R1 s t).vraWord r w = if r < 2 then s.vraWord ((32 * r + w + 1) % 64 / 32) ((32 * r + w + 1) % 64 % 32) else t.vraWord r w := by
  rw [rorR0R1_eq_rorFast]
  unfold rorFast
  rw [if_pos ⟨by omega, by omega⟩]
  have l1 : t.vra.toList.length = 256 := h1
  have l2 : t.vraU.toList.length = 512 := h2
  refine ⟨⟨rfl, ?_, ?_⟩, fun r w hr hw => ?_⟩
  · show (_ ++ _ : List Word).length = _
    rw [List.length_append, List.length_map, List.length_range, List.length_drop, l1, h1]
  · show (_ ++ _ : List Bool).length = _
    rw [List.length_append, List.length_map, List.length_range, List.length_drop, l2, h2]
  · conv => lhs; unfold St.vraWord
    dsimp only
    rw [show r % 8 * 32 + w % 32 = 32 * r + w by omega, getElem!_def, List.getElem?_toArray]
    by_cases h : r < 2
    · rw [if_pos h, List.getElem?_append_left (by rw [List.length_map, List.length_range]; omega), List.getElem?_map, List.getElem?_range (by omega)]
      rfl
    · rw [if_neg h, List.getElem?_append_right (by rw [List.length_map, List.length_range]; omega), List.length_map, List.length_range, List.getElem?_drop, show 64 + (32 * r + w - 64) = 32 * r + w by omega]
      unfold St.vraWord
      rw [show r % 8 * 32 + w % 32 = 32 * r + w by omega, getElem!_def, Array.getElem?_toList]

/-- The same for R2 and R3. -/
theorem ror2_word (s t : St) (h1 : t.vra.size = 256) (h2 : t.vraU.size = 512) : VraOnly t (rorR2R3 s t) ∧
    ∀ r w, r < 8 → w < 32 → (rorR2R3 s t).vraWord r w =
      if 2 ≤ r ∧ r < 4 then s.vraWord ((32 * (r - 2) + w + 1) % 64 / 32 + 2) ((32 * (r - 2) + w + 1) % 64 % 32) else t.vraWord r w := by
  have l1 : t.vra.toList.length = 256 := h1
  have l2 : t.vraU.toList.length = 512 := h2
  rw [rorR2R3_split, foldl_set_at _ _ _ _ (by omega), foldl_set_at _ _ _ _ (by omega)]
  refine ⟨⟨rfl, ?_, ?_⟩, fun r w hr hw => ?_⟩
  · show (_ ++ (_ ++ _) : List Word).length = _
    simp only [List.length_append, List.length_map, List.length_range, List.length_drop, List.length_take, l1, h1]
    omega
  · show (_ ++ (_ ++ _) : List Bool).length = _
    simp only [List.length_append, List.length_map, List.length_range, List.length_drop, List.length_take, l2, h2]
    omega
  · conv => lhs; unfold St.vraWord
    dsimp only
    have lt : (t.vra.toList.take 64).length = 64 := by rw [List.length_take, l1]; rfl
    have old : ∀ i, i = 32 * r + w → t.vra.toList[i]?.getD default = t.vraWord r w := fun i hi => by
      unfold St.vraWord
      rw [hi, show r % 8 * 32 + w % 32 = 32 * r + w by omega, getElem!_def, Array.getElem?_toList]
      cases t.vra[32 * r + w]? <;> rfl
    have get : ∀ l : List Word, (⟨l⟩ : Array Word)[r % 8 * 32 + w % 32]! = l[32 * r + w]?.getD default := fun l => by
      rw [show r % 8 * 32 + w % 32 = 32 * r + w by omega, getElem!_def, List.getElem?_toArray]
      cases l[32 * r + w]? <;> rfl
    rw [get]
    by_cases h : 2 ≤ r ∧ r < 4
    · rw [if_pos h, List.getElem?_append_right (by omega), lt, List.getElem?_append_left (by rw [List.length_map, List.length_range]; omega), List.getElem?_map,
        List.getElem?_range (by omega), show 32 * r + w - 64 = 32 * (r - 2) + w by omega]
      rfl
    · rw [if_neg h]
      by_cases k : r < 2
      · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega)]
        exact old _ rfl
      · rw [List.getElem?_append_right (by omega), lt, List.getElem?_append_right (by rw [List.length_map, List.length_range]; omega), List.length_map, List.length_range,
          List.getElem?_drop]
        exact old _ (by omega)

theorem rorV_ok {e : Env} {T : Int} {d : D} {s : St} (h : Rel e T d s) (b : Nat) (hb : b ≤ 2) (q : Nat) (hq : q < 4) :
    VOk e T 16 (rorV d b q) (fun j => s.vraWord ((16 * q + j + 1) % 64 / 32 + b) ((16 * q + j + 1) % 64 % 32)) := by
  intro x hx j hj
  unfold rorV at hx
  dsimp only at hx
  split at hx
  · rename_i a b' c d' ha hb' hc hd
    cases hx
    rw [Tm.val_ror e T a b' c d' q j hj]
    have hlt : (16 * q + j + 1) % 64 < 64 := Nat.mod_lt _ (by decide)
    dsimp only
    generalize (16 * q + j + 1) % 64 = w at hlt
    have get : ∀ (i : Nat) (y : Tm), i < 4 → d.vra[2 * b + i]?.getD (.bad ⟨0, 0⟩) = .ok y → ∀ n, n < 16 → s.vraWord ((2 * b + i) / 2) (16 * ((2 * b + i) % 2) + n) = y.val e T n :=
      fun i y hi hy n hn => h.vra (2 * b + i) (by omega) y hy n hn
    unfold join
    split
    · rw [← get 0 a (by decide) ha w (by omega)]; congr 1 <;> omega
    · split
      · rw [← get 1 b' (by decide) hb' (w - 16) (by omega)]; congr 1 <;> omega
      · split
        · rw [← get 2 c (by decide) hc (w - 32) (by omega)]; congr 1 <;> omega
        · rw [← get 3 d' (by decide) hd (w - 48) (by omega)]; congr 1 <;> omega
  all_goals cases hx

theorem rorV_whole (d : D) (b q : Nat) : (rorV d b q).whole = true := by unfold rorV; dsimp only; split <;> rfl

theorem ror_part {e : Env} {T : Int} {d0 d : D} {s t t' : St} (b : Nat) (hb : b ≤ 2) (h : Rel e T d t)
    (hw : ∀ r w, r < 8 → w < 32 → t'.vraWord r w =
      if b ≤ r ∧ r < b + 2 then s.vraWord ((32 * (r - b) + w + 1) % 64 / 32 + b) ((32 * (r - b) + w + 1) % 64 % 32) else t.vraWord r w) (i : Nat) (hi : i < 16) :
    POk e T ((setReg (setReg d.vra b (rorV d0 b 0) (rorV d0 b 1)) (b + 1) (rorV d0 b 2) (rorV d0 b 3))[i]?.getD (.bad ⟨0, 0⟩)) (fun j => t'.vraWord (i / 2) (16 * (i % 2) + j)) := by
  have l1 : (setReg d.vra b (rorV d0 b 0) (rorV d0 b 1)).length = 16 := by unfold setReg; simp [h.vl]
  rw [setReg_get _ _ _ _ (by omega) l1, setReg_get _ _ _ _ (by omega) h.vl]
  split; · exact whole_ok (rorV_whole _ _ _)
  split; · exact whole_ok (rorV_whole _ _ _)
  split; · exact whole_ok (rorV_whole _ _ _)
  split; · exact whole_ok (rorV_whole _ _ _)
  intro m x hx j hj hm
  dsimp only
  rw [hw _ _ (by omega) (by omega), if_neg (by omega)]
  exact h.part i hi m x hx j hj hm

/-- What `ror` leaves is what `rotD` says, for a window at `b`. -/
theorem ror_rel {e : Env} {T : Int} {d0 d : D} {s t t' : St} (b : Nat) (hb : b ≤ 2) (h0 : Rel e T d0 s) (h : Rel e T d t) (a : VraOnly t t')
    (hw : ∀ r w, r < 8 → w < 32 → t'.vraWord r w =
      if b ≤ r ∧ r < b + 2 then s.vraWord ((32 * (r - b) + w + 1) % 64 / 32 + b) ((32 * (r - b) + w + 1) % 64 % 32) else t.vraWord r w) :
    Rel e T { d with vra := setReg (setReg d.vra b (rorV d0 b 0) (rorV d0 b 1)) (b + 1) (rorV d0 b 2) (rorV d0 b 3) } t' ∧
      Kept d { d with vra := setReg (setReg d.vra b (rorV d0 b 0) (rorV d0 b 1)) (b + 1) (rorV d0 b 2) (rorV d0 b 3) } t t' := by
  refine h.vraUp a.note _ (by unfold setReg; simp [h.vl]) (fun i hi => ?_) fun i hi => ?_
  rotate_left
  · exact ror_part b hb h hw i hi
  have l1 : (setReg d.vra b (rorV d0 b 0) (rorV d0 b 1)).length = 16 := by unfold setReg; simp [h.vl]
  rw [setReg_get _ _ _ _ (by omega) l1, setReg_get _ _ _ _ (by omega) h.vl]
  have new : ∀ q, q < 4 → i = 2 * b + q → VOk e T 16 (rorV d0 b q) (fun j => t'.vraWord (i / 2) (16 * (i % 2) + j)) := fun q hq hi x hx j hj => by
    dsimp only
    rw [hw _ _ (by omega) (by omega), if_pos (by omega), show 32 * (i / 2 - b) + (16 * (i % 2) + j) + 1 = 16 * q + j + 1 by omega]
    exact rorV_ok h0 b hb q hq x hx j hj
  split
  · exact new 2 (by decide) (by omega)
  · split
    · exact new 3 (by decide) (by omega)
    · split
      · exact new 0 (by decide) (by omega)
      · split
        · exact new 1 (by decide) (by omega)
        · intro x hx j hj
          dsimp only
          rw [hw _ _ (by omega) (by omega), if_neg (by omega)]
          exact h.vra i hi x hx j hj

/-- The machine does not stop at a `ror` that the check takes. -/
theorem no_clash {e : Env} {T : Int} {d0 : D} {s : St} (h0 : Rel e T d0 s) (ins : List Instr) (hi : ins.all okIns = true) (hl : rorLost ins d0 = false) (hr : Instr.ror ∈ ins) :
    rorClash s ins = false := by
  unfold rorLost at hl
  rw [Bool.and_eq_false_iff] at hl
  replace hl := hl.resolve_left fun h => absurd (List.any_eq_true.mpr ⟨_, hr, rfl⟩) (by rw [h]; exact Bool.false_ne_true)
  cases hb : d0.rot with
  | none => rw [hb] at hl; cases hl
  | some b =>
    rw [hb] at hl
    dsimp only at hl
    have here : ∀ r, (r % 8 / 2 * 2 == b) = false → ((r % 8 / 2 == 1) == (s.rot == some "r2r3r2") && decide (r % 8 < 4)) = false := by
      intro r hr
      have hr : r % 8 / 2 * 2 ≠ b := by simpa using hr
      rcases h0.rot b hb with ⟨k, hs⟩ | ⟨k, hs⟩ <;> rw [hs] <;> subst k
      · rw [show (some "r0r1r2" == some "r2r3r2") = false by decide]
        by_cases k : r % 8 / 2 = 1
        · rw [k]; rfl
        · rw [decide_eq_false (by omega), Bool.and_false]
      · rw [show (some "r2r3r2" == some "r2r3r2") = true by decide]
        rw [show (r % 8 / 2 == 1) = false by rw [beq_eq_false_iff_ne]; omega]; rfl
    unfold rorClash
    rw [List.any_eq_false] at hl ⊢
    intro i him
    have ho := List.all_eq_true.mp hi i him
    have hn := hl i him
    cases i <;> first | (cases ho; done) | exact Bool.false_ne_true | skip
    case setRot m => exact absurd rfl hn
    case ldR md r =>
      dsimp only at hn ⊢
      rw [Bool.not_eq_true, Bool.or_eq_false_iff] at hn ⊢
      refine ⟨here r hn.1, ?_⟩
      cases h2 : md.two
      · rfl
      · rw [h2, Bool.true_and] at hn; exact here (r + 1) hn.2
    case wr md =>
      dsimp only at hn ⊢
      cases hg : d0.rag[pV]?.getD none with
      | none => rw [hg] at hn; exact absurd rfl hn
      | some g =>
        rw [hg] at hn
        rw [(h0.rag pV g (by decide) hg).1]
        have := here (g.ptr / 64) (by simpa using hn)
        rw [show lineHalves = 64 from rfl]
        simpa using this

/-- The machine does not stop at two writes of one register. -/
theorem no_twice {e : Env} {T : Int} {d0 : D} {s : St} (h0 : Rel e T d0 s) (ins : List Instr) (hi : ins.all okIns = true) (hl : wrTwice ins d0 = false) : writeTwice s ins = false := by
  unfold wrTwice at hl
  unfold writeTwice
  dsimp only
  rw [List.any_eq_false] at hl ⊢
  intro i him
  have ho := List.all_eq_true.mp hi i him
  have hn := hl i him
  cases i <;> first | (cases ho; done) | exact Bool.false_ne_true | exact hn | skip
  case ldR md r =>
    dsimp only at hn ⊢
    rw [Bool.and_eq_true]
    intro ⟨h1, h2⟩
    obtain ⟨x, hx, hy⟩ := List.any_eq_true.mp h1
    apply hn
    rw [Bool.and_eq_true]
    refine ⟨List.any_eq_true.mpr ⟨x, hx, ?_⟩, ?_⟩
    · have := List.all_eq_true.mp hi x hx
      cases x <;> first | (cases this; done) | exact hy
    · cases hg : d0.rag[pV]?.getD none with
      | none => rfl
      | some g =>
        rw [(h0.rag pV g (by decide) hg).1] at h2
        rw [show lineHalves = 64 from rfl] at h2
        have e1 : ∀ n, (g.ptr / 128 % 4 == n) = (g.ptr / 64 % 8 / 2 == n) := fun n => by rw [show g.ptr / 128 % 4 = g.ptr / 64 % 8 / 2 by omega]
        rw [e1, e1] at h2
        dsimp only
        revert h2
        generalize (g.ptr / 64 % 8 / 2 == r % 8 / 2) = x1
        generalize (g.ptr / 64 % 8 / 2 == (r + 1) % 8 / 2) = x2
        generalize (g.ptr / 64 % 8 == r % 8) = x3
        generalize (g.ptr / 64 % 8 == (r + 1) % 8) = x4
        generalize md.two = x5
        generalize (List.any ins _) = x6
        cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> decide

theorem scal_ok {e : Env} {T : Int} (c : Ctx) {d0 d d' : D} {t : St} (i : Instr) (hi : okIns i = true) (h0 : Rel e T d0 c.s0) (h : Rel e T d t) (hs : ∀ n v, i = .setCreg n v → fftEarly c = false) (hd : rotD d0 d i = .ok d') :
    ∃ t', phaseScalar c t i = .ok t' ∧ Rel e T d' t' ∧ Kept d d' t t' := by
  cases i
  case ror =>
    unfold rotD at hd
    dsimp only at hd
    split at hd
    · cases hd
    rename_i b hr
    cases hd
    rcases h0.rot b hr with ⟨k, hs⟩ | ⟨k, hs⟩ <;> subst k
    · obtain ⟨a, w⟩ := ror_word c.s0 t h.vs h.us
      refine ⟨rorR0R1 c.s0 t, ?_, ror_rel 0 (by decide) h0 h a fun r w' h1 h2 => ?_⟩
      · unfold phaseScalar; rw [hs]; rfl
      · rw [w r w' h1 h2]; simp
    · obtain ⟨a, w⟩ := ror2_word c.s0 t h.vs h.us
      refine ⟨rorR2R3 c.s0 t, ?_, ror_rel 2 (by decide) h0 h a w⟩
      unfold phaseScalar; rw [hs]; rfl
  case setRot m =>
    cases hd
    refine ⟨_, rfl, { h with rot := fun b hb => ?_, vra := h.vra }, rfl, rfl, rfl, rfl, rfl, rfl⟩
    change rotAt m = some b at hb
    unfold rotAt at hb
    split at hb
    · rename_i k; cases hb; exact .inl ⟨rfl, by rw [k]⟩
    · split at hb
      · rename_i k; cases hb; exact .inr ⟨rfl, by rw [k]⟩
      · cases hb
  case setCreg n v =>
    cases hd
    have hn : n = 15 := by simpa [okIns] using hi
    subst hn
    refine ⟨{ t with creg := t.creg.insert 15 (fftSet (t.cregD 15) v) }, by unfold phaseScalar; rw [hs _ _ rfl]; rfl, { h with fft := fun x hx => ?_, vra := h.vra }, rfl, rfl, rfl, rfl, rfl, rfl⟩
    show (t.creg.insert 15 (fftSet (t.cregD 15) v)).getD 15 0 = x
    rw [Std.HashMap.getD_insert_self]
    dsimp only at hx
    split at hx
    · rename_i hv
      cases hx
      unfold fftSet; rw [hv.1, hv.2]; rfl
    · cases hf : d.fft with
      | none => rw [hf] at hx; cases hx
      | some f => rw [hf] at hx; cases hx; rw [h.fft f hf]
  case mv | add | logic => cases hd; exact ⟨_, rfl, h.vec (vec_setReg _ _ _), (vec_setReg _ _ _).kept (setReg_dmem _ _ _)⟩
  all_goals first | (exact absurd hi (by decide)) | (cases hi; done) | (cases hd; exact ⟨_, rfl, { h with vra := h.vra }, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem nco_none (c : Ctx) (ins : List Instr) : ∀ (l : List Instr) (t : St), l.all okIns = true → l.foldlM (phaseNco c ins) t = .ok t
  | [], _, _ => rfl
  | i :: l, t, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have : phaseNco c ins t i = .ok t := by cases i <;> first | rfl | (cases h.1; done)
    rw [List.foldlM_cons, this]
    exact nco_none c ins l t h.2

/-! ## The VRA pointers -/

theorem rag_ok (rag0 : Array Rag) (ins : List Instr) (q : Nat) (hq : q < 5) (g0 : Option Rag) (h0 : ∀ g, g0 = some g → rag0[q]! = g ∧ rag0.size = 5) (g : Rag)
    (h : ragOne ins q g0 = some g) : (ragUpdate rag0 ins)[q]! = g ∧ (ragUpdate rag0 ins).size = 5 := by
  unfold ragOne at h
  unfold ragUpdate
  dsimp only at h ⊢
  -- the sets
  have sets : ∀ (l : List Instr) (a : Array Rag) (o : Option Rag), (∀ g, o = some g → a[q]! = g ∧ a.size = 5) → ∀ g,
      l.foldl (fun g i => match i with
        | .setPtr q' v => if q' = q then g.map fun g => { g with ptr := v % 2 ^ ragBits q' } else g
        | .setIncr q' v => if q' = q then g.map fun g => { g with incr := v } else g
        | .setRange 1 q' a b => if q' = q then g.map fun g => { g with start1 := a, wrap1 := b } else g
        | .setRange _ q' a b => if q' = q then g.map fun g => { g with start2 := a, wrap2 := b } else g
        | _ => g) o = some g →
      let r := l.foldl (fun rag i => match i with
        | .setPtr port v => rag.set! port { rag[port]! with ptr := v % 2 ^ ragBits port }
        | .setIncr port v => rag.set! port { rag[port]! with incr := v }
        | .setRange 1 port a b => rag.set! port { rag[port]! with start1 := a, wrap1 := b }
        | .setRange _ port a b => rag.set! port { rag[port]! with start2 := a, wrap2 := b }
        | _ => rag) a
      r[q]! = g ∧ r.size = 5 := by
    intro l
    induction l with
    | nil => intro a o ho g hg; exact ho g hg
    | cons i l ih =>
      intro a o ho g hg
      rw [List.foldl_cons] at hg ⊢
      refine ih _ _ ?_ g hg
      have one : ∀ (p : Nat) (f : Rag → Rag), ∀ g, (if p = q then o.map f else o) = some g → (a.set! p (f a[p]!))[q]! = g ∧ (a.set! p (f a[p]!)).size = 5 := by
        intro p f g hg
        by_cases e : p = q
        · subst e
          rw [if_pos rfl] at hg
          cases o with
          | none => cases hg
          | some g1 =>
            cases hg
            obtain ⟨h1, h2⟩ := ho g1 rfl
            exact ⟨by rw [set_get _ _ _ _ (by omega), if_pos rfl, h1], by simp [h2]⟩
        · rw [if_neg e] at hg
          obtain ⟨h1, h2⟩ := ho g hg
          refine ⟨?_, by simp [h2]⟩
          rw [Array.set!_eq_setIfInBounds, getElem!_def, Array.getElem?_setIfInBounds_ne e, ← getElem!_def]; exact h1
      split
      · exact one _ _
      · exact one _ _
      · exact one _ _
      · exact one _ _
      · exact ho
  refine sets ins _ _ ?_ g h
  intro g1 hg1
  split at hg1
  · rename_i hc
    cases hg1
    split
    rotate_left; · rename_i hn; exact absurd hc hn
    exact ⟨by match q, hq with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl, rfl⟩
  · rename_i hc
    split
    · rename_i hn; exact absurd hn hc
    -- the steps
    have steps : ∀ (l : List Nat) (a : Array Rag), a.size = 5 → l.Nodup → let r := l.foldl (fun rag port => if stepsAt ins port then rag.set! port (stepPort ins port rag[port]!) else rag) a
        r.size = 5 ∧ r[q]! = if q ∈ l ∧ stepsAt ins q = true then stepPort ins q a[q]! else a[q]! := by
      intro l
      induction l with
      | nil => intro a ha _; exact ⟨ha, by rw [if_neg (fun k => nomatch k.1)]; rfl⟩
      | cons p l ih =>
        intro a ha hn
        rw [List.nodup_cons] at hn
        rw [List.foldl_cons]
        dsimp only
        have hs : (if stepsAt ins p = true then a.set! p (stepPort ins p a[p]!) else a).size = 5 := by split <;> simp [ha]
        obtain ⟨h1, h2⟩ := ih _ hs hn.2
        refine ⟨h1, h2.trans ?_⟩
        by_cases e : q = p
        · subst e
          rw [if_neg (fun k => hn.1 k.1)]
          by_cases hst : stepsAt ins q = true
          · rw [if_pos hst, if_pos ⟨.head _, hst⟩, set_get _ _ _ _ (by omega), if_pos rfl]
          · rw [if_neg hst, if_neg (fun k => hst k.2)]
        · have same : (if stepsAt ins p = true then a.set! p (stepPort ins p a[p]!) else a)[q]! = a[q]! := by
            split
            · rw [Array.set!_eq_setIfInBounds, getElem!_def, Array.getElem?_setIfInBounds_ne (Ne.symm e), ← getElem!_def]
            · rfl
          rw [same]
          by_cases k : q ∈ l ∧ stepsAt ins q = true
          · rw [if_pos k, if_pos ⟨.tail _ k.1, k.2⟩]
          · rw [if_neg k, if_neg (fun j => k ⟨(List.mem_cons.mp j.1).resolve_left e, j.2⟩)]
    have src : ∃ g2, g0 = some g2 ∧ g1 = if stepsAt ins q = true then stepPort ins q g2 else g2 := by
      cases g0 with
      | none => split at hg1 <;> cases hg1
      | some g2 =>
        refine ⟨g2, rfl, ?_⟩
        split at hg1
        · rename_i hst; rw [if_pos hst]; exact (Option.some.inj hg1).symm
        · rename_i hst; rw [if_neg hst]; exact (Option.some.inj hg1).symm
    obtain ⟨g2, e1, e2⟩ := src
    obtain ⟨h1, h2⟩ := h0 g2 e1
    obtain ⟨s1, s2⟩ := steps (List.range 5) rag0 h2 (by decide)
    refine ⟨s2.trans ?_, s1⟩
    rw [h1, e2]
    by_cases hst : stepsAt ins q = true
    · rw [if_pos hst, if_pos ⟨List.mem_range.mpr hq, hst⟩]
    · rw [if_neg hst, if_neg (fun k => hst k.2)]

/-! ## The data path -/

theorem all_plain {ins : List Instr} (h : ins.all okIns = true) (D : List Reg) : ins.all (simple D) = true :=
  List.all_eq_true.mpr fun i hi => by have := List.all_eq_true.mp h i hi; cases i <;> first | rfl | cases this

/-- What the check asks of `set.creg 15` is what the machine asks. -/
theorem early_ok {E : St} {m dd : Nat} {nd : Node} (p : MProg) (ins : List Instr) {s0 sm : St} (hh : Holds E m nd dd (slim s0)) (h : fftSoon p.code nd ins = false) (n v : Nat) (hi : Instr.setCreg n v ∈ ins) :
    fftEarly ⟨p, nd.pc, s0, sm⟩ = false := by
  unfold fftSoon at h
  dsimp only at h
  rw [List.any_eq_true.mpr ⟨_, hi, rfl⟩, Bool.true_and] at h
  simp only [Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hj : s0.jump = nd.jump.map (·, none) := hh.jump
  have hl : LoopOk m nd.loop nd.inner dd s0.loops := hh.loop
  unfold fftEarly
  dsimp only
  rw [Bool.or_eq_false_iff]
  refine ⟨by rw [hj]; cases hn : nd.jump with | none => rfl | some x => (rw [hn] at h1; cases h1), ?_⟩
  rw [List.any_cons, Bool.or_eq_false_iff]
  refine ⟨h2, ?_⟩
  -- the loop of the round
  have outer : ∀ L, OuterOk m nd.loop dd L → ∀ f ∈ L, f.stop = nd.pc → ((p.code[f.start]?.getD []).any fun | .rd _ | .wr _ | .wrFn => true | _ => false) = false := by
    intro L hL f hf he
    cases hn : nd.loop with
    | none => rw [hn] at hL; rw [hL.2] at hf; cases hf
    | some x =>
      obtain ⟨s, e, N⟩ := x
      rw [hn] at hL h3
      have hL := hL.2
      rw [hL] at hf
      obtain rfl := List.mem_singleton.mp hf
      have he : e = nd.pc := he
      dsimp only at h3
      rw [he, beq_self_eq_true, Bool.true_and] at h3
      exact h3
  rw [List.any_eq_false]
  intro b hb
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
  obtain ⟨hf, he⟩ := List.mem_filter.mp hf
  have he : f.stop = nd.pc := by simpa using he
  rw [Bool.not_eq_true]
  cases hn : nd.inner with
  | none => rw [hn] at hl; exact outer _ hl f hf he
  | some x =>
    obtain ⟨s, e, k⟩ := x
    rw [hn] at hl h4
    obtain ⟨_, O, hO, hl⟩ := hl
    rw [hO] at hf
    rcases List.mem_cons.mp hf with rfl | hf
    · have he : e = nd.pc := he
      dsimp only at h4
      rw [he, beq_self_eq_true, Bool.true_and] at h4
      exact h4
    · exact outer _ hl f hf he

theorem path_ok {E : St} {cx : Cx} {m dd : Nat} {nd : Node} (H : SumOk (env E cx.sh) cx.sh.sum) (room : Room E cx.sh m) (spot : SpotOk cx.sh m) (p : MProg) (ins : List Instr) (hi : ins.all okIns = true) (h0 : 0 < m) (hc : counts nd.loop = true) {s0 : St}
    (hh : Holds E m nd dd (slim s0)) (hsoon : fftSoon p.code nd ins = false) {d0 d' : D} (R0 : Rel (env E cx.sh) (first cx m dd) d0 s0) (n0 : Nat) (hn0 : (n0 : Int) = firstO cx m dd + d0.done) (M0 : MemOk E cx.sh m n0 s0.dmem)
    (hd : pathD cx nd ins d0 = .ok d') :
    ∃ t, dataPath p nd.pc ins s0 = .ok t ∧ Rel (env E cx.sh) (first cx m dd) d' t ∧ t.vHist = s0.vHist ∧ ∃ n : Nat, (n : Int) = firstO cx m dd + d'.done ∧ MemOk E cx.sh m n t.dmem := by
  have hi' := List.all_eq_true.mp hi
  have hfirst : (!cx.behind && nd.loop.isNone) = true → ((first cx m dd : Nat) : Int) = 0 := fun h => by
    rw [Bool.and_eq_true] at h
    obtain ⟨_, hl⟩ := hh.loop.outer
    have h2 : nd.loop = none := by simpa using h.2
    have h1 : cx.behind = false := by simpa using h.1
    rw [h2] at hl
    unfold first
    rw [h1, hl.1]; rfl
  unfold pathD at hd
  obtain ⟨dm, d1, hd⟩ := Modes.bind_ok hd
  obtain ⟨dr, d2, hd⟩ := Modes.bind_ok hd
  obtain ⟨da, d3, hd⟩ := Modes.bind_ok hd
  obtain ⟨dv, d4, hd⟩ := Modes.bind_ok hd
  obtain ⟨de, d5, hd⟩ := Modes.bind_ok hd
  obtain ⟨ds, d6, hd⟩ := Modes.bind_ok hd
  split at hd; · cases hd
  rename_i hrag
  split at hd; · cases hd
  rename_i hlost
  have hlost : rorLost ins d0 = false := by simpa using hlost
  split at hd; · cases hd
  rename_i htwice
  have htwice := no_twice R0 ins hi (by simpa using htwice)
  split at hd; · cases hd
  rename_i hpair
  cases hd
  obtain ⟨sm, a1, ⟨a2, a3⟩, a4⟩ := fold_ok (phaseMode ⟨p, nd.pc, s0, s0⟩) modeD (fun d t => (Rel (env E cx.sh) (first cx m dd) d t ∧ Kept d0 d s0 t) ∧ t.creg = s0.creg) ins d0 dm s0
    (fun i _ d t d' h k => by
      obtain ⟨t', b1, b2, b3⟩ := mode_ok _ i h.1.1 k
      exact ⟨t', b1, ⟨b2, h.1.2.trans ⟨(congrArg St.rag b3.st :), (congrArg St.dmem b3.st :), (congrArg St.vHist b3.st :), (congrArg D.rag b3.ds :), (congrArg D.done b3.ds :), (congrArg (fun d => d.snaps.length) b3.ds :)⟩⟩, (congrArg St.creg b3.st :).trans h.2⟩) ⟨⟨R0, .rfl⟩, rfl⟩ d1
  obtain ⟨tr, b1, b2, b3⟩ := fold_ok (phaseRd ⟨p, nd.pc, s0, sm⟩) (rdD d0 dm) (fun d t => Rel (env E cx.sh) (first cx m dd) d t ∧ Kept d0 d s0 t) ins dm dr sm
    (fun i him d t d' h k => by
      obtain ⟨t', b1, b2, b3⟩ := rd_ok ⟨p, nd.pc, s0, sm⟩ i (hi' i him) R0 a2 h.1 a4 k
      exact ⟨t', b1, b2, h.2.trans b3⟩) ⟨a2, a3⟩ d2
  obtain ⟨ta, c1, c2, c3⟩ := fold_ok (phaseAU ⟨p, nd.pc, s0, sm⟩) (auD cx.sh.sum (!cx.behind && nd.loop.isNone) nd.pc dm) (fun d t => Rel (env E cx.sh) (first cx m dd) d t ∧ Kept d0 d s0 t) ins dr da tr
    (fun i him d t d' h k => by
      obtain ⟨t', b1, b2, b3⟩ := au_ok H (Int.natCast_nonneg _) hfirst ⟨p, nd.pc, s0, sm⟩ i (hi' i him) a2 h.1 k
      exact ⟨t', b1, b2, h.2.trans b3⟩) ⟨b2, b3⟩ d3
  obtain ⟨tv, e1, e2, e3⟩ := fold_ok (phaseVra ⟨p, nd.pc, s0, sm⟩ ins) (vraD nd.pc d0) (fun d t => Rel (env E cx.sh) (first cx m dd) d t ∧ Kept d0 d s0 t) ins da dv ta
    (fun i him d t d' h k => by
      obtain ⟨t', b1, b2, b3⟩ := vra_ok ⟨p, nd.pc, s0, sm⟩ ins i (hi' i him) R0 h.1 (fun h => no_clash R0 ins hi hlost (h ▸ him)) k
      exact ⟨t', b1, b2, h.2.trans b3⟩) ⟨c2, c3⟩ d4
  obtain ⟨te, f1, f2, f3, n, f4, f5⟩ := fold_ok (phaseMem ⟨p, nd.pc, s0, sm⟩) (memD cx nd d0) (fun d t => Rel (env E cx.sh) (first cx m dd) d t ∧ Kept' d0 d s0 t ∧
      ∃ n : Nat, (n : Int) = firstO cx m dd + d.done ∧ MemOk E cx.sh m n t.dmem) ins dv de tv
    (fun i him d t d' h k => by
      obtain ⟨h1, h2, n, h3, h4⟩ := h
      obtain ⟨t', b1, b2, b3, b4⟩ := mem_ok room spot ⟨p, nd.pc, s0, sm⟩ h0 hc hh i (hi' i him) R0 n0 hn0 M0 h1 n h3 h4 k
      exact ⟨t', b1, b2, ⟨b3.rag.trans h2.rag, b3.vh.trans h2.vh, b3.dr.trans h2.dr⟩, b4⟩)
    ⟨e2, ⟨e3.rag, e3.vh, e3.dr⟩, n0, by rw [e3.done]; exact hn0, by rw [e3.dmem]; exact M0⟩ d5
  obtain ⟨ts, g1, g2, g3⟩ := fold_ok (phaseScalar ⟨p, nd.pc, s0, sm⟩) (rotD d0) (fun d t => Rel (env E cx.sh) (first cx m dd) d t ∧ Kept de d te t) ins de ds te
    (fun i him d t d' h k => by
      obtain ⟨t', b1, b2, b3⟩ := scal_ok ⟨p, nd.pc, s0, sm⟩ i (hi' i him) R0 h.1 (fun n v e => early_ok p ins hh hsoon n v (e ▸ him)) k
      exact ⟨t', b1, b2, h.2.trans b3⟩) ⟨f2, .rfl⟩ d6
  have g4 := nco_none ⟨p, nd.pc, s0, sm⟩ ins ins ts hi
  -- the guards
  have hq : ∀ q, q < 5 → (stepsAt ins q && s0.rag[q]!.start1 == 0 && s0.rag[q]!.wrap1 == 0 && !(s0.rag[q]!.start2 == 0 && s0.rag[q]!.wrap2 == 0)) = false := by
    intro q hq
    have : ragBad ins q (d0.rag[q]?.getD none) = false := by
      cases hb : ragBad ins q (d0.rag[q]?.getD none) with
      | false => rfl
      | true => exact absurd (List.any_eq_true.mpr ⟨q, List.mem_range.mpr hq, hb⟩) hrag
    unfold ragBad at this
    cases hs : stepsAt ins q with
    | false => simp
    | true =>
      rw [hs] at this
      cases hg : d0.rag[q]?.getD none with
      | none => rw [hg] at this; cases this
      | some g => rw [hg] at this; rw [(R0.rag q g hq hg).1]; simpa using this
  have hp : ptrTwice ins = false ∧ incrTwice ins = false ∧ mvLost ins = false ∧ vCancel ins = false ∧ (vIncr ins).isSome = false ∧ clrIncr ins = false := by
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hpair
    exact ⟨hpair.1.1.1.1.1, hpair.1.1.1.1.2, hpair.1.1.1.2, hpair.1.1.2, hpair.1.2, hpair.2⟩
  have hf : fillLd ins = false := by
    unfold fillLd
    have : (ins.any fun | .fillW _ | .mvWrV _ => true | _ => false) = false := by
      rw [List.any_eq_false]
      intro i him
      have := hi' i him
      cases i <;> first | (cases this; done) | exact Bool.false_ne_true
    exact Bool.and_eq_false_iff.mpr (.inl this)
  refine ⟨{ ts with rag := ragUpdate s0.rag ins }, ?_, ?_, g3.vh.trans f3.vh, n, by rw [g3.done]; exact f4, by show MemOk E cx.sh m n ts.dmem; rw [g3.dmem]; exact f5⟩
  · unfold dataPath
    rw [a1]
    dsimp only [bind, Except.bind]
    rw [b1]
    dsimp only
    rw [c1]
    dsimp only
    rw [e1]
    dsimp only
    rw [f1]
    dsimp only
    rw [g1]
    dsimp only
    rw [g4]
    have q0 := hq 0 (by decide)
    have q1 := hq 1 (by decide)
    have q2 := hq 2 (by decide)
    have q3 := hq 3 (by decide)
    have q4 := hq 4 (by decide)
    simp only [show List.range 5 = [0, 1, 2, 3, 4] from rfl, List.forIn_cons, List.forIn_nil, q0, q1, q2, q3, q4, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, htwice, hf, Bool.false_and, Bool.or_false,
      Bool.false_eq_true, if_false, pure, Except.pure, bind, Except.bind]
  · have R := g2
    refine { R with vra := R.vra, rag := fun q g hq hg => ?_ }
    rw [List.getElem?_map, List.getElem?_range hq] at hg
    exact rag_ok s0.rag ins q hq _ (fun g1 hg1 => R0.rag q g1 hq hg1) g hg

/-! ## Loads that arrive, and a bundle older -/

theorem land_ok {e : Env} {T : Int} {d : D} {s : St} (h : Rel e T d s) : Rel e T (landD d) (landNco (landData s)) := by
  have fil : ∀ (p : Nat → Bool) (l : List (Nat × Ln)) (k : List Landing), Pre (FlyOk e T) (· = []) l k → Pre (FlyOk e T) (· = []) (l.filter fun x => p x.1) (k.filter fun x => p x.due) := by
    intro p l
    induction l with
    | nil => intro k hk; cases hk; rfl
    | cons x l ih =>
      intro k hk
      cases k with
      | nil => exact hk.elim
      | cons y k =>
        rw [List.filter_cons, List.filter_cons, hk.1.1]
        split
        · exact ⟨hk.1, ih k hk.2⟩
        · exact ih k hk.2
  have arr := fil (· == 0) _ _ h.fly
  have still := fil (fun n => !(n == 0)) _ _ h.fly
  have last : ∀ (l : List (Nat × Ln)) (k : List Landing), Pre (FlyOk e T) (· = []) l k → ∀ (a : Option Ln) (b : Option Landing), (∀ x, a = some x → ∃ L, b = some L ∧ LineOk e T x L) →
      ∀ x, l.foldl (fun _ x => some x.2) a = some x → ∃ L, k.foldl (fun acc l => match acc with | some _ => some l | none => some l) b = some L ∧ LineOk e T x L := by
    intro l
    induction l with
    | nil => intro k hk a b hab x hx; cases hk; exact hab x hx
    | cons y l ih =>
      intro k hk a b _ x hx
      cases k with
      | nil => exact hk.elim
      | cons z k =>
        rw [List.foldl_cons] at hx ⊢
        refine ih k hk.2 _ _ (fun x hx => ?_) x hx
        cases hx
        exact ⟨z, by cases b <;> rfl, hk.1.2⟩
  have key : ∃ q, landData s = { s with inflight := s.inflight.filter (fun l => !(l.due == 0)), dataReg := q } ∧
      ∀ x, (landD d).dat = some x → ∃ L, q = some L ∧ LineOk e T x L := by
    unfold landData landD
    rw [List.partition_eq_filter_filter]
    dsimp only
    refine ⟨_, rfl, ?_⟩
    cases hk : s.inflight.filter (fun l => l.due == 0) with
    | nil =>
      rw [hk] at arr
      cases hl : d.fly.filter (fun x => x.1 == 0) with
      | nil => exact h.dat
      | cons => rw [hl] at arr; exact arr.elim
    | cons z k =>
      rw [hk] at arr
      cases hl : d.fly.filter (fun x => x.1 == 0) with
      | nil => rw [hl] at arr; cases arr
      | cons y l =>
        rw [hl] at arr
        intro x hx
        rw [List.foldl_cons] at hx
        exact last l k arr.2 _ _ (fun x hx => by cases hx; exact ⟨z, rfl, arr.1.2⟩) x hx
  obtain ⟨q, k1, k2⟩ := key
  rw [k1]
  exact { h with fly := still, dat := k2, vra := h.vra, part := h.part }

theorem age_ok {e : Env} {T : Int} {d : D} {t : St} {vp : Option Prec} {pv : Prec} (h : Rel e T d t) (hv : ∀ p, vp = some p → pv = p) (pc k : Nat) (l : List Frame)
    (j : Option (Nat × Option Nat)) (hl : Bool) :
    Rel e T (ageD vp d) (age { t with pc := pc, k := k, loops := l, jump := j, halted := hl, vHist := t.vHist.push pv }) := by
  refine { h with vra := h.vra, part := h.part, vh := fun i p hp => ?_, ss := ?_, sl := ?_, snaps := fun q hq => ?_, ops := ?_, fly := ?_ }
  · unfold ageD at hp
    dsimp only at hp
    show (hist ⟨pv, t.vHist.h1, t.vHist.h2, t.vHist.h3, t.vHist.h4, t.vHist.h5⟩)[i]? = some p
    cases i with
    | zero => rw [List.getElem?_cons_zero] at hp; exact congrArg some (hv p hp)
    | succ i =>
      rw [List.getElem?_cons_succ, List.getElem?_take] at hp
      split at hp
      · rename_i hi
        have := h.vh i p hp
        match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => exact this
      · cases hp
  · unfold ageD; dsimp only; rw [List.length_map]; exact h.sl
  · show (t.snaps.map _).size = 3
    rw [Array.size_map]; exact h.ss
  · have h1 := h.snaps q hq
    have h2 := Pre.map (Q := fun _ => True) (g := SnapOk e T) (fun x : Nat × V => (min (x.1 + 1) 2, x.2)) (fun sn : Snap => { sn with age := sn.age + 1 })
      (fun x y (k : SnapOk e T x y) => ⟨k.1.next, k.2⟩) (fun _ _ => trivial) _ _ (Pre.upTo (Q := fun _ => True) (fun x : Nat × V => 2 ≤ x.1) (fun _ => trivial) (fun _ _ => trivial) _ _ h1)
    have e1 : (t.snaps.map (·.map fun sn => { sn with age := sn.age + 1 }))[q]! = t.snaps[q]!.map fun sn => { sn with age := sn.age + 1 } := by
      rw [getElem!_pos _ q (by rw [Array.size_map, h.ss]; exact hq), getElem!_pos _ q (by rw [h.ss]; exact hq), Array.getElem_map]
    show Pre _ _ _ (t.snaps.map (·.map fun sn => { sn with age := sn.age + 1 }))[q]!
    rw [e1]
    unfold ageD
    dsimp only
    rw [List.getElem?_map]
    cases hd : d.snaps[q]? with
    | none => rw [hd] at h2; exact trivial
    | some v => rw [hd] at h2; exact h2
  · unfold ageD
    dsimp only
    cases ha : d.ops.any (fun o => 4 ≤ o.age) with
    | true =>
      exact Pre.map (Q := OldOk none) (g := OpOk e T) (fun o : Au => { o with age := min (o.age + 1) 4 }) (fun o : OpRes => { o with age := o.age + 1 })
        (fun x y (k : OpOk e T x y) => ⟨k.1.next, k.2⟩) (fun _ _ => (fun _ h => nomatch h)) _ _ (Pre.upTo (Q := fun _ => True) (fun o : Au => 4 ≤ o.age) (fun _ => trivial) (fun _ _ => trivial) _ _ h.ops)
    | false =>
      rw [upTo_none _ _ ha]
      refine Pre.map (Q := OldOk (d.old.map (· + 1))) (g := OpOk e T) (fun o : Au => { o with age := min (o.age + 1) 4 }) (fun o : OpRes => { o with age := o.age + 1 })
        (fun x y (k : OpOk e T x y) => ⟨k.1.next, k.2⟩) (fun k hk a hx o ho => ?_) _ _ h.ops
      cases hd : d.old with
      | none => rw [hd] at hx; cases hx
      | some a0 =>
        rw [hd] at hx; cases hx
        cases k with
        | nil => cases ho
        | cons y k => cases ho; obtain ⟨k1, k2⟩ := hk a0 hd y rfl; exact ⟨Nat.succ_le_succ k1, k2⟩
  · unfold ageD
    dsimp only
    exact Pre.map (Q := (· = [])) (g := FlyOk e T) (fun x : Nat × Ln => (x.1 - 1, x.2)) (fun l : Landing => { l with due := l.due - 1 }) (fun x y (k : FlyOk e T x y) => ⟨by dsimp only; rw [k.1], k.2⟩)
      (fun k hk => by rw [hk]; rfl) _ _ h.fly

end Vspa.Machine.Lines
