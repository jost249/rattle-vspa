/-
The in-bounds test checks the guard of the proof (docs/TRANSLATION.md, In-bounds).

`execG` decides a kernel call's `pre` and `reads` classically and does not run; the isel test runs
`execGF` (`ExecGF.lean`), `execF` with the same checks, those of a kernel call as `kernelCallOk`.
**`execGF_execG`**: where `execGF` has a result, `execG` has the same, on the locals and memory
`execGF`'s stand for, for programs whose C routines are those of `KnownK`. So "execGF has a result" on a test input is "the premise `execG Gd … = some` of
the translation proof holds" on it.
-/
import VspaModel.Backend.ExecGF
import VspaModel.Backend.TranslationStmts
import VspaModel.Backend.TranslationLiterals

namespace Vspa.Backend.Mir

open Vspa.Backend

/-! ## `execF`'s locals and memory as functions -/

theorem FLoc.get_set (e : FLoc) (i : Nat) (v : Word) : (e.set i v).get = setL e.get i v := by
  funext j
  simp only [FLoc.set, FLoc.get, setL]
  generalize hE : (if i < e.size then e else e ++ Array.replicate (i + 1 - e.size) 0#32) = e'
  have hs : i < e'.size := by
    subst hE
    split
    · assumption
    · simp; omega
  have hq : ∀ k : Nat, (e' : Array Word)[k]?.getD 0#32 = (e : Array Word)[k]?.getD 0#32 := by
    intro k; subst hE; split
    · rfl
    · rw [Array.getElem?_append]; split
      · rfl
      · rename_i hk
        rw [Array.getElem?_eq_none (show e.size ≤ k by omega), Array.getElem?_replicate]
        split <;> rfl
  simp only [Array.set!, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hji : j = i
  · subst hji; simp [hs]
  · simp [Ne.symm hji, hji, hq]

theorem Operand.valF_eq (e : FLoc) (o : Operand) : o.valF e = o.val e.get := by
  cases o <;> rfl

theorem FLoc.get_args (e : FLoc) (args : List Operand) :
    FLoc.get (args.map (·.valF e)).toArray =
      fun i => if h : i < args.length then args[i].val e.get else 0#32 := by
  funext i
  unfold FLoc.get
  split
  · rename_i hi
    simp [Array.getD_eq_getD_getElem?, hi, Operand.valF_eq]
    congr 1; funext k; simp only [FLoc.get, Array.getD_eq_getD_getElem?]
  · rename_i hi
    have : (args.map (·.valF e)).toArray[i]? = none := Array.getElem?_eq_none (by simp; omega)
    simp only [Array.getD_eq_getD_getElem?, this, Option.getD_none]

theorem FMem.view_write (m : FMem) (ws : List (Nat × Half)) :
    (m.write ws).view = applyWrites m.view ws := by
  obtain ⟨base, o⟩ := m
  unfold FMem.write
  simp only
  induction ws generalizing o with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨a, v⟩ := w
    simp only [List.foldl_cons, applyWrites] at ih ⊢
    rw [ih]
    congr 1
    funext j
    simp only [FMem.view, FMem.get, updMem, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
    by_cases h : j = a
    · subst h; simp
    · simp [Ne.symm h, h]

theorem applyWrites_map (mv m' : Nat → Half) (hs : List Nat) (j : Nat) :
    applyWrites mv (hs.map fun a => (a, m' a)) j = if j ∈ hs then m' j else mv j := by
  induction hs generalizing mv with
  | nil => simp [applyWrites]
  | cons a hs ih =>
    simp only [List.map_cons, applyWrites, List.foldl_cons] at ih ⊢
    rw [ih]
    by_cases h1 : j ∈ hs
    · simp [h1]
    · by_cases h2 : j = a
      · subst h2; simp [updMem]
      · simp [h1, h2, updMem]

theorem FMem.view_store (m : FMem) (w : Width) (p x : Word) :
    (m.write (storeWrites m.view w p x)).view = storeEffect m.view w p x := by
  rw [FMem.view_write]
  funext j
  cases w <;> simp only [storeWrites] <;> rw [applyWrites_map] <;> split <;> try rfl
  all_goals rename_i hj
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  · simp [storeEffect, updMem, hj]
  · simp [storeEffect, updMem, hj]
  · simp [storeEffect, writeWord, updMem, hj.1, hj.2]

theorem Rvalue.evalGF_eq (G : Nat → Bool) (e : FLoc) (m : FMem) (top : Nat) (rv : Rvalue) :
    rv.evalGF G e m top = rv.evalG G e.get m.view top := by
  cases rv with
  | load w p => cases w <;> simp [Rvalue.evalGF, Rvalue.evalG, Rvalue.evalF, Rvalue.eval, Operand.valF_eq]
  | _ => simp [Rvalue.evalGF, Rvalue.evalG, Rvalue.evalF, Rvalue.eval, Operand.valF_eq]

/-! ## The kernels' checks -/

/-- A C routine whose checks `kernelCallOk` knows: a kernel of this repository, or the
line copy of `Program.copyLines`. -/
def KnownK (g : Foreign) : Prop := g = Mir.sumLo2 ∨ g = Mir.copy ∨ g = Mir.copybits ∨
  g = Mir.bitrev ∨ g = Mir.vecAdd ∨ g = Mir.vecMul

theorem sumLo2_sym : Mir.sumLo2.sym = "pf_sum_lo2_sx" := rfl
theorem copy_sym : Mir.copy.sym = "pf_copy_sx" := rfl
theorem copybits_sym : Mir.copybits.sym = "pf_copybits_sx" := rfl
theorem bitrev_sym : Mir.bitrev.sym = "pf_bitrev_sx" := rfl
theorem vecAdd_sym : Mir.vecAdd.sym = "pf_add_sx" := rfl
theorem vecMul_sym : Mir.vecMul.sym = "pf_mul_sx" := rfl

theorem getD_zero (vals : List Word) : vals.getD 0 0#32 = vals.headD 0#32 := by
  cases vals <;> rfl

theorem toNat_shr1 (w : Word) : (w >>> 1).toNat = w.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem twoCallOk_spec {G : Nat → Bool} {y x b n : Nat} (h : twoCallOk G y x b n = true) :
    (0 < n ∧ x / 2 % 64 = 0 ∧ b / 2 % 64 = 0 ∧ y / 2 % 64 = 0 ∧ x / 2 + 64 * (n + 5) < 2 ^ 32 ∧ b / 2 + 64 * (n + 5) < 2 ^ 32 ∧ y / 2 + 64 * (n + 1) < 2 ^ 32 ∧
      (x / 2 / 2 + 32 * (n + 4) ≤ y / 2 / 2 ∨ y / 2 / 2 + 32 * n ≤ x / 2 / 2) ∧ (b / 2 / 2 + 32 * (n + 4) ≤ y / 2 / 2 ∨ y / 2 / 2 + 32 * n ≤ b / 2 / 2) ∧ n ≤ 65536) ∧
    y % 2 = 0 ∧ x % 2 = 0 ∧ b % 2 = 0 ∧
      ∀ i, (x / 2 ≤ i ∧ i < x / 2 + 64 * n) ∨ (b / 2 ≤ i ∧ i < b / 2 + 64 * n) → G i = true := by
  simp only [twoCallOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩, q8⟩, q9⟩, q10⟩, a1⟩, a2⟩, a3⟩, r1⟩, r2⟩ := h
  refine ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩, a1, a2, a3, fun i hi => ?_⟩
  rcases hi with hi | hi
  · have := r1 (i - x / 2) (by omega)
    rwa [show x / 2 + (i - x / 2) = i by omega] at this
  · have := r2 (i - b / 2) (by omega)
    rwa [show b / 2 + (i - b / 2) = i by omega] at this

/-- `kernelCallOk` is the call's `pre` and its reads in `G`. -/
theorem kernelCallOk_sound {G : Nat → Bool} {g : Foreign} {vals : List Word} {m : Nat → Half} (hg : KnownK g)
    (h : kernelCallOk G g vals = true) : g.pre vals m ∧ ∀ x, g.reads vals x → G x = true := by
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [kernelCallOk, sumLo2_sym, beq_self_eq_true, if_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range, getD_zero] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨⟨h1, h2⟩, fun x hx => ?_⟩
    obtain ⟨hx1, hx2⟩ := hx
    have := h3 (x - (vals.headD 0#32).toNat / 2) (by omega)
    rwa [show (vals.headD 0#32).toNat / 2 + (x - (vals.headD 0#32).toNat / 2) = x by omega] at this
  · simp only [kernelCallOk, copy_sym, sumLo2_sym, beq_self_eq_true, if_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range, getD_zero,
      show ("pf_copy_sx" == "pf_sum_lo2_sx") = false by decide, Bool.false_eq_true, if_false] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h10⟩ := h
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h7, h8⟩, fun x hx => ?_⟩
    all_goals try simp only [toNat_shr1]
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · obtain ⟨hx1, hx2⟩ := hx
      have := h10 (x - (vals.getD 1 0#32).toNat / 2) (by omega)
      rwa [show (vals.getD 1 0#32).toNat / 2 + (x - (vals.getD 1 0#32).toNat / 2) = x by omega]
        at this
  · simp only [kernelCallOk, copybits_sym, copy_sym, sumLo2_sym, beq_self_eq_true, if_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range, getD_zero,
      show ("pf_copybits_sx" == "pf_sum_lo2_sx") = false by decide,
      show ("pf_copybits_sx" == "pf_copy_sx") = false by decide, Bool.false_eq_true, if_false] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h10⟩ := h
    refine ⟨⟨⟨h0, ?_, ?_, ?_, ?_, ?_, h6⟩, h7, h8⟩, fun x hx => ?_⟩
    all_goals try simp only [toNat_shr1]
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · have hx : (vals.getD 1 0#32).toNat / 2 ≤ x ∧ x < (vals.getD 1 0#32).toNat / 2 + 64 * (vals.getD 2 0#32).toNat := hx
      have := h10 (x - (vals.getD 1 0#32).toNat / 2) (by omega)
      rwa [show (vals.getD 1 0#32).toNat / 2 + (x - (vals.getD 1 0#32).toNat / 2) = x by omega] at this
  · simp only [kernelCallOk, bitrev_sym, vecAdd_sym, vecMul_sym, copybits_sym, copy_sym, sumLo2_sym, beq_self_eq_true, if_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range, getD_zero,
      show ("pf_bitrev_sx" == "pf_sum_lo2_sx") = false by decide, show ("pf_bitrev_sx" == "pf_copy_sx") = false by decide, show ("pf_bitrev_sx" == "pf_copybits_sx") = false by decide, Bool.false_eq_true, if_false] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, h5, h6⟩, fun x hx => ?_⟩
    all_goals try simp only [toNat_shr1]
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · have hx : (vals.getD 1 0#32).toNat / 2 ≤ x ∧ x < (vals.getD 1 0#32).toNat / 2 + 2048 := hx
      have := h7 (x - (vals.getD 1 0#32).toNat / 2) (by omega)
      rwa [show (vals.getD 1 0#32).toNat / 2 + (x - (vals.getD 1 0#32).toNat / 2) = x by omega] at this
  · simp only [kernelCallOk, bitrev_sym, vecAdd_sym, vecMul_sym, copybits_sym, copy_sym, sumLo2_sym, beq_self_eq_true, Bool.true_or, if_true, getD_zero,
      show ("pf_add_sx" == "pf_sum_lo2_sx") = false by decide, show ("pf_add_sx" == "pf_copy_sx") = false by decide, show ("pf_add_sx" == "pf_copybits_sx") = false by decide, show ("pf_add_sx" == "pf_bitrev_sx") = false by decide, Bool.false_eq_true, if_false] at h
    obtain ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩, a1, a2, a3, hr⟩ := twoCallOk_spec h
    refine ⟨⟨⟨q1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, q10⟩, a1, a2, a3⟩, hr⟩
    all_goals simp only [toNat_shr1]
    · exact q2
    · exact q3
    · exact q4
    · exact q5
    · exact q6
    · exact q7
    · exact q8
    · exact q9
  · simp only [kernelCallOk, bitrev_sym, vecAdd_sym, vecMul_sym, copybits_sym, copy_sym, sumLo2_sym, beq_self_eq_true, Bool.or_true, if_true, getD_zero,
      show ("pf_mul_sx" == "pf_sum_lo2_sx") = false by decide, show ("pf_mul_sx" == "pf_copy_sx") = false by decide, show ("pf_mul_sx" == "pf_copybits_sx") = false by decide, show ("pf_mul_sx" == "pf_bitrev_sx") = false by decide, Bool.false_eq_true, if_false] at h
    obtain ⟨⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩, a1, a2, a3, hr⟩ := twoCallOk_spec h
    refine ⟨⟨⟨q1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, q10⟩, a1, a2, a3⟩, hr⟩
    all_goals simp only [toNat_shr1]
    · exact q2
    · exact q3
    · exact q4
    · exact q5
    · exact q6
    · exact q7
    · exact q8
    · exact q9

/-! ## `execGF` is `execG` -/

theorem execGF_foreign (G : Nat → Bool) (prog : Program) (f top l : Nat) (g : Foreign)
    (args : List Operand) (rest : List Stmt) (e : FLoc) (m : FMem) :
    execGF G prog (f + 1) top (.call l (.foreign g) args :: rest) e m =
      if ((g.sem (args.map (·.valF e)) m.view).2.all (fun w => G w.1) &&
          kernelCallOk G g (args.map (·.valF e))) then
        execGF G prog f top rest (if g.result then e.set l (g.sem (args.map (·.valF e)) m.view).1 else e)
          (m.write (g.sem (args.map (·.valF e)) m.view).2)
      else none := rfl

theorem known_tail {s : Stmt} {rest : List Stmt} (h : ∀ g ∈ Stmt.foreignsOfL (s :: rest), KnownK g) :
    ∀ g ∈ Stmt.foreignsOfL rest, KnownK g :=
  fun g hg => h g (by simp only [Stmt.foreignsOfL, List.mem_append]; exact Or.inr hg)

theorem known_head {s : Stmt} {rest : List Stmt} (h : ∀ g ∈ Stmt.foreignsOfL (s :: rest), KnownK g) :
    ∀ g ∈ s.foreignsOf, KnownK g :=
  fun g hg => h g (by simp only [Stmt.foreignsOfL, List.mem_append]; exact Or.inl hg)

/-- **Where `execGF` has a result, `execG` has the same**, for a program whose C routines are
the ones `KnownK` names. -/
theorem execGF_execG (G : Nat → Bool) (P : Program)
    (hP : ∀ fn ∈ P, ∀ g ∈ Stmt.foreignsOfL fn.body, KnownK g) :
    ∀ f top ss (e : FLoc) (m : FMem) r e' m', (∀ g ∈ Stmt.foreignsOfL ss, KnownK g) →
      execGF G P f top ss e m = some (r, e', m') →
      execG G P f top ss e.get m.view = some (r, e'.get, m'.view) := by
  intro f
  induction f with
  | zero => intro top ss e m r e' m' _ h; simp [execGF] at h
  | succ f ih =>
  intro top ss e m r e' m' hk h
  cases ss with
  | nil => simp only [execGF, Option.some.injEq, Prod.mk.injEq] at h
           obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | cons s rest =>
  have hkt := known_tail hk
  have hkh := known_head hk
  cases s with
  | assign l rv =>
    simp only [execGF, Rvalue.evalGF_eq] at h; simp only [execG]
    cases hv : rv.evalG G e.get m.view top with
    | none => rw [hv] at h; simp at h
    | some v => rw [hv] at h; simp only; rw [← FLoc.get_set]; exact ih _ _ _ _ _ _ _ hkt h
  | store w p v =>
    simp only [execGF, Operand.valF_eq] at h; simp only [execG]
    split at h
    · rw [if_pos ‹_›, ← FMem.view_store]; exact ih _ _ _ _ _ _ _ hkt h
    · simp at h
  | call l c args =>
    cases c with
    | fn name =>
      simp only [execGF] at h; simp only [execG]
      cases hf : P.find? (·.name == name) with
      | none => rw [hf] at h; simp at h
      | some fn =>
      rw [hf] at h; simp only at h ⊢
      have hkf := hP fn (List.mem_of_find?_eq_some hf)
      split at h
      · simp at h
      next hna =>
      rw [execG_plain (by simpa using hna)]
      cases hc : execGF G P f (calleeTop top fn.locals (args.length - 6)) fn.body
          (args.map (·.valF e)).toArray m with
      | none => rw [hc] at h; simp at h
      | some y =>
      rw [hc] at h
      obtain ⟨r1, e1, m1⟩ := y
      have hc' := ih _ _ _ _ _ _ _ hkf hc
      rw [FLoc.get_args] at hc'
      rw [hc']
      cases r1 with
      | ret v => simp only at h ⊢; rw [← FLoc.get_set]; exact ih _ _ _ _ _ _ _ hkt h
      | abort => simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
                 obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩
      | _ => simp at h
    | foreign g =>
      have hg : KnownK g := hkh g (by simp [Stmt.foreignsOf])
      rw [execGF_foreign] at h
      rw [execG_foreign]
      have hargs : args.map (·.valF e) = args.map (·.val e.get) := by
        simp [Operand.valF_eq]
      rw [hargs] at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true] at hok
        obtain ⟨hpre, hrd⟩ := kernelCallOk_sound hg hok.2
        rw [if_pos ⟨hok.1, hpre, hrd⟩]
        have := ih _ _ _ _ _ _ _ hkt h
        rw [FMem.view_write] at this
        rw [← this]
        congr 1
        unfold Foreign.put
        split <;> simp [*, FLoc.get_set]
      · simp at h
  | cond o a b =>
    simp only [execGF, Operand.valF_eq] at h; simp only [execG]
    have hkb : ∀ g ∈ Stmt.foreignsOfL (if o.val e.get ≠ 0#32 then a else b), KnownK g := by
      intro g hg
      apply hkh g
      simp only [Stmt.foreignsOf, List.mem_append]
      split at hg
      · exact Or.inl hg
      · exact Or.inr hg
    cases hc : execGF G P f top (if o.val e.get ≠ 0#32 then a else b) e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    obtain ⟨r1, e1, m1⟩ := y
    rw [ih _ _ _ _ _ _ _ hkb hc]
    cases r1 with
    | done => exact ih _ _ _ _ _ _ _ hkt h
    | _ => simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
           obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩
  | block b =>
    simp only [execGF] at h; simp only [execG]
    have hkb : ∀ g ∈ Stmt.foreignsOfL b, KnownK g := fun g hg => hkh g (by simpa [Stmt.foreignsOf])
    cases hc : execGF G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    obtain ⟨r1, e1, m1⟩ := y
    rw [ih _ _ _ _ _ _ _ hkb hc]
    cases r1 with
    | done => exact ih _ _ _ _ _ _ _ hkt h
    | exit d => cases d with
      | zero => exact ih _ _ _ _ _ _ _ hkt h
      | succ d => simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
                  obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩
    | _ => simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
           obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩
  | loop b =>
    simp only [execGF] at h; simp only [execG]
    have hkb : ∀ g ∈ Stmt.foreignsOfL b, KnownK g := fun g hg => hkh g (by simpa [Stmt.foreignsOf])
    cases hc : execGF G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    obtain ⟨r1, e1, m1⟩ := y
    rw [ih _ _ _ _ _ _ _ hkb hc]
    cases r1 with
    | done => exact ih _ _ _ _ _ _ _ hk h
    | exit d => cases d with
      | zero => exact ih _ _ _ _ _ _ _ hk h
      | succ d => simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
                  obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩
    | _ => simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
           obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩
  | exit d => simp only [execGF, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | ret o => simp only [execGF, Option.some.injEq, Prod.mk.injEq] at h
             obtain ⟨rfl, rfl, rfl⟩ := h; simp [execG, Operand.valF_eq]
  | abort => simp only [execGF, Option.some.injEq, Prod.mk.injEq] at h
             obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- **The test's check is `execG`'s guard**: where the in-bounds test's `runsGF` holds for a call
of `name`, `execG` has a result for that call, with no locals set and memory `m`. -/
theorem runsGF_execG (G : Nat → Bool) (P : Program)
    (hP : ∀ fn ∈ P, ∀ g ∈ Stmt.foreignsOfL fn.body, KnownK g) (fuel : Nat) (name : String)
    (args : List Word) (m : Nat → Half) (h : runsGF G P fuel name args m = true) :
    ∃ x, execG G P fuel stackTop0 [.call 0 (.fn name) (args.map .const)] (fun _ => 0#32) m = some x := by
  unfold runsGF at h
  obtain ⟨⟨r, e', m'⟩, hx⟩ := Option.isSome_iff_exists.mp h
  have h0 : FLoc.get (#[] : FLoc) = fun _ => 0#32 := by
    funext i; simp [FLoc.get]
  have hm : FMem.view ⟨m, {}⟩ = m := by
    funext i; simp [FMem.view, FMem.get]
  have := execGF_execG G P hP fuel stackTop0 _ #[] ⟨m, {}⟩ r e' m'
    (by intro g hg; simp [Stmt.foreignsOfL, Stmt.foreignsOf] at hg) hx
  rw [h0, hm] at this
  exact ⟨_, this⟩

end Vspa.Backend.Mir
