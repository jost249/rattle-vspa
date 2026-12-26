/-
A run that stays in a piece of the program (docs/BACKEND.md).

`StepsIn.region`: let `body` be the program with nothing around one piece of it. If the ops of the piece jump into it only, make no call and
leave the address registers `xs` alone, then a run of `body` is one of the whole program, and it leaves `xs` as they were.
-/
import VspaModel.Backend.RunMem

namespace Vspa.Backend

/-- An op of a piece that starts at `lo`: it jumps to places from there on only, calls and returns nowhere, and does not write `xs`. -/
def Op.inPiece (lo : Nat) (xs : List A) (o : Op) : Bool :=
  (match o with
    | .jmp t | .jmpc _ t | .loopEnd t => Nat.ble lo t
    | .jsr _ | .rts | .jmpR _ | .jsrExt _ => false
    | _ => true) && xs.all fun x => !(o.dstA == some x)

/-- Control is in the piece, and goes nowhere else. -/
def St.InPiece (lo : Nat) (s : St) : Prop := lo ≤ s.pc ∧ ∀ k t, s.jump = some (k, t) → lo ≤ t

variable [Outs]

omit [Outs] in
theorem age_a (s : St) : (age s).a = s.a := by unfold age; rfl
omit [Outs] in
theorem age_jump (s : St) : (age s).jump = s.jump := by unfold age; rfl
omit [Outs] in
theorem age_pc (s : St) : (age s).pc = s.pc := by unfold age; rfl
omit [Outs] in
theorem write_jump (t : St) (d : G) (v : Word) (l : Nat) : (t.write d v l).jump = t.jump := by unfold St.write; split <;> rfl
omit [Outs] in
theorem write_pc (t : St) (d : G) (v : Word) (l : Nat) : (t.write d v l).pc = t.pc := by unfold St.write; split <;> rfl

omit [Outs] in
theorem exec_a (s t : St) (op : Op) (x : A) (h : op.dstA ≠ some x) : (exec s t op).a x = t.a x := by
  have hu : ∀ (d : A) (v : Word), some d ≠ some x → upd t.a d v x = t.a x := fun d v h => by
    unfold upd; rw [if_neg]; intro e; exact h (by rw [e])
  cases op <;> simp only [exec, Op.dstA] at h ⊢ <;>
    first
      | rfl
      | exact hu _ _ h
      | (rw [St.write_a]; done)
      | (split <;> first | rfl | (rw [St.write_a]; done) | (split <;> rfl))

omit [Outs] in
/-- An op of the piece jumps into it or nowhere. -/
theorem exec_jump {lo : Nat} {xs : List A} (s t : St) (op : Op) (h : op.inPiece lo xs = true) (hj : t.jump = none) :
    ∀ k g, (exec s t op).jump = some (k, g) → lo ≤ g := by
  intro k g
  have hn : t.jump = some (k, g) → lo ≤ g := fun e => by rw [hj] at e; cases e
  cases op <;> simp only [exec, Op.inPiece, Bool.and_eq_true, Nat.ble_eq, Bool.false_eq_true, false_and] at h ⊢ <;>
    first
      | exact hn
      | (rw [write_jump]; exact hn)
      | (intro e; cases e; exact h.1)
      | (split <;> first | exact hn | (rw [write_jump]; exact hn) | (intro e; cases e; exact h.1) |
          (split <;> first | exact hn | (intro e; cases e; exact h.1)))

omit [Outs] in
theorem exec_pc (s t : St) (op : Op) : (exec s t op).pc = t.pc := by
  cases op <;> simp only [exec] <;>
    first
      | rfl
      | (rw [write_pc]; done)
      | (split <;> first | rfl | (rw [write_pc]; done) | (split <;> rfl))

omit [Outs] in
theorem advance_in {lo : Nat} {s : St} (h : s.InPiece lo) : (advance s).InPiece lo ∧ (advance s).a = s.a := by
  obtain ⟨hp, hj⟩ := h
  unfold advance
  split
  · next t e => exact ⟨⟨hj _ _ e, fun _ _ h => by cases h⟩, rfl⟩
  · next k t _ e => exact ⟨⟨Nat.le_succ_of_le hp, fun _ _ h => by cases h; exact hj _ _ e⟩, rfl⟩
  · exact ⟨⟨Nat.le_succ_of_le hp, fun _ _ h => by cases h⟩, rfl⟩

section
variable {prog body : Array Op} {lo : Nat} {xs : List A}

omit [Outs] in
/-- `n` steps of the piece alone are at most `n` of the whole program. -/
theorem run_piece (hag : ∀ (i : Nat) (op : Op), lo ≤ i → body[i]? = some op → prog[i]? = some op)
    (hin : ∀ (i : Nat) (op : Op), body[i]? = some op → op.inPiece lo xs = true) :
    ∀ (n : Nat) (s : St), s.InPiece lo → ∃ m, m ≤ n ∧ (∀ f, run prog (m + f) s = run prog f (run body n s)) ∧
      (∀ i, i ≤ m → run prog i s = run body i s) ∧ (run body n s).InPiece lo ∧ ∀ x ∈ xs, (run body n s).a x = s.a x
  | 0, s, h => ⟨0, Nat.le_refl 0, fun f => by rw [Nat.zero_add]; rfl, fun i hi => by rw [Nat.le_zero.mp hi]; rfl, h, fun _ _ => rfl⟩
  | n + 1, s, h => by
    have stay : run body (n + 1) s = s → ∃ m, m ≤ n + 1 ∧ (∀ f, run prog (m + f) s = run prog f (run body (n + 1) s)) ∧
        (∀ i, i ≤ m → run prog i s = run body i s) ∧ (run body (n + 1) s).InPiece lo ∧ ∀ x ∈ xs, (run body (n + 1) s).a x = s.a x := fun e => by
      rw [e]
      exact ⟨0, Nat.zero_le _, fun f => by rw [Nat.zero_add], fun i hi => by rw [Nat.le_zero.mp hi]; rfl, h, fun _ _ => rfl⟩
    by_cases ht : s.trap = true
    · exact stay (by rw [run, if_pos ht])
    cases ho : body[s.pc]? with
    | none => exact stay (by rw [run, if_neg ht, ho])
    | some op =>
      have hop := hin _ _ ho
      have hb : ∀ p : Array Op, badJump p s op = false := fun p => by
        cases op <;> first | rfl | (simp [Op.inPiece] at hop)
      let u : St := let t := step { s with jump := none } op
        advance (match s.jump with | some j => { t with jump := some j } | none => t)
      have e1 : ∀ f, run body (f + 1) s = run body f u := fun f => by
        rw [run, if_neg ht, ho]; simp only [hb, Bool.false_eq_true, if_false]; rfl
      have e2 : ∀ f, run prog (f + 1) s = run prog f u := fun f => by
        rw [run, if_neg ht, hag _ _ h.1 ho]; simp only [hb, Bool.false_eq_true, if_false]; rfl
      have hxs : ∀ x ∈ xs, op.dstA ≠ some x := fun x hx e => by
        simp only [Op.inPiece, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hop
        exact hop.2 x hx e
      have hstep : (step { s with jump := none } op).pc = s.pc := (exec_pc _ _ _).trans (age_pc _)
      have hu : u.InPiece lo ∧ ∀ x ∈ xs, u.a x = s.a x := by
        have ha : ∀ x ∈ xs, (step { s with jump := none } op).a x = s.a x := fun x hx =>
          (exec_a _ _ op x (hxs x hx)).trans (congrFun (age_a _) x)
        show (advance _).InPiece lo ∧ ∀ x ∈ xs, (advance _).a x = _
        cases hj : s.jump with
        | none =>
          have := advance_in (lo := lo) (s := step { s with jump := none } op)
            ⟨by rw [hstep]; exact h.1, exec_jump _ _ op hop (age_jump _)⟩
          exact ⟨this.1, fun x hx => (congrFun this.2 x).trans (ha x hx)⟩
        | some j =>
          have := advance_in (lo := lo) (s := { step { s with jump := none } op with jump := some j })
            ⟨by show lo ≤ (step _ _).pc; rw [hstep]; exact h.1, fun k t e => h.2 k t (hj.trans e)⟩
          exact ⟨this.1, fun x hx => (congrFun this.2 x).trans (ha x hx)⟩
      obtain ⟨m, h1, h2, h3, h4, h5⟩ := run_piece hag hin n u hu.1
      rw [e1]
      refine ⟨m + 1, Nat.succ_le_succ h1, fun f => ?_, fun i hi => ?_, h4, fun x hx => (h5 x hx).trans (hu.2 x hx)⟩
      · rw [show m + 1 + f = (m + f) + 1 by omega, e2]; exact h2 f
      · cases i with
        | zero => rfl
        | succ i => rw [e2, e1]; exact h3 i (by omega)

/-- **A run of the piece alone is one of the whole program**, and leaves the registers `xs` as they were. -/
theorem StepsIn.region {R : Nat → Prop} {H : String → Nat → Prop} {ks : List (String × (St → St))}
    (hag : ∀ (i : Nat) (op : Op), lo ≤ i → body[i]? = some op → prog[i]? = some op) (hin : ∀ (i : Nat) (op : Op), body[i]? = some op → op.inPiece lo xs = true)
    {s t : St} (h : StepsIn R H body ks s t) : s.InPiece lo → StepsIn R H prog ks s t ∧ t.InPiece lo ∧ ∀ x ∈ xs, t.a x = s.a x := by
  induction h with
  | refl s => exact fun h => ⟨.refl _, h, fun _ _ => rfl⟩
  | @run s u t j hj hm _ ih =>
    intro h
    have hu : u = Backend.run body j s := (hj 0).symm
    obtain ⟨m, h1, h2, h3, h4, h5⟩ := run_piece hag hin j s h
    rw [← hu] at h2 h4 h5
    obtain ⟨i1, i2, i3⟩ := ih h4
    exact ⟨.run m h2 (fun i hi => by rw [h3 i hi]; exact hm i (by omega)) i1, i2, fun x hx => (i3 x hx).trans (h5 x hx)⟩
  | hop htr hop hk _ _ _ => exact fun _ => by have := hin _ _ hop; simp [Op.inPiece] at this

end

end Vspa.Backend
