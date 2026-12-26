/-
The body of a hardware loop on the scalar machine (docs/PACK.md). The proofs of statements speak of
runs with the loop counter at 0. The body is straight code with a `loopEnd` behind it, which stops the machine at
counter 0, so such a run cannot go past it (`lift_lc`): it is the run with any other counter as well.
-/
import VspaModel.Backend.TranslationStmts
import VspaModel.Backend.PanicRun

variable [Vspa.Backend.Outs]

namespace Vspa.Backend

/-! ## The counter and straight code -/

omit [Vspa.Backend.Outs] in
theorem step_lc (s : St) (op : Op) (h : op.straight) (L : Nat) : step { s with lc := L } op = { step s op with lc := L } := by
  have hw : ∀ (d : G) (v : Word) (n : Nat), St.write { age s with lc := L } d v n = { (age s).write d v n with lc := L } := by
    intro d v n; unfold St.write; split <;> rfl
  cases op with
  | mvc c d r =>
    simp only [step, exec]
    split
    · exact hw _ _ _
    · rfl
  | mvci c d v =>
    simp only [step, exec]
    split
    · exact hw _ _ _
    · rfl
  | aluc c o d x y =>
    simp only [step, exec]
    split
    · exact hw _ _ _
    · rfl
  | aluci c o d x v =>
    simp only [step, exec]
    split
    · exact hw _ _ _
    · rfl
  | ldPost d b k => exact congrArg (fun t : St => { t with a := upd t.a b (stepA (s.a b) k) }) (hw _ _ _)
  | ldhPost d b k => exact congrArg (fun t : St => { t with a := upd t.a b (stepA (s.a b) k) }) (hw _ _ _)
  | ldhsPost d b k => exact congrArg (fun t : St => { t with a := upd t.a b (stepA (s.a b) k) }) (hw _ _ _)
  | _ => first | exact hw _ _ _ | rfl | exact absurd h (by simp [Op.straight])

omit [Vspa.Backend.Outs] in
theorem runOps_lc : ∀ (ops : List Op) (_ : ∀ op ∈ ops, op.straight) (s : St) (L : Nat),
    runOps ops { s with lc := L } = { runOps ops s with lc := L }
  | [], _, _, _ => rfl
  | op :: ops, h, s, L => by
    rw [runOps, runOps, step_lc s op (h op (by simp)), runOps_lc ops (fun o ho => h o (by simp [ho]))]

/-! ## Runs -/

omit [Vspa.Backend.Outs] in
theorem Placed.take {prog : Array Op} {p : Nat} {ops : List Op} (h : Placed prog p ops) (k : Nat) : Placed prog p (ops.take k) :=
  fun i hi => by
    rw [List.length_take] at hi
    rw [h i (by omega), List.getElem_take]

section
variable {prog : Array Op} {ks : List (String × (St → St))} {B tgt : Nat} {ops : List Op}

omit [Vspa.Backend.Outs] in
/-- `set.loop gR` and the gap behind it. -/
theorem run_setLoop (s : St) (p f : Nat) (r : G) (hpc : s.pc = p) (h0 : prog[p]? = some (.setLoop r)) (h1 : prog[p + 1]? = some .nop)
    (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false) (h2 : 0 < (s.g r).toNat) (h3 : (s.g r).toNat ≤ 65536) :
    run prog (f + 2) s = run prog f { s with pc := p + 2, lc := (s.g r).toNat } := by
  obtain ⟨hp, hf⟩ := hq
  obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap, lc⟩ := s
  simp only at hpc hp hf hj ht h2 h3; subst hpc hp hf hj ht
  simp [run, advance, step, exec, age, h0, h1, h2, h3]

omit [Vspa.Backend.Outs] in
theorem setLoop_mem {R : Nat → Prop} {s : St} {p : Nat} {r : G} (hpc : s.pc = p) (h0 : prog[p]? = some (.setLoop r)) (h1 : prog[p + 1]? = some .nop)
    (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false) (h2 : 0 < (s.g r).toNat) (h3 : (s.g r).toNat ≤ 65536) (i : Nat) (hi : i ≤ 2) :
    SameOut R s.mem (run prog i s).mem := by
  refine .of_eq (run_stores i s fun k hk o ho => ?_)
  have h4 : (run prog 1 s).pc = p + 1 := by
    obtain ⟨hp, hf⟩ := hq
    obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap, lc⟩ := s
    simp only at hpc hp hf hj ht h2 h3; subst hpc hp hf hj ht
    simp [run, advance, step, exec, age, h0, h2, h3]
  match k, hk with
  | 0, _ => rw [show run prog 0 s = s from rfl, hpc, h0] at ho; cases ho; rfl
  | 1, _ => rw [h4, h1] at ho; cases ho; rfl
  | k + 2, hk => exact absurd hk (by omega)

omit [Vspa.Backend.Outs] in
/-- The loop's end: back, or on. -/
theorem run_loopEnd (s : St) (p f : Nat) (hpc : s.pc = p) (h0 : prog[p]? = some (.loopEnd tgt))
    (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false) (hl : 0 < s.lc) :
    run prog (f + 1) s = run prog f { s with pc := if s.lc = 1 then p + 1 else tgt, lc := s.lc - 1 } := by
  obtain ⟨hp, hf⟩ := hq
  obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap, lc⟩ := s
  simp only at hpc hp hf hj ht hl; subst hpc hp hf hj ht
  have h1 : lc ≠ 0 := by omega
  by_cases h2 : lc = 1
  · subst h2; simp [run, advance, step, exec, age, h0]
  · simp [run, advance, step, exec, age, h0, h1, h2]

/-- **A run through the loop's body with the counter at 0 is one with every counter.** -/
theorem lift_lc (hP : Placed prog B ops) (hs : ∀ op ∈ ops, op.straight) (he : prog[B + ops.length]? = some (.loopEnd tgt)) {s : St}
    (hpc : s.pc = B) (hj : s.jump = none) (ht : s.trap = false) {R : Nat → Prop} {H : String → Nat → Prop} {u : St}
    (h : StepsIn R H prog ks { s with lc := 0 } u) (hu : u.trap = false) : StepsIn R H prog ks s { u with lc := s.lc } := by
  -- the run up to op `k`, and the stop at the loop's end
  have hk : ∀ (L k : Nat), k ≤ ops.length → run prog k { s with lc := L } =
      { runOps (ops.take k) { s with lc := L } with pc := B + k } := fun L k h => by
    have h1 := run_seg prog (ops.take k) B (hP.take k) (fun op h => hs op (List.mem_of_mem_take h)) { s with lc := L } hpc hj ht 0
    rw [List.length_take, Nat.min_eq_left h] at h1; exact h1
  have hstop : (run prog (ops.length + 1) { s with lc := 0 }).trap = true ∧
      (run prog (ops.length + 1) { s with lc := 0 }).pc = B + ops.length + 1 := by
    rw [run_plus, hk 0 _ (Nat.le_refl _), List.take_length]
    have hK := runOps_keeps ops { s with lc := 0 } hs
    have h1 : (runOps ops { s with lc := 0 }).trap = false := hK.trap.trans ht
    have h2 : (runOps ops { s with lc := 0 }).jump = none := hK.jump.trans hj
    have h3 : (runOps ops { s with lc := 0 }).lc = 0 := hK.lc
    simp [run, advance, step, exec, age, he, h1, h2, h3]
  have hafter : ∀ j, ops.length < j → run prog j { s with lc := 0 } = run prog (ops.length + 1) { s with lc := 0 } := fun j hj => by
    rw [show j = ops.length + 1 + (j - (ops.length + 1)) by omega, run_plus, run_trap hstop.1]
  have hbefore : ∀ j, j ≤ ops.length → (run prog j { s with lc := 0 }).trap = false := fun j h => by
    rw [hk 0 j h]
    exact (runOps_keeps (ops.take j) { s with lc := 0 } (fun op h => hs op (List.mem_of_mem_take h))).trap.trans ht
  have hall : ∀ {x u : St}, StepsIn R H prog ks x u → ∀ i, x = run prog i { s with lc := 0 } → ∃ j, u = run prog j { s with lc := 0 } ∧
      ∀ k, i ≤ k → k ≤ j → SameOut R x.mem (run prog k { s with lc := 0 }).mem := by
    intro x u h
    induction h with
    | refl x => exact fun i hx => ⟨i, hx, fun k h1 h2 => by rw [show k = i by omega, ← hx]; exact .refl _⟩
    | @run x v u j hj hm _ ih =>
      intro i hx
      have e : v = run prog (i + j) { s with lc := 0 } := by rw [run_plus, ← hx]; exact (hj 0).symm
      obtain ⟨j', h1, h2⟩ := ih (i + j) e
      have h3 : ∀ k, i ≤ k → k ≤ i + j → SameOut R x.mem (run prog k { s with lc := 0 }).mem := fun k k1 k2 => by
        have := hm (k - i) (by omega)
        rwa [show run prog (k - i) x = run prog k { s with lc := 0 } by rw [hx, ← run_plus, show i + (k - i) = k by omega]] at this
      refine ⟨j', h1, fun k k1 k2 => ?_⟩
      rcases Nat.le_total k (i + j) with q | q
      · exact h3 k k1 q
      · exact (by have := h3 (i + j) (by omega) (Nat.le_refl _); rwa [← e] at this : SameOut R x.mem v.mem).trans (h2 k q k2)
    | hop htr hop _ _ _ _ =>
      intro i hx
      exfalso
      rcases Nat.lt_or_ge ops.length i with h | h
      · rw [hafter i h] at hx
        rw [hx, hstop.2, Nat.add_sub_cancel, he] at hop; cases hop
      · rw [hx, hbefore i h] at htr; cases htr
  obtain ⟨j, rfl, hW⟩ := hall h 0 rfl
  rcases Nat.lt_or_ge ops.length j with h | h
  · rw [hafter j h, hstop.1] at hu; cases hu
  refine StepsIn.ofRun j (fun f => ?_) fun k hk' => ?_
  rotate_left
  · have h1 := hW k (Nat.zero_le _) hk'
    rw [hk 0 k (by omega), runOps_lc _ (fun op h => hs op (List.mem_of_mem_take h))] at h1
    rw [show run prog k s = _ from hk s.lc k (by omega), runOps_lc _ (fun op h => hs op (List.mem_of_mem_take h))]
    exact h1
  have hst : ∀ op ∈ ops.take j, op.straight := fun op h => hs op (List.mem_of_mem_take h)
  rw [run_plus, hk 0 j h, runOps_lc _ hst, show run prog j s = _ from hk s.lc j h, runOps_lc _ hst]

end

end Vspa.Backend
