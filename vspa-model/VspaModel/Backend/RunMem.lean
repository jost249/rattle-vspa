/-
Memory at every step of a run, for the leaves of `StepsIn`: code that stores nothing leaves it as it is, and straight code with one
store has only two memories, the first and the last. So what is known of the memory at the end of such code holds all the way.
-/
import VspaModel.Backend.TranslationStmts

variable [Vspa.Backend.Outs]

namespace Vspa.Backend

omit [Vspa.Backend.Outs] in
/-- Memory after an op that stores nothing, a jump too. -/
theorem step_stores {op : Op} (h : op.stores = false) (s : St) : (step s op).mem = s.mem := by
  have ha : (age s).mem = s.mem := (age_fields s).1
  cases op <;> simp [Op.stores] at h <;> simp only [step, exec] <;> (repeat' split) <;> first
    | exact ha
    | exact (write_fields _ _ _ _).1.trans ha

omit [Vspa.Backend.Outs] in
theorem advance_mem (s : St) : (advance s).mem = s.mem := by unfold advance; split <;> rfl

/-- No op of the list writes memory. -/
def noPut (ops : List Op) : Bool := ops.all fun o => !o.stores

omit [Vspa.Backend.Outs] in
theorem noPut_append {xs ys : List Op} : noPut (xs ++ ys) = true ↔ noPut xs = true ∧ noPut ys = true := by
  simp [noPut, List.all_append]

omit [Vspa.Backend.Outs] in
theorem noPut_of {ops : List Op} (h : ∀ op ∈ ops, op.stores = false) : noPut ops = true :=
  List.all_eq_true.mpr fun o ho => by rw [h o ho]; rfl

/-- At most one op of the list writes memory. -/
def onePut : List Op → Bool
  | [] => true
  | op :: ops => if op.stores then noPut ops else onePut ops

omit [Vspa.Backend.Outs] in
theorem runOps_stores : ∀ (ops : List Op) (s : St), noPut ops = true → (runOps ops s).mem = s.mem
  | [], _, _ => rfl
  | op :: ops, s, h => by
    simp only [noPut, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact (runOps_stores ops _ h.2).trans (step_stores h.1 s)

omit [Vspa.Backend.Outs] in
theorem all_take {ops : List Op} {p : Op → Bool} (h : ops.all p = true) (k : Nat) : (ops.take k).all p = true :=
  List.all_eq_true.mpr fun o ho => List.all_eq_true.mp h o (List.mem_of_mem_take ho)

omit [Vspa.Backend.Outs] in
/-- On the way through code with one store, memory is that of the start or that of the end. -/
theorem onePut_mem : ∀ (ops : List Op) (s : St), onePut ops = true → ∀ k,
    (runOps (ops.take k) s).mem = s.mem ∨ (runOps (ops.take k) s).mem = (runOps ops s).mem
  | [], _, _, k => by rw [List.take_nil]; exact .inl rfl
  | op :: ops, s, h, 0 => .inl rfl
  | op :: ops, s, h, k + 1 => by
    rw [List.take_succ_cons]
    show (runOps (ops.take k) (step s op)).mem = _ ∨ _ = (runOps ops (step s op)).mem
    unfold onePut at h
    split at h
    · right; show (runOps (ops.take k) (step s op)).mem = _; rw [runOps_stores _ _ (all_take h k), runOps_stores _ _ h]
    · next hp => 
      have hp : op.stores = false := by simpa using hp
      have := onePut_mem ops (step s op) h k
      rwa [step_stores hp] at this

omit [Vspa.Backend.Outs] in
theorem onePut_of_all {ops : List Op} (h : noPut ops = true) : onePut ops = true := by
  induction ops with
  | nil => rfl
  | cons o os ih =>
    simp only [noPut, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    unfold onePut; rw [h.1]; exact ih h.2

omit [Vspa.Backend.Outs] in
/-- Code without a store, then code with one. -/
theorem onePut_append {xs ys : List Op} (h : noPut xs = true) (h' : onePut ys = true) : onePut (xs ++ ys) = true := by
  induction xs with
  | nil => exact h'
  | cons o os ih =>
    simp only [noPut, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    show onePut (o :: (os ++ ys)) = true
    unfold onePut; rw [h.1]; exact ih h.2

/-! ## Runs -/

omit [Vspa.Backend.Outs] in
theorem run_trap {prog : Array Op} {s : St} (h : s.trap = true) : ∀ f, run prog f s = s
  | 0 => rfl
  | f + 1 => by simp [run, h]

omit [Vspa.Backend.Outs] in
theorem run_plus (prog : Array Op) : ∀ (i j : Nat) (s : St), run prog (i + j) s = run prog j (run prog i s)
  | 0, j, s => by rw [Nat.zero_add]; rfl
  | i + 1, j, s => by
    rw [show i + 1 + j = (i + j) + 1 by omega]
    by_cases ht : s.trap = true
    · rw [run_trap ht, run_trap ht, run_trap ht]
    · cases ho : prog[s.pc]? with
      | none =>
        have : ∀ f, run prog f s = s := fun f => by cases f <;> simp [run, ho]
        rw [this, this, this]
      | some op =>
        by_cases hb : badJump prog s op = true
        · have h1 : ∀ f, run prog (f + 1) s = stopped prog s := fun f => by
            rw [run, if_neg ht, ho]; exact if_pos hb
          rw [h1, h1, run_trap rfl]
        · simp only [run, ht, ho, hb, Bool.false_eq_true, if_false]
          exact run_plus prog i j _

section
variable {R : Nat → Prop} {H : String → Nat → Prop} {prog : Array Op} {ks : List (String × (St → St))}

/-- **Straight code**, from what is known of memory after each of its parts. -/
theorem StepsIn.seg {ops : List Op} {at_ : Nat} (hP : Placed prog at_ ops) (hs : ∀ op ∈ ops, op.straight) {s : St}
    (hpc : s.pc = at_) (hj : s.jump = none) (ht : s.trap = false) (hm : ∀ k, k ≤ ops.length → SameOut R s.mem (runOps (ops.take k) s).mem) :
    StepsIn R H prog ks s { runOps ops s with pc := at_ + ops.length } :=
  .ofRun _ (run_seg prog ops at_ hP hs s hpc hj ht) fun i hi => by
    have h1 := run_seg prog (ops.take i) at_ (fun j hj => by
      rw [List.length_take] at hj; rw [hP j (by omega), List.getElem_take]) (fun op h => hs op (List.mem_of_mem_take h)) s hpc hj ht 0
    rw [List.length_take, Nat.min_eq_left hi] at h1
    rw [show Backend.run prog i s = _ from h1]
    exact hm i hi

/-- Straight code with one store at most, from what is known of memory at its end. -/
theorem StepsIn.seg1 {ops : List Op} {at_ : Nat} (hP : Placed prog at_ ops) (hs : ∀ op ∈ ops, op.straight) {s : St}
    (hpc : s.pc = at_) (hj : s.jump = none) (ht : s.trap = false) (h1 : onePut ops = true) (hm : SameOut R s.mem (runOps ops s).mem) :
    StepsIn R H prog ks s { runOps ops s with pc := at_ + ops.length } :=
  .seg hP hs hpc hj ht fun k _ => (onePut_mem ops s h1 k).elim .of_eq fun h => h ▸ hm

/-- Straight code without a store. -/
theorem StepsIn.seg0 {ops : List Op} {at_ : Nat} (hP : Placed prog at_ ops) (hs : ∀ op ∈ ops, op.straight) {s : St}
    (hpc : s.pc = at_) (hj : s.jump = none) (ht : s.trap = false) (h0 : noPut ops = true) :
    StepsIn R H prog ks s { runOps ops s with pc := at_ + ops.length } :=
  .seg hP hs hpc hj ht fun k _ => .of_eq (runOps_stores _ _ (all_take h0 k))

omit [Vspa.Backend.Outs] in
/-- A step at an op without a store. -/
theorem run_stores : ∀ (i : Nat) (s : St), (∀ k, k < i → ∀ o, prog[(run prog k s).pc]? = some o → o.stores = false) → (run prog i s).mem = s.mem
  | 0, _, _ => rfl
  | i + 1, s, h => by
    by_cases ht : s.trap = true
    · rw [show run prog (i + 1) s = s by simp [run, ht]]
    cases ho : prog[s.pc]? with
    | none => rw [show run prog (i + 1) s = s by simp [run, ho]]
    | some o =>
      have hp := h 0 (by omega) o ho
      by_cases hb : badJump prog s o = true
      · rw [show run prog (i + 1) s = stopped prog s by rw [run]; simp only [ht, Bool.false_eq_true, if_false, ho, hb, if_true]]; rfl
      · obtain ⟨u, hu, hum⟩ : ∃ u, (∀ f, run prog (f + 1) s = run prog f u) ∧ u.mem = s.mem := by
          refine ⟨advance (match s.jump with
            | some j => { step { s with jump := none } o with jump := some j }
            | none => step { s with jump := none } o), fun f => by
              rw [run]; simp only [ht, Bool.false_eq_true, if_false, ho, hb]; rfl, ?_⟩
          rw [advance_mem]; split <;> exact step_stores hp _
        rw [hu, run_stores i u fun k hk o' ho' => h (k + 1) (by omega) o' (by rw [hu]; exact ho'), hum]

/-- An op that may jump. -/
def Op.jumps : Op → Bool
  | .jmp _ | .jmpc _ _ | .jmpR _ => true
  | _ => false

omit [Vspa.Backend.Outs] in
/-- A jump and its two delay ops store nothing. -/
theorem jump_mem {s : St} {c : Nat} {op : Op} (hc : s.pc = c) (h0 : prog[c]? = some op) (h1 : prog[c + 1]? = some .nop)
    (h2 : prog[c + 2]? = some .nop) (hl : op.jumps = true) (hj : s.jump = none) (ht : s.trap = false) (i : Nat) (hi : i ≤ 3) :
    (run prog i s).mem = s.mem := by
  have hop : op.stores = false := by cases op <;> simp_all [Op.jumps, Op.stores]
  have hl : (∃ t, op = .jmp t) ∨ (∃ x t, op = .jmpc x t) ∨ (∃ r, op = .jmpR r) := by cases op <;> simp_all [Op.jumps]
  refine run_stores i s fun k hk o ho => ?_
  by_cases hb : badJump prog s op = true
  · -- the run stops at once
    have e : ∀ j, Backend.run prog (j + 1) s = stopped prog s := fun j => by
      rw [Backend.run]; simp only [ht, Bool.false_eq_true, if_false, hc, h0, hb, if_true]
    cases k with
    | zero => rw [show Backend.run prog 0 s = s from rfl, hc, h0] at ho; cases ho; exact hop
    | succ k => rw [e, show (stopped prog s).pc = prog.size + 1 from rfl, Array.getElem?_eq_none (by omega)] at ho; cases ho
  have hb : badJump prog s op = false := by simpa using hb
  match k, hk with
  | 0, _ => rw [show Backend.run prog 0 s = s from rfl, hc, h0] at ho; cases ho; exact hop
  | 1, _ =>
    have : (Backend.run prog 1 s).pc = c + 1 := by
      rw [run_one prog s op 0 ht (by rw [hc]; exact h0) hj hb, show ∀ x, Backend.run prog 0 x = x from fun _ => rfl]
      rcases hl with ⟨t, rfl⟩ | ⟨x, t, rfl⟩ | ⟨r, rfl⟩ <;> simp only [step, exec] <;> (try split) <;>
        simp [advance, (age_fields s).2.2.2.pc, (age_fields s).2.2.2.jump, hj, hc]
    rw [this, h1] at ho; cases ho; rfl
  | 2, _ =>
    have : (Backend.run prog 2 s).pc = c + 2 := by
      rw [run_one prog s op 1 ht (by rw [hc]; exact h0) hj hb]
      rcases hl with ⟨t, rfl⟩ | ⟨x, t, rfl⟩ | ⟨r, rfl⟩ <;> simp only [step, exec] <;> (try split) <;>
        simp [Backend.run, step, exec, advance, (age_fields _).2.2.2.pc, (age_fields _).2.2.2.jump, (age_fields _).2.2.2.trap, hj, hc, ht, h1]
    rw [this, h2] at ho; cases ho; rfl
  | k + 3, hk => exact absurd hk (by omega)

/-- A store at an address relative to `sp`, in `R`. -/
def SpPut (R : Nat → Prop) (sp : Nat) (op : Op) : Prop :=
  op.stores = true → ∃ k r, (op = .stSp k r ∧ ∀ h, h - h % 2 = sp - k - (sp - k) % 2 → R h) ∨
    (op = .stSpUp k r ∧ ∀ h, h - h % 2 = sp + k - (sp + k) % 2 → R h)

omit [Vspa.Backend.Outs] in
/-- **Code that stores at addresses relative to a fixed `sp`** writes in `R` at every step, if these are in `R`. -/
theorem spPuts_mem : ∀ (ops : List Op) (s : St), (∀ op ∈ ops, op.straight ∧ op.movesSp = false ∧ SpPut R s.sp.toNat op) →
    ∀ k, SameOut R s.mem (runOps (ops.take k) s).mem
  | [], _, _, k => by rw [List.take_nil]; exact .refl _
  | op :: ops, s, h, 0 => .refl _
  | op :: ops, s, h, k + 1 => by
    obtain ⟨h1, h2, h3⟩ := h op (List.mem_cons_self ..)
    have hsp := step_sp s op h2 h1
    rw [List.take_succ_cons]
    refine .trans ?_ (spPuts_mem ops (step s op) (fun o ho => by rw [hsp]; exact h o (List.mem_cons_of_mem _ ho)) k)
    cases hs : op.stores with
    | false => exact .of_eq (step_stores hs s)
    | true =>
      intro x hx
      have ha : (age s).mem = s.mem := (age_fields s).1
      obtain ⟨k, r, ⟨rfl, hR⟩ | ⟨rfl, hR⟩⟩ := h3 hs
      · show writeWord (age s).mem _ _ x = _
        rw [Mir.writeWord_other _ _ _ _ fun e => hx (hR x e), ha]
      · show writeWord (age s).mem _ _ x = _
        rw [Mir.writeWord_other _ _ _ _ fun e => hx (hR x e), ha]

/-- **A jump and its two delay ops.** -/
theorem StepsIn.jump3 {s t : St} {c : Nat} {op : Op} (hc : s.pc = c) (h0 : prog[c]? = some op) (h1 : prog[c + 1]? = some .nop)
    (h2 : prog[c + 2]? = some .nop) (hl : op.jumps = true) (hj : s.jump = none) (ht : s.trap = false)
    (h : ∀ f, Backend.run prog (f + 3) s = Backend.run prog f t) : StepsIn R H prog ks s t :=
  .ofRun 3 (fun f => by rw [Nat.add_comm]; exact h f) fun i hi => .of_eq (jump_mem hc h0 h1 h2 hl hj ht i hi)

omit [Vspa.Backend.Outs] in
/-- The same for `rts` with a return address. -/
theorem rts_mem {s : St} {c r : Nat} {rest : List Nat} (hc : s.pc = c) (h0 : prog[c]? = some .rts) (h1 : prog[c + 1]? = some .nop)
    (h2 : prog[c + 2]? = some .nop) (hj : s.jump = none) (ht : s.trap = false) (hrs : s.rs = r :: rest) (i : Nat) (hi : i ≤ 3) :
    (run prog i s).mem = s.mem := by
  refine run_stores i s fun k hk o ho => ?_
  match k, hk with
  | 0, _ => rw [show run prog 0 s = s from rfl, hc, h0] at ho; cases ho; rfl
  | 1, _ =>
    have : (run prog 1 s).pc = c + 1 := by
      rw [run_one prog s .rts 0 ht (by rw [hc]; exact h0) hj rfl, show ∀ x, run prog 0 x = x from fun _ => rfl]
      simp [step, exec, hrs, advance, (age_fields s).2.2.2.pc, hc]
    rw [this, h1] at ho; cases ho; rfl
  | 2, _ =>
    have : (run prog 2 s).pc = c + 2 := by
      rw [run_one prog s .rts 1 ht (by rw [hc]; exact h0) hj rfl]
      simp [run, step, exec, hrs, advance, (age_fields _).2.2.2.pc, (age_fields _).2.2.2.jump, (age_fields _).2.2.2.trap, hc, ht, h1]
    rw [this, h2] at ho; cases ho; rfl
  | k + 3, hk => exact absurd hk (by omega)

theorem StepsIn.rts3 {s t : St} {c r : Nat} {rest : List Nat} (hc : s.pc = c) (h0 : prog[c]? = some .rts) (h1 : prog[c + 1]? = some .nop)
    (h2 : prog[c + 2]? = some .nop) (hj : s.jump = none) (ht : s.trap = false) (hrs : s.rs = r :: rest)
    (h : ∀ f, Backend.run prog (f + 3) s = Backend.run prog f t) : StepsIn R H prog ks s t :=
  .ofRun 3 (fun f => by rw [Nat.add_comm]; exact h f) fun i hi => .of_eq (rts_mem hc h0 h1 h2 hj ht hrs i hi)

/-- **Every op of the straight code writes in `R`**, on the way from `s`. -/
def Puts (R : Nat → Prop) (ops : List Op) (s : St) : Prop := ∀ k, SameOut R s.mem (runOps (ops.take k) s).mem

omit [Vspa.Backend.Outs] in
theorem Puts.append {xs ys : List Op} {s : St} (h1 : Puts R xs s) (h2 : Puts R ys (runOps xs s)) : Puts R (xs ++ ys) s := fun k => by
  rw [List.take_append, runOps_append]
  rcases Nat.le_total k xs.length with h | h
  · rw [Nat.sub_eq_zero_of_le h, List.take_zero]; exact h1 k
  · have h3 := h1 xs.length
    rw [List.take_of_length_le h]; rw [List.take_length] at h3
    exact h3.trans (h2 _)

omit [Vspa.Backend.Outs] in
theorem Puts.no {ops : List Op} {s : St} (h : noPut ops = true) : Puts R ops s := fun k => .of_eq (runOps_stores _ _ (all_take h k))

/-- **Straight code without a store, then a jump.** -/
theorem StepsIn.segJump {pre : List Op} {op : Op} {c n : Nat} {s t : St} (hP : Placed prog c (pre ++ [op, .nop, .nop]))
    (hs : ∀ op ∈ pre, op.straight) (h0 : noPut pre = true) (hl : op.jumps = true)
    (hc : s.pc = c) (hj : s.jump = none) (ht : s.trap = false) (hn : n = pre.length + 3)
    (h : ∀ f, Backend.run prog (n + f) s = Backend.run prog f t) : StepsIn R H prog ks s t := by
  subst hn
  refine .ofRun _ h fun i hi => ?_
  have seg : ∀ i, i ≤ pre.length → Backend.run prog i s = { runOps (pre.take i) s with pc := c + i } := fun i hi => by
    have h1 := run_seg prog (pre.take i) c (fun j hj => by
      rw [List.length_take] at hj; rw [hP.left j (by omega), List.getElem_take]) (fun op h => hs op (List.mem_of_mem_take h)) s hc hj ht 0
    rw [List.length_take, Nat.min_eq_left hi] at h1; exact h1
  have m0 : ∀ i, (runOps (pre.take i) s).mem = s.mem := fun i => runOps_stores _ _ (all_take h0 i)
  rcases Nat.le_total i pre.length with q | q
  · rw [seg i q]; exact .of_eq (m0 i)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le q
    have hk := runOps_keeps (pre.take pre.length) s fun op h => hs op (List.mem_of_mem_take h)
    have h3 := hP.right
    have hm := jump_mem (prog := prog) (s := { runOps (pre.take pre.length) s with pc := c + pre.length }) (op := op) rfl (by simpa using h3 0 (by simp))
      (by simpa [Nat.add_assoc] using h3 1 (by simp)) (by simpa [Nat.add_assoc] using h3 2 (by simp)) hl (hk.jump.trans hj) (hk.trap.trans ht) d (by omega)
    rw [run_plus, seg _ (Nat.le_refl _), hm]
    exact .of_eq (m0 _)

end

end Vspa.Backend
