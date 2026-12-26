/-
The words of a function's stack arrays (docs/TRANSLATION.md): the frame words of the locals that its body does not name. The front end lays an array out
over such locals and takes the address of one of them.
-/
import VspaModel.Backend.Live

namespace Vspa.Backend.Mir

mutual
def Stmt.takesAddr : Stmt → Bool
  | .assign _ (.addrOf _) => true
  | .cond _ a b => Stmt.takesAddrL a || Stmt.takesAddrL b
  | .block b => Stmt.takesAddrL b
  | .loop b => Stmt.takesAddrL b
  | _ => false
def Stmt.takesAddrL : List Stmt → Bool
  | [] => false
  | s :: rest => s.takesAddr || Stmt.takesAddrL rest
end

def Operand.has (l : Nat) : Operand → Bool
  | .loc i => Nat.beq i l
  | .const _ => false

def Rvalue.has (l : Nat) : Rvalue → Bool
  | .use o | .unary _ o | .load _ o => o.has l
  | .binary _ a b | .elem a b | .elemH _ a b => a.has l || b.has l
  | .addrOf _ => false

mutual
/-- The statement reads or writes local `l`. `addrOf l` does not. -/
def Stmt.has (l : Nat) : Stmt → Bool
  | .assign d rv => Nat.beq d l || rv.has l
  | .store _ p v => p.has l || v.has l
  | .call d _ args => Nat.beq d l || args.any (·.has l)
  | .cond o a b => o.has l || Stmt.hasL l a || Stmt.hasL l b
  | .block b | .loop b => Stmt.hasL l b
  | .exit _ | .abort => false
  | .ret o => o.has l
def Stmt.hasL (l : Nat) : List Stmt → Bool
  | [] => false
  | s :: rest => s.has l || Stmt.hasL l rest
end

/-- Local `l` is a word that may belong to a stack array. -/
def Fn.isArr (g : Fn) (l : Nat) : Bool := Nat.ble g.params l && Nat.blt l g.locals && !Stmt.hasL l g.body

mutual
/-- The locals that `Stmt.has` speaks of, as a set: the checks compute with it. -/
def Stmt.names : Stmt → LSet
  | .assign d rv => LSet.one d ||| rv.uses
  | .store _ p v => p.uses ||| v.uses
  | .call d _ args => LSet.one d ||| usesL args
  | .cond o a b => o.uses ||| (Stmt.namesL a ||| Stmt.namesL b)
  | .block b | .loop b => Stmt.namesL b
  | .exit _ | .abort => 0
  | .ret o => o.uses
def Stmt.namesL : List Stmt → LSet
  | [] => 0
  | s :: rest => s.names ||| Stmt.namesL rest
end

theorem beq_one (d l : Nat) : (LSet.one d).has l = Nat.beq d l := by
  rw [LSet.has_one]
  cases h : Nat.beq d l with
  | true => exact decide_eq_true (Nat.eq_of_beq_eq_true h)
  | false => exact decide_eq_false (Nat.ne_of_beq_eq_false h)

theorem LSet.has_none (l : Nat) : LSet.has 0 l = false := Nat.zero_testBit l

theorem Operand.uses_has (o : Operand) (l : Nat) : o.uses.has l = o.has l := by
  cases o with
  | loc i => exact beq_one i l
  | const _ => exact LSet.has_none l

theorem Rvalue.uses_has (rv : Rvalue) (l : Nat) : rv.uses.has l = rv.has l := by
  cases rv <;> simp only [Rvalue.uses, Rvalue.has, LSet.has_or, Operand.uses_has, LSet.has_none]

theorem usesL_has (l : Nat) : ∀ os : List Operand, (usesL os).has l = os.any (·.has l)
  | [] => LSet.has_none l
  | o :: os => by simp only [usesL, LSet.has_or, Operand.uses_has, usesL_has l os, List.any_cons]

mutual
theorem Stmt.names_has (l : Nat) : ∀ s : Stmt, s.names.has l = s.has l
  | .assign d rv => by simp only [Stmt.names, Stmt.has, LSet.has_or, beq_one, Rvalue.uses_has]
  | .store _ p v => by simp only [Stmt.names, Stmt.has, LSet.has_or, Operand.uses_has]
  | .call d _ args => by simp only [Stmt.names, Stmt.has, LSet.has_or, beq_one, usesL_has]
  | .cond o a b => by simp only [Stmt.names, Stmt.has, LSet.has_or, Operand.uses_has, Stmt.namesL_has l a, Stmt.namesL_has l b, Bool.or_assoc]
  | .block b => by simp only [Stmt.names, Stmt.has, Stmt.namesL_has l b]
  | .loop b => by simp only [Stmt.names, Stmt.has, Stmt.namesL_has l b]
  | .exit _ => by simp only [Stmt.names, Stmt.has, LSet.has_none]
  | .abort => by simp only [Stmt.names, Stmt.has, LSet.has_none]
  | .ret o => by simp only [Stmt.names, Stmt.has, Operand.uses_has]
theorem Stmt.namesL_has (l : Nat) : ∀ ss : List Stmt, (Stmt.namesL ss).has l = Stmt.hasL l ss
  | [] => LSet.has_none l
  | s :: rest => by simp only [Stmt.namesL, Stmt.hasL, LSet.has_or, Stmt.names_has l s, Stmt.namesL_has l rest]
end

/-- The words of `isArr`, as a set. -/
def Fn.arrSet (g : Fn) : LSet := LSet.del (2 ^ g.locals - 1) (Stmt.namesL g.body ||| (2 ^ g.params - 1))

theorem Fn.arrSet_has (g : Fn) (l : Nat) : g.arrSet.has l = g.isArr l := by
  have low : ∀ n : Nat, LSet.has (2 ^ n - 1) l = Nat.blt l n := fun n => by
    unfold LSet.has; rw [Nat.testBit_two_pow_sub_one]
    cases h : Nat.blt l n with
    | true => exact decide_eq_true (Nat.blt_eq.mp h)
    | false => exact decide_eq_false fun h' => by rw [Nat.blt_eq.mpr h'] at h; cases h
  have hp : Nat.ble g.params l = !Nat.blt l g.params := by
    cases h : Nat.blt l g.params with
    | true => have := Nat.blt_eq.mp h; exact Bool.eq_false_iff.mpr fun h' => by have := Nat.ble_eq.mp h'; omega
    | false => exact Nat.ble_eq.mpr (Nat.le_of_not_lt fun h' => by rw [Nat.blt_eq.mpr h'] at h; cases h)
  simp only [Fn.arrSet, Fn.isArr, LSet.has_del, LSet.has_or, low, Stmt.namesL_has, hp]
  cases Nat.blt l g.locals <;> cases Nat.blt l g.params <;> cases Stmt.hasL l g.body <;> rfl

/-- Half-word `h` belongs to a stack array of `g`, whose frame ends at byte `top` (`frameAddr`). The last word of the address space
never does: the passes that copy lines need one word outside the guard. -/
def Fn.arrAt (g : Fn) (top h : Nat) : Bool :=
  Stmt.takesAddrL g.body && Nat.blt h (2 ^ 31 - 2) && (List.range g.locals).any fun l => g.isArr l && Nat.beq (h / 2) ((top - 4 * (l + 2)) / 4)

theorem Fn.arrAt_iff {g : Fn} {top h : Nat} : g.arrAt top h = true ↔
    Stmt.takesAddrL g.body = true ∧ h < 2 ^ 31 - 2 ∧ ∃ l, l < g.locals ∧ g.isArr l = true ∧ h / 2 = (top - 4 * (l + 2)) / 4 := by
  simp only [Fn.arrAt, Bool.and_eq_true, Nat.blt_eq, List.any_eq_true, List.mem_range, Nat.beq_eq, and_assoc]

/-- In the frame of a called function they are above the caller's frame. -/
theorem Fn.arrAt_above {g : Fn} {top k h : Nat} (hh : g.arrAt (calleeTop top g.locals k) h = true) : top ≤ 2 * h := by
  obtain ⟨-, -, l, hl, -, he⟩ := Fn.arrAt_iff.mp hh
  unfold calleeTop at he
  omega

theorem Fn.arrAt_plain {g : Fn} (hg : Stmt.takesAddrL g.body = false) (top : Nat) : g.arrAt top = fun _ => false := by
  funext h; simp [Fn.arrAt, hg]

/-! ## Passes and arrays

A pass rewrites a body without knowing which words belong to arrays. `Fn.keep` takes its result only where every word that may belong to
an array still may. -/

/-- `g'` has the frame of `g`, takes addresses if `g` does, and names no local that may be a word of an array of `g`. -/
def Fn.keeps (g g' : Fn) : Bool :=
  Nat.beq g'.locals g.locals && Nat.beq g'.params g.params &&
    match Stmt.takesAddrL g.body, Stmt.takesAddrL g'.body with
    | true, true => LSet.sub g.arrSet g'.arrSet
    | false, false => true
    | _, _ => false

/-- The rewritten function, or the old one. -/
def Fn.keep (g g' : Fn) : Fn := if g.keeps g' then { g' with name := g.name, params := g.params, locals := g.locals } else g

theorem Fn.keeps_spec {g g' : Fn} (h : g.keeps g' = true) : g'.locals = g.locals ∧ g'.params = g.params ∧
    Stmt.takesAddrL g'.body = Stmt.takesAddrL g.body ∧
    (Stmt.takesAddrL g.body = true → ∀ l, l < g.locals → g.isArr l = true → g'.isArr l = true) := by
  simp only [Fn.keeps, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  cases ha : Stmt.takesAddrL g.body <;> cases hb : Stmt.takesAddrL g'.body <;> rw [ha, hb] at h3 <;> simp only [] at h3
  · exact ⟨rfl, fun h => by simp at h⟩
  · simp at h3
  · simp at h3
  · refine ⟨rfl, fun _ l _ hg => ?_⟩
    rw [← Fn.arrSet_has] at hg ⊢
    exact LSet.sub_spec h3 hg

theorem Fn.keeps_arr {g g' : Fn} (h : g.keeps g' = true) {top x : Nat} (hx : g.arrAt top x = true) : g'.arrAt top x = true := by
  obtain ⟨h1, -, h3, h4⟩ := Fn.keeps_spec h
  obtain ⟨ha, h0, l, hl, hi, he⟩ := Fn.arrAt_iff.mp hx
  exact Fn.arrAt_iff.mpr ⟨h3.trans ha, h0, l, h1 ▸ hl, h4 ha l hl hi, he⟩

theorem Fn.keeps_self (g : Fn) : g.keeps g = true := by
  unfold Fn.keeps
  cases Stmt.takesAddrL g.body <;> simp [LSet.sub]

/-- What holds of the old function and of the rewritten one where it is taken, holds of the result. -/
theorem Fn.keep_cases {g g' : Fn} {C : Fn → Prop} (h1 : C g)
    (h2 : g.keeps g' = true → C { g' with name := g.name, params := g.params, locals := g.locals }) : C (g.keep g') := by
  unfold Fn.keep; split
  · exact h2 (by assumption)
  · exact h1

theorem Fn.keep_name (g g' : Fn) : (g.keep g').name = g.name := Fn.keep_cases (C := fun x => x.name = g.name) rfl fun _ => rfl
theorem Fn.keep_params (g g' : Fn) : (g.keep g').params = g.params := Fn.keep_cases (C := fun x => x.params = g.params) rfl fun _ => rfl
theorem Fn.keep_locals (g g' : Fn) : (g.keep g').locals = g.locals := Fn.keep_cases (C := fun x => x.locals = g.locals) rfl fun _ => rfl

theorem Fn.keeps_keep (g g' : Fn) : g.keeps (g.keep g') = true := by
  refine Fn.keep_cases (C := fun x => g.keeps x = true) (Fn.keeps_self g) fun h => ?_
  obtain ⟨h1, h2, h3, h4⟩ := Fn.keeps_spec h
  unfold Fn.keeps at h ⊢
  simp only [Bool.and_eq_true, Nat.beq_eq] at h ⊢
  refine ⟨⟨trivial, trivial⟩, ?_⟩
  have := h.2
  revert this
  simp only [Fn.arrSet, h1, h2]
  exact id

end Vspa.Backend.Mir
