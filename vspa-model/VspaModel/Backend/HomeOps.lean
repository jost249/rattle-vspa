/-
The driver forms for locals in registers or in the frame, part 1 (docs/REGALLOC.md): operands,
assignments, stores of 32, 16 and 8 bits, the test of a word, the arguments and the result of a call. Each form
has its code and its theorem: from `HoldsAt` for the locals live before it, `HoldsAt` for those live
behind it (`Stmt.live`), given that the check (`Alloc.okS`) takes the statement.

MIR's rvalues are flat, their operands are locals and constants. So the code of one is its operands'
registers and one selected sequence (`Isel.lean`): no expression language in between. A form uses
`scr0`, `scr1`, `ta` and the flags, and ends quiet.

A constant operand is an immediate where `imm` says so; the choice does not matter to the
proof (whether the assembler has the form is `Op.encodable`'s question).
-/
import VspaModel.Backend.TranslationStmts
import VspaModel.Backend.Home
import VspaModel.Backend.RunMem

variable [Vspa.Backend.Outs]

namespace Vspa.Backend.Mir

open Vspa.Backend

/-! ## What the check gives -/

omit [Vspa.Backend.Outs] in
theorem LSet.not_has_zero (i : Nat) : LSet.has 0 i = false := by simp [LSet.has]

omit [Vspa.Backend.Outs] in
theorem has_getD_zero (Ss : List LSet) (k i : Nat) (h : (Ss.getD k 0).has i = true) : k < Ss.length := by
  rcases Nat.lt_or_ge k Ss.length with h' | h'
  · exact h'
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h', Option.getD_none, LSet.not_has_zero] at h; cases h

omit [Vspa.Backend.Outs] in
theorem findReg_spec {l : Nat} {r : G} : ∀ (Ss : List LSet) (k : Nat), findReg l Ss k = some r →
    k ≤ r.val ∧ (Ss.getD (r.val - k) 0).has l = true
  | [], _, h => by simp [findReg] at h
  | S :: Ss, k, h => by
    unfold findReg at h
    split at h
    · rename_i hS
      split at h
      · obtain rfl := (Option.some.inj h).symm
        exact ⟨Nat.le_refl _, by simpa using hS⟩
      · cases h
    · obtain ⟨h1, h2⟩ := findReg_spec Ss (k + 1) h
      refine ⟨by omega, ?_⟩
      rw [show r.val - k = r.val - (k + 1) + 1 by omega]; simpa using h2

omit [Vspa.Backend.Outs] in
theorem Alloc.home_reg {al : Alloc} {l : Nat} {r : G} (h : al.home l = .reg r) :
    (al.inReg r.val).has l = true := by
  unfold Alloc.home at h
  split at h
  · rename_i r' hr
    cases h
    exact (findReg_spec _ _ hr).2
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h

omit [Vspa.Backend.Outs] in
theorem findAdr_spec {l : Nat} {a : A} : ∀ (Ss : List LSet) (k : Nat), findAdr l Ss k = some a →
    k ≤ a.val ∧ a.val < 10 ∧ (Ss.getD (a.val - k) 0).has l = true
  | [], _, h => by simp [findAdr] at h
  | S :: Ss, k, h => by
    unfold findAdr at h
    split at h
    · rename_i hS
      split at h
      · obtain rfl := (Option.some.inj h).symm
        exact ⟨Nat.le_refl _, ‹_›, by simpa using hS⟩
      · cases h
    · obtain ⟨h1, h2, h3⟩ := findAdr_spec Ss (k + 1) h
      refine ⟨by omega, h2, ?_⟩
      rw [show a.val - k = a.val - (k + 1) + 1 by omega]; simpa using h3

omit [Vspa.Backend.Outs] in
theorem Alloc.home_adr {al : Alloc} {l : Nat} {a : A} (h : al.home l = .adr a) :
    a.val < 10 ∧ (al.inAdr a.val).has l = true := by
  unfold Alloc.home at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i a' ha
          cases h
          exact (findAdr_spec _ _ ha).2
        · cases h

omit [Vspa.Backend.Outs] in
theorem foldr_has : ∀ (Ss : List LSet) (i : Nat),
    LSet.has (Ss.foldr (· ||| ·) 0) i = true ↔ ∃ S ∈ Ss, S.has i = true
  | [], i => by simp [LSet.not_has_zero]
  | S :: Ss, i => by
    rw [List.foldr_cons, LSet.has_or, Bool.or_eq_true, foldr_has Ss i]; simp

omit [Vspa.Backend.Outs] in
theorem Alloc.inRange_has {al : Alloc} {l a b : Nat} {r : G} (h : al.home l = .reg r) (h1 : a ≤ r.val)
    (h2 : r.val < b) : (al.inRange a b).has l = true := by
  have hr := Alloc.home_reg h
  unfold Alloc.inReg at hr
  have hlt := has_getD_zero _ _ _ hr
  unfold Alloc.inRange
  rw [foldr_has]
  refine ⟨al.regs.getD r.val 0, ?_, hr⟩
  rw [List.mem_drop_iff_getElem]
  refine ⟨r.val - a, by rw [List.length_take]; omega, ?_⟩
  rw [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simp only [show a + (r.val - a) = r.val by omega, Option.getD_some]

omit [Vspa.Backend.Outs] in
theorem Alloc.inAdrs_has {al : Alloc} {l : Nat} {a : A} (h : al.home l = .adr a) : al.inAdrs.has l = true := by
  have hr := (Alloc.home_adr h).2
  unfold Alloc.inAdr at hr
  have hlt := has_getD_zero _ _ _ hr
  unfold Alloc.inAdrs
  rw [foldr_has]
  refine ⟨al.adrs.getD a.val 0, ?_, hr⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  exact List.getElem_mem hlt

omit [Vspa.Backend.Outs] in
theorem Alloc.inRange_reg {al : Alloc} {l a b : Nat} {r : G} (h : al.home l = .reg r)
    (hn : (al.inRange a b).has l = false) : r.val < a ∨ b ≤ r.val := by
  rcases Nat.lt_or_ge r.val a with h1 | h1
  · exact .inl h1
  · rcases Nat.lt_or_ge r.val b with h2 | h2
    · rw [Alloc.inRange_has h h1 h2] at hn; cases hn
    · exact .inr h2

/-- What the forms need of an allocation as a whole: the scratch registers are no homes, and a dead
local has no other home. -/
structure Alloc.Good (al : Alloc) : Prop where
  s0 : ∀ l, al.home l ≠ .reg scr0
  s1 : ∀ l, al.home l ≠ .reg scr1
  dead : ∀ l, al.dead.has l = true → al.home l = .dead

/-! ## The certificate for a loop without its counter -/

omit [Vspa.Backend.Outs] in
theorem findReg_del {l i : Nat} : ∀ (Ss : List LSet) (k : Nat),
    findReg l (Ss.map (·.del (LSet.one i))) k = if l = i then none else findReg l Ss k
  | [], k => by simp [findReg]
  | S :: Ss, k => by
    rw [List.map_cons, findReg, findReg, findReg_del Ss (k + 1), LSet.has_del, LSet.has_one]
    by_cases h : l = i
    · simp [h]
    · simp [h, Ne.symm h]

omit [Vspa.Backend.Outs] in
theorem Alloc.cut_ne {al : Alloc} {i j : Nat} (h : j ≠ i) : (al.cut i).home j = al.home j := by
  unfold Alloc.home
  rw [show (al.cut i).regs = al.regs.map (·.del (LSet.one i)) from rfl, findReg_del, if_neg h,
    show (al.cut i).dead.has j = al.dead.has j by show LSet.has (_ ||| _) j = _; rw [LSet.has_or, LSet.has_one]; simp [Ne.symm h]]
  rfl

omit [Vspa.Backend.Outs] in
theorem Alloc.cut_self {al : Alloc} {i : Nat} : (al.cut i).home i = .dead := by
  unfold Alloc.home
  rw [show (al.cut i).regs = al.regs.map (·.del (LSet.one i)) from rfl, findReg_del, if_pos rfl,
    show (al.cut i).dead.has i = true by show LSet.has (_ ||| _) i = _; rw [LSet.has_or, LSet.has_one]; simp]
  rfl

omit [Vspa.Backend.Outs] in
theorem Alloc.cut_dead {al : Alloc} {i j : Nat} : (al.cut i).dead.has j = (al.dead.has j || decide (i = j)) := by
  show LSet.has (_ ||| _) j = _; rw [LSet.has_or, LSet.has_one]

omit [Vspa.Backend.Outs] in
theorem Alloc.cut_homes {al : Alloc} (i j : Nat) : (al.cut i).home j = al.home j ∨ (al.cut i).home j = .dead := by
  by_cases h : j = i
  · subst h; exact .inr Alloc.cut_self
  · exact .inl (Alloc.cut_ne h)

omit [Vspa.Backend.Outs] in
theorem Alloc.Good.cut {al : Alloc} (h : al.Good) (i : Nat) : (al.cut i).Good :=
  ⟨fun l q => (al.cut_homes i l).elim (fun e => h.s0 l (e ▸ q)) (fun e => by rw [e] at q; cases q),
    fun l q => (al.cut_homes i l).elim (fun e => h.s1 l (e ▸ q)) (fun e => by rw [e] at q; cases q), fun l hl => by
      by_cases e : l = i
      · subst e; exact Alloc.cut_self
      · rw [Alloc.cut_dead] at hl; rw [Alloc.cut_ne e]; exact h.dead l (by simpa [Ne.symm e] using hl)⟩

omit [Vspa.Backend.Outs] in
/-- `ta` and the `a` registers of the caller are no homes. -/
theorem Alloc.home_a {al : Alloc} {l : Nat} {x : A} (hx : 10 ≤ x.val) : al.home l ≠ .adr x := fun h =>
  absurd (Alloc.home_adr h).1 (by omega)

omit [Vspa.Backend.Outs] in
theorem Alloc.home_ta {al : Alloc} {l : Nat} {x : A} (h : al.home l = .adr x) : x ≠ ta := fun e =>
  Alloc.home_a (al := al) (l := l) (x := x) (by rw [e]; decide) h

omit [Vspa.Backend.Outs] in
theorem disjAll_spec : ∀ (Ss : List LSet) (T : LSet), disjAll T Ss = true → ∀ S ∈ Ss, ∀ i,
    T.has i = true → S.has i = false
  | [], _, _, _, h, _, _ => nomatch h
  | S :: Ss, T, h, S', hS, i, hi => by
    simp only [disjAll, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hS with rfl | hS
    · exact LSet.disj_spec h.1 hi
    · exact disjAll_spec Ss _ h.2 S' hS i (by rw [LSet.has_or, hi]; simp)

omit [Vspa.Backend.Outs] in
theorem Alloc.good_of_ok {al : Alloc} {f : Fn} (h : al.ok f = true) : al.Good := by
  simp only [Alloc.ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, _⟩ := h
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩
  · have := Alloc.home_reg hl
    rw [Nat.eq_of_beq_eq_true h2, LSet.not_has_zero] at this; cases this
  · have := Alloc.home_reg hl
    rw [Nat.eq_of_beq_eq_true h3, LSet.not_has_zero] at this; cases this
  · have hn : ∀ S ∈ al.regs, S.has l = false := fun S hS =>
      disjAll_spec _ _ h6 S (List.mem_append_left _ hS) l (by rw [LSet.has_or, hl]; rfl)
    have hf : findReg l al.regs 0 = none := by
      cases hr : findReg l al.regs 0 with
      | none => rfl
      | some r =>
        have hr' := (findReg_spec _ _ hr).2
        have hlt := has_getD_zero _ _ _ hr'
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
          hn _ (List.getElem_mem hlt)] at hr'
        cases hr'
    simp only [Alloc.home, hf, hl, if_true]

/-! ## A local in its home -/

/-- Local `i` has the value `e i` in its home. -/
def InHome (al : Alloc) (e : Nat → Word) (s : St) (i : Nat) : Prop :=
  match al.home i with
  | .frame => readWord s.mem (slotH s.sp i) = e i
  | .reg r => s.g r = e i
  | _ => False

/-- As `InHome`, or the address `e i` halved in its `a` register, where no operand reads it. -/
def Held (al : Alloc) (e : Nat → Word) (s : St) (i : Nat) : Prop :=
  match al.home i with
  | .frame => readWord s.mem (slotH s.sp i) = e i
  | .reg r => s.g r = e i
  | .adr a => Halves (s.a a) (e i)
  | _ => False

omit [Vspa.Backend.Outs] in
theorem holdsAt_iff {al : Alloc} {S : LSet} {e : Nat → Word} {s : St} :
    HoldsAt al S e s ↔ ∀ i, S.has i = true → Held al e s i := Iff.rfl

omit [Vspa.Backend.Outs] in
theorem InHome.held {al : Alloc} {e : Nat → Word} {s : St} {i : Nat} (h : InHome al e s i) : Held al e s i := by
  unfold InHome at h; unfold Held
  split at h
  · rename_i hr; rw [hr]; exact h
  · rename_i hr; rw [hr]; exact h
  · exact h.elim

omit [Vspa.Backend.Outs] in
theorem Held.inHome {al : Alloc} {e : Nat → Word} {s : St} {i : Nat} (h : Held al e s i) (ha : ∀ a, al.home i ≠ .adr a) :
    InHome al e s i := by
  unfold Held at h; unfold InHome
  split at h
  · rename_i hr; rw [hr]; exact h
  · rename_i hr; rw [hr]; exact h
  · exact absurd ‹_› (ha _)
  · exact h.elim

omit [Vspa.Backend.Outs] in
/-- What the check lets an operand read is in no `a` register. -/
theorem Alloc.reads_home {al : Alloc} {o : Operand} (h : al.reads o = true) {i : Nat} (hi : o.uses.has i = true) (a : A) :
    al.home i ≠ .adr a := by
  cases o with
  | const v => rw [Operand.uses, LSet.not_has_zero] at hi; cases hi
  | loc j =>
    rw [Operand.uses, LSet.has_one] at hi
    obtain rfl := of_decide_eq_true hi
    intro hr
    simp only [Alloc.reads, hr] at h
    cases h

omit [Vspa.Backend.Outs] in
theorem Alloc.adrIn_some {al : Alloc} {w : Width} {p : Operand} {x : A} (h : al.adrIn w p = some x) :
    w ≠ .bits8 ∧ ∃ i, p = .loc i ∧ al.home i = .adr x := by
  cases p with
  | const _ => cases w <;> cases h
  | loc i =>
    cases w <;> simp only [Alloc.adrIn, reduceCtorEq] at h <;> split at h
    all_goals first
      | next hr => cases h; exact ⟨nofun, _, rfl, hr⟩
      | cases h

omit [Vspa.Backend.Outs] in
theorem Alloc.adrIn_none {al : Alloc} {i : Nat} (h : al.adrIn .bits32 (.loc i) = none) (a : A) : al.home i ≠ .adr a := fun hr => by
  simp only [Alloc.adrIn, hr] at h; cases h

omit [Vspa.Backend.Outs] in
theorem Alloc.readsAt_reads {al : Alloc} {w : Width} {p : Operand} (h : al.readsAt w p = true) (hn : al.adrIn w p = none) : al.reads p = true := by
  rw [Alloc.readsAt, hn] at h; simpa using h

omit [Vspa.Backend.Outs] in
theorem Alloc.adrIn_loc {al : Alloc} {w : Width} (hw : w ≠ .bits8) {i : Nat} {x : A} (h : al.home i = .adr x) : al.adrIn w (.loc i) = some x := by
  cases w <;> first | exact absurd rfl hw | simp only [Alloc.adrIn, h]

omit [Vspa.Backend.Outs] in
/-- What a guarded load of MIR reads, in a memory that agrees where the guard holds; the lowest bit of the address does not count. -/
theorem loadAt_eq {w : Width} (hw : w ≠ .bits8) {Gd : Nat → Bool} {m m' : Nat → Half} (hAg : ∀ h, Gd h = true → m' h = m h) {e : Nat → Word} {i top : Nat} {v : Word}
    (hv : (Rvalue.load w (.loc i)).evalG Gd e m top = some v) : loadValue m' w (BitVec.ofNat 32 (2 * ((e i).toNat / 2))) = v := by
  have h2 : (BitVec.ofNat 32 (2 * ((e i).toNat / 2))).toNat / 2 = (e i).toNat / 2 := by
    have := (e i).isLt
    rw [BitVec.toNat_ofNat]; omega
  cases w with
  | bits8 => exact absurd rfl hw
  | bits16 =>
    simp only [Rvalue.evalG] at hv
    split at hv
    case isFalse => cases hv
    next hg =>
    simp only [Rvalue.eval, loadValue, Operand.val, Option.some.injEq] at hv hg
    simp only [loadValue, h2, ← hv]
    rw [hAg _ hg]
  | bits32 =>
    simp only [Rvalue.evalG] at hv
    split at hv
    case isFalse => cases hv
    next hg =>
    simp only [Rvalue.eval, loadValue, Operand.val, Option.some.injEq] at hv hg
    simp only [wordOk, Bool.and_eq_true] at hg
    simp only [loadValue, h2, ← hv, readWord]
    rw [hAg _ hg.1, hAg _ hg.2]

/-- A load through an `a` register. -/
def Rvalue.adrIn (al : Alloc) : Rvalue → Option A
  | .load w p => al.adrIn w p
  | .elem b _ => al.adrIn .bits32 b
  | .elemH _ b _ => al.adrIn .bits16 b
  | _ => none

omit [Vspa.Backend.Outs] in
theorem Alloc.rv_reads_home {al : Alloc} {rv : Rvalue} (h : rv.reads al = true) (hn : rv.adrIn al = none) {i : Nat} (hi : rv.uses.has i = true) (a : A) :
    al.home i ≠ .adr a := by
  cases rv with
  | use o => exact Alloc.reads_home h hi a
  | unary _ o => exact Alloc.reads_home h hi a
  | load _ o => exact Alloc.reads_home (Alloc.readsAt_reads h hn) hi a
  | elem b i =>
    simp only [Rvalue.reads, Bool.and_eq_true] at h
    rw [Rvalue.uses, LSet.has_or, Bool.or_eq_true] at hi
    exact hi.elim (Alloc.reads_home (Alloc.readsAt_reads h.1 hn) · a) (Alloc.reads_home h.2 · a)
  | elemH _ b i =>
    simp only [Rvalue.reads, Bool.and_eq_true] at h
    rw [Rvalue.uses, LSet.has_or, Bool.or_eq_true] at hi
    exact hi.elim (Alloc.reads_home (Alloc.readsAt_reads h.1 hn) · a) (Alloc.reads_home h.2 · a)
  | addrOf l => rw [Rvalue.uses, LSet.not_has_zero] at hi; cases hi
  | binary _ x y =>
    simp only [Rvalue.reads, Bool.and_eq_true] at h
    rw [Rvalue.uses, LSet.has_or, Bool.or_eq_true] at hi
    exact hi.elim (Alloc.reads_home h.1 · a) (Alloc.reads_home h.2 · a)

omit [Vspa.Backend.Outs] in
theorem Alloc.reads_homeL {al : Alloc} : ∀ {os : List Operand}, (∀ o ∈ os, al.reads o = true) → ∀ {i : Nat},
    (usesL os).has i = true → ∀ a, al.home i ≠ .adr a
  | [], _, i, hi, _ => by rw [usesL, LSet.not_has_zero] at hi; cases hi
  | o :: os, h, i, hi, a => by
    rw [usesL, LSet.has_or, Bool.or_eq_true] at hi
    exact hi.elim (Alloc.reads_home (h o List.mem_cons_self) · a) fun q =>
      Alloc.reads_homeL (fun p hp => h p (List.mem_cons_of_mem _ hp)) q a

omit [Vspa.Backend.Outs] in
theorem Alloc.argsOk_reads {al : Alloc} : ∀ {os : List Operand} {k : Nat}, al.argsOk k os = true → ∀ o ∈ os, al.reads o = true
  | [], _, _, _, h => nomatch h
  | p :: os, k, h, o, ho => by
    simp only [Alloc.argsOk, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ho with rfl | ho
    · exact h.1.1
    · exact Alloc.argsOk_reads h.2 o ho

/-! ## What straight code leaves alone -/

/-- A straight op that stores nothing, leaves `sp`, and writes at most registers of `W` and address
registers of `X`. -/
def OpW (W : G → Prop) (X : A → Prop) (op : Op) : Prop :=
  op.straight ∧ op.stores = false ∧ op.movesSp = false ∧ (∀ x, op.dstA = some x → X x) ∧
    (∀ r, op.dst = some r → W r)

/-- `t` is `s` but for the registers of `W` and `X` and the flags, and nothing is in flight. -/
structure SameBut (W : G → Prop) (X : A → Prop) (s t : St) : Prop where
  quiet : t.Quiet
  mem : t.mem = s.mem
  sp : t.sp = s.sp
  a : ∀ x, ¬ X x → t.a x = s.a x
  g : ∀ r, ¬ W r → t.g r = s.g r
  keeps : Keeps s t

variable {W W' : G → Prop} {X X' : A → Prop}

omit [Vspa.Backend.Outs] in
theorem SameBut.refl (W : G → Prop) (X : A → Prop) {s : St} (hq : s.Quiet) : SameBut W X s s :=
  ⟨hq, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, Keeps.refl s⟩

omit [Vspa.Backend.Outs] in
theorem SameBut.trans {s t u : St} (h1 : SameBut W X s t) (h2 : SameBut W X t u) : SameBut W X s u :=
  ⟨h2.quiet, h2.mem.trans h1.mem, h2.sp.trans h1.sp, fun x hx => (h2.a x hx).trans (h1.a x hx),
    fun r hr => (h2.g r hr).trans (h1.g r hr), h1.keeps.trans h2.keeps⟩

omit [Vspa.Backend.Outs] in
theorem SameBut.mono {s t : St} (h : SameBut W X s t) (hw : ∀ r, W r → W' r) (hx : ∀ x, X x → X' x) :
    SameBut W' X' s t :=
  ⟨h.quiet, h.mem, h.sp, fun x h' => h.a x (fun h'' => h' (hx x h'')),
    fun r h' => h.g r (fun h'' => h' (hw r h'')), h.keeps⟩

omit [Vspa.Backend.Outs] in
theorem SameBut.of {ops : List Op} {s : St} (hq : s.Quiet) (h : ∀ op ∈ ops, OpW W X op)
    (hq' : (runOps ops s).Quiet) : SameBut W X s (runOps ops s) where
  quiet := hq'
  mem := runOps_mem _ _ fun op hop => ⟨(h op hop).1, (h op hop).2.1⟩
  sp := runOps_sp _ _ fun op hop => ⟨(h op hop).1, (h op hop).2.2.1⟩
  a x hx := runOps_a _ _ _ fun op hop => ⟨(h op hop).1, fun hd => hx ((h op hop).2.2.2.1 x hd)⟩
  g r hr := runOps_g _ _ _ (fun op hop => ⟨(h op hop).1, fun hd => hr ((h op hop).2.2.2.2 r hd)⟩)
    (quiet_nopend hq r)
  keeps := runOps_keeps _ _ fun op hop => (h op hop).1

omit [Vspa.Backend.Outs] in
theorem SameBut.inHome {al : Alloc} {e : Nat → Word} {s t : St} (h : SameBut W X s t) {i : Nat}
    (hh : InHome al e s i) (hw : ∀ r, al.home i = .reg r → ¬ W r) : InHome al e t i := by
  unfold InHome at hh ⊢
  cases hr : al.home i with
  | frame => rw [hr] at hh; dsimp only at hh ⊢; rw [h.mem, h.sp]; exact hh
  | reg r => rw [hr] at hh; exact (h.g r (hw r hr)).trans hh
  | adr x => rw [hr] at hh; exact hh
  | dead => rw [hr] at hh; exact hh
  | fused => rw [hr] at hh; exact hh

omit [Vspa.Backend.Outs] in
/-- As `SameBut.inHome`, for a local that may be halved in an `a` register. -/
theorem SameBut.held {al : Alloc} {e : Nat → Word} {s t : St} (h : SameBut W X s t) {i : Nat} (hh : Held al e s i)
    (hw : ∀ r, al.home i = .reg r → ¬ W r) (hx : ∀ x, al.home i = .adr x → ¬ X x) : Held al e t i := by
  unfold Held at hh ⊢
  cases hr : al.home i with
  | frame => rw [hr] at hh; dsimp only at hh ⊢; rw [h.mem, h.sp]; exact hh
  | reg r => rw [hr] at hh; exact (h.g r (hw r hr)).trans hh
  | adr x => rw [hr] at hh; show Halves (t.a x) (e i); rw [h.a x (hx x hr)]; exact hh
  | dead => rw [hr] at hh; exact hh
  | fused => rw [hr] at hh; exact hh

omit [Vspa.Backend.Outs] in
theorem opW_of {d tmp : G} {op : Op} (h : SelIn ta d tmp op) (hd : W d) (ht : W tmp) (hx : X ta) :
    OpW W X op :=
  ⟨h.1, h.2.1, h.2.2.1, fun x e => by rw [h.2.2.2.1 x e]; exact hx, fun r hr => by
    rcases h.2.2.2.2 r hr with rfl | rfl <;> assumption⟩

/-- Close `∀ op ∈ code, OpW W X op` for a concrete code list. -/
macro "opw" : tactic => `(tactic|
  simp [nops, OpW, Op.straight, Op.stores, Op.movesSp, Op.dstA, Op.dst])

/-- A form's registers: its target and the scratch registers. -/
abbrev Form (d r : G) : Prop := r = d ∨ r = scr0 ∨ r = scr1
abbrev OnlyTa (x : A) : Prop := x = ta

omit [Vspa.Backend.Outs] in
theorem form_d {d : G} : ∀ r, r = d → Form d r := fun _ h => .inl h
omit [Vspa.Backend.Outs] in
theorem form_0 {d : G} : ∀ r, r = scr0 → Form d r := fun _ h => .inr (.inl h)
omit [Vspa.Backend.Outs] in
theorem form_1 {d : G} : ∀ r, r = scr1 → Form d r := fun _ h => .inr (.inr h)

omit [Vspa.Backend.Outs] in
theorem scr_ne : scr0 ≠ scr1 := by decide

/-! ## Operands -/

/-- The register an operand is read from; `t` if it has to be fetched. -/
def srcReg (al : Alloc) (t : G) : Operand → G
  | .loc i => match al.home i with
    | .reg r => r
    | _ => t
  | .const _ => t

/-- The code that fetches it. -/
def srcCode (al : Alloc) (t : G) : Operand → List Op
  | .loc i => match al.home i with
    | .reg _ => []
    | _ => .ldSp t (2 * (i + 2)) :: nops 3
  | .const v => [.mvi t v]

omit [Vspa.Backend.Outs] in
theorem srcCode_in (al : Alloc) (t : G) (o : Operand) :
    ∀ op ∈ srcCode al t o, OpW (· = t) (fun _ => False) op := by
  cases o with
  | loc i => simp only [srcCode]; cases al.home i <;> opw
  | const v => simp only [srcCode]; opw

omit [Vspa.Backend.Outs] in
theorem src_ok {al : Alloc} {e : Nat → Word} {s : St} (hq : s.Quiet) (t : G) (o : Operand)
    (ho : ∀ i, o.uses.has i = true → InHome al e s i) :
    SameBut (· = t) (fun _ => False) s (runOps (srcCode al t o) s) ∧
      (runOps (srcCode al t o) s).g (srcReg al t o) = o.val e := by
  have key : (runOps (srcCode al t o) s).Quiet ∧
      (runOps (srcCode al t o) s).g (srcReg al t o) = o.val e := by
    have hq0 := hq
    obtain ⟨hp, hf⟩ := hq
    cases o with
    | loc i =>
      have hi := ho i (by simp [Operand.uses, LSet.has_one])
      unfold InHome at hi
      simp only [srcCode, srcReg]
      cases hr : al.home i with
      | reg r => rw [hr] at hi; exact ⟨hq0, hi⟩
      | frame =>
        rw [hr] at hi
        simp only [slotH] at hi
        simp [St.Quiet, nops, runOps, step, Backend.exec, age, St.write, upd, hp, hf, Operand.val, hi]
      | adr a => rw [hr] at hi; exact hi.elim
      | dead => rw [hr] at hi; exact hi.elim
      | fused => rw [hr] at hi; exact hi.elim
    | const v => simp [St.Quiet, srcCode, srcReg, runOps, step, Backend.exec, age, St.write, upd, hp, hf, Operand.val]
  exact ⟨.of hq (srcCode_in al t o) key.1, key.2⟩

omit [Vspa.Backend.Outs] in
/-- An operand's register is no register that is not a home, but for the temporary itself. -/
theorem srcReg_ne {al : Alloc} {t u : G} (o : Operand) (hu : ∀ l, al.home l ≠ .reg u) (htu : t ≠ u) :
    srcReg al t o ≠ u := by
  cases o with
  | loc i =>
    simp only [srcReg]
    cases hr : al.home i with
    | reg r => intro h; exact hu i (by rw [hr]; exact congrArg _ h)
    | _ => exact htu
  | const v => exact htu

/-! ## Comparisons -/

abbrev Scr (r : G) : Prop := r = scr0 ∨ r = scr1
abbrev NoA (_ : A) : Prop := False

/-- `op` is a comparison of `X` with `Y` in state `u`. -/
def Compares (u : St) (op : Op) (X : Word) (Y : FlagY) : Prop := step u op = { u with flagsP := some (X, Y, 1) }

omit [Vspa.Backend.Outs] in
theorem compares_cmp {u : St} (hq : u.Quiet) (x y : G) : Compares u (.cmp x y) (u.g x) (u.g y) := by
  simp only [Compares, step, Backend.exec, age_quiet u hq]

omit [Vspa.Backend.Outs] in
theorem compares_cmpi {u : St} (hq : u.Quiet) (x : G) (v : Word) : Compares u (.cmpi x v) (u.g x) v := by
  simp only [Compares, step, Backend.exec, age_quiet u hq]

omit [Vspa.Backend.Outs] in
theorem compares_btst {u : St} (hq : u.Quiet) (x : G) (n : Nat) :
    Compares u (.btst x n) u.flags.1 ⟨u.flags.2.y, some (u.g x &&& (1#32 <<< n))⟩ := by
  simp only [Compares, step, Backend.exec, age_quiet u hq]

omit [Vspa.Backend.Outs] in
theorem on_bit (c : Cond) (X y w : Word) (h : c = .ne) : c.on X ⟨y, some w⟩ = decide (w ≠ 0#32) := by
  subst h
  by_cases hw : w = 0#32 <;> simp [Cond.on, hw]

omit [Vspa.Backend.Outs] in
/-- The op behind a comparison: the flags are there after it. -/
theorem Compares.nop {u : St} {op : Op} {X : Word} {Y : FlagY} (h : Compares u op X Y) (hq : u.Quiet) :
    step (step u op) .nop = { u with flags := (X, Y) } := by
  obtain ⟨hp, hf⟩ := hq
  rw [h]; simp [step, Backend.exec, age, hp, hf]

omit [Vspa.Backend.Outs] in
theorem Compares.mvi {u : St} {op : Op} {X : Word} {Y : FlagY} (h : Compares u op X Y) (hq : u.Quiet) (d : G) (v : Word) :
    step (step u op) (.mvi d v) = { u with g := upd u.g d v, flags := (X, Y) } := by
  obtain ⟨hp, hf⟩ := hq
  rw [h]; simp [step, Backend.exec, age, St.write, hp, hf]

omit [Vspa.Backend.Outs] in
theorem Compares.alui {u : St} {op : Op} {X : Word} {Y : FlagY} (h : Compares u op X Y) (hq : u.Quiet) (o : Alu) (ho : o.latency = 0) (d r : G)
    (v : Word) : step (step u op) (.alui o d r v) = { u with g := upd u.g d (o.eval (u.g r) v), flags := (X, Y) } := by
  obtain ⟨hp, hf⟩ := hq
  rw [h]; simp [step, Backend.exec, age, St.write, hp, hf, ho]

omit [Vspa.Backend.Outs] in
theorem Compares.mv {u : St} {op : Op} {X : Word} {Y : FlagY} (h : Compares u op X Y) (hq : u.Quiet) (d r : G) :
    step (step u op) (.mv d r) = { u with g := upd u.g d (u.g r), flags := (X, Y) } := by
  obtain ⟨hp, hf⟩ := hq
  rw [h]; simp [step, Backend.exec, age, St.write, hp, hf]

omit [Vspa.Backend.Outs] in
/-- New flags and a new value in `d` are within a form with target `d`. -/
theorem SameBut.set {W : G → Prop} {X : A → Prop} {s u : St} (h : SameBut W X s u) {d : G} (hd : W d)
    (v : Word) (f : Word × FlagY) : SameBut W X s { u with g := upd u.g d v, flags := f } :=
  ⟨h.quiet, h.mem, h.sp, h.a, fun r hr => by
    show upd u.g d v r = _
    rw [upd, if_neg (fun h' => hr (by rw [h']; exact hd))]; exact h.g r hr, ⟨h.keeps.1, h.keeps.2, h.keeps.3, h.keeps.4, h.keeps.5⟩⟩

omit [Vspa.Backend.Outs] in
theorem SameBut.flags {W : G → Prop} {X : A → Prop} {s u : St} (h : SameBut W X s u) (f : Word × FlagY) :
    SameBut W X s { u with flags := f } :=
  ⟨h.quiet, h.mem, h.sp, h.a, h.g, ⟨h.keeps.1, h.keeps.2, h.keeps.3, h.keeps.4, h.keeps.5⟩⟩

/-- The condition of a comparison, and the one with the operands swapped. -/
def condPair : Binary → Option (Cond × Cond)
  | .isEqual => some (.eq, .eq)
  | .isBelow => some (.lo, .hi)
  | .isLess => some (.lt, .gt)
  | _ => none

omit [Vspa.Backend.Outs] in
theorem condPair_ok {op : Binary} {c c' : Cond} (h : condPair op = some (c, c')) :
    (∀ a b, c'.holds b a = c.holds a b) ∧ ∀ a b, apply op a b = bit (c.holds a b) := by
  cases op <;> simp only [condPair, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> refine ⟨fun a b => ?_, fun a b => rfl⟩ <;> simp only [Cond.holds]
  exact Bool.beq_comm

def condNot : Cond → Cond
  | .eq => .ne | .ne => .eq | .lt => .ge | .ge => .lt | .le => .gt | .gt => .le
  | .lo => .hs | .hs => .lo | .ls => .hi | .hi => .ls | .cs => .hs | .mi => .pl | .pl => .mi | .vs => .vc | .vc => .vs

omit [Vspa.Backend.Outs] in
theorem condNot_holds (c : Cond) (a b : Word) : (condNot c).holds a b = !c.holds a b := by
  cases c <;> simp only [condNot, Cond.holds] <;>
    first | rfl | (simp [bne]; done) | (simp [BitVec.sle_eq_not_slt, BitVec.ule_eq_not_ult]; done)

omit [Vspa.Backend.Outs] in
theorem condNot_on (c : Cond) (a : Word) (f : FlagY) : (condNot c).on a f = !c.on a f := by
  rcases f with ⟨b, _ | w⟩
  · exact condNot_holds c a b
  · cases c <;> simp only [condNot, Cond.on] <;>
      first | rfl | (simp; done) | (generalize (w == 0) = z, w.msb = n, ((a.msb != b.msb) && ((a - b).msb != a.msb)) = v; revert z n v; decide)

/-- A comparison: the ops that fetch, the compare op, the condition to ask for. A constant is an immediate
where `imm` says so, on either side. The op behind the compare still sees the old flags. -/
def cmpCode (al : Alloc) (imm : Binary → Word → Bool) (op : Binary) (c c' : Cond) (a b : Operand) : List Op × Op × Cond :=
  let regs := (srcCode al scr0 a ++ srcCode al scr1 b, Op.cmp (srcReg al scr0 a) (srcReg al scr1 b), c)
  match a, b with
  | a, .const v => if imm op v then (srcCode al scr0 a, .cmpi (srcReg al scr0 a) v, c) else regs
  | .const v, b => if imm op v then (srcCode al scr0 b, .cmpi (srcReg al scr0 b) v, c') else regs
  | _, _ => regs

omit [Vspa.Backend.Outs] in
/-- **A comparison's flags:** the condition asked for holds of what the op compares exactly when `c` holds
of the operands. -/
theorem cmpCode_ok {al : Alloc} (hal : al.Good) {imm : Binary → Word → Bool} {e : Nat → Word} {s : St} (hq : s.Quiet)
    (op : Binary) {c c' : Cond} (hcc : ∀ a b, c'.holds b a = c.holds a b) (a b : Operand)
    (ha : ∀ i, a.uses.has i = true → InHome al e s i) (hb : ∀ i, b.uses.has i = true → InHome al e s i) :
    let T := cmpCode al imm op c c' a b
    SameBut Scr NoA s (runOps T.1 s) ∧ (∀ o ∈ T.1 ++ [T.2.1], o.straight) ∧
      ∃ X Y, Compares (runOps T.1 s) T.2.1 X Y ∧ T.2.2.on X Y = c.holds (a.val e) (b.val e) := by
  have hs : ∀ (t : G) o, ∀ o' ∈ srcCode al t o, o'.straight := fun t o o' h => (srcCode_in al t o o' h).1
  have one : ∀ (z : Operand) (v : Word), (∀ i, z.uses.has i = true → InHome al e s i) →
      SameBut Scr NoA s (runOps (srcCode al scr0 z) s) ∧
        (∀ o ∈ srcCode al scr0 z ++ [.cmpi (srcReg al scr0 z) v], o.straight) ∧
        Compares (runOps (srcCode al scr0 z) s) (.cmpi (srcReg al scr0 z) v) (z.val e) v := by
    intro z v hz
    obtain ⟨h1, v1⟩ := src_ok hq scr0 z hz
    refine ⟨h1.mono (fun _ h => .inl h) (fun _ h => h), fun o h => ?_, by rw [← v1]; exact compares_cmpi h1.quiet _ _⟩
    rcases List.mem_append.mp h with h | h
    · exact hs _ _ _ h
    · cases List.mem_singleton.mp h; rfl
  have regs : let T := (srcCode al scr0 a ++ srcCode al scr1 b, Op.cmp (srcReg al scr0 a) (srcReg al scr1 b), c)
      SameBut Scr NoA s (runOps T.1 s) ∧ (∀ o ∈ T.1 ++ [T.2.1], o.straight) ∧
        ∃ X Y, Compares (runOps T.1 s) T.2.1 X Y ∧ T.2.2.on X Y = c.holds (a.val e) (b.val e) := by
    obtain ⟨h1, v1⟩ := src_ok hq scr0 a ha
    obtain ⟨h2, v2⟩ := src_ok h1.quiet scr1 b fun i hi =>
      h1.inHome (hb i hi) fun r hr h => hal.s0 i (by rw [hr, h])
    have va := (h2.g (srcReg al scr0 a) (srcReg_ne _ hal.s1 scr_ne)).trans v1
    dsimp only
    rw [runOps_append]
    refine ⟨(h1.mono (fun _ h => .inl h) (fun _ h => h)).trans (h2.mono (fun _ h => .inr h) (fun _ h => h)),
      fun o h => ?_, _, _, compares_cmp h2.quiet _ _, by rw [va, v2]; rfl⟩
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h <;> exact hs _ _ _ h
    · cases List.mem_singleton.mp h; rfl
  intro T
  show SameBut Scr NoA s (runOps (cmpCode al imm op c c' a b).1 s) ∧
    (∀ o ∈ (cmpCode al imm op c c' a b).1 ++ [(cmpCode al imm op c c' a b).2.1], o.straight) ∧
    ∃ X Y, Compares (runOps (cmpCode al imm op c c' a b).1 s) (cmpCode al imm op c c' a b).2.1 X Y ∧
      (cmpCode al imm op c c' a b).2.2.on X Y = c.holds (a.val e) (b.val e)
  unfold cmpCode
  split
  · next v =>
    split
    · obtain ⟨h1, h2, h3⟩ := one a v ha
      exact ⟨h1, h2, _, _, h3, rfl⟩
    · exact regs
  · next v _ =>
    split
    · obtain ⟨h1, h2, h3⟩ := one b v hb
      exact ⟨h1, h2, _, _, h3, hcc _ _⟩
    · exact regs
  · exact regs

/-- The test of bit `n`. -/
def bitCode (al : Alloc) (x : Operand) (n : Nat) : List Op × Op × Cond := (srcCode al scr0 x, .btst (srcReg al scr0 x) n, .ne)

omit [Vspa.Backend.Outs] in
theorem bitCode_ok {al : Alloc} {e : Nat → Word} {s : St} (hq : s.Quiet) (x : Operand) (n : Nat)
    (hx : ∀ i, x.uses.has i = true → InHome al e s i) :
    let T := bitCode al x n
    SameBut Scr NoA s (runOps T.1 s) ∧ (∀ o ∈ T.1 ++ [T.2.1], o.straight) ∧
      ∃ X Y, Compares (runOps T.1 s) T.2.1 X Y ∧ T.2.2.on X Y = decide (x.val e &&& 1#32 <<< n ≠ 0#32) := by
  obtain ⟨h1, v1⟩ := src_ok hq scr0 x hx
  refine ⟨h1.mono (fun _ h => .inl h) (fun _ h => h), fun o h => ?_, _, _, compares_btst h1.quiet _ _, ?_⟩
  · rcases List.mem_append.mp h with h | h
    · exact (srcCode_in al _ _ o h).1
    · cases List.mem_singleton.mp h; rfl
  · rw [← v1]; exact on_bit _ _ _ _ rfl

/-! ## An operator with an immediate -/

/-- The ALU op of an operator that has a form with an immediate on the right. (`or` is tied.) -/
def immAlu : Binary → Option Alu
  | .add => some .add | .subtract => some .sub | .multiply => some .mpy | .and => some .and
  | .xor => some .xor | .shiftLeft => some .sl | .shiftRight => some .sr
  | .shiftRightSigned => some .srs | _ => none

/-- Operators whose operands may be swapped. -/
def swaps : Binary → Bool
  | .add | .multiply | .and | .or | .xor => true
  | _ => false

/-- `d := x op v`, where `imm` allows it. Times a power of two is a shift, which has no latency.
A shift by 32 or more has no immediate form, whatever `imm` says. -/
def immForm (imm : Binary → Word → Bool) (op : Binary) (d x : G) (v : Word) : Option (List Op) :=
  let k := BitVec.ofNat 32 v.toNat.log2
  if op = .multiply ∧ v = 1#32 <<< v.toNat.log2 ∧ imm .shiftLeft k = true then some [.alui .sl d x k]
  else if imm op v = false ∨ ((op = .shiftLeft ∨ op = .shiftRight ∨ op = .shiftRightSigned) ∧ 32 ≤ v.toNat) then none
  else if op = .or then some ((if d = x then [] else [.mv d x]) ++ [.aluT .or d v])
  else (immAlu op).map fun o => .alui o d x v :: nops o.latency

omit [Vspa.Backend.Outs] in
theorem immForm_in {imm : Binary → Word → Bool} {op : Binary} {d x : G} {v : Word} {ops : List Op} (h : immForm imm op d x v = some ops) :
    ∀ o ∈ ops, OpW (· = d) NoA o := by
  unfold immForm at h
  dsimp only at h
  split at h
  · cases h; opw
  · split at h
    · cases h
    · split at h
      · cases h; split <;> opw
      · rw [Option.map_eq_some_iff] at h
        obtain ⟨o', -, rfl⟩ := h
        intro o ho
        rcases List.mem_cons.mp ho with rfl | ho
        · simp [OpW, Op.straight, Op.stores, Op.movesSp, Op.dstA, Op.dst]
        · rw [List.eq_of_mem_replicate ho]
          simp [OpW, Op.straight, Op.stores, Op.movesSp, Op.dstA, Op.dst]

omit [Vspa.Backend.Outs] in
theorem shl_log2 (a v : Word) (h : v = 1#32 <<< v.toNat.log2) :
    a <<< v.toNat.log2 = a * v := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  conv => rhs; rw [h]
  congr 1

omit [Vspa.Backend.Outs] in
theorem immForm_ok {imm : Binary → Word → Bool} {op : Binary} {d x : G} {v : Word} {ops : List Op} (h : immForm imm op d x v = some ops)
    {s : St} (hq : s.Quiet) :
    SameBut (· = d) NoA s (runOps ops s) ∧ (runOps ops s).g d = apply op (s.g x) v := by
  have key : (runOps ops s).Quiet ∧ (runOps ops s).g d = apply op (s.g x) v := by
    obtain ⟨hp, hf⟩ := hq
    have hlog : v.toNat.log2 < 32 := by
      rcases Nat.eq_zero_or_pos v.toNat with h0 | h0
      · rw [h0]; decide
      · exact (Nat.log2_lt (by omega)).mpr v.isLt
    unfold immForm at h
    dsimp only at h
    split at h
    · next hm =>
      obtain ⟨rfl, hv, -⟩ := hm
      cases h
      simp [St.Quiet, runOps, step, Backend.exec, age, St.write, upd, hp, hf, Alu.eval, Alu.latency, apply]
      rw [Nat.mod_eq_of_lt hlog]
      exact shl_log2 _ _ hv
    · split at h
      · cases h
      · split at h
        · next ho =>
          subst ho; cases h
          split
          · next hd => subst hd; simp [St.Quiet, runOps, step, Backend.exec, age, St.write, upd, hp, hf, Alu.eval, Alu.latency, apply]
          · simp [St.Quiet, runOps, step, Backend.exec, age, St.write, upd, hp, hf, Alu.eval, Alu.latency, apply]
        · rw [Option.map_eq_some_iff] at h
          obtain ⟨o', ho', rfl⟩ := h
          cases op <;> simp only [immAlu, Option.some.injEq, reduceCtorEq] at ho' <;> subst ho' <;>
            simp [St.Quiet, nops, runOps, step, Backend.exec, age, St.write, upd, hp, hf, Alu.eval, Alu.latency, apply]
  exact ⟨.of hq (immForm_in h) key.1, key.2⟩

omit [Vspa.Backend.Outs] in
theorem swaps_ok {op : Binary} (h : swaps op = true) (a b : Word) : apply op a b = apply op b a := by
  cases op <;> simp [swaps] at h <;> simp only [apply]
  · exact BitVec.add_comm _ _
  · exact BitVec.mul_comm _ _
  · exact BitVec.and_comm _ _
  · exact BitVec.or_comm _ _
  · exact BitVec.xor_comm _ _

/-- An operator's value in `d`. -/
def binCode (al : Alloc) (imm : Binary → Word → Bool) (d : G) (op : Binary) (a b : Operand) : List Op :=
  match condPair op with
  | some (c, c') =>
    let T := cmpCode al imm op c c' a b
    T.1 ++ [T.2.1, .mvi d 0#32, .mvci T.2.2 d 1#32]
  | none =>
    let general := srcCode al scr0 a ++ (srcCode al scr1 b ++ selBinary op d (srcReg al scr0 a) (srcReg al scr1 b) scr1)
    let withImm := fun (z : Operand) (v : Word) => (immForm imm op d (srcReg al scr0 z) v).map (srcCode al scr0 z ++ ·)
    match a, b with
    | a, .const v => (withImm a v).getD general
    | .const v, b => if swaps op then (withImm b v).getD general else general
    | _, _ => general

/-! ## Rvalues -/

/-- An operand's value in `d`. -/
def moveCode (al : Alloc) (d : G) (o : Operand) : List Op :=
  srcCode al d o ++ (if srcReg al d o = d then [] else [.mv d (srcReg al d o)])

/-- The address of local `l`'s word, as a byte address. -/
def addrCode (d : G) (l : Nat) : List Op :=
  [.fromSp d, .alui .sl d d 1#32, .alui .sub d d (BitVec.ofNat 32 (4 * (l + 2)))]

/-- A word or a half-word at the address in `x`. -/
def ldAt (w : Width) (d : G) (x : A) : Op := match w with
  | .bits32 => .ld d x 0
  | _ => .ldh d x 0
def stAt (w : Width) (x : A) (r : G) : Op := match w with
  | .bits32 => .st x 0 r
  | _ => .sth x 0 r

omit [Vspa.Backend.Outs] in
theorem ldAt_ok {w : Width} (hw : w ≠ .bits8) {s : St} (hq : s.Quiet) (d : G) (x : A) :
    runOps (ldAt w d x :: nops 3) s = { s with g := upd s.g d (loadValue s.mem w (BitVec.ofNat 32 (2 * s.addr x 0))) } := by
  obtain ⟨hp, hf⟩ := hq
  have : (BitVec.ofNat 32 (2 * s.addr x 0)).toNat / 2 = s.addr x 0 := by
    have : s.addr x 0 < 2 ^ 31 := Nat.mod_lt _ (by decide)
    rw [BitVec.toNat_ofNat]; omega
  have e : runOps (ldAt w d x :: nops 3) s = { s with g := upd s.g d (match w with | .bits32 => readWord s.mem (s.addr x 0) | _ => (s.mem (s.addr x 0)).setWidth 32) } := by
    cases w <;> simp [ldAt, nops, runOps, step, Backend.exec, age, St.write, hp, hf]
  rw [e]
  cases w with
  | bits8 => exact absurd rfl hw
  | _ => simp only [loadValue, this]

/-- An index that goes into the offset of `ld gD, [aB+n]` in its short form. -/
def shortIdx : Operand → Option Nat
  | .const v => if Nat.blt v.toNat 128 then some v.toNat else none
  | _ => none

/-- Word `i` of the array whose address `x` holds halved. -/
def elemLd (al : Alloc) (d : G) (x : A) (i : Operand) : List Op := match shortIdx i with
  | some k => .ld d x (2 * k) :: nops 3
  | none => srcCode al scr0 i ++ .ldx2 d x (srcReg al scr0 i) :: nops 3

/-- Half-word `i` of such an array, with its sign if `sx`. -/
def elemLdH (al : Alloc) (sx : Bool) (d : G) (x : A) (i : Operand) : List Op := match shortIdx i with
  | some k => (if sx then .ldhs d x k else .ldh d x k) :: nops 3
  | none => srcCode al scr0 i ++ (if sx then .ldhsx d x (srcReg al scr0 i) else .ldhx d x (srcReg al scr0 i)) :: nops 3

/-- The code of an rvalue: its value ends in `d`. -/
def rvCode (al : Alloc) (imm : Binary → Word → Bool) (d : G) : Rvalue → List Op
  | .use o => moveCode al d o
  | .unary op o => srcCode al scr0 o ++ selUnary op d (srcReg al scr0 o)
  | .binary op a b => binCode al imm d op a b
  | .load w p => match al.adrIn w p with
    | some x => ldAt w d x :: nops 3
    | none => srcCode al scr0 p ++ selLoad w d (srcReg al scr0 p) scr1 ta
  | .elem b i => match al.adrIn .bits32 b with
    | some x => elemLd al d x i
    | none => srcCode al scr0 b ++ ([.alui .sr scr1 (srcReg al scr0 b) 1#32, .toA ta scr1] ++ elemLd al d ta i)
  | .elemH sx b i => match al.adrIn .bits16 b with
    | some x => elemLdH al sx d x i
    | none => srcCode al scr0 b ++ ([.alui .sr scr1 (srcReg al scr0 b) 1#32, .toA ta scr1] ++ elemLdH al sx d ta i)
  | .addrOf l => addrCode d l

/-- The rvalues with a form: those of `okR`, loads of any width, and the address of a local. -/
def Rvalue.okH (n : Nat) : Rvalue → Bool
  | .addrOf l => decide (l < n)
  | .load _ p => p.ok n
  | .elem b i | .elemH _ b i => b.ok n && i.ok n
  | rv => rv.okR n

omit [Vspa.Backend.Outs] in
theorem move_ok {al : Alloc} {e : Nat → Word} {s : St} (hq : s.Quiet) (d : G) (o : Operand)
    (ho : ∀ i, o.uses.has i = true → InHome al e s i) :
    SameBut (· = d) (fun _ => False) s (runOps (moveCode al d o) s) ∧
      (runOps (moveCode al d o) s).g d = o.val e := by
  obtain ⟨h1, h2⟩ := src_ok hq d o ho
  unfold moveCode
  rw [runOps_append]
  split
  · rename_i hr; rw [hr] at h2; exact ⟨h1, h2⟩
  · obtain ⟨hp, hf⟩ := h1.quiet
    have hm : (runOps [.mv d (srcReg al d o)] (runOps (srcCode al d o) s)).Quiet ∧
        (runOps [.mv d (srcReg al d o)] (runOps (srcCode al d o) s)).g d = o.val e := by
      rw [← h2]
      simp [St.Quiet, runOps, step, Backend.exec, age, St.write, upd, hp, hf]
    exact ⟨h1.trans (.of h1.quiet (by opw) hm.1), hm.2⟩

omit [Vspa.Backend.Outs] in
theorem addr_ok {s : St} (hq : s.Quiet) (d : G) (l : Nat) (h1 : 2 * s.sp.toNat < 2 ^ 32)
    (h2 : 4 * (l + 2) ≤ 2 * s.sp.toNat) :
    SameBut (· = d) (fun _ => False) s (runOps (addrCode d l) s) ∧
      (runOps (addrCode d l) s).g d = frameAddr (2 * s.sp.toNat) l := by
  have key : (runOps (addrCode d l) s).Quiet ∧
      (runOps (addrCode d l) s).g d = (s.sp <<< 1) - BitVec.ofNat 32 (4 * (l + 2)) := by
    obtain ⟨hp, hf⟩ := hq
    simp [St.Quiet, addrCode, runOps, step, Backend.exec, age, St.write, upd, hp, hf, Alu.eval, Alu.latency]
  refine ⟨.of hq (by unfold addrCode; opw) key.1, key.2.trans ?_⟩
  apply BitVec.eq_of_toNat_eq
  have hs : (s.sp <<< 1).toNat = 2 * s.sp.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  unfold frameAddr
  rw [BitVec.toNat_sub, hs, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 4 * (l + 2)) (by omega),
    show 2 ^ 32 - 4 * (l + 2) + 2 * s.sp.toNat = (2 * s.sp.toNat - 4 * (l + 2)) + 2 ^ 32 by omega,
    Nat.add_mod_right]

omit [Vspa.Backend.Outs] in
theorem canApply_of {op : Binary} {v : Word} (h : canApplyB op v = true) : CanApply op v := by
  cases op <;> simp_all [canApplyB, CanApply]

omit [Vspa.Backend.Outs] in
theorem bin_ok {al : Alloc} (hal : al.Good) {e : Nat → Word} {s : St} (hq : s.Quiet) {d : G}
    (hd : scr1 ≠ d) (op : Binary) (a b : Operand) (ha : ∀ i, a.uses.has i = true → InHome al e s i)
    (hb : ∀ i, b.uses.has i = true → InHome al e s i) (hc : canApplyB op (b.val e) = true) :
    let c := srcCode al scr0 a ++ (srcCode al scr1 b ++
      selBinary op d (srcReg al scr0 a) (srcReg al scr1 b) scr1)
    SameBut (Form d) OnlyTa s (runOps c s) ∧ (runOps c s).g d = apply op (a.val e) (b.val e) := by
  obtain ⟨h1, v1⟩ := src_ok hq scr0 a ha
  obtain ⟨h2, v2⟩ := src_ok h1.quiet scr1 b fun i hi =>
    h1.inHome (hb i hi) fun r hr h => hal.s0 i (by rw [hr, h])
  have va := (h2.g (srcReg al scr0 a) (srcReg_ne a hal.s1 scr_ne)).trans v1
  intro c
  show SameBut _ _ s (runOps (_ ++ (_ ++ _)) s) ∧ (runOps (_ ++ (_ ++ _)) s).g d = _
  rw [runOps_append, runOps_append]
  refine ⟨((h1.mono form_0 (by simp)).trans (h2.mono form_1 (by simp))).trans
    (.of h2.quiet (fun o ho => opW_of (selBinary_in op _ _ _ scr1 ta o ho) (by simp [Form]) (by simp [Form]) rfl)
      (binary_quiet op _ _ _ _ _ h2.quiet).1), ?_⟩
  rw [binary_ok op _ _ _ _ _ h2.quiet hd (srcReg_ne a hal.s1 scr_ne).symm (by rw [v2]; exact canApply_of hc), va, v2]

omit [Vspa.Backend.Outs] in
/-- **An operator's value**, whichever form it takes. -/
theorem binCode_ok {al : Alloc} (hal : al.Good) {imm : Binary → Word → Bool} {e : Nat → Word} {s : St} (hq : s.Quiet) {d : G}
    (hd : scr1 ≠ d) (op : Binary) (a b : Operand) (ha : ∀ i, a.uses.has i = true → InHome al e s i)
    (hb : ∀ i, b.uses.has i = true → InHome al e s i) (hc : canApplyB op (b.val e) = true) :
    SameBut (Form d) OnlyTa s (runOps (binCode al imm d op a b) s) ∧
      (runOps (binCode al imm d op a b) s).g d = apply op (a.val e) (b.val e) := by
  unfold binCode
  split
  · next c c' hco =>
    obtain ⟨hcc, hap⟩ := condPair_ok hco
    obtain ⟨S, -, X, Y, hcmp, hh⟩ := cmpCode_ok hal (imm := imm) hq op hcc a b ha hb
    dsimp only
    generalize cmpCode al imm op c c' a b = T at S hcmp hh
    rw [runOps_append]
    have S' : SameBut (Form d) OnlyTa s (runOps T.1 s) := S.mono (fun _ h => .inr h) (fun _ h => h.elim)
    show SameBut _ _ s (step (step (step (runOps T.1 s) T.2.1) (.mvi d 0#32)) (.mvci T.2.2 d 1#32)) ∧
      (step (step (step (runOps T.1 s) T.2.1) (.mvi d 0#32)) (.mvci T.2.2 d 1#32)).g d = _
    rw [hcmp.mvi S.quiet, hap, ← hh]
    generalize runOps T.1 s = u at S'
    have S2 := S'.set (d := d) (.inl rfl) 0#32 (X, Y)
    generalize hu : ({ u with g := upd u.g d 0#32, flags := (X, Y) } : St) = w at S2
    have hwf : w.flags = (X, Y) := by rw [← hu]
    have hwd : w.g d = 0#32 := by rw [← hu]; simp [upd]
    have hs : step w (.mvci T.2.2 d 1#32) =
        if T.2.2.on X Y then { w with g := upd w.g d 1#32, flags := (X, Y) } else w := by
      simp only [step, Backend.exec, age_quiet w S2.quiet, hwf, St.write]
      split
      · simp [← hwf]
      · rfl
    rw [hs]
    split
    · next hb => exact ⟨S2.set (.inl rfl) _ _, by simp [upd, bit, hb]⟩
    · next hb => exact ⟨S2, by rw [hwd]; simp [bit, hb]⟩
  · have general := bin_ok hal hq hd op a b ha hb hc
    have withImm : ∀ (z : Operand) (v : Word) ops, (∀ i, z.uses.has i = true → InHome al e s i) →
        (immForm imm op d (srcReg al scr0 z) v).map (srcCode al scr0 z ++ ·) = some ops →
        SameBut (Form d) OnlyTa s (runOps ops s) ∧ (runOps ops s).g d = apply op (z.val e) v := by
      intro z v ops hz ho
      rw [Option.map_eq_some_iff] at ho
      obtain ⟨ops', h1, rfl⟩ := ho
      obtain ⟨S1, v1⟩ := src_ok hq scr0 z hz
      obtain ⟨S2, v2⟩ := immForm_ok h1 S1.quiet
      rw [runOps_append]
      exact ⟨(S1.mono form_0 (by simp)).trans (S2.mono form_d (by simp)), by rw [v2, v1]⟩
    dsimp only
    split
    · next v =>
      cases ho : (immForm imm op d (srcReg al scr0 a) v).map (srcCode al scr0 a ++ ·) with
      | none => exact general
      | some ops => exact withImm _ _ _ ha ho
    · next v _ =>
      split
      · next hcm =>
        cases ho : (immForm imm op d (srcReg al scr0 b) v).map (srcCode al scr0 b ++ ·) with
        | none => exact general
        | some ops => rw [swaps_ok hcm]; exact withImm _ _ _ hb ho
      · exact general
    · exact general

omit [Vspa.Backend.Outs] in
theorem binCode_straight (al : Alloc) (imm : Binary → Word → Bool) (d : G) (op' : Binary) (a b : Operand) :
    ∀ op ∈ binCode al imm d op' a b, op.straight := by
  have hs : ∀ (t : G) o, ∀ o' ∈ srcCode al t o, o'.straight := fun t o o' h => (srcCode_in al t o o' h).1
  have gen : ∀ op ∈ srcCode al scr0 a ++ (srcCode al scr1 b ++
      selBinary op' d (srcReg al scr0 a) (srcReg al scr1 b) scr1), op.straight := by
    intro op h
    rcases List.mem_append.mp h with h | h
    · exact hs _ _ _ h
    · rcases List.mem_append.mp h with h | h
      · exact hs _ _ _ h
      · exact (selBinary_in op' d _ _ _ ta op h).1
  have wi : ∀ (z : Operand) v ops, (immForm imm op' d (srcReg al scr0 z) v).map (srcCode al scr0 z ++ ·) = some ops →
      ∀ op ∈ ops, op.straight := by
    intro z v ops ho op h
    rw [Option.map_eq_some_iff] at ho
    obtain ⟨ops', h1, rfl⟩ := ho
    rcases List.mem_append.mp h with h | h
    · exact hs _ _ _ h
    · exact (immForm_in h1 op h).1
  have getD : ∀ (z : Operand) v, ∀ op ∈ ((immForm imm op' d (srcReg al scr0 z) v).map (srcCode al scr0 z ++ ·)).getD
      (srcCode al scr0 a ++ (srcCode al scr1 b ++ selBinary op' d (srcReg al scr0 a) (srcReg al scr1 b) scr1)), op.straight := by
    intro z v
    cases ho : (immForm imm op' d (srcReg al scr0 z) v).map (srcCode al scr0 z ++ ·) with
    | none => exact gen
    | some ops => exact wi _ _ _ ho
  have cmp : ∀ c c', ∀ op ∈ (cmpCode al imm op' c c' a b).1 ++ [(cmpCode al imm op' c c' a b).2.1], op.straight := by
    intro c c' op h
    unfold cmpCode at h
    dsimp only at h
    repeat' split at h
    all_goals
      rcases List.mem_append.mp h with h | h
      · first
        | exact hs _ _ _ h
        | (rcases List.mem_append.mp h with h | h <;> exact hs _ _ _ h)
      · cases List.mem_singleton.mp h; rfl
  unfold binCode
  split
  · intro op h
    rcases List.mem_append.mp h with h | h
    · exact cmp _ _ op (List.mem_append_left _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact cmp _ _ _ (List.mem_append_right _ (List.mem_singleton_self _))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> rfl
  · dsimp only
    split
    · exact getD _ _
    · split
      · exact getD _ _
      · exact gen
    · exact gen

/-- What the code of `rv` reads is in place: the values in their homes, or the address of a load halved in its `a` register. -/
def RvIn (al : Alloc) (e : Nat → Word) (s : St) (rv : Rvalue) : Prop :=
  (rv.adrIn al = none ∧ ∀ i, rv.uses.has i = true → InHome al e s i) ∨
    (∃ w i x, rv = .load w (.loc i) ∧ w ≠ .bits8 ∧ al.home i = .adr x ∧ Halves (s.a x) (e i)) ∨
    (∃ b i x, rv = .elem (.loc b) i ∧ al.home b = .adr x ∧ Halves (s.a x) (e b) ∧ ∀ j, i.uses.has j = true → InHome al e s j) ∨
    ∃ sx b i x, rv = .elemH sx (.loc b) i ∧ al.home b = .adr x ∧ Halves (s.a x) (e b) ∧ ∀ j, i.uses.has j = true → InHome al e s j

omit [Vspa.Backend.Outs] in
theorem RvIn.of {al : Alloc} {e : Nat → Word} {s : St} {rv : Rvalue} (hr : rv.reads al = true) (h : ∀ i, rv.uses.has i = true → Held al e s i) :
    RvIn al e s rv := by
  cases ha : rv.adrIn al with
  | none => exact .inl ⟨ha, fun i hi => (h i hi).inHome (Alloc.rv_reads_home hr ha hi)⟩
  | some x =>
    cases rv with
    | load w p =>
      obtain ⟨hw, i, rfl, hx⟩ := Alloc.adrIn_some ha
      have := h i (by simp [Rvalue.uses, Operand.uses, LSet.has_one])
      unfold Held at this; rw [hx] at this
      exact .inr (.inl ⟨w, i, x, rfl, hw, hx, this⟩)
    | elem b i =>
      simp only [Rvalue.reads, Bool.and_eq_true] at hr
      obtain ⟨-, b, rfl, hx⟩ := Alloc.adrIn_some ha
      have := h b (by simp [Rvalue.uses, Operand.uses, LSet.has_or, LSet.has_one])
      unfold Held at this; rw [hx] at this
      exact .inr (.inr (.inl ⟨b, i, x, rfl, hx, this, fun j hj =>
        (h j (by rw [Rvalue.uses, LSet.has_or, hj, Bool.or_true])).inHome (Alloc.reads_home hr.2 hj)⟩))
    | elemH sx b i =>
      simp only [Rvalue.reads, Bool.and_eq_true] at hr
      obtain ⟨-, b, rfl, hx⟩ := Alloc.adrIn_some ha
      have := h b (by simp [Rvalue.uses, Operand.uses, LSet.has_or, LSet.has_one])
      unfold Held at this; rw [hx] at this
      exact .inr (.inr (.inr ⟨sx, b, i, x, rfl, hx, this, fun j hj =>
        (h j (by rw [Rvalue.uses, LSet.has_or, hj, Bool.or_true])).inHome (Alloc.reads_home hr.2 hj)⟩))
    | _ => cases ha

omit [Vspa.Backend.Outs] in
theorem half_toNat (p : Word) : (p >>> 1).toNat = p.toNat / 2 := by simp [Nat.shiftRight_eq_div_pow]

omit [Vspa.Backend.Outs] in
/-- An address in `x`, halved into `ta`. -/
theorem half_ok {s : St} (hq : s.Quiet) (x : G) :
    SameBut (· = scr1) OnlyTa s (runOps [.alui .sr scr1 x 1#32, .toA ta scr1] s) ∧
      (runOps [.alui .sr scr1 x 1#32, .toA ta scr1] s).a ta = s.g x >>> 1 := by
  obtain ⟨hp, hf⟩ := hq
  refine ⟨.of ⟨hp, hf⟩ (by opw) ?_, ?_⟩ <;>
    simp [St.Quiet, runOps, step, Backend.exec, age, St.write, upd, hp, hf, Alu.latency, Alu.eval]

omit [Vspa.Backend.Outs] in
/-- **`ld.x2`**: twice the index beside half the base is half the word's address, also where the sum goes over 2^32. -/
theorem elem_ok {W : G → Prop} {s t : St} {Gd : Nat → Bool} {e : Nat → Word} {m : Nat → Half} {top : Nat} {d r : G} {x : A} {b i : Operand}
    (hq : t.Quiet) (hS : SameBut W OnlyTa s t) (hd : W d) (hAg : ∀ h, Gd h = true → t.mem h = m h) (hr : t.g r = i.val e)
    (hx : Halves (t.a x) (b.val e)) {v : Word} (hv : (Rvalue.elem b i).evalG Gd e m top = some v) :
    SameBut W OnlyTa s (runOps (.ldx2 d x r :: nops 3) t) ∧ (runOps (.ldx2 d x r :: nops 3) t).g d = v := by
  simp only [Rvalue.evalG] at hv
  split at hv
  case isFalse => cases hv
  next hg =>
  simp only [Rvalue.eval, loadValue, Option.some.injEq] at hv
  simp only [wordOk, Bool.and_eq_true] at hg
  have ha : t.idx x r 2 = (elemAddr (b.val e) (i.val e)).toNat / 2 := by
    have h1 := (b.val e).isLt
    unfold Halves at hx
    simp only [St.idx, hr, elemAddr, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hrun : runOps (.ldx2 d x r :: nops 3) t = { t with g := upd t.g d (readWord t.mem ((elemAddr (b.val e) (i.val e)).toNat / 2)) } := by
    obtain ⟨hp, hf⟩ := hq
    rw [← ha]
    simp [nops, runOps, step, Backend.exec, age, St.write, hp, hf]
  rw [hrun]
  refine ⟨hS.set hd _ t.flags, ?_⟩
  simp only [upd, if_true, ← hv, readWord]
  rw [hAg _ hg.1, hAg _ hg.2]

omit [Vspa.Backend.Outs] in
/-- Either form of the load, in a state that differs from `s` in the scratch registers only. -/
theorem elemLd_ok {al : Alloc} {s t : St} {Gd : Nat → Bool} {e : Nat → Word} {m : Nat → Half} {top : Nat} {d : G} {x : A} {b i : Operand}
    (hq : t.Quiet) (hS : SameBut (Form d) OnlyTa s t) (hAg : ∀ h, Gd h = true → t.mem h = m h) (hi : ∀ j, i.uses.has j = true → InHome al e t j)
    (hx : Halves (t.a x) (b.val e)) {v : Word} (hv : (Rvalue.elem b i).evalG Gd e m top = some v) :
    SameBut (Form d) OnlyTa s (runOps (elemLd al d x i) t) ∧ (runOps (elemLd al d x i) t).g d = v := by
  unfold elemLd
  split
  · next k hk =>
    obtain ⟨w, rfl, hw, rfl⟩ : ∃ w, i = .const w ∧ w.toNat < 128 ∧ w.toNat = k := by
      unfold shortIdx at hk; split at hk
      · next w =>
        split at hk
        · next h => exact ⟨w, rfl, Nat.blt_eq.mp h, Option.some.inj hk⟩
        · cases hk
      · cases hk
    simp only [Rvalue.evalG] at hv
    split at hv
    case isFalse => cases hv
    next hg =>
    simp only [Rvalue.eval, loadValue, Option.some.injEq] at hv
    simp only [wordOk, Bool.and_eq_true] at hg
    have ha : t.addr x (2 * w.toNat) = (elemAddr (b.val e) (Operand.val e (.const w))).toNat / 2 := by
      have h1 := (b.val e).isLt
      unfold Halves at hx
      simp only [St.addr, show Operand.val e (.const w) = w from rfl, elemAddr, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (a := w.toNat * 2 ^ 2) (by omega)]
      generalize w.toNat = k at hw ⊢
      omega
    have hrun : runOps (.ld d x (2 * w.toNat) :: nops 3) t = { t with g := upd t.g d (readWord t.mem ((elemAddr (b.val e) (Operand.val e (.const w))).toNat / 2)) } := by
      obtain ⟨hp, hf⟩ := hq
      rw [← ha]
      simp [nops, runOps, step, Backend.exec, age, St.write, hp, hf]
    rw [hrun]
    refine ⟨hS.set (.inl rfl) _ t.flags, ?_⟩
    simp only [upd, if_true, ← hv, readWord]
    rw [hAg _ hg.1, hAg _ hg.2]
  · obtain ⟨h1, v1⟩ := src_ok hq scr0 i hi
    rw [runOps_append]
    refine elem_ok h1.quiet (hS.trans (h1.mono form_0 (by simp))) (.inl rfl) (fun h hg => by rw [h1.mem]; exact hAg h hg) v1 ?_ hv
    rw [h1.a x (fun h => h)]; exact hx

omit [Vspa.Backend.Outs] in
theorem withSign_half (sx : Bool) (h : Half) : withSign sx (h.setWidth 32) = if sx then h.signExtend 32 else h.setWidth 32 := by
  cases sx
  · simp only [withSign, Bool.false_eq_true, if_false]
  · simp only [withSign, if_true, applyUnary, Width.bits]
    rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]

omit [Vspa.Backend.Outs] in
/-- As `elemLd_ok`, for half-words: the index beside half the base is half the address. -/
theorem elemLdH_ok {al : Alloc} {s t : St} {Gd : Nat → Bool} {e : Nat → Word} {m : Nat → Half} {top : Nat} {sx : Bool} {d : G} {x : A} {b i : Operand}
    (hq : t.Quiet) (hS : SameBut (Form d) OnlyTa s t) (hAg : ∀ h, Gd h = true → t.mem h = m h) (hi : ∀ j, i.uses.has j = true → InHome al e t j)
    (hx : Halves (t.a x) (b.val e)) {v : Word} (hv : (Rvalue.elemH sx b i).evalG Gd e m top = some v) :
    SameBut (Form d) OnlyTa s (runOps (elemLdH al sx d x i) t) ∧ (runOps (elemLdH al sx d x i) t).g d = v := by
  simp only [Rvalue.evalG] at hv
  split at hv
  case isFalse => cases hv
  next hg =>
  simp only [Rvalue.eval, loadValue, Option.some.injEq, withSign_half] at hv
  rw [← hAg _ hg] at hv
  unfold elemLdH
  split
  · next k hk =>
    obtain ⟨w, rfl, hw, rfl⟩ : ∃ w, i = .const w ∧ w.toNat < 128 ∧ w.toNat = k := by
      unfold shortIdx at hk; split at hk
      · next w =>
        split at hk
        · next h => exact ⟨w, rfl, Nat.blt_eq.mp h, Option.some.inj hk⟩
        · cases hk
      · cases hk
    have ha : t.addr x w.toNat = (halfAddr (b.val e) (Operand.val e (.const w))).toNat / 2 := by
      have h1 := (b.val e).isLt
      unfold Halves at hx
      simp only [St.addr, show Operand.val e (.const w) = w from rfl, halfAddr, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (a := w.toNat * 2 ^ 1) (by omega)]
      generalize w.toNat = k at hw ⊢
      omega
    have hrun : runOps ((if sx then .ldhs d x w.toNat else .ldh d x w.toNat) :: nops 3) t = { t with g := upd t.g d v } := by
      obtain ⟨hp, hf⟩ := hq
      rw [← hv, ← ha]
      cases sx <;> simp [nops, runOps, step, Backend.exec, age, St.write, hp, hf]
    rw [hrun]
    exact ⟨hS.set (.inl rfl) _ t.flags, by simp [upd]⟩
  · obtain ⟨h1, v1⟩ := src_ok hq scr0 i hi
    rw [runOps_append]
    generalize runOps (srcCode al scr0 i) t = u at h1 v1
    have hx' : Halves (u.a x) (b.val e) := by rw [h1.a x (fun h => h)]; exact hx
    have ha : u.idx x (srcReg al scr0 i) 1 = (halfAddr (b.val e) (i.val e)).toNat / 2 := by
      have h1 := (b.val e).isLt
      unfold Halves at hx'
      simp only [St.idx, v1, halfAddr, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      omega
    have hrun : runOps ((if sx then .ldhsx d x (srcReg al scr0 i) else .ldhx d x (srcReg al scr0 i)) :: nops 3) u = { u with g := upd u.g d v } := by
      obtain ⟨hp, hf⟩ := h1.quiet
      rw [← hv, ← ha, ← h1.mem]
      cases sx <;> simp [nops, runOps, step, Backend.exec, age, St.write, hp, hf]
    rw [hrun]
    exact ⟨(hS.trans (h1.mono form_0 (by simp))).set (.inl rfl) _ u.flags, by simp [upd]⟩

omit [Vspa.Backend.Outs] in
/-- **The code of an rvalue.** Where MIR's rvalue has the value `v`, its code leaves `v` in `d` and
changes nothing else but the scratch registers, `ta` and the flags. -/
theorem rv_ok {al : Alloc} (hal : al.Good) {imm : Binary → Word → Bool} {e : Nat → Word} {s : St}
    {Gd : Nat → Bool} {m : Nat → Half} {n : Nat} (hq : s.Quiet) (hf : Fits s.sp n)
    (hAg : ∀ h, Gd h = true → s.mem h = m h) {d : G} (hd : scr1 ≠ d) (rv : Rvalue)
    (hok : rv.okH n = true) (hl : RvIn al e s rv) {v : Word}
    (hv : rv.evalG Gd e m (2 * s.sp.toNat) = some v) :
    SameBut (Form d) OnlyTa s (runOps (rvCode al imm d rv) s) ∧ (runOps (rvCode al imm d rv) s).g d = v := by
  rcases hl with ⟨hna, hl⟩ | ⟨w, i, x, rfl, hw, hx, hax⟩ | ⟨b, i, x, rfl, hx, hax, hi⟩ | ⟨sx, b, i, x, rfl, hx, hax, hi⟩
  rotate_left
  · have hc : rvCode al imm d (.load w (.loc i)) = ldAt w d x :: nops 3 := by simp only [rvCode, Alloc.adrIn_loc hw hx]
    rw [hc, ldAt_ok hw hq, hax.addr]
    refine ⟨⟨hq, rfl, rfl, fun _ _ => rfl, fun y hy => by simp [upd, show y ≠ d from fun e => hy (.inl e)], ⟨rfl, rfl, rfl, rfl, rfl⟩⟩, ?_⟩
    simp only [upd, if_true]
    exact loadAt_eq hw hAg hv
  · simp only [rvCode, Alloc.adrIn, hx]
    exact elemLd_ok hq (.refl _ _ hq) hAg hi hax hv
  · simp only [rvCode, Alloc.adrIn, hx]
    exact elemLdH_ok hq (.refl _ _ hq) hAg hi hax hv
  cases rv with
  | use o =>
    obtain ⟨h1, h2⟩ := move_ok hq d o hl
    simp only [Rvalue.evalG, Rvalue.eval, Option.some.injEq] at hv
    exact ⟨h1.mono form_d (by simp), h2.trans hv⟩
  | unary op o =>
    obtain ⟨h1, v1⟩ := src_ok hq scr0 o hl
    simp only [Rvalue.evalG, Rvalue.eval, Option.some.injEq] at hv
    simp only [rvCode]
    rw [runOps_append]
    exact ⟨(h1.mono form_0 (by simp)).trans (.of h1.quiet (fun o' ho =>
      opW_of (selUnary_in op _ _ d ta o' ho) (by simp [Form]) (by simp [Form]) rfl) (selUnary_quiet op _ _ _ h1.quiet)),
      by rw [unary_ok op _ _ _ h1.quiet, v1]; exact hv⟩
  | binary op a b =>
    simp only [Rvalue.evalG, Rvalue.eval] at hv
    split at hv
    case isFalse => cases hv
    case isTrue hc =>
    simp only [Option.some.injEq] at hv; subst hv
    have ha : ∀ i, a.uses.has i = true → InHome al e s i := fun i hi =>
      hl i (by simp only [Rvalue.uses, LSet.has_or, hi, Bool.true_or])
    have hb : ∀ i, b.uses.has i = true → InHome al e s i := fun i hi =>
      hl i (by simp only [Rvalue.uses, LSet.has_or, hi, Bool.or_true])
    exact binCode_ok hal hq hd op a b ha hb hc
  | load w p =>
    obtain ⟨h1, v1⟩ := src_ok hq scr0 p hl
    simp only [Rvalue.adrIn] at hna
    simp only [rvCode, hna]
    rw [runOps_append]
    refine ⟨(h1.mono form_0 (by simp)).trans (.of h1.quiet (fun o' ho =>
      opW_of (selLoad_in w _ _ _ ta o' ho) (by simp [Form]) (by simp [Form]) rfl) (selLoad_quiet _ _ _ _ _ _ h1.quiet)), ?_⟩
    cases w with
    | bits8 =>
      simp only [Rvalue.evalG] at hv
      split at hv
      case isFalse => cases hv
      next hg =>
      simp only [Rvalue.eval, loadValue, Option.some.injEq] at hv
      rw [load8_ok _ _ _ _ _ h1.quiet hd (srcReg_ne p hal.s1 scr_ne).symm, v1, h1.mem, ← hv]
      simp only [byteView]; rw [hAg _ hg]
    | bits16 =>
      simp only [Rvalue.evalG] at hv
      split at hv
      case isFalse => cases hv
      next hg =>
      simp only [Rvalue.eval, loadValue, Option.some.injEq] at hv
      rw [load16_ok _ _ _ _ _ h1.quiet, v1, h1.mem, ← hv, hAg _ hg]
    | bits32 =>
      simp only [Rvalue.evalG] at hv
      split at hv
      case isFalse => cases hv
      next hg =>
      simp only [Rvalue.eval, loadValue, Option.some.injEq] at hv
      simp only [wordOk, Bool.and_eq_true] at hg
      rw [load32_ok _ _ _ _ _ h1.quiet, v1, h1.mem, ← hv]
      simp only [readWord]
      rw [hAg _ hg.1, hAg _ hg.2]
  | elem b i =>
    have hb : ∀ j, b.uses.has j = true → InHome al e s j := fun j hj => hl j (by simp only [Rvalue.uses, LSet.has_or, hj, Bool.true_or])
    have hi : ∀ j, i.uses.has j = true → InHome al e s j := fun j hj => hl j (by simp only [Rvalue.uses, LSet.has_or, hj, Bool.or_true])
    simp only [Rvalue.adrIn] at hna
    simp only [rvCode, hna]
    rw [runOps_append, runOps_append]
    obtain ⟨h1, v1⟩ := src_ok hq scr0 b hb
    generalize runOps (srcCode al scr0 b) s = t at h1 v1
    obtain ⟨h2, v2⟩ := half_ok h1.quiet (srcReg al scr0 b)
    generalize runOps [.alui .sr scr1 (srcReg al scr0 b) 1#32, .toA ta scr1] t = u at h2 v2
    have h12 : SameBut (fun r => r = scr0 ∨ r = scr1) OnlyTa s u := (h1.mono (fun _ => .inl) (by simp)).trans (h2.mono (fun _ => .inr) fun _ h => h)
    have hi' : ∀ j, i.uses.has j = true → InHome al e u j := fun j hj => h12.inHome (hi j hj) fun r hr h => by
      rcases h with rfl | rfl
      · exact hal.s0 j hr
      · exact hal.s1 j hr
    refine elemLd_ok h2.quiet (h12.mono (fun _ => .inr) fun _ h => h) (fun h hg => by rw [h12.mem]; exact hAg h hg) hi' ?_ hv
    rw [v2, v1]; exact Halves.shift _
  | elemH sx b i =>
    have hb : ∀ j, b.uses.has j = true → InHome al e s j := fun j hj => hl j (by simp only [Rvalue.uses, LSet.has_or, hj, Bool.true_or])
    have hi : ∀ j, i.uses.has j = true → InHome al e s j := fun j hj => hl j (by simp only [Rvalue.uses, LSet.has_or, hj, Bool.or_true])
    simp only [Rvalue.adrIn] at hna
    simp only [rvCode, hna]
    rw [runOps_append, runOps_append]
    obtain ⟨h1, v1⟩ := src_ok hq scr0 b hb
    generalize runOps (srcCode al scr0 b) s = t at h1 v1
    obtain ⟨h2, v2⟩ := half_ok h1.quiet (srcReg al scr0 b)
    generalize runOps [.alui .sr scr1 (srcReg al scr0 b) 1#32, .toA ta scr1] t = u at h2 v2
    have h12 : SameBut (fun r => r = scr0 ∨ r = scr1) OnlyTa s u := (h1.mono (fun _ => .inl) (by simp)).trans (h2.mono (fun _ => .inr) fun _ h => h)
    have hi' : ∀ j, i.uses.has j = true → InHome al e u j := fun j hj => h12.inHome (hi j hj) fun r hr h => by
      rcases h with rfl | rfl
      · exact hal.s0 j hr
      · exact hal.s1 j hr
    refine elemLdH_ok h2.quiet (h12.mono (fun _ => .inr) fun _ h => h) (fun h hg => by rw [h12.mem]; exact hAg h hg) hi' ?_ hv
    rw [v2, v1]; exact Halves.shift _
  | addrOf l =>
    have hln : l < n := by simpa [Rvalue.okH] using hok
    obtain ⟨h1, h2⟩ := addr_ok hq d l hf.lt (by have := hf.le; omega)
    simp only [Rvalue.evalG, Rvalue.eval, Option.some.injEq] at hv
    exact ⟨h1.mono form_d (by simp), h2.trans hv⟩

/-! ## Writing a local -/

/-- `t` is `s` after local `l` got the value `v` in its home: its register or its frame word, and no
other but the scratch registers, `ta` and the flags. -/
structure Wrote (al : Alloc) (l : Nat) (v : Word) (s t : St) : Prop where
  quiet : t.Quiet
  sp : t.sp = s.sp
  a : ∀ x, x ≠ ta → al.home l ≠ .adr x → t.a x = s.a x
  adr : ∀ x, al.home l = .adr x → Halves (t.a x) v
  g : ∀ r, r ≠ scr0 → r ≠ scr1 → al.home l ≠ .reg r → t.g r = s.g r
  mem : t.mem = if al.home l = .frame then writeWord s.mem (slotH s.sp l) v else s.mem
  keeps : Keeps s t

omit [Vspa.Backend.Outs] in
/-- Local `i` behind a write to `l`: `l` itself, or one that shares no register with it unless it has
the same value. -/
theorem Wrote.holds {al : Alloc} (hal : al.Good) {l : Nat} {v : Word} {s t : St} (h : Wrote al l v s t)
    {n : Nat} (hf : Fits s.sp n) (hln : l < n) (hv : ∀ r, al.home l = .reg r → t.g r = v)
    {e : Nat → Word} {out same : LSet} (hw : al.writes out same l = true)
    (hsame : ∀ i, same.has i = true → e i = v) (hout : ∀ i, out.has i = true → i < n)
    (hs : ∀ i, out.has i = true → i ≠ l → Held al e s i) : HoldsAt al out (setL e l v) t := by
  rw [holdsAt_iff]
  intro i hi
  have hw : (!al.arrays.has l && match al.home l with
    | .frame => Nat.ble l maxNear
    | .reg r => LSet.sub (out &&& al.inReg r.val) (LSet.one l ||| same)
    | .dead => !out.has l
    | .fused => false
    | .adr a => LSet.sub (out &&& al.inAdr a.val) (LSet.one l)) = true := hw
  rw [Bool.and_eq_true] at hw
  replace hw := hw.2
  by_cases hil : i = l
  · subst hil
    unfold Held
    simp only [setL, if_true]
    cases hr : al.home i with
    | frame =>
      dsimp only
      rw [h.mem, if_pos hr, h.sp]; exact readWord_writeWord _ _ _
    | reg r => exact hv r hr
    | adr x => exact h.adr x hr
    | dead => rw [hr] at hw; simp [hi] at hw
    | fused => rw [hr] at hw; cases hw
  · have hsi := hs i hi hil
    unfold Held at hsi ⊢
    simp only [setL, hil, if_false]
    cases hri : al.home i with
    | frame =>
      rw [hri] at hsi; dsimp only at hsi ⊢
      rw [h.mem, h.sp]
      split
      · have := hf.le; have := hout i hi
        rw [readWord_writeWord_ne _ _ _ _ (slot_ne s.sp l i (Ne.symm hil) (by omega) (by omega))]
        exact hsi
      · exact hsi
    | reg r =>
      rw [hri] at hsi; dsimp only at hsi ⊢
      by_cases hrl : al.home l = .reg r
      · rw [hrl] at hw
        have := LSet.sub_spec hw (i := i) (by rw [LSet.has_and, hi, Alloc.home_reg hri]; rfl)
        rw [LSet.has_or, LSet.has_one, Bool.or_eq_true] at this
        rcases this with h' | h'
        · exact absurd (of_decide_eq_true h').symm hil
        · rw [hv r hrl, hsame i h']
      · rw [h.g r (fun h' => hal.s0 i (by rw [hri, h'])) (fun h' => hal.s1 i (by rw [hri, h'])) hrl]
        exact hsi
    | adr x =>
      rw [hri] at hsi; dsimp only at hsi ⊢
      refine (h.a x (Alloc.home_ta hri) fun hl => ?_).symm ▸ hsi
      rw [hl] at hw
      have := LSet.sub_spec hw (i := i) (by rw [LSet.has_and, hi, (Alloc.home_adr hri).2]; rfl)
      rw [LSet.has_one] at this
      exact hil (of_decide_eq_true this).symm
    | dead => rw [hri] at hsi; exact hsi.elim
    | fused => rw [hri] at hsi; exact hsi.elim

/-! ## Assignments -/

/-- An address in `x`, halved into `a`. -/
def toAdr (a : A) (x : G) : List Op := [.alui .sr scr0 x 1#32, .toA a scr0]

/-- `l := rv`: into its register, or `scr0` and a store into the frame; nothing for a dead local. -/
def assignCode (al : Alloc) (imm : Binary → Word → Bool) (l : Nat) (rv : Rvalue) : List Op :=
  match al.home l with
  | .reg r => rvCode al imm r rv
  | .frame => match rv with
    -- a register goes to the frame as it is
    | .use (.loc i) => srcCode al scr0 (.loc i) ++ [.stSp (2 * (l + 2)) (srcReg al scr0 (.loc i))]
    | _ => rvCode al imm scr0 rv ++ [.stSp (2 * (l + 2)) scr0]
  | .adr a => rvCode al imm scr0 rv ++ toAdr a scr0
  | _ => []

omit [Vspa.Backend.Outs] in
/-- What the check and the live sets say about an assignment to a local that is not dead. -/
theorem assign_live {al : Alloc} (hal : al.Good) {e : Nat → Word} {s : St} {ex : List LSet} {out : LSet}
    {l : Nat} {rv : Rvalue} (hdd : al.home l ≠ .dead) (hck : al.okS ex out (.assign l rv) = true)
    (hh : HoldsAt al (Stmt.live al.dead ex out (.assign l rv)) e s) :
    al.writes out rv.source l = true ∧ RvIn al e s rv ∧
      ∀ i, out.has i = true → i ≠ l → Held al e s i := by
  have hck : (match al.home l with
    | .dead => al.writes out 0 l
    | _ => rv.reads al && al.writes out rv.source l) = true := by
    rw [Alloc.okS] at hck; exact hck
  have hdl : al.dead.has l = false := by
    cases h : al.dead.has l with
    | false => rfl
    | true => exact absurd (hal.dead l h) hdd
  have hck : rv.reads al = true ∧ al.writes out rv.source l = true := by
    cases hr : al.home l with
    | dead => exact absurd hr hdd
    | _ => rw [hr] at hck; exact Bool.and_eq_true _ _ ▸ hck
  have key : ∀ i, (rv.uses.has i = true ∨ (out.has i = true ∧ i ≠ l)) → Held al e s i := fun i hi => hh i ?_
  · exact ⟨hck.2, .of hck.1 fun i hi => key i (.inl hi), fun i h1 h2 => key i (.inr ⟨h1, h2⟩)⟩
  · rw [Stmt.live, hdl]
    simp only [Bool.false_eq_true, if_false, LSet.has_or, LSet.has_del, LSet.has_one]
    rcases hi with hi | ⟨h1, h2⟩
    · rw [hi]; simp
    · rw [h1, decide_eq_false (Ne.symm h2)]; rfl

omit [Vspa.Backend.Outs] in
/-- **An assignment, whatever its code:** if the run wrote the value into the local's home, every local
live behind it is in its home. -/
theorem wrote_assign {al : Alloc} (hal : al.Good) {e : Nat → Word} {s t : St}
    {Gd : Nat → Bool} {m : Nat → Half} {n : Nat} (hf : Fits s.sp n)
    {ex : List LSet} {out : LSet} {l : Nat} {rv : Rvalue} (hln : l < n) (hout : ∀ i, out.has i = true → i < n)
    (hck : al.okS ex out (.assign l rv) = true)
    (hh : HoldsAt al (Stmt.live al.dead ex out (.assign l rv)) e s) {v : Word}
    (hv : rv.evalG Gd e m (2 * s.sp.toNat) = some v) (w : Wrote al l v s t)
    (hg : ∀ r, al.home l = .reg r → t.g r = v) : HoldsAt al out (setL e l v) t := by
  by_cases hdd : al.home l = .dead
  · have hdl : al.dead.has l = true := by
      unfold Alloc.home at hdd
      split at hdd
      · cases hdd
      · split at hdd
        · assumption
        · split at hdd
          · cases hdd
          · split at hdd <;> cases hdd
    have hck : al.writes out 0 l = true := by rw [Alloc.okS, hdd] at hck; exact hck
    refine w.holds hal hf hln hg hck (fun i hi => by rw [LSet.not_has_zero] at hi; cases hi) hout
      fun i hi _ => holdsAt_iff.mp hh i ?_
    rw [Stmt.live, hdl]; exact hi
  · obtain ⟨hw, hlive⟩ := assign_live hal hdd hck hh
    refine w.holds hal hf hln hg hw (fun i hi => ?_) hout fun i h1 h2 => hlive.2 i h1 h2
    cases rv with
    | use o =>
      cases o with
      | loc j =>
        have : j = i := by simpa [Rvalue.source, Operand.uses, LSet.has_one] using hi
        subst this
        simpa [Rvalue.evalG, Rvalue.eval, Operand.val] using hv
      | const w => simp [Rvalue.source, Operand.uses, LSet.not_has_zero] at hi
    | _ => simp [Rvalue.source, LSet.not_has_zero] at hi

omit [Vspa.Backend.Outs] in
/-- Nothing to do for a local that is neither in a register nor in the frame. -/
theorem wrote_none {al : Alloc} {l : Nat} {v : Word} {s : St} (hq : s.Quiet) (h : al.home l ≠ .frame)
    (ha : ∀ x, al.home l ≠ .adr x) : Wrote al l v s s :=
  ⟨hq, rfl, fun _ _ _ => rfl, fun x hx => absurd hx (ha x), fun _ _ _ _ => rfl, by rw [if_neg h], Keeps.refl s⟩

omit [Vspa.Backend.Outs] in
/-- A value computed in the local's register. -/
theorem wrote_reg {al : Alloc} {l : Nat} {r : G} (hr : al.home l = .reg r) {v : Word} {s t : St}
    (S : SameBut (Form r) OnlyTa s t) : Wrote al l v s t :=
  ⟨S.quiet, S.sp, fun x h _ => S.a x h, fun x hx => (by rw [hr] at hx; cases hx), fun x h1 h2 h3 => S.g x (by
    rintro (h | h | h)
    · exact h3 (by rw [hr, h])
    · exact h1 h
    · exact h2 h), by rw [S.mem, hr]; simp, S.keeps⟩

omit [Vspa.Backend.Outs] in
/-- A value in a register `x`, stored into the local's frame word. -/
theorem wrote_frame {al : Alloc} {l : Nat} (hr : al.home l = .frame) {v : Word} {s u : St} {x : G}
    (S : SameBut (Form scr0) OnlyTa s u) (hx : u.g x = v) : Wrote al l v s (step u (.stSp (2 * (l + 2)) x)) := by
  have hu : step u (.stSp (2 * (l + 2)) x) = { u with mem := writeWord s.mem (slotH s.sp l) v } := by
    simp only [step, Backend.exec, age_quiet u S.quiet, hx, S.mem, S.sp, slotH]
  rw [hu]
  exact ⟨S.quiet, S.sp, fun x h _ => S.a x h, fun x hx => (by rw [hr] at hx; cases hx), fun x h1 h2 _ => S.g x (by simp [h1, h2]),
    by rw [if_pos hr], ⟨S.keeps.1, S.keeps.2, S.keeps.3, S.keeps.4, S.keeps.5⟩⟩

omit [Vspa.Backend.Outs] in
/-- An address in a register `x`, halved into the local's `a` register. -/
theorem wrote_adr {al : Alloc} {l : Nat} {a : A} (hr : al.home l = .adr a) {v : Word} {s u : St} {x : G}
    (S : SameBut (Form scr0) OnlyTa s u) (hx : u.g x = v) : Wrote al l v s (runOps (toAdr a x) u) := by
  have hu : runOps (toAdr a x) u = { u with g := upd u.g scr0 (v >>> 1), a := upd u.a a (v >>> 1) } := by
    obtain ⟨hp, hf⟩ := S.quiet
    simp [toAdr, runOps, step, Backend.exec, age, St.write, Alu.latency, Alu.eval, upd, hp, hf, hx]
  rw [hu]
  refine ⟨S.quiet, S.sp, fun y h1 h2 => ?_, fun y hy => ?_, fun y h1 h2 _ => ?_, by rw [hr]; simpa using S.mem,
    ⟨S.keeps.1, S.keeps.2, S.keeps.3, S.keeps.4, S.keeps.5⟩⟩
  · show upd u.a a _ y = _
    rw [upd, if_neg (fun h => h2 (by rw [hr, h]))]; exact S.a y h1
  · rw [hr] at hy; cases hy; simp only [upd, if_true]; exact .shift v
  · show upd u.g scr0 _ y = _
    rw [upd, if_neg h1]; exact S.g y (by simp [h1, h2])

omit [Vspa.Backend.Outs] in
/-- **An assignment.** -/
theorem assign_ok {al : Alloc} (hal : al.Good) {imm : Binary → Word → Bool} {e : Nat → Word} {s : St}
    {Gd : Nat → Bool} {m : Nat → Half} {n : Nat} (hq : s.Quiet) (hf : Fits s.sp n)
    (hAg : ∀ h, Gd h = true → s.mem h = m h) {ex : List LSet} {out : LSet} (l : Nat) (rv : Rvalue)
    (hln : l < n) (hout : ∀ i, out.has i = true → i < n) (hok : rv.okH n = true)
    (hck : al.okS ex out (.assign l rv) = true)
    (hh : HoldsAt al (Stmt.live al.dead ex out (.assign l rv)) e s) {v : Word}
    (hv : rv.evalG Gd e m (2 * s.sp.toNat) = some v) :
    let t := runOps (assignCode al imm l rv) s
    HoldsAt al out (setL e l v) t ∧ Wrote al l v s t := by
  intro t
  have key : Wrote al l v s t ∧ ∀ r, al.home l = .reg r → t.g r = v := by
    show Wrote al l v s (runOps (assignCode al imm l rv) s) ∧
      ∀ r, _ → (runOps (assignCode al imm l rv) s).g r = v
    unfold assignCode
    cases hr : al.home l with
    | dead => exact ⟨wrote_none hq (by rw [hr]; simp) (by rw [hr]; simp), fun r h => by cases h⟩
    | fused => exact ⟨wrote_none hq (by rw [hr]; simp) (by rw [hr]; simp), fun r h => by cases h⟩
    | adr a =>
      have hl := (assign_live hal (by rw [hr]; simp) hck hh).2.1
      refine ⟨?_, fun r h => by cases h⟩
      obtain ⟨S, hg⟩ := rv_ok hal (imm := imm) hq hf hAg (d := scr0) scr_ne.symm rv hok
        hl hv
      dsimp only
      rw [runOps_append]
      exact wrote_adr hr S hg
    | reg r =>
      have hl := (assign_live hal (by rw [hr]; simp) hck hh).2.1
      obtain ⟨S, hg⟩ := rv_ok hal (imm := imm) hq hf hAg (d := r)
        (fun h => hal.s1 l (by rw [hr, h])) rv hok hl hv
      exact ⟨wrote_reg hr S, fun x hx => by cases hx; exact hg⟩
    | frame =>
      have hl := (assign_live hal (by rw [hr]; simp) hck hh).2.1
      refine ⟨?_, fun r h => by cases h⟩
      dsimp only
      split
      · next i =>
        obtain ⟨S, hg⟩ := src_ok hq scr0 (.loc i) (hl.resolve_right (by rintro (⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩) <;> cases h)).2
        simp only [Rvalue.evalG, Rvalue.eval, Option.some.injEq] at hv
        rw [runOps_append]
        exact wrote_frame hr (S.mono form_0 (by simp)) (hg.trans hv)
      · obtain ⟨S, hg⟩ := rv_ok hal (imm := imm) hq hf hAg (d := scr0) scr_ne.symm rv hok
          hl hv
        rw [runOps_append]
        exact wrote_frame hr S hg
  exact ⟨wrote_assign hal hf hln hout hck hh hv key.1 key.2, key.1⟩

/-! ## A store of a byte -/

section
set_option linter.unusedSimpArgs false

/-- The first half of a byte store: the half-word address in `ta`, and `p % 2` in the flags. -/
def byteAddr (p : G) : List Op :=
  [.alui .and scr1 p 1#32, .cmpi scr1 0#32, .alui .sr scr0 p 1#32, .toA ta scr0]

/-- The second half, for the value in `v`: the byte in its place, xored with the old half-word, masked, xored
again. It reads the half-word twice and so needs no third scratch register. -/
def byteMerge (v : G) : List Op :=
  [.alui .sl scr0 v 8#32, .mv scr1 v, .mvc .ne scr1 scr0] ++ (.ldh scr0 ta 0 :: nops 3) ++
    [.alu .xor scr1 scr1 scr0, .mvi scr0 0xFF#32, .mvci .ne scr0 0xFF00#32, .alu .and scr1 scr1 scr0] ++
    (.ldh scr0 ta 0 :: nops 3) ++ [.alu .xor scr0 scr0 scr1, .sth ta 0 scr0]

omit [Vspa.Backend.Outs] in
theorem xor_back (a b : Bool) : (a ^^ (b ^^ a)) = b := by cases a <;> cases b <;> rfl

omit [Vspa.Backend.Outs] in
theorem byte_even (h : Half) (v : Word) :
    (h.setWidth 32 ^^^ ((v ^^^ h.setWidth 32) &&& 0xFF#32)).setWidth 16 = setByte h 0 v := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨
    i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp [setByte, BitVec.getElem_setWidth, xor_back]

omit [Vspa.Backend.Outs] in
theorem byte_odd (h : Half) (v : Word) :
    (h.setWidth 32 ^^^ ((v <<< 8 ^^^ h.setWidth 32) &&& 0xFF00#32)).setWidth 16 = setByte h 1 v := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨
    i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp [setByte, BitVec.getElem_setWidth, xor_back]

omit [Vspa.Backend.Outs] in
theorem byteAddr_ok {s : St} (hq : s.Quiet) (p : G) (hp : p ≠ scr1) :
    SameBut Scr OnlyTa s (runOps (byteAddr p) s) ∧
      (∀ m, ({ runOps (byteAddr p) s with mem := m }).addr ta 0 = (s.g p).toNat / 2) ∧
      (runOps (byteAddr p) s).flags = (s.g p &&& 1#32, ((0#32 : Word) : FlagY)) := by
  have hq0 := hq
  obtain ⟨h1, h2⟩ := hq
  refine ⟨.of hq0 (by unfold byteAddr; opw; exact ⟨.inr rfl, .inl rfl⟩) ?_, fun m => ?_, ?_⟩ <;>
    simp [byteAddr, St.Quiet, runOps, step, Backend.exec, age, St.write, upd, h1, h2, Alu.eval, Alu.latency, St.addr, half_mod,
      Nat.shiftRight_eq_div_pow, hp, scr_ne, Ne.symm scr_ne]

omit [Vspa.Backend.Outs] in
theorem src_flags {al : Alloc} {s : St} (hq : s.Quiet) (t : G) (o : Operand) :
    (runOps (srcCode al t o) s).flags = s.flags := by
  obtain ⟨h1, h2⟩ := hq
  cases o with
  | const v => simp [srcCode, runOps, step, Backend.exec, age, St.write, h1, h2]
  | loc i =>
    simp only [srcCode]
    cases al.home i <;> simp [nops, runOps, step, Backend.exec, age, St.write, h1, h2]

omit [Vspa.Backend.Outs] in
theorem parity (p : Word) : (p &&& 1#32 = 0#32) ↔ p.toNat % 2 = 0 := by
  rw [← BitVec.toNat_inj]; simp [BitVec.toNat_and, Nat.and_one_is_mod]

omit [Vspa.Backend.Outs] in
theorem byteMerge_ok {s : St} (hq : s.Quiet) (v : G) (hv : v ≠ scr0) {p : Word} (hf : s.flags = (p &&& 1#32, ((0#32 : Word) : FlagY)))
    (ha : s.addr ta 0 = p.toNat / 2) :
    let t := runOps (byteMerge v) s
    t.mem = storeEffect s.mem .bits8 p (s.g v) ∧ t.Quiet ∧ t.sp = s.sp ∧ (∀ x, t.a x = s.a x) ∧ Keeps s t ∧
      (∀ r, r ≠ scr0 → r ≠ scr1 → t.g r = s.g r) := by
  intro t
  obtain ⟨h1, h2⟩ := hq
  simp only [St.addr, Nat.add_zero, Nat.reducePow] at ha
  by_cases hz : p.toNat % 2 = 0
  · have hc : (Cond.ne.holds (p &&& 1#32) 0#32) = false := by simp [Cond.holds, (parity p).2 hz]
    refine ⟨?_, ?_, ?_, fun x => ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, fun r hr hr' => ?_⟩ <;>
      simp [t, byteMerge, nops, St.Quiet, runOps, step, Backend.exec, age, St.write, upd, h1, h2, Alu.eval, Alu.latency,
        St.addr, hv, hf, hc, scr_ne, Ne.symm scr_ne, *]
    simp [storeEffect, hz, ← byte_even]
  · have hz1 : p.toNat % 2 = 1 := by omega
    have hc : (Cond.ne.holds (p &&& 1#32) 0#32) = true := by
      have := mt (parity p).1 hz; simp [Cond.holds, this]
    refine ⟨?_, ?_, ?_, fun x => ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, fun r hr hr' => ?_⟩ <;>
      simp [t, byteMerge, nops, St.Quiet, runOps, step, Backend.exec, age, St.write, upd, h1, h2, Alu.eval, Alu.latency,
        St.addr, hv, hf, hc, scr_ne, Ne.symm scr_ne, *]
    simp [storeEffect, hz1, ← byte_odd]

end

/-! ## Stores -/

/-- `*p := v`. -/
def storeCode (al : Alloc) (w : Width) (p v : Operand) : List Op :=
  match w with
  | .bits8 => srcCode al scr0 p ++ (byteAddr (srcReg al scr0 p) ++ (srcCode al scr1 v ++ byteMerge (srcReg al scr1 v)))
  | w => match al.adrIn w p with
    | some x => srcCode al scr1 v ++ [stAt w x (srcReg al scr1 v)]
    | none => srcCode al scr0 p ++ (srcCode al scr1 v ++ selStore w (srcReg al scr0 p) (srcReg al scr1 v) scr0 scr0 scr0 ta)

/-- The op of a store by index. -/
def stIdx (h : Bool) (x : A) (i s : G) : Op := if h then .sthx x i s else .stx2 x i s

/-- The store at index `i` of the array whose address `x` holds halved. A short index stands in the op. -/
def storeAt (al : Alloc) (h : Bool) (x : A) (i v : Operand) : List Op := match shortIdx i with
  | some k => srcCode al scr1 v ++ [if h then .sth x k (srcReg al scr1 v) else .st x (2 * k) (srcReg al scr1 v)]
  | none => srcCode al scr0 i ++ (srcCode al scr1 v ++ [stIdx h x (srcReg al scr0 i) (srcReg al scr1 v)])

/-- `store b[i] v` as one op. -/
def storeElem (al : Alloc) (h : Bool) (b i v : Operand) : List Op :=
  match al.adrIn (idxW h) b with
  | some x => storeAt al h x i v
  | none => (srcCode al scr0 b ++ [.alui .sr scr1 (srcReg al scr0 b) 1#32, .toA ta scr1]) ++ storeAt al h ta i v

omit [Vspa.Backend.Outs] in
theorem storeElem_tail {al : Alloc} (h : Bool) (hal : al.Good) {e : Nat → Word} {s : St} (hq : s.Quiet) {x : A} {b : Word} (i v : Operand)
    (hx : Halves (s.a x) b) (hi : ∀ j, i.uses.has j = true → InHome al e s j) (hv : ∀ j, v.uses.has j = true → InHome al e s j) :
    ∃ u, SameBut Scr OnlyTa s u ∧ runOps (storeAt al h x i v) s =
      { u with mem := storeEffect s.mem (idxW h) (idxAddr h b (i.val e)) (v.val e) } := by
  unfold storeAt
  split
  · next k hk =>
    obtain ⟨w, rfl, hw, rfl⟩ : ∃ w, i = .const w ∧ w.toNat < 128 ∧ w.toNat = k := by
      unfold shortIdx at hk; split at hk
      · next w =>
        split at hk
        · next h => exact ⟨w, rfl, Nat.blt_eq.mp h, Option.some.inj hk⟩
        · cases hk
      · cases hk
    obtain ⟨h1, v1⟩ := src_ok hq scr1 v hv
    have ha := h1.a x fun h => h
    rw [runOps_append]
    generalize runOps (srcCode al scr1 v) s = u at *
    refine ⟨u, h1.mono (W' := Scr) (X' := OnlyTa) (fun _ h => .inr h) (by simp), ?_⟩
    have hadr : u.addr x (if h then w.toNat else 2 * w.toNat) = (idxAddr h b (Operand.val e (.const w))).toNat / 2 := by
      have h1 := b.isLt
      unfold Halves at hx
      simp only [St.addr, ha, show Operand.val e (.const w) = w from rfl]
      generalize hn : w.toNat = k at hw
      cases h <;>
      · simp only [idxAddr, Bool.false_eq_true, if_false, if_true, halfAddr, elemAddr, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hn]
        omega
    cases h <;> simp only [Bool.false_eq_true, if_false, if_true] at hadr <;>
      simp only [idxW, Bool.false_eq_true, if_false, if_true, runOps, step, Backend.exec, age_quiet u h1.quiet, hadr, v1, h1.mem, storeEffect]
  obtain ⟨h1, v1⟩ := src_ok hq scr0 i hi
  obtain ⟨h2, v2⟩ := src_ok h1.quiet scr1 v fun j hj => h1.inHome (hv j hj) fun r hr h => hal.s0 j (by rw [hr, h])
  have vi := (h2.g (srcReg al scr0 i) (srcReg_ne i hal.s1 scr_ne)).trans v1
  have S := (h1.mono (W' := Scr) (X' := OnlyTa) (fun _ h => .inl h) (by simp)).trans (h2.mono (W' := Scr) (X' := OnlyTa) (fun _ h => .inr h) (by simp))
  have ha := (h2.a x fun h => h).trans (h1.a x fun h => h)
  rw [runOps_append, runOps_append]
  generalize runOps (srcCode al scr1 v) (runOps (srcCode al scr0 i) s) = u at *
  refine ⟨u, S, ?_⟩
  have hidx : u.idx x (srcReg al scr0 i) (if h then 1 else 2) = (idxAddr h b (i.val e)).toNat / 2 := by
    have h1 := b.isLt
    unfold Halves at hx
    cases h <;>
    · simp only [St.idx, vi, ha, idxAddr, Bool.false_eq_true, if_false, if_true, halfAddr, elemAddr, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      omega
  cases h <;> simp only [Bool.false_eq_true, if_false, if_true] at hidx <;>
    simp only [stIdx, idxW, Bool.false_eq_true, if_false, if_true, runOps, step, Backend.exec, age_quiet u S.quiet, hidx, v2, S.mem, storeEffect]

omit [Vspa.Backend.Outs] in
/-- **A store by index**, as `store_ok`. -/
theorem storeElem_ok {al : Alloc} (h : Bool) (hal : al.Good) {e : Nat → Word} {s : St} (hq : s.Quiet) (b i v : Operand)
    (hb : RvIn al e s (.load (idxW h) b)) (hi : ∀ j, i.uses.has j = true → InHome al e s j) (hv : ∀ j, v.uses.has j = true → InHome al e s j) :
    let t := runOps (storeElem al h b i v) s
    t.mem = storeEffect s.mem (idxW h) (idxAddr h (b.val e) (i.val e)) (v.val e) ∧ t.Quiet ∧ t.sp = s.sp ∧
      (∀ x, x ≠ ta → t.a x = s.a x) ∧ Keeps s t ∧ (∀ r, r ≠ scr0 → r ≠ scr1 → t.g r = s.g r) := by
  have fin : ∀ {u t : St} {m : Nat → Half}, SameBut Scr OnlyTa s u → t = { u with mem := m } → t.mem = m ∧ t.Quiet ∧ t.sp = s.sp ∧
      (∀ x, x ≠ ta → t.a x = s.a x) ∧ Keeps s t ∧ (∀ r, r ≠ scr0 → r ≠ scr1 → t.g r = s.g r) := by
    rintro u _ m S rfl
    exact ⟨rfl, S.quiet, S.sp, fun x hx => S.a x hx, ⟨S.keeps.1, S.keeps.2, S.keeps.3, S.keeps.4, S.keeps.5⟩, fun r a b => S.g r fun h => h.elim a b⟩
  intro t
  rcases hb with ⟨hna, hb⟩ | ⟨_, j, x, he, -, hx, hax⟩ | ⟨_, _, _, he, _⟩ | ⟨_, _, _, _, he, _⟩
  · replace hb : ∀ i, b.uses.has i = true → InHome al e s i := hb
    replace hna : al.adrIn (idxW h) b = none := hna
    obtain ⟨h1, v1⟩ := src_ok hq scr0 b hb
    obtain ⟨h2, v2⟩ := half_ok h1.quiet (srcReg al scr0 b)
    have S := (h1.mono (W' := Scr) (X' := OnlyTa) (fun _ h => .inl h) (by simp)).trans (h2.mono (W' := Scr) (X' := OnlyTa) (fun _ h => .inr h) fun _ h => h)
    have hin : ∀ {o : Operand}, (∀ j, o.uses.has j = true → InHome al e s j) → ∀ j, o.uses.has j = true →
        InHome al e (runOps [.alui .sr scr1 (srcReg al scr0 b) 1#32, .toA ta scr1] (runOps (srcCode al scr0 b) s)) j := fun h j hj =>
      S.inHome (h j hj) fun r hr h => by
        rcases h with rfl | rfl
        · exact hal.s0 j hr
        · exact hal.s1 j hr
    obtain ⟨u, U, hu⟩ := storeElem_tail (b := b.val e) h hal h2.quiet i v (by rw [v2, v1]; exact Halves.shift _) (hin hi) (hin hv)
    refine fin (S.trans U) ?_
    show runOps (storeElem al h b i v) s = _
    rw [storeElem, hna]
    simp only []
    rw [runOps_append, runOps_append (srcCode al scr0 b), hu, S.mem]
  · cases he
    obtain ⟨u, U, hu⟩ := storeElem_tail h hal hq i v hax hi hv
    refine fin U ?_
    show runOps (storeElem al h (.loc j) i v) s = _
    rw [storeElem, show al.adrIn (idxW h) (.loc j) = some x by cases h <;> simp only [idxW, Bool.false_eq_true, if_false, if_true, Alloc.adrIn, hx]]
    exact hu
  · cases he
  · cases he

omit [Vspa.Backend.Outs] in
/-- **A store.** The registers stay but for the scratch ones; memory is MIR's store. -/
theorem store_ok {al : Alloc} (hal : al.Good) {e : Nat → Word} {s : St} (hq : s.Quiet) (w : Width) (p v : Operand)
    (hp : RvIn al e s (.load w p)) (hv : ∀ i, v.uses.has i = true → InHome al e s i) :
    let t := runOps (storeCode al w p v) s
    t.mem = storeEffect s.mem w (p.val e) (v.val e) ∧ t.Quiet ∧ t.sp = s.sp ∧
      (∀ x, x ≠ ta → t.a x = s.a x) ∧ Keeps s t ∧ (∀ r, r ≠ scr0 → r ≠ scr1 → t.g r = s.g r) := by
  rcases hp with ⟨hna, hp⟩ | ⟨w', i, x, he, hw, hx, hax⟩ | ⟨_, _, _, he, _⟩ | ⟨_, _, _, _, he, _⟩
  rotate_left
  · cases he
    intro t
    have hc : storeCode al w (.loc i) v = srcCode al scr1 v ++ [stAt w x (srcReg al scr1 v)] := by
      cases w <;> first | exact absurd rfl hw | simp only [storeCode, Alloc.adrIn, hx]
    obtain ⟨h1, v1⟩ := src_ok hq scr1 v hv
    have ht : t = { runOps (srcCode al scr1 v) s with mem := storeEffect s.mem w (e i) (v.val e) } := by
      show runOps (storeCode al w (.loc i) v) s = _
      have hax' : (runOps (srcCode al scr1 v) s).addr x 0 = (e i).toNat / 2 := Halves.addr (by rw [h1.a x (fun h => h)]; exact hax)
      rw [hc, runOps_append, ← v1, ← h1.mem]
      generalize runOps (srcCode al scr1 v) s = u at h1 hax'
      obtain ⟨hp, hf⟩ := h1.quiet
      cases w <;> first | exact absurd rfl hw | simp [stAt, storeEffect, runOps, step, Backend.exec, age, hp, hf, hax']
    rw [ht]
    exact ⟨rfl, h1.quiet, h1.sp, fun y _ => h1.a y (fun h => h), ⟨h1.keeps.1, h1.keeps.2, h1.keeps.3, h1.keeps.4, h1.keeps.5⟩, fun r _ b => h1.g r b⟩
  · cases he
  · cases he
  replace hp : ∀ i, p.uses.has i = true → InHome al e s i := hp
  replace hna : al.adrIn w p = none := hna
  by_cases hw : w = .bits8
  · subst hw
    intro t
    obtain ⟨h1, v1⟩ := src_ok hq scr0 p hp
    obtain ⟨h2, a2, f2⟩ := byteAddr_ok h1.quiet (srcReg al scr0 p) (srcReg_ne p hal.s1 scr_ne)
    have S := (h1.mono (W' := Scr) (X' := OnlyTa) (fun _ h => .inl h) (by simp)).trans h2
    obtain ⟨h3, v3⟩ := src_ok S.quiet scr1 v fun i hi => S.inHome (hv i hi) fun r hr h => by
      rcases h with h | h
      · exact hal.s0 i (by rw [hr, h])
      · exact hal.s1 i (by rw [hr, h])
    have f3 := (src_flags (al := al) S.quiet scr1 v).trans f2
    have S' := S.trans (h3.mono (W' := Scr) (X' := OnlyTa) (fun _ h => .inr h) (by simp))
    rw [v1] at f3
    have ha : (runOps (srcCode al scr1 v) (runOps (byteAddr (srcReg al scr0 p)) (runOps (srcCode al scr0 p) s))).addr ta 0 =
        (p.val e).toNat / 2 := by
      have := a2 s.mem
      rw [v1] at this
      simp only [St.addr] at this ⊢
      rw [h3.a ta (fun h => h)]; exact this
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := byteMerge_ok h3.quiet (srcReg al scr1 v) (srcReg_ne v hal.s0 scr_ne.symm) f3 ha
    have ht : t = runOps (byteMerge (srcReg al scr1 v)) (runOps (srcCode al scr1 v)
        (runOps (byteAddr (srcReg al scr0 p)) (runOps (srcCode al scr0 p) s))) := by
      show runOps (_ ++ (_ ++ (_ ++ _))) s = _
      rw [runOps_append, runOps_append, runOps_append]
    rw [← ht] at m1 m2 m3 m4 m5 m6
    rw [v3, S'.mem] at m1
    exact ⟨m1, m2, m3.trans S'.sp, fun x hx => (m4 x).trans (S'.a x hx), S'.keeps.trans m5,
      fun r a b => (m6 r a b).trans (S'.g r (by simp [a, b]))⟩
  intro t
  obtain ⟨h1, v1⟩ := src_ok hq scr0 p hp
  obtain ⟨h2, v2⟩ := src_ok h1.quiet scr1 v fun i hi =>
    h1.inHome (hv i hi) fun r hr h => hal.s0 i (by rw [hr, h])
  have vp := (h2.g (srcReg al scr0 p) (srcReg_ne p hal.s1 scr_ne)).trans v1
  have S := (h1.mono (W' := Form scr0) (X' := OnlyTa) form_0 (by simp)).trans
    (h2.mono form_1 (by simp))
  have ht : t = runOps (selStore w (srcReg al scr0 p) (srcReg al scr1 v) scr0 scr0 scr0 ta)
      (runOps (srcCode al scr1 v) (runOps (srcCode al scr0 p) s)) := by
    show runOps (storeCode al w p v) s = _
    cases w with
    | bits8 => exact absurd rfl hw
    | _ => simp only [storeCode, hna]; rw [runOps_append, runOps_append]
  have hm : t.mem = storeEffect s.mem w (p.val e) (v.val e) := by
    have hne := (srcReg_ne v hal.s0 scr_ne.symm).symm
    rw [ht]
    cases w with
    | bits8 => exact absurd rfl hw
    | bits16 => rw [store16_ok _ _ _ _ _ h2.quiet hne, vp, v2, S.mem]; rfl
    | bits32 => rw [store32_ok _ _ _ _ _ h2.quiet hne, vp, v2, S.mem]; rfl
  generalize runOps (srcCode al scr1 v) (runOps (srcCode al scr0 p) s) = u at S ht
  obtain ⟨hp', hf'⟩ := S.quiet
  have hrest : t.Quiet ∧ t.sp = u.sp ∧ (∀ x, x ≠ ta → t.a x = u.a x) ∧ Keeps u t ∧
      (∀ r, r ≠ scr0 → t.g r = u.g r) := by
    rw [ht]
    cases w with
    | bits8 => exact absurd rfl hw
    | _ =>
      refine ⟨?_, ?_, fun x hx => ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, fun r hr => ?_⟩ <;>
      simp [St.Quiet, selStore, selAddress, runOps, step, Backend.exec, age, St.write, upd, Alu.latency, *]
  obtain ⟨r1, r2, r3, r4, r5⟩ := hrest
  exact ⟨hm, r1, r2.trans S.sp, fun x hx => (r3 x hx).trans (S.a x hx), S.keeps.trans r4,
    fun r a b => (r5 r a).trans (S.g r (by simp [a, b]))⟩

omit [Vspa.Backend.Outs] in
/-- A store that `storeOk` allows changes no half-word outside `G`. -/
theorem storeEffect_other {G : Nat → Bool} {w : Width} {p : Word} (hok : storeOk G w p = true) (m : Nat → Half) (x : Word)
    {h : Nat} (hg : G h = false) : storeEffect m w p x h = m h := by
  cases w with
  | bits32 =>
    simp only [storeOk, wordOk, Bool.and_eq_true] at hok
    refine writeWord_other _ _ _ _ fun heq => ?_
    have : h = p.toNat / 2 - p.toNat / 2 % 2 ∨ h = p.toNat / 2 - p.toNat / 2 % 2 + 1 := by omega
    rcases this with h1 | h1
    · rw [h1, hok.1] at hg; exact Bool.noConfusion hg
    · rw [h1, hok.2] at hg; exact Bool.noConfusion hg
  | _ =>
    have hne : h ≠ p.toNat / 2 := fun heq => by rw [heq, show G (p.toNat / 2) = true from hok] at hg; exact Bool.noConfusion hg
    simp [storeEffect, updMem, hne]

omit [Vspa.Backend.Outs] in
/-- Where two memories agree, they do after a store. -/
theorem storeEffect_congr {w : Width} {m m' : Nat → Half} (p x : Word) {h : Nat} (hm : m h = m' h) :
    storeEffect m w p x h = storeEffect m' w p x h := by
  cases w with
  | bits8 => simp only [storeEffect, updMem]; split
             · next he => rw [← he, hm]
             · exact hm
  | bits16 => simp only [storeEffect, updMem]; split <;> first | rfl | exact hm
  | bits32 => exact writeWord_congr hm

/-! ## The test of a word -/

/-- Compare a word with 0: behind it `jmp.eq` goes where the word is 0. -/
def testZero (al : Alloc) (o : Operand) : List Op :=
  srcCode al scr0 o ++ [.cmpi (srcReg al scr0 o) 0#32, .nop]

omit [Vspa.Backend.Outs] in
theorem testZero_ok {al : Alloc} {e : Nat → Word} {s : St} (hq : s.Quiet) (o : Operand)
    (ho : ∀ i, o.uses.has i = true → InHome al e s i) :
    let t := runOps (testZero al o) s
    SameBut (· = scr0) (fun _ => False) s t ∧ t.flags = (o.val e, ((0#32 : Word) : FlagY)) ∧
      (Cond.on .eq t.flags.1 t.flags.2 = decide (o.val e = 0#32)) := by
  intro t
  obtain ⟨h1, v1⟩ := src_ok hq scr0 o ho
  have ht : t = runOps [.cmpi (srcReg al scr0 o) 0#32, .nop] (runOps (srcCode al scr0 o) s) := runOps_append _ _ _
  obtain ⟨hp, hf⟩ := h1.quiet
  have key : t.Quiet ∧ t.flags = (o.val e, ((0#32 : Word) : FlagY)) := by
    rw [ht, ← v1]
    simp [St.Quiet, runOps, step, Backend.exec, age, hp, hf]
  refine ⟨?_, key.2, ?_⟩
  · have q := key.1
    rw [ht] at q ⊢
    exact h1.trans (.of h1.quiet (by opw) q)
  · rw [key.2]; simp [Cond.holds, BEq.beq]

/-! ## A call: arguments and result -/

/-- The integer arguments: number `i` and those after it to `g i`, `g (i + 1)`, …. -/
def argsCode (al : Alloc) : Nat → List Operand → List Op
  | _, [] => []
  | i, o :: os => moveCode al (wr i) o ++ argsCode al (i + 1) os

omit [Vspa.Backend.Outs] in
/-- **The integer arguments** (at most six). None is read from a register an earlier one was moved
to (`argsOk`). -/
theorem args_ok {al : Alloc} {e : Nat → Word} : ∀ (os : List Operand) (i : Nat) (s : St), s.Quiet →
    i + os.length ≤ 6 → al.argsOk i os = true →
    (∀ l, (usesL os).has l = true → (al.inRange 0 i).has l = false → InHome al e s l) →
    let t := runOps (argsCode al i os) s
    SameBut (fun r => i ≤ r.val ∧ r.val < i + os.length) (fun _ => False) s t ∧
      ∀ j (h : j < os.length), t.g (wr (i + j)) = os[j].val e
  | [], i, s, hq, _, _, _ => ⟨.refl _ _ hq, fun j h => nomatch h⟩
  | o :: os, i, s, hq, h6, hck, hh => by
    intro t
    simp only [List.length_cons] at h6
    simp only [Alloc.argsOk, Bool.and_eq_true, Nat.min_eq_left (show i ≤ 6 by omega)] at hck
    obtain ⟨⟨-, hd⟩, hck⟩ := hck
    have wi : (wr i).val = i := wr_val i (by omega)
    obtain ⟨h1, v1⟩ := move_ok (al := al) (e := e) hq (wr i) o fun l hl =>
      hh l (by simp only [usesL, LSet.has_or, hl, Bool.true_or]) (LSet.disj_spec hd hl)
    obtain ⟨h2, v2⟩ := args_ok os (i + 1) _ h1.quiet (by omega) hck fun l hl hn =>
      h1.inHome (hh l (by simp only [usesL, LSet.has_or, hl, Bool.or_true]) (by
        cases hc : (al.inRange 0 i).has l with
        | false => rfl
        | true =>
          exfalso
          unfold Alloc.inRange at hc hn
          rw [foldr_has] at hc
          obtain ⟨S, hS, hSl⟩ := hc
          have : LSet.has (((al.regs.take (i + 1)).drop 0).foldr (· ||| ·) 0) l = true := by
            rw [foldr_has]
            refine ⟨S, ?_, hSl⟩
            rw [List.drop_zero] at hS ⊢
            exact List.mem_of_mem_take (i := i) (l := al.regs.take (i + 1)) (by
              rw [List.take_take, Nat.min_eq_left (by omega)]; exact hS)
          rw [hn] at this; cases this)) fun r hr h => by
        subst h
        rcases Alloc.inRange_reg hr hn with h | h <;> omega
    have ht : t = runOps (argsCode al (i + 1) os) (runOps (moveCode al (wr i) o) s) := runOps_append _ _ _
    rw [← ht] at h2 v2
    refine ⟨(h1.mono (fun r h => ?_) (fun _ h => h)).trans (h2.mono (fun r h => ?_) (fun _ h => h)), fun j hj => ?_⟩
    · subst h; rw [wi]; simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
    · cases j with
      | zero => exact (h2.g (wr i) (by rw [wi]; omega)).trans v1
      | succ j =>
        have := v2 j (by simpa using hj)
        rw [show i + (j + 1) = i + 1 + j by omega]; exact this

/-- Address register `k`. -/
def ar (k : Nat) : A := ⟨k % 20, Nat.mod_lt _ (by decide)⟩

/-- The pointer arguments: number `k` and those after it, halved, to `a k`, `a (k + 1)`, …. -/
def ptrsCode (al : Alloc) : Nat → List Operand → List Op
  | _, [] => []
  | k, o :: os => srcCode al scr0 o ++ ([.alui .sr scr0 (srcReg al scr0 o) 1#32, .toA (ar k) scr0] ++
      ptrsCode al (k + 1) os)

omit [Vspa.Backend.Outs] in
/-- **The pointer arguments.** -/
theorem ptrs_ok {al : Alloc} (hal : al.Good) {e : Nat → Word} : ∀ (os : List Operand) (k : Nat) (s : St),
    s.Quiet → k + os.length ≤ 20 → (∀ l, (usesL os).has l = true → InHome al e s l) →
    let t := runOps (ptrsCode al k os) s
    SameBut (· = scr0) (fun x => k ≤ x.val ∧ x.val < k + os.length) s t ∧
      ∀ j (h : j < os.length) (x : A), x.val = k + j → t.a x = os[j].val e >>> 1
  | [], _, _, hq, _, _ => ⟨.refl _ _ hq, fun _ h => nomatch h⟩
  | o :: os, k, s, hq, h20, hh => by
    intro t
    simp only [List.length_cons] at h20
    have ak : (ar k).val = k := Nat.mod_eq_of_lt (by omega)
    obtain ⟨h1, v1⟩ := src_ok (al := al) (e := e) hq scr0 o fun l hl =>
      hh l (by simp only [usesL, LSet.has_or, hl, Bool.true_or])
    obtain ⟨hp, hf⟩ := h1.quiet
    have hm : (runOps [.alui .sr scr0 (srcReg al scr0 o) 1#32, .toA (ar k) scr0] (runOps (srcCode al scr0 o) s)).Quiet ∧
        (runOps [.alui .sr scr0 (srcReg al scr0 o) 1#32, .toA (ar k) scr0]
          (runOps (srcCode al scr0 o) s)).a (ar k) = o.val e >>> 1 := by
      rw [← v1]
      simp [St.Quiet, runOps, step, Backend.exec, age, St.write, upd, hp, hf, Alu.eval, Alu.latency]
    have h2 : SameBut (· = scr0) (fun x => x = ar k) (runOps (srcCode al scr0 o) s)
        (runOps [.alui .sr scr0 (srcReg al scr0 o) 1#32, .toA (ar k) scr0] (runOps (srcCode al scr0 o) s)) :=
      .of h1.quiet (by opw) hm.1
    have h12 := (h1.mono (X' := fun x => x = ar k) (fun _ h => h) (fun _ h => h.elim)).trans h2
    obtain ⟨h3, v3⟩ := ptrs_ok hal os (k + 1) _ h12.quiet (by omega) fun l hl =>
      h12.inHome (hh l (by simp only [usesL, LSet.has_or, hl, Bool.or_true])) fun r hr h => hal.s0 l (by rw [hr, h])
    have ht : t = runOps (ptrsCode al (k + 1) os) (runOps [.alui .sr scr0 (srcReg al scr0 o) 1#32, .toA (ar k) scr0]
        (runOps (srcCode al scr0 o) s)) := by
      show runOps (_ ++ (_ ++ _)) s = _; rw [runOps_append, runOps_append]
    rw [← ht] at h3 v3
    refine ⟨(h12.mono (fun _ h => h) (fun x h => ?_)).trans (h3.mono (fun _ h => h) (fun x h => ?_)), fun j hj x hx => ?_⟩
    · subst h; rw [ak]; simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
    · cases j with
      | zero =>
        have : x = ar k := Fin.ext (by rw [ak]; omega)
        subst this
        exact (h3.a (ar k) (by rw [ak]; omega)).trans hm.2
      | succ j => exact v3 j (by simpa using hj) x (by omega)

omit [Vspa.Backend.Outs] in
/-- **Across a call**: the live locals have no home in `g0` to `g7`, the callee keeps `g8` to `g11`
and their frame words. -/
theorem call_holds {al : Alloc} {S : LSet} {e : Nat → Word} {s t : St} (h : HoldsAt al S e s)
    (hd : LSet.disj S al.caller = true) (hg : ∀ j : G, 8 ≤ j.val → t.g j = s.g j)
    (hm : ∀ i, S.has i = true → al.home i = .frame → readWord t.mem (slotH t.sp i) = readWord s.mem (slotH s.sp i)) :
    HoldsAt al S e t := by
  rw [holdsAt_iff] at h ⊢
  intro i hi
  have hi' := h i hi
  unfold Held at hi' ⊢
  cases hr : al.home i with
  | frame => rw [hr] at hi'; exact (hm i hi hr).trans hi'
  | reg r =>
    rw [hr] at hi'
    rcases Alloc.inRange_reg hr (by have := LSet.disj_spec hd hi; rw [Alloc.caller, LSet.has_or, Bool.or_eq_false_iff] at this; exact this.1) with h' | h'
    · omega
    · exact (hg r h').trans hi'
  | adr x => have := LSet.disj_spec hd hi; rw [Alloc.caller, LSet.has_or, Alloc.inAdrs_has hr, Bool.or_true] at this; cases this
  | dead => rw [hr] at hi'; exact hi'
  | fused => rw [hr] at hi'; exact hi'

/-- The result, from `g0` to its home. -/
def resultCode (al : Alloc) (l : Nat) : List Op :=
  match al.home l with
  | .reg r => if r = 0 then [] else [.mv r 0]
  | .frame => [.stSp (2 * (l + 2)) 0]
  | .adr a => toAdr a 0
  | _ => []

omit [Vspa.Backend.Outs] in
/-- **The result of a call.** `kept`: the locals live behind the call but for its target. -/
theorem result_ok {al : Alloc} (hal : al.Good) {e : Nat → Word} {s : St} {n : Nat} (hq : s.Quiet)
    (hf : Fits s.sp n) {out : LSet} (l : Nat) (hln : l < n) (hout : ∀ i, out.has i = true → i < n)
    (hw : al.writes out 0 l = true) (hh : HoldsAt al (out.del (LSet.one l)) e s) :
    let t := runOps (resultCode al l) s
    HoldsAt al out (setL e l (s.g 0)) t ∧ Wrote al l (s.g 0) s t := by
  intro t
  rw [holdsAt_iff] at hh
  have hrest : ∀ i, out.has i = true → i ≠ l → Held al e s i := fun i h1 h2 => hh i (by
    rw [LSet.has_del, LSet.has_one, h1, decide_eq_false (Ne.symm h2)]; rfl)
  have w : Wrote al l (s.g 0) s t ∧ ∀ r, al.home l = .reg r → t.g r = s.g 0 := by
    have ht : t = runOps (resultCode al l) s := rfl
    obtain ⟨hp, hfl⟩ := hq
    unfold resultCode at ht
    cases hr : al.home l with
    | reg r =>
      rw [hr] at ht; dsimp only at ht
      by_cases h0 : r = 0
      · subst h0
        rw [if_pos rfl] at ht
        rw [ht]
        exact ⟨⟨⟨hp, hfl⟩, rfl, fun _ _ _ => rfl, fun x hx => (by rw [hr] at hx; cases hx), fun _ _ _ _ => rfl,
          by rw [hr]; simp [runOps], Keeps.refl s⟩, fun x hx => by cases hx; rfl⟩
      · rw [if_neg h0] at ht
        have S : SameBut (· = r) (fun _ => False) s t := by
          rw [ht]; exact .of ⟨hp, hfl⟩ (by opw) (by simp [St.Quiet, runOps, step, Backend.exec, age, St.write, hp, hfl])
        exact ⟨⟨S.quiet, S.sp, fun x _ _ => S.a x (fun h => h), fun x hx => (by rw [hr] at hx; cases hx), fun x _ _ h => S.g x (fun h' => h (by rw [hr, h'])),
          by rw [S.mem, hr]; simp, S.keeps⟩, fun x hx => by
            cases hx; rw [ht]; simp [runOps, step, Backend.exec, age, St.write, upd, hp, hfl]⟩
    | frame =>
      rw [hr] at ht; dsimp only at ht
      have hu : t = { s with mem := writeWord s.mem (slotH s.sp l) (s.g 0) } := by
        rw [ht]; simp only [runOps, step, Backend.exec, age_quiet s ⟨hp, hfl⟩, slotH]
      rw [hu]
      exact ⟨⟨⟨hp, hfl⟩, rfl, fun _ _ _ => rfl, fun x hx => (by rw [hr] at hx; cases hx), fun _ _ _ _ => rfl, by rw [if_pos hr],
        ⟨rfl, rfl, rfl, rfl, rfl⟩⟩, fun x hx => by cases hx⟩
    | adr a =>
      rw [hr] at ht; dsimp only at ht
      exact ⟨ht ▸ wrote_adr hr (.refl _ _ ⟨hp, hfl⟩) rfl, fun x hx => by cases hx⟩
    | dead =>
      rw [hr] at ht; rw [ht]
      exact ⟨wrote_none ⟨hp, hfl⟩ (by rw [hr]; simp) (by rw [hr]; simp), fun x hx => by cases hx⟩
    | fused =>
      rw [hr] at ht; rw [ht]
      exact ⟨wrote_none ⟨hp, hfl⟩ (by rw [hr]; simp) (by rw [hr]; simp), fun x hx => by cases hx⟩
  exact ⟨w.1.holds hal hf hln w.2 hw (fun i hi => by rw [LSet.not_has_zero] at hi; cases hi) hout hrest, w.1⟩

omit [Vspa.Backend.Outs] in
/-- The caller's `g8` to `g11` stay in their words: a form writes no frame word but a frame local's. -/
theorem Wrote.saves {al : Alloc} {l : Nat} {v : Word} {s t : St} (h : Wrote al l v s t) {g0 : G → Word}
    {n : Nat} (hf : Fits s.sp n) (hln : l < n) (hs : SavesAt al g0 s)
    (hsv : ∀ j k, (j, k) ∈ al.saves → k < n ∧ al.home k ≠ .frame) : SavesAt al g0 t := by
  intro j k hk hj
  rw [h.mem, h.sp]
  split
  · next hr =>
    obtain ⟨h1, h2⟩ := hsv j k hk
    have := hf.le
    rw [readWord_writeWord_ne _ _ _ _ (slot_ne s.sp l k (fun e => h2 (e ▸ hr)) (by omega) (by omega))]
    exact hs j k hk hj
  · exact hs j k hk hj

/-! ## A call of a C routine -/

/-- The pointer arguments, in order (`intArgs` has the integers). -/
def ptrArgs : List CArg → List Operand → List Operand
  | .ptr :: ks, o :: os => o :: ptrArgs ks os
  | .int :: ks, _ :: os => ptrArgs ks os
  | _, _ => []

omit [Vspa.Backend.Outs] in
theorem args_vals (e : Nat → Word) : ∀ (ks : List CArg) (os : List Operand),
    (ptrArgs ks os).map (·.val e) = kindVals .ptr ks (os.map (·.val e)) ∧
      (intArgs ks os).map (·.val e) = kindVals .int ks (os.map (·.val e))
  | [], os => by cases os <;> simp [ptrArgs, intArgs, kindVals]
  | k :: _, [] => by cases k <;> simp [ptrArgs, intArgs, kindVals]
  | k :: ks, o :: os => by
    obtain ⟨h1, h2⟩ := args_vals e ks os
    simp only [kindVals] at h1 h2
    have b1 : (CArg.int == CArg.ptr) = false := rfl
    have b2 : (CArg.ptr == CArg.int) = false := rfl
    have b3 : (CArg.int == CArg.int) = true := rfl
    have b4 : (CArg.ptr == CArg.ptr) = true := rfl
    cases k <;> simp [ptrArgs, intArgs, kindVals, h1, h2, List.filter_cons, b1, b2, b3, b4]

omit [Vspa.Backend.Outs] in
theorem args_uses : ∀ (ks : List CArg) (os : List Operand) (i : Nat),
    ((usesL (ptrArgs ks os)).has i = true → (usesL os).has i = true) ∧
      ((usesL (intArgs ks os)).has i = true → (usesL os).has i = true)
  | [], os, i => by cases os <;> simp [ptrArgs, intArgs, usesL, LSet.not_has_zero]
  | k :: _, [], i => by cases k <;> simp [ptrArgs, intArgs, usesL, LSet.not_has_zero]
  | k :: ks, o :: os, i => by
    obtain ⟨h1, h2⟩ := args_uses ks os i
    cases k <;> simp only [ptrArgs, intArgs, usesL, LSet.has_or, Bool.or_eq_true] <;>
      exact ⟨fun h => by first | exact h.imp id h1 | exact .inr (h1 h),
        fun h => by first | exact h.imp id h2 | exact .inr (h2 h)⟩

omit [Vspa.Backend.Outs] in
theorem argsCode_straight (al : Alloc) : ∀ (os : List Operand) (i : Nat),
    ∀ op ∈ argsCode al i os, op.straight
  | [], _, _, h => nomatch h
  | o :: os, i, op, h => by
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact (srcCode_in al _ o op h).1
      · split at h
        · cases h
        · cases List.mem_singleton.mp h; rfl
    · exact argsCode_straight al os _ op h

omit [Vspa.Backend.Outs] in
theorem ptrsCode_straight (al : Alloc) : ∀ (os : List Operand) (k : Nat),
    ∀ op ∈ ptrsCode al k os, op.straight
  | [], _, _, h => nomatch h
  | o :: os, k, op, h => by
    rcases List.mem_append.mp h with h | h
    · exact (srcCode_in al _ o op h).1
    · rcases List.mem_append.mp h with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> rfl
      · exact ptrsCode_straight al os _ op h

omit [Vspa.Backend.Outs] in
theorem resultCode_straight (al : Alloc) (l : Nat) : ∀ op ∈ resultCode al l, op.straight := by
  intro op h
  unfold resultCode at h
  split at h
  · split at h
    · cases h
    · cases List.mem_singleton.mp h; rfl
  · cases List.mem_singleton.mp h; rfl
  · revert op; simp [toAdr, Op.straight]
  · cases h

/-! ## Which code stores

For the runs with a region (`StepsIn`): the code that fetches and computes stores nothing, and the code of a statement stores once. -/

omit [Vspa.Backend.Outs] in
theorem OpW.noPut {W : G → Prop} {X : A → Prop} {ops : List Op} (h : ∀ op ∈ ops, OpW W X op) : noPut ops = true := noPut_of fun o ho => (h o ho).2.1

omit [Vspa.Backend.Outs] in
theorem srcCode_no (al : Alloc) (t : G) (o : Operand) : noPut (srcCode al t o) = true := OpW.noPut (srcCode_in al t o)

omit [Vspa.Backend.Outs] in
theorem moveCode_no (al : Alloc) (d : G) (o : Operand) : noPut (moveCode al d o) = true := by
  refine noPut_append.mpr ⟨srcCode_no _ _ _, ?_⟩
  split <;> rfl

omit [Vspa.Backend.Outs] in
theorem cmpCode_no (al : Alloc) (imm : Binary → Word → Bool) (op : Binary) (c c' : Cond) (a b : Operand) :
    noPut (cmpCode al imm op c c' a b).1 = true ∧ (cmpCode al imm op c c' a b).2.1.stores = false := by
  have h2 := noPut_append.mpr ⟨srcCode_no al scr0 a, srcCode_no al scr1 b⟩
  unfold cmpCode
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨h2, rfl⟩
    | exact ⟨srcCode_no _ _ _, rfl⟩

omit [Vspa.Backend.Outs] in
theorem binCode_no (al : Alloc) (imm : Binary → Word → Bool) (d : G) (op : Binary) (a b : Operand) : noPut (binCode al imm d op a b) = true := by
  have gen : noPut (srcCode al scr0 a ++ (srcCode al scr1 b ++ selBinary op d (srcReg al scr0 a) (srcReg al scr1 b) scr1)) = true :=
    noPut_append.mpr ⟨srcCode_no _ _ _, noPut_append.mpr ⟨srcCode_no _ _ _, noPut_of fun o ho => (selBinary_in op d _ _ _ ta o ho).2.1⟩⟩
  have wi : ∀ (z : Operand) v, noPut (((immForm imm op d (srcReg al scr0 z) v).map (srcCode al scr0 z ++ ·)).getD
      (srcCode al scr0 a ++ (srcCode al scr1 b ++ selBinary op d (srcReg al scr0 a) (srcReg al scr1 b) scr1))) = true := fun z v => by
    cases ho : immForm imm op d (srcReg al scr0 z) v with
    | none => exact gen
    | some ops => exact noPut_append.mpr ⟨srcCode_no _ _ _, OpW.noPut (immForm_in ho)⟩
  unfold binCode
  split
  · obtain ⟨h1, h2⟩ := cmpCode_no al imm op _ _ a b
    refine noPut_append.mpr ⟨h1, noPut_of fun o ho => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact h2
    · rfl
    · rfl
  · dsimp only
    split
    · exact wi _ _
    · split
      · exact wi _ _
      · exact gen
    · exact gen

omit [Vspa.Backend.Outs] in
theorem rvCode_no (al : Alloc) (imm : Binary → Word → Bool) (d : G) (rv : Rvalue) : noPut (rvCode al imm d rv) = true := by
  cases rv with
  | use o => exact moveCode_no _ _ _
  | unary op o => exact noPut_append.mpr ⟨srcCode_no _ _ _, noPut_of fun o ho => (selUnary_in op d _ scr1 ta o ho).2.1⟩
  | binary op a b => exact binCode_no _ _ _ _ _ _
  | load w p =>
    simp only [rvCode]
    split
    · cases w <;> rfl
    · exact noPut_append.mpr ⟨srcCode_no _ _ _, noPut_of fun o ho => (selLoad_in w d _ scr1 ta o ho).2.1⟩
  | elem b i =>
    have ld : ∀ x, noPut (elemLd al d x i) = true := fun x => by
      unfold elemLd; split
      · rfl
      · exact noPut_append.mpr ⟨srcCode_no _ _ _, rfl⟩
    simp only [rvCode]
    split
    · exact ld _
    · exact noPut_append.mpr ⟨srcCode_no _ _ _, noPut_append.mpr ⟨rfl, ld _⟩⟩
  | elemH sx b i =>
    have ld : ∀ x, noPut (elemLdH al sx d x i) = true := fun x => by
      unfold elemLdH; split
      · cases sx <;> rfl
      · exact noPut_append.mpr ⟨srcCode_no _ _ _, by cases sx <;> rfl⟩
    simp only [rvCode]
    split
    · exact ld _
    · exact noPut_append.mpr ⟨srcCode_no _ _ _, noPut_append.mpr ⟨rfl, ld _⟩⟩
  | addrOf l => rfl

omit [Vspa.Backend.Outs] in
theorem assignCode_one (al : Alloc) (imm : Binary → Word → Bool) (l : Nat) (rv : Rvalue) : onePut (assignCode al imm l rv) = true := by
  unfold assignCode
  split
  · exact onePut_of_all (rvCode_no _ _ _ _)
  · split
    · exact onePut_append (srcCode_no _ _ _) rfl
    · exact onePut_append (rvCode_no _ _ _ _) rfl
  · exact onePut_append (rvCode_no _ _ _ _) rfl
  · rfl

omit [Vspa.Backend.Outs] in
theorem storeElem_one (al : Alloc) (h : Bool) (b i v : Operand) : onePut (storeElem al h b i v) = true := by
  have one : ∀ x, onePut (storeAt al h x i v) = true := fun x => by
    unfold storeAt
    split
    · cases h <;> exact onePut_append (srcCode_no _ _ _) rfl
    · cases h <;> exact onePut_append (srcCode_no _ _ _) (onePut_append (srcCode_no _ _ _) rfl)
  unfold storeElem
  split
  · exact one _
  · exact onePut_append (noPut_append.mpr ⟨srcCode_no _ _ _, rfl⟩) (one _)

omit [Vspa.Backend.Outs] in
theorem storeCode_one (al : Alloc) (w : Width) (p v : Operand) : onePut (storeCode al w p v) = true := by
  cases w with
  | bits8 => exact onePut_append (srcCode_no _ _ _) (onePut_append (xs := byteAddr _) rfl (onePut_append (srcCode_no _ _ _) rfl))
  | _ =>
    simp only [storeCode]
    split
    · exact onePut_append (srcCode_no _ _ _) rfl
    · exact onePut_append (srcCode_no _ _ _) (onePut_append (srcCode_no _ _ _) rfl)

omit [Vspa.Backend.Outs] in
theorem argsCode_no (al : Alloc) : ∀ (os : List Operand) (i : Nat), noPut (argsCode al i os) = true
  | [], _ => rfl
  | _ :: os, _ => noPut_append.mpr ⟨moveCode_no _ _ _, argsCode_no al os _⟩

omit [Vspa.Backend.Outs] in
theorem ptrsCode_no (al : Alloc) : ∀ (os : List Operand) (k : Nat), noPut (ptrsCode al k os) = true
  | [], _ => rfl
  | _ :: os, _ => noPut_append.mpr ⟨srcCode_no _ _ _, noPut_append.mpr ⟨rfl, ptrsCode_no al os _⟩⟩

omit [Vspa.Backend.Outs] in
theorem resultCode_one (al : Alloc) (l : Nat) : onePut (resultCode al l) = true := by
  unfold resultCode
  split
  · split <;> rfl
  · rfl
  · rfl
  · rfl

/-- A call of the C routine `g`: pointers, integers, the `jsr` with its empty slots, the result. -/
def foreignCode (al : Alloc) (g : Foreign) (l : Nat) (args : List Operand) : List Op :=
  (ptrsCode al 0 (ptrArgs g.kinds args) ++ argsCode al 0 (intArgs g.kinds args)) ++
    ([.jsrExt g.sym, .nop, .nop] ++ (if g.result then resultCode al l else []))

/-- **A call of a C routine**, up to six integers and ten pointers. `hslot`: the routine writes no frame
word of a live local. The run writes in `W`, where the routine's writes and the word of `l` are. -/
theorem foreign_ok {al : Alloc} (hal : al.Good) {W : Nat → Prop} {H : String → Nat → Prop} {ks : List (String × (St → St))} (prog : Array Op)
    (g : Foreign) (l : Nat) (args : List Operand) {ex : List LSet} {out : LSet} {n : Nat} (at_ : Nat)
    (hP : Placed prog at_ (foreignCode al g l args)) (eff : St → St) (hk : ks.lookup g.sym = some eff)
    {e : Nat → Word} (s : St) (hpc : s.pc = at_) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hf : Fits s.sp n) (hln : l < n) (hout : ∀ i, out.has i = true → i < n)
    (h6 : (intArgs g.kinds args).length ≤ 6) (h10 : (ptrArgs g.kinds args).length ≤ 10)
    (hck : al.okS ex out (.call l (.foreign g) args) = true)
    (hh : HoldsAt al (Stmt.live al.dead ex out (.call l (.foreign g) args)) e s)
    (hE : EffOkH (H g.sym) g eff (args.map (·.val e)) (kindVals .ptr g.kinds (args.map (·.val e)))
      (kindVals .int g.kinds (args.map (·.val e))) s) {v : Word} {ws : List (Nat × Half)}
    (hsem : g.sem (args.map (·.val e)) s.mem = (v, ws))
    (hslot : ∀ i, out.has i = true → al.home i = .frame →
      readWord (applyWrites s.mem ws) (slotH s.sp i) = readWord s.mem (slotH s.sp i))
    (hHs : ∀ i, out.has i = true → al.home i = .frame → ∀ h, h - h % 2 = slotH s.sp i - slotH s.sp i % 2 → ¬ H g.sym h)
    (hWs : SameOut W s.mem (applyWrites s.mem ws))
    (hOut : ∀ u, u.mem = s.mem → ArgRegs (kindVals .ptr g.kinds (args.map (·.val e))) (kindVals .int g.kinds (args.map (·.val e))) u → ∀ x, outAt g.sym u x → W x) (hWl : al.home l = .frame → ∀ h, h - h % 2 = slotH s.sp l - slotH s.sp l % 2 → W h) :
    ∃ t, StepsIn W H prog ks s t ∧ t.pc = at_ + (foreignCode al g l args).length ∧
      HoldsAt al out (g.put e l v) t ∧ t.Quiet ∧ t.jump = none ∧ t.trap = false ∧ t.rs = s.rs ∧
      t.sp = s.sp ∧ (∀ x : A, 12 ≤ x.val → t.a x = s.a x) ∧
      (∀ j : G, 8 ≤ j.val → al.home l ≠ .reg j → t.g j = s.g j) ∧
      ∃ μ, (∀ h, ¬ H g.sym h → μ h = applyWrites s.mem ws h) ∧ t.mem = (if g.result = true ∧ al.home l = .frame then writeWord μ (slotH s.sp l) v else μ) := by
  let pre := ptrsCode al 0 (ptrArgs g.kinds args) ++ argsCode al 0 (intArgs g.kinds args)
  let post := if g.result then resultCode al l else []
  have hcode : foreignCode al g l args = pre ++ ([.jsrExt g.sym, .nop, .nop] ++ post) := rfl
  rw [hcode] at hP ⊢
  -- the check, taken apart
  rw [holdsAt_iff] at hh
  let kept := if g.result then out.del (LSet.one l) else out
  have hlive : Stmt.live al.dead ex out (.call l (.foreign g) args) = kept ||| usesL args := by
    rw [Stmt.live]; rfl
  rw [hlive] at hh
  have hrd : ∀ o ∈ args, al.reads o = true := by
    simp only [Alloc.okS, Bool.and_eq_true] at hck; exact List.all_eq_true.mp hck.1.1.1
  have huse : ∀ i, (usesL args).has i = true → InHome al e s i := fun i hi => Held.inHome (hh i (by
    rw [LSet.has_or, hi, Bool.or_true])) (Alloc.reads_homeL hrd hi)
  have hkept : ∀ i, LSet.has kept i = true → Held al e s i := fun i hi => hh i (by
    rw [LSet.has_or, hi]; rfl)
  have hkout : ∀ i, LSet.has kept i = true → out.has i = true := by
    intro i hi
    have hi : LSet.has (if g.result then out.del (LSet.one l) else out) i = true := hi
    split at hi
    · rw [LSet.has_del, Bool.and_eq_true] at hi; exact hi.1
    · exact hi
  simp only [Alloc.okS, Bool.and_eq_true, Callee.writes] at hck
  obtain ⟨⟨⟨-, hargs⟩, hdis⟩, hwr⟩ := hck
  -- the arguments
  obtain ⟨p1, p2⟩ := ptrs_ok (e := e) hal (ptrArgs g.kinds args) 0 s hq (by omega)
    fun i hi => huse i ((args_uses _ _ i).1 hi)
  obtain ⟨q1, q2⟩ := args_ok (al := al) (e := e) (intArgs g.kinds args) 0 _ p1.quiet (by omega) hargs
    fun i hi _ => p1.inHome (huse i ((args_uses _ _ i).2 hi)) fun r hr h => hal.s0 i (by rw [hr, h])
  rw [← runOps_append] at q1 q2
  have hs1 : ∀ op ∈ pre, op.straight := fun op h => by
    rcases List.mem_append.mp h with h | h
    · exact ptrsCode_straight al _ _ op h
    · exact argsCode_straight al _ _ op h
  have hPpre := hP.left
  have hrun1 := StepsIn.seg0 (R := W) (H := H) (ks := ks) hPpre hs1 hpc hj ht (noPut_append.mpr ⟨ptrsCode_no _ _ _, argsCode_no _ _ _⟩)
  let J := at_ + pre.length
  let u0 := runOps pre s
  let U : St := { u0 with pc := J }
  have hm0 : u0.mem = s.mem := q1.mem.trans p1.mem
  have hsp0 : u0.sp = s.sp := q1.sp.trans p1.sp
  have hk0 : Keeps s u0 := p1.keeps.trans q1.keeps
  have hg0 : ∀ j : G, 8 ≤ j.val → u0.g j = s.g j := fun j h =>
    (q1.g j (by omega)).trans (p1.g j (fun h' => by subst h'; revert h; decide))
  have ha0 : ∀ x : A, 10 ≤ x.val → u0.a x = s.a x := fun x h =>
    (q1.a x (fun h => h)).trans (p1.a x (by omega))
  have hUj : U.jump = none := by show u0.jump = none; rw [hk0.jump]; exact hj
  have hUt : U.trap = false := by show u0.trap = false; rw [hk0.trap]; exact ht
  have hJ0 : prog[U.pc]? = some (.jsrExt g.sym) := by simpa using hP.right 0 (by simp)
  have hrun2 := fun f => run_jsrExt prog U g.sym f hJ0 q1.quiet hUj hUt
  let u' : St := { u0 with pc := J + 1 }
  have hregs : ArgRegs (kindVals .ptr g.kinds (args.map (·.val e))) (kindVals .int g.kinds (args.map (·.val e))) u' := by
    obtain ⟨h1, h2⟩ := args_vals e g.kinds args
    refine ⟨fun i hi x hx => ?_, fun i hi => ?_⟩
    · simp only [← h1] at hi ⊢
      rw [List.length_map] at hi
      rw [List.getElem_map]
      exact (q1.a x (fun h => h)).trans (p2 i hi x (by omega))
    · simp only [← h2] at hi ⊢
      rw [List.length_map] at hi
      rw [List.getElem_map]
      have := q2 i hi
      rw [Nat.zero_add] at this; exact this
  obtain ⟨μ, hμ, hce, hej, het⟩ := hE u' ⟨q1.quiet, hm0, hsp0, ⟨hk0.rs, rfl, hk0.jump, hk0.trap, hk0.lc⟩, hg0,
    fun x h _ => ha0 x h⟩ hregs
  have hce := hce.of_pc
  let V : St := { eff (kentry u') with pc := J + 1 + 2 }
  have hhop : hopState eff { U with trap := true, pc := U.pc + 1 } = V := rfl
  have hVm : ∀ h, ¬ H g.sym h → V.mem h = applyWrites s.mem ws h := fun h hh => by
    have e : μ = _ := hce.mem
    rw [hsem] at e; exact (hμ h hh).trans (congrFun e h)
  have hVsp : V.sp = s.sp := hce.sp
  have hstep1 : ∀ i, i ≤ 1 → SameOut W U.mem (Backend.run prog i U).mem := fun i hi => .of_eq (run_stores i U fun k hk' o ho => by
    obtain rfl : k = 0 := by omega
    rw [show Backend.run prog 0 U = U from rfl, hJ0] at ho; cases ho; rfl)
  have hsteps : ∀ t, StepsIn W H prog ks V t → StepsIn W H prog ks s t := fun t h =>
    hrun1.trans (.run 1 hrun2 hstep1 (.hop rfl (by
      show prog[U.pc + 1 - 1]? = some (.jsrExt g.sym); simpa using hJ0) hk
      (by
        rw [hhop]
        refine ⟨by show SameOut _ u0.mem _; rw [hm0]; exact fun x hx => (hVm x fun h => hx (.inr h)).trans (hWs x fun h => hx (.inl h)), fun x hx => .inl ?_⟩
        have hx : outAt g.sym (kentry u') x := hx
        rw [kentry_eq u' q1.quiet] at hx
        exact hOut u' hm0 hregs x (by refine outAt_regs ?_ ?_ ?_ x hx <;> rfl)) (by rw [hhop]; exact h)))
  have hVh : HoldsAt al kept e V := by
    refine call_holds (s := s) (holdsAt_iff.mpr hkept) hdis (fun j hj' => hce.g8 j hj') fun i hi hr => ?_
    rw [hVsp, ← hslot i (hkout i hi) hr]
    simp only [readWord]
    rw [hVm _ (hHs i (hkout i hi) hr _ (by omega)), hVm _ (hHs i (hkout i hi) hr _ (by omega))]
  have hPpost : Placed prog (J + 3) post := by
    have := hP.right.right; simpa using this
  have hlen : (pre ++ ([Op.jsrExt g.sym, .nop, .nop] ++ post)).length = pre.length + 3 + post.length := by
    simp; omega
  cases hres : g.result with
  | false =>
    have hpost : post = [] := by show (if g.result then _ else _) = _; rw [hres]; rfl
    have hk' : kept = out := by show (if g.result then _ else _) = _; rw [hres]; rfl
    rw [hk'] at hVh
    refine ⟨V, hsteps V (.refl _), ?_, ?_, hce.quiet, hej, het, hce.rs, hVsp, hce.a12,
      fun j hj' _ => hce.g8 j hj', V.mem, hVm, ?_⟩
    · rw [hlen, hpost]; show J + 1 + 2 = _; simp [J]; omega
    · rw [show g.put e l v = e by simp [Foreign.put, hres]]; exact hVh
    · simp
  | true =>
    have hpost : post = resultCode al l := by show (if g.result then _ else _) = _; rw [hres]; rfl
    have hk' : kept = out.del (LSet.one l) := by show (if g.result then _ else _) = _; rw [hres]; rfl
    rw [hk'] at hVh
    have hV0 : V.g 0 = v := by
      have := hce.res hres
      rw [hsem] at this; exact this
    obtain ⟨r1, r2⟩ := result_ok hal (e := e) (s := V) (n := n) hce.quiet (by rw [hVsp]; exact hf) l hln hout
      (by simpa [hres] using hwr) hVh
    rw [hV0] at r1 r2
    rw [hpost] at hPpost hlen ⊢
    have hrun3 := StepsIn.seg1 (R := W) (H := H) (ks := ks) hPpost (resultCode_straight al l) (s := V) rfl hej het (resultCode_one _ _) (fun x hx => by
      rw [r2.mem]; split
      · next hr => exact writeWord_other _ _ _ _ fun h => hx (hWl hr x (by rw [← hVsp]; exact h))
      · rfl)
    refine ⟨{ runOps (resultCode al l) V with pc := J + 3 + (resultCode al l).length },
      hsteps _ hrun3, ?_, ?_, r2.quiet, r2.keeps.jump.trans hej, r2.keeps.trap.trans het,
      r2.keeps.rs.trans hce.rs, r2.sp.trans hVsp,
      fun x hx => (r2.a x (a12_ne_ta x hx) (Alloc.home_a (by omega))).trans (hce.a12 x hx), fun j hj' hjl => ?_, V.mem, hVm, ?_⟩
    · rw [hlen]; simp [J]; omega
    · rw [show g.put e l v = setL e l v by simp [Foreign.put, hres]]; exact r1
    · exact (r2.g j (fun h => by subst h; revert hj'; decide) (fun h => by subst h; revert hj'; decide) hjl).trans
        (hce.g8 j hj')
    · show (runOps (resultCode al l) V).mem = _
      rw [r2.mem, hVsp]; simp

/-! ## A call of a function of the program

In two halves, around the run of the callee: `call_pre` takes the run to the state the callee's theorem
starts from, `call_post` takes it from the callee's return to the end of the call. -/

/-- The arguments from the 7th on, above the caller's frame (`passStack`). -/
def stackCode (al : Alloc) (n : Nat) : Nat → List Operand → List Op
  | _, [] => []
  | j, o :: os => srcCode al scr0 o ++ ([.stSpUp (2 * n - 2 * (j + 1)) (srcReg al scr0 o)] ++
      stackCode al n (j + 1) os)

omit [Vspa.Backend.Outs] in
theorem stackCode_straight (al : Alloc) (n : Nat) : ∀ (os : List Operand) (j : Nat),
    ∀ op ∈ stackCode al n j os, op.straight
  | [], _, _, h => nomatch h
  | o :: os, j, op, h => by
    rcases List.mem_append.mp h with h | h
    · exact (srcCode_in al _ o op h).1
    · rcases List.mem_append.mp h with h | h
      · cases List.mem_singleton.mp h; rfl
      · exact stackCode_straight al n os _ op h

omit [Vspa.Backend.Outs] in
/-- Its stores are in the `n` words from `sp` on. -/
theorem stackCode_put (al : Alloc) {W : Nat → Prop} (n : Nat) {sp : Nat} (hev : sp % 2 = 0) (hW : ∀ h, sp ≤ h → h < sp + 2 * n → W h) :
    ∀ (os : List Operand) (j : Nat), j + os.length ≤ n → ∀ op ∈ stackCode al n j os, op.straight ∧ op.movesSp = false ∧ SpPut W sp op
  | [], _, _, _, h => nomatch h
  | o :: os, j, hn, op, h => by
    simp only [List.length_cons] at hn
    rcases List.mem_append.mp h with h | h
    · have := srcCode_in al _ o op h
      exact ⟨this.1, this.2.2.1, fun h => by rw [this.2.1] at h; cases h⟩
    · rcases List.mem_append.mp h with h | h
      · cases List.mem_singleton.mp h
        exact ⟨rfl, rfl, fun _ => ⟨_, _, .inr ⟨rfl, fun h he => hW h (by omega) (by omega)⟩⟩⟩
      · exact stackCode_put al n hev hW os _ (by omega) op h

/-- `t` is `s` but for `scr0`, the flags and the `n` words from `sp` on. -/
structure Up (n : Nat) (s t : St) : Prop where
  quiet : t.Quiet
  mem : ∀ h, h < s.sp.toNat ∨ s.sp.toNat + 2 * n ≤ h → t.mem h = s.mem h
  sp : t.sp = s.sp
  a : t.a = s.a
  g : ∀ r, r ≠ scr0 → t.g r = s.g r
  keeps : Keeps s t

omit [Vspa.Backend.Outs] in
theorem Up.inHome {al : Alloc} (hal : al.Good) {e : Nat → Word} {s t : St} {k : Nat} (h : Up k s t) {i n : Nat}
    (hf : Fits s.sp n) (hi : i < n) (hh : InHome al e s i) : InHome al e t i := by
  unfold InHome at hh ⊢
  cases hr : al.home i with
  | frame =>
    rw [hr] at hh; dsimp only at hh ⊢
    rw [h.sp, ← hh]
    have := hf.le
    simp only [readWord, slotH]
    rw [h.mem _ (.inl (by omega)), h.mem _ (.inl (by omega))]
  | reg r => rw [hr] at hh; exact (h.g r (fun h' => hal.s0 i (by rw [hr, h']))).trans hh
  | adr x => rw [hr] at hh; exact hh
  | dead => rw [hr] at hh; exact hh
  | fused => rw [hr] at hh; exact hh

omit [Vspa.Backend.Outs] in
/-- **The stack arguments.** -/
theorem stack_ok {al : Alloc} (hal : al.Good) {e : Nat → Word} {n nl : Nat} : ∀ (os : List Operand) (j : Nat)
    (s : St), s.Quiet → s.sp.toNat % 2 = 0 → Fits s.sp nl → j + os.length ≤ n →
    (∀ i, (usesL os).has i = true → i < nl ∧ InHome al e s i) →
    let t := runOps (stackCode al n j os) s
    Up n s t ∧ (∀ i (h : i < os.length), readWord t.mem (s.sp.toNat + 2 * n - 2 * (j + i + 1)) = os[i].val e) ∧
      ∀ i, i < j → readWord t.mem (s.sp.toNat + 2 * n - 2 * (i + 1)) =
        readWord s.mem (s.sp.toNat + 2 * n - 2 * (i + 1))
  | [], _, s, hq, _, _, _, _ => ⟨⟨hq, fun _ _ => rfl, rfl, rfl, fun _ _ => rfl, Keeps.refl s⟩,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | o :: os, j, s, hq, hev, hf, hn, hh => by
    intro t
    simp only [List.length_cons] at hn
    obtain ⟨h1, v1⟩ := src_ok (al := al) (e := e) hq scr0 o fun l hl =>
      (hh l (by simp only [usesL, LSet.has_or, hl, Bool.true_or])).2
    let u := runOps (srcCode al scr0 o) s
    let w := runOps [.stSpUp (2 * n - 2 * (j + 1)) (srcReg al scr0 o)] u
    have hw : w = { u with mem := writeWord s.mem (s.sp.toNat + 2 * n - 2 * (j + 1)) (o.val e) } := by
      show step u (.stSpUp (2 * n - 2 * (j + 1)) (srcReg al scr0 o)) = _
      simp only [step, Backend.exec, age_quiet u h1.quiet]
      rw [show u.g (srcReg al scr0 o) = o.val e from v1, show u.mem = s.mem from h1.mem, show u.sp = s.sp from h1.sp,
        show s.sp.toNat + (2 * n - 2 * (j + 1)) = s.sp.toNat + 2 * n - 2 * (j + 1) by omega]
    have hup : Up n s w := by
      rw [hw]
      refine ⟨h1.quiet, fun h hlt => ?_, h1.sp, funext fun x => h1.a x (fun h => h), fun r hr => h1.g r hr,
        ⟨h1.keeps.1, h1.keeps.2, h1.keeps.3, h1.keeps.4, h1.keeps.5⟩⟩
      simp only [writeWord, updMem]
      rw [if_neg (by omega), if_neg (by omega)]
    obtain ⟨h2, v2, k2⟩ := stack_ok hal (n := n) os (j + 1) w hup.quiet (by rw [hup.sp]; exact hev)
      (by rw [hup.sp]; exact hf) (by omega) fun i hi => by
        have := hh i (by simp only [usesL, LSet.has_or, hi, Bool.or_true])
        exact ⟨this.1, hup.inHome hal hf this.1 this.2⟩
    have ht : t = runOps (stackCode al n (j + 1) os) w := by
      show runOps (_ ++ (_ ++ _)) s = _; rw [runOps_append, runOps_append]
    rw [← ht] at h2 v2 k2
    rw [hup.sp] at v2 k2
    refine ⟨⟨h2.quiet, fun h hlt => (h2.mem h (by rw [hup.sp]; exact hlt)).trans (hup.mem h hlt),
      h2.sp.trans hup.sp, h2.a.trans hup.a, fun r hr => (h2.g r hr).trans (hup.g r hr),
      hup.keeps.trans h2.keeps⟩, fun i hi => ?_, fun i hi => ?_⟩
    · cases i with
      | zero =>
        rw [show j + 0 + 1 = j + 1 by omega, k2 j (by omega), hw]
        exact readWord_writeWord _ _ _
      | succ i =>
        rw [show j + (i + 1) + 1 = j + 1 + i + 1 by omega]
        exact v2 i (by simpa using hi)
    · rw [k2 i (by omega), hw]
      exact readWord_writeWord_ne _ _ _ _ (by omega)

omit [Vspa.Backend.Outs] in
theorem argsOk_take {al : Alloc} : ∀ (os : List Operand) (i k : Nat), al.argsOk i os = true →
    al.argsOk i (os.take k) = true
  | [], _, _, _ => by simp [Alloc.argsOk]
  | _ :: _, _, 0, _ => by simp [Alloc.argsOk]
  | o :: os, i, k + 1, h => by
    simp only [Alloc.argsOk, Bool.and_eq_true, List.take_succ_cons] at h ⊢
    exact ⟨h.1, argsOk_take os _ _ h.2⟩

omit [Vspa.Backend.Outs] in
theorem usesL_sub {os : List Operand} {i : Nat} : ∀ {ps : List Operand}, (∀ o ∈ ps, o ∈ os) →
    (usesL ps).has i = true → (usesL os).has i = true
  | [], _, h => by simp [usesL, LSet.not_has_zero] at h
  | p :: ps, hs, h => by
    simp only [usesL, LSet.has_or, Bool.or_eq_true] at h
    rcases h with h | h
    · have : ∀ os : List Operand, p ∈ os → (usesL os).has i = true := by
        intro os
        induction os with
        | nil => intro h'; cases h'
        | cons o os ih =>
          intro h'
          simp only [usesL, LSet.has_or, Bool.or_eq_true]
          rcases List.mem_cons.mp h' with rfl | h'
          · exact .inl h
          · exact .inr (ih h')
      exact this os (hs p (List.mem_cons_self ..))
    · exact usesL_sub (fun o ho => hs o (List.mem_cons_of_mem _ ho)) h

/-- The code before a call of a function of the program. -/
def passCode (al : Alloc) (args : List Operand) : List Op :=
  let n := (args.drop 6).length
  stackCode al n 0 (args.drop 6) ++ (argsCode al 0 (args.take 6) ++ pushSp (2 * n))

/-- `l := f(args)` at op index `at_`, the function at `target`. -/
def fnCallCode (al : Alloc) (at_ target l : Nat) (args : List Operand) : List Op :=
  passCode al args ++ (callOps .soft (at_ + (passCode al args).length) target ++
    (popSp (2 * (args.drop 6).length) ++ resultCode al l))

omit [Vspa.Backend.Outs] in
/-- `add sp` / `sub sp` around a call move `sp` and nothing else. -/
theorem pushSp_ok (h : Nat) (s : St) (hq : s.Quiet) (hb : (s.sp + BitVec.ofNat 32 h).toNat < 2 ^ 19) :
    runOps (pushSp h) s = { s with sp := s.sp + BitVec.ofNat 32 h } := by
  unfold pushSp; split
  · next h0 => subst h0; simp [runOps]
  · simp only [runOps, step, Backend.exec, age_quiet s hq, cutSp_of hb]

omit [Vspa.Backend.Outs] in
theorem popSp_ok (h : Nat) (s : St) (hq : s.Quiet) (hb : (s.sp - BitVec.ofNat 32 h).toNat < 2 ^ 19) :
    runOps (popSp h) s = { s with sp := s.sp - BitVec.ofNat 32 h } := by
  unfold popSp; split
  · next h0 => subst h0; simp [runOps]
  · simp only [runOps, step, Backend.exec, age_quiet s hq, cutSp_of hb]

/-- What the callee's theorem starts from: the state at the call's linkage ops. -/
structure AtCallee (e : Nat → Word) (args : List Operand) (c : Nat) (s x : St) : Prop where
  pc : x.pc = c
  quiet : x.Quiet
  jump : x.jump = none
  trap : x.trap = false
  rs : x.rs = s.rs
  sp : x.sp = s.sp + BitVec.ofNat 32 (2 * (args.length - 6))
  regs : ∀ i (h : i < args.length), i < 6 → x.g (wr i) = args[i].val e
  stack : ∀ j (h : 6 + j < args.length),
    readWord x.mem (s.sp.toNat + 2 * (args.length - 6) - 2 * (j + 1)) = args[6 + j].val e
  mem : ∀ h, h < s.sp.toNat ∨ s.sp.toNat + 2 * (args.length - 6) ≤ h → x.mem h = s.mem h
  g8 : ∀ j : G, 8 ≤ j.val → x.g j = s.g j
  a : x.a = s.a

/-- **To the callee.** -/
theorem call_pre {al : Alloc} (hal : al.Good) (ks : List (String × (St → St))) (prog : Array Op)
    (name : String) (l target : Nat) (args : List Operand) {ex : List LSet} {out : LSet} {n : Nat} (at_ : Nat)
    (hP : Placed prog at_ (fnCallCode al at_ target l args)) {e : Nat → Word} (s : St) (hpc : s.pc = at_)
    (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false) (hf : Fits s.sp n)
    (hs1 : s.sp.toNat + 2 * (args.length - 6) < 2 ^ 19) (hev : s.sp.toNat % 2 = 0) (hargs : ∀ i, (usesL args).has i = true → i < n)
    (hck : al.okS ex out (.call l (.fn name) args) = true)
    (hh : HoldsAt al (Stmt.live al.dead ex out (.call l (.fn name) args)) e s) {W : Nat → Prop} {H : String → Nat → Prop}
    (hW : ∀ h, s.sp.toNat ≤ h → h < s.sp.toNat + 2 * (args.length - 6) → W h) :
    ∃ x, StepsIn W H prog ks s x ∧ AtCallee e args (at_ + (passCode al args).length) s x := by
  have hck : al.argsOk 0 args = true := by
    simp only [Alloc.okS, Bool.and_eq_true] at hck; exact hck.1.1
  have huse : ∀ i, (usesL args).has i = true → InHome al e s i := fun i hi => Held.inHome (hh i (by
    rw [Stmt.live, LSet.has_or, hi, Bool.or_true])) (Alloc.reads_homeL (Alloc.argsOk_reads hck) hi)
  obtain ⟨u1, v1, -⟩ := stack_ok (e := e) hal (n := (args.drop 6).length) (args.drop 6) 0 s hq hev hf (by omega)
    fun i hi => by
      have := usesL_sub (fun o ho => List.mem_of_mem_drop ho) hi
      exact ⟨hargs i this, huse i this⟩
  have h6 : (args.take 6).length ≤ 6 := by rw [List.length_take]; omega
  obtain ⟨q1, q2⟩ := args_ok (al := al) (e := e) (args.take 6) 0 _ u1.quiet (by omega) (argsOk_take _ _ _ hck)
    fun i hi _ => by
      have := usesL_sub (fun o ho => List.mem_of_mem_take ho) hi
      exact u1.inHome hal hf (hargs i this) (huse i this)
  have hs : ∀ op ∈ passCode al args, op.straight := fun op h => by
    rcases List.mem_append.mp h with h | h
    · exact stackCode_straight al _ _ _ op h
    · rcases List.mem_append.mp h with h | h
      · exact argsCode_straight al _ _ op h
      · exact pushSp_straight _ op h
  have hrun := StepsIn.seg (R := W) (H := H) (ks := ks) hP.left hs hpc hj ht fun k _ => by
    have hdl : (args.drop 6).length = args.length - 6 := List.length_drop
    have h1 := spPuts_mem (R := W) (stackCode al (args.drop 6).length 0 (args.drop 6)) s fun op h =>
      stackCode_put al _ (by omega) (fun h h1 h2 => hW h h1 (by rw [← hdl]; exact h2)) _ _ (by omega) op h
    have h2 : noPut (argsCode al 0 (args.take 6) ++ pushSp (2 * (args.drop 6).length)) = true :=
      noPut_append.mpr ⟨argsCode_no _ _ _, by unfold pushSp; split <;> rfl⟩
    unfold passCode; dsimp only
    rw [List.take_append, runOps_append]
    exact (h1 k).trans (.of_eq (runOps_stores _ _ (all_take h2 _)))
  have hcode : runOps (passCode al args) s = _ := (runOps_append _ _ _).trans (runOps_append _ _ _)
  rw [pushSp_ok _ _ q1.quiet (by
    rw [q1.sp, u1.sp, BitVec.toNat_add, BitVec.toNat_ofNat, List.length_drop]; omega)] at hcode
  generalize runOps (stackCode al (args.drop 6).length 0 (args.drop 6)) s = a at u1 v1 q1 q2 hcode
  generalize runOps (argsCode al 0 (args.take 6)) a = b at q1 q2 hcode
  have hk := u1.keeps.trans q1.keeps
  have hdl : (args.drop 6).length = args.length - 6 := List.length_drop
  refine ⟨_, hrun, ?_⟩
  rw [hcode]
  refine ⟨rfl, q1.quiet, hk.jump.trans hj, hk.trap.trans ht, hk.rs, ?_, fun i hi h6 => ?_, fun j hj' => ?_,
    fun h hlt => ?_, fun j hj' => ?_, ?_⟩
  · show b.sp + _ = _; rw [q1.sp, u1.sp, hdl]
  · have := q2 i (by rw [List.length_take]; omega)
    rw [Nat.zero_add, List.getElem_take] at this; exact this
  · have := v1 j (by rw [hdl]; omega)
    simp only [hdl, List.getElem_drop, Nat.zero_add] at this
    show readWord b.mem _ = _
    rw [q1.mem]; exact this
  · exact (congrFun q1.mem h).trans (u1.mem h (by rw [hdl]; exact hlt))
  · exact (q1.g j (by omega)).trans (u1.g j (fun h => by subst h; revert hj'; decide))
  · exact (funext fun x => q1.a x (fun h => h)).trans u1.a

/-- **From the callee's return to the end of the call.** `y` is the state the callee's theorem gives:
`v` in `g0`, memory below `sp` as before outside the guarded region `Gd`. `hG`: no frame word of a
live local or of the target is in `Gd`. -/
theorem call_post {al : Alloc} (hal : al.Good) (ks : List (String × (St → St))) (prog : Array Op)
    (name : String) (l target : Nat) (args : List Operand) {ex : List LSet} {out : LSet} {n : Nat} (at_ : Nat)
    (hP : Placed prog at_ (fnCallCode al at_ target l args)) {e : Nat → Word} {Gd : Nat → Bool} (s y : St)
    (hf : Fits s.sp n) (hs1 : s.sp.toNat < 2 ^ 19) (hln : l < n) (hout : ∀ i, out.has i = true → i < n)
    (hck : al.okS ex out (.call l (.fn name) args) = true)
    (hh : HoldsAt al (Stmt.live al.dead ex out (.call l (.fn name) args)) e s) (v : Word)
    (hpc : y.pc = at_ + (passCode al args).length + 4) (hq : y.Quiet) (hj : y.jump = none)
    (ht : y.trap = false) (hsp : y.sp = s.sp + BitVec.ofNat 32 (2 * (args.length - 6)))
    (hv : y.g (wr 0) = v) {R : Nat → Prop}
    (hR : ∀ i, out.has i = true → al.home i = .frame → ∀ h, h - h % 2 = slotH s.sp i - slotH s.sp i % 2 → R h)
    (hm : ∀ h, R h → Gd h = false → y.mem h = s.mem h)
    (hg : ∀ j : G, 8 ≤ j.val → y.g j = s.g j)
    (hG : ∀ i, out.has i = true ∨ i = l → al.home i = .frame → ∀ h,
      h - h % 2 = slotH s.sp i - slotH s.sp i % 2 → Gd h = false) {W : Nat → Prop} {H : String → Nat → Prop}
    (hWl : al.home l = .frame → ∀ h, h - h % 2 = slotH s.sp l - slotH s.sp l % 2 → W h) :
    ∃ t, StepsIn W H prog ks y t ∧ t.pc = at_ + (fnCallCode al at_ target l args).length ∧
      HoldsAt al out (setL e l v) t ∧ t.Quiet ∧ t.jump = none ∧ t.trap = false ∧ t.rs = y.rs ∧
      t.sp = s.sp ∧ (∀ x : A, 12 ≤ x.val → t.a x = y.a x) ∧
      (∀ j : G, 8 ≤ j.val → al.home l ≠ .reg j → t.g j = s.g j) ∧
      (∀ h, Gd h = true → t.mem h = y.mem h) ∧
      (∀ h, R h → Gd h = false → (al.home l = .frame →
        h - h % 2 ≠ slotH s.sp l - slotH s.sp l % 2) → t.mem h = s.mem h) := by
  have hdl : (args.drop 6).length = args.length - 6 := List.length_drop
  simp only [Alloc.okS, Bool.and_eq_true, Callee.writes, Bool.not_true, Bool.false_or, if_true] at hck
  obtain ⟨⟨-, hdis⟩, hwr⟩ := hck
  let V : St := { y with sp := s.sp, pc := at_ + (passCode al args).length + 4 + (popSp (2 * (args.drop 6).length)).length }
  have hpop : { runOps (popSp (2 * (args.drop 6).length)) y with
      pc := at_ + (passCode al args).length + 4 + (popSp (2 * (args.drop 6).length)).length } = V := by
    have : y.sp - BitVec.ofNat 32 (2 * (args.drop 6).length) = s.sp := by
      rw [hsp, hdl, BitVec.add_sub_cancel]
    rw [popSp_ok _ _ hq (by rw [this]; exact hs1)]
    exact congrArg (fun x : Word => ({ y with
      sp := x, pc := at_ + (passCode al args).length + 4 + (popSp (2 * (args.drop 6).length)).length } : St)) this
  have hP2 : Placed prog (at_ + (passCode al args).length + 4)
      (popSp (2 * (args.drop 6).length) ++ resultCode al l) := by
    have := hP.right.right; simpa [callOps, Nat.add_assoc] using this
  have hrun1 := StepsIn.seg0 (R := W) (H := H) (ks := ks) hP2.left (popSp_straight _) hpc hj ht (by unfold popSp; split <;> rfl)
  rw [hpop] at hrun1
  have hVh : HoldsAt al (out.del (LSet.one l)) e V := by
    refine call_holds (s := s) (fun i hi => hh i ?_) hdis hg fun i hi hr => ?_
    · rw [Stmt.live, LSet.has_or]
      rw [show LSet.has (if Callee.writes (.fn name) = true then out.del (LSet.one l) else out) i = true from hi]; rfl
    · rw [LSet.has_del, Bool.and_eq_true] at hi
      have hg' := hG i (.inl hi.1) hr
      show readWord y.mem (slotH s.sp i) = _
      simp only [readWord]
      rw [hm _ (hR i hi.1 hr _ (by omega)) (hg' _ (by omega)), hm _ (hR i hi.1 hr _ (by omega)) (hg' _ (by omega))]
  obtain ⟨r1, r2⟩ := result_ok hal (e := e) (s := V) (n := n) hq hf l hln hout hwr hVh
  rw [show V.g 0 = v from hv] at r1 r2
  have hrun2 := StepsIn.seg1 (R := W) (H := H) (ks := ks) hP2.right (resultCode_straight al l) (s := V) rfl hj ht (resultCode_one _ _) (fun x hx => by
    rw [r2.mem]; split
    · next hr => exact writeWord_other _ _ _ _ fun h => hx (hWl hr x h)
    · rfl)
  refine ⟨{ runOps (resultCode al l) V with pc := at_ + (passCode al args).length + 4 +
      (popSp (2 * (args.drop 6).length)).length + (resultCode al l).length },
    hrun1.trans hrun2, ?_, r1, r2.quiet, r2.keeps.jump.trans hj, r2.keeps.trap.trans ht,
    r2.keeps.rs, r2.sp, fun x hx => r2.a x (a12_ne_ta x hx) (Alloc.home_a (by omega)), fun j hj' hjl => ?_, fun h hGh => ?_, fun h hlt hGh hne => ?_⟩
  · simp [fnCallCode, callOps]; omega
  · exact (r2.g j (fun h => by subst h; revert hj'; decide) (fun h => by subst h; revert hj'; decide) hjl).trans (hg j hj')
  · show (runOps (resultCode al l) V).mem h = _
    rw [r2.mem]
    split
    · next hr =>
      have hne : h - h % 2 ≠ slotH s.sp l - slotH s.sp l % 2 := fun e => by
        rw [hG l (.inr rfl) hr h e] at hGh; cases hGh
      show writeWord y.mem (slotH s.sp l) v h = _
      simp only [writeWord, updMem]
      rw [if_neg (by omega), if_neg (by omega)]
    · rfl
  · show (runOps (resultCode al l) V).mem h = _
    rw [r2.mem]
    split
    · next hr =>
      have hne := hne hr
      show writeWord y.mem (slotH s.sp l) v h = _
      simp only [writeWord, updMem]
      rw [if_neg (by omega), if_neg (by omega)]
      exact hm h hlt hGh
    · exact hm h hlt hGh

end Vspa.Backend.Mir
