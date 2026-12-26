/-
Which loops become hardware loops (docs/REGALLOC.md): `while i < n { …; i += 1 }` with an unsigned test, a body of straight
code, and an `n` that the body leaves alone. The count is `n - i`, known at the loop's start.
-/
import VspaModel.Backend.HomeSelect
import VspaModel.Backend.Simp

namespace Vspa.Backend.Mir

/-! ## The body -/

/-- Statements that make straight code: every `cond` a move. -/
def tameL (al : Alloc) (imm : Binary → Word → Bool) : List Stmt → Bool
  | [] => true
  | .assign l rv :: .cond o a b :: r =>
    (if al.fused.has l then pairMove al imm rv a b else moveOf al (wordTest al o) a b).isSome && tameL al imm r
  | .cond o a b :: r => (moveOf al (wordTest al o) a b).isSome && tameL al imm r
  | .assign _ _ :: r => tameL al imm r
  | .store _ _ _ :: r => tameL al imm r
  | _ => false

/-- What `tameL` says of the statements alone. -/
def softS : Stmt → Bool
  | .assign _ _ | .store _ _ _ => true
  | .cond _ a b => oneSet a b
  | _ => false

/-- Such a `cond` sets one local, on either side. -/
theorem oneSet_exec {a b : List Stmt} (h : oneSet a b = true) (o : Operand) : ∃ l, (Stmt.cond o a b).writes.has l = true ∧
    ∀ {Gd : Nat → Bool} {P : Program} {f top : Nat} (tk : Bool) (e : Nat → Word) (m : Nat → Half) {y : Res × (Nat → Word) × (Nat → Half)},
      execG Gd P f top (if tk then a else b) e m = some y → ∃ v, y = (.done, setL e l v, m) := by
  unfold oneSet at h
  cases hs : selectOf a b with
  | some w =>
    obtain ⟨l, o1, o2⟩ := w
    refine ⟨l, ?_, fun tk e m y hy => ⟨_, selectOf_exec' hs tk e m hy⟩⟩
    rw [Stmt.writes, LSet.has_or]
    unfold selectOf at hs
    split at hs
    · split at hs
      · cases hs; simp [Stmt.writesL, Stmt.writes, LSet.has_or, LSet.has_one]
      · cases hs
    · cases hs; simp [Stmt.writesL, Stmt.writes, LSet.has_or, LSet.has_one]
    · cases hs; simp [Stmt.writesL, Stmt.writes, LSet.has_or, LSet.has_one]
    · cases hs
  | none =>
    rw [hs, Option.isSome_none, Bool.false_or, Bool.or_eq_true, Option.isSome_iff_exists, Option.isSome_iff_exists] at h
    rcases h with h | ⟨⟨z, l, op1, i, v, op, w⟩, h⟩
    case inr =>
      refine ⟨l, ?_, fun tk e m y hy => ⟨_, twoStep_exec h tk e m hy⟩⟩
      have := (twoStep_sides h).2.2.1
      rw [Stmt.writes, LSet.has_or]
      cases z
      · rw [show b = _ from this]; simp [Stmt.writesL, Stmt.writes, LSet.has_or, LSet.has_one]
      · rw [show a = _ from this]; simp [Stmt.writesL, Stmt.writes, LSet.has_or, LSet.has_one]
    obtain ⟨⟨z, l, op, x, w⟩, h⟩ := h
    refine ⟨l, ?_, fun tk e m y hy => ⟨_, opOf_exec h tk e m hy⟩⟩
    have := (opOf_sides h).2.1
    rw [Stmt.writes, LSet.has_or]
    cases z
    · rw [show b = _ from this]; simp [Stmt.writesL, Stmt.writes, LSet.has_or, LSet.has_one]
    · rw [show a = _ from this]; simp [Stmt.writesL, Stmt.writes, LSet.has_or, LSet.has_one]

theorem moveOf_soft {al : Alloc} {T : List Op × Op × Cond} {a b : List Stmt} (h : (moveOf al T a b).isSome = true) :
    oneSet a b = true := by
  unfold moveOf at h
  unfold oneSet
  split at h
  · next hs => rw [hs]; rfl
  · next hs => rw [hs]; simp
  · cases hs : twoStep a b with
    | none => rw [hs] at h; cases h
    | some w => simp

theorem pairMove_soft {al : Alloc} {imm : Binary → Word → Bool} {rv : Rvalue} {a b : List Stmt}
    (h : (pairMove al imm rv a b).isSome = true) : oneSet a b = true := by
  unfold pairMove at h
  split at h
  · split at h
    · exact moveOf_soft h
    split at h
    · exact moveOf_soft h
    · cases h
  · cases h

theorem tameL_soft {al : Alloc} {imm : Binary → Word → Bool} (ss : List Stmt) (h : tameL al imm ss = true) : ss.all softS = true := by
  induction ss using tameL.induct with
  | case1 => rfl
  | case2 l rv o a b r ih =>
    rw [tameL, Bool.and_eq_true] at h
    simp only [List.all_cons, softS, Bool.true_and, Bool.and_eq_true]
    refine ⟨?_, ih h.2⟩
    have h1 := h.1
    split at h1
    · exact pairMove_soft h1
    · exact moveOf_soft h1
  | case3 o a b r ih =>
    rw [tameL, Bool.and_eq_true] at h
    simp only [List.all_cons, softS, Bool.and_eq_true]
    exact ⟨moveOf_soft h.1, ih h.2⟩
  | case4 l rv r hn ih =>
    rw [tameL] at h
    · simp only [List.all_cons, softS, Bool.true_and]; exact ih h
    · exact hn
  | case5 w p v r ih =>
    rw [tameL] at h
    simp only [List.all_cons, softS, Bool.true_and]; exact ih h
  | case6 ss h1 h2 h3 h4 h5 => rw [tameL] at h <;> first | cases h | assumption

/-! ## The counter -/

/-- What is known of the counter: the locals that hold it plus a constant, and the constant. -/
def upStep (S : List (Nat × Word)) (s : Stmt) : List (Nat × Word) :=
  let R := S.filter fun x => !s.writes.has x.1
  match s with
  | .assign j (.binary .add (.loc k) (.const v)) => match S.lookup k with
    | some x => (j, x + v) :: R
    | none => R
  | .assign j (.use (.loc k)) => match S.lookup k with
    | some x => (j, x) :: R
    | none => R
  | _ => R

/-- `i` at the end is `i + 2^t` at the start. -/
def ups (i : Nat) (ss : List Stmt) (t : Nat) : Bool :=
  match (ss.foldl upStep [(i, 0#32)]).lookup i with
  | some v => v == BitVec.ofNat 32 (2 ^ t)
  | none => false

/-- The state of `upStep` is right for the locals `e`; `x` is the counter's first value. -/
def UpOk (x : Word) (S : List (Nat × Word)) (e : Nat → Word) : Prop := ∀ y ∈ S, e y.1 = x + y.2

theorem upsLookup_mem {S : List (Nat × Word)} {k : Nat} {v : Word} (h : S.lookup k = some v) : (k, v) ∈ S := by
  induction S with
  | nil => cases h
  | cons y S ih =>
    obtain ⟨a, b⟩ := y
    rw [List.lookup_cons] at h
    split at h
    · rename_i hh; cases h; rw [beq_iff_eq.mp hh]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

theorem soft_writes {s : Stmt} {rest : List Stmt} (hs : softS s = true) {Gd : Nat → Bool} {P : Program} {f top : Nat}
    {e e' : Nat → Word} {m m' : Nat → Half} {r : Res} (h : execG Gd P (f + 1) top (s :: rest) e m = some (r, e', m')) :
    ∃ e1 m1, execG Gd P f top rest e1 m1 = some (r, e', m') ∧ (∀ i, s.writes.has i = false → e1 i = e i) ∧
      ∀ j rv, s = .assign j rv → ∃ v, rv.evalG Gd e m top = some v ∧ e1 = setL e j v := by
  cases s with
  | assign l rv =>
    rw [execG] at h
    split at h
    · next v hv =>
      refine ⟨_, _, h, fun i hi => ?_, fun j rv' he => ?_⟩
      · rw [Stmt.writes, LSet.has_one, decide_eq_false_iff_not] at hi
        exact if_neg fun h => hi h.symm
      · cases he; exact ⟨v, hv, rfl⟩
    · cases h
  | store w p v =>
    rw [execG] at h
    split at h
    · exact ⟨_, _, h, fun _ _ => rfl, fun _ _ he => nomatch he⟩
    · cases h
  | cond o a b =>
    rw [execG] at h
    obtain ⟨l, hw, hs⟩ := oneSet_exec (o := o) (show oneSet a b = true from hs)
    cases h1 : execG Gd P f top (if o.val e ≠ 0#32 then a else b) e m with
    | none => rw [h1] at h; cases h
    | some y =>
      obtain ⟨v, h2⟩ := hs (decide (o.val e ≠ 0#32)) e m (y := y) (f := f) (Gd := Gd) (P := P) (top := top)
        (by rw [← h1]; congr 1; by_cases hz : o.val e = 0#32 <;> simp [hz])
      rw [h1, h2] at h
      refine ⟨_, _, h, fun i hi => ?_, fun _ _ he => nomatch he⟩
      refine if_neg fun hil => ?_
      subst hil
      rw [hw] at hi; cases hi
  | _ => cases hs

theorem soft_run {Gd : Nat → Bool} {P : Program} {top : Nat} {x : Word} : ∀ (ss : List Stmt) (_ : ss.all softS = true) (f : Nat)
    {S : List (Nat × Word)} {e e' : Nat → Word} {m m' : Nat → Half} {r : Res} (_ : execG Gd P f top ss e m = some (r, e', m')) (_ : UpOk x S e),
    r = .done ∧ (∀ j, (Stmt.writesL ss).has j = false → e' j = e j) ∧ UpOk x (ss.foldl upStep S) e'
  | _, _, 0, _, _, _, _, _, _, h, _ => by simp [execG] at h
  | [], _, f + 1, _, _, _, _, _, _, h, hS => by
    rw [execG] at h; cases h; exact ⟨rfl, fun _ _ => rfl, hS⟩
  | s :: ss, hs, f + 1, S, e, e', m, m', r, h, hS => by
    simp only [List.all_cons, Bool.and_eq_true] at hs
    obtain ⟨e1, m1, h1, h2, h3⟩ := soft_writes hs.1 h
    have hR : UpOk x (S.filter fun x => !s.writes.has x.1) e1 := fun y hy => by
      obtain ⟨hy, hw⟩ := List.mem_filter.mp hy
      rw [h2 y.1 (by simpa using hw)]; exact hS y hy
    -- a local that gets the counter plus a constant
    have add : ∀ j rv v, s = .assign j rv → (∀ w, rv.evalG Gd e m top = some w → w = x + v) →
        UpOk x ((j, v) :: S.filter fun x => !s.writes.has x.1) e1 := by
      intro j rv v he hv y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · obtain ⟨w, hv1, he1⟩ := h3 j rv he
        rw [he1]; exact (if_pos rfl).trans (hv w hv1)
      · exact hR y hy
    have hS1 : UpOk x (upStep S s) e1 := by
      unfold upStep
      dsimp only
      split
      · next j k v =>
        split
        · next y hy =>
          refine add j _ _ rfl fun w hw => ?_
          have hw : some (e k + v) = some w := hw
          rw [← Option.some.inj hw, hS _ (upsLookup_mem hy), BitVec.add_assoc]
        · exact hR
      · next j k =>
        split
        · next y hy =>
          refine add j _ _ rfl fun w hw => ?_
          have hw : some (e k) = some w := hw
          rw [← Option.some.inj hw, hS _ (upsLookup_mem hy)]
        · exact hR
      · exact hR
    obtain ⟨r1, r2, r3⟩ := soft_run ss hs.2 f h1 hS1
    refine ⟨r1, fun j hj => ?_, r3⟩
    rw [Stmt.writesL, LSet.has_or, Bool.or_eq_false_iff] at hj
    rw [r2 j hj.2, h2 j hj.1]

/-! ## The loops -/

/-- The bound, for rounds of `2^t`: the last of them may go over it. -/
def Operand.up (n : Operand) (t : Nat) : Operand := match n with
  | .const v => .const (v + BitVec.ofNat 32 (2 ^ t - 1))
  | .loc j => .loc j

/-- `n - i` in `scr1`. -/
def hwDiff (al : Alloc) (i : Nat) (n : Operand) : List Op :=
  srcCode al scr0 n ++ (srcCode al scr1 (.loc i) ++ [.alu .sub scr1 (srcReg al scr0 n) (srcReg al scr1 (.loc i))])

/-- The count's code at the start, for steps of `2^t`. -/
def hwCount (al : Alloc) (i : Nat) (n : Operand) (t : Nat) : List Op :=
  hwDiff al i (n.up t) ++ if t = 0 then [] else [.alui .sr scr1 scr1 (BitVec.ofNat 32 t)]

/-- To a loop at `a2` in software, if the count may be too large. -/
def hwGuard (n : Operand) (a2 : Nat) : List Op :=
  match n with
  | .const _ => []
  | .loc _ => [.mvi scr0 65536#32, .cmp scr0 scr1, .nop, .jmpc .lo a2, .nop, .nop]

/-- The certificate for the body of the loop with the counter `i`. -/
def Alloc.inLoop (al : Alloc) (i : Nat) : Alloc := if al.free.has i then al.cut i else al

/-- The loop `while i < n { a; r }`, where `l` is the test's word and a round adds `2^t` to `i`, can run in hardware. -/
def hwOk (al : Alloc) (imm : Binary → Word → Bool) (l i : Nat) (n : Operand) (a r : List Stmt) (t : Nat) : Bool :=
  al.hw && al.fused.has l && !Nat.beq i l && tameL (al.inLoop i) imm a && tameL (al.inLoop i) imm r && ups i (a ++ r) t && Nat.ble t 10 &&
  match n with
  | .const v => Nat.ble (v.toNat + (2 ^ t - 1)) 65536
  | .loc j => Nat.beq t 0 && !Nat.beq j l && !(Stmt.writesL a).has j && !(Stmt.writesL r).has j

/-- The counter, the bound, the exit and the step of a loop's body `b` that can run in hardware. -/
def hwOf (al : Alloc) (imm : Binary → Word → Bool) : List Stmt → Option (Nat × Operand × Nat × Nat)
  | .assign l (.binary .isBelow (.loc i) n) :: .cond _ a [.exit (d + 1)] :: r =>
    let t := ((List.range 11).find? (ups i (a ++ r))).getD 0
    if hwOk al imm l i n a r t then some (i, n, d, t) else none
  | _ => none

theorem hwOf_some {al : Alloc} {imm : Binary → Word → Bool} {b : List Stmt} {i d t : Nat} {n : Operand} (h : hwOf al imm b = some (i, n, d, t)) :
    ∃ l o a r, b = .assign l (.binary .isBelow (.loc i) n) :: .cond o a [.exit (d + 1)] :: r ∧ hwOk al imm l i n a r t = true := by
  unfold hwOf at h
  split at h
  · dsimp only at h
    split at h
    · next hc => cases h; exact ⟨_, _, _, _, rfl, hc⟩
    · cases h
  · cases h

theorem moveOf_straight {al : Alloc} {T : List Op × Op × Cond} (hT : ∀ o ∈ T.1 ++ [T.2.1], o.straight) {a b : List Stmt} {ops : List Op}
    (h : moveOf al T a b = some ops) : ∀ o ∈ ops, o.straight := by
  unfold moveOf at h
  split at h
  · exact selectCode_straight hT h
  · exact opCode_straight hT h
  · obtain ⟨w, -, h⟩ := Option.bind_eq_some_iff.mp h; exact stepCode_straight hT h

theorem wordTest_straight (al : Alloc) (o : Operand) : ∀ x ∈ (wordTest al o).1 ++ [(wordTest al o).2.1], x.straight := by
  intro x h
  rcases List.mem_append.mp h with h | h
  · exact (srcCode_in al _ _ x h).1
  · cases List.mem_singleton.mp h; rfl

theorem pairMove_straight {al : Alloc} {imm : Binary → Word → Bool} {rv : Rvalue} {a b : List Stmt} {ops : List Op}
    (h : pairMove al imm rv a b = some ops) : ∀ o ∈ ops, o.straight := by
  unfold pairMove at h
  split at h
  · split at h
    · refine moveOf_straight (fun x hx => ?_) h
      rcases List.mem_append.mp hx with hx | hx
      · exact (srcCode_in al _ _ x hx).1
      · cases List.mem_singleton.mp hx; rfl
    split at h
    · refine moveOf_straight (fun x hx => ?_) h
      have hs : ∀ (t : G) o, ∀ o' ∈ srcCode al t o, o'.straight := fun t o o' h => (srcCode_in al t o o' h).1
      unfold cmpCode at hx
      split at hx <;> try split at hx
      all_goals
        simp only [List.append_assoc, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · exact hs _ _ _ hx
        · first
            | (subst hx; rfl)
            | (rcases hx with hx | hx
               · exact hs _ _ _ hx
               · subst hx; rfl)
    · cases h
  · cases h

/-- The bound is a constant, so the count always fits, and the loop needs no software form. -/
def hwSole (al : Alloc) (imm : Binary → Word → Bool) (b : List Stmt) : Bool :=
  match hwOf al imm b with
  | some (_, .const _, _, _) => true
  | _ => false

/-- The code of such a loop: test, count, the loop in hardware. `set.loop` gets its count a bundle early,
and one bundle stands behind it. `x` is the loop's exit. Where the count is too large it goes on behind this code, where the software form then stands. -/
def hwPre (al : Alloc) (test body : List Op) (at_ : Nat) (i : Nat) (n : Operand) (t x : Nat) : List Op :=
  let k := (hwCount al i n t).length + (hwGuard n 0).length + 3
  let bAt := at_ + test.length + 3 + k
  let a2 := bAt + body.length + 4
  (test ++ [.jmpc .hs x, .nop, .nop]) ++ (hwCount al i n t ++ (hwGuard n a2 ++ ([.nop, .setLoop scr1, .nop] ++
    ((body ++ [.loopEnd bAt]) ++ [.jmp x, .nop, .nop]))))

/-- The rounds of a loop behind `l := k`, if `l` is its counter and it has a constant bound above `k`. -/
def hwRounds (al : Alloc) (imm : Binary → Word → Bool) (l : Nat) (rv : Rvalue) (b : List Stmt) : Option Word :=
  match rv, hwOf al imm b with
  | .use (.const k), some (i, .const v, _, t) =>
    if Nat.beq i l && Nat.blt k.toNat v.toNat then some ((v + BitVec.ofNat 32 (2 ^ t - 1) - k) >>> t) else none
  | _, _ => none

/-- The code of a loop that is known to run `k` rounds, at `at_`: no test in front and nothing to count. -/
def hwKnown (k : Word) (body : List Op) (at_ x : Nat) : List Op :=
  [.mvi scr1 k] ++ ([.nop, .setLoop scr1, .nop] ++ ((body ++ [.loopEnd (at_ + 4)]) ++ [.jmp x, .nop, .nop]))

theorem hwGuard_len (n : Operand) (a b : Nat) : (hwGuard n a).length = (hwGuard n b).length := by cases n <;> rfl

theorem hwPre_len (al : Alloc) (test : List Op) {body body' : List Op} (hb : body.length = body'.length)
    (at_ at' i : Nat) (n : Operand) (t x x' : Nat) : (hwPre al test body at_ i n t x).length = (hwPre al test body' at' i n t x').length := by
  simp only [hwPre, List.length_append, List.length_cons, List.length_nil, hb]
  cases n <;> rfl

end Vspa.Backend.Mir
