/-
A `cond` that only sets one local, as conditional moves instead of a jump (docs/REGALLOC.md): the form
(`selectCode`), and that behind it every live local is in its home (`condSelect_ok`). It takes any
test that ends in a compare op: a word against 0, or a comparison kept in the flags (`cmpCode_ok`).
-/
import VspaModel.Backend.HomeOps
import VspaModel.Backend.TranslationExecG

variable [Vspa.Backend.Outs]

namespace Vspa.Backend.Mir

open Vspa.Backend

/-- What an operand that is a constant or in a register reads. -/
def readR (al : Alloc) (s : St) : Operand → Word
  | .const v => v
  | .loc i => match al.home i with
    | .reg r => s.g r
    | _ => 0

/-- The operand is a constant or in a register. -/
def Operand.near (al : Alloc) : Operand → Prop
  | .const _ => True
  | .loc i => ∃ r, al.home i = .reg r

def nearB (al : Alloc) : Operand → Bool
  | .loc i => match al.home i with | .reg _ => true | _ => false
  | .const _ => true

def inDB (al : Alloc) (d : G) : Operand → Bool
  | .loc i => decide (al.home i = Home.reg d)
  | .const _ => false

/-- `d := v` where condition `c` holds, one op; `none` if the operand is not at hand. -/
def moveIf (al : Alloc) (c : Cond) (d : G) : Operand → Option (List Op)
  | .const v => some [.mvci c d v]
  | .loc i => match al.home i with
    | .reg r => some (if r = d then [] else [.mvc c d r])
    | _ => none

/-- `l := o1` where the test holds, `l := o2` where not. `T`: the test's ops, its compare op, its condition.
The op behind the compare still sees the old flags; it sets `d := o2`, unless that would lose `o1`. -/
def selectCode (al : Alloc) (T : List Op × Op × Cond) (l : Nat) (o1 o2 : Operand) : Option (List Op) :=
  match al.home l with
  | .reg d =>
    if (!nearB al o1 || !nearB al o2) = true then none
    else if inDB al d o1 = true then (moveIf al (condNot T.2.2) d o2).map fun m => (T.1 ++ [T.2.1]) ++ [Op.nop] ++ m
    else if inDB al d o2 = true then (moveIf al T.2.2 d o1).map fun m => (T.1 ++ [T.2.1]) ++ [Op.nop] ++ m
    else (moveIf al T.2.2 d o1).map fun m => (T.1 ++ [T.2.1]) ++ moveCode al d o2 ++ m
  | _ => none

omit [Vspa.Backend.Outs] in
theorem selectCode_no {al : Alloc} {T : List Op × Op × Cond} (hT : noPut (T.1 ++ [T.2.1]) = true) {l : Nat}
    {o1 o2 : Operand} {ops : List Op} (h : selectCode al T l o1 o2 = some ops) : noPut ops = true := by
  have hm : ∀ c d o m, moveIf al c d o = some m → noPut m = true := by
    intro c d o m hm
    cases o with
    | const v => cases hm; rfl
    | loc i =>
      simp only [moveIf] at hm
      split at hm
      · cases hm; split <;> rfl
      · cases hm
  have fin : ∀ (mid : List Op) c d o, noPut mid = true →
      ((moveIf al c d o).map fun m => (T.1 ++ [T.2.1]) ++ mid ++ m) = some ops → noPut ops = true := by
    intro mid c d o hmid h
    obtain ⟨m, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    exact noPut_append.mpr ⟨noPut_append.mpr ⟨hT, hmid⟩, hm _ _ _ _ h1⟩
  unfold selectCode at h
  split at h
  · split at h
    · cases h
    · split at h
      · exact fin _ _ _ _ rfl h
      · split at h
        · exact fin _ _ _ _ rfl h
        · exact fin _ _ _ _ (moveCode_no _ _ _) h
  · cases h

/-- The `cond`s that become a move: one local set on both sides, or on one. -/
def selectOf : List Stmt → List Stmt → Option (Nat × Operand × Operand)
  | [.assign l (.use o1)], [.assign l' (.use o2)] => if l = l' then some (l, o1, o2) else none
  | [.assign l (.use o1)], [] => some (l, o1, .loc l)
  | [], [.assign l (.use o2)] => some (l, .loc l, o2)
  | _, _ => none

omit [Vspa.Backend.Outs] in
theorem moveIf_ok {al : Alloc} {c : Cond} {d : G} {o : Operand} {m : List Op} (h : moveIf al c d o = some m)
    {W : G → Prop} (hW : W d) {s u : St} (S : SameBut W NoA s u) :
    SameBut W NoA s (runOps m u) ∧
      (runOps m u).g d = if c.on u.flags.1 u.flags.2 then readR al u o else u.g d := by
  have one : ∀ v, SameBut W NoA s (if c.on u.flags.1 u.flags.2 then { u with g := upd u.g d v } else u) ∧
      (if c.on u.flags.1 u.flags.2 then ({ u with g := upd u.g d v } : St) else u).g d =
        if c.on u.flags.1 u.flags.2 then v else u.g d := by
    intro v
    split
    · exact ⟨S.set hW v u.flags, by simp [upd]⟩
    · exact ⟨S, rfl⟩
  cases o with
  | const v =>
    cases h
    have : runOps [.mvci c d v] u = if c.on u.flags.1 u.flags.2 then { u with g := upd u.g d v } else u := by
      simp only [runOps, step, Backend.exec, age_quiet u S.quiet, St.write]; rfl
    rw [this]; exact one v
  | loc i =>
    simp only [moveIf] at h
    split at h
    · next r hr =>
      cases h
      simp only [readR, hr]
      split
      · next hrd => subst hrd; exact ⟨S, by split <;> rfl⟩
      · have : runOps [.mvc c d r] u = if c.on u.flags.1 u.flags.2 then { u with g := upd u.g d (u.g r) } else u := by
          simp only [runOps, step, Backend.exec, age_quiet u S.quiet, St.write]; rfl
        rw [this]; exact one _
    · cases h

omit [Vspa.Backend.Outs] in
/-- **`select`:** the target's register gets `o1` where the test holds, else `o2`. -/
theorem select_ok {al : Alloc} (hal : al.Good) {s : St} {T : List Op × Op × Cond} {tk : Bool} {X : Word} {Y : FlagY}
    (S : SameBut Scr NoA s (runOps T.1 s)) (hc : Compares (runOps T.1 s) T.2.1 X Y) (hh : T.2.2.on X Y = tk)
    {l : Nat} {o1 o2 : Operand} {ops : List Op} (h : selectCode al T l o1 o2 = some ops) :
    ∃ d, al.home l = .reg d ∧ o1.near al ∧ o2.near al ∧ SameBut (Form d) NoA s (runOps ops s) ∧
      (runOps ops s).g d = if tk then readR al s o1 else readR al s o2 := by
  unfold selectCode at h
  split at h
  case h_2 => cases h
  next d hd =>
  generalize T.1 = p at S hc h
  generalize T.2.1 = op at hc h
  generalize T.2.2 = c1 at hh h
  have S' : SameBut (Form d) NoA s (runOps p s) := S.mono (fun _ h => .inr h) (fun _ h => h)
  -- operands read the same behind the test
  have hrd : ∀ o f, readR al { runOps p s with flags := f } o = readR al s o := by
    intro o f
    cases o with
    | const v => rfl
    | loc i =>
      simp only [readR]
      cases hr : al.home i with
      | reg r => exact S.g r (by rintro (h | h); exact hal.s0 i (by rw [hr, h]); exact hal.s1 i (by rw [hr, h]))
      | _ => rfl
  have hdg : (runOps p s).g d = s.g d :=
    S.g d (by rintro (h | h); exact hal.s0 l (by rw [hd, h]); exact hal.s1 l (by rw [hd, h]))
  split at h
  · cases h
  next hnear =>
  have near : ∀ o : Operand, nearB al o = true → o.near al := by
    intro o ho
    cases o with
    | const v => trivial
    | loc i =>
      simp only [nearB] at ho
      cases hr : al.home i with
      | reg r => exact ⟨r, hr⟩
      | _ => rw [hr] at ho; cases ho
  rw [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_true', Bool.not_eq_false, Bool.not_eq_false] at hnear
  have n1 := near o1 hnear.1
  have n2 := near o2 hnear.2
  refine ⟨d, hd, n1, n2, ?_⟩
  have inD : ∀ o : Operand, inDB al d o = true → readR al s o = s.g d := by
    intro o ho
    cases o with
    | const v => cases ho
    | loc i => simp only [readR, of_decide_eq_true ho]
  split at h
  · next hi =>
    rw [Option.map_eq_some_iff] at h
    obtain ⟨m, hm, rfl⟩ := h
    rw [runOps_append, runOps_append, runOps_append]
    show SameBut _ _ s (runOps m (step (step (runOps p s) op) .nop)) ∧ (runOps m (step (step (runOps p s) op) .nop)).g d = _
    rw [hc.nop S.quiet]
    obtain ⟨r1, r2⟩ := moveIf_ok hm (W := Form d) (.inl rfl) (S'.flags (X, Y))
    refine ⟨r1, ?_⟩
    rw [r2, hrd, inD o1 hi, condNot_on, hh]
    cases tk
    · rfl
    · exact hdg
  · split at h
    · next hi =>
      rw [Option.map_eq_some_iff] at h
      obtain ⟨m, hm, rfl⟩ := h
      rw [runOps_append, runOps_append, runOps_append]
      show SameBut _ _ s (runOps m (step (step (runOps p s) op) .nop)) ∧ (runOps m (step (step (runOps p s) op) .nop)).g d = _
      rw [hc.nop S.quiet]
      obtain ⟨r1, r2⟩ := moveIf_ok hm (W := Form d) (.inl rfl) (S'.flags (X, Y))
      refine ⟨r1, ?_⟩
      rw [r2, hrd, inD o2 hi, hh]
      cases tk
      · exact hdg
      · rfl
    · next hi1 hi2 =>
      rw [Option.map_eq_some_iff] at h
      obtain ⟨m, hm, rfl⟩ := h
      rw [runOps_append, runOps_append, runOps_append]
      -- the move is one op, which sees the old flags
      have hmv : runOps (moveCode al d o2) (runOps [op] (runOps p s)) =
          { runOps p s with g := upd (runOps p s).g d (readR al s o2), flags := (X, Y) } := by
        cases o2 with
        | const v =>
          have hm : moveCode al d (.const v) = [.mvi d v] := by simp [moveCode, srcCode, srcReg]
          rw [hm]; exact hc.mvi S.quiet d v
        | loc i =>
          obtain ⟨r, hr⟩ := n2
          have hne : r ≠ d := fun h => hi2 (by simp [inDB, hr, h])
          have hg := hrd (.loc i) (runOps p s).flags
          simp only [readR, hr] at hg ⊢
          have hm : moveCode al d (.loc i) = [.mv d r] := by simp [moveCode, srcCode, srcReg, hr, hne]
          rw [hm, ← hg]; exact hc.mv S.quiet d r
      rw [hmv]
      obtain ⟨r1, r2⟩ := moveIf_ok hm (W := Form d) (.inl rfl) (S'.set (d := d) (.inl rfl) (readR al s o2) (X, Y))
      refine ⟨r1, ?_⟩
      rw [r2, hh]
      split
      · cases o1 with
        | const v => rfl
        | loc i =>
          obtain ⟨r, hr⟩ := n1
          have hne : r ≠ d := fun h => hi1 (by simp [inDB, hr, h])
          have hg := hrd (.loc i) (X, Y)
          simp only [readR, hr] at hg ⊢
          simp only [upd, if_neg hne]; exact hg
      · simp [upd]

omit [Vspa.Backend.Outs] in
/-- One side of a `cond` that `selectOf` takes: `l := o`, or nothing, which is `l := l`. -/
theorem side_ok {al : Alloc} (hal : al.Good) {e : Nat → Word} {s t : St} {n : Nat} (hf : Fits s.sp n)
    {ex : List LSet} {out : LSet} {l : Nat} {o : Operand} {d : G} (hd : al.home l = .reg d) (hln : l < n)
    (hout : ∀ i, out.has i = true → i < n) {w : List Stmt}
    (hw : w = [.assign l (.use o)] ∨ (w = [] ∧ o = .loc l)) (hck : al.okL ex out w = true)
    (hh : HoldsAt al (Stmt.liveL al.dead ex out w) e s) (hn : o.near al) (S : SameBut (Form d) NoA s t)
    (hg : t.g d = readR al s o) : HoldsAt al out (setL e l (o.val e)) t := by
  have S' : SameBut (Form d) OnlyTa s t := S.mono (fun _ h => h) (fun _ h => h.elim)
  rcases hw with rfl | ⟨rfl, rfl⟩
  · simp only [Stmt.liveL] at hh
    have hck : al.okS ex out (.assign l (.use o)) = true := by
      simp only [Alloc.okL, Stmt.liveL, Bool.and_true] at hck; exact hck
    have hl := (assign_live hal (by rw [hd]; simp) hck hh).2.1
    have hv : t.g d = o.val e := by
      rw [hg]
      cases o with
      | const v => rfl
      | loc i =>
        obtain ⟨r, hr⟩ := hn
        have := (hl.resolve_right (by rintro (⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩) <;> cases h)).2 i (by simp [Rvalue.uses, Operand.uses, LSet.has_one])
        simp only [InHome, hr] at this
        simp only [readR, hr, Operand.val]; exact this
    exact wrote_assign (Gd := fun _ => false) (m := s.mem) hal hf hln hout hck hh (v := o.val e) rfl (wrote_reg hd S')
      fun r hr => by rw [hd] at hr; cases hr; exact hv
  · have he : setL e l ((Operand.loc l).val e) = e := by
      funext i; simp only [setL, Operand.val]; split
      · next h => rw [h]
      · rfl
    rw [he, holdsAt_iff]
    intro i hi
    have hi' := holdsAt_iff.mp hh i hi
    by_cases hr : al.home i = .reg d
    · simp only [Held, hr] at hi' ⊢
      rw [hg]; simp only [readR, hd]; exact hi'
    · refine S.held hi' (fun r hr' h => ?_) fun _ _ h => h
      rcases h with h | h | h
      · exact hr (by rw [hr', h])
      · exact hal.s0 i (by rw [hr', h])
      · exact hal.s1 i (by rw [hr', h])

omit [Vspa.Backend.Outs] in
/-- **A `cond` as a conditional move.** Behind it the locals are as after the side MIR takes. -/
theorem condSelect_ok {al : Alloc} (hal : al.Good) {e : Nat → Word} {s : St} {n : Nat}
    (hf : Fits s.sp n) {T : List Op × Op × Cond} {tk : Bool} {X : Word} {Y : FlagY}
    (hS : SameBut Scr NoA s (runOps T.1 s)) (hc : Compares (runOps T.1 s) T.2.1 X Y) (hh : T.2.2.on X Y = tk)
    {ex : List LSet} {out : LSet} {a b : List Stmt} {l : Nat} {o1 o2 : Operand}
    (hs : selectOf a b = some (l, o1, o2)) {ops : List Op} (h : selectCode al T l o1 o2 = some ops)
    (hln : l < n) (hout : ∀ i, out.has i = true → i < n) (ha : al.okL ex out a = true)
    (hb : al.okL ex out b = true) (hha : HoldsAt al (Stmt.liveL al.dead ex out a) e s)
    (hhb : HoldsAt al (Stmt.liveL al.dead ex out b) e s) :
    let t := runOps ops s
    HoldsAt al out (setL e l (if tk then o1.val e else o2.val e)) t ∧
      ∃ d, al.home l = .reg d ∧ SameBut (Form d) NoA s t := by
  intro t
  obtain ⟨d, hd, n1, n2, S, hg⟩ := select_ok hal hS hc hh h
  have hsides : (a = [.assign l (.use o1)] ∨ (a = [] ∧ o1 = .loc l)) ∧
      (b = [.assign l (.use o2)] ∨ (b = [] ∧ o2 = .loc l)) := by
    unfold selectOf at hs
    split at hs
    · split at hs
      · next hll => subst hll; cases hs; exact ⟨.inl rfl, .inl rfl⟩
      · cases hs
    · cases hs; exact ⟨.inl rfl, .inr ⟨rfl, rfl⟩⟩
    · cases hs; exact ⟨.inr ⟨rfl, rfl⟩, .inl rfl⟩
    · cases hs
  refine ⟨?_, d, hd, S⟩
  split at hg
  · next hq1 => rw [if_pos hq1]; exact side_ok hal hf hd hln hout hsides.1 ha hha n1 S hg
  · next hq1 => rw [if_neg hq1]; exact side_ok hal hf hd hln hout hsides.2 hb hhb n2 S hg

omit [Vspa.Backend.Outs] in
/-- What MIR does with such a `cond`: the assignment `condSelect_ok` speaks of. -/
theorem selectOf_exec {Gd : Nat → Bool} {P : Program} {f top : Nat} {a b : List Stmt} {l : Nat} {o1 o2 : Operand}
    (hs : selectOf a b = some (l, o1, o2)) (tk : Bool) (e : Nat → Word) (m : Nat → Half) :
    execG Gd P (f + 2) top (if tk then a else b) e m =
      some (.done, setL e l (if tk then o1.val e else o2.val e), m) := by
  have hself : setL e l (e l) = e := by
    funext i; simp only [setL]; split
    · next h => rw [h]
    · rfl
  unfold selectOf at hs
  split at hs
  · split at hs
    · next h => subst h; cases hs; cases tk <;> simp [execG, Rvalue.evalG, Rvalue.eval]
    · cases hs
  · cases hs; cases tk <;> simp [execG, Rvalue.evalG, Rvalue.eval, Operand.val, hself]
  · cases hs; cases tk <;> simp [execG, Rvalue.evalG, Rvalue.eval, Operand.val, hself]
  · cases hs

omit [Vspa.Backend.Outs] in
theorem selectCode_straight {al : Alloc} {T : List Op × Op × Cond} (hT : ∀ o ∈ T.1 ++ [T.2.1], o.straight) {l : Nat}
    {o1 o2 : Operand} {ops : List Op} (h : selectCode al T l o1 o2 = some ops) : ∀ o ∈ ops, o.straight := by
  have hm : ∀ c d o m, moveIf al c d o = some m → ∀ x ∈ m, x.straight := by
    intro c d o m hm x hx
    cases o with
    | const v => cases hm; cases List.mem_singleton.mp hx; rfl
    | loc i =>
      simp only [moveIf] at hm
      split at hm
      · cases hm; split at hx
        · cases hx
        · cases List.mem_singleton.mp hx; rfl
      · cases hm
  have hv : ∀ d o, ∀ x ∈ moveCode al d o, x.straight := by
    intro d o x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (srcCode_in al _ _ x hx).1
    · split at hx
      · cases hx
      · cases List.mem_singleton.mp hx; rfl
  have fin : ∀ (mid : List Op) c d o, (∀ x ∈ mid, x.straight) →
      ((moveIf al c d o).map fun m => (T.1 ++ [T.2.1]) ++ mid ++ m) = some ops → ∀ x ∈ ops, x.straight := by
    intro mid c d o hmid h x hx
    rw [Option.map_eq_some_iff] at h
    obtain ⟨m, h1, rfl⟩ := h
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hT x hx
      · exact hmid x hx
    · exact hm _ _ _ _ h1 x hx
  have hn : ∀ x ∈ [Op.nop], x.straight := fun x hx => by cases List.mem_singleton.mp hx; rfl
  unfold selectCode at h
  split at h
  · split at h
    · cases h
    · split at h
      · exact fin _ _ _ _ hn h
      · split at h
        · exact fin _ _ _ _ hn h
        · exact fin _ _ _ _ (hv _ _) h
  · cases h

omit [Vspa.Backend.Outs] in
/-- Any fuel that gives a result gives that one. -/
theorem selectOf_exec' {Gd : Nat → Bool} {P : Program} {f top : Nat} {a b : List Stmt} {l : Nat} {o1 o2 : Operand}
    (hs : selectOf a b = some (l, o1, o2)) (tk : Bool) (e : Nat → Word) (m : Nat → Half) {y : Res × (Nat → Word) × (Nat → Half)}
    (h : execG Gd P f top (if tk then a else b) e m = some y) :
    y = (.done, setL e l (if tk then o1.val e else o2.val e), m) := by
  match f, h with
  | 0, h => simp [execG] at h
  | f + 2, h => rw [selectOf_exec hs] at h; exact (Option.some.inj h).symm
  | 1, h =>
    have hself : setL e l (e l) = e := by
      funext i; simp only [setL]; split
      · next h => rw [h]
      · rfl
    unfold selectOf at hs
    split at hs
    · split at hs
      · cases tk <;> simp [execG, Rvalue.evalG, Rvalue.eval] at h
      · cases hs
    · cases hs; cases tk
      · simp [execG] at h; subst h; simp [Operand.val, hself]
      · simp [execG, Rvalue.evalG, Rvalue.eval] at h
    · cases hs; cases tk
      · simp [execG, Rvalue.evalG, Rvalue.eval] at h
      · simp [execG] at h; subst h; simp [Operand.val, hself]
    · cases hs

/-! ## One op under the condition

`if t { x := y ^ k }` with everything in registers: `xor.ne x, y, k` behind the test (docs/BACKEND.md). -/

/-- The op with a condition. -/
def condOp : Binary → Option COp
  | .add => some .add
  | .subtract => some .sub
  | .and => some .and
  | .or => some .or
  | .xor => some .xor
  | _ => none

/-- The `cond`s with one operation on one side: the side, the local, the operation. -/
def opOf : List Stmt → List Stmt → Option (Bool × Nat × Binary × Operand × Operand)
  | [.assign l (.binary op x y)], [] => if (condOp op).isSome then some (true, l, op, x, y) else none
  | [], [.assign l (.binary op x y)] => if (condOp op).isSome then some (false, l, op, x, y) else none
  | _, _ => none

/-- The op for it, if target and operands are in registers. -/
def opIf (al : Alloc) (c : Cond) (l : Nat) (op : Binary) (x y : Operand) : Option Op :=
  match al.home l, condOp op, x with
  | .reg d, some o, .loc i => match al.home i, y with
    | .reg r, .const v => some (.aluci c o d r v)
    | .reg r, .loc j => match al.home j with
      | .reg q => some (.aluc c o d r q)
      | _ => none
    | _, _ => none
  | _, _, _ => none

def opCode (al : Alloc) (T : List Op × Op × Cond) (z : Bool × Nat × Binary × Operand × Operand) : Option (List Op) :=
  (opIf al (if z.1 then T.2.2 else condNot T.2.2) z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2).map fun q => (T.1 ++ [T.2.1]) ++ [Op.nop, q]

omit [Vspa.Backend.Outs] in
theorem opIf_op {al : Alloc} {c : Cond} {l : Nat} {op : Binary} {x y : Operand} {q : Op} (h : opIf al c l op x y = some q) :
    q.straight ∧ noPut [q] = true := by
  unfold opIf at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · split at h
      · cases h; exact ⟨rfl, rfl⟩
      · cases h
    · cases h
  · cases h

omit [Vspa.Backend.Outs] in
theorem opCode_no {al : Alloc} {T : List Op × Op × Cond} (hT : noPut (T.1 ++ [T.2.1]) = true) {z} {ops : List Op}
    (h : opCode al T z = some ops) : noPut ops = true := by
  obtain ⟨q, h1, rfl⟩ := Option.map_eq_some_iff.mp h
  exact noPut_append.mpr ⟨hT, (noPut_append (xs := [Op.nop]) (ys := [q])).mpr ⟨rfl, (opIf_op h1).2⟩⟩

omit [Vspa.Backend.Outs] in
theorem opCode_straight {al : Alloc} {T : List Op × Op × Cond} (hT : ∀ o ∈ T.1 ++ [T.2.1], o.straight) {z} {ops : List Op}
    (h : opCode al T z = some ops) : ∀ o ∈ ops, o.straight := by
  obtain ⟨q, h1, rfl⟩ := Option.map_eq_some_iff.mp h
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hT x hx
  · rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · cases List.mem_singleton.mp hx; exact (opIf_op h1).1

omit [Vspa.Backend.Outs] in
theorem condOp_eval {op : Binary} {o : COp} (h : condOp op = some o) (X Y : Word) :
    o.alu.eval X Y = apply op X Y ∧ canApplyB op Y = true := by
  cases op <;> cases h <;> exact ⟨rfl, rfl⟩

omit [Vspa.Backend.Outs] in
theorem canApply_op {op : Binary} {o : COp} (h : condOp op = some o) {v : Word} : canApplyB op v = true := (condOp_eval h 0#32 v).2

omit [Vspa.Backend.Outs] in
/-- The op with its condition does what the assignment does, or nothing. -/
theorem opIf_ok {al : Alloc} (hal : al.Good) {c : Cond} {l : Nat} {op : Binary} {x y : Operand} {q : Op} (h : opIf al c l op x y = some q)
    {s u : St} (S : SameBut Scr NoA s u) :
    ∃ d, al.home l = .reg d ∧ SameBut (Form d) NoA s (step u q) ∧
      (c.on u.flags.1 u.flags.2 = false → (step u q).g d = s.g d) ∧
      ∀ e : Nat → Word, c.on u.flags.1 u.flags.2 = true → (∀ i, (Rvalue.binary op x y).uses.has i = true → InHome al e s i) →
        (step u q).g d = apply op (x.val e) (y.val e) := by
  have keep : ∀ i r, al.home i = .reg r → u.g r = s.g r := fun i r hr =>
    S.g r (by rintro (h | h); exact hal.s0 i (by rw [hr, h]); exact hal.s1 i (by rw [hr, h]))
  have rd : ∀ (e : Nat → Word) i r, al.home i = .reg r → InHome al e s i → u.g r = e i := fun e i r hr hi => by
    rw [keep i r hr]; simpa only [InHome, hr] using hi
  have one : ∀ (d : G) (v : Word), al.home l = .reg d →
      SameBut (Form d) NoA s (if c.on u.flags.1 u.flags.2 then { u with g := upd u.g d v } else u) := fun d v hd => by
    have S' : SameBut (Form d) NoA s u := S.mono (fun _ h => .inr h) (fun _ h => h)
    split
    · exact S'.set (.inl rfl) v u.flags
    · exact S'
  unfold opIf at h
  split at h
  next d o i hd ho =>
    refine ⟨d, hd, ?_⟩
    split at h
    · next r v hr =>
      cases h
      have e1 : step u (.aluci c o d r v) = if c.on u.flags.1 u.flags.2 then { u with g := upd u.g d (o.alu.eval (u.g r) v) } else u := by
        simp only [step, Backend.exec, age_quiet u S.quiet, St.write]; rfl
      rw [e1]
      refine ⟨one _ _ hd, fun hc => by simp [hc, keep l d hd], fun e hc hi => ?_⟩
      simp only [hc, if_true, upd]
      rw [(condOp_eval ho _ _).1, rd e i r hr (hi i (by simp [Rvalue.uses, Operand.uses, LSet.has_or, LSet.has_one]))]; rfl
    · next r j hr =>
      split at h
      · next q' hq =>
        cases h
        have e1 : step u (.aluc c o d r q') = if c.on u.flags.1 u.flags.2 then { u with g := upd u.g d (o.alu.eval (u.g r) (u.g q')) } else u := by
          simp only [step, Backend.exec, age_quiet u S.quiet, St.write]; rfl
        rw [e1]
        refine ⟨one _ _ hd, fun hc => by simp [hc, keep l d hd], fun e hc hi => ?_⟩
        simp only [hc, if_true, upd]
        rw [(condOp_eval ho _ _).1, rd e i r hr (hi i (by simp [Rvalue.uses, Operand.uses, LSet.has_or, LSet.has_one])),
          rd e j q' hq (hi j (by simp [Rvalue.uses, Operand.uses, LSet.has_or, LSet.has_one]))]; rfl
      · cases h
    · cases h
  · cases h

omit [Vspa.Backend.Outs] in
/-- What stands on the side that has the operation. -/
theorem opOf_sides {a b : List Stmt} {z : Bool} {l : Nat} {op : Binary} {x y : Operand} (h : opOf a b = some (z, l, op, x, y)) :
    (condOp op).isSome = true ∧ (if z then a else b) = [.assign l (.binary op x y)] ∧ (if z then b else a) = [] := by
  unfold opOf at h
  split at h
  · split at h
    · next hc => cases h; exact ⟨hc, rfl, rfl⟩
    · cases h
  · split at h
    · next hc => cases h; exact ⟨hc, rfl, rfl⟩
    · cases h
  · cases h

omit [Vspa.Backend.Outs] in
/-- Any fuel that gives a result gives that one. -/
theorem opOf_exec {Gd : Nat → Bool} {P : Program} {f top : Nat} {a b : List Stmt} {z : Bool} {l : Nat} {op : Binary} {x y : Operand}
    (hs : opOf a b = some (z, l, op, x, y)) (tk : Bool) (e : Nat → Word) (m : Nat → Half) {w : Res × (Nat → Word) × (Nat → Half)}
    (h : execG Gd P f top (if tk then a else b) e m = some w) :
    w = (.done, setL e l (if tk = z then apply op (x.val e) (y.val e) else e l), m) := by
  have hself : setL e l (e l) = e := by
    funext i; simp only [setL]; split
    · next h => rw [h]
    · rfl
  obtain ⟨hc, h1, h2⟩ := opOf_sides hs
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hc
  have hv : (Rvalue.binary op x y).evalG Gd e m top = some (apply op (x.val e) (y.val e)) := by
    simp [Rvalue.evalG, Rvalue.eval, (condOp_eval ho 0#32 (y.val e)).2]
  by_cases hz : tk = z
  · subst hz
    rw [h1] at h; rw [if_pos rfl]
    match f, h with
    | 0, h => simp [execG] at h
    | 1, h => simp [execG, hv] at h
    | f + 2, h => simp [execG, hv] at h; exact h.symm
  · rw [show (if tk then a else b) = [] by rw [← h2]; cases tk <;> cases z <;> simp_all] at h
    rw [if_neg hz, hself]
    match f, h with
    | 0, h => simp [execG] at h
    | f + 1, h => simp [execG] at h; exact h.symm

omit [Vspa.Backend.Outs] in
/-- **A `cond` as one op with a condition.** Behind it the locals are as after the side MIR takes. -/
theorem condOp_ok {al : Alloc} (hal : al.Good) {e : Nat → Word} {s : St} {n : Nat}
    (hf : Fits s.sp n) {T : List Op × Op × Cond} {tk : Bool} {X : Word} {Y : FlagY}
    (hS : SameBut Scr NoA s (runOps T.1 s)) (hc : Compares (runOps T.1 s) T.2.1 X Y) (hh : T.2.2.on X Y = tk)
    {ex : List LSet} {out : LSet} {a b : List Stmt} {z : Bool} {l : Nat} {op : Binary} {x y : Operand}
    (hs : opOf a b = some (z, l, op, x, y)) {ops : List Op} (h : opCode al T (z, l, op, x, y) = some ops)
    (hln : l < n) (hout : ∀ i, out.has i = true → i < n) (ha : al.okL ex out a = true)
    (hb : al.okL ex out b = true) (hha : HoldsAt al (Stmt.liveL al.dead ex out a) e s)
    (hhb : HoldsAt al (Stmt.liveL al.dead ex out b) e s) :
    let t := runOps ops s
    HoldsAt al out (setL e l (if tk = z then apply op (x.val e) (y.val e) else e l)) t ∧
      ∃ d, al.home l = .reg d ∧ SameBut (Form d) NoA s t := by
  intro t
  obtain ⟨hco, h1, h2⟩ := opOf_sides hs
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hco
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  have ht : t = step { runOps T.1 s with flags := (X, Y) } q := by
    show runOps _ s = _
    rw [runOps_append, runOps_append]
    show step (step (step (runOps T.1 s) T.2.1) .nop) q = _
    rw [hc.nop hS.quiet]
  have hu : SameBut Scr NoA s { runOps T.1 s with flags := (X, Y) } := hS.flags (X, Y)
  obtain ⟨d, hd, S, hno, hyes⟩ := opIf_ok hal hq hu
  rw [← ht] at S hno hyes
  have hcc : (if z then T.2.2 else condNot T.2.2).on X Y = decide (tk = z) := by
    cases z
    · simp only [Bool.false_eq_true, if_false, condNot_on, hh]; cases tk <;> rfl
    · simp only [if_true, hh]; cases tk <;> rfl
  refine ⟨?_, d, hd, S⟩
  by_cases hz : tk = z
  · rw [if_pos hz]
    have hw : al.okL ex out [.assign l (.binary op x y)] = true ∧
        HoldsAt al (Stmt.liveL al.dead ex out [.assign l (.binary op x y)]) e s := by
      rw [← h1]; cases z <;> simp_all
    obtain ⟨hck, hh'⟩ := hw
    simp only [Stmt.liveL] at hh'
    have hck : al.okS ex out (.assign l (.binary op x y)) = true := by
      simp only [Alloc.okL, Stmt.liveL, Bool.and_true] at hck; exact hck
    have hl := (assign_live hal (by rw [hd]; simp) hck hh').2.1
    have hv : t.g d = apply op (x.val e) (y.val e) :=
      hyes e (by rw [hcc, decide_eq_true hz]) (hl.resolve_right (by rintro (⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩) <;> cases h)).2
    exact wrote_assign (Gd := fun _ => false) (m := s.mem) hal hf hln hout hck hh'
      (by simp [Rvalue.evalG, Rvalue.eval, (condOp_eval ho 0#32 (y.val e)).2])
      (wrote_reg hd (S.mono (fun _ h => h) (fun _ h => h.elim))) fun r hr => by rw [hd] at hr; cases hr; exact hv
  · rw [if_neg hz]
    have hw : HoldsAt al (Stmt.liveL al.dead ex out []) e s := by
      rw [← h2]; cases z <;> cases tk <;> simp_all
    exact side_ok hal hf hd hln hout (o := .loc l) (.inr ⟨rfl, rfl⟩) rfl hw ⟨d, hd⟩ S (by
      simp only [readR, hd]; exact hno (by rw [hcc, decide_eq_false hz]))

/-! ## One op under the condition, behind one that both sides have

`if t { x := x >> 1; x := x ^ k } else { x := x >> 1 }`: the shift stands between the test and `xor.ne`, where a `nop` would be. -/

/-- The op for the assignment that both sides start with. -/
def headAlu : Binary → Word → Option Alu
  | .add, _ => some .add
  | .subtract, _ => some .sub
  | .and, _ => some .and
  | .xor, _ => some .xor
  | .shiftLeft, v => if v.toNat < 32 then some .sl else none
  | .shiftRight, v => if v.toNat < 32 then some .sr else none
  | _, _ => none

omit [Vspa.Backend.Outs] in
theorem headAlu_ok {op : Binary} {v : Word} {o : Alu} (h : headAlu op v = some o) (X : Word) :
    o.latency = 0 ∧ o.eval X v = apply op X v ∧ canApplyB op v = true := by
  cases op <;> simp only [headAlu, reduceCtorEq] at h
  case shiftLeft | shiftRight =>
    split at h
    · cases h; exact ⟨rfl, by first | rfl | simp [Alu.eval, apply], rfl⟩
    · cases h
  all_goals (cases h; exact ⟨rfl, rfl, rfl⟩)

/-- One side is `l := i op1 v`, the other one the same and `l := l op y` behind it. -/
def longOf : List Stmt → List Stmt → Option (Nat × Binary × Nat × Word × Binary × Operand)
  | [.assign l (.binary op1 (.loc i) (.const v)), .assign l1 (.binary op (.loc l2) y)], [.assign l3 (.binary op2 (.loc j) (.const w))] =>
    if l1 = l ∧ l2 = l ∧ l3 = l ∧ op2 = op1 ∧ j = i ∧ w = v ∧ (headAlu op1 v).isSome ∧ (condOp op).isSome then some (l, op1, i, v, op, y) else none
  | _, _ => none

omit [Vspa.Backend.Outs] in
theorem longOf_sides {a b : List Stmt} {l : Nat} {op1 : Binary} {i : Nat} {v : Word} {op : Binary} {y : Operand}
    (h : longOf a b = some (l, op1, i, v, op, y)) : (headAlu op1 v).isSome = true ∧ (condOp op).isSome = true ∧
      a = [.assign l (.binary op1 (.loc i) (.const v)), .assign l (.binary op (.loc l) y)] ∧ b = [.assign l (.binary op1 (.loc i) (.const v))] := by
  unfold longOf at h
  split at h
  · split at h
    · next hc => obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, h1, h2⟩ := hc; cases h; exact ⟨h1, h2, rfl, rfl⟩
    · cases h
  · cases h

/-- The same with the long side first (`true`) or second. -/
def twoStep (a b : List Stmt) : Option (Bool × Nat × Binary × Nat × Word × Binary × Operand) :=
  match longOf a b with
  | some w => some (true, w)
  | none => (longOf b a).map fun w => (false, w)

omit [Vspa.Backend.Outs] in
theorem twoStep_sides {a b : List Stmt} {z : Bool} {l : Nat} {op1 : Binary} {i : Nat} {v : Word} {op : Binary} {y : Operand}
    (h : twoStep a b = some (z, l, op1, i, v, op, y)) : (headAlu op1 v).isSome = true ∧ (condOp op).isSome = true ∧
      (if z then a else b) = [.assign l (.binary op1 (.loc i) (.const v)), .assign l (.binary op (.loc l) y)] ∧
      (if z then b else a) = [.assign l (.binary op1 (.loc i) (.const v))] := by
  unfold twoStep at h
  split at h
  · next w hw => cases h; exact longOf_sides hw
  · obtain ⟨w, hw, h⟩ := Option.map_eq_some_iff.mp h
    cases h; exact longOf_sides hw

def stepCode (al : Alloc) (T : List Op × Op × Cond) : Bool × Nat × Binary × Nat × Word × Binary × Operand → Option (List Op)
  | (z, l, op1, i, v, op, y) => match al.home l, al.home i, headAlu op1 v with
    | .reg d, .reg r, some o => (opIf al (if z then T.2.2 else condNot T.2.2) l op (.loc l) y).map fun q => (T.1 ++ [T.2.1]) ++ [Op.alui o d r v, q]
    | _, _, _ => none

omit [Vspa.Backend.Outs] in
theorem stepCode_eq {al : Alloc} {T : List Op × Op × Cond} {z : Bool} {l : Nat} {op1 : Binary} {i : Nat} {v : Word} {op : Binary} {y : Operand}
    {ops : List Op} (h : stepCode al T (z, l, op1, i, v, op, y) = some ops) : ∃ d r o q, al.home l = .reg d ∧ al.home i = .reg r ∧
      headAlu op1 v = some o ∧ opIf al (if z then T.2.2 else condNot T.2.2) l op (.loc l) y = some q ∧
      ops = (T.1 ++ [T.2.1]) ++ [Op.alui o d r v, q] := by
  unfold stepCode at h
  dsimp only at h
  split at h
  · next d r o h1 h2 h3 =>
    obtain ⟨q, h4, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨d, r, o, q, h1, h2, h3, h4, rfl⟩
  · cases h

omit [Vspa.Backend.Outs] in
theorem stepCode_no {al : Alloc} {T : List Op × Op × Cond} (hT : noPut (T.1 ++ [T.2.1]) = true) {z} {ops : List Op}
    (h : stepCode al T z = some ops) : noPut ops = true := by
  obtain ⟨z, l, op1, i, v, op, y⟩ := z
  obtain ⟨d, r, o, q, -, -, -, h1, rfl⟩ := stepCode_eq h
  exact noPut_append.mpr ⟨hT, (noPut_append (xs := [Op.alui o d r v]) (ys := [q])).mpr ⟨rfl, (opIf_op h1).2⟩⟩

omit [Vspa.Backend.Outs] in
theorem stepCode_straight {al : Alloc} {T : List Op × Op × Cond} (hT : ∀ o ∈ T.1 ++ [T.2.1], o.straight) {z} {ops : List Op}
    (h : stepCode al T z = some ops) : ∀ o ∈ ops, o.straight := by
  obtain ⟨z, l, op1, i, v, op, y⟩ := z
  obtain ⟨d, r, o, q, -, -, -, h1, rfl⟩ := stepCode_eq h
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hT x hx
  · rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · cases List.mem_singleton.mp hx; exact (opIf_op h1).1

omit [Vspa.Backend.Outs] in
theorem twoStep_exec {Gd : Nat → Bool} {P : Program} {f top : Nat} {a b : List Stmt} {z : Bool} {l : Nat} {op1 : Binary} {i : Nat} {v : Word}
    {op : Binary} {y : Operand} (hs : twoStep a b = some (z, l, op1, i, v, op, y)) (tk : Bool) (e : Nat → Word) (m : Nat → Half)
    {w : Res × (Nat → Word) × (Nat → Half)} (h : execG Gd P f top (if tk then a else b) e m = some w) :
    w = (.done, setL e l (if tk = z then apply op (apply op1 (e i) v) (y.val (setL e l (apply op1 (e i) v))) else apply op1 (e i) v), m) := by
  obtain ⟨hh, hc, h1, h2⟩ := twoStep_sides hs
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hc
  obtain ⟨o1, ho1⟩ := Option.isSome_iff_exists.mp hh
  have hv1 : (Rvalue.binary op1 (.loc i) (.const v)).evalG Gd e m top = some (apply op1 (e i) v) := by
    simp [Rvalue.evalG, Rvalue.eval, Operand.val, (headAlu_ok ho1 0#32).2.2]
  have hv : ∀ e', (Rvalue.binary op (.loc l) y).evalG Gd e' m top = some (apply op (e' l) (y.val e')) := fun e' => by
    show (if canApplyB op (y.val e') = true then _ else none) = _
    rw [if_pos (canApply_op ho)]; rfl
  have hl : ∀ W, setL e l W l = W := fun W => if_pos rfl
  have two : ∀ W W', setL (setL e l W) l W' = setL e l W' := fun W W' => by funext j; simp only [setL]; split <;> rfl
  by_cases hz : tk = z
  · subst hz
    rw [h1] at h; rw [if_pos rfl]
    match f, h with
    | 0, h => simp [execG] at h
    | 1, h => simp [execG, hv1] at h
    | 2, h => simp [execG, hv1, hv] at h
    | f + 3, h => simp only [execG, hv1, hv, hl, two] at h; exact (Option.some.inj h).symm
  · rw [show (if tk then a else b) = [.assign l (.binary op1 (.loc i) (.const v))] by rw [← h2]; cases tk <;> cases z <;> simp_all] at h
    rw [if_neg hz]
    match f, h with
    | 0, h => simp [execG] at h
    | 1, h => simp [execG, hv1] at h
    | f + 2, h => simp only [execG, hv1] at h; exact (Option.some.inj h).symm

omit [Vspa.Backend.Outs] in
/-- **One op under a condition behind one that both sides have.** Behind them the locals are as after the side MIR takes. -/
theorem stepOp_ok {al : Alloc} (hal : al.Good) {e : Nat → Word} {s : St} {n : Nat}
    (hf : Fits s.sp n) {T : List Op × Op × Cond} {tk : Bool} {X : Word} {Y : FlagY}
    (hS : SameBut Scr NoA s (runOps T.1 s)) (hc : Compares (runOps T.1 s) T.2.1 X Y) (hh : T.2.2.on X Y = tk)
    {ex : List LSet} {out : LSet} {a b : List Stmt} {z : Bool} {l : Nat} {op1 : Binary} {i : Nat} {v : Word} {op : Binary} {y : Operand}
    (hs : twoStep a b = some (z, l, op1, i, v, op, y)) {ops : List Op} (h : stepCode al T (z, l, op1, i, v, op, y) = some ops)
    (hln : l < n) (hyn : ∀ j, y.uses.has j = true → j < n) (hout : ∀ i, out.has i = true → i < n) (ha : al.okL ex out a = true)
    (hb : al.okL ex out b = true) (hha : HoldsAt al (Stmt.liveL al.dead ex out a) e s)
    (hhb : HoldsAt al (Stmt.liveL al.dead ex out b) e s) :
    let t := runOps ops s
    HoldsAt al out (setL e l (if tk = z then apply op (apply op1 (e i) v) (y.val (setL e l (apply op1 (e i) v))) else apply op1 (e i) v)) t ∧
      ∃ d, al.home l = .reg d ∧ SameBut (Form d) NoA s t := by
  intro t
  obtain ⟨hhd, hco, h1, h2⟩ := twoStep_sides hs
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hco
  obtain ⟨d, r, o1, q, hd, hr, ho1, hq, rfl⟩ := stepCode_eq h
  obtain ⟨hlat, hev, hcan⟩ := headAlu_ok ho1 (e i)
  have hdead : al.home l ≠ .dead := by rw [hd]; simp
  -- behind the first op
  let u : St := { runOps T.1 s with g := upd (runOps T.1 s).g d (o1.eval ((runOps T.1 s).g r) v), flags := (X, Y) }
  have ht : t = step u q := by
    show runOps _ s = _
    rw [runOps_append, runOps_append]
    show step (step (step (runOps T.1 s) T.2.1) (.alui o1 d r v)) q = _
    rw [hc.alui hS.quiet o1 hlat]
  have hS' : SameBut (Form d) NoA s (runOps T.1 s) := hS.mono (fun _ h => .inr h) (fun _ h => h)
  have Su : SameBut (Form d) NoA s u := hS'.set (.inl rfl) _ (X, Y)
  have W1 : Wrote al l (apply op1 (e i) v) s u := wrote_reg hd (Su.mono (fun _ h => h) (fun _ h => h.elim))
  -- the first assignment, with any liveness behind it
  have first : ∀ (o' : LSet), (∀ j, o'.has j = true → j < n) → al.okS ex o' (.assign l (.binary op1 (.loc i) (.const v))) = true →
      HoldsAt al (Stmt.live al.dead ex o' (.assign l (.binary op1 (.loc i) (.const v)))) e s → HoldsAt al o' (setL e l (apply op1 (e i) v)) u := fun o' hn hck hh' => by
    have hl := (assign_live hal hdead hck hh').2.1
    have hi : (runOps T.1 s).g r = e i := by
      have := (hl.resolve_right (by rintro (⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩) <;> cases h)).2 i (by simp [Rvalue.uses, Operand.uses, LSet.has_or, LSet.has_one])
      simp only [InHome, hr] at this
      rw [hS.g r (by rintro (h | h); exact hal.s0 i (by rw [hr, h]); exact hal.s1 i (by rw [hr, h]))]; exact this
    exact wrote_assign (Gd := fun _ => false) (m := s.mem) hal hf hln hn hck hh' (by simp [Rvalue.evalG, Rvalue.eval, Operand.val, hcan]) W1
      fun x hx => by
        rw [hd] at hx; cases hx
        show upd _ d _ d = _
        rw [upd, if_pos rfl, hi, hev]
  have Suu : SameBut Scr NoA u u := .refl _ _ Su.quiet
  obtain ⟨d', hd', S, hno, hyes⟩ := opIf_ok hal hq Suu
  obtain rfl : d' = d := by rw [hd] at hd'; cases hd'; rfl
  rw [← ht] at S hno hyes
  have hcc : (if z then T.2.2 else condNot T.2.2).on X Y = decide (tk = z) := by
    cases z
    · simp only [Bool.false_eq_true, if_false, condNot_on, hh]; cases tk <;> rfl
    · simp only [if_true, hh]; cases tk <;> rfl
  refine ⟨?_, d', hd, Su.trans S⟩
  have hfu : Fits u.sp n := by rw [show u.sp = s.sp from Su.sp]; exact hf
  by_cases hz : tk = z
  · rw [if_pos hz]
    have hw : al.okL ex out [.assign l (.binary op1 (.loc i) (.const v)), .assign l (.binary op (.loc l) y)] = true ∧
        HoldsAt al (Stmt.liveL al.dead ex out [.assign l (.binary op1 (.loc i) (.const v)), .assign l (.binary op (.loc l) y)]) e s := by
      rw [← h1]; cases z <;> simp_all
    obtain ⟨hck, hh'⟩ := hw
    simp only [Alloc.okL, Alloc.postHd, Option.isSome_none, Bool.false_eq_true, if_false, Bool.and_true, Bool.and_eq_true] at hck
    obtain ⟨k1, k2⟩ := hck
    rw [Stmt.liveL] at hh'
    have g1 := first _ (fun j hj => by
      simp only [Stmt.liveL, Stmt.live] at hj
      split at hj
      · exact hout j hj
      · simp only [LSet.has_or, LSet.has_del, Rvalue.uses, Operand.uses, LSet.has_one, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hj
        rcases hj with hj | hj | hj
        · exact hout j hj.1
        · exact hj ▸ hln
        · exact hyn j hj) k1 hh'
    simp only [Stmt.liveL] at g1
    have hl2 := (assign_live hal hdead k2 g1).2.1
    have hv : t.g d' = apply op (apply op1 (e i) v) (y.val (setL e l (apply op1 (e i) v))) := by
      have := hyes (setL e l (apply op1 (e i) v)) (by show Cond.on _ X Y = true; rw [hcc, decide_eq_true hz])
        (hl2.resolve_right (by rintro (⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩) <;> cases h)).2
      rw [this]; simp only [Operand.val, setL, if_true]
    have := wrote_assign (Gd := fun _ => false) (m := u.mem) (v := apply op (apply op1 (e i) v) (y.val (setL e l (apply op1 (e i) v)))) hal hfu hln hout k2 g1
      (by
        show (if canApplyB op _ = true then some (apply op (setL e l _ l) _) else none) = _
        rw [if_pos (canApply_op ho), show ∀ W, setL e l W l = W from fun W => if_pos rfl])
      (wrote_reg hd (S.mono (fun _ h => h) (fun _ h => h.elim))) fun r hr => by rw [hd] at hr; cases hr; exact hv
    rwa [show ∀ W W', setL (setL e l W) l W' = setL e l W' from fun W W' => by funext j; simp only [setL]; split <;> rfl] at this
  · rw [if_neg hz]
    have hw : al.okL ex out [.assign l (.binary op1 (.loc i) (.const v))] = true ∧
        HoldsAt al (Stmt.liveL al.dead ex out [.assign l (.binary op1 (.loc i) (.const v))]) e s := by
      rw [← h2]; cases z <;> cases tk <;> simp_all
    obtain ⟨hck, hh'⟩ := hw
    simp only [Alloc.okL, Stmt.liveL, Bool.and_true] at hck hh'
    have g1 := first out hout hck hh'
    have := side_ok hal hfu hd hln hout (o := .loc l) (w := []) (ex := ex) (.inr ⟨rfl, rfl⟩) rfl (by simpa only [Stmt.liveL] using g1) ⟨d', hd⟩ S (by
      simp only [readR, hd]; exact hno (by show Cond.on _ X Y = false; rw [hcc, decide_eq_false hz]))
    rwa [show setL (setL e l (apply op1 (e i) v)) l ((Operand.loc l).val (setL e l (apply op1 (e i) v))) = setL e l (apply op1 (e i) v) from by
      funext j; simp only [setL, Operand.val]; split <;> rfl] at this

/-- The code of a `cond` as moves or as one op, if it has that shape and its operands are at hand. -/
def moveOf (al : Alloc) (T : List Op × Op × Cond) (a b : List Stmt) : Option (List Op) :=
  match selectOf a b, opOf a b with
  | some (l, o1, o2), _ => selectCode al T l o1 o2
  | none, some z => opCode al T z
  | none, none => (twoStep a b).bind (stepCode al T)

/-- The `cond`s that `moveOf` may take. -/
def oneSet (a b : List Stmt) : Bool := (selectOf a b).isSome || (opOf a b).isSome || (twoStep a b).isSome


/-- The test of a word. -/
def wordTest (al : Alloc) (o : Operand) : List Op × Op × Cond := (srcCode al scr0 o, .cmpi (srcReg al scr0 o) 0#32, .ne)

/-- `moveOf` behind a comparison that stays in the flags. -/
def pairMove (al : Alloc) (imm : Binary → Word → Bool) (rv : Rvalue) (a b : List Stmt) : Option (List Op) :=
  match rv with
  | .binary op x y => match testBit op y with
    | some n => moveOf al (bitCode al x n) a b
    | none => match condPair op with
      | some (c, c') => moveOf al (cmpCode al imm op c c' x y) a b
      | none => none
  | _ => none

end Vspa.Backend.Mir
