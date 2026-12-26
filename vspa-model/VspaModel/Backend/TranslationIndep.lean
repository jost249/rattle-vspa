/-
The premise `Indep` of a callee (docs/TRANSLATION.md), discharged by a decidable check.

`Mir.exec` starts a callee's locals above its parameters at 0, while the compiled callee finds
whatever its frame holds. The two agree if the body reads no local before it writes it, on every
path. `defAssigned g` checks that: a definite-assignment analysis over the statement tree, which
tracks the locals written so far separately for normal completion and for each depth of `exit`.
`indep_of_defAssigned` proves once that it implies `Indep`; an instance closes it by `decide`.

The analysis (`daL`, `daS`) maps the set `S` of locals written on entry to a `DOut`: the set
written when the list completes (`done`) and when it leaves by `exit d` (`exit d`), `none` where
that cannot happen. A read outside `S` fails the check, except a plain copy (`l := i`), after
which `l` counts as unwritten too: the MIR copies the unit result of a kernel call that way. A call needs only its arguments: the
callee gets the same argument values in both runs, so its run is the same.
-/
import VspaModel.Backend.TranslationStmts

namespace Vspa.Backend.Mir

open Vspa.Backend

/-! ## The check -/

/-- Locals written on every path to a point; `none`: the point is not reached. -/
abbrev DA := Option (List Nat)

def DA.meet : DA → DA → DA
  | none, b => b
  | some a, none => some a
  | some a, some b => some (a.filter (fun i => b.contains i))

structure DOut where
  done : DA
  exit : Nat → DA

def Operand.okS (S : List Nat) : Operand → Bool
  | .loc i => S.contains i
  | .const _ => true

def Rvalue.okS (S : List Nat) : Rvalue → Bool
  | .use o => o.okS S
  | .unary _ o => o.okS S
  | .binary _ a b | .elem a b | .elemH _ a b => a.okS S && b.okS S
  | .load _ p => p.okS S
  | .addrOf _ => true

/-- `S` is part of every set of `x`. -/
def covers (S : List Nat) : DA → Bool
  | none => true
  | some T => S.all (fun i => T.contains i)

mutual
def daL (S : List Nat) : List Stmt → Option DOut
  | [] => some ⟨some S, fun _ => none⟩
  | s :: rest =>
    match daS S s with
    | none => none
    | some os =>
      match os.done with
      | none => some os
      | some S1 =>
        match daL S1 rest with
        | none => none
        | some o2 => some ⟨o2.done, fun d => (os.exit d).meet (o2.exit d)⟩
def daS (S : List Nat) : Stmt → Option DOut
  | .assign l rv =>
    if rv.okS S then some ⟨some (l :: S), fun _ => none⟩
    else match rv with
      | .use _ => some ⟨some (S.filter (· != l)), fun _ => none⟩
      | _ => none
  | .store _ p v => if p.okS S && v.okS S then some ⟨some S, fun _ => none⟩ else none
  | .call l (.fn _) args =>
    if args.all (·.okS S) then some ⟨some (l :: S), fun _ => none⟩ else none
  | .call l (.foreign g) args =>
    if args.all (·.okS S) then some ⟨some (if g.result then l :: S else S), fun _ => none⟩
    else none
  | .cond o a b =>
    if o.okS S then
      match daL S a, daL S b with
      | some oa, some ob =>
        some ⟨oa.done.meet ob.done, fun d => (oa.exit d).meet (ob.exit d)⟩
      | _, _ => none
    else none
  | .block b =>
    match daL S b with
    | some ob => some ⟨ob.done.meet (ob.exit 0), fun d => ob.exit (d + 1)⟩
    | none => none
  | .loop b =>
    match daL S b with
    | some ob =>
      if covers S ob.done && covers S (ob.exit 0) then some ⟨none, fun d => ob.exit (d + 1)⟩
      else none
    | none => none
  | .exit d => some ⟨none, fun k => if k = d then some S else none⟩
  | .ret o => if o.okS S then some ⟨none, fun _ => none⟩ else none
  | .abort => some ⟨none, fun _ => none⟩
end

/-- The body reads no local before writing it, the parameters written on entry. -/
def defAssigned (g : Fn) : Bool := (daL (List.range g.params) g.body).isSome

/-! ## Agreement -/

def Agree (S : List Nat) (e e' : Nat → Word) : Prop := ∀ i, i ∈ S → e i = e' i

/-- `y` is reached where `x` is, with fewer locals. -/
def Sub (x y : DA) : Prop := ∀ T, x = some T → ∃ U, y = some U ∧ ∀ i, i ∈ U → i ∈ T

theorem Sub.agree {x y : DA} {T U : List Nat} {e e' : Nat → Word} (h : Sub x y) (hx : x = some T)
    (hy : y = some U) (ha : Agree T e e') : Agree U e e' := by
  obtain ⟨U', hU', hsub⟩ := h T hx
  rw [hy] at hU'; cases hU'
  exact fun i hi => ha i (hsub i hi)

theorem Sub.refl (x : DA) : Sub x x := fun T h => ⟨T, h, fun _ hi => hi⟩

theorem meet_left (a b : DA) : Sub a (a.meet b) := by
  intro T h; subst h
  cases b with
  | none => exact ⟨T, rfl, fun _ hi => hi⟩
  | some B => exact ⟨_, rfl, fun i hi => (List.mem_filter.mp hi).1⟩

theorem meet_right (a b : DA) : Sub b (a.meet b) := by
  intro T h; subst h
  cases a with
  | none => exact ⟨T, rfl, fun _ hi => hi⟩
  | some A =>
    refine ⟨_, rfl, fun i hi => ?_⟩
    have := (List.mem_filter.mp hi).2
    simpa using this

/-- What a run's end gives: agreement on the set of its kind of end. -/
def ResOk (o : DOut) (r : Res) (e1 e1' : Nat → Word) : Prop :=
  match r with
  | .done => ∃ T, o.done = some T ∧ Agree T e1 e1'
  | .exit d => ∃ T, o.exit d = some T ∧ Agree T e1 e1'
  | _ => True

theorem ResOk.mono {o o' : DOut} {r : Res} {e1 e1' : Nat → Word} (hd : Sub o.done o'.done)
    (hx : ∀ d, Sub (o.exit d) (o'.exit d)) (h : ResOk o r e1 e1') : ResOk o' r e1 e1' := by
  cases r with
  | done =>
    obtain ⟨T, hT, ha⟩ := h
    obtain ⟨U, hU, _⟩ := hd T hT
    exact ⟨U, hU, hd.agree hT hU ha⟩
  | exit d =>
    obtain ⟨T, hT, ha⟩ := h
    obtain ⟨U, hU, _⟩ := hx d T hT
    exact ⟨U, hU, (hx d).agree hT hU ha⟩
  | _ => trivial

theorem Operand.val_agree {S : List Nat} {e e' : Nat → Word} {o : Operand} (h : o.okS S = true)
    (ha : Agree S e e') : o.val e = o.val e' := by
  cases o with
  | loc i => simp only [Operand.okS, List.contains_iff_mem] at h; exact ha i h
  | const v => rfl

theorem Rvalue.evalG_agree {Gd : Nat → Bool} {S : List Nat} {e e' : Nat → Word} {m : Nat → Half}
    {top : Nat} {rv : Rvalue} (h : rv.okS S = true) (ha : Agree S e e') :
    rv.evalG Gd e m top = rv.evalG Gd e' m top := by
  cases rv with
  | use o => simp [Rvalue.evalG, Rvalue.eval, Operand.val_agree (o := o) h ha]
  | unary op o =>
    simp [Rvalue.evalG, Rvalue.eval, Operand.val_agree (o := o) h ha]
  | binary op a b =>
    simp only [Rvalue.okS, Bool.and_eq_true] at h
    simp [Rvalue.evalG, Rvalue.eval, Operand.val_agree h.1 ha, Operand.val_agree h.2 ha]
  | load w p =>
    cases w <;> simp [Rvalue.evalG, Rvalue.eval, Operand.val_agree (o := p) h ha]
  | elem b i =>
    simp only [Rvalue.okS, Bool.and_eq_true] at h
    simp [Rvalue.evalG, Rvalue.eval, Operand.val_agree h.1 ha, Operand.val_agree h.2 ha]
  | elemH x b i =>
    simp only [Rvalue.okS, Bool.and_eq_true] at h
    simp [Rvalue.evalG, Rvalue.eval, Operand.val_agree h.1 ha, Operand.val_agree h.2 ha]
  | addrOf l => simp [Rvalue.evalG, Rvalue.eval]

theorem Agree.set {S : List Nat} {e e' : Nat → Word} (ha : Agree S e e') (l : Nat) (v : Word) :
    Agree (l :: S) (setL e l v) (setL e' l v) := by
  intro i hi
  simp only [setL]
  split
  · rfl
  · rcases List.mem_cons.mp hi with h | h
    · exact absurd h ‹_›
    · exact ha i h

theorem Agree.unset {S : List Nat} {e e' : Nat → Word} (ha : Agree S e e') (l : Nat) (v v' : Word) :
    Agree (S.filter (· != l)) (setL e l v) (setL e' l v') := by
  intro i hi
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hi
  have hne : i ≠ l := by simpa using h2
  simp only [setL, if_neg hne]
  exact ha i h1

theorem Agree.covers {S T : List Nat} {e e' : Nat → Word} (hc : covers S (some T) = true)
    (ha : Agree T e e') : Agree S e e' := by
  intro i hi
  have h2 : (S.all fun i => T.contains i) = true := hc
  rw [List.all_eq_true] at h2
  have := h2 i hi
  simp only [List.contains_iff_mem] at this
  exact ha i this

/-- A list that went on past a statement: its end, from the rest's. -/
theorem ResOk.seq {os o2 : DOut} {r : Res} {e1 e1' : Nat → Word} (h : ResOk o2 r e1 e1') :
    ResOk ⟨o2.done, fun d => (os.exit d).meet (o2.exit d)⟩ r e1 e1' :=
  ResOk.mono (o := o2) (Sub.refl _) (fun d => meet_right (os.exit d) (o2.exit d)) h

/-- A list that stopped at a statement that did not complete. -/
theorem ResOk.stop {os o2 : DOut} {r : Res} {e1 e1' : Nat → Word} (h : ResOk os r e1 e1')
    (hr : r ≠ .done) : ResOk ⟨o2.done, fun d => (os.exit d).meet (o2.exit d)⟩ r e1 e1' := by
  cases r with
  | done => exact absurd rfl hr
  | exit d =>
    obtain ⟨T, hT, ha⟩ := h
    obtain ⟨U, hU, _⟩ := meet_left (os.exit d) (o2.exit d) T hT
    exact ⟨U, hU, (meet_left _ _).agree hT hU ha⟩
  | _ => trivial

/-! ## Soundness -/

/-- **The check is sound.** A list that passes the check with `S` written, run from locals that
agree on `S`, has the same end and memory; the locals agree on the set of that end. -/
theorem da_sound (Gd : Nat → Bool) (P : Program) : ∀ f top ss S o (e e' : Nat → Word) m r e1 m1,
    daL S ss = some o → Agree S e e' → execG Gd P f top ss e m = some (r, e1, m1) →
    ∃ e1', execG Gd P f top ss e' m = some (r, e1', m1) ∧ ResOk o r e1 e1' := by
  intro f
  induction f with
  | zero => intro top ss S o e e' m r e1 m1 _ _ h; simp [execG] at h
  | succ f ih =>
  intro top ss S o e e' m r e1 m1 hda ha hx
  cases ss with
  | nil =>
    simp only [execG, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    simp only [daL] at hda
    obtain rfl := Option.some.inj hda
    exact ⟨e', by simp [execG], S, rfl, ha⟩
  | cons s rest =>
  have hda0 := hda
  simp only [daL] at hda
  cases hs : daS S s with
  | none => rw [hs] at hda; simp at hda
  | some os =>
  rw [hs] at hda
  simp only at hda
  have stop : ∀ r e1 e1', r ≠ .done → ResOk os r e1 e1' → ResOk o r e1 e1' := by
    intro r e1 e1' hr h
    cases hd : os.done with
    | none => rw [hd] at hda; simp only at hda; obtain rfl := Option.some.inj hda; exact h
    | some S1 =>
      rw [hd] at hda; simp only at hda
      cases h2 : daL S1 rest with
      | none => rw [h2] at hda; simp at hda
      | some o2 =>
        rw [h2] at hda; simp only at hda; obtain rfl := Option.some.inj hda
        exact ResOk.stop h hr
  have go : ∀ S1 e2 e2' m2, os.done = some S1 → Agree S1 e2 e2' →
      execG Gd P f top rest e2 m2 = some (r, e1, m1) →
      ∃ e1', execG Gd P f top rest e2' m2 = some (r, e1', m1) ∧ ResOk o r e1 e1' := by
    intro S1 e2 e2' m2 hd ha2 hx2
    rw [hd] at hda; simp only at hda
    cases h2 : daL S1 rest with
    | none => rw [h2] at hda; simp at hda
    | some o2 =>
      rw [h2] at hda; simp only at hda; obtain rfl := Option.some.inj hda
      obtain ⟨e1', hx', hok⟩ := ih top rest S1 o2 e2 e2' m2 r e1 m1 h2 ha2 hx2
      exact ⟨e1', hx', ResOk.seq hok⟩
  clear hda
  cases s with
  | assign l rv =>
    simp only [daS] at hs
    split at hs
    · rename_i hok
      obtain rfl := Option.some.inj hs
      simp only [execG] at hx ⊢
      cases hv : rv.evalG Gd e m top with
      | none => rw [hv] at hx; simp at hx
      | some v =>
        rw [hv] at hx; simp only at hx
        rw [← Rvalue.evalG_agree hok ha, hv]; simp only
        exact go (l :: S) _ _ _ rfl (ha.set l v) hx
    · split at hs
      · obtain rfl := Option.some.inj hs
        simp only [execG, Rvalue.evalG, Rvalue.eval] at hx ⊢
        exact go _ _ _ _ rfl (ha.unset l _ _) hx
      · simp at hs
  | store w p v =>
    simp only [daS] at hs
    split at hs
    · rename_i hok
      simp only [Bool.and_eq_true] at hok
      obtain rfl := Option.some.inj hs
      simp only [execG] at hx ⊢
      rw [← Operand.val_agree hok.1 ha, ← Operand.val_agree hok.2 ha]
      split at hx
      · rw [if_pos ‹_›]; exact go S _ _ _ rfl ha hx
      · simp at hx
    · simp at hs
  | call l g args =>
    cases g with
    | fn name =>
      simp only [daS] at hs
      split at hs
      · rename_i hargs
        obtain rfl := Option.some.inj hs
        have hval : ∀ x, x ∈ args → x.val e = x.val e' := fun x hx =>
          Operand.val_agree (List.all_eq_true.mp hargs x hx) ha
        simp only [execG] at hx ⊢
        cases hf : P.find? (·.name == name) with
        | none => rw [hf] at hx; simp at hx
        | some fn =>
        rw [hf] at hx; simp only at hx ⊢
        have he0 : (fun i => if h : i < args.length then args[i].val e else 0#32) =
            (fun i => if h : i < args.length then args[i].val e' else 0#32) := by
          funext i
          split
          · exact hval _ (List.getElem_mem _)
          · rfl
        rw [he0] at hx
        cases hc : called (Stmt.takesAddrL fn.body) Gd (execG (plus Gd (fn.arrAt (calleeTop top fn.locals (args.length - 6)))) P f (calleeTop top fn.locals (args.length - 6)) fn.body
            (fun i => if h : i < args.length then args[i].val e' else 0#32)) m with
        | none => rw [hc] at hx; simp at hx
        | some y =>
        rw [hc] at hx
        obtain ⟨r1, e2, m2⟩ := y
        cases r1 with
        | ret v => simp only at hx ⊢; exact go (l :: S) _ _ _ rfl (ha.set l v) hx
        | abort =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl, rfl⟩ := hx
          exact ⟨e', rfl, stop .abort e e' (by simp) trivial⟩
        | done => simp at hx
        | exit d => simp at hx
      · simp at hs
    | foreign g =>
      simp only [daS] at hs
      split at hs
      · rename_i hargs
        obtain rfl := Option.some.inj hs
        have hval : ∀ x, x ∈ args → x.val e = x.val e' := fun x hx =>
          Operand.val_agree (List.all_eq_true.mp hargs x hx) ha
        simp only [execG] at hx ⊢
        have hm : args.map (·.val e) = args.map (·.val e') := List.map_congr_left hval
        rw [hm] at hx
        generalize g.sem (args.map (·.val e')) m = vw at hx ⊢
        obtain ⟨v, ws⟩ := vw
        split at hx
        · rw [if_pos ‹_›]
          cases hr : g.result
          · simp only [Foreign.put, hr, Bool.false_eq_true, if_false] at hx ⊢
            exact go S _ _ _ (by simp [hr]) ha hx
          · simp only [Foreign.put, hr, if_true] at hx ⊢
            exact go (l :: S) _ _ _ (by simp [hr]) (ha.set _ _) hx
        · simp at hx
      · simp at hs
  | cond o' a b =>
    simp only [daS] at hs
    split at hs
    · rename_i hok
      cases hA : daL S a with
      | none => rw [hA] at hs; simp at hs
      | some oa =>
      cases hB : daL S b with
      | none => rw [hA, hB] at hs; simp at hs
      | some ob =>
      rw [hA, hB] at hs; simp only at hs
      obtain rfl := Option.some.inj hs
      have hbr : ∃ obr, daL S (if o'.val e ≠ 0#32 then a else b) = some obr ∧
          Sub obr.done (oa.done.meet ob.done) ∧
          ∀ d, Sub (obr.exit d) ((oa.exit d).meet (ob.exit d)) := by
        by_cases hc : o'.val e ≠ 0#32
        · rw [if_pos hc]; exact ⟨oa, hA, meet_left _ _, fun d => meet_left _ _⟩
        · rw [if_neg hc]; exact ⟨ob, hB, meet_right _ _, fun d => meet_right _ _⟩
      obtain ⟨obr, hobr, hsd, hsx⟩ := hbr
      simp only [execG] at hx ⊢
      rw [← Operand.val_agree hok ha]
      cases hc : execG Gd P f top (if o'.val e ≠ 0#32 then a else b) e m with
      | none => rw [hc] at hx; simp at hx
      | some y =>
      rw [hc] at hx
      obtain ⟨r1, e2, m2⟩ := y
      obtain ⟨e2', hc', hok2⟩ := ih top _ S obr e e' m r1 e2 m2 hobr ha hc
      rw [hc']
      cases r1 with
      | done =>
        simp only at hx ⊢
        obtain ⟨T, hT, haT⟩ := hok2
        obtain ⟨U, hU, _⟩ := hsd T hT
        exact go U _ _ _ hU (hsd.agree hT hU haT) hx
      | exit d =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        exact ⟨e2', rfl, stop _ _ _ (by simp) (ResOk.mono hsd hsx hok2)⟩
      | ret v =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        exact ⟨e2', rfl, stop _ _ _ (by simp) trivial⟩
      | abort =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        exact ⟨e2', rfl, stop _ _ _ (by simp) trivial⟩
    · simp at hs
  | block b =>
    simp only [daS] at hs
    cases hB : daL S b with
    | none => rw [hB] at hs; simp at hs
    | some ob =>
    rw [hB] at hs; simp only at hs
    obtain rfl := Option.some.inj hs
    simp only [execG] at hx ⊢
    cases hc : execG Gd P f top b e m with
    | none => rw [hc] at hx; simp at hx
    | some y =>
    rw [hc] at hx
    obtain ⟨r1, e2, m2⟩ := y
    obtain ⟨e2', hc', hok2⟩ := ih top b S ob e e' m r1 e2 m2 hB ha hc
    rw [hc']
    cases r1 with
    | done =>
      simp only at hx ⊢
      obtain ⟨T, hT, haT⟩ := hok2
      obtain ⟨U, hU, _⟩ := meet_left ob.done (ob.exit 0) T hT
      exact go U _ _ _ hU ((meet_left _ _).agree hT hU haT) hx
    | exit d =>
      cases d with
      | zero =>
        simp only at hx ⊢
        obtain ⟨T, hT, haT⟩ := hok2
        obtain ⟨U, hU, _⟩ := meet_right ob.done (ob.exit 0) T hT
        exact go U _ _ _ hU ((meet_right _ _).agree hT hU haT) hx
      | succ d =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        exact ⟨e2', rfl, stop _ _ _ (by simp) hok2⟩
    | ret v =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      exact ⟨e2', rfl, stop _ _ _ (by simp) trivial⟩
    | abort =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      exact ⟨e2', rfl, stop _ _ _ (by simp) trivial⟩
  | loop b =>
    simp only [daS] at hs
    cases hB : daL S b with
    | none => rw [hB] at hs; simp at hs
    | some ob =>
    rw [hB] at hs; simp only at hs
    split at hs
    · rename_i hcov
      simp only [Bool.and_eq_true] at hcov
      obtain rfl := Option.some.inj hs
      simp only [execG] at hx ⊢
      cases hc : execG Gd P f top b e m with
      | none => rw [hc] at hx; simp at hx
      | some y =>
      rw [hc] at hx
      obtain ⟨r1, e2, m2⟩ := y
      obtain ⟨e2', hc', hok2⟩ := ih top b S ob e e' m r1 e2 m2 hB ha hc
      rw [hc']
      cases r1 with
      | done =>
        simp only at hx ⊢
        obtain ⟨T, hT, haT⟩ := hok2
        rw [hT] at hcov
        exact ih top _ S o e2 e2' m2 r e1 m1 hda0 (Agree.covers hcov.1 haT) hx
      | exit d =>
        cases d with
        | zero =>
          simp only at hx ⊢
          obtain ⟨T, hT, haT⟩ := hok2
          rw [hT] at hcov
          exact ih top _ S o e2 e2' m2 r e1 m1 hda0 (Agree.covers hcov.2 haT) hx
        | succ d =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl, rfl⟩ := hx
          exact ⟨e2', rfl, stop _ _ _ (by simp) hok2⟩
      | ret v =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        exact ⟨e2', rfl, stop _ _ _ (by simp) trivial⟩
      | abort =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        exact ⟨e2', rfl, stop _ _ _ (by simp) trivial⟩
    · simp at hs
  | exit d =>
    simp only [daS] at hs
    obtain rfl := Option.some.inj hs
    simp only [execG, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact ⟨e', by simp [execG], stop _ _ _ (by simp) ⟨S, by simp, ha⟩⟩
  | ret o' =>
    simp only [daS] at hs
    split at hs
    · rename_i hok
      obtain rfl := Option.some.inj hs
      simp only [execG, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      exact ⟨e', by simp [execG, Operand.val_agree hok ha], stop _ _ _ (by simp) trivial⟩
    · simp at hs
  | abort =>
    simp only [daS] at hs
    obtain rfl := Option.some.inj hs
    simp only [execG, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact ⟨e', by simp [execG], stop _ _ _ (by simp) trivial⟩

/-- **`defAssigned` gives `Indep`.** -/
theorem indep_of_defAssigned (Gd : Nat → Bool) (P : Program) (g : Fn) (h : defAssigned g = true) :
    Indep Gd P g := by
  intro f top e e' m r e1 m1 hx hag
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨e1', hx', _⟩ := da_sound Gd P f top g.body _ o e e' m r e1 m1 ho
    (fun i hi => (hag i (List.mem_range.mp hi)).symm) hx
  exact ⟨e1', hx'⟩

end Vspa.Backend.Mir
