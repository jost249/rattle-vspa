/-
The load of the next round in the waits of this one (docs/BACKEND.md). A round `if i < n else exit; A; C` with `A = x := load p; Y`, where `C` steps
`p` by `d` and `i` by 1, becomes

    if i < n {  A;  q := p + d;  loop { if i < n - 1 else exit;  x := load q;  q := q + d;  C;  Y }  C  }

The loads are those of the source, at the same addresses, so none reaches behind the array. In the text the load now stands in front of the store of `C`;
that needs a reason, and it is in the text: `C` stores only through `p`, at another distance than `d`. The packer then puts `C` into the waits behind the load.
- `go`: straight code as a function. `go_of`, `runs_go`: it says what `execG` says.
- `offs`: by how much straight code moves a local. `clear`: no store touches the word at distance `d` from the start of `p`.
- `loop_ok`: the new loop, by induction over the rounds. `roundsBy_carries`: the pass.
-/
import VspaModel.Backend.CondOps
import VspaModel.Backend.Walk

namespace Vspa.Backend.Mir
open Vspa.Backend

namespace Overlap

/-! ## Straight code -/

abbrev Env := Nat → Word
abbrev Mem := Nat → Half

def goA (G : Nat → Bool) (top : Nat) (m : Mem) : List Stmt → Env → Option Env
  | [], e => some e
  | .assign l rv :: r, e => match rv.evalG G e m top with
    | some v => goA G top m r (setL e l v)
    | none => none
  | _ :: _, _ => none

def go (G : Nat → Bool) (top : Nat) : List Stmt → Env → Mem → Option (Env × Mem)
  | [], e, m => some (e, m)
  | .assign l rv :: r, e, m => match rv.evalG G e m top with
    | some v => go G top r (setL e l v) m
    | none => none
  | .store w p v :: r, e, m => if storeOk G w (p.val e) then go G top r e (storeEffect m w (p.val e) (v.val e)) else none
  | .cond o a b :: r, e, m => match goA G top m (if o.val e ≠ 0#32 then a else b) e with
    | some e1 => go G top r e1 m
    | none => none
  | _ :: _, _, _ => none

def plainA : List Stmt → Bool
  | [] => true
  | .assign _ _ :: r => plainA r
  | _ => false

def plain : List Stmt → Bool
  | [] => true
  | .assign _ _ :: r => plain r
  | .store _ _ _ :: r => plain r
  | .cond _ a b :: r => plainA a && plainA b && plain r
  | _ => false

/-- The locals that straight code names. -/
def namesA : List Stmt → LSet
  | .assign l rv :: r => LSet.one l ||| (rv.uses ||| namesA r)
  | _ => 0

def namesOf : List Stmt → LSet
  | .assign l rv :: r => LSet.one l ||| (rv.uses ||| namesOf r)
  | .store _ p v :: r => p.uses ||| (v.uses ||| namesOf r)
  | .cond o a b :: r => o.uses ||| (namesA a ||| (namesA b ||| namesOf r))
  | _ => 0

/-- The distance of the local `p` from its start, `o` at first: only steps `p := p + k`. -/
def offs (p : Nat) : Word → List Stmt → Option Word
  | o, [] => some o
  | o, .assign l rv :: r => if l = p then (match rv with
      | .binary .add (.loc p') (.const k) => if p' = p then offs p (o + k) r else none
      | _ => none) else offs p o r
  | o, .store _ _ _ :: r => offs p o r
  | o, .cond _ a b :: r => if (namesA a).has p || (namesA b).has p then none else offs p o r
  | _, _ => none

def isAt : Operand → Nat → Bool
  | .loc l, s => Nat.beq l s
  | _, _ => false

def sizeOf_ : Width → Nat
  | .bits8 => 1
  | .bits16 => 2
  | .bits32 => 4

/-- The distances from the start of `s` of all stores, if they all go through `s` and are as wide as the load (`wd`, not a byte). -/
def stores (wd : Width) (s : Nat) : Word → List Stmt → Option (List Word)
  | _, [] => some []
  | o, .assign l rv :: r => if l = s then (match rv with
      | .binary .add (.loc s') (.const k) => if s' = s then stores wd s (o + k) r else none
      | _ => none) else stores wd s o r
  | o, .store w q _ :: r => if isAt q s ∧ w = wd ∧ wd ≠ .bits8 then (stores wd s o r).map (o :: ·) else none
  | o, .cond _ a b :: r => if (namesA a).has s || (namesA b).has s then none else stores wd s o r
  | _, _ => none

/-- Two places at distance `w` don't touch each other. -/
def farB (wd : Width) (w : Word) : Bool := Nat.ble (sizeOf_ wd) w.toNat && Nat.ble w.toNat (2 ^ 32 - sizeOf_ wd)

variable {G : Nat → Bool} {P : Program} {top : Nat}

theorem goA_of : ∀ {ss : List Stmt} {f : Nat} {e m x}, plainA ss = true → execG G P f top ss e m = some x →
    ∃ e1, x = (.done, e1, m) ∧ goA G top m ss e = some e1 := by
  intro ss
  induction ss with
  | nil => intro f e m x _ h; exact ⟨e, execG_nil h, rfl⟩
  | cons s r ih =>
    intro f e m x hp h
    cases s <;> simp only [plainA, Bool.false_eq_true] at hp
    rename_i l rv
    cases f with
    | zero => simp [execG] at h
    | succ f =>
      simp only [execG] at h
      simp only [goA]
      cases hv : rv.evalG G e m top with
      | none => rw [hv] at h; cases h
      | some v => rw [hv] at h; exact ih hp h

theorem go_of : ∀ {ss : List Stmt} {f : Nat} {e m x}, plain ss = true → execG G P f top ss e m = some x →
    ∃ e1 m1, x = (.done, e1, m1) ∧ go G top ss e m = some (e1, m1) := by
  intro ss
  induction ss with
  | nil => intro f e m x _ h; exact ⟨e, m, execG_nil h, rfl⟩
  | cons s r ih =>
    intro f e m x hp h
    cases f with
    | zero => simp [execG] at h
    | succ f =>
    cases s <;> simp only [plain, Bool.false_eq_true, Bool.and_eq_true] at hp
    case assign l rv =>
      simp only [execG] at h
      simp only [go]
      cases hv : rv.evalG G e m top with
      | none => rw [hv] at h; cases h
      | some v => rw [hv] at h; exact ih hp h
    case store w p v =>
      simp only [execG] at h
      simp only [go]
      split at h
      · next hs => rw [if_pos hs]; exact ih hp h
      · cases h
    case cond o a b =>
      simp only [execG] at h
      simp only [go]
      have hs : plainA (if o.val e ≠ 0#32 then a else b) = true := by split <;> simp [hp.1.1, hp.1.2]
      revert h
      generalize hc : execG G P f top (if o.val e ≠ 0#32 then a else b) e m = y
      intro h
      match y, hc, h with
      | none, _, h => cases h
      | some y, hc, h =>
        obtain ⟨e1, rfl, h1⟩ := goA_of hs hc
        rw [h1]; exact ih hp.2 h

theorem runs_goA : ∀ {ss : List Stmt} {e e1 : Env} {m : Mem}, goA G top m ss e = some e1 → Runs G P top ss e m (.done, e1, m) := by
  intro ss
  induction ss with
  | nil => intro e e1 m h; cases h; exact .of (f := 1) rfl
  | cons s r ih =>
    intro e e1 m h
    cases s <;> simp only [goA, reduceCtorEq] at h
    rename_i l rv
    cases hv : rv.evalG G e m top with
    | none => rw [hv] at h; cases h
    | some v => rw [hv] at h; exact .asg hv (ih h)

theorem runs_go : ∀ {ss : List Stmt} {e e1 : Env} {m m1 : Mem}, go G top ss e m = some (e1, m1) → Runs G P top ss e m (.done, e1, m1) := by
  intro ss
  induction ss with
  | nil => intro e e1 m m1 h; cases h; exact .of (f := 1) rfl
  | cons s r ih =>
    intro e e1 m m1 h
    cases s <;> simp only [go, reduceCtorEq] at h
    case assign l rv =>
      cases hv : rv.evalG G e m top with
      | none => rw [hv] at h; cases h
      | some v => rw [hv] at h; exact .asg hv (ih h)
    case store w p v =>
      split at h
      · next hs =>
        obtain ⟨f0, h1⟩ := ih h
        exact .of (f := f0 + 1) (by simp only [execG]; rw [if_pos hs]; exact h1 _ (Nat.le_refl _))
      · cases h
    case cond o a b =>
      cases hc : goA G top m (if o.val e ≠ 0#32 then a else b) e with
      | none => rw [hc] at h; cases h
      | some e2 =>
        rw [hc] at h
        obtain ⟨f0, h1⟩ := ih h
        obtain ⟨f1, h2⟩ := runs_goA (P := P) hc
        exact .of (f := f0 + f1 + 1) (by simp only [execG]; rw [h2 _ (by omega)]; exact h1 _ (by omega))

theorem execG_append_inv' : ∀ {xs ys : List Stmt} {f : Nat} {e : Env} {m : Mem} {r}, plainA xs = true → execG G P f top (xs ++ ys) e m = some r →
    ∃ a, goA G top m xs e = some a ∧ ∃ f', execG G P f' top ys a m = some r := by
  intro xs
  induction xs with
  | nil => intro ys f e m r _ h; exact ⟨e, rfl, f, h⟩
  | cons s xs ih =>
    intro ys f e m r hp h
    cases s <;> simp only [plainA, Bool.false_eq_true] at hp
    rename_i l rv
    cases f with
    | zero => simp [execG] at h
    | succ f =>
      simp only [List.cons_append, execG] at h
      simp only [goA]
      cases hv : rv.evalG G e m top with
      | none => rw [hv] at h; cases h
      | some v => rw [hv] at h; exact ih hp h

theorem cond_yes {o : Operand} {a b rest : List Stmt} {f : Nat} {e : Env} {m : Mem} (h : o.val e ≠ 0#32) :
    execG G P (f + 1) top (.cond o a b :: rest) e m = match execG G P f top a e m with
      | some (.done, e', m') => execG G P f top rest e' m'
      | r => r := by
  simp only [execG, if_pos h]
  generalize execG G P f top a e m = y
  rcases y with _ | ⟨_ | _ | _ | _, _, _⟩ <;> rfl

theorem cond_no {o : Operand} {a b rest : List Stmt} {f : Nat} {e : Env} {m : Mem} (h : o.val e = 0#32) :
    execG G P (f + 1) top (.cond o a b :: rest) e m = match execG G P f top b e m with
      | some (.done, e', m') => execG G P f top rest e' m'
      | r => r := by
  simp only [execG, if_neg (not_not_intro h)]
  generalize execG G P f top b e m = y
  rcases y with _ | ⟨_ | _ | _ | _, _, _⟩ <;> rfl

theorem setL_same (e : Env) (l : Nat) : setL e l (e l) = e := by
  funext i; simp only [setL]; split
  · next h => rw [h]
  · rfl

theorem or_has {S T : LSet} {i : Nat} (h : LSet.has (S ||| T) i = false) : S.has i = false ∧ T.has i = false := by
  rw [LSet.has_or, Bool.or_eq_false_iff] at h; exact h

theorem one_ne {l q : Nat} (h : (LSet.one l).has q = false) : l ≠ q := by
  rw [LSet.has_one] at h; exact of_decide_eq_false h

/-- A local that the code does not name may hold anything, and keeps it. -/
theorem goA_set {q : Nat} {w : Word} {m : Mem} : ∀ {ss : List Stmt} {e e1 : Env}, (namesA ss).has q = false → goA G top m ss e = some e1 →
    goA G top m ss (setL e q w) = some (setL e1 q w) := by
  intro ss
  induction ss with
  | nil => intro e e1 _ h; cases h; rfl
  | cons s r ih =>
    intro e e1 hn h
    cases s <;> simp only [goA, reduceCtorEq] at h
    rename_i l rv
    obtain ⟨n1, n2⟩ := or_has hn
    obtain ⟨n2, n3⟩ := or_has n2
    simp only [goA, Rvalue.evalG_set n2]
    cases hv : rv.evalG G e m top with
    | none => rw [hv] at h; cases h
    | some v => rw [hv] at h; dsimp only; rw [setL_comm (Ne.symm (one_ne n1))]; exact ih n3 h

theorem go_set {q : Nat} {w : Word} : ∀ {ss : List Stmt} {e e1 : Env} {m m1 : Mem}, (namesOf ss).has q = false → go G top ss e m = some (e1, m1) →
    go G top ss (setL e q w) m = some (setL e1 q w, m1) := by
  intro ss
  induction ss with
  | nil => intro e e1 m m1 _ h; cases h; rfl
  | cons s r ih =>
    intro e e1 m m1 hn h
    cases s <;> simp only [go, reduceCtorEq] at h
    case assign l rv =>
      obtain ⟨n1, n2⟩ := or_has hn
      obtain ⟨n2, n3⟩ := or_has n2
      simp only [go, Rvalue.evalG_set n2]
      cases hv : rv.evalG G e m top with
      | none => rw [hv] at h; cases h
      | some v => rw [hv] at h; dsimp only; rw [setL_comm (Ne.symm (one_ne n1))]; exact ih n3 h
    case store wd p v =>
      obtain ⟨n1, n2⟩ := or_has hn
      obtain ⟨n2, n3⟩ := or_has n2
      simp only [go, Operand.val_set n1, Operand.val_set n2]
      split at h
      · next hs => rw [if_pos hs]; exact ih n3 h
      · cases h
    case cond o a b =>
      obtain ⟨n1, n2⟩ := or_has hn
      obtain ⟨n2, n3⟩ := or_has n2
      obtain ⟨n3, n4⟩ := or_has n3
      simp only [go, Operand.val_set n1]
      cases hc : goA G top m (if o.val e ≠ 0#32 then a else b) e with
      | none => rw [hc] at h; cases h
      | some e2 =>
        rw [hc] at h
        rw [goA_set (by split <;> assumption) hc]
        exact ih n4 h

theorem goA_keeps {q : Nat} {m : Mem} {ss : List Stmt} {e e1 : Env} (hn : (namesA ss).has q = false) (h : goA G top m ss e = some e1) : e1 q = e q := by
  have := goA_set (w := e q) hn h
  rw [setL_same, h] at this
  rw [Option.some.inj this]; simp [setL]

theorem go_keeps {q : Nat} {m m1 : Mem} {ss : List Stmt} {e e1 : Env} (hn : (namesOf ss).has q = false) (h : go G top ss e m = some (e1, m1)) : e1 q = e q := by
  have := go_set (w := e q) hn h
  rw [setL_same, h] at this
  have := congrArg (fun x => x.1 q) (Option.some.inj this)
  simpa [setL] using this

theorem offs_ok {p : Nat} {b : Word} : ∀ {ss : List Stmt} {o d : Word} {e e1 : Env} {m m1 : Mem}, offs p o ss = some d → go G top ss e m = some (e1, m1) →
    e p = b + o → e1 p = b + d := by
  intro ss
  induction ss with
  | nil => intro o d e e1 m m1 ho h he; cases h; cases ho; exact he
  | cons s r ih =>
    intro o d e e1 m m1 ho h he
    cases s <;> simp only [go, reduceCtorEq] at h
    case assign l rv =>
      cases hv : rv.evalG G e m top with
      | none => rw [hv] at h; cases h
      | some v =>
      rw [hv] at h
      unfold offs at ho
      split at ho
      · next hl =>
        subst hl
        split at ho
        · next p' k =>
          split at ho
          · next hp =>
            subst hp
            refine ih ho h ?_
            simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, apply, Operand.val, Option.some.injEq] at hv
            rw [← hv, he]; simp [setL, BitVec.add_assoc]
          · cases ho
        · cases ho
      · next hl => exact ih ho h (by rw [show setL e l v p = e p from if_neg (Ne.symm hl)]; exact he)
    case store w q v =>
      split at h
      · exact ih (by simpa only [offs] using ho) h he
      · cases h
    case cond c a b' =>
      unfold offs at ho
      split at ho
      · cases ho
      · next hn =>
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hn
        cases hc : goA G top m (if c.val e ≠ 0#32 then a else b') e with
        | none => rw [hc] at h; cases h
        | some e2 =>
          rw [hc] at h
          exact ih ho h (by rw [goA_keeps (by split; exact hn.1; exact hn.2) hc]; exact he)

/-- A value somewhere else is not touched. -/
theorem read_far {wd : Width} {m : Mem} {y l v : Word} (h0 : wd ≠ .bits8) (h : farB wd (l - y) = true) :
    loadValue (storeEffect m wd y v) wd l = loadValue m wd l := by
  simp only [farB, Bool.and_eq_true] at h
  have h1 := Nat.le_of_ble_eq_true h.1
  have h2 := Nat.le_of_ble_eq_true h.2
  have hd : l = y + (l - y) := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  rw [hd]
  generalize l - y = w at *
  have hx := y.isLt
  cases wd with
  | bits8 => exact absurd rfl h0
  | bits16 =>
    simp only [sizeOf_] at h1 h2
    have ne : (y + w).toNat / 2 ≠ y.toNat / 2 := by rw [BitVec.toNat_add]; omega
    simp only [loadValue, storeEffect, updMem]
    rw [if_neg ne]
  | bits32 =>
    simp only [sizeOf_] at h1 h2
    have ne : (y + w).toNat / 2 - (y + w).toNat / 2 % 2 ≠ y.toNat / 2 - y.toNat / 2 % 2 := by
      rw [BitVec.toNat_add]; omega
    simp only [loadValue, storeEffect, readWord, writeWord, updMem]
    generalize (y + w).toNat / 2 = i at *
    generalize y.toNat / 2 = j at *
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem isAt_ok {o : Operand} {s : Nat} (h : isAt o s = true) : o = .loc s := by
  cases o with
  | loc l => exact congrArg _ (Nat.eq_of_beq_eq_true h)
  | const _ => cases h

theorem stores_ok {wd : Width} {s : Nat} {b l : Word} : ∀ {ss : List Stmt} {o : Word} {os : List Word} {e e1 : Env} {m m1 : Mem},
    stores wd s o ss = some os → (∀ o' ∈ os, farB wd (l - (b + o')) = true) → go G top ss e m = some (e1, m1) →
    e s = b + o → loadValue m1 wd l = loadValue m wd l := by
  intro ss
  induction ss with
  | nil => intro o os e e1 m m1 _ _ h _; cases h; rfl
  | cons st r ih =>
    intro o os e e1 m m1 ho hf h he
    cases st <;> simp only [go, reduceCtorEq] at h
    case assign l' rv =>
      cases hv : rv.evalG G e m top with
      | none => rw [hv] at h; cases h
      | some v =>
      rw [hv] at h
      unfold stores at ho
      split at ho
      · next hl =>
        subst hl
        split at ho
        · next p' k =>
          split at ho
          · next hp =>
            subst hp
            refine ih ho hf h ?_
            simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, apply, Operand.val, Option.some.injEq] at hv
            rw [← hv, he]; simp [setL, BitVec.add_assoc]
          · cases ho
        · cases ho
      · next hl => exact ih ho hf h (by rw [show setL e l' v s = e s from if_neg (Ne.symm hl)]; exact he)
    case store w q v =>
      split at h
      · unfold stores at ho
        split at ho
        · next hc =>
          obtain ⟨h1, rfl, h0⟩ := hc
          obtain ⟨os', h2, rfl⟩ := Option.map_eq_some_iff.mp ho
          have h1 := isAt_ok h1
          subst h1
          rw [ih h2 (fun o' h' => hf o' (List.mem_cons_of_mem _ h')) h he]
          simp only [Operand.val, he]
          exact read_far h0 (hf o List.mem_cons_self)
        · cases ho
      · cases h
    case cond c a b' =>
      unfold stores at ho
      split at ho
      · cases ho
      · next hn =>
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hn
        cases hc : goA G top m (if c.val e ≠ 0#32 then a else b') e with
        | none => rw [hc] at h; cases h
        | some e2 =>
          rw [hc] at h
          exact ih ho hf h (by rw [goA_keeps (by split; exact hn.1; exact hn.2) hc]; exact he)

theorem goA_go {m : Mem} : ∀ {ss : List Stmt} {e e1 : Env}, goA G top m ss e = some e1 → go G top ss e m = some (e1, m) := by
  intro ss
  induction ss with
  | nil => intro e e1 h; cases h; rfl
  | cons s r ih =>
    intro e e1 h
    cases s <;> simp only [goA, reduceCtorEq] at h
    rename_i l rv
    simp only [go]
    cases hv : rv.evalG G e m top with
    | none => rw [hv] at h; cases h
    | some v => rw [hv] at h; exact ih h

theorem go_append : ∀ {xs ys : List Stmt} {e : Env} {m : Mem}, go G top (xs ++ ys) e m = (go G top xs e m).bind fun x => go G top ys x.1 x.2 := by
  intro xs
  induction xs with
  | nil => intro ys e m; rfl
  | cons s r ih =>
    intro ys e m
    cases s <;> simp only [List.cons_append, go, Option.bind_none]
    · split <;> simp [ih]
    · split <;> simp [ih]
    · split <;> simp [ih]

/-- What straight code does not write keeps its value. -/
theorem goA_unwritten {q : Nat} {m : Mem} : ∀ {ss : List Stmt} {e e1 : Env}, (Stmt.writesL ss).has q = false → goA G top m ss e = some e1 → e1 q = e q := by
  intro ss
  induction ss with
  | nil => intro e e1 _ h; cases h; rfl
  | cons s r ih =>
    intro e e1 hn h
    cases s <;> simp only [goA, reduceCtorEq] at h
    rename_i l rv
    obtain ⟨n1, n2⟩ := or_has hn
    cases hv : rv.evalG G e m top with
    | none => rw [hv] at h; cases h
    | some v => rw [hv] at h; rw [ih n2 h]; exact if_neg (Ne.symm (one_ne n1))

theorem go_unwritten {q : Nat} : ∀ {ss : List Stmt} {e e1 : Env} {m m1 : Mem}, (Stmt.writesL ss).has q = false → go G top ss e m = some (e1, m1) → e1 q = e q := by
  intro ss
  induction ss with
  | nil => intro e e1 m m1 _ h; cases h; rfl
  | cons s r ih =>
    intro e e1 m m1 hn h
    cases s <;> simp only [go, reduceCtorEq] at h
    case assign l rv =>
      obtain ⟨n1, n2⟩ := or_has hn
      cases hv : rv.evalG G e m top with
      | none => rw [hv] at h; cases h
      | some v => rw [hv] at h; rw [ih n2 h]; exact if_neg (Ne.symm (one_ne n1))
    case store w p v =>
      obtain ⟨-, n2⟩ := or_has hn
      split at h
      · exact ih n2 h
      · cases h
    case cond o a b =>
      obtain ⟨n1, n2⟩ := or_has hn
      obtain ⟨na, nb⟩ := or_has n1
      cases hc : goA G top m (if o.val e ≠ 0#32 then a else b) e with
      | none => rw [hc] at h; cases h
      | some e2 => rw [hc] at h; rw [ih n2 h, goA_unwritten (by split <;> assumption) hc]

/-- `Y` may stand in front of `C` as well: `C` neither names what `Y` writes nor writes what `Y` reads. -/
def upOk (Y C : List Stmt) : Bool :=
  C.isEmpty || Y.all fun
    | .assign l rv => rv.total && !(namesOf C).has l && Nat.beq (rv.uses &&& Stmt.writesL C) 0
    | _ => false

theorem go_up {C : List Stmt} : ∀ {Y : List Stmt} {e e1 e2 : Env} {m m1 : Mem}, upOk Y C = true → go G top C e m = some (e1, m1) → goA G top m1 Y e1 = some e2 →
    go G top (Y ++ C) e m = some (e2, m1) := by
  intro Y
  induction Y with
  | nil => intro e e1 e2 m m1 _ h h2; cases h2; exact h
  | cons s Y ih =>
    intro e e1 e2 m m1 hu h h2
    unfold upOk at hu
    rw [Bool.or_eq_true] at hu
    rcases hu with hu | hu
    · cases C with
      | nil => cases h; rw [List.append_nil]; exact goA_go h2
      | cons _ _ => cases hu
    rw [List.all_cons, Bool.and_eq_true] at hu
    obtain ⟨h3, h4⟩ := hu
    cases s <;> simp only [Bool.false_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h3
    rename_i l rv
    obtain ⟨⟨t1, t2⟩, t3⟩ := h3
    have t3 := Nat.eq_of_beq_eq_true t3
    simp only [goA, Rvalue.total_eval t1] at h2
    have hv : rv.valT e1 = rv.valT e := Rvalue.valT_on fun i hi => go_unwritten (by
      have := congrArg (fun S => LSet.has S i) t3
      simp only [LSet.has, Nat.testBit_and, Nat.zero_testBit] at this hi ⊢
      rw [hi, Bool.true_and] at this; exact this) h
    simp only [List.cons_append, go, Rvalue.total_eval t1]
    rw [hv] at h2
    exact ih (by unfold upOk; rw [h4, Bool.or_true]) (go_set t2 h) h2

theorem go_split {C Y : List Stmt} {k : Nat} (_ : plain C = true) (hu : upOk Y (C.drop k) = true) {e e1 e2 : Env} {m m1 : Mem} (h : go G top C e m = some (e1, m1))
    (h2 : goA G top m1 Y e1 = some e2) : go G top (C.take k ++ (Y ++ C.drop k)) e m = some (e2, m1) := by
  rw [← List.take_append_drop k C, go_append] at h
  rw [go_append]
  cases h3 : go G top (C.take k) e m with
  | none => rw [h3] at h; cases h
  | some x => rw [h3] at h; exact go_up hu h h2

/-- A load finds the same at the same address in two memories that agree there. -/
theorem load_same {wd : Width} {p q : Nat} {e e' : Env} {m m' : Mem} {v : Word} (h1 : e' q = e p) (h2 : loadValue m wd (e p) = loadValue m' wd (e p))
    (h : (Rvalue.load wd (.loc p)).evalG G e m top = some v) : (Rvalue.load wd (.loc q)).evalG G e' m' top = some v := by
  cases wd <;> simp only [Rvalue.evalG, Rvalue.eval, Operand.val, h1, h2] at h ⊢ <;> exact h

/-! ## Two environments that differ in a set only -/

/-- The same outside `S`. -/
def Besides (S : LSet) (e e' : Env) : Prop := ∀ j, S.has j = false → e j = e' j

theorem Besides.refl (S : LSet) (e : Env) : Besides S e e := fun _ _ => rfl
theorem Besides.trans {S : LSet} {a b c : Env} (h : Besides S a b) (h' : Besides S b c) : Besides S a c := fun j hj => (h j hj).trans (h' j hj)
theorem Besides.set {S : LSet} {a b : Env} (h : Besides S a b) {l : Nat} (hl : S.has l = true) (v : Word) : Besides S a (setL b l v) := fun j hj => by
  have : j ≠ l := fun h' => by rw [h', hl] at hj; cases hj
  simp only [setL, if_neg this]; exact h j hj
theorem Besides.set_both {S : LSet} {a b : Env} (h : Besides S a b) (l : Nat) (v : Word) : Besides S (setL a l v) (setL b l v) := fun j hj => by
  simp only [setL]; split
  · rfl
  · exact h j hj

theorem and_free {S T : LSet} (h : Nat.beq (S &&& T) 0 = true) {i : Nat} (hi : S.has i = true) : T.has i = false := by
  have := congrArg (fun S => LSet.has S i) (Nat.eq_of_beq_eq_true h)
  simp only [LSet.has, Nat.testBit_and, Nat.zero_testBit] at this hi ⊢
  rw [hi, Bool.true_and] at this; exact this

theorem and_free' {S T : LSet} (h : Nat.beq (S &&& T) 0 = true) {i : Nat} (hi : T.has i = true) : S.has i = false := by
  cases hs : S.has i with
  | false => rfl
  | true => rw [and_free h hs] at hi; cases hi

theorem Besides.on {S U : LSet} {a b : Env} (h : Besides S a b) (hu : ∀ i, U.has i = true → S.has i = false) : AgreeOn U a b := fun i hi => h i (hu i hi)

/-- Straight code that names nothing of `S` runs alike, and leaves `S` alone. -/
theorem goA_off {S : LSet} {m : Mem} : ∀ {ss : List Stmt} {e b a : Env}, (∀ i, (namesA ss).has i = true → S.has i = false) → Besides S e b → goA G top m ss e = some a →
    ∃ a', goA G top m ss b = some a' ∧ Besides S a a' ∧ ∀ j, S.has j = true → a' j = b j := by
  intro ss
  induction ss with
  | nil => intro e b a _ h h1; cases h1; exact ⟨b, rfl, h, fun _ _ => rfl⟩
  | cons s r ih =>
    intro e b a hn h h1
    cases s <;> simp only [goA, reduceCtorEq] at h1
    rename_i l rv
    simp only [namesA, LSet.has_or, Bool.or_eq_true] at hn
    simp only [goA]
    rw [← Rvalue.evalG_on (h.on fun i hi => hn i (.inr (.inl hi)))]
    cases hv : rv.evalG G e m top with
    | none => rw [hv] at h1; cases h1
    | some v =>
      rw [hv] at h1
      obtain ⟨a', x1, x2, x3⟩ := ih (fun i hi => hn i (.inr (.inr hi))) (h.set_both l v) h1
      refine ⟨a', x1, x2, fun j hj => (x3 j hj).trans (if_neg fun h' => ?_)⟩
      rw [h', hn l (.inl (by simp [LSet.has_one]))] at hj; cases hj

theorem go_off {S : LSet} : ∀ {ss : List Stmt} {e b a : Env} {m m1 : Mem}, (∀ i, (namesOf ss).has i = true → S.has i = false) → Besides S e b → go G top ss e m = some (a, m1) →
    ∃ a', go G top ss b m = some (a', m1) ∧ Besides S a a' ∧ ∀ j, S.has j = true → a' j = b j := by
  intro ss
  induction ss with
  | nil => intro e b a m m1 _ h h1; cases h1; exact ⟨b, rfl, h, fun _ _ => rfl⟩
  | cons s r ih =>
    intro e b a m m1 hn h h1
    cases s <;> simp only [go, reduceCtorEq] at h1
    case assign l rv =>
      simp only [namesOf, LSet.has_or, Bool.or_eq_true] at hn
      simp only [go]
      rw [← Rvalue.evalG_on (h.on fun i hi => hn i (.inr (.inl hi)))]
      cases hv : rv.evalG G e m top with
      | none => rw [hv] at h1; cases h1
      | some v =>
        rw [hv] at h1
        obtain ⟨a', x1, x2, x3⟩ := ih (fun i hi => hn i (.inr (.inr hi))) (h.set_both l v) h1
        refine ⟨a', x1, x2, fun j hj => (x3 j hj).trans (if_neg fun h' => ?_)⟩
        rw [h', hn l (.inl (by simp [LSet.has_one]))] at hj; cases hj
    case store w p v =>
      simp only [namesOf, LSet.has_or, Bool.or_eq_true] at hn
      have hp : p.val e = p.val b := Operand.val_on (h.on fun i hi => hn i (.inl hi))
      have hv : v.val e = v.val b := Operand.val_on (h.on fun i hi => hn i (.inr (.inl hi)))
      simp only [go, ← hp, ← hv]
      split at h1
      · next hs => rw [if_pos hs]; exact ih (fun i hi => hn i (.inr (.inr hi))) h h1
      · cases h1
    case cond o x y =>
      simp only [namesOf, LSet.has_or, Bool.or_eq_true] at hn
      have ho : o.val e = o.val b := Operand.val_on (h.on fun i hi => hn i (.inl hi))
      simp only [go, ← ho]
      cases hc : goA G top m (if o.val e ≠ 0#32 then x else y) e with
      | none => rw [hc] at h1; cases h1
      | some e2 =>
        rw [hc] at h1
        obtain ⟨b2, x1, x2, x3⟩ := goA_off (S := S) (by
          split
          · exact fun i hi => hn i (.inr (.inl hi))
          · exact fun i hi => hn i (.inr (.inr (.inl hi)))) h hc
        rw [x1]
        obtain ⟨a', y1, y2, y3⟩ := ih (fun i hi => hn i (.inr (.inr (.inr hi)))) x2 h1
        exact ⟨a', y1, y2, fun j hj => (y3 j hj).trans (x3 j hj)⟩

theorem goA_append {m : Mem} : ∀ {xs ys : List Stmt} {e : Env}, goA G top m (xs ++ ys) e = (goA G top m xs e).bind (goA G top m ys) := by
  intro xs
  induction xs with
  | nil => intro ys e; rfl
  | cons s r ih =>
    intro ys e
    cases s <;> simp only [List.cons_append, goA, Option.bind_none]
    split <;> simp [ih]

theorem plainA_append : ∀ {xs ys : List Stmt}, plainA (xs ++ ys) = (plainA xs && plainA ys)
  | [], _ => rfl
  | s :: r, ys => by cases s <;> simp [plainA, plainA_append (xs := r)]

/-! ## The loads of a round -/

/-- A load `x := load p`, with a free local `q` for the address of the next one. -/
structure Ld where
  x : Nat
  p : Nat
  q : Nat

def nameSet (ns : List Nat) : LSet := ns.foldr (fun n S => LSet.one n ||| S) 0

theorem has_nameSet {ns : List Nat} {i : Nat} : (nameSet ns).has i = true ↔ i ∈ ns := by
  induction ns with
  | nil => simp [nameSet, LSet.has]
  | cons n r ih =>
    show LSet.has (LSet.one n ||| nameSet r) i = true ↔ _
    rw [LSet.has_or, Bool.or_eq_true, ih, LSet.has_one, decide_eq_true_eq, List.mem_cons, eq_comm]

def loadsOf (wd : Width) (ls : List Ld) : List Stmt := ls.map fun l => .assign l.x (.load wd (.loc l.p))
/-- Each load of the next round, and its address one round on. -/
def nextsOf (wd : Width) (d : Word) : List Ld → List Stmt
  | [] => []
  | l :: r => .assign l.x (.load wd (.loc l.q)) :: .assign l.q (.binary .add (.loc l.q) (.const d)) :: nextsOf wd d r
def firstsOf (d : Word) (ls : List Ld) : List Stmt := ls.map fun l => .assign l.q (.binary .add (.loc l.p) (.const d))

def distinctN : List Nat → Bool
  | [] => true
  | n :: r => !(nameSet r).has n && distinctN r

theorem loads_plain (wd : Width) : ∀ ls, plainA (loadsOf wd ls) = true
  | [] => rfl
  | _ :: r => loads_plain wd r

theorem loads_writes (wd : Width) : ∀ (ls : List Ld) {i : Nat}, (∀ l ∈ ls, i ≠ l.x) → (Stmt.writesL (loadsOf wd ls)).has i = false
  | [], i, _ => LSet.not_has_zero i
  | l :: r, i, h => by
    show LSet.has (LSet.one l.x ||| Stmt.writesL (loadsOf wd r)) i = false
    rw [LSet.has_or, loads_writes wd r fun l' h' => h l' (List.mem_cons_of_mem _ h'), LSet.has_one, Bool.or_false]
    exact decide_eq_false fun h' => h l List.mem_cons_self h'.symm

/-- **The loads of the next round, early:** at the addresses in the `q` they find what the round itself would. -/
theorem nexts_ok {wd : Width} {d : Word} {m m' : Mem} : ∀ {ls : List Ld} {e a b : Env}, (∀ l ∈ ls, ∀ l' ∈ ls, l.x ≠ l'.p ∧ l.x ≠ l'.q) → distinctN (ls.map (·.q)) = true →
    (∀ l ∈ ls, b l.q = e l.p) → (∀ l ∈ ls, loadValue m' wd (e l.p) = loadValue m wd (e l.p)) → goA G top m' (loadsOf wd ls) e = some a →
    ∃ b1, goA G top m (nextsOf wd d ls) b = some b1 ∧ (∀ l ∈ ls, b1 l.x = a l.x) ∧ (∀ l ∈ ls, b1 l.q = b l.q + d) ∧
      ∀ j, (∀ l ∈ ls, j ≠ l.x) → (∀ l ∈ ls, j ≠ l.q) → b1 j = b j := by
  intro ls
  induction ls with
  | nil => intro e a b _ _ _ _ h; exact ⟨b, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), fun _ _ _ => rfl⟩
  | cons l r ih =>
    intro e a b hx hd hb hm h
    simp only [List.map_cons, distinctN, Bool.and_eq_true, Bool.not_eq_true'] at hd
    obtain ⟨hd, hd'⟩ := hd
    have qne : ∀ l' ∈ r, l'.q ≠ l.q := fun l' h' hq => by
      rw [has_nameSet.mpr (List.mem_map.mpr ⟨l', h', hq⟩)] at hd; cases hd
    have me := List.mem_cons_self (a := l) (l := r)
    have up : ∀ l' ∈ r, l' ∈ l :: r := fun l' h' => List.mem_cons_of_mem _ h'
    simp only [loadsOf, List.map_cons, goA] at h
    cases hv : (Rvalue.load wd (.loc l.p)).evalG G e m' top with
    | none => rw [hv] at h; cases h
    | some v =>
    rw [hv] at h
    have hv' : (Rvalue.load wd (.loc l.q)).evalG G b m top = some v := load_same (hb l me) (hm l me) hv
    obtain ⟨b1, x1, x2, x3, x4⟩ := ih (e := setL e l.x v) (a := a) (b := setL (setL b l.x v) l.q (b l.q + d)) (fun l1 h1 l2 h2 => hx l1 (up l1 h1) l2 (up l2 h2)) hd'
      (fun l' h' => by
        simp only [setL]
        rw [if_neg (qne l' h'), if_neg (Ne.symm (hx l me l' (up l' h')).2), if_neg (Ne.symm (hx l me l' (up l' h')).1)]; exact hb l' (up l' h'))
      (fun l' h' => by
        simp only [setL]; rw [if_neg (Ne.symm (hx l me l' (up l' h')).1)]; exact hm l' (up l' h')) h
    have hq0 : ((Rvalue.binary .add (.loc l.q) (.const d)).evalG G (setL b l.x v) m top) = some (b l.q + d) := by
      simp [Rvalue.evalG, Rvalue.eval, canApplyB, apply, Operand.val, setL, Ne.symm (hx l me l me).2]
    refine ⟨b1, by simp only [nextsOf, goA, hv', hq0]; exact x1, ?_, ?_, ?_⟩
    · intro l' h'
      rcases List.mem_cons.mp h' with rfl | h'
      · by_cases hin : ∃ l2 ∈ r, l'.x = l2.x
        · obtain ⟨l2, h2, he⟩ := hin
          rw [he]; exact x2 l2 h2
        · have hin : ∀ l2 ∈ r, l'.x ≠ l2.x := fun l2 h2 he => hin ⟨l2, h2, he⟩
          rw [x4 _ hin fun l2 h2 => (hx l' me l2 (up l2 h2)).2, goA_unwritten (loads_writes wd r hin) h]
          simp [setL, (hx l' me l' me).2]
      · exact x2 l' h'
    · intro l' h'
      rcases List.mem_cons.mp h' with rfl | h'
      · rw [x4 _ (fun l2 h2 => Ne.symm (hx l2 (up l2 h2) l' me).2) fun l2 h2 => Ne.symm (qne l2 h2)]; simp [setL]
      · rw [x3 l' h']; simp only [setL]
        rw [if_neg (qne l' h'), if_neg (Ne.symm (hx l me l' (up l' h')).2)]
    · intro j j1 j2
      rw [x4 j (fun l' h' => j1 l' (up l' h')) fun l' h' => j2 l' (up l' h')]
      simp only [setL]; rw [if_neg (j2 l me), if_neg (j1 l me)]

theorem firsts_ok {d : Word} {m : Mem} : ∀ {ls : List Ld} {a b : Env}, distinctN (ls.map (·.q)) = true → (∀ l ∈ ls, ∀ l' ∈ ls, l.q ≠ l'.p) → (∀ l ∈ ls, b l.p = a l.p) →
    ∃ b1, goA G top m (firstsOf d ls) b = some b1 ∧ (∀ l ∈ ls, b1 l.q = a l.p + d) ∧ ∀ j, (∀ l ∈ ls, j ≠ l.q) → b1 j = b j := by
  intro ls
  induction ls with
  | nil => intro a b _ _ _; exact ⟨b, rfl, (fun _ h => nomatch h), fun _ _ => rfl⟩
  | cons l r ih =>
    intro a b hd hq hb
    simp only [List.map_cons, distinctN, Bool.and_eq_true, Bool.not_eq_true'] at hd
    obtain ⟨hd, hd'⟩ := hd
    have me := List.mem_cons_self (a := l) (l := r)
    have up : ∀ l' ∈ r, l' ∈ l :: r := fun l' h' => List.mem_cons_of_mem _ h'
    have qne : ∀ l' ∈ r, l'.q ≠ l.q := fun l' h' hq => by
      rw [has_nameSet.mpr (List.mem_map.mpr ⟨l', h', hq⟩)] at hd; cases hd
    obtain ⟨b1, x1, x2, x3⟩ := ih (a := a) (b := setL b l.q (b l.p + d)) hd' (fun l1 h1 l2 h2 => hq l1 (up l1 h1) l2 (up l2 h2)) fun l' h' => by
      simp only [setL]; rw [if_neg (Ne.symm (hq l me l' (up l' h')))]; exact hb l' (up l' h')
    refine ⟨b1, ?_, ?_, ?_⟩
    · simp only [firstsOf, List.map_cons, goA, Rvalue.evalG, Rvalue.eval, canApplyB, if_true, apply, Operand.val]; exact x1
    · intro l' h'
      rcases List.mem_cons.mp h' with rfl | h'
      · rw [x3 _ fun l2 h2 => Ne.symm (qne l2 h2)]; simp only [setL, if_true]; rw [hb l' me]
      · exact x2 l' h'
    · intro j hj
      rw [x3 j fun l' h' => hj l' (up l' h')]; exact if_neg (hj l me)

/-! ## The loop -/

/-- A round: `if i < N else exit; x := load p; …; Y; C`, with one or more loads `ls`. `nb` holds `N - 1`. The stores of `C` go through `s`, at the distances `os` from its start; `t` is a free local for the distance of
two pointers. All pointers step by `d`. `k`: how much of `C` stands in front of `Y` in the new loop. -/
structure Round where
  c : Nat
  i : Nat
  N : Operand
  nb : Operand
  wd : Width
  ls : List Ld
  s : Nat
  d : Word
  os : List Word
  t : Nat
  /-- For the tests of several loads together. The loop's own local is fused with its comparison, which a value that `and` reads cannot be. -/
  u : Nat
  Y : List Stmt
  C : List Stmt
  k : Nat

def Round.test (R : Round) (n : Operand) : List Stmt := [.assign R.c (.binary .isBelow (.loc R.i) n), .cond (.loc R.c) [] [.exit 1]]
def Round.old (R : Round) : List Stmt := R.test R.N ++ (loadsOf R.wd R.ls ++ (R.Y ++ R.C))
def Round.inner (R : Round) : List Stmt := R.test R.nb ++ (nextsOf R.wd R.d R.ls ++ (R.C.take R.k ++ (R.Y ++ R.C.drop R.k)))
def Round.new (R : Round) : List Stmt :=
  [.assign R.c (.binary .isBelow (.loc R.i) R.N),
   .cond (.loc R.c) (loadsOf R.wd R.ls ++ (R.Y ++ (firstsOf R.d R.ls ++ (.block [.loop R.inner] :: R.C)))) [],
   .exit 0]

/-- What only the new loop writes, and `c`, which the test leaves with something else. -/
def Round.own (R : Round) : LSet := LSet.one R.c ||| nameSet (R.ls.map (·.q))
def Round.xs (R : Round) : LSet := nameSet (R.ls.map (·.x))
/-- What both loops step. -/
def Round.ptrs (R : Round) : LSet := LSet.one R.i ||| (LSet.one R.s ||| nameSet (R.ls.map (·.p)))

/-- The stores of a round are apart from the load of the next, if its pointer is `w` behind `s`. -/
def Round.far (R : Round) (w : Word) : Bool := R.os.all fun o => farB R.wd (w + R.d - o)

def Round.ok (R : Round) : Bool :=
  Nat.beq ((R.N.uses ||| R.nb.uses) &&& (R.own ||| (R.xs ||| (Stmt.writesL R.Y ||| Stmt.writesL R.C)))) 0 &&
  (upOk R.Y (R.C.drop R.k) && (plainA R.Y && (plain R.C &&
  (Nat.beq ((namesA R.Y ||| namesOf R.C) &&& R.own) 0 && (Nat.beq (namesOf R.C &&& R.xs) 0 && (Nat.beq (R.ptrs &&& (R.own ||| (R.xs ||| Stmt.writesL R.Y))) 0 && (Nat.beq (R.xs &&& R.own) 0 &&
  (distinctN (R.ls.map (·.q)) && (!(nameSet (R.ls.map (·.q))).has R.c &&
  (R.ls.all (fun l => decide (offs l.p 0#32 R.C = some R.d)) && (decide (offs R.s 0#32 R.C = some R.d) && (decide (stores R.wd R.s 0#32 R.C = some R.os) &&
  decide (offs R.i 0#32 R.C = some 1#32)))))))))))))

/-- What `ok` says, for the proofs. -/
structure Round.Ok (R : Round) : Prop where
  bound : ∀ {i}, (R.N.uses.has i = true ∨ R.nb.uses.has i = true) → R.own.has i = false ∧ R.xs.has i = false ∧ (Stmt.writesL R.Y).has i = false ∧ (Stmt.writesL R.C).has i = false
  up : upOk R.Y (R.C.drop R.k) = true
  pY : plainA R.Y = true
  pC : plain R.C = true
  ownY : ∀ i, (namesA R.Y).has i = true → R.own.has i = false
  ownC : ∀ i, (namesOf R.C).has i = true → (R.own ||| R.xs).has i = false
  ptr : ∀ {i}, R.ptrs.has i = true → R.own.has i = false ∧ R.xs.has i = false ∧ (Stmt.writesL R.Y).has i = false
  xo : ∀ {i}, R.xs.has i = true → R.own.has i = false
  qs : distinctN (R.ls.map (·.q)) = true
  cq : ∀ l ∈ R.ls, l.q ≠ R.c
  op : ∀ l ∈ R.ls, offs l.p 0#32 R.C = some R.d
  os_ : offs R.s 0#32 R.C = some R.d
  st : stores R.wd R.s 0#32 R.C = some R.os
  oi : offs R.i 0#32 R.C = some 1#32

theorem Round.ok_spec {R : Round} (h : R.ok = true) : R.Ok := by
  simp only [Round.ok, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  have o1 : ∀ i, (namesOf R.C).has i = true → R.own.has i = false := fun i hi => and_free h5 (by rw [LSet.has_or, hi, Bool.or_true])
  refine ⟨fun {i} hi => ?_, h2, h3, h4, fun i hi => and_free h5 (by rw [LSet.has_or, hi, Bool.true_or]),
    fun i hi => by rw [LSet.has_or, o1 i hi, and_free h6 hi]; rfl, fun {i} hi => ?_, fun hi => and_free h8 hi, h9, fun l hl hq => ?_, h11, h12, h13, h14⟩
  · have := and_free h1 (i := i) (by rw [LSet.has_or, Bool.or_eq_true]; exact hi)
    obtain ⟨x1, x2⟩ := or_has this
    obtain ⟨x2, x3⟩ := or_has x2
    obtain ⟨x3, x4⟩ := or_has x3
    exact ⟨x1, x2, x3, x4⟩
  · obtain ⟨x1, x2⟩ := or_has (and_free h7 hi)
    obtain ⟨x2, x3⟩ := or_has x2
    exact ⟨x1, x2, x3⟩
  · rw [has_nameSet.mpr (List.mem_map.mpr ⟨l, hl, hq⟩)] at h10; cases h10

namespace Round.Ok
variable {R : Round}
theorem c_own (_ : R.Ok) : R.own.has R.c = true := by simp [Round.own, LSet.has_or, LSet.has_one]
theorem q_own (_ : R.Ok) {l : Ld} (hl : l ∈ R.ls) : R.own.has l.q = true := by
  rw [Round.own, LSet.has_or, has_nameSet.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩), Bool.or_true]
theorem x_xs (_ : R.Ok) {l : Ld} (hl : l ∈ R.ls) : R.xs.has l.x = true := has_nameSet.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
theorem p_ptr (_ : R.Ok) {l : Ld} (hl : l ∈ R.ls) : R.ptrs.has l.p = true := by
  simp only [Round.ptrs, LSet.has_or, has_nameSet.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩), Bool.or_true]
theorem s_ptr (_ : R.Ok) : R.ptrs.has R.s = true := by simp [Round.ptrs, LSet.has_or, LSet.has_one]
theorem i_ptr (_ : R.Ok) : R.ptrs.has R.i = true := by simp [Round.ptrs, LSet.has_or, LSet.has_one]
theorem not_own (_ : R.Ok) {j : Nat} (h : R.own.has j = false) : j ≠ R.c ∧ ∀ l ∈ R.ls, j ≠ l.q := by
  obtain ⟨h1, h2⟩ := or_has h
  exact ⟨Ne.symm (one_ne h1), fun l hl hj => by rw [has_nameSet.mpr (List.mem_map.mpr ⟨l, hl, hj.symm⟩)] at h2; cases h2⟩
theorem not_xs (_ : R.Ok) {j : Nat} (h : R.xs.has j = false) : ∀ l ∈ R.ls, j ≠ l.x := fun l hl hj => by
  rw [Round.xs, has_nameSet.mpr (List.mem_map.mpr ⟨l, hl, hj.symm⟩)] at h; cases h
theorem xpq (K : R.Ok) : ∀ l ∈ R.ls, ∀ l' ∈ R.ls, l.x ≠ l'.p ∧ l.x ≠ l'.q := fun l hl l' hl' =>
  ⟨Ne.symm (K.not_xs (K.ptr (K.p_ptr hl')).2.1 l hl), (K.not_own (K.xo (K.x_xs hl))).2 l' hl'⟩
theorem qp (K : R.Ok) : ∀ l ∈ R.ls, ∀ l' ∈ R.ls, l.q ≠ l'.p := fun _ hl _ hl' => Ne.symm ((K.not_own (K.ptr (K.p_ptr hl')).1).2 _ hl)
end Round.Ok

theorem runs_test {R : Round} {n : Operand} {rest : List Stmt} {e : Env} {m : Mem} {r} (h : (e R.i).ult (n.val e) = true)
    (hr : Runs G P top rest (setL e R.c 1#32) m r) : Runs G P top (R.test n ++ rest) e m r := by
  refine .asg (v := 1#32) (by simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, apply]; rw [show (Operand.loc R.i).val e = e R.i from rfl, h]; rfl) ?_
  obtain ⟨f0, h1⟩ := hr
  refine .of (f := f0 + 2) ?_
  show execG G P (f0 + 1 + 1) top (.cond (.loc R.c) [] [.exit 1] :: rest) _ _ = _
  rw [cond_yes (by simp [Operand.val, setL])]
  simp only [execG]
  exact h1 _ (by omega)

theorem stop_test {R : Round} {n : Operand} {rest : List Stmt} {e : Env} {m : Mem} (h : (e R.i).ult (n.val e) = false) :
    Runs G P top (R.test n ++ rest) e m (.exit 1, setL e R.c 0#32, m) := by
  refine .asg (v := 0#32) (by simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, apply]; rw [show (Operand.loc R.i).val e = e R.i from rfl, h]; rfl) ?_
  refine .of (f := 2) ?_
  show execG G P (1 + 1) top (.cond (.loc R.c) [] [.exit 1] :: rest) _ _ = _
  rw [cond_no (by simp [Operand.val, setL])]
  simp only [execG]

/-- One step of the loop as it was: `a1` behind the loads, `a` behind `Y`. -/
theorem old_step {R : Round} (K : R.Ok) {f : Nat} {e : Env} {m : Mem} {r} (h : execG G P (f + 1) top [.loop R.old] e m = some r) :
    ((e R.i).ult (R.N.val e) = false ∧ r = (.exit 0, setL e R.c 0#32, m)) ∨
    ((e R.i).ult (R.N.val e) = true ∧ ∃ a1 a e' m', goA G top m (loadsOf R.wd R.ls) (setL e R.c 1#32) = some a1 ∧ goA G top m R.Y a1 = some a ∧
      go G top R.C a m = some (e', m') ∧ execG G P f top [.loop R.old] e' m' = some r) := by
  simp only [execG] at h
  cases hb : execG G P f top R.old e m with
  | none => rw [hb] at h; cases h
  | some y =>
  rw [hb] at h
  have hB : R.old = LoopTest.body ⟨R.c, R.i, R.N, [], loadsOf R.wd R.ls ++ (R.Y ++ R.C)⟩ := rfl
  rw [hB] at hb
  rcases body_run hb with ⟨h1, rfl⟩ | ⟨h1, f1, h2⟩
  · refine .inl ⟨h1, ?_⟩
    simp only [Option.some.injEq] at h; exact h.symm
  · refine .inr ⟨h1, ?_⟩
    have h2 := h2 f1 (Nat.le_refl _)
    simp only [LoopTest.round, List.nil_append] at h2
    obtain ⟨a1, x1, f2, h3⟩ := execG_append_inv' (loads_plain _ _) h2
    obtain ⟨a, x2, f3, h4⟩ := execG_append_inv' K.pY h3
    obtain ⟨e', m', rfl, hc⟩ := go_of K.pC h4
    exact ⟨a1, a, e', m', x1, x2, hc, h⟩

theorem step_both (x y d : Word) : x + d - (y + d) = x - y := by grind
theorem far_from (x y d o : Word) : x - y + d - o = x + d - (y + o) := by grind

/-- What holds where the rounds start: `nb` is one less than the bound, and the stores are apart from the next loads. -/
def Round.Start (R : Round) (e : Env) : Prop := R.nb.val e = R.N.val e - 1#32 ∧ ∀ l ∈ R.ls, R.far (e l.p - e R.s) = true

/-- What the loads and `Y` leave alone. -/
theorem start_A {R : Round} (K : R.Ok) {e a1 a : Env} {m : Mem} (h1 : goA G top m (loadsOf R.wd R.ls) (setL e R.c 1#32) = some a1) (h2 : goA G top m R.Y a1 = some a) :
    (∀ j, R.ptrs.has j = true → a j = e j) ∧ R.N.val a = R.N.val e ∧ R.nb.val a = R.nb.val e := by
  have keep : ∀ j, R.own.has j = false → R.xs.has j = false → (Stmt.writesL R.Y).has j = false → a j = e j := fun j j1 j2 j3 => by
    rw [goA_unwritten j3 h2, goA_unwritten (loads_writes _ _ (K.not_xs j2)) h1]; exact if_neg (K.not_own j1).1
  refine ⟨fun j hj => ?_, Operand.val_on fun j hj => ?_, Operand.val_on fun j hj => ?_⟩
  · obtain ⟨x1, x2, x3⟩ := K.ptr hj; exact keep j x1 x2 x3
  · obtain ⟨x1, x2, x3, -⟩ := K.bound (.inl hj); exact keep j x1 x2 x3
  · obtain ⟨x1, x2, x3, -⟩ := K.bound (.inr hj); exact keep j x1 x2 x3

/-- **The new loop.** From in front of `C` of a round on, with each `q` one step ahead of its `p`: the rounds `C`, then loads and `Y` of the next one, run, and what is left is `C` of the last round. -/
theorem loop_ok {R : Round} (K : R.Ok) : ∀ (f : Nat) {a b e' : Env} {m m' : Mem} {r}, (a R.i).ult (R.N.val a) = true → R.Start a → Besides R.own a b → (∀ l ∈ R.ls, b l.q = a l.p + R.d) →
    go G top R.C a m = some (e', m') → execG G P f top [.loop R.old] e' m' = some r →
    ∃ z zb mz e1, Runs G P top [.loop R.inner] b m (.exit 0, zb, mz) ∧ Besides R.own z zb ∧ go G top R.C z mz = some (e1, r.2.2) ∧ r = (.exit 0, setL e1 R.c 0#32, r.2.2) := by
  intro f
  induction f with
  | zero => intro a b e' m m' r _ _ _ _ _ h; simp [execG] at h
  | succ f ih =>
  intro a b e' m m' r hin hs hO hq hC h
  have ei : e' R.i = a R.i + 1#32 := by simpa using offs_ok (b := a R.i) K.oi hC (by simp)
  have ep : ∀ l ∈ R.ls, e' l.p = a l.p + R.d := fun l hl => by simpa using offs_ok (b := a l.p) (K.op l hl) hC (by simp)
  have es : e' R.s = a R.s + R.d := by simpa using offs_ok (b := a R.s) K.os_ hC (by simp)
  have kN : R.N.val e' = R.N.val a := Operand.val_on fun i hi => go_unwritten (K.bound (.inl hi)).2.2.2 hC
  have kb : R.nb.val e' = R.nb.val a := Operand.val_on fun i hi => go_unwritten (K.bound (.inr hi)).2.2.2 hC
  have bb : R.nb.val b = R.nb.val a := (Operand.val_on (hO.on fun i hi => (K.bound (.inr hi)).1)).symm
  have bi : b R.i = a R.i := (hO _ (K.ptr K.i_ptr).1).symm
  have lt : (b R.i).ult (R.nb.val b) = (e' R.i).ult (R.N.val e') := by
    rw [bi, bb, ei, kN, hs.1]
    generalize R.N.val a = n at *
    simp only [BitVec.ult, decide_eq_true_eq] at hin ⊢
    have h1 := n.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    congr 1
    refine propext ⟨fun h => ?_, fun h => ?_⟩ <;> omega
  rcases old_step K h with ⟨h1, rfl⟩ | ⟨h1, a1, a', e'', m'', hL, hY, hC', h'⟩
  · -- no round behind this one
    refine ⟨a, setL b R.c 0#32, m, e', ?_, hO.set K.c_own _, hC, rfl⟩
    obtain ⟨f0, h2⟩ := stop_test (G := G) (P := P) (top := top) (rest := nextsOf R.wd R.d R.ls ++ (R.C.take R.k ++ (R.Y ++ R.C.drop R.k))) (m := m) (n := R.nb) (e := b) (by rw [lt, h1])
    refine .of (f := f0 + 1) ?_
    simp only [execG]
    have h3 : execG G P f0 top R.inner b m = _ := h2 f0 (Nat.le_refl _)
    rw [h3]
  · -- `C` of this round, loads and `Y` of the next
    obtain ⟨kp, kN', kb'⟩ := start_A K hL hY
    have hs' : R.Start a' := ⟨by rw [kb', kN', kb, kN]; exact hs.1, fun l hl => by
      rw [kp _ (K.p_ptr hl), kp _ K.s_ptr, ep l hl, es, step_both]; exact hs.2 l hl⟩
    -- the loads find in front of `C` what they find behind it
    have sc : ∀ l ∈ R.ls, setL e' R.c 1#32 l.p = a l.p + R.d := fun l hl => by
      simp only [setL]; rw [if_neg (K.not_own (K.ptr (K.p_ptr hl)).1).1]; exact ep l hl
    obtain ⟨b1, x1, x2, x3, x4⟩ := nexts_ok (d := R.d) (m := m) (b := setL b R.c 1#32) K.xpq K.qs (fun l hl => by
        rw [sc l hl]; simp only [setL]; rw [if_neg (K.cq l hl)]; exact hq l hl)
      (fun l hl => by
        rw [sc l hl]
        refine stores_ok (b := a R.s) K.st (fun o' h' => ?_) hC (by simp)
        have := List.all_eq_true.mp (hs.2 l hl) o' h'
        rwa [far_from] at this) hL
    have o1 : Besides (R.own ||| R.xs) a b1 := fun j hj => by
      obtain ⟨j1, j2⟩ := or_has hj
      rw [x4 j (K.not_xs j2) (K.not_own j1).2]
      simp only [setL]; rw [if_neg (K.not_own j1).1]; exact hO j j1
    obtain ⟨b2, y1, y2, y3⟩ := go_off K.ownC o1 hC
    have o2 : Besides R.own a1 b2 := fun j hj => by
      by_cases hx : R.xs.has j = true
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (has_nameSet.mp hx)
        rw [y3 _ (by rw [LSet.has_or, hx, Bool.or_true]), x2 l hl]
      · have hx := Bool.eq_false_iff.mpr hx
        rw [goA_unwritten (loads_writes _ _ (K.not_xs hx)) hL, ← y2 j (by rw [LSet.has_or, hj, hx]; rfl)]
        exact if_neg (K.not_own hj).1
    obtain ⟨b3, z1, z2, z3⟩ := goA_off K.ownY o2 hY
    have hq' : ∀ l ∈ R.ls, b3 l.q = a' l.p + R.d := fun l hl => by
      rw [z3 _ (K.q_own hl), y3 _ (by rw [LSet.has_or, K.q_own hl]; rfl), x3 l hl, kp _ (K.p_ptr hl), ep l hl]
      simp only [setL]; rw [if_neg (K.cq l hl), hq l hl]
    obtain ⟨z, zb, mz, e1, w1, w2, w3, w4⟩ := ih (by rw [kp _ K.i_ptr, kN']; exact h1) hs' z2 hq' hC' h'
    refine ⟨z, zb, mz, e1, ?_, w2, w3, w4⟩
    have round : Runs G P top R.inner b m (.done, b3, m') :=
      runs_test (by rw [lt, h1]) ((runs_goA x1).append (runs_go (go_split K.pC K.up y1 z1)))
    obtain ⟨f1, v1⟩ := round
    obtain ⟨f2, v2⟩ := w1
    refine .of (f := f1 + f2 + 1) ?_
    simp only [execG]
    rw [v1 _ (by omega)]
    exact v2 _ (by omega)

/-- The loop with its first and last half round: it ends as the old one, except in `own`. -/
theorem new_ok {R : Round} (K : R.Ok) {f : Nat} {e : Env} {m : Mem} {r} (hs : R.Start e) (h : execG G P f top [.loop R.old] e m = some r) :
    r.1 = .exit 0 ∧ ∃ w, Runs G P top R.new e m (r.1, w, r.2.2) ∧ Besides R.own r.2.1 w := by
  cases f with
  | zero => simp [execG] at h
  | succ f =>
  have test : ∀ z, (e R.i).ult (R.N.val e) = z → (Rvalue.binary .isBelow (.loc R.i) R.N).evalG G e m top = some (bit z) := fun z hz => by
    simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, apply]; rw [show (Operand.loc R.i).val e = e R.i from rfl, hz]
  rcases old_step K h with ⟨h1, rfl⟩ | ⟨h1, a1, a, e', m', hL, hY, hC, h'⟩
  · refine ⟨rfl, setL e R.c 0#32, .asg (test _ h1) ?_, Besides.refl _ _⟩
    refine .of (f := 3) ?_
    show execG G P (2 + 1) top (.cond _ _ _ :: _) _ _ = _
    rw [cond_no (by simp [Operand.val, setL, bit])]
    simp only [execG, bit, Bool.false_eq_true, if_false]
  · obtain ⟨kp, kN, kb⟩ := start_A K hL hY
    obtain ⟨b, x1, x2, x3⟩ := firsts_ok (G := G) (top := top) (d := R.d) (m := m) (a := a) (b := a) K.qs K.qp fun _ _ => rfl
    obtain ⟨z, zb, mz, e1, w1, w2, w3, w4⟩ := loop_ok K f (b := b) (by rw [kp _ K.i_ptr, kN]; exact h1)
      ⟨by rw [kb, kN]; exact hs.1, fun l hl => by rw [kp _ (K.p_ptr hl), kp _ K.s_ptr]; exact hs.2 l hl⟩
      (fun j hj => (x3 j (K.not_own hj).2).symm) x2 hC h'
    obtain ⟨e2, y1, y2, -⟩ := go_off (S := R.own) (fun i hi => (or_has (K.ownC i hi)).1) w2 w3
    refine ⟨by rw [w4], e2, .asg (test _ h1) ?_, by rw [w4]; exact fun j hj => (if_neg (K.not_own hj).1).trans (y2 j hj)⟩
    have side : Runs G P top (loadsOf R.wd R.ls ++ (R.Y ++ (firstsOf R.d R.ls ++ (.block [.loop R.inner] :: R.C)))) (setL e R.c 1#32) m (.done, e2, r.2.2) :=
      (runs_goA hL).append ((runs_goA hY).append ((runs_goA x1).append (.block0 w1 (runs_go y1))))
    obtain ⟨f0, y⟩ := side
    refine .of (f := f0 + 2) ?_
    show execG G P (f0 + 1 + 1) top (.cond _ _ _ :: _) _ _ = _
    rw [cond_yes (by simp [Operand.val, setL, bit])]
    show (match execG G P (f0 + 1) top _ (setL e R.c 1#32) m with | some (.done, e', m') => execG G P (f0 + 1) top [.exit 0] e' m' | r => r) = _
    rw [y _ (by omega)]
    simp only [execG]
    rw [w4]

/-! ## The pass -/

def isMul : Stmt → Bool
  | .assign _ (.binary .multiply _ _) => true
  | _ => false

/-- How many statements behind the load go with it: up to the last multiplication of the straight assignments in front, whose result has to be waited for too. -/
def withLoad : List Stmt → Nat
  | .assign l rv :: r =>
    let k := withLoad r
    if k != 0 then k + 1 else if isMul (.assign l rv) then 1 else 0
  | _ => 0

/-- Where `Y` goes in `C`: behind as many ops as fit into the wait for the load. Further down, its result would share a register with what `C` computes from the
result before; further up, `x` would. Not between a test and its branch, nor between a store and the step of its address. -/
def placeOf (Y C : List Stmt) : Nat :=
  let first := ((List.range (C.length + 1)).find? fun j => upOk Y (C.drop j)).getD C.length
  let j := max first (min 3 C.length)
  match C.drop j with
  | .cond _ _ _ :: _ => if first < j then j - 1 else j
  | .assign l (.binary .add (.loc l') (.const _)) :: _ => if l = l' && 0 < j then
      match C.drop (j - 1) with
      | .store _ _ _ :: _ => j + 1
      | _ => j
    else j
  | _ => j

/-- The pointer that the stores go through. -/
def storeAt : List Stmt → Option Nat
  | .store _ (.loc s) _ :: _ => some s
  | _ :: r => storeAt r
  | [] => none

/-- How many statements straight code has. -/
def sizeL : List Stmt → Nat
  | .cond _ a b :: r => a.length + b.length + 1 + sizeL r
  | _ :: r => sizeL r + 1
  | [] => 0

/-- How the rounds of a loop overlap: how many loads go ahead, and whether they then wait until the word before has been read (`Fn.late`). -/
structure RoundWay where
  loads : Nat := 1
  late : Bool := false
  deriving Repr, DecidableEq

/-- What the new loop needs, besides what its text says. -/
structure RoundPlan where
  /-- For each load a local of its own, from which `Y` copies; none, if `Y` is what goes with the load. -/
  names : List Nat
  qs : List Nat
  nb : Operand
  t : Nat
  u : Nat
  /-- The length of `Y`. -/
  j : Nat

/-- How to make the rounds of a loop overlap, not trusted. `dead`: what is read behind the loop; the other locals that the loop doesn't name are free for the `q`, for `N - 1` and for the
words that the loads get if `C` reads them all through the round (then `Y` is the copies `x := …`). Below four rounds it is not worth it, nor in a long
round, whose code is there twice afterwards. Whether it gets shorter, the packer says (`Pack/RoundPick.lean`). -/
def planRound (dead : LSet) (locals c i : Nat) (N : Operand) (x : Nat) (w : RoundWay) (rest : List Stmt) (body : List Stmt) : Option RoundPlan :=
  let k := w.loads
  let used := dead ||| (LSet.one c ||| (LSet.one i ||| (N.uses ||| namesOf body)))
  let free := (List.range locals).reverse.filter fun l => !used.has l
  let few := match N with | .const n => Nat.blt n.toNat 4 | _ => false
  let m := if k = 1 then withLoad rest else 0
  let copies := k != 1 || w.late || (m == 0 && (namesOf rest).has x)
  let (qs, free) := (free.take k, free.drop k)
  let (names, free) := if copies then (free.take k, free.drop k) else ([], free)
  let (nb, free) : Option Operand × List Nat := match N, free with
    | .const n, free => (some (.const (n - 1#32)), free)
    | _, n' :: free => (some (.loc n'), free)
    | _, [] => (none, [])
  match few || Nat.blt 20 (sizeL rest) || Nat.blt qs.length k || (copies && Nat.blt names.length k), nb with
  | false, some nb => some { names, qs, nb, t := free.headD (qs.headD 0), u := if k = 1 then c else (free.drop 1).headD c, j := if copies then k else m }
  | _, _ => none

/-- `N - 1` where it needs a local. -/
def Round.less (R : Round) : List Stmt := match R.nb with
  | .loc n => [.assign n (.binary .subtract R.N (.const 1#32))]
  | .const _ => []

/-- `N - 1` is in `nb`, or `less` puts it there. -/
def Round.nbOk (R : Round) : Bool := match R.N, R.nb with
  | .const n, .const k => decide (k = n - 1#32)
  | N, .loc n => !N.uses.has n
  | _, _ => false

/-- `y := the stores at distance o are apart from the loads through p`. -/
def Round.check (R : Round) (o : Word) (p y : Nat) : List Stmt :=
  [.assign R.t (.binary .subtract (.loc p) (.loc R.s)), .assign R.t (.binary .add (.loc R.t) (.const (R.d - o - BitVec.ofNat 32 (sizeOf_ R.wd)))),
   .assign y (.binary .isBelow (.loc R.t) (.const (BitVec.ofNat 32 (2 ^ 32 - 2 * sizeOf_ R.wd + 1))))]

/-- The same for more loads, all in `u`. -/
def Round.checks (R : Round) (o : Word) : List Ld → List Stmt
  | [] => []
  | l :: r => R.check o l.p R.t ++ (.assign R.u (.binary .and (.loc R.u) (.loc R.t)) :: Round.checks R o r)

/-- The new loop. With two pointers a test in front decides: both step by the same, so their distance is the same in all rounds. `b`: the loop as it was. -/
def Round.code (R : Round) (b : List Stmt) : List Stmt :=
  R.less ++ if R.ls.all (fun l => !Nat.beq l.p R.s || R.far 0#32) then match R.ls.filter (fun l => !Nat.beq l.p R.s), R.os with
    | [], _ => R.new
    | _, [] => R.new
    | l :: r, [o] => R.check o l.p R.u ++ (R.checks o r ++ [.cond (.loc R.u) R.new [.loop b]])
    | _, _ => [.loop b]
  else [.loop b]

/-- Whether `code` is more than the loop as it was. -/
def Round.goes (R : Round) : Bool :=
  R.ls.all (fun l => !Nat.beq l.p R.s || R.far 0#32) && (R.ls.all (fun l => Nat.beq l.p R.s) || Nat.ble R.os.length 1)

/-- What `code` needs besides `ok`; `L`: read by the loop, `dead`: read behind it. -/
def Round.fits (R : Round) (L dead : LSet) : Bool :=
  R.ok && (R.nbOk && (Nat.beq (dead &&& R.own) 0 && (Nat.beq (R.nb.uses &&& L) 0 && (decide (R.t ≠ R.u) &&
  Nat.beq ((L ||| (R.N.uses ||| (R.nb.uses ||| (LSet.one R.s ||| nameSet (R.ls.map (·.p)))))) &&& (LSet.one R.u ||| LSet.one R.t)) 0))))

theorem far_test {wd : Width} {w : Word} : (w - BitVec.ofNat 32 (sizeOf_ wd)).ult (BitVec.ofNat 32 (2 ^ 32 - 2 * sizeOf_ wd + 1)) = farB wd w := by
  have h := w.isLt
  rw [Bool.eq_iff_iff]
  simp only [farB, BitVec.ult, decide_eq_true_eq, Bool.and_eq_true, Nat.ble_eq, BitVec.toNat_sub, BitVec.toNat_ofNat]
  cases wd <;> simp only [sizeOf_] <;> omega

theorem check_ok {R : Round} {o : Word} {p y : Nat} {e : Env} {m : Mem} :
    goA G top m (R.check o p y) e = some (setL (setL e R.t (e p - e R.s + (R.d - o - BitVec.ofNat 32 (sizeOf_ R.wd)))) y (bit (farB R.wd (e p - e R.s + R.d - o)))) := by
  rw [← far_test, show e p - e R.s + R.d - o - BitVec.ofNat 32 (sizeOf_ R.wd) = e p - e R.s + (R.d - o - BitVec.ofNat 32 (sizeOf_ R.wd)) from by grind]
  simp only [Round.check, goA, Rvalue.evalG, Rvalue.eval, canApplyB, if_true, apply, Operand.val]
  have : setL (setL e R.t (e p - e R.s)) R.t (setL e R.t (e p - e R.s) R.t + (R.d - o - BitVec.ofNat 32 (sizeOf_ R.wd))) =
      setL e R.t (e p - e R.s + (R.d - o - BitVec.ofNat 32 (sizeOf_ R.wd))) := by
    funext j; simp only [setL]; split <;> simp
  rw [this]; simp only [setL, if_true]

theorem checks_ok {R : Round} {o : Word} {m : Mem} (ht : R.t ≠ R.u) (hs : R.s ≠ R.t) (hsc : R.s ≠ R.u) : ∀ {ls : List Ld} {e : Env} {z : Bool}, (∀ l ∈ ls, l.p ≠ R.t ∧ l.p ≠ R.u) → e R.u = bit z →
    ∃ e1, goA G top m (R.checks o ls) e = some e1 ∧ e1 R.u = bit (z && ls.all fun l => farB R.wd (e l.p - e R.s + R.d - o)) ∧ Besides (LSet.one R.u ||| LSet.one R.t) e e1 := by
  intro ls
  induction ls with
  | nil => intro e z _ hz; exact ⟨e, rfl, by simpa using hz, Besides.refl _ _⟩
  | cons l r ih =>
    intro e z hp hz
    have me := List.mem_cons_self (a := l) (l := r)
    simp only [Round.checks, goA_append, check_ok, Option.bind_some, goA, Rvalue.evalG, Rvalue.eval, canApplyB, if_true]
    generalize hb : farB R.wd (e l.p - e R.s + R.d - o) = b
    generalize e l.p - e R.s + (R.d - o - BitVec.ofNat 32 (sizeOf_ R.wd)) = u
    have hv : apply .and ((Operand.loc R.u).val (setL (setL e R.t u) R.t (bit b))) ((Operand.loc R.t).val (setL (setL e R.t u) R.t (bit b))) = bit (z && b) := by
      simp only [Operand.val, setL, if_true]
      rw [if_neg (Ne.symm ht), if_neg (Ne.symm ht), hz]
      cases z <;> cases b <;> rfl
    rw [hv]
    have ne : ∀ j, j ≠ R.t → j ≠ R.u → setL (setL (setL e R.t u) R.t (bit b)) R.u (bit (z && b)) j = e j := fun j h1 h2 => by simp [setL, h1, h2]
    obtain ⟨e1, x1, x2, x3⟩ := ih (e := setL (setL (setL e R.t u) R.t (bit b)) R.u (bit (z && b))) (z := z && b) (fun l' h' => hp l' (List.mem_cons_of_mem _ h')) (by simp [setL])
    refine ⟨e1, x1, ?_, Besides.trans (fun j hj => ?_) x3⟩
    · rw [x2, List.all_cons, hb, Bool.and_assoc]
      congr 3
      rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
      constructor <;> intro h l' h' <;> have h := h l' h' <;> obtain ⟨p1, p2⟩ := hp l' (List.mem_cons_of_mem _ h') <;> rw [ne _ p1 p2, ne _ hs hsc] at * <;> exact h
    · obtain ⟨j1, j2⟩ := or_has hj
      exact (ne j (Ne.symm (one_ne j2)) (Ne.symm (one_ne j1))).symm

/-! ### The loads to the front

A round may load, compute, and load again. Then the loads first go to the front of the round, each into a local of its own, and behind them the copies to where the words are read. -/

/-- The first statement that `w` wants, in front of everything before it, as long as nothing there has to do with it. -/
def bring (w : Stmt → Bool) : List Stmt → Option (List Stmt)
  | [] => none
  | s :: r => if w s then some (s :: r) else match s, bring w r with
    | .assign l rl, some (.assign x rv :: r') => if l ≠ x ∧ rl.uses.has x = false ∧ rv.uses.has l = false then some (.assign x rv :: .assign l rl :: r') else none
    | _, _ => none

def arrange : List (Stmt → Bool) → List Stmt → List Stmt
  | [], ss => ss
  | w :: ws, ss => match bring w ss with
    | some (s :: r) => s :: arrange ws r
    | _ => ss

def loadsTo (x : Nat) : Stmt → Bool
  | .assign y (.load _ _) => Nat.beq y x
  | _ => false

def copies (x : Nat) : Stmt → Bool
  | .assign _ (.use (.loc y)) => Nat.beq y x
  | _ => false

/-- The next loads into locals of their own: `x := load p` is `n := load p; x := n`. -/
def ownNames (wd : Width) (ex : List LSet) (out : LSet) : List Nat → List Stmt → List Stmt
  | _, [] => []
  | ns, s :: r => match ns, s with
    | n :: ns', .assign x (.load w (.loc p)) =>
      if w = wd ∧ (Stmt.liveL 0 ex out r).has n = false then .assign n (.load w (.loc p)) :: .assign x (.use (.loc n)) :: ownNames wd ex out ns' r
      else s :: ownNames wd ex out ns r
    | _, _ => s :: ownNames wd ex out ns r

/-- The loads in front, each with its `q`, and the rest. -/
def takeLoads (wd : Width) : List Nat → List Stmt → List Ld × List Stmt
  | q :: qs, .assign x (.load w (.loc p)) :: r => if w = wd then let (ls, r') := takeLoads wd qs r; (⟨x, p, q⟩ :: ls, r') else ([], .assign x (.load w (.loc p)) :: r)
  | _, ss => ([], ss)

theorem takeLoads_eq (wd : Width) : ∀ (qs : List Nat) (ss : List Stmt), loadsOf wd (takeLoads wd qs ss).1 ++ (takeLoads wd qs ss).2 = ss := by
  intro qs
  induction qs with
  | nil => intro ss; unfold takeLoads; rfl
  | cons q qs ih =>
    intro ss
    unfold takeLoads
    split
    · next h1 => cases h1
                 split
                 · next h => subst h; simp only [loadsOf, List.map_cons, List.cons_append]; exact congrArg _ (ih _)
                 · rfl
    · rfl

/-- The round with its loads in front: `k` of them, each in a local of its own, if there are any in `names`. -/
def loadsFirst (wd : Width) (names : List Nat) (ex : List LSet) (out : LSet) (ss : List Stmt) : List Stmt :=
  arrange (names.map loadsTo ++ names.map copies) (ownNames wd ex out names ss)

/-- The round that a plan makes of the statements behind the test. -/
def planned (c i : Nat) (N : Operand) (wd : Width) (p : Nat) (L : RoundPlan) (body : List Stmt) : Option Round :=
  let T := takeLoads wd L.qs body
  let C := T.2.drop L.j
  let s := (storeAt C).getD p
  match offs p 0#32 C, stores wd s 0#32 C with
  | some d, some os => some { c, i, N, nb := L.nb, wd, ls := T.1, s, d, os, t := L.t, u := L.u, Y := T.2.take L.j, C, k := placeOf (T.2.take L.j) C }
  | _, _ => none

end Overlap
open Overlap

variable {G : Nat → Bool} {P : Program}

/-- What comes in the place of a loop, checked. `only`: for the counters and pointers of the loops to change, how the rounds overlap (`Pack/RoundPick.lean`). -/
def Stmt.roundCode (only : Nat → Nat → Option RoundWay) (n : Nat) (ex : List LSet) (out H : LSet) (b : List Stmt) : Option (List Stmt) := match b with
  | .assign c (.binary .isBelow (.loc i) N) :: .cond (.loc c') [] [.exit 1] :: .assign x (.load wd (.loc p)) :: rest =>
    if c' = c then match only i p with
      | none => none
      | some w => match planRound (ex.getD 0 0) n c i N x w rest (.assign x (.load wd (.loc p)) :: rest) with
        | none => none
        | some L => match planned c i N wd p L (loadsFirst wd L.names (H :: ex) H (.assign x (.load wd (.loc p)) :: rest)) with
          | none => none
          | some R => if (Nat.beq R.ls.length w.loads && R.goes) && R.fits (Stmt.live 0 ex out (.loop b)) (ex.getD 0 0) then some (R.code b) else none
    else none
  | _ => none

mutual
def Stmt.overlap (only : Nat → Nat → Option RoundWay) (n : Nat) (ex : List LSet) (out : LSet) : Stmt → List Stmt
  | .cond o a b => [.cond o (Stmt.overlapL only n ex out a) (Stmt.overlapL only n ex out b)]
  | .block b => [.block (Stmt.overlapL only n (out :: ex) out b)]
  | .loop b =>
    let H := loopHead fun H => Stmt.liveL 0 (H :: ex) H b
    match Stmt.roundCode only n ex out H b with
    | some r => r
    | none => [.loop (Stmt.overlapL only n (H :: ex) H b)]
  | s => [s]
def Stmt.overlapL (only : Nat → Nat → Option RoundWay) (n : Nat) (ex : List LSet) (out : LSet) : List Stmt → List Stmt
  | [] => []
  | s :: r => s.overlap only n ex (Stmt.liveL 0 ex out r) ++ Stmt.overlapL only n ex out r
end

/-- A loop: its function, its counter, the pointer of its first load, and how. -/
abbrev RoundAt := String × Nat × Nat × RoundWay

def Fn.overlap (L : List RoundAt) (f : Fn) : Fn :=
  f.keep { f with body := Stmt.overlapL (fun i p => (L.find? fun (n, j, q, _) => n == f.name && i == j && p == q).map (·.2.2.2)) f.locals [] 0 f.body }

/-! ### The pointers of the test

The test in front of the rounds computes with both pointers, and an `a` register can only be stepped and read through. So the test gets a copy `q`,
made where the pointer `p` gets its value: `q := rv; p := q`. -/

/-- The differences in `ss` that read `p` read `q`; `none`, if there are none. -/
def readCopy (q p : Nat) : List Stmt → Option (List Stmt)
  | .assign l rv :: r => if l = p ∨ l = q then none else match rv with
    | .binary .subtract (.loc a) (.loc b) =>
      if a = p ∨ b = p then some (.assign l (.binary .subtract (.loc (if a = p then q else a)) (.loc (if b = p then q else b))) :: (readCopy q p r).getD r)
      else (readCopy q p r).map (.assign l rv :: ·)
    | rv => (readCopy q p r).map (.assign l rv :: ·)
  | _ => none

/-- `qs`: the names for the copy, those that nobody uses first. -/
def apartHead (qs : List Nat) (ex : List LSet) (out : LSet) : List Stmt → List Stmt
  | .assign p rv :: r => match readCopy (2 ^ 32) p r with
    -- no local has that number: is there a test at all?
    | none => .assign p rv :: r
    | some _ =>
      let L := Stmt.liveL 0 ex out r
      match qs.findSome? fun q => if q = p ∨ L.has q = true ∨ Stmt.goesToL p r = false then none else (readCopy q p r).map fun r' => (q, r') with
      | some (q, r') => .assign q rv :: .assign p (.use (.loc q)) :: r'
      | none => .assign p rv :: r
  | ss => ss

mutual
def Stmt.apart (n : Nat) (qs : List Nat) (ex : List LSet) (out : LSet) : Stmt → Stmt
  | .cond o a b => .cond o (joinName n (2 ^ n - 1) ex out (Stmt.apartL n qs ex out a)) (joinName n (2 ^ n - 1) ex out (Stmt.apartL n qs ex out b))
  | .block b => .block (joinName n (2 ^ n - 1) (out :: ex) out (Stmt.apartL n qs (out :: ex) out b))
  | .loop b => let H := loopHead fun H => Stmt.liveL 0 (H :: ex) H b; .loop (joinName n (2 ^ n - 1) (H :: ex) H (Stmt.apartL n qs (H :: ex) H b))
  | s => s
def Stmt.apartL (n : Nat) (qs : List Nat) (ex : List LSet) (out : LSet) : List Stmt → List Stmt
  | [] => []
  | s :: r => apartHead qs ex out (s.apart n qs ex (Stmt.liveL 0 ex out r) :: Stmt.apartL n qs ex out r)
end

def Fn.apart (f : Fn) : Fn :=
  let used := Stmt.readsL f.body ||| Stmt.writesL f.body
  let (a, b) := ((List.range f.locals).drop f.params).partition fun l => !used.has l
  f.keep { f with body := joinName f.params (2 ^ f.params - 1) [] 0 (Stmt.apartL f.params (a ++ b) [] 0 f.body) }

/-! ### Loads as late as they can

`n := load q; q += d; …; x := n`, where `n` only waits until `x` has been read: the load can wait instead, and `x` gets the word from it. On the machine the
word comes three bundles behind its load, so that in a short round the statements at the front of the next one take the time. -/

/-- The load of `q` and its step go down to `x := n`. Only straight assignments that have to do with neither are in between. -/
def lateTo (ex : List LSet) (out : LSet) (n q : Nat) (wd : Width) (d : Word) : List Stmt → Option (List Stmt)
  | .assign x rv :: r =>
    if rv = .use (.loc n) then
      if x ≠ q ∧ (Stmt.liveL 0 ex out r).has n = false then some (.assign x (.load wd (.loc q)) :: .assign q (.binary .add (.loc q) (.const d)) :: r) else none
    else if x ≠ n ∧ x ≠ q ∧ rv.uses.has n = false ∧ rv.uses.has q = false then (lateTo ex out n q wd d r).map (.assign x rv :: ·) else none
  | _ => none

def lateHead (ex : List LSet) (out : LSet) : List Stmt → List Stmt
  | .assign n (.load wd (.loc q)) :: .assign q' (.binary .add (.loc q'') (.const d)) :: r =>
    if q' = q ∧ q'' = q ∧ n ≠ q then (lateTo ex out n q wd d r).getD (.assign n (.load wd (.loc q)) :: .assign q' (.binary .add (.loc q'') (.const d)) :: r)
    else .assign n (.load wd (.loc q)) :: .assign q' (.binary .add (.loc q'') (.const d)) :: r
  | ss => ss

mutual
def Stmt.late (ex : List LSet) (out : LSet) : Stmt → Stmt
  | .cond o a b => .cond o (Stmt.lateL ex out a) (Stmt.lateL ex out b)
  | .block b => .block (Stmt.lateL (out :: ex) out b)
  | .loop b => let H := loopHead fun H => Stmt.liveL 0 (H :: ex) H b; .loop (Stmt.lateL (H :: ex) H b)
  | s => s
def Stmt.lateL (ex : List LSet) (out : LSet) : List Stmt → List Stmt
  | [] => []
  | s :: r => lateHead ex out (s.late ex (Stmt.liveL 0 ex out r) :: Stmt.lateL ex out r)
end

/-- In the functions with a loop that asks for it: its loads are `late`. -/
def Fn.late (L : List RoundAt) (f : Fn) : Fn :=
  f.keep { f with body := if L.any (fun (n, _, _, w) => n == f.name && w.late) then Stmt.lateL [] 0 f.body else f.body }

/-- The rounds of these loops overlap; the known start of a counter then decides the test in front (`simp`). -/
def Program.roundsBy (L : List RoundAt) (P : Program) : Program := ((Program.dce 16 (Program.simp (P.map (Fn.overlap L)))).map Fn.apart).map (Fn.late L)

/-- The ways to change a loop: counter, pointer, way, and the loop before and after. -/
def Stmt.roundWays (n : Nat) (ex : List LSet) (out H : LSet) (b : List Stmt) : List (Nat × Nat × RoundWay × List Stmt × List Stmt) := match b with
  | .assign _ (.binary _ (.loc i) _) :: _ :: .assign _ (.load _ (.loc p)) :: _ =>
    [{}, { late := true }, { loads := 2 }, { loads := 2, late := true }].filterMap fun w => (Stmt.roundCode (fun _ _ => some w) n ex out H b).map fun r => (i, p, w, [.loop b], r)
  | _ => []

mutual
/-- The loops that could change. -/
def Stmt.roundsOf (n : Nat) (ex : List LSet) (out : LSet) : Stmt → List (Nat × Nat × RoundWay × List Stmt × List Stmt)
  | .cond _ a b => Stmt.roundsOfL n ex out a ++ Stmt.roundsOfL n ex out b
  | .block b => Stmt.roundsOfL n (out :: ex) out b
  | .loop b =>
    let H := loopHead fun H => Stmt.liveL 0 (H :: ex) H b
    match Stmt.roundWays n ex out H b with
    | [] => Stmt.roundsOfL n (H :: ex) H b
    | ws => ws
  | _ => []
def Stmt.roundsOfL (n : Nat) (ex : List LSet) (out : LSet) : List Stmt → List (Nat × Nat × RoundWay × List Stmt × List Stmt)
  | [] => []
  | s :: r => s.roundsOf n ex (Stmt.liveL 0 ex out r) ++ Stmt.roundsOfL n ex out r
end

theorem round_sim {R : Round} {ex : List LSet} {out : LSet} {b : List Stmt} (hb : SimL G P ex out (Stmt.live 0 ex out (.loop b)) [.loop b] [.loop R.old])
    (hk : R.fits (Stmt.live 0 ex out (.loop b)) (ex.getD 0 0) = true) : SimL G P ex out (Stmt.live 0 ex out (.loop b)) [.loop b] (R.code b) := by
  simp only [Round.fits, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨hk, hnb, hdead, hn, htc, hfree⟩ := hk
  have K := Round.ok_spec hk
  have fr : ∀ {j}, ((Stmt.live 0 ex out (.loop b)).has j = true ∨ R.N.uses.has j = true ∨ R.nb.uses.has j = true ∨ R.s = j ∨ (nameSet (R.ls.map (·.p))).has j = true) →
      (LSet.one R.u ||| LSet.one R.t).has j = false := fun {j} hj => and_free hfree (by
    simp only [LSet.has_or, Bool.or_eq_true, LSet.has_one, decide_eq_true_eq]; exact hj)
  have ps : ∀ l ∈ R.ls, l.p ≠ R.t ∧ l.p ≠ R.u := fun l hl => by
    obtain ⟨h1, h2⟩ := or_has (fr (j := l.p) (.inr (.inr (.inr (.inr (has_nameSet.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)))))))
    exact ⟨Ne.symm (one_ne h2), Ne.symm (one_ne h1)⟩
  have hsf := fr (j := R.s) (.inr (.inr (.inr (.inl rfl))))
  have hst : R.s ≠ R.t := Ne.symm (one_ne (or_has hsf).2)
  have hsc : R.s ≠ R.u := Ne.symm (one_ne (or_has hsf).1)
  intro f top e e' m r hA h
  -- with `N - 1` in place
  have pre : ∃ e2, AgreeOn (Stmt.live 0 ex out (.loop b)) e2 e ∧ R.nb.val e2 = R.N.val e2 - 1#32 ∧
      ∀ ss x, Runs G P top ss e2 m x → Runs G P top (R.less ++ ss) e' m x := by
    unfold Round.nbOk at hnb
    unfold Round.less
    split at hnb
    · next n k h1 h2 =>
      rw [h2, h1]
      exact ⟨e', hA, of_decide_eq_true hnb, fun ss x h => h⟩
    · next n h2 =>
      rw [h2] at hn ⊢
      simp only [Bool.not_eq_true'] at hnb
      refine ⟨setL e' n (R.N.val e' - 1#32), fun i hi => ?_, ?_, fun ss x h => .asg (by simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, apply]; rfl) h⟩
      · have hin : i ≠ n := fun hin => by
          subst hin
          have := and_free (S := (Operand.loc i).uses) hn (i := i) (by simp [Operand.uses, LSet.has_one])
          rw [this] at hi; cases hi
        rw [show setL e' n (R.N.val e' - 1#32) i = e' i from if_neg hin]; exact hA i hi
      · rw [Operand.val_set hnb]; simp [Operand.val, setL]
    · cases hnb
  obtain ⟨e2, h2, h3, h4⟩ := pre
  have same : ∀ {e3}, Besides (LSet.one R.u ||| LSet.one R.t) e2 e3 → AgreeOn (Stmt.live 0 ex out (.loop b)) e3 e := fun h5 i hi => (h5 i (fr (.inl hi))).symm.trans (h2 i hi)
  -- where the stores are apart from the loads, the new loop does what the old one does
  have done : ∀ e3, Besides (LSet.one R.u ||| LSet.one R.t) e2 e3 → (∀ l ∈ R.ls, R.far (e2 l.p - e2 R.s) = true) →
      ∃ e1, Runs G P top R.new e3 m (r.1, e1, r.2.2) ∧ AgreeOn (endLive ex out r.1) e1 r.2.1 := by
    intro e3 h5 h7
    obtain ⟨e1, ⟨f1, x1⟩, x2⟩ := hb f top e e3 m r (same h5) h
    have hN : R.N.val e3 = R.N.val e2 := (Operand.val_on (h5.on fun i hi => fr (.inr (.inl hi)))).symm
    have hnb' : R.nb.val e3 = R.nb.val e2 := (Operand.val_on (h5.on fun i hi => fr (.inr (.inr (.inl hi))))).symm
    obtain ⟨h8, w, h9, h10⟩ := new_ok K ⟨by rw [hN, hnb']; exact h3, fun l hl => by
      rw [← h5 l.p (fr (.inr (.inr (.inr (.inr (has_nameSet.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩))))))), ← h5 R.s hsf]; exact h7 l hl⟩ (x1 f1 (Nat.le_refl _))
    refine ⟨_, h9, fun i hi => ?_⟩
    rw [← x2 i hi]
    refine (h10 i ?_).symm
    dsimp only at h8
    rw [h8] at hi
    exact and_free hdead hi
  have keep : ∀ e3, Besides (LSet.one R.u ||| LSet.one R.t) e2 e3 → ∃ e1, Runs G P top [.loop b] e3 m (r.1, e1, r.2.2) ∧ AgreeOn (endLive ex out r.1) e1 r.2.1 := fun e3 h5 => by
    obtain ⟨e1, x1, x2⟩ := SimL.refl ex out [.loop b] f top e e3 m r (same h5) h
    exact ⟨e1, x1, x2⟩
  unfold Round.code
  split
  · next hall =>
    have near : ∀ l ∈ R.ls, l.p = R.s → R.far (e2 l.p - e2 R.s) = true := fun l hl hp => by
      have := List.all_eq_true.mp hall l hl
      rw [hp, BitVec.sub_self]
      simpa [hp] using this
    split
    · next hf =>
      obtain ⟨e1, x1, x2⟩ := done e2 (Besides.refl _ _) fun l hl => near l hl (by
        have := List.filter_eq_nil_iff.mp hf l hl
        simpa using this)
      exact ⟨e1, h4 _ _ x1, x2⟩
    · next ho0 _ =>
      obtain ⟨e1, x1, x2⟩ := done e2 (Besides.refl _ _) fun l _ => by unfold Round.far; rw [ho0]; rfl
      exact ⟨e1, h4 _ _ x1, x2⟩
    · next l r' o hf ho1 =>
      have mem : ∀ l' ∈ l :: r', l' ∈ R.ls := fun l' h' => (List.mem_filter.mp (hf ▸ h')).1
      have hfe : ∀ l' : Ld, R.far (e2 l'.p - e2 R.s) = farB R.wd (e2 l'.p - e2 R.s + R.d - o) := fun l' => by unfold Round.far; rw [ho1]; simp
      have g1 := check_ok (R := R) (G := G) (top := top) (o := o) (p := l.p) (y := R.u) (e := e2) (m := m)
      generalize hu : setL (setL e2 R.t _) R.u _ = e3 at g1
      have o3 : Besides (LSet.one R.u ||| LSet.one R.t) e2 e3 := by
        rw [← hu]
        exact ((Besides.refl _ _).set (by simp [LSet.has_or, LSet.has_one]) _).set (by simp [LSet.has_or, LSet.has_one]) _
      obtain ⟨e4, g2, g3, g4⟩ := checks_ok (G := G) (top := top) (o := o) (m := m) htc hst hsc (ls := r') (e := e3) (z := farB R.wd (e2 l.p - e2 R.s + R.d - o))
        (fun l' h' => ps l' (mem l' (List.mem_cons_of_mem _ h'))) (by rw [← hu]; simp [setL])
      have o4 := o3.trans g4
      have hall' : (farB R.wd (e2 l.p - e2 R.s + R.d - o) && r'.all fun (l : Ld) => farB R.wd (e3 l.p - e3 R.s + R.d - o)) = (l :: r').all fun (l : Ld) => R.far (e2 l.p - e2 R.s) := by
        rw [List.all_cons, hfe]
        congr 1
        have e5 : ∀ l' ∈ r', farB R.wd (e3 l'.p - e3 R.s + R.d - o) = R.far (e2 l'.p - e2 R.s) := fun l' h' => by
          rw [hfe, o3 l'.p (fr (.inr (.inr (.inr (.inr (has_nameSet.mpr (List.mem_map.mpr ⟨l', mem l' (List.mem_cons_of_mem _ h'), rfl⟩))))))), o3 R.s hsf]
        rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
        exact ⟨fun h l' h' => by rw [← e5 l' h']; exact h l' h', fun h l' h' => by rw [e5 l' h']; exact h l' h'⟩
      rw [hall'] at g3
      have run : ∀ x, Runs G P top [.cond (.loc R.u) R.new [.loop b]] e4 m x →
          Runs G P top (R.less ++ (R.check o l.p R.u ++ (R.checks o r' ++ [.cond (.loc R.u) R.new [.loop b]]))) e' m x := fun x hx =>
        h4 _ _ ((runs_goA g1).append ((runs_goA g2).append hx))
      cases hz : (l :: r').all fun (l : Ld) => R.far (e2 l.p - e2 R.s) with
      | true =>
        obtain ⟨e1, x1, x2⟩ := done e4 o4 fun l' hl' => by
          by_cases hp : l'.p = R.s
          · exact near l' hl' hp
          · exact List.all_eq_true.mp hz l' (hf ▸ List.mem_filter.mpr ⟨hl', by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr fun h => hp (Nat.eq_of_beq_eq_true h)⟩)
        exact ⟨e1, run _ (cond_runs (fun _ => x1) fun h0 => by simp [Operand.val, g3, hz, bit] at h0), x2⟩
      | false =>
        obtain ⟨e1, x1, x2⟩ := keep e4 o4
        exact ⟨e1, run _ (cond_runs (fun h0 => by simp [Operand.val, g3, hz, bit] at h0) fun _ => x1), x2⟩
    · obtain ⟨e1, x1, x2⟩ := keep e2 (Besides.refl _ _)
      exact ⟨e1, h4 _ _ x1, x2⟩
  · obtain ⟨e1, x1, x2⟩ := keep e2 (Besides.refl _ _)
    exact ⟨e1, h4 _ _ x1, x2⟩

theorem apart_one {x x' p : Nat} {wd : Width} {ex : List LSet} {K : LSet} (h : K.has x' = false) :
    SimL G P ex K (Stmt.live 0 ex K (.assign x (.load wd (.loc p)))) [.assign x (.load wd (.loc p))] [.assign x' (.load wd (.loc p)), .assign x (.use (.loc x'))] := by
  intro f top e e' m r hA hr
  obtain ⟨e1, ⟨f1, x1⟩, x2⟩ := SimL.refl ex K [.assign x (.load wd (.loc p))] f top e e' m r hA hr
  have x1 := x1 (f1 + 1) (by omega)
  simp only [execG] at x1
  cases hv : (Rvalue.load wd (.loc p)).evalG G e' m top with
  | none => rw [hv] at x1; cases x1
  | some v =>
    rw [hv] at x1
    have x1 := execG_nil x1
    refine ⟨setL (setL e' x' v) x v, ?_, fun i hi => ?_⟩
    · rw [Prod.ext_iff] at x1
      obtain ⟨y1, y2⟩ := x1
      rw [Prod.ext_iff] at y2
      dsimp only at y1 y2
      rw [y1, y2.2]
      exact .asg hv (.asg (by simp [Rvalue.evalG, Rvalue.eval, Operand.val, setL]) (.of (f := 1) rfl))
    · rw [← x2 i hi]
      rw [Prod.ext_iff] at x1
      obtain ⟨y1, y2⟩ := x1
      rw [Prod.ext_iff] at y2
      dsimp only at y1 y2
      rw [y1] at hi
      rw [y2.1]
      have : i ≠ x' := fun hi' => by rw [hi'] at hi; simp only [endLive] at hi; rw [h] at hi; cases hi
      simp only [setL]; split
      · rfl
      · simp

theorem ownNames_sim (wd : Width) (ex : List LSet) (out : LSet) : ∀ (ss : List Stmt) (ns : List Nat), SimL G P ex out (Stmt.liveL 0 ex out ss) ss (ownNames wd ex out ns ss)
  | [], ns => SimL.refl ex out _
  | s :: r, ns => by
    unfold ownNames
    split
    · next n ns' x w p =>
      split
      · next h => exact .cons (s' := [_, _]) (apart_one h.2) (ownNames_sim wd ex out r ns')
      · exact .cons (s' := [_]) (SimL.refl ex _ [_]) (ownNames_sim wd ex out r _)
    · exact .cons (s' := [s]) (SimL.refl ex _ [s]) (ownNames_sim wd ex out r ns)

theorem bring_runs {w : Stmt → Bool} {top : Nat} {m : Nat → Half} {x : Res × (Nat → Word) × (Nat → Half)} : ∀ {ss out : List Stmt} {e : Nat → Word},
    bring w ss = some out → Runs G P top ss e m x → Runs G P top out e m x := by
  intro ss
  induction ss with
  | nil => intro out e h _; cases h
  | cons s r ih =>
    intro out e h hr
    unfold bring at h
    split at h
    · cases h; exact hr
    · split at h
      · next l rl y rv r' hb _ =>
        split at h
        · next hc =>
          obtain ⟨h1, h2, h3⟩ := hc
          cases h
          obtain ⟨f, hr⟩ := hr
          have hr := hr (f + 1) (by omega)
          simp only [execG] at hr
          cases hl : rl.evalG G e m top with
          | none => rw [hl] at hr; cases hr
          | some v =>
          rw [hl] at hr
          obtain ⟨f1, hr⟩ := ih hb (.of hr)
          have hr := hr (f1 + 1) (by omega)
          simp only [execG, Rvalue.evalG_set h3] at hr
          cases hv : rv.evalG G e m top with
          | none => rw [hv] at hr; cases hr
          | some u =>
          rw [hv] at hr
          refine .asg hv (.asg (v := v) (by rw [Rvalue.evalG_set h2]; exact hl) (.of (f := f1) ?_))
          dsimp only at hr; rw [setL_comm h1] at hr; exact hr
        · cases h
      · cases h

theorem arrange_runs {top : Nat} : ∀ {ws : List (Stmt → Bool)} {ss : List Stmt} {e : Nat → Word} {m : Nat → Half} {x : Res × (Nat → Word) × (Nat → Half)},
    Runs G P top ss e m x → Runs G P top (arrange ws ss) e m x := by
  intro ws
  induction ws with
  | nil => intro ss e m x h; exact h
  | cons w ws ih =>
    intro ss e m x h
    unfold arrange
    split
    · next s r hb =>
      obtain ⟨f, h1⟩ := bring_runs hb h
      rcases execG_cons (h1 f (Nat.le_refl _)) with ⟨e1, m1, h2, f', -, h3⟩ | ⟨h2, h3⟩
      · exact (Runs.of h2).append (ys := arrange ws r) (ih (.of h3))
      · exact (Runs.of h2).early (ys := arrange ws r) h3
    · exact h

theorem loadsFirst_sim (wd : Width) (names : List Nat) (ex : List LSet) (out : LSet) (ss : List Stmt) :
    SimL G P ex out (Stmt.liveL 0 ex out ss) ss (loadsFirst wd names ex out ss) := (ownNames_sim wd ex out ss names).exact arrange_runs

theorem behind_two {s1 s2 : Stmt} {b b' : List Stmt} {ex : List LSet} {out : LSet} (h : SimL G P ex out (Stmt.liveL 0 ex out b) b b') :
    SimL G P ex out (Stmt.liveL 0 ex out (s1 :: s2 :: b)) (s1 :: s2 :: b) (s1 :: s2 :: b') :=
  .cons (s' := [s1]) (SimL.refl ex _ [s1]) (.cons (s' := [s2]) (SimL.refl ex _ [s2]) h)

theorem planned_old {c i : Nat} {N : Operand} {wd : Width} {p : Nat} {L : RoundPlan} {body : List Stmt} {R : Round} (h : planned c i N wd p L body = some R) :
    R.old = .assign c (.binary .isBelow (.loc i) N) :: .cond (.loc c) [] [.exit 1] :: body := by
  unfold planned at h
  dsimp only at h
  split at h
  · cases h
    simp only [Round.old, Round.test, List.take_append_drop, takeLoads_eq, List.cons_append, List.nil_append]
  · cases h

theorem roundCode_ok {only : Nat → Nat → Option RoundWay} {n : Nat} {ex : List LSet} {out : LSet} {b r : List Stmt}
    (h : Stmt.roundCode only n ex out (loopHead fun H => Stmt.liveL 0 (H :: ex) H b) b = some r) : SimL G P ex out (Stmt.live 0 ex out (.loop b)) [.loop b] r := by
  revert h
  generalize hH : (loopHead fun H => Stmt.liveL 0 (H :: ex) H b) = H
  intro h
  unfold Stmt.roundCode at h
  split at h
  · next c i N c' x wd p rest =>
    split at h
    · next hc =>
      subst hc
      split at h
      · cases h
      · next k _ =>
        split at h
        · cases h
        · next L _ =>
          split at h
          · cases h
          · next R hR =>
            split at h
            · next hk =>
              rw [Bool.and_eq_true] at hk
              cases h
              have h1 := SimL.loop (out := out) (loopHead_closed 0 ex _) (behind_two (s1 := .assign c' (.binary .isBelow (.loc i) N)) (s2 := .cond (.loc c') [] [.exit 1])
                (loadsFirst_sim (G := G) (P := P) wd L.names _ _ (.assign x (.load wd (.loc p)) :: rest)))
              rw [hH] at h1
              refine round_sim ?_ hk.2
              rw [planned_old hR]
              show SimL G P ex out (loopHead fun H => Stmt.liveL 0 (H :: ex) H _) _ _
              rw [hH]; exact h1
            · cases h
    · cases h
  · cases h

mutual
theorem overlap_sim (only : Nat → Nat → Option RoundWay) (n : Nat) : ∀ (s : Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (s.live 0 ex out) [s] (s.overlap only n ex out)
  | .cond _ a b, ex, out => .cond (overlapL_sim only n a ex out) (overlapL_sim only n b ex out)
  | .block b, ex, out => .block (overlapL_sim only n b (out :: ex) out)
  | .loop b, ex, out => by
    unfold Stmt.overlap
    dsimp only
    split
    · next r h => exact roundCode_ok h
    · exact .loop (loopHead_closed 0 ex b) (overlapL_sim only n b _ _)
  | .assign l rv, ex, out => SimL.refl ex out [.assign l rv]
  | .store w p v, ex, out => SimL.refl ex out [.store w p v]
  | .call l f args, ex, out => SimL.refl ex out [.call l f args]
  | .exit d, ex, out => SimL.refl ex out [.exit d]
  | .ret o, ex, out => SimL.refl ex out [.ret o]
  | .abort, ex, out => SimL.refl ex out [.abort]
theorem overlapL_sim (only : Nat → Nat → Option RoundWay) (n : Nat) : ∀ (ss : List Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (Stmt.liveL 0 ex out ss) ss (Stmt.overlapL only n ex out ss)
  | [], ex, out => SimL.refl ex out _
  | s :: r, ex, out => .cons (overlap_sim only n s ex _) (overlapL_sim only n r ex out)
end

theorem readCopy_ok {top q p : Nat} : ∀ {ss out : List Stmt} {e : Nat → Word} {m : Nat → Half} {x : Res × (Nat → Word) × (Nat → Half)},
    readCopy q p ss = some out → e q = e p → Runs G P top ss e m x → Runs G P top out e m x := by
  intro ss
  induction ss with
  | nil => intro out e m x h; cases h
  | cons s r ih =>
    intro out e m x h he hx
    unfold readCopy at h
    split at h
    · next l rv r' heq =>
      cases heq
      split at h
      · cases h
      · next hl =>
        obtain ⟨h1, h2⟩ := not_or.mp hl
        have keep : ∀ out, (readCopy q p r).map (.assign l rv :: ·) = some out → Runs G P top out e m x := by
          intro out h
          obtain ⟨r2, h3, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨f0, hx⟩ := hx
          have hx := hx (f0 + 1) (by omega)
          simp only [execG] at hx
          cases hv : rv.evalG G e m top with
          | none => rw [hv] at hx; cases hx
          | some v =>
            rw [hv] at hx
            exact .asg hv (ih h3 (by simp [setL, Ne.symm h1, Ne.symm h2, he]) (.of hx))
        split at h
        · next a b =>
          split at h
          · cases h
            obtain ⟨f0, hx⟩ := hx
            have hx := hx (f0 + 1) (by omega)
            have ha : e (if a = p then q else a) = e a := by split <;> simp_all
            have hb : e (if b = p then q else b) = e b := by split <;> simp_all
            simp only [execG, Rvalue.evalG, Rvalue.eval, Operand.val] at hx
            refine .asg (v := e a - e b) (by simp only [Rvalue.evalG, Rvalue.eval, Operand.val, ha, hb]; exact rfl) ?_
            cases hr : readCopy q p r with
            | none => exact .of hx
            | some r2 => exact ih hr (by simp [setL, Ne.symm h1, Ne.symm h2, he]) (.of hx)
          · exact keep _ h
        · exact keep _ h
    · cases h

theorem apartHead_sim (qs : List Nat) (ex : List LSet) (out : LSet) (ss : List Stmt) : SimL G P ex out (Stmt.liveL 0 ex out ss) ss (apartHead qs ex out ss) := by
  unfold apartHead
  split
  · next p rv r =>
    split
    · exact SimL.refl ex out _
    · dsimp only
      split
      · next q r' h =>
        obtain ⟨q', _, h⟩ := List.exists_of_findSome?_eq_some h
        split at h
        · cases h
        · next hc =>
          obtain ⟨r2, h3, h4⟩ := Option.map_eq_some_iff.mp h
          cases h4
          simp only [not_or, Bool.not_eq_true] at hc
          obtain ⟨h1, h2, -⟩ := hc
          intro f top e e' m x hA hx
          obtain ⟨e1, ⟨f1, x1⟩, x2⟩ := SimL.refl ex out _ f top e e' m x hA hx
          have x1 := x1 (f1 + 1) (by omega)
          simp only [execG] at x1
          cases hv : rv.evalG G e' m top with
          | none => rw [hv] at x1; cases x1
          | some v =>
            rw [hv] at x1
            have hag : AgreeOn (Stmt.liveL 0 ex out r) (setL (setL e' q v) p v) (setL e' p v) := fun i hi => by
              have : i ≠ q := by rintro rfl; rw [h2] at hi; cases hi
              simp [setL, this]
            obtain ⟨e2, y1, y2⟩ := SimL.refl ex out r _ top _ _ m _ hag x1
            refine ⟨e2, .asg hv (.asg (by simp [Rvalue.evalG, Rvalue.eval, Operand.val, setL]) (readCopy_ok h3 (by simp [setL]) y1)), fun i hi => ?_⟩
            exact (y2 i hi).trans (x2 i hi)
      · exact SimL.refl ex out _
  · exact SimL.refl ex out _

mutual
theorem copies_sim (n : Nat) (qs : List Nat) : ∀ (s : Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (s.live 0 ex out) [s] [s.apart n qs ex out]
  | .cond _ a b, ex, out => .cond ((copiesL_sim n qs a ex out).trans (joinName_sim n _ ex out _)) ((copiesL_sim n qs b ex out).trans (joinName_sim n _ ex out _))
  | .block b, ex, out => .block ((copiesL_sim n qs b (out :: ex) out).trans (joinName_sim n _ _ out _))
  | .loop b, ex, _ => .loop (loopHead_closed 0 ex b) ((copiesL_sim n qs b _ _).trans (joinName_sim n _ _ _ _))
  | .assign l rv, ex, out => SimL.refl ex out [.assign l rv]
  | .store w p v, ex, out => SimL.refl ex out [.store w p v]
  | .call l f args, ex, out => SimL.refl ex out [.call l f args]
  | .exit d, ex, out => SimL.refl ex out [.exit d]
  | .ret o, ex, out => SimL.refl ex out [.ret o]
  | .abort, ex, out => SimL.refl ex out [.abort]
theorem copiesL_sim (n : Nat) (qs : List Nat) : ∀ (ss : List Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (Stmt.liveL 0 ex out ss) ss (Stmt.apartL n qs ex out ss)
  | [], ex, out => SimL.refl ex out _
  | s :: r, ex, out => SimL.trans (SimL.cons (s' := [_]) (copies_sim n qs s ex _) (copiesL_sim n qs r ex out)) (apartHead_sim qs ex out _)
end

theorem lateTo_ok {ex : List LSet} {out : LSet} {n q : Nat} {wd : Width} {d v : Word} {top : Nat} (hnq : n ≠ q) : ∀ {ss ss' : List Stmt} {e : Nat → Word} {m : Nat → Half}
    {x : Res × (Nat → Word) × (Nat → Half)}, lateTo ex out n q wd d ss = some ss' → (Rvalue.load wd (.loc q)).evalG G e m top = some v →
    Runs G P top ss (setL (setL e n v) q (e q + d)) m x → ∃ e1, Runs G P top ss' e m (x.1, e1, x.2.2) ∧ AgreeOn (endLive ex out x.1) e1 x.2.1 := by
  intro ss
  induction ss with
  | nil => intro ss' e m x h; cases h
  | cons s r ih =>
    intro ss' e m x h hv hx
    unfold lateTo at h
    split at h
    · next y rv r' heq =>
      cases heq
      obtain ⟨f0, hx⟩ := hx
      have hx := hx (f0 + 1) (by omega)
      split at h
      · next hu =>
        subst hu
        split at h
        · next hc =>
          obtain ⟨h1, h2⟩ := hc
          cases h
          simp only [execG, Rvalue.evalG, Rvalue.eval, Operand.val, setL, if_neg hnq, if_true] at hx
          have hag : AgreeOn (Stmt.liveL 0 ex out r) (setL (setL e y v) q (e q + d)) (setL (setL (setL e n v) q (e q + d)) y v) := fun i hi => by
            have : i ≠ n := by rintro rfl; rw [h2] at hi; cases hi
            simp only [setL, if_neg this]
            split <;> split <;> simp_all
          obtain ⟨e2, y1, y2⟩ := SimL.refl ex out r _ top _ _ m _ hag hx
          exact ⟨e2, .asg hv (.asg (v := e q + d) (by simp [Rvalue.evalG, Rvalue.eval, Operand.val, setL, canApplyB, apply, Ne.symm h1]) y1), y2⟩
        · cases h
      · split at h
        · next hc =>
          obtain ⟨h1, h2, h3, h4⟩ := hc
          obtain ⟨r2, h5, rfl⟩ := Option.map_eq_some_iff.mp h
          simp only [execG, Rvalue.evalG_set h4, Rvalue.evalG_set h3] at hx
          cases hw : rv.evalG G e m top with
          | none => rw [hw] at hx; cases hx
          | some w =>
            rw [hw] at hx
            dsimp only at hx
            rw [setL_comm (Ne.symm h2), setL_comm (Ne.symm h1), show e q + d = setL e y w q + d by simp [setL, Ne.symm h2]] at hx
            obtain ⟨e1, y1, y2⟩ := ih h5 (by rw [Rvalue.evalG_set (by simp [Rvalue.uses, Operand.uses, LSet.has_one, Ne.symm h2])]; exact hv) (.of hx)
            exact ⟨e1, .asg hw y1, y2⟩
        · cases h
    · cases h

theorem lateHead_sim (ex : List LSet) (out : LSet) (ss : List Stmt) : SimL G P ex out (Stmt.liveL 0 ex out ss) ss (lateHead ex out ss) := by
  unfold lateHead
  split
  · next n wd q q' q'' d r =>
    split
    · next hc =>
      obtain ⟨rfl, rfl, hnq⟩ := hc
      cases hr : lateTo ex out n q'' wd d r with
      | none => exact SimL.refl ex out _
      | some ss' =>
        intro f top e e' m x hA hx
        obtain ⟨e1, ⟨f1, x1⟩, x2⟩ := SimL.refl ex out _ f top e e' m x hA hx
        have x1 := x1 (f1 + 1) (by omega)
        simp only [execG] at x1
        cases hv : (Rvalue.load wd (.loc q'')).evalG G e' m top with
        | none => rw [hv] at x1; cases x1
        | some v =>
          rw [hv] at x1
          obtain ⟨f2, x1⟩ := Runs.of x1
          have x1 := x1 (f2 + 1) (by omega)
          simp only [execG, Rvalue.evalG, Rvalue.eval, Operand.val, canApplyB, if_true, apply, setL, if_neg (Ne.symm hnq)] at x1
          obtain ⟨e2, y1, y2⟩ := lateTo_ok hnq hr hv (.of x1)
          exact ⟨e2, y1, fun i hi => (y2 i hi).trans (x2 i hi)⟩
    · exact SimL.refl ex out _
  · exact SimL.refl ex out _

mutual
theorem late_sim : ∀ (s : Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (s.live 0 ex out) [s] [s.late ex out]
  | .cond _ a b, ex, out => .cond (lateL_sim a ex out) (lateL_sim b ex out)
  | .block b, ex, out => .block (lateL_sim b (out :: ex) out)
  | .loop b, ex, _ => .loop (loopHead_closed 0 ex b) (lateL_sim b _ _)
  | .assign l rv, ex, out => SimL.refl ex out [.assign l rv]
  | .store w p v, ex, out => SimL.refl ex out [.store w p v]
  | .call l f args, ex, out => SimL.refl ex out [.call l f args]
  | .exit d, ex, out => SimL.refl ex out [.exit d]
  | .ret o, ex, out => SimL.refl ex out [.ret o]
  | .abort, ex, out => SimL.refl ex out [.abort]
theorem lateL_sim : ∀ (ss : List Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (Stmt.liveL 0 ex out ss) ss (Stmt.lateL ex out ss)
  | [], ex, out => SimL.refl ex out _
  | s :: r, ex, out => SimL.trans (SimL.cons (s' := [_]) (late_sim s ex _) (lateL_sim r ex out)) (lateHead_sim ex out _)
end

theorem roundsBy_carries (G : Nat → Bool) (L : List RoundAt) (P : Program) : Carries G P (P.roundsBy L) :=
  ((((sim_carries (F := Fn.overlap L) (fun _ => rfl) (fun _ _ f => overlapL_sim _ f.locals f.body [] 0) G P).trans (simp_carries G _)).trans (dce_carries 16 G _)).trans
    (sim_carries (F := Fn.apart) (fun _ => rfl) (fun _ _ f => (copiesL_sim f.params _ f.body [] 0).trans (joinName_sim f.params _ [] 0 _)) G _)).trans
    (sim_carries (F := Fn.late L) (fun _ => rfl) (fun _ _ f => by split; exact lateL_sim f.body [] 0; exact SimL.refl [] 0 _) G _)

end Vspa.Backend.Mir
