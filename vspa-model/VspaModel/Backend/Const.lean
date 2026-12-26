/-
Constants that stay in a register over a loop (docs/BACKEND.md): a MIR → MIR pass behind `Stride.lean`.

An immediate that an op cannot hold costs a `mv` at every use. Here a local `t` gets the constant in front of an inner loop,
and the loop reads `t`. The same for the address of an array whose words are read or written by index (`Rvalue.elem`, `Binary.atWord`): `t` can then live in an `a` register
with the address halved, and a load is one op. As in `Stride.lean`, `t` is a local that nobody reads, so the frame does not grow.
`Simp.lean` must not run behind it: it would put the constant back.

`conOnce_exec`: every run of a call keeps its result, locals and memory. There is no premise.
-/
import VspaModel.Backend.Stride
import VspaModel.Backend.Near

namespace Vspa.Backend.Mir
open Vspa.Backend

/-- In a loop, local `t` holds `v`, a constant or a local that the loop does not write. `bin`: operators take it from there, not only stores.
`elem`: only words of the array at `v` do. -/
structure Con where
  t : Nat
  v : Operand
  bin : Bool
  elem : Bool := false
  deriving DecidableEq

/-- `Off` and `Mode.free` of `Stride.lean`, for `t`. -/
def Con.ptr (C : Con) : Ptr := ⟨C.t, 0, .const 0#32, 0#32, 0#32, false⟩

def Operand.con (C : Con) (o : Operand) : Operand := if o = C.v then .loc C.t else o

def Rvalue.con (C : Con) : Rvalue → Rvalue
  | .binary op a b => if C.bin && !C.elem then .binary op (a.con C) (b.con C) else if C.elem && (decide (op = .atWord) || decide (op = .atHalf)) then .binary op (a.con C) b else .binary op a b
  | .elem b i => if C.elem then .elem (b.con C) i else .elem b i
  | .elemH x b i => if C.elem then .elemH x (b.con C) i else .elemH x b i
  | rv => rv

/-- The value of a store. -/
def Con.put (C : Con) (o : Operand) : Operand := if C.elem then o else o.con C

/-- `t` keeps the value of `v` when `l` is written. -/
def Con.keeps (C : Con) (M : Mode) (l : Nat) : Bool := decide (M ≠ .on) || !C.v.uses.has l

mutual
/-- Whether a statement has a place for `t`, and no loop with one or call inside (`none`: it has). -/
def Stmt.conUse (C : Con) : Stmt → Option Bool
  | .assign _ rv => some (rv.con C != rv)
  | .store _ _ v => some (C.put v != v)
  | .call .. => none
  | .cond _ a b => do return (← Stmt.conUseL C a) || (← Stmt.conUseL C b)
  | .block b => Stmt.conUseL C b
  | .loop b => do if ← Stmt.conUseL C b then none else some false
  | _ => some false
def Stmt.conUseL (C : Con) : List Stmt → Option Bool
  | [] => some false
  | s :: r => do let x ← s.conUse C; let y ← Stmt.conUseL C r; return x || y
end

mutual
/-- The new statement; `none` if `C` does not fit. -/
def Stmt.con (C : Con) (M : Mode) : Stmt → Option (List Stmt)
  | .assign l rv => if M.free C.ptr rv.uses && C.keeps M l then
      some (if M = .skip then [.assign l rv] else if l = C.t then [] else [.assign l (if M = .on then rv.con C else rv)])
    else none
  | .store w a v => if M.free C.ptr (a.uses ||| v.uses) then some [.store w a (if M = .on then C.put v else v)] else none
  | .call l g args => if M.free C.ptr (_root_.Vspa.Backend.Mir.usesL args) && (decide (M = .skip) || l != C.t) && C.keeps M l then some [.call l g args] else none
  | .cond o a b => if M.free C.ptr o.uses then match Stmt.conL C M a, Stmt.conL C M b with
      | some a', some b' => some [.cond o a' b']
      | _, _ => none
    else none
  | .block b => match Stmt.conL C M b with
    | some b' => some [.block b']
    | none => none
  | .loop b => match (if M = .off ∧ C.v.uses.has C.t = false ∧ Stmt.conUseL C b = some true then Stmt.conL C .on b else none) with
    | some b' => some [.assign C.t (.use C.v), .loop b']
    | none => match Stmt.conL C M b with
      | some b' => some [.loop b']
      | none => none
  | .ret o => if M.free C.ptr o.uses then some [.ret o] else none
  | .exit d => some [.exit d]
  | .abort => some [.abort]
def Stmt.conL (C : Con) (M : Mode) : List Stmt → Option (List Stmt)
  | [] => some []
  | s :: r => match s.con C M with
    | some s' => match Stmt.conL C M r with
      | some r' => some (s' ++ r')
      | none => none
    | none => none
end

/-- The locals of the old run and of the new. -/
def Con.Rel (C : Con) (M : Mode) (e e' : Nat → Word) : Prop := match M with
  | .skip => e' = e
  | .off => Off C.ptr e e'
  | .on => Off C.ptr e e' ∧ e' C.t = C.v.val e'

theorem Con.Rel.refl {C : Con} {M : Mode} (h : M ≠ .on) (e : Nat → Word) : C.Rel M e e := by
  cases M with
  | skip => rfl
  | off => exact fun _ _ => rfl
  | on => exact absurd rfl h

theorem Con.Rel.agree {C : Con} {M : Mode} {e e' : Nat → Word} {U : LSet} (h : C.Rel M e e') (hu : M.free C.ptr U = true) :
    AgreeOn U e' e := by
  cases M with
  | skip => exact fun i _ => congrFun h i
  | off => exact Mode.Rel.agree (M := .off) (P := C.ptr) h hu
  | on => exact Mode.Rel.agree (M := .off) (P := C.ptr) h.1 (by simpa [Mode.free] using hu)

theorem Operand.con_val {C : Con} {e : Nat → Word} (h : e C.t = C.v.val e) (o : Operand) : (o.con C).val e = o.val e := by
  unfold Operand.con
  split
  · rename_i hw; rw [hw]; exact h
  · rfl

theorem Con.put_val {C : Con} {e : Nat → Word} (h : e C.t = C.v.val e) (o : Operand) : (C.put o).val e = o.val e := by
  unfold Con.put
  split
  · rfl
  · exact Operand.con_val h o

theorem Rvalue.con_val {C : Con} {e : Nat → Word} (h : e C.t = C.v.val e) (rv : Rvalue) (G : Nat → Bool) (m : Nat → Half) (top : Nat) :
    (rv.con C).evalG G e m top = rv.evalG G e m top := by
  unfold Rvalue.con
  split
  · split
    · simp only [Rvalue.evalG, Rvalue.eval, Operand.con_val h]
    · split
      · simp only [Rvalue.evalG, Rvalue.eval, Operand.con_val h]
      · rfl
  · split
    · simp only [Rvalue.evalG, Rvalue.eval, Operand.con_val h]
    · rfl
  · split
    · simp only [Rvalue.evalG, Rvalue.eval, Operand.con_val h]
    · rfl
  · rfl

/-- An assignment on both sides, not to `t`. -/
theorem Con.Rel.set {C : Con} {M : Mode} {e e' : Nat → Word} (h : C.Rel M e e') {l : Nat} (hl : M = .skip ∨ l ≠ C.t)
    (hk : C.keeps M l = true) (v : Word) : C.Rel M (setL e l v) (setL e' l v) := by
  have off : Off C.ptr e e' → Off C.ptr (setL e l v) (setL e' l v) := fun h j hj => by
    by_cases hl : j = l
    · simp [setL, hl]
    · simp [setL, hl, h j hj]
  cases M with
  | skip => cases h; rfl
  | off => exact off h
  | on =>
    have hl : l ≠ C.t := hl.resolve_left (by simp)
    have hk : C.v.uses.has l = false := by simpa [Con.keeps] using hk
    exact ⟨off h.1, by rw [Operand.val_set hk, ← h.2]; simp [setL, Ne.symm hl]⟩

/-- An assignment to `t` in the old run only. -/
theorem Con.Rel.gone {C : Con} {M : Mode} {e e' : Nat → Word} (h : C.Rel M e e') (hM : M ≠ .skip) (v : Word) :
    C.Rel M (setL e C.t v) e' := by
  have off : Off C.ptr e e' → Off C.ptr (setL e C.t v) e' := fun h j hj => by
    have hj' : j ≠ C.t := hj
    rw [h j hj]; simp [setL, hj']
  cases M with
  | skip => exact absurd rfl hM
  | off => exact off h
  | on => exact ⟨off h.1, h.2⟩

/-- What takes the place of a run with result `r`. -/
def ConOk (G : Nat → Bool) (P' : Program) (C : Con) (M : Mode) (top : Nat) (out : List Stmt) (e' : Nat → Word)
    (m : Nat → Half) (r : Res × (Nat → Word) × (Nat → Half)) : Prop :=
  ∃ e1, Runs G P' top out e' m (r.1, e1, r.2.2) ∧ C.Rel M r.2.1 e1

theorem con_exec (G : Nat → Bool) {Q : Program} : ∀ f (C : Con) (M : Mode) top ss out e e' m r,
    C.Rel M e e' → Stmt.conL C M ss = some out → execG G Q f top ss e m = some r → ConOk G Q C M top out e' m r := by
  intro f
  induction f using Nat.strongRecOn with
  | _ f IH =>
  intro C M top ss out e e' m r hR hs h
  cases ss with
  | nil =>
    cases f with
    | zero => simp [execG] at h
    | succ f =>
      simp only [execG, Option.some.injEq] at h; subst h
      simp only [Stmt.conL, Option.some.injEq] at hs; subst hs
      exact ⟨e', .of (f := 1) (by simp only [execG]), hR⟩
  | cons s rest =>
  have step : ∀ r out, s.con C M = some out → execG G Q f top [s] e m = some r → ConOk G Q C M top out e' m r := by
    intro r out hs h
    cases f with
    | zero => simp [execG] at h
    | succ f =>
    have ih := IH f (Nat.lt_succ_self f)
    have fin : ∀ {e1 m1 r}, execG G Q f top [] e1 m1 = some r → r = (.done, e1, m1) := by
      intro e1 m1 r h
      cases f with
      | zero => simp [execG] at h
      | succ f => simp only [execG, Option.some.injEq] at h; exact h.symm
    cases s with
    | assign l rv =>
      simp only [execG] at h
      cases hv : rv.evalG G e m top with
      | none => rw [hv] at h; simp at h
      | some v =>
      rw [hv] at h; have := fin h; subst this
      simp only [Stmt.con] at hs
      split at hs
      · rename_i hu
        rw [Bool.and_eq_true] at hu
        obtain ⟨hu, hk⟩ := hu
        obtain rfl := Option.some.inj hs
        have hv' : rv.evalG G e' m top = some v := by rw [Rvalue.evalG_on (hR.agree hu)]; exact hv
        have one : ∀ rv', rv'.evalG G e' m top = some v → Runs G Q top [.assign l rv'] e' m (.done, setL e' l v, m) :=
          fun rv' h => .of (f := 2) (by simp only [execG, h])
        by_cases hM : M = .skip
        · exact ⟨_, by rw [if_pos hM]; exact one rv hv', hR.set (.inl hM) hk v⟩
        · rw [if_neg hM]
          by_cases hl : l = C.t
          · exact ⟨e', by rw [if_pos hl]; exact .of (f := 1) (by simp only [execG]), hl ▸ hR.gone hM v⟩
          · refine ⟨setL e' l v, ?_, hR.set (.inr hl) hk v⟩
            rw [if_neg hl]
            refine one _ ?_
            split
            · rename_i ho; subst ho; rw [Rvalue.con_val hR.2]; exact hv'
            · exact hv'
      · cases hs
    | store w p v =>
      simp only [Stmt.con] at hs
      split at hs
      · rename_i hu
        obtain rfl := Option.some.inj hs
        have ha := hR.agree hu
        have h1 : p.val e' = p.val e := Operand.val_on ha.left
        have h2 : (if M = .on then C.put v else v).val e' = v.val e := by
          have : v.val e' = v.val e := Operand.val_on ha.right
          split
          · rename_i ho; subst ho; rw [Con.put_val hR.2]; exact this
          · exact this
        simp only [execG] at h
        split at h
        · rename_i hs; have := fin h; subst this
          exact ⟨e', .of (f := 2) (by simp only [execG, h1, h2, hs, if_true]), hR⟩
        · simp at h
      · cases hs
    | call l g args =>
      simp only [Stmt.con] at hs
      split at hs
      · rename_i hu
        obtain rfl := Option.some.inj hs
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hu
        obtain ⟨⟨hu, hd⟩, hk⟩ := hu
        have hvs := vals_on (hR.agree hu)
        have ha : args.map (·.val e') = args.map (·.val e) := List.map_congr_left hvs
        have put : ∀ v, C.Rel M (setL e l v) (setL e' l v) := fun v => hR.set hd hk v
        cases g with
        | foreign g =>
          rw [execG_foreign] at h
          split at h
          · rename_i hs; have := fin h; subst this
            refine ⟨g.put e' l (g.sem (args.map (·.val e)) m).1, .of (f := 2) (by rw [execG_foreign, ha, if_pos hs]; simp only [execG]), ?_⟩
            unfold Foreign.put; split
            · exact put _
            · exact hR
          · simp at h
        | fn name =>
          simp only [execG] at h
          cases hf : Q.find? (·.name == name) with
          | none => rw [hf] at h; simp at h
          | some fn =>
          rw [hf] at h; simp only at h
          have he : (fun i => if h : i < args.length then args[i].val e' else 0#32) =
              (fun i => if h : i < args.length then args[i].val e else 0#32) := by
            funext i
            split
            · exact hvs _ (List.getElem_mem _)
            · rfl
          rw [← he] at h
          cases hc : called (Stmt.takesAddrL fn.body) G (execG (plus G (fn.arrAt (calleeTop top fn.locals (args.length - 6)))) Q f
              (calleeTop top fn.locals (args.length - 6)) fn.body (fun i => if h : i < args.length then args[i].val e' else 0#32)) m with
          | none => rw [hc] at h; simp at h
          | some y =>
          rw [hc] at h
          have hc' := called_more hc
          obtain ⟨r1, e1, m1⟩ := y
          cases r1 with
          | ret v =>
            have := fin h; subst this
            exact ⟨setL e' l v, .callG hf hc' (.of (f := 1) (by simp only [execG])), put v⟩
          | abort =>
            simp only [Option.some.injEq] at h; subst h
            exact ⟨e', .callAbort hf hc', hR⟩
          | done => simp at h
          | exit d => simp at h
      · cases hs
    | cond o a b =>
      simp only [Stmt.con] at hs
      split at hs
      · rename_i hu
        split at hs
        · rename_i a' b' ha hb
          obtain rfl := Option.some.inj hs
          simp only [execG] at h
          cases hc : execG G Q f top (if o.val e ≠ 0#32 then a else b) e m with
          | none => rw [hc] at h; simp at h
          | some y =>
          rw [hc] at h
          have hy : r = y := by
            obtain ⟨r1, e1, m1⟩ := y
            cases r1 with
            | done => exact fin h
            | _ => simp only [Option.some.injEq] at h; exact h.symm
          subst hy
          have hv : o.val e' = o.val e := Operand.val_on (hR.agree hu)
          have out : ∀ e1, Runs G Q top (if o.val e ≠ 0#32 then a' else b') e' m (r.1, e1, r.2.2) →
              Runs G Q top [.cond o a' b'] e' m (r.1, e1, r.2.2) := by
            intro e1 ⟨f0, h0⟩
            refine .of (f := f0 + 2) ?_
            simp only [execG, hv]
            rw [h0 _ (by omega)]
            obtain ⟨r1, e1, m1⟩ := r
            cases r1 <;> rfl
          by_cases h0 : o.val e ≠ 0#32
          · rw [if_pos h0] at hc
            obtain ⟨e1, x1, x2⟩ := ih C M _ _ _ _ _ _ _ hR ha hc
            exact ⟨e1, out e1 (by rw [if_pos h0]; exact x1), x2⟩
          · rw [if_neg h0] at hc
            obtain ⟨e1, x1, x2⟩ := ih C M _ _ _ _ _ _ _ hR hb hc
            exact ⟨e1, out e1 (by rw [if_neg h0]; exact x1), x2⟩
        · cases hs
      · cases hs
    | block b =>
      simp only [Stmt.con] at hs
      split at hs
      · rename_i b' hb
        obtain rfl := Option.some.inj hs
        simp only [execG] at h
        cases hc : execG G Q f top b e m with
        | none => rw [hc] at h; simp at h
        | some y =>
        rw [hc] at h
        obtain ⟨e1', ⟨f0, hs⟩, hR1⟩ := ih C M _ _ _ _ _ _ _ hR hb hc
        obtain ⟨r1, e1, m1⟩ := y
        have hs := hs (f0 + 1) (by omega)
        cases r1 with
        | done => have := fin h; subst this
                  exact ⟨e1', .of (f := f0 + 2) (by simp only [execG, hs]), hR1⟩
        | exit d => cases d with
          | zero => have := fin h; subst this
                    exact ⟨e1', .of (f := f0 + 2) (by simp only [execG, hs]), hR1⟩
          | succ d => simp only [Option.some.injEq] at h; subst h
                      exact ⟨e1', .of (f := f0 + 2) (by simp only [execG, hs]), hR1⟩
        | _ => simp only [Option.some.injEq] at h; subst h
               exact ⟨e1', .of (f := f0 + 2) (by simp only [execG, hs]), hR1⟩
      · cases hs
    | loop b =>
      have main : ∀ (M : Mode) b', Stmt.conL C M b = some b' → ∀ f0, f0 ≤ f + 1 →
          ∀ e e' m, C.Rel M e e' → execG G Q f0 top [.loop b] e m = some r → ConOk G Q C M top [.loop b'] e' m r := by
        intro M b' hb f0
        induction f0 with
        | zero => intro _ e e' m _ h; simp [execG] at h
        | succ f0 ihl =>
        intro hle e e' m hR h
        simp only [execG] at h
        cases hc : execG G Q f0 top b e m with
        | none => rw [hc] at h; simp at h
        | some y =>
        rw [hc] at h
        obtain ⟨e1', ⟨f1, hs⟩, hR1⟩ := IH f0 (by omega) C M _ _ _ _ _ _ _ hR hb hc
        obtain ⟨r1, e1, m1⟩ := y
        have again : execG G Q f0 top [.loop b] e1 m1 = some r → ConOk G Q C M top [.loop b'] e1' m1 r :=
          ihl (by omega) _ _ _ hR1
        cases r1 with
        | done =>
          obtain ⟨e2, ⟨f2, h1⟩, h2⟩ := again h
          exact ⟨e2, .of (f := f1 + f2 + 1) (by simp only [execG, hs (f1 + f2) (by omega)]; exact h1 _ (by omega)), h2⟩
        | exit d => cases d with
          | zero =>
            obtain ⟨e2, ⟨f2, h1⟩, h2⟩ := again h
            exact ⟨e2, .of (f := f1 + f2 + 1) (by simp only [execG, hs (f1 + f2) (by omega)]; exact h1 _ (by omega)), h2⟩
          | succ d => simp only [Option.some.injEq] at h; subst h
                      exact ⟨e1', .of (f := f1 + 1) (by simp only [execG, hs f1 (Nat.le_refl _)]), hR1⟩
        | _ => simp only [Option.some.injEq] at h; subst h
               exact ⟨e1', .of (f := f1 + 1) (by simp only [execG, hs f1 (Nat.le_refl _)]), hR1⟩
      simp only [Stmt.con] at hs
      split at hs
      · rename_i b' hb
        obtain rfl := Option.some.inj hs
        split at hb
        · rename_i hc
          obtain ⟨rfl, ht, -⟩ := hc
          have hR : Off C.ptr e e' := hR
          have hR2 : C.Rel .on e (setL e' C.t (C.v.val e')) :=
            ⟨fun j hj => by have hj' : j ≠ C.t := hj; simp [setL, hj', hR j hj], by rw [Operand.val_set ht]; simp [setL]⟩
          obtain ⟨e1, ⟨f1, x1⟩, x2⟩ := main .on b' hb (f + 1) (Nat.le_refl _) e _ m hR2 h
          refine ⟨e1, .of (f := f1 + 1) ?_, x2.1⟩
          rw [execG]
          exact x1 _ (Nat.le_refl _)
        · cases hb
      · split at hs
        · rename_i b' hb
          obtain rfl := Option.some.inj hs
          exact main M b' hb (f + 1) (Nat.le_refl _) e e' m hR h
        · cases hs
    | exit d =>
      simp only [execG, Option.some.injEq] at h; subst h
      simp only [Stmt.con, Option.some.injEq] at hs; subst hs
      exact ⟨e', .of (f := 1) (by simp only [execG]), hR⟩
    | ret o =>
      simp only [execG, Option.some.injEq] at h; subst h
      simp only [Stmt.con] at hs
      split at hs
      · rename_i hu
        obtain rfl := Option.some.inj hs
        have hv : o.val e' = o.val e := Operand.val_on (hR.agree hu)
        exact ⟨e', .of (f := 1) (by simp only [execG, hv]), hR⟩
      · cases hs
    | abort =>
      simp only [execG, Option.some.injEq] at h; subst h
      simp only [Stmt.con, Option.some.injEq] at hs; subst hs
      exact ⟨e', .of (f := 1) (by simp only [execG]), hR⟩
  simp only [Stmt.conL] at hs
  split at hs
  · rename_i s' hs1
    split at hs
    · rename_i r' hs2
      obtain rfl := Option.some.inj hs
      rcases execG_cons h with ⟨e1, m1, h1, f', hf, h2⟩ | ⟨h1, hr⟩
      · obtain ⟨e1', x1, x2⟩ := step _ _ hs1 h1
        obtain ⟨e2', y1, y2⟩ := IH f' hf C M _ _ _ _ _ _ _ x2 hs2 h2
        exact ⟨e2', x1.append y1, y2⟩
      · obtain ⟨e1', x1, x2⟩ := step _ _ hs1 h1
        exact ⟨e1', x1.early hr, x2⟩
    · cases hs
  · cases hs

/-! ## The pass -/

mutual
theorem Stmt.con_skip (C : Con) : ∀ s : Stmt, s.con C .skip = some [s]
  | .assign _ _ | .store _ _ _ | .call _ _ _ | .ret _ | .exit _ | .abort => by simp [Stmt.con, Mode.free, Con.keeps]
  | .cond o a b => by simp [Stmt.con, Mode.free, Stmt.conL_skip C a, Stmt.conL_skip C b]
  | .block b => by simp [Stmt.con, Stmt.conL_skip C b]
  | .loop b => by simp [Stmt.con, Stmt.conL_skip C b]
theorem Stmt.conL_skip (C : Con) : ∀ ss : List Stmt, Stmt.conL C .skip ss = some ss
  | [] => rfl
  | s :: r => by simp [Stmt.conL, Stmt.con_skip C s, Stmt.conL_skip C r]
end

def Fn.con (c : Option Con) (f : Fn) : Fn := match c with
  | some C => match Stmt.conL C .off f.body with
    | some o => { f with body := o }
    | none => f
  | none => f

theorem Fn.con_spec (c : Option Con) (f : Fn) : ∃ C M out, M ≠ .on ∧ Stmt.conL C M f.body = some out ∧ (f.con c).body = out := by
  have h := Stmt.conL_skip ⟨0, .const 0#32, false, false⟩ f.body
  unfold Fn.con
  split
  · split
    · rename_i o ho; exact ⟨_, .off, o, by simp, ho, rfl⟩
    · exact ⟨_, .skip, _, by simp, h, rfl⟩
  · exact ⟨_, .skip, _, by simp, h, rfl⟩

theorem Fn.con_kept (c : Option Con) (f : Fn) : (f.con c).name = f.name ∧ (f.con c).params = f.params ∧ (f.con c).locals = f.locals := by
  unfold Fn.con; split
  · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

def Program.conOnce (c : Fn → Option Con) (P : Program) : Program := P.map fun f => f.keep (f.con (c f))

/-- **The pass keeps every run of a call**, whatever `c` chooses. -/
theorem conOnce_exec (c : Fn → Option Con) (G : Nat → Bool) (P : Program) (f top l : Nat) (g : Callee) (args : List Operand)
    (e : Nat → Word) (m : Nat → Half) (r : Res × (Nat → Word) × (Nat → Half))
    (h : execG G P f top [.call l g args] e m = some r) :
    ∃ f', execG G (P.conOnce c) f' top [.call l g args] e m = some r := by
  obtain ⟨f0, x⟩ := prog_pass (F := fun f => f.keep (f.con (c f))) (K := fun _ => True) (fun _ => Fn.keep_name _ _)
    (fun _ => Fn.keeps_keep _ _) (fun _ _ _ _ => trivial) false (by simp) (fun g G top e m x _ _ hx => Fn.keep_cases
      (C := fun g => ∃ e1, Runs G (P.map fun f => f.keep (f.con (c f))) top g.body e m (x.1, e1, x.2.2)) ⟨x.2.1, hx⟩ fun _ => by
        obtain ⟨k, hx⟩ := hx
        obtain ⟨C, M, out, hM, h1, h2⟩ := Fn.con_spec (c g) g
        obtain ⟨e1, h3, -⟩ := con_exec G k C M top g.body out e e m x (Con.Rel.refl hM e) h1 (hx k (Nat.le_refl _))
        exact ⟨e1, by rw [h2]; exact h3⟩) f G top _ e m r trivial (by simp) h
  exact ⟨f0, x f0 (Nat.le_refl _)⟩

/-- The constants `cs`, one after the other, each in the function named with it. -/
def Program.conBy (cs : List (String × Con)) (P : Program) : Program :=
  cs.foldl (fun P (n, p) => P.conOnce fun f => if f.name == n then some p else none) P

/-! The choice of the constants: nothing here is trusted. -/

mutual
/-- Every constant that would like a register in an inner loop, with the number of its uses there. `big op v`: the op has no
such immediate. Behind them (`none`) the addresses of arrays that are read by index. -/
def Stmt.cons (big : Binary → Word → Bool) (inside : Bool) : Stmt → List (Operand × Option Bool)
  | .assign _ (.binary .atWord (.loc b) _) | .assign _ (.binary .atHalf (.loc b) _) => if inside then [(.loc b, none)] else []
  | .assign _ (.binary op a b) => if inside then
      (match b with | .const v => if big op v then [(b, some true)] else [] | _ => []) ++
      (match a with | .const v => if big op v then [(a, some true)] else [] | _ => []) else []
  | .assign _ (.elem (.loc b) _) | .assign _ (.elemH _ (.loc b) _) => if inside then [(.loc b, none)] else []
  | .store _ _ (.const v) => if inside then [(.const v, some false)] else []
  | .cond _ a b => Stmt.consL big inside a ++ Stmt.consL big inside b
  | .block b => Stmt.consL big inside b
  | .loop b => Stmt.consL big true b
  | _ => []
def Stmt.consL (big : Binary → Word → Bool) (inside : Bool) : List Stmt → List (Operand × Option Bool)
  | [] => []
  | s :: r => s.cons big inside ++ Stmt.consL big inside r
end

/-- The next constant or address for which there is a local that nobody reads. One that is not written either may be a word of an array on the stack,
if the function has one. -/
def Fn.nextCon (big : Binary → Word → Bool) (f : Fn) : Option Con := do
  let used := Stmt.readsL f.body ||| Stmt.destsL f.body
  let t ← (List.range f.locals).find? fun l => ((Stmt.writesL f.body).has l || !Stmt.takesAddrL f.body) && !used.has l && f.params ≤ l
  let vs := (Stmt.consL big false f.body)
  -- a local that is only the address of arrays can have an `a` register itself
  let own := fun (o : Operand) => match o with
    | .loc b => f.params ≤ b && !(Stmt.valuesL f.body).has b
    | .const _ => false
  let vs := vs.filter fun (v, bin) => !(bin.isNone && own v)
  -- addresses first, then what operators want
  let vs := (vs.filter (·.2.isNone) ++ vs.filter (·.2 == some true) ++ vs.filter (·.2 == some false)).eraseDups
  vs.findSome? fun (v, bin) => do
    let C : Con := ⟨t, v, bin == some true, bin.isNone⟩
    let o ← Stmt.conL C .off f.body
    if (Stmt.readsL o).has t then some C else none

/-- The constants for a function, at most `n`. -/
def Fn.conList (big : Binary → Word → Bool) : Nat → Fn → List Con
  | 0, _ => []
  | n + 1, f => match f.nextCon big with
    | some c => c :: Fn.conList big n (f.con (some c))
    | none => []

def Program.conList (big : Binary → Word → Bool) (n : Nat) (P : Program) : List (String × Con) :=
  P.flatMap fun f => (f.conList big n).map (f.name, ·)

/-- What the driver with homes has no immediate for (`immFit`), but for a product that becomes a shift; and a large one of an `or`, which may need a
`mv` beside it. -/
def bigImm (op : Binary) (v : Word) : Bool :=
  !Nat.blt v.toNat 32768 && !op.wideImm && !(op == .multiply && v &&& (v - 1#32) == 0#32)

def Program.con (P : Program) : Program := P.conBy (P.conList bigImm 4)

end Vspa.Backend.Mir
