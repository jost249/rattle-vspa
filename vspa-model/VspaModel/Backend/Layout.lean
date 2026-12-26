/-
The frame layout of functions with stack arrays (docs/BACKEND.md): a MIR → MIR pass that
puts the scalar locals next to `sp` and the arrays behind them.

Local `l` lives `4 * (l + 2)` bytes below the frame's top (`Driver.slot`), and `ld/st [sp-k]`
reaches the first `nearLocals` of them only. `FromRattle` numbers locals in the order it meets
them, so an array on the stack pushes every later local out of that reach.

`Fn.lay` moves the function's whole old block `S` words away from `sp`, where `S` is the number
of its named locals without the parameters, and gives those locals the words this frees. The
arrays move with the block: `addrOf l` becomes `addrOf (l + S)`. The frame grows by `S` words,
and so does the distance from the caller's top to this frame's top, so every array keeps its
address. That is why the new program runs exactly as the old one (`lay_exec`), for every program,
every top and every memory. The theorem is about `Mir.exec`; that the compiled code follows
`Mir.exec` is proved for code without `addrOf` only (TranslationStmts.lean).
-/
import VspaModel.Backend.Driver
import VspaModel.Backend.ArrWords

namespace Vspa.Backend.Mir

open Vspa.Backend

/-- Locals within reach of `ld/st [sp-k]`: `2 * (l + 2) ≤ spMax`. -/
def nearLocals : Nat := spMax / 2 - 1

/-! ## Renaming -/

def Operand.ren (r : Nat → Nat) : Operand → Operand
  | .loc i => .loc (r i)
  | .const v => .const v

def Rvalue.ren (r : Nat → Nat) (S : Nat) : Rvalue → Rvalue
  | .use o => .use (o.ren r)
  | .unary op o => .unary op (o.ren r)
  | .binary op a b => .binary op (a.ren r) (b.ren r)
  | .load w p => .load w (p.ren r)
  | .elem b i => .elem (b.ren r) (i.ren r)
  | .elemH x b i => .elemH x (b.ren r) (i.ren r)
  | .addrOf l => .addrOf (l + S)

mutual
def Stmt.ren (r : Nat → Nat) (S : Nat) : Stmt → Stmt
  | .assign l rv => .assign (r l) (rv.ren r S)
  | .store w p v => .store w (p.ren r) (v.ren r)
  | .call l f args => .call (r l) f (args.map (·.ren r))
  | .cond o a b => .cond (o.ren r) (Stmt.renL r S a) (Stmt.renL r S b)
  | .block b => .block (Stmt.renL r S b)
  | .loop b => .loop (Stmt.renL r S b)
  | .exit d => .exit d
  | .ret o => .ret (o.ren r)
  | .abort => .abort
def Stmt.renL (r : Nat → Nat) (S : Nat) : List Stmt → List Stmt
  | [] => []
  | s :: rest => s.ren r S :: Stmt.renL r S rest
end

/-! ## The locals a body names -/

def Operand.within (u : Nat → Bool) : Operand → Bool
  | .loc i => u i
  | .const _ => true

def Rvalue.within (u : Nat → Bool) : Rvalue → Bool
  | .use o | .unary _ o | .load _ o => o.within u
  | .binary _ a b | .elem a b | .elemH _ a b => a.within u && b.within u
  | .addrOf _ => true

mutual
/-- Every local the statement names is in `u`, and it calls no Rattle function. -/
def Stmt.within (u : Nat → Bool) : Stmt → Bool
  | .assign l rv => u l && rv.within u
  | .store _ p v => p.within u && v.within u
  | .call l (.foreign _) args => u l && args.all (·.within u)
  | .call _ (.fn _) _ => false
  | .cond o a b => o.within u && Stmt.withinL u a && Stmt.withinL u b
  | .block b => Stmt.withinL u b
  | .loop b => Stmt.withinL u b
  | .exit _ => true
  | .ret o => o.within u
  | .abort => true
def Stmt.withinL (u : Nat → Bool) : List Stmt → Bool
  | [] => true
  | s :: rest => s.within u && Stmt.withinL u rest
end

/-! ## The pass -/

def Operand.names : Operand → List Nat
  | .loc i => [i]
  | .const _ => []

def Rvalue.names : Rvalue → List Nat
  | .use o | .unary _ o | .load _ o => o.names
  | .binary _ a b | .elem a b | .elemH _ a b => a.names ++ b.names
  | .addrOf _ => []

mutual
/-- Each naming of a local, with a weight: 8 times as much per enclosing loop. -/
def Stmt.uses (w : Nat) : Stmt → List (Nat × Nat)
  | .assign l rv => (l :: rv.names).map (·, w)
  | .store _ p v => (p.names ++ v.names).map (·, w)
  | .call l _ args => (l :: args.flatMap Operand.names).map (·, w)
  | .cond o a b => o.names.map (·, w) ++ Stmt.usesL w a ++ Stmt.usesL w b
  | .block b => Stmt.usesL w b
  | .loop b => Stmt.usesL (8 * w) b
  | .ret o => o.names.map (·, w)
  | .exit _ | .abort => []
def Stmt.usesL (w : Nat) : List Stmt → List (Nat × Nat)
  | [] => []
  | s :: rest => s.uses w ++ Stmt.usesL w rest
end

/-- The named locals that are no parameters, the most used first. -/
def Fn.scalars (f : Fn) : List Nat :=
  let sums : Array Nat := (Stmt.usesL 1 f.body).foldl
    (fun a (l, w) => a.modify l (· + w)) (Array.replicate f.locals 0)
  let used := (List.range f.locals).filter fun l => f.params ≤ l && sums.getD l 0 ≠ 0
  used.mergeSort fun a b => sums.getD a 0 ≥ sums.getD b 0

/-- The new number of a named local. -/
def layNum (p : Nat) (names : List Nat) (l : Nat) : Nat :=
  if l < p then l else p + names.idxOf l

/-- What `lay_exec` needs of `names`: every local the body names is a parameter or in it (and
the body calls no Rattle function). -/
def Fn.layOk (f : Fn) (names : List Nat) : Bool :=
  Stmt.withinL (fun l => l < f.params || names.contains l) f.body

/-- The function with `names` next to `sp`. -/
def Fn.layAs (f : Fn) (names : List Nat) : Fn :=
  { f with locals := f.locals + names.length
           body := Stmt.renL (layNum f.params names) names.length f.body }

/-- The pass on one function: only where it has a stack array and names a local out of reach. -/
def Fn.lay (f : Fn) : Fn :=
  let names := f.scalars
  if Stmt.takesAddrL f.body && names.any (nearLocals ≤ ·) && f.layOk names then f.layAs names
  else f

/-! ## The new program runs as the old one -/

theorem layNum_inj {p : Nat} {names : List Nat} {a b : Nat}
    (ha : (decide (a < p) || names.contains a) = true)
    (hb : (decide (b < p) || names.contains b) = true)
    (h : layNum p names a = layNum p names b) : a = b := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at ha hb
  unfold layNum at h
  split at h <;> split at h
  · exact h
  · omega
  · omega
  · have ha' : a ∈ names := ha.resolve_left (by assumption)
    have hb' : b ∈ names := hb.resolve_left (by assumption)
    have hi : names.idxOf a = names.idxOf b := by omega
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha')
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb')
    rw [← h1, ← h2]; simp only [hi]

/-- Same result and memory, and the same values in the named locals. -/
def Same (r : Nat → Nat) (u : Nat → Bool) :
    Option (Res × (Nat → Word) × (Nat → Half)) → Option (Res × (Nat → Word) × (Nat → Half)) → Prop
  | some (a, e', m'), some (b, e, m) => a = b ∧ m' = m ∧ ∀ l, u l = true → e' (r l) = e l
  | none, none => True
  | _, _ => False

section
variable {r : Nat → Nat} {S : Nat} {u : Nat → Bool}

theorem Operand.ren_val {e e' : Nat → Word} (he : ∀ l, u l = true → e' (r l) = e l)
    (o : Operand) (h : o.within u = true) : (o.ren r).val e' = o.val e := by
  cases o with
  | loc i => exact he i h
  | const v => rfl

theorem frameAddr_add (top l S : Nat) : frameAddr top (l + S) = frameAddr (top - 4 * S) l := by
  unfold frameAddr; congr 1; omega

theorem Rvalue.ren_eval {e e' : Nat → Word} (he : ∀ l, u l = true → e' (r l) = e l)
    (m : Nat → Half) (top : Nat) (rv : Rvalue) (h : rv.within u = true) :
    (rv.ren r S).eval e' m top = rv.eval e m (top - 4 * S) := by
  cases rv with
  | use o => simp only [Rvalue.ren, Rvalue.eval, Operand.ren_val he o h]
  | unary op o => simp only [Rvalue.ren, Rvalue.eval, Operand.ren_val he o h]
  | binary op a b =>
    simp only [Rvalue.within, Bool.and_eq_true] at h
    simp only [Rvalue.ren, Rvalue.eval, Operand.ren_val he a h.1, Operand.ren_val he b h.2]
  | load w p => simp only [Rvalue.ren, Rvalue.eval, Operand.ren_val he p h]
  | elem a b =>
    simp only [Rvalue.within, Bool.and_eq_true] at h
    simp only [Rvalue.ren, Rvalue.eval, Operand.ren_val he a h.1, Operand.ren_val he b h.2]
  | elemH x a b =>
    simp only [Rvalue.within, Bool.and_eq_true] at h
    simp only [Rvalue.ren, Rvalue.eval, Operand.ren_val he a h.1, Operand.ren_val he b h.2]
  | addrOf l => simp only [Rvalue.ren, Rvalue.eval, frameAddr_add]

theorem setL_ren (hr : ∀ a b, u a = true → u b = true → r a = r b → a = b)
    {e e' : Nat → Word} (he : ∀ l, u l = true → e' (r l) = e l) {k : Nat} (hk : u k = true)
    (v : Word) : ∀ l, u l = true → setL e' (r k) v (r l) = setL e k v l := by
  intro l hl
  unfold setL
  by_cases h : l = k
  · simp [h]
  · rw [if_neg h, if_neg fun h' => h (hr _ _ hl hk h')]; exact he l hl

/-- The renamed list at `top` runs as the old one at `top - 4 * S`. The programs do not matter:
the list calls no Rattle function. -/
theorem ren_exec (hr : ∀ a b, u a = true → u b = true → r a = r b → a = b)
    (P P' : Program) (top : Nat) : ∀ f ss (e e' : Nat → Word) (m : Nat → Half),
    Stmt.withinL u ss = true → (∀ l, u l = true → e' (r l) = e l) →
    Same r u (exec P' f top (Stmt.renL r S ss) e' m) (exec P f (top - 4 * S) ss e m) := by
  intro f
  induction f with
  | zero => intro ss e e' m _ _; simp only [exec, Same]
  | succ f ih =>
    intro ss e e' m hw he
    cases ss with
    | nil => simp only [Stmt.renL, exec, Same]; exact ⟨trivial, trivial, he⟩
    | cons s rest =>
      simp only [Stmt.withinL, Bool.and_eq_true] at hw
      obtain ⟨hs, hrest⟩ := hw
      -- after an inner list: the same case on both sides
      have inner := fun ss' h' => ih ss' e e' m h' he
      cases s with
      | assign l rv =>
        simp only [Stmt.within, Bool.and_eq_true] at hs
        simp only [Stmt.renL, Stmt.ren, exec, Rvalue.ren_eval he m top rv hs.2]
        cases rv.eval e m (top - 4 * S) with
        | none => simp only [Same]
        | some v => exact ih rest _ _ m hrest (setL_ren hr he hs.1 v)
      | store w p v =>
        simp only [Stmt.within, Bool.and_eq_true] at hs
        simp only [Stmt.renL, Stmt.ren, exec, Operand.ren_val he p hs.1, Operand.ren_val he v hs.2]
        exact ih rest _ _ _ hrest he
      | call l g args =>
        cases g with
        | fn name => simp [Stmt.within] at hs
        | foreign g =>
          simp only [Stmt.within, Bool.and_eq_true, List.all_eq_true] at hs
          have ha : (args.map (·.ren r)).map (·.val e') = args.map (·.val e) := by
            rw [List.map_map]
            exact List.map_congr_left fun o ho => Operand.ren_val he o (hs.2 o ho)
          simp only [Stmt.renL, Stmt.ren, exec, ha]
          refine ih rest _ _ _ hrest ?_
          unfold Foreign.put
          split
          · exact setL_ren hr he hs.1 _
          · exact he
      | cond o a b =>
        simp only [Stmt.within, Bool.and_eq_true] at hs
        have h1 : Same r u
            (exec P' f top (if (o.ren r).val e' ≠ 0#32 then Stmt.renL r S a else Stmt.renL r S b) e' m)
            (exec P f (top - 4 * S) (if o.val e ≠ 0#32 then a else b) e m) := by
          rw [Operand.ren_val he o hs.1.1]
          split
          · exact inner a hs.1.2
          · exact inner b hs.2
        simp only [Stmt.renL, Stmt.ren, exec]
        revert h1
        generalize exec P' f top _ e' m = x
        generalize exec P f (top - 4 * S) (if o.val e ≠ 0#32 then a else b) e m = y
        intro h1
        rcases x with _ | ⟨a1, e1, m1⟩ <;> rcases y with _ | ⟨a2, e2, m2⟩ <;> simp only [Same] at h1 ⊢
        obtain ⟨rfl, rfl, h1⟩ := h1
        cases a1 with
        | done => exact ih rest _ _ _ hrest h1
        | _ => exact ⟨rfl, rfl, h1⟩
      | block b =>
        have h1 := inner b hs
        simp only [Stmt.renL, Stmt.ren, exec]
        revert h1
        generalize exec P' f top _ e' m = x
        generalize exec P f (top - 4 * S) b e m = y
        intro h1
        rcases x with _ | ⟨a1, e1, m1⟩ <;> rcases y with _ | ⟨a2, e2, m2⟩ <;> simp only [Same] at h1 ⊢
        obtain ⟨rfl, rfl, h1⟩ := h1
        rcases a1 with _ | d | v | _
        · exact ih rest _ _ _ hrest h1
        · cases d with
          | zero => exact ih rest _ _ _ hrest h1
          | succ d => exact ⟨rfl, rfl, h1⟩
        · exact ⟨rfl, rfl, h1⟩
        · exact ⟨rfl, rfl, h1⟩
      | loop b =>
        have h1 := inner b hs
        have hl : Stmt.withinL u (.loop b :: rest) = true := by
          simp only [Stmt.withinL, Bool.and_eq_true]; exact ⟨hs, hrest⟩
        simp only [Stmt.renL, Stmt.ren, exec]
        revert h1
        generalize exec P' f top (Stmt.renL r S b) e' m = x
        generalize exec P f (top - 4 * S) b e m = y
        intro h1
        rcases x with _ | ⟨a1, e1, m1⟩ <;> rcases y with _ | ⟨a2, e2, m2⟩ <;> simp only [Same] at h1 ⊢
        obtain ⟨rfl, rfl, h1⟩ := h1
        rcases a1 with _ | d | v | _
        · exact ih (.loop b :: rest) _ _ _ hl h1
        · cases d with
          | zero => exact ih (.loop b :: rest) _ _ _ hl h1
          | succ d => exact ⟨rfl, rfl, h1⟩
        · exact ⟨rfl, rfl, h1⟩
        · exact ⟨rfl, rfl, h1⟩
      | exit d => simp only [Stmt.renL, Stmt.ren, exec, Same]; exact ⟨trivial, trivial, he⟩
      | ret o =>
        simp only [Stmt.renL, Stmt.ren, exec, Same, Operand.ren_val he o hs]
        exact ⟨trivial, trivial, he⟩
      | abort => simp only [Stmt.renL, Stmt.ren, exec, Same]; exact ⟨trivial, trivial, he⟩
end

/-! ## Whole programs -/

mutual
/-- Every call of a function of `P` passes at most as many arguments as it has parameters. -/
def Stmt.arity (P : Program) : Stmt → Bool
  | .call _ (.fn g) args => match P.find? (·.name == g) with
    | some fn => decide (args.length ≤ fn.params)
    | none => true
  | .cond _ a b => Stmt.arityL P a && Stmt.arityL P b
  | .block b => Stmt.arityL P b
  | .loop b => Stmt.arityL P b
  | _ => true
def Stmt.arityL (P : Program) : List Stmt → Bool
  | [] => true
  | s :: rest => s.arity P && Stmt.arityL P rest
end

/-- The pass on a program. -/
def Program.lay (P : Program) : Program :=
  if P.all (Stmt.arityL P ·.body) then P.map Fn.lay else P

theorem Fn.lay_name (f : Fn) : f.lay.name = f.name := by
  unfold Fn.lay; simp only; split <;> rfl

theorem find_lay (P : Program) (name : String) :
    (P.map Fn.lay).find? (·.name == name) = (P.find? (·.name == name)).map Fn.lay := by
  induction P with
  | nil => rfl
  | cons f P ih =>
    simp only [List.map_cons, List.find?_cons, Fn.lay_name]
    split
    · rfl
    · exact ih

/-- What a caller sees of a body's run: its end, unless it is no end of a function, and the
memory. -/
def outcome : Option (Res × (Nat → Word) × (Nat → Half)) → Option (Option Word × (Nat → Half))
  | some (.ret v, _, m) => some (some v, m)
  | some (.abort, _, m) => some (none, m)
  | _ => none

/-- One function: called from the same frame, the new one ends as the old one. -/
theorem layAs_outcome (P P' : Program) (g : Fn) (names : List Nat) (hok : g.layOk names = true)
    (f top k : Nat) (args : List Word) (hargs : args.length ≤ g.params) (m : Nat → Half) :
    outcome (exec P' f (calleeTop top (g.layAs names).locals k) (g.layAs names).body
      (fun i => if h : i < args.length then args[i] else 0#32) m) =
    outcome (exec P f (calleeTop top g.locals k) g.body
      (fun i => if h : i < args.length then args[i] else 0#32) m) := by
  have htop : calleeTop top (g.layAs names).locals k - 4 * names.length =
      calleeTop top g.locals k := by
    simp only [calleeTop, Fn.layAs]; omega
  have h := ren_exec (r := layNum g.params names) (S := names.length)
    (u := fun l => l < g.params || names.contains l)
    (fun a b ha hb => layNum_inj ha hb) P P' (calleeTop top (g.layAs names).locals k) f g.body
    (fun i => if h : i < args.length then args[i] else 0#32)
    (fun i => if h : i < args.length then args[i] else 0#32) m hok (by
      intro l hl
      unfold layNum
      split
      · rfl
      · rw [dif_neg (by omega), dif_neg (by omega)])
  rw [htop] at h
  revert h
  show Same _ _ (exec P' f _ (Stmt.renL _ _ g.body) _ m) _ → _
  simp only [Fn.layAs]
  generalize exec P' f _ (Stmt.renL _ _ g.body) _ m = x
  generalize exec P f _ g.body _ m = y
  intro h
  rcases x with _ | ⟨a1, e1, m1⟩ <;> rcases y with _ | ⟨a2, e2, m2⟩ <;> simp only [Same] at h
  · rfl
  · obtain ⟨rfl, rfl, _⟩ := h
    cases a1 <;> rfl

theorem Fn.lay_cases (g : Fn) : g.lay = g ∨ g.layOk g.scalars = true ∧ g.lay = g.layAs g.scalars := by
  unfold Fn.lay
  simp only
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    exact .inr ⟨h.2, rfl⟩
  · exact .inl rfl

theorem lay_exec_map (P : Program) (hP : ∀ g ∈ P, Stmt.arityL P g.body = true) :
    ∀ f top ss e m, Stmt.arityL P ss = true →
      exec (P.map Fn.lay) f top ss e m = exec P f top ss e m := by
  intro f
  induction f with
  | zero => intro top ss e m _; simp only [exec]
  | succ f ih =>
    intro top ss e m ha
    cases ss with
    | nil => simp only [exec]
    | cons s rest =>
      simp only [Stmt.arityL, Bool.and_eq_true] at ha
      obtain ⟨hs, hr⟩ := ha
      cases s with
      | assign l rv =>
        simp only [exec]
        cases rv.eval e m top with
        | none => rfl
        | some v => exact ih _ _ _ _ hr
      | store w p v => simp only [exec]; exact ih _ _ _ _ hr
      | call l g args =>
        cases g with
        | foreign g => simp only [exec]; exact ih _ _ _ _ hr
        | fn name =>
          simp only [exec, find_lay]
          cases hg : P.find? (·.name == name) with
          | none => rfl
          | some g =>
            simp only [Stmt.arity, hg, decide_eq_true_eq] at hs
            simp only [Option.map_some]
            have hb := hP g (List.mem_of_find?_eq_some hg)
            have ho : outcome (exec (P.map Fn.lay) f (calleeTop top g.lay.locals (args.length - 6))
                  g.lay.body (fun i => if h : i < args.length then args[i].val e else 0#32) m) =
                outcome (exec P f (calleeTop top g.locals (args.length - 6)) g.body
                  (fun i => if h : i < args.length then args[i].val e else 0#32) m) := by
              rcases g.lay_cases with h | ⟨h1, h2⟩
              · rw [h, ih _ _ _ _ hb]
              · rw [h2]
                have := layAs_outcome P (P.map Fn.lay) g g.scalars h1 f top (args.length - 6)
                  (args.map (·.val e)) (by simpa using hs) m
                simpa only [List.length_map, List.getElem_map] using this
            revert ho
            generalize exec (P.map Fn.lay) f _ g.lay.body _ m = x
            generalize exec P f _ g.body _ m = y
            intro ho
            rcases x with _ | ⟨a1, e1, m1⟩ <;> rcases y with _ | ⟨a2, e2, m2⟩
            · rfl
            · cases a2 <;> simp [outcome] at ho ⊢
            · cases a1 <;> simp [outcome] at ho ⊢
            · cases a1 <;> cases a2 <;> simp [outcome] at ho ⊢
              · obtain ⟨rfl, rfl⟩ := ho; exact ih _ _ _ _ hr
              · exact ho
      | cond o a b =>
        simp only [Stmt.arity, Bool.and_eq_true] at hs
        have hab : Stmt.arityL P (if o.val e ≠ 0#32 then a else b) = true := by
          split
          · exact hs.1
          · exact hs.2
        simp only [exec, ih _ _ _ _ hab]
        split
        · exact ih _ _ _ _ hr
        · rfl
      | block b =>
        simp only [Stmt.arity] at hs
        simp only [exec, ih _ _ _ _ hs]
        split
        · exact ih _ _ _ _ hr
        · exact ih _ _ _ _ hr
        · rfl
        · rfl
      | loop b =>
        have hl : Stmt.arityL P (.loop b :: rest) = true := by
          simp only [Stmt.arityL, Bool.and_eq_true]; exact ⟨hs, hr⟩
        simp only [Stmt.arity] at hs
        simp only [exec, ih _ _ _ _ hs]
        split
        · exact ih _ _ _ _ hl
        · exact ih _ _ _ _ hl
        · rfl
        · rfl
      | exit d => simp only [exec]
      | ret o => simp only [exec]
      | abort => simp only [exec]

/-- The laid-out program runs exactly as the old one: same end, same locals of the caller, same
memory, for every caller's code whose calls pass no more arguments than the callee takes. -/
theorem lay_exec (P : Program) (f top : Nat) (ss : List Stmt) (e : Nat → Word) (m : Nat → Half)
    (ha : Stmt.arityL P ss = true) : exec P.lay f top ss e m = exec P f top ss e m := by
  unfold Program.lay
  split
  · rename_i h
    exact lay_exec_map P (fun g hg => List.all_eq_true.mp h g hg) f top ss e m ha
  · rfl

end Vspa.Backend.Mir
