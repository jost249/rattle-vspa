/-
Own names for the values of rounds that stand behind each other (docs/BACKEND.md), a MIR → MIR pass behind `Program.tidy`.

The copies of a loop's round use the same locals, so the same registers, and a load that takes three cycles holds up every op behind it. The pass
gives each value of a temporary a name of its own, from the locals that are free there; the allocator then takes different registers, and the
schedule moves the loads of the next rounds up. A counter that is only stepped gets a name per step, too: the simplifier makes one step of them
(`SFacts.addAdd`).

`webs` chooses the names and is not trusted: `renameL` follows them where they are right.
-/
import VspaModel.Backend.Order
import VspaModel.Backend.Unroll

namespace Vspa.Backend.Mir
open Vspa.Backend

/-! ## Renaming along a list -/

/-- The names in use: where a local's value is, if not in the local itself. -/
abbrev Names := List (Nat × Nat)
def Names.at_ (M : Names) (l : Nat) : Nat := (M.lookup l).getD l

/-- `M` and `M'` name the locals of `S` alike. -/
def Names.agree (M M' : Names) (S : LSet) : Bool := (M ++ M').all fun (l, _) => !S.has l || Nat.beq (M.at_ l) (M'.at_ l)

/-- No local of `S` has the name `n`. -/
def Names.free (M : Names) (S : LSet) (n : Nat) : Bool :=
  (M.all fun (l, _) => !S.has l || !Nat.beq (M.at_ l) n) && (!S.has n || !Nat.beq (M.at_ n) n)

/-- Different locals of `S` have different names. -/
def Names.inj (M : Names) (S : LSet) : Bool :=
  M.all fun (a, _) => !S.has a || (Nat.beq (M.at_ a) a || !S.has (M.at_ a) || !Nat.beq (M.at_ (M.at_ a)) (M.at_ a)) &&
    M.all fun (b, _) => !S.has b || Nat.beq a b || !Nat.beq (M.at_ a) (M.at_ b)

/-- What is live where an `exit` of `s` goes. -/
def exitLive (ex : List LSet) (s : Stmt) : LSet :=
  if (List.range ex.length).any fun d => s.exits d then ex.foldr (· ||| ·) 0 else 0

/-- The list with other names: for each statement those it reads and writes, and those behind it. `none` if they are not right. -/
def renameL (ex : List LSet) (out : LSet) : List (Names × Names) → Names → List Stmt → Option (List Stmt)
  | _, M, [] => if M.agree [] out then some [] else none
  | [], _, _ :: _ => none
  | (M1, M2) :: ps, M, s :: r =>
    let L := Stmt.liveL 0 ex out r
    if !M.agree M1 (s.live 0 ex L) then none else
    let s' := match s with
      | .assign l rv => if M1.agree M2 (L.del (LSet.one l)) && M1.free (L.del (LSet.one l)) (M2.at_ l) then some (.assign (M2.at_ l) (rv.ren M1.at_ 0)) else none
      | s =>
        let U := s.names ||| L ||| exitLive ex s
        if s.withinC U.has && M1.inj U && M1.agree [] (exitLive ex s) && M1.agree M2 L then some (s.ren M1.at_ 0) else none
    match s', renameL ex out ps M2 r with
    | some s', some r' => some (s' :: r')
    | _, _ => none

/-! ## The choice of the names: nothing here is trusted. -/

mutual
/-- The locals that a `cond` tests. -/
def Stmt.test : Stmt → LSet
  | .cond o a b => o.uses ||| Stmt.testL a ||| Stmt.testL b
  | .block b | .loop b => Stmt.testL b
  | _ => 0
def Stmt.testL : List Stmt → LSet
  | [] => 0
  | s :: r => s.test ||| Stmt.testL r
end

/-- A new name for every value of a temporary, from `pool` in turn; `tests`: locals that keep theirs; `counts`: those that are only stepped here. -/
def webs (tests counts : LSet) (pool : Array Nat) (ex : List LSet) (out : LSet) : Nat → Names → List Stmt → List (Names × Names)
  | _, _, [] => []
  | k, M, s :: r =>
    let after := (List.range (r.length + 1)).foldr (fun i A => Stmt.liveL 0 ex out (r.drop i) :: A) []
    let L := s.live 0 ex (after.headD 0)
    let M1 := M.filter fun (l, _) => L.has l
    let ends := out ||| ex.foldl (· ||| ·) 0
    let stays := fun l => ends.has l && after.all (·.has l)
    let next := fun (M2 : Names) k => (List.range pool.size).find? fun d => let n := pool[(k + d) % pool.size]!; !M2.any (·.2 == n)
    match s with
    | .assign l _ =>
      let M2 := M1.filter (·.1 != l)
      let new := !tests.has l && (!L.has l || counts.has l)
      if !new then (M1, M1) :: webs tests counts pool ex out k M1 r else
      -- the last step of a counter goes to the counter itself
      let last := if counts.has l then !(Stmt.writesOf r).has l else stays l
      match if last then none else next M2 k with
      | some d => let M3 := (l, pool[(k + d) % pool.size]!) :: M2; (M1, M3) :: webs tests counts pool ex out (k + d + 1) M3 r
      | none => (M1, M2) :: webs tests counts pool ex out k M2 r
    | s =>
      let ws := (Stmt.writesL [s]).del (L ||| tests)
      let (M2, k) := ((List.range (Nat.log2 (ws + 1) + 1)).filter ws.has).foldl (fun (M2, k) l =>
        if stays l then (M2, k) else
        match next M2 k with
        | some d => ((l, pool[(k + d) % pool.size]!) :: M2, k + d + 1)
        | none => (M2, k)) (M1, k)
      (M2, M2) :: webs tests counts pool ex out k M2 r

/-- The names for a list; `W`: those there are. -/
def pickNames (W : LSet) (ex : List LSet) (out : LSet) (ss : List Stmt) : List (Names × Names) :=
  let ends := ex.foldl (· ||| ·) out
  let busy := (List.range (ss.length + 1)).foldl (fun B i => B ||| Stmt.liveL 0 ex out (ss.drop i)) (Stmt.namesL ss ||| ends)
  let own := (Stmt.writesOf ss).del (ends ||| Stmt.testL ss)
  let steps := ss.foldl (fun S s => match s with
    | .assign l (.binary .add (.loc l') (.const _)) => if l = l' then S else S ||| LSet.one l' ||| LSet.one l
    | s => S ||| Stmt.namesL [s]) 0
  let P := own ||| W.del busy
  webs (Stmt.testL ss) ((Stmt.writesOf ss).del steps) ((List.range (Nat.log2 (P + 1) + 1)).filter P.has).toArray ex out 0 [] ss

/-! ## The pass -/

mutual
def Stmt.web (W : LSet) (ex : List LSet) (out : LSet) : Stmt → Stmt
  | .cond o a b => .cond o (Stmt.webL W ex out a) (Stmt.webL W ex out b)
  | .block b => .block (Stmt.webL W (out :: ex) out b)
  | .loop b =>
    let H := loopHead fun H => Stmt.liveL 0 (H :: ex) H b
    .loop (Stmt.webL W (H :: ex) H b)
  | s => s
/-- `W`: the names there are. -/
def Stmt.webL (W : LSet) (ex : List LSet) (out : LSet) : List Stmt → List Stmt
  | [] => []
  | s :: r => if overlaps (s :: r) then (renameL ex out (pickNames W ex out (s :: r)) [] (s :: r)).getD (s :: r)
    else s.web W ex (Stmt.liveL 0 ex out r) :: Stmt.webL W ex out r
end

def Fn.names (f : Fn) : Fn :=
  let W := (Stmt.writesOf f.body).del (2 ^ f.params - 1 ||| Stmt.testL f.body)
  f.keep { f with body := Stmt.webL W [] 0 f.body }

/-! ## It keeps every run -/

theorem lookup_none {M : Names} {l : Nat} (h : ∀ n, (l, n) ∉ M) : M.at_ l = l := by
  have : M.lookup l = none := by
    induction M with
    | nil => rfl
    | cons x M ih =>
      obtain ⟨a, n⟩ := x
      have hne : (l == a) = false := by
        cases hb : l == a with
        | false => rfl
        | true => rw [beq_iff_eq] at hb; subst hb; exact absurd List.mem_cons_self (h n)
      rw [List.lookup_cons, hne]
      exact ih fun k hk => h k (List.mem_cons_of_mem _ hk)
  rw [Names.at_, this]; rfl

/-- What holds of the entries, and of the locals that keep their names, holds of all. -/
theorem names_cases {M : Names} (l : Nat) : (∃ n, (l, n) ∈ M) ∨ M.at_ l = l := by
  by_cases h : ∃ n, (l, n) ∈ M
  · exact .inl h
  · exact .inr (lookup_none fun n hn => h ⟨n, hn⟩)

theorem agree_spec {M M' : Names} {S : LSet} (h : M.agree M' S = true) {l : Nat} (hl : S.has l = true) : M.at_ l = M'.at_ l := by
  unfold Names.agree at h
  rw [List.all_eq_true] at h
  have key : ∀ n, (l, n) ∈ M ++ M' → M.at_ l = M'.at_ l := fun n hn => by
    have := h _ hn
    simp only [hl, Bool.not_true, Bool.false_or] at this
    exact Nat.eq_of_beq_eq_true this
  rcases names_cases (M := M) l with ⟨n, hn⟩ | h1
  · exact key n (List.mem_append_left _ hn)
  · rcases names_cases (M := M') l with ⟨n, hn⟩ | h2
    · exact key n (List.mem_append_right _ hn)
    · rw [h1, h2]

theorem free_spec {M : Names} {S : LSet} {n : Nat} (h : M.free S n = true) {l : Nat} (hl : S.has l = true) : M.at_ l ≠ n := by
  simp only [Names.free, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  intro he
  rcases names_cases (M := M) l with ⟨k, hk⟩ | h0
  · have := h1 _ hk
    simp only [hl, Bool.not_true, Bool.false_or, he, Nat.beq_refl, Bool.false_eq_true] at this
  · rw [h0] at he; subst he
    simp only [hl, h0, Nat.beq_refl, Bool.not_true, Bool.or_self, Bool.false_eq_true] at h2

theorem inj_spec {M : Names} {S : LSet} (h : M.inj S = true) : ∀ a b, S.has a = true → S.has b = true → M.at_ a = M.at_ b → a = b := by
  simp only [Names.inj, List.all_eq_true] at h
  have one : ∀ a b, S.has a = true → S.has b = true → M.at_ a = M.at_ b → (∃ n, (a, n) ∈ M) → a = b := by
    intro a b ha hb he ⟨n, hn⟩
    have h1 := h _ hn
    simp only [ha, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h1
    obtain ⟨h1, h2⟩ := h1
    rcases names_cases (M := M) b with ⟨k, hk⟩ | h0
    · have := h2 _ hk
      simp only [hb, Bool.not_true, Bool.false_or, he, Nat.beq_refl, Bool.or_false] at this
      exact Nat.eq_of_beq_eq_true this
    · rw [he, h0, h0, hb, Nat.beq_refl] at h1
      simp only [Bool.not_true, Bool.or_false] at h1
      exact (Nat.eq_of_beq_eq_true h1).symm
  intro a b ha hb he
  rcases names_cases (M := M) a with h1 | h1
  · exact one a b ha hb he h1
  · rcases names_cases (M := M) b with h2 | h2
    · exact (one b a hb ha he.symm h2).symm
    · rw [← h1, he, h2]

theorem getD_foldr : ∀ (ex : List LSet) (d i : Nat), LSet.has (ex.getD d 0) i = true → LSet.has (ex.foldr (· ||| ·) 0) i = true
  | [], d, i, h => by simp [LSet.has] at h
  | x :: ex, 0, i, h => by
    simp only [List.getD_cons_zero] at h
    simp only [List.foldr_cons]; rw [LSet.has_or, h]; rfl
  | x :: ex, d + 1, i, h => by
    simp only [List.getD_cons_succ] at h
    simp only [List.foldr_cons]; rw [LSet.has_or, getD_foldr ex d i h, Bool.or_true]

/-- Where the locals of `S` are. -/
def Names.Rel (M : Names) (S : LSet) (e e' : Nat → Word) : Prop := ∀ l, S.has l = true → e' (M.at_ l) = e l

/-- Any list `ss'` that ends as `ss` does, from locals that are the same where they are live. -/
def SimL (G : Nat → Bool) (P : Program) (ex : List LSet) (out L : LSet) (ss ss' : List Stmt) : Prop :=
  ∀ f top e e' m r, AgreeOn L e' e → execG G P f top ss e m = some r → DceOk G P top ex out ss' e' m r

theorem AgreeOn.symm {S : LSet} {e e' : Nat → Word} (h : AgreeOn S e e') : AgreeOn S e' e := fun i hi => (h i hi).symm

variable {G : Nat → Bool} {P : Program}

theorem SimL.refl (ex : List LSet) (out : LSet) (ss : List Stmt) : SimL G P ex out (Stmt.liveL 0 ex out ss) ss ss := by
  intro f top e e' m r hA h
  obtain ⟨e1', h1, h2⟩ := live_sound G P f top ss ex out e e' m r.1 r.2.1 r.2.2 hA.symm h
  exact ⟨e1', .of h1, h2.symm⟩

theorem endLive_early {ex : List LSet} {out L : LSet} {r : Res} (h : r ≠ .done) : endLive ex out r = endLive ex L r := by
  cases r with
  | done => exact absurd rfl h
  | _ => rfl

theorem SimL.cons {ex : List LSet} {out L K : LSet} {s : Stmt} {r s' r' : List Stmt} (h1 : SimL G P ex K L [s] s') (h2 : SimL G P ex out K r r') :
    SimL G P ex out L (s :: r) (s' ++ r') := by
  intro f top e e' m x hA h
  rcases execG_cons h with ⟨e1, m1, h3, f', -, h4⟩ | ⟨h3, hr⟩
  · obtain ⟨e1', x1, x2⟩ := h1 _ _ _ _ _ _ hA h3
    obtain ⟨e2', y1, y2⟩ := h2 _ _ _ _ _ _ x2 h4
    exact ⟨e2', x1.append y1, y2⟩
  · obtain ⟨e1', x1, x2⟩ := h1 _ _ _ _ _ _ hA h3
    exact ⟨e1', x1.early hr, by rw [endLive_early hr]; exact x2⟩

theorem execG_nil {f top : Nat} {e m r} (h : execG G P f top [] e m = some r) : r = (.done, e, m) := by
  cases f with
  | zero => simp [execG] at h
  | succ f => simp only [execG, Option.some.injEq] at h; exact h.symm

theorem SimL.cond {ex : List LSet} {out La Lb : LSet} {o : Operand} {a b a' b' : List Stmt} (ha : SimL G P ex out La a a') (hb : SimL G P ex out Lb b b') :
    SimL G P ex out (o.uses ||| (La ||| Lb)) [.cond o a b] [.cond o a' b'] := by
  intro f top e e' m r hA h
  cases f with
  | zero => simp [execG] at h
  | succ f =>
  simp only [execG] at h
  cases hc : execG G P f top (if o.val e ≠ 0#32 then a else b) e m with
  | none => rw [hc] at h; simp at h
  | some y =>
  rw [hc] at h
  have hy : r = y := by
    obtain ⟨r1, e1, m1⟩ := y
    cases r1 with
    | done => exact execG_nil h
    | _ => simp only [Option.some.injEq] at h; exact h.symm
  subst hy
  have hv : o.val e' = o.val e := Operand.val_on hA.left
  have fold : ∀ e1, Runs G P top (if o.val e ≠ 0#32 then a' else b') e' m (r.1, e1, r.2.2) → Runs G P top [.cond o a' b'] e' m (r.1, e1, r.2.2) := by
    intro e1 ⟨f0, h0⟩
    refine .of (f := f0 + 2) ?_
    simp only [execG, hv]
    rw [h0 _ (by omega)]
    obtain ⟨r1, e1, m1⟩ := r
    cases r1 <;> rfl
  by_cases h0 : o.val e ≠ 0#32
  · rw [if_pos h0] at hc
    obtain ⟨e1, x1, x2⟩ := ha _ _ _ _ _ _ hA.right.left hc
    exact ⟨e1, fold e1 (by rw [if_pos h0]; exact x1), x2⟩
  · rw [if_neg h0] at hc
    obtain ⟨e1, x1, x2⟩ := hb _ _ _ _ _ _ hA.right.right hc
    exact ⟨e1, fold e1 (by rw [if_neg h0]; exact x1), x2⟩

theorem SimL.block {ex : List LSet} {out L : LSet} {b b' : List Stmt} (hb : SimL G P (out :: ex) out L b b') : SimL G P ex out L [.block b] [.block b'] := by
  intro f top e e' m r hA h
  cases f with
  | zero => simp [execG] at h
  | succ f =>
  simp only [execG] at h
  cases hc : execG G P f top b e m with
  | none => rw [hc] at h; simp at h
  | some y =>
  rw [hc] at h
  obtain ⟨e1', ⟨f0, hs⟩, hR⟩ := hb _ _ _ _ _ _ hA hc
  obtain ⟨r1, e1, m1⟩ := y
  have hs := hs (f0 + 1) (by omega)
  cases r1 with
  | done => have := execG_nil h; subst this
            exact ⟨e1', .of (f := f0 + 2) (by simp only [execG, hs]), hR⟩
  | exit d => cases d with
    | zero => have := execG_nil h; subst this
              exact ⟨e1', .of (f := f0 + 2) (by simp only [execG, hs]), hR⟩
    | succ d => simp only [Option.some.injEq] at h; subst h
                exact ⟨e1', .of (f := f0 + 2) (by simp only [execG, hs]), hR⟩
  | _ => simp only [Option.some.injEq] at h; subst h
         exact ⟨e1', .of (f := f0 + 2) (by simp only [execG, hs]), hR⟩

theorem SimL.loop {ex : List LSet} {out H L : LSet} {b b' : List Stmt} (hsub : ∀ i, L.has i = true → H.has i = true)
    (hb : SimL G P (H :: ex) H L b b') : SimL G P ex out H [.loop b] [.loop b'] := by
  intro f
  induction f with
  | zero => intro top e e' m r _ h; simp [execG] at h
  | succ f ih =>
  intro top e e' m r hR h
  simp only [execG] at h
  cases hc : execG G P f top b e m with
  | none => rw [hc] at h; simp at h
  | some y =>
  rw [hc] at h
  obtain ⟨e1', ⟨f1, hs⟩, hR1⟩ := hb _ _ _ _ _ _ (fun i hi => hR i (hsub i hi)) hc
  obtain ⟨r1, e1, m1⟩ := y
  cases r1 with
  | done =>
    obtain ⟨e2, ⟨f2, h1⟩, h2⟩ := ih _ _ _ _ _ hR1 h
    exact ⟨e2, .of (f := f1 + f2 + 1) (by simp only [execG, hs (f1 + f2) (by omega)]; exact h1 _ (by omega)), h2⟩
  | exit d => cases d with
    | zero =>
      obtain ⟨e2, ⟨f2, h1⟩, h2⟩ := ih _ _ _ _ _ hR1 h
      exact ⟨e2, .of (f := f1 + f2 + 1) (by simp only [execG, hs (f1 + f2) (by omega)]; exact h1 _ (by omega)), h2⟩
    | succ d => simp only [Option.some.injEq] at h; subst h
                exact ⟨e1', .of (f := f1 + 1) (by simp only [execG, hs f1 (Nat.le_refl _)]), hR1⟩
  | _ => simp only [Option.some.injEq] at h; subst h
         exact ⟨e1', .of (f := f1 + 1) (by simp only [execG, hs f1 (Nat.le_refl _)]), hR1⟩

theorem Rvalue.within_uses (rv : Rvalue) : rv.within rv.uses.has = true := by
  cases rv with
  | binary op a b =>
    simp only [Rvalue.within, Rvalue.uses, Bool.and_eq_true]
    constructor
    · cases a <;> simp [Operand.within, Operand.uses, LSet.has_or, LSet.has_one]
    · cases b <;> simp [Operand.within, Operand.uses, LSet.has_or, LSet.has_one]
  | elem a b =>
    simp only [Rvalue.within, Rvalue.uses, Bool.and_eq_true]
    constructor
    · cases a <;> simp [Operand.within, Operand.uses, LSet.has_or, LSet.has_one]
    · cases b <;> simp [Operand.within, Operand.uses, LSet.has_or, LSet.has_one]
  | elemH x a b =>
    simp only [Rvalue.within, Rvalue.uses, Bool.and_eq_true]
    constructor
    · cases a <;> simp [Operand.within, Operand.uses, LSet.has_or, LSet.has_one]
    · cases b <;> simp [Operand.within, Operand.uses, LSet.has_or, LSet.has_one]
  | addrOf l => rfl
  | use o => cases o <;> simp [Rvalue.within, Rvalue.uses, Operand.within, Operand.uses, LSet.has_one]
  | unary op o => cases o <;> simp [Rvalue.within, Rvalue.uses, Operand.within, Operand.uses, LSet.has_one]
  | load w o => cases o <;> simp [Rvalue.within, Rvalue.uses, Operand.within, Operand.uses, LSet.has_one]

/-- One statement with the names `M1`, from any locals that have the live ones there. -/
theorem ren_step {ex : List LSet} {L : LSet} {M1 : Names} {s : Stmt} {top f : Nat} {e e' m r}
    (hR : M1.Rel (s.live 0 ex L) e e') (h1 : s.withinC (s.names ||| L ||| exitLive ex s).has = true)
    (h2 : M1.inj (s.names ||| L ||| exitLive ex s) = true) (h3 : M1.agree [] (exitLive ex s) = true)
    (h : execG G P f top [s] e m = some r) :
    ∃ e1, Runs G P top [s.ren M1.at_ 0] e' m (r.1, e1, r.2.2) ∧
      (r.1 = .done → M1.Rel L r.2.1 e1) ∧ (r.1 ≠ .done → AgreeOn (endLive ex L r.1) e1 r.2.1) := by
  generalize hU : s.names ||| L ||| exitLive ex s = U at h1 h2
  have uL : ∀ l, L.has l = true → U.has l = true := fun l hl => by rw [← hU, LSet.has_or, LSet.has_or, hl, Bool.or_true, Bool.true_or]
  have uX : ∀ l, (exitLive ex s).has l = true → U.has l = true := fun l hl => by rw [← hU, LSet.has_or, hl, Bool.or_true]
  let e0 : Nat → Word := fun l => if U.has l then e' (M1.at_ l) else e l
  have hA : AgreeOn (Stmt.liveL 0 ex L [s]) e e0 := fun l hl => by
    show e l = if U.has l then e' (M1.at_ l) else e l
    split
    · exact (hR l hl).symm
    · rfl
  obtain ⟨e1, x1, x2⟩ := live_sound G P f top [s] ex L e e0 m r.1 r.2.1 r.2.2 hA h
  have hw : Stmt.withinCL U.has [s] = true := by simp only [Stmt.withinCL, h1, Bool.and_true]
  have hs := ord_execG G P f top [s] M1.at_ U.has e0 e' m (inj_spec h2) hw (fun l hl => by
    show _ = if U.has l then e' (M1.at_ l) else e l
    rw [if_pos hl])
  rw [x1] at hs
  cases hq : execG G P f top (Stmt.renL M1.at_ 0 [s]) e' m with
  | none => rw [hq] at hs; exact hs.elim
  | some y =>
  rw [hq] at hs
  obtain ⟨r2, e2, m2⟩ := y
  obtain ⟨hr, hm, he⟩ := hs
  subst hr hm
  refine ⟨e2, .of hq, fun hd l hl => ?_, fun hd l hl => ?_⟩
  · rw [he l (uL l hl)]
    rw [hd] at x2
    exact (x2 l hl).symm
  · have hx : (exitLive ex s).has l = true := by
      cases hr1 : r.1 with
      | done => exact absurd hr1 hd
      | ret v => rw [hr1] at hl; simp [endLive, LSet.has] at hl
      | abort => rw [hr1] at hl; simp [endLive, LSet.has] at hl
      | exit d =>
        rw [hr1] at hl
        simp only [endLive] at hl
        have hlen : d < ex.length := Nat.lt_of_not_le fun hle => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle] at hl; simp [LSet.has] at hl
        have hex : s.exits d = true := by
          cases hx : s.exits d with
          | true => rfl
          | false =>
            have := (lower_exec G P f d top [s] e m r (by simp only [Stmt.exitsL, hx, Bool.or_self]) h).2
            exact absurd hr1 this
        unfold exitLive
        rw [if_pos (List.any_eq_true.mpr ⟨d, List.mem_range.mpr hlen, hex⟩)]
        exact getD_foldr ex d l hl
    have hid : M1.at_ l = l := agree_spec h3 hx
    have := he l (uX l hx)
    rw [hid] at this
    rw [this]
    exact (x2 l hl).symm

theorem renameL_exec {ex : List LSet} {out : LSet} : ∀ (ss : List Stmt) (ps : List (Names × Names)) (M : Names) (ss' : List Stmt),
    renameL ex out ps M ss = some ss' → ∀ f top e e' m r, M.Rel (Stmt.liveL 0 ex out ss) e e' → execG G P f top ss e m = some r →
    DceOk G P top ex out ss' e' m r := by
  intro ss
  induction ss with
  | nil =>
    intro ps M ss' h f top e e' m r hR hr
    unfold renameL at h
    have h' : (if M.agree [] out then some [] else none) = some ss' := by cases ps <;> exact h
    split at h'
    · rename_i hM
      simp only [Option.some.injEq] at h'; subst h'
      have := execG_nil hr; subst this
      exact ⟨e', .of (f := 1) (by simp only [execG]), fun l hl => by
        have h1 := hR l hl
        rw [show M.at_ l = l from agree_spec hM hl] at h1; exact h1⟩
    · cases h'
  | cons s rest ih =>
    intro ps M ss' h f top e e' m r hR hr
    cases ps with
    | nil => simp [renameL] at h
    | cons p ps =>
    obtain ⟨M1, M2⟩ := p
    simp only [renameL] at h
    split at h
    · cases h
    rename_i hM
    have hM : M.agree M1 (s.live 0 ex (Stmt.liveL 0 ex out rest)) = true := by simpa using hM
    split at h
    rotate_left
    · cases h
    rename_i s' r' hs' hr'
    simp only [Option.some.injEq] at h; subst h
    generalize hL : Stmt.liveL 0 ex out rest = L at *
    have hR1 : M1.Rel (s.live 0 ex L) e e' := fun l hl => by
      rw [← agree_spec hM hl]; exact hR l (by simp only [Stmt.liveL, hL]; exact hl)
    -- one statement
    have step : ∀ x, execG G P f top [s] e m = some x → ∃ e1, Runs G P top [s'] e' m (x.1, e1, x.2.2) ∧
        (x.1 = .done → M2.Rel L x.2.1 e1) ∧ (x.1 ≠ .done → AgreeOn (endLive ex L x.1) e1 x.2.1) := by
      intro x hx
      split at hs'
      · rename_i l rv _
        split at hs'
        rotate_left
        · cases hs'
        rename_i hc
        simp only [Option.some.injEq] at hs'; subst hs'
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hc1, hc2⟩ := hc
        cases f with
        | zero => simp [execG] at hx
        | succ f =>
        simp only [execG] at hx
        cases hv : rv.evalG G e m top with
        | none => rw [hv] at hx; simp at hx
        | some v =>
        rw [hv] at hx; have := execG_nil hx; subst this
        have hu : ∀ i, rv.uses.has i = true → e' (M1.at_ i) = e i := fun i hi => hR1 i (by
          simp only [Stmt.live, LSet.has_zero, Bool.false_eq_true, if_false]
          rw [LSet.has_or, hi, Bool.or_true])
        have hd : ∀ i, (L.del (LSet.one l)).has i = true → e' (M1.at_ i) = e i := fun i hi => hR1 i (by
          simp only [Stmt.live, LSet.has_zero, Bool.false_eq_true, if_false]
          rw [LSet.has_or, hi]; rfl)
        have hv' : (rv.ren M1.at_ 0).evalG G e' m top = some v := by
          have := Rvalue.ren_evalG (G := G) (S := 0) (r := M1.at_) (u := rv.uses.has) hu m top rv rv.within_uses
          rw [this]; exact hv
        refine ⟨setL e' (M2.at_ l) v, .of (f := 2) (by simp only [execG, hv']), fun _ i hi => ?_, fun h => absurd rfl h⟩
        by_cases hil : i = l
        · subst hil; simp [setL]
        · have hi' : (L.del (LSet.one l)).has i = true := by
            rw [LSet.has_del, hi, LSet.has_one]; simp [Ne.symm hil]
          have h1 := agree_spec hc1 hi'
          have h2 := free_spec hc2 hi'
          rw [← h1]
          simp only [setL, if_neg h2, if_neg hil]
          exact hd i hi'
      · split at hs'
        rotate_left
        · cases hs'
        rename_i hc
        simp only [Option.some.injEq] at hs'; subst hs'
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩ := hc
        obtain ⟨e1, x1, x2, x3⟩ := ren_step hR1 hc1 hc2 hc3 hx
        exact ⟨e1, x1, fun hd l hl => by rw [← agree_spec hc4 hl]; exact x2 hd l hl, x3⟩
    rcases execG_cons hr with ⟨e1, m1, h1, f', -, h2⟩ | ⟨h1, hne⟩
    · obtain ⟨e1', x1, x2, -⟩ := step _ h1
      obtain ⟨e2', y1, y2⟩ := ih ps M2 r' hr' f' top e1 e1' m1 r (x2 rfl) h2
      exact ⟨e2', x1.append y1, y2⟩
    · obtain ⟨e1', x1, -, x3⟩ := step _ h1
      exact ⟨e1', x1.early hne, by rw [endLive_early hne]; exact x3 hne⟩

mutual
theorem web_sim (W : LSet) : ∀ (s : Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (s.live 0 ex out) [s] [s.web W ex out]
  | .cond o a b, ex, out => .cond (webL_sim W a ex out) (webL_sim W b ex out)
  | .block b, ex, out => .block (webL_sim W b (out :: ex) out)
  | .loop b, ex, out => .loop (loopHead_closed 0 ex b) (webL_sim W b _ _)
  | .assign l rv, ex, out => SimL.refl ex out [.assign l rv]
  | .store w p v, ex, out => SimL.refl ex out [.store w p v]
  | .call l f args, ex, out => SimL.refl ex out [.call l f args]
  | .exit d, ex, out => SimL.refl ex out [.exit d]
  | .ret o, ex, out => SimL.refl ex out [.ret o]
  | .abort, ex, out => SimL.refl ex out [.abort]
theorem webL_sim (W : LSet) : ∀ (ss : List Stmt) (ex : List LSet) (out : LSet), SimL G P ex out (Stmt.liveL 0 ex out ss) ss (Stmt.webL W ex out ss)
  | [], ex, out => SimL.refl ex out _
  | s :: r, ex, out => by
    unfold Stmt.webL
    split
    · cases hq : renameL ex out (pickNames W ex out (s :: r)) [] (s :: r) with
      | none => exact SimL.refl ex out _
      | some ss' => exact fun f top e e' m x hA h => renameL_exec _ _ _ _ hq f top e e' m x (fun l hl => hA l hl) h
    · exact .cons (web_sim W s ex _) (webL_sim W r ex out)
end

theorem names_carries (G : Nat → Bool) (P : Program) : Carries G P (P.map Fn.names) where
  params name := params_map (F := Fn.names) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keep_params _ _) P name
  run f top l name args e m r _ h := by
    obtain ⟨f0, x⟩ := prog_pass (F := Fn.names) (K := fun _ => True) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keeps_keep _ _)
      (fun _ _ _ _ => trivial) false (by simp) (fun g G top e m x _ _ hx => Fn.keep_cases
        (C := fun g => ∃ e1, Runs G (P.map Fn.names) top g.body e m (x.1, e1, x.2.2)) ⟨x.2.1, hx⟩ fun _ => by
          obtain ⟨k, hx⟩ := hx
          obtain ⟨e1, h1, -⟩ := webL_sim (G := G) _ g.body [] 0 k top e e m x (fun _ _ => rfl) (hx k (Nat.le_refl _))
          exact ⟨e1, h1⟩) f G top _ e m r trivial (by simp) h
    exact ⟨f0, x f0 (Nat.le_refl _)⟩

/-! ## The steps of a counter -/

/-- `x + c` where `x` is known as `y + d`. -/
def SFacts.addAdd (F : SFacts) : Rvalue → Rvalue
  | .binary .add (.loc x) (.const c) => match F.findSome? fun
      | (l, .is (.binary .add (.loc y) (.const d))) => if l = x then some (y, d) else none
      | _ => none with
    | some (y, d) => .binary .add (.loc y) (.const (d + c))
    | none => .binary .add (.loc x) (.const c)
  | rv => rv

theorem addAdd_val {F : SFacts} {rv : Rvalue} {e m top v} (hF : F.Hold e) (h : rv.evalG G e m top = some v) :
    (F.addAdd rv).evalG G e m top = some v := by
  unfold SFacts.addAdd
  split
  · rename_i x c
    split
    · rename_i y d hf
      obtain ⟨⟨l, fx⟩, hx, hs⟩ := List.exists_of_findSome?_eq_some hf
      have hv := hF _ hx
      split at hs
      · rename_i heq
        cases heq
        split at hs
        · rename_i hl; subst hl
          simp only [Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
          simp only [SFact.Holds, Rvalue.pureVal, canApplyB, if_true, apply, Option.some.injEq, Operand.val] at hv
          simp only [Rvalue.evalG, Rvalue.eval, canApplyB, if_true, apply, Operand.val, Option.some.injEq] at h ⊢
          rw [← h, ← hv, BitVec.add_assoc]
        · cases hs
      · cases hs
    · exact h
  · exact h

def adding : SimpWith := { norm := SFacts.addAdd, rv := SFacts.chain }

theorem adding_ok : adding.Ok := ⟨addAdd_val, chain_val, fun _ h => h⟩

/-- Own names, one step for a counter, and nothing that nobody reads. -/
def Program.weave (P : Program) : Program := (Program.simpWith adding (P.map Fn.names)).dce 8

theorem weave_carries (G : Nat → Bool) (P : Program) : Carries G P P.weave :=
  ((names_carries G P).trans (simpWith_carries adding_ok G _)).trans (dce_carries 8 G _)

end Vspa.Backend.Mir
