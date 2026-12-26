/-
The pass that gives the locals of a function other places in its frame (docs/REGALLOC.md).

`ld [sp-k]` reaches the locals below `maxNear` only. With homes, a local that stays in the frame has to be one of them, and a
function may have more locals than that. `Program.orderBy` exchanges numbers: the locals that need their word go to the front,
those in registers to the back. The frame keeps its size and every array its place, so a function may call others, unlike in
the layout pass (Layout.lean), which makes room.
-/
import VspaModel.Backend.PassLink

namespace Vspa.Backend.Mir
open Vspa.Backend

mutual
/-- Every local the statement names is in `u`. -/
def Stmt.withinC (u : Nat → Bool) : Stmt → Bool
  | .assign l rv => u l && rv.within u
  | .store _ p v => p.within u && v.within u
  | .call l _ args => u l && args.all (·.within u)
  | .cond o a b => o.within u && Stmt.withinCL u a && Stmt.withinCL u b
  | .block b | .loop b => Stmt.withinCL u b
  | .exit _ | .abort => true
  | .ret o => o.within u
def Stmt.withinCL (u : Nat → Bool) : List Stmt → Bool
  | [] => true
  | s :: rest => s.withinC u && Stmt.withinCL u rest
end

/-! ## The pass -/

/-- The new number of local `l`: the parameters keep theirs, `names[i]` gets `places[i]`. -/
def ordNum (p : Nat) (names places : List Nat) (l : Nat) : Nat :=
  if l < p then l else places.getD (names.idxOf l) 0

/-- No number twice. In this form the kernel computes it. -/
def distinct : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y => !Nat.beq x y) && distinct xs

theorem distinct_nodup : ∀ {l : List Nat}, distinct l = true → l.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    simp only [distinct, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨fun hx => by have := h.1 x hx; simp at this, distinct_nodup h.2⟩

/-- What the proof needs: `names` has every local of the body that is no parameter, and the places are different ones behind the
parameters. -/
def Fn.orderOk (f : Fn) (names places : List Nat) : Bool :=
  Stmt.withinCL (fun l => Nat.blt l f.params || names.contains l) f.body && Nat.beq names.length places.length &&
    places.all (Nat.ble f.params ·) && distinct places

def Fn.orderAs (f : Fn) (names places : List Nat) : Fn := { f with body := Stmt.renL (ordNum f.params names places) 0 f.body }

/-- The pass, with the numbers written down by function. -/
def Program.orderBy (ord : List (String × List Nat × List Nat)) (P : Program) : Program :=
  if P.all (Stmt.arityL P ·.body) then P.map fun g => match ord.lookup g.name with
    | some (ns, ps) => if g.orderOk ns ps then g.keep (g.orderAs ns ps) else g
    | none => g
  else P

/-! ## The new program runs as the old one -/

theorem getD_get {l : List Nat} {i : Nat} (h : i < l.length) : l.getD i 0 = l[i] := by
  simp [List.getD, List.getElem?_eq_getElem h]

theorem ordNum_inj {p : Nat} {names places : List Nat} (hl : names.length = places.length) (hp : ∀ x ∈ places, p ≤ x)
    (hn : places.Nodup) {a b : Nat} (ha : (Nat.blt a p || names.contains a) = true) (hb : (Nat.blt b p || names.contains b) = true)
    (h : ordNum p names places a = ordNum p names places b) : a = b := by
  have key : ∀ x, ¬ x < p → (Nat.blt x p || names.contains x) = true → ∃ hi : names.idxOf x < places.length,
      x ∈ names ∧ ordNum p names places x = places[names.idxOf x] := by
    intro x hx hu
    simp only [Bool.or_eq_true, Nat.blt_eq, List.contains_iff_mem] at hu
    have hm := hu.resolve_left hx
    have hi : names.idxOf x < places.length := hl ▸ List.idxOf_lt_length_of_mem hm
    exact ⟨hi, hm, by rw [ordNum, if_neg hx, getD_get hi]⟩
  by_cases h1 : a < p <;> by_cases h2 : b < p
  · simpa only [ordNum, if_pos h1, if_pos h2] using h
  · obtain ⟨hi, -, e⟩ := key b h2 hb
    rw [e, ordNum, if_pos h1] at h
    have := hp _ (List.getElem_mem hi); omega
  · obtain ⟨hi, -, e⟩ := key a h1 ha
    rw [e, ordNum, if_pos h2] at h
    have := hp _ (List.getElem_mem hi); omega
  · obtain ⟨hi, ma, e⟩ := key a h1 ha
    obtain ⟨hj, mb, e'⟩ := key b h2 hb
    rw [e, e'] at h
    have hij : names.idxOf a = names.idxOf b := (List.getElem_inj hn).mp h
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ma)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem mb)
    rw [← h1, ← h2]; simp only [hij]

theorem Operand.ren_id (o : Operand) : o.ren id = o := by cases o <;> rfl

mutual
theorem Stmt.ren_id : ∀ s : Stmt, s.ren id 0 = s
  | .assign l rv => by cases rv <;> simp [Stmt.ren, Rvalue.ren, Operand.ren_id]
  | .store _ p v => by simp [Stmt.ren, Operand.ren_id]
  | .call l f args => by
    have : (args.map fun o => o.ren id) = args := by simp [Operand.ren_id]
    simp only [Stmt.ren, this, id]
  | .cond o a b => by simp only [Stmt.ren, Operand.ren_id, Stmt.renL_id a, Stmt.renL_id b]
  | .block b => by simp only [Stmt.ren, Stmt.renL_id b]
  | .loop b => by simp only [Stmt.ren, Stmt.renL_id b]
  | .exit _ | .abort => rfl
  | .ret o => by simp only [Stmt.ren, Operand.ren_id]
theorem Stmt.renL_id : ∀ ss : List Stmt, Stmt.renL id 0 ss = ss
  | [] => rfl
  | s :: rest => by simp only [Stmt.renL, Stmt.ren_id s, Stmt.renL_id rest]
end

theorem Operand.within_all (o : Operand) : o.within (fun _ => true) = true := by cases o <;> rfl

mutual
theorem Stmt.withinC_all : ∀ s : Stmt, s.withinC (fun _ => true) = true
  | .assign l rv => by cases rv <;> simp [Stmt.withinC, Rvalue.within, Operand.within_all]
  | .store _ p v => by simp [Stmt.withinC, Operand.within_all]
  | .call l f args => by simp [Stmt.withinC, Operand.within_all]
  | .cond o a b => by simp [Stmt.withinC, Operand.within_all, Stmt.withinCL_all a, Stmt.withinCL_all b]
  | .block b => by simp only [Stmt.withinC, Stmt.withinCL_all b]
  | .loop b => by simp only [Stmt.withinC, Stmt.withinCL_all b]
  | .exit _ | .abort => rfl
  | .ret o => by simp only [Stmt.withinC, Operand.within_all]
theorem Stmt.withinCL_all : ∀ ss : List Stmt, Stmt.withinCL (fun _ => true) ss = true
  | [] => rfl
  | s :: rest => by simp only [Stmt.withinCL, Stmt.withinC_all s, Stmt.withinCL_all rest, Bool.and_self]
end

/-- What the pass does with a function: the numbers `r` for the locals in `u`, which has every one the body names. -/
structure Ren (g g' : Fn) (r : Nat → Nat) (u : Nat → Bool) : Prop where
  name : g'.name = g.name
  params : g'.params = g.params
  locals : g'.locals = g.locals
  body : g'.body = Stmt.renL r 0 g.body
  names : Stmt.withinCL u g.body = true
  inj : ∀ a b, u a = true → u b = true → r a = r b → a = b
  low : ∀ l, l < g.params → r l = l
  high : ∀ l, u l = true → g.params ≤ l → g.params ≤ r l

theorem Ren.same (g : Fn) : Ren g g id fun _ => true :=
  ⟨rfl, rfl, rfl, (Stmt.renL_id _).symm, Stmt.withinCL_all _, fun _ _ _ _ h => h, fun _ _ => rfl, fun _ _ h => h⟩

theorem Fn.orderAs_ren {g : Fn} {names places : List Nat} (h : g.orderOk names places = true) :
    Ren g (g.orderAs names places) (ordNum g.params names places) fun l => Nat.blt l g.params || names.contains l := by
  simp only [Fn.orderOk, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h4 := distinct_nodup h4
  have h3 : ∀ x ∈ places, g.params ≤ x := fun x hx => Nat.le_of_ble_eq_true (h3 x hx)
  refine ⟨rfl, rfl, rfl, rfl, h1, fun a b => ordNum_inj h2 h3 h4, fun l hl => if_pos hl, fun l hu hl => ?_⟩
  simp only [Bool.or_eq_true, Nat.blt_eq, List.contains_iff_mem] at hu
  have hi : names.idxOf l < places.length := h2 ▸ List.idxOf_lt_length_of_mem (hu.resolve_left (by omega))
  rw [ordNum, if_neg (by omega), getD_get hi]
  exact h3 _ (List.getElem_mem hi)

/-- **Renamed code runs as the old one**, in the same program. -/
theorem ord_execG (G : Nat → Bool) (P : Program) :
    ∀ f top ss (r : Nat → Nat) (u : Nat → Bool) (e e' : Nat → Word) (m : Nat → Half),
      (∀ a b, u a = true → u b = true → r a = r b → a = b) →
      Stmt.withinCL u ss = true → (∀ l, u l = true → e' (r l) = e l) →
      Same r u (execG G P f top (Stmt.renL r 0 ss) e' m) (execG G P f top ss e m) := by
  intro f
  induction f with
  | zero => intro top ss r u e e' m _ _ _; simp only [execG, Same]
  | succ f ih =>
    intro top ss r u e e' m hr hw he
    cases ss with
    | nil => simp only [Stmt.renL, execG, Same]; exact ⟨trivial, trivial, he⟩
    | cons s rest =>
      have hw0 := hw
      simp only [Stmt.withinCL, Bool.and_eq_true] at hw
      obtain ⟨hs, hrest⟩ := hw
      have next := fun e e' m h => ih top rest r u e e' m hr hrest h
      cases s with
      | assign l rv =>
        simp only [Stmt.withinC, Bool.and_eq_true] at hs
        have hv := Rvalue.ren_evalG (G := G) (S := 0) he m top rv hs.2
        rw [Nat.mul_zero, Nat.sub_zero] at hv
        simp only [Stmt.renL, Stmt.ren, execG, hv]
        cases rv.evalG G e m top with
        | none => simp only [Same]
        | some v => exact next _ _ m (setL_ren hr he hs.1 v)
      | store w p v =>
        simp only [Stmt.withinC, Bool.and_eq_true] at hs
        simp only [Stmt.renL, Stmt.ren, execG, Operand.ren_val he p hs.1, Operand.ren_val he v hs.2]
        split
        · exact next _ _ _ he
        · simp only [Same]
      | call l g args =>
        simp only [Stmt.withinC, Bool.and_eq_true, List.all_eq_true] at hs
        have hv : (args.map (Operand.ren r)).map (·.val e') = args.map (·.val e) := by
          rw [List.map_map]
          exact List.map_congr_left fun o ho => Operand.ren_val he o (hs.2 o ho)
        cases g with
        | foreign g =>
          simp only [Stmt.renL, Stmt.ren]
          rw [execG_foreign, execG_foreign, hv]
          split
          · refine next _ _ _ ?_
            unfold Foreign.put
            split
            · exact setL_ren hr he hs.1 _
            · exact he
          · simp only [Same]
        | fn name =>
          have e0 : (fun i => if h : i < (args.map (Operand.ren r)).length then (args.map (Operand.ren r))[i].val e' else 0#32) =
              fun i => if h : i < args.length then args[i].val e else 0#32 := by
            funext i
            simp only [List.length_map, List.getElem_map]
            split
            · next h => exact Operand.ren_val he _ (hs.2 _ (List.getElem_mem h))
            · rfl
          simp only [Stmt.renL, Stmt.ren, execG]
          cases hg : P.find? (·.name == name) with
          | none => simp only [Same]
          | some g =>
            simp only []
            rw [e0, List.length_map]
            generalize called _ G _ m = c
            rcases c with _ | ⟨r1, e1, m1⟩
            · trivial
            cases r1 with
            | ret v => exact next _ _ _ (setL_ren hr he hs.1 v)
            | abort => exact ⟨rfl, rfl, he⟩
            | done => trivial
            | exit d => trivial
      | cond o a b =>
        simp only [Stmt.withinC, Bool.and_eq_true] at hs
        have h1 : Same r u
            (execG G P f top (if (o.ren r).val e' ≠ 0#32 then Stmt.renL r 0 a else Stmt.renL r 0 b) e' m)
            (execG G P f top (if o.val e ≠ 0#32 then a else b) e m) := by
          rw [Operand.ren_val he o hs.1.1]
          split
          · exact ih _ _ _ _ _ _ _ hr hs.1.2 he
          · exact ih _ _ _ _ _ _ _ hr hs.2 he
        simp only [Stmt.renL, Stmt.ren, execG]
        revert h1
        generalize execG G P f top _ e' m = x
        generalize execG G P f top (if o.val e ≠ 0#32 then a else b) e m = y
        intro h1
        rcases x with _ | ⟨a1, e1, m1⟩ <;> rcases y with _ | ⟨a2, e2, m2⟩ <;> simp only [Same] at h1 ⊢
        obtain ⟨rfl, rfl, h1⟩ := h1
        cases a1 with
        | done => exact next _ _ _ h1
        | _ => exact ⟨rfl, rfl, h1⟩
      | block b =>
        have h1 := ih top b r u e e' m hr (by simpa only [Stmt.withinC] using hs) he
        simp only [Stmt.renL, Stmt.ren, execG]
        revert h1
        generalize execG G P f top _ e' m = x
        generalize execG G P f top b e m = y
        intro h1
        rcases x with _ | ⟨a1, e1, m1⟩ <;> rcases y with _ | ⟨a2, e2, m2⟩ <;> simp only [Same] at h1 ⊢
        obtain ⟨rfl, rfl, h1⟩ := h1
        rcases a1 with _ | d | v | _
        · exact next _ _ _ h1
        · cases d with
          | zero => exact next _ _ _ h1
          | succ d => exact ⟨rfl, rfl, h1⟩
        · exact ⟨rfl, rfl, h1⟩
        · exact ⟨rfl, rfl, h1⟩
      | loop b =>
        have h1 := ih top b r u e e' m hr (by simpa only [Stmt.withinC] using hs) he
        have again := fun e e' m h => ih top (.loop b :: rest) r u e e' m hr hw0 h
        simp only [Stmt.renL, Stmt.ren] at again
        simp only [Stmt.renL, Stmt.ren, execG]
        revert h1
        generalize execG G P f top (Stmt.renL r 0 b) e' m = x
        generalize execG G P f top b e m = y
        intro h1
        rcases x with _ | ⟨a1, e1, m1⟩ <;> rcases y with _ | ⟨a2, e2, m2⟩ <;> simp only [Same] at h1 ⊢
        obtain ⟨rfl, rfl, h1⟩ := h1
        rcases a1 with _ | d | v | _
        · exact again _ _ _ h1
        · cases d with
          | zero => exact again _ _ _ h1
          | succ d => exact ⟨rfl, rfl, h1⟩
        · exact ⟨rfl, rfl, h1⟩
        · exact ⟨rfl, rfl, h1⟩
      | exit d => simp only [Stmt.renL, Stmt.ren, execG, Same]; exact ⟨trivial, trivial, he⟩
      | ret o =>
        simp only [Stmt.withinC] at hs
        simp only [Stmt.renL, Stmt.ren, execG, Same, Operand.ren_val he o hs]
        exact ⟨trivial, trivial, he⟩
      | abort => simp only [Stmt.renL, Stmt.ren, execG, Same]; exact ⟨trivial, trivial, he⟩

/-- **The pass keeps every run of a call.** -/
theorem orderBy_carries (G : Nat → Bool) (ord : List (String × List Nat × List Nat)) (P : Program) :
    Carries G P (P.orderBy ord) := by
  let F : Fn → Fn := fun g => match ord.lookup g.name with
    | some (ns, ps) => if g.orderOk ns ps then g.keep (g.orderAs ns ps) else g
    | none => g
  have hF : ∀ g : Fn, g.keeps (F g) = true ∧ ∃ r u, Ren g (F g) r u := by
    intro g
    show g.keeps (match ord.lookup g.name with
      | some (ns, ps) => if g.orderOk ns ps then g.keep (g.orderAs ns ps) else g
      | none => g) = true ∧ ∃ r u, Ren g (match ord.lookup g.name with
      | some (ns, ps) => if g.orderOk ns ps then g.keep (g.orderAs ns ps) else g
      | none => g) r u
    split
    · split
      · next h =>
        exact ⟨Fn.keeps_keep _ _, Fn.keep_cases (C := fun x => ∃ r u, Ren g x r u) ⟨_, _, .same g⟩ fun _ => ⟨_, _, Fn.orderAs_ren h⟩⟩
      · exact ⟨Fn.keeps_self g, _, _, .same g⟩
    · exact ⟨Fn.keeps_self g, _, _, .same g⟩
  have hn : ∀ g, (F g).name = g.name := fun g => let ⟨_, _, _, h⟩ := hF g; h.name
  constructor
  · intro name
    unfold Program.orderBy
    split
    · exact params_map (F := F) hn (fun g => let ⟨_, _, _, h⟩ := hF g; h.params) P name
    · rfl
  · intro f top l name args e m r ha h
    unfold Program.orderBy
    split
    · next hP =>
      obtain ⟨f0, h0⟩ := prog_pass (F := F) (K := fun _ => True) hn (fun g => (hF g).1) (fun _ _ _ _ => trivial) true
        (fun _ g hg => List.all_eq_true.mp hP g hg) (fun g G top e m x _ hz hx => by
          obtain ⟨-, r, u, hR⟩ := hF g
          obtain ⟨k, hx⟩ := hx
          have h1 := ord_execG G (P.map F) k top g.body r u e e m hR.inj hR.names (by
            intro i hi
            by_cases h : i < g.params
            · rw [hR.low i h]
            · rw [hz rfl i (by omega), hz rfl _ (hR.high i hi (by omega))])
          rw [hx k (Nat.le_refl _), ← hR.body] at h1
          obtain ⟨a2, e2, m2⟩ := x
          revert h1
          cases h2 : execG G (P.map F) k top (F g).body e m with
          | none => simp only [Same]; exact False.elim
          | some y =>
            obtain ⟨a1, e1, m1⟩ := y
            simp only [Same]
            rintro ⟨rfl, rfl, -⟩
            exact ⟨e1, .of h2⟩) f G top _ e m r trivial (fun _ => ha) h
      exact ⟨f0, h0 f0 (Nat.le_refl _)⟩
    · exact ⟨f, h⟩

end Vspa.Backend.Mir
