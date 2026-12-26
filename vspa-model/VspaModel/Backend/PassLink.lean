/-
One form for every pass on the driver's MIR (docs/TRANSLATION.md).

The program theorem (`Pack/ProgPanic.lean`) is about the program that is compiled. Before that, passes change the program Rattle hands
over: the filled lines (`Program.fill`), the copied lines (`Program.copyLines`), the simplifier (`Program.simp`), the stepped addresses (`Program.stride`), the constants (`Program.conBy`), the layout (`Program.lay`), the first values (`Program.init`). `Carries G P P'` says that a
pass keeps every run of a call: where the guarded interpreter gives a call in `P` a result, it gives the call in `P'` the
same result, the same locals of the caller and the same memory. It speaks of a call, not of a body, so a pass may number the locals of a
function anew and give it more. It composes (`Carries.trans`), so a new pass needs only its own instance.
-/
import VspaModel.Backend.Near
import VspaModel.Backend.Init
import VspaModel.Backend.Fill
import VspaModel.Backend.CopyLoop
import VspaModel.Backend.Simp
import VspaModel.Backend.Stride
import VspaModel.Backend.Unroll
import VspaModel.Backend.Const
import VspaModel.Backend.Ifs

namespace Vspa.Backend.Mir
open Vspa.Backend

/-- **The pass from `P` to `P'` keeps every run of a call**, and the number of parameters of each function. The call passes at most
as many arguments as the function takes. -/
structure Carries (G : Nat → Bool) (P P' : Program) : Prop where
  params : ∀ name, (P'.find? (·.name == name)).map (·.params) = (P.find? (·.name == name)).map (·.params)
  run : ∀ (f top l : Nat) (name : String) (args : List Operand) (e : Nat → Word) (m : Nat → Half) (r : Res × (Nat → Word) × (Nat → Half)),
    Stmt.arityL P [.call l (.fn name) args] = true → execG G P f top [.call l (.fn name) args] e m = some r →
    ∃ f', execG G P' f' top [.call l (.fn name) args] e m = some r

theorem Carries.refl (G : Nat → Bool) (P : Program) : Carries G P P := ⟨fun _ => rfl, fun f _ _ _ _ _ _ _ _ h => ⟨f, h⟩⟩

theorem arity_call {P : Program} {l : Nat} {name : String} {args : List Operand} :
    Stmt.arityL P [.call l (.fn name) args] = match (P.find? (·.name == name)).map (·.params) with
      | some n => decide (args.length ≤ n)
      | none => true := by
  simp only [Stmt.arityL, Stmt.arity, Bool.and_true]
  cases P.find? (·.name == name) <;> rfl

theorem Carries.trans {G : Nat → Bool} {P Q R : Program} (h1 : Carries G P Q) (h2 : Carries G Q R) : Carries G P R :=
  ⟨fun n => (h2.params n).trans (h1.params n), fun f top l name args e m r ha h => by
    obtain ⟨f', h'⟩ := h1.run f top l name args e m r ha h
    exact h2.run f' top l name args e m r (by rw [arity_call, h1.params, ← arity_call]; exact ha) h'⟩

/-- A map over the functions that keeps names and parameters. -/
theorem find_map {F : Fn → Fn} (hn : ∀ g, (F g).name = g.name) (P : Program) (name : String) :
    (P.map F).find? (·.name == name) = (P.find? (·.name == name)).map F := by
  induction P with
  | nil => rfl
  | cons g P ih =>
    simp only [List.map_cons, List.find?_cons, hn]
    split
    · rfl
    · exact ih

theorem params_map {F : Fn → Fn} (hn : ∀ g, (F g).name = g.name) (hp : ∀ g, (F g).params = g.params) (P : Program) (name : String) :
    ((P.map F).find? (·.name == name)).map (·.params) = (P.find? (·.name == name)).map (·.params) := by
  rw [find_map hn]
  cases P.find? (·.name == name) with
  | none => rfl
  | some g => simp only [Option.map_some, hp]

/-! ## The first values, the filled lines and the simplifier -/

theorem init_carries (G : Nat → Bool) (P : Program) : Carries G P P.init where
  params name := by
    unfold Program.init; split
    · exact params_map (F := Fn.init) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keep_params _ _) P name
    · rfl
  run _ _ _ _ _ _ _ _ ha h := init_exec G P ha h

/-- `hTop`: the last word of the address space is not in the guard. -/
theorem fill_carries (G : Nat → Bool) (hTop : G (2 ^ 31 - 2) = false) (P : Program) : Carries G P P.fill where
  params name := params_map (F := Fn.fill) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keep_params _ _) P name
  run f top l name args e m r _ h := fill_exec G hTop P f top l (.fn name) args e m r h

/-- `hTop` as for `fill_carries`. -/
theorem copyLines_carries (G : Nat → Bool) (hTop : G (2 ^ 31 - 2) = false) (P : Program) : Carries G P P.copyLines where
  params name := params_map (F := Fn.repl copyLinesOf) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keep_params _ _) P name
  run f top l name args e m r _ h := copyLines_exec G hTop P f top l (.fn name) args e m r h

theorem simp_carries (G : Nat → Bool) (P : Program) : Carries G P P.simp where
  params name := params_map (F := Fn.simp) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keep_params _ _) P name
  run f top l name args e m r _ h := simp_exec G P f top l (.fn name) args e m r h

theorem simpWith_carries {H : SimpWith} (hH : H.Ok) (G : Nat → Bool) (P : Program) : Carries G P (P.simpWith H) where
  params name := params_map (F := Fn.simpWith H) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keep_params _ _) P name
  run f top l name args e m r _ h := simpWith_exec hH G P f top l (.fn name) args e m r h

theorem dce_carries (n : Nat) (G : Nat → Bool) (P : Program) : Carries G P (P.dce n) where
  params name := params_map (F := Fn.dce n _ _) (fun _ => Fn.dce_name _) (fun _ => Fn.dce_params _) P name
  run f top l name args e m r _ h := dce_exec_call n G P f top l (.fn name) args e m r h

/-- Whatever the limits are. -/
theorem unroll_carries (L : Limits) (G : Nat → Bool) (P : Program) : Carries G P (P.unroll L) :=
  ((simpWith_carries (unrolling_ok L) G P).trans (simp_carries G _)).trans (dce_carries 16 G _)

theorem tidy_carries (G : Nat → Bool) (P : Program) : Carries G P P.tidy :=
  (dce_carries 16 G P).trans (simpWith_carries chaining_ok G _)

theorem strideOnce_carries (c : Fn → Option Ptr) (G : Nat → Bool) (P : Program) : Carries G P (P.strideOnce c) where
  params name := params_map (F := fun f => f.keep (f.str (c f))) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keep_params _ _) P name
  run f top l name args e m r _ h := strideOnce_exec c G P f top l (.fn name) args e m r h

/-- Whichever addresses `cs` names. -/
theorem strideBy_carries (G : Nat → Bool) : ∀ (cs : List (String × Ptr)) (P : Program), Carries G P (P.strideBy cs)
  | [], P => .refl G P
  | _ :: cs, P => (strideOnce_carries _ G P).trans (strideBy_carries G cs _)

theorem conOnce_carries (c : Fn → Option Con) (G : Nat → Bool) (P : Program) : Carries G P (P.conOnce c) where
  params name := params_map (F := fun f => f.keep (f.con (c f))) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keep_params _ _) P name
  run f top l name args e m r _ h := conOnce_exec c G P f top l (.fn name) args e m r h

/-- Whichever constants `cs` names. -/
theorem conBy_carries (G : Nat → Bool) : ∀ (cs : List (String × Con)) (P : Program), Carries G P (P.conBy cs)
  | [], P => .refl G P
  | _ :: cs, P => (conOnce_carries _ G P).trans (conBy_carries G cs _)

theorem near_carries (G : Nat → Bool) (P : Program) : Carries G P P.near where
  params name := params_map (F := Fn.near) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keep_params _ _) P name
  run f top l name args e m r _ h := near_exec f top l (.fn name) args e m r h

/-! ## The layout

`Layout.lean` has this for `Mir.exec`; here it is for the guarded interpreter. -/

section
variable {r : Nat → Nat} {u : Nat → Bool} {S : Nat} {G : Nat → Bool}

theorem Rvalue.ren_evalG {e e' : Nat → Word} (he : ∀ l, u l = true → e' (r l) = e l)
    (m : Nat → Half) (top : Nat) (rv : Rvalue) (h : rv.within u = true) :
    (rv.ren r S).evalG G e' m top = rv.evalG G e m (top - 4 * S) := by
  have h0 := Rvalue.ren_eval (S := S) he m top rv h
  cases rv with
  | load w p =>
    have hp := Operand.ren_val he p h
    simp only [Rvalue.ren] at h0
    cases w <;> simp only [Rvalue.ren, Rvalue.evalG, hp, h0]
  | elem a b =>
    simp only [Rvalue.within, Bool.and_eq_true] at h
    simp only [Rvalue.ren] at h0
    simp only [Rvalue.ren, Rvalue.evalG, Operand.ren_val he a h.1, Operand.ren_val he b h.2, h0]
  | elemH x a b =>
    simp only [Rvalue.within, Bool.and_eq_true] at h
    simp only [Rvalue.ren] at h0
    simp only [Rvalue.ren, Rvalue.evalG, Operand.ren_val he a h.1, Operand.ren_val he b h.2, h0]
  | use o => exact h0
  | unary op o => exact h0
  | binary op a b => exact h0
  | addrOf l => exact h0

/-- The renamed list at `top` runs as the old one at `top - 4 * S`. The programs do not matter:
the list calls no Rattle function. -/
theorem ren_execG (G : Nat → Bool) (hr : ∀ a b, u a = true → u b = true → r a = r b → a = b)
    (P P' : Program) (top : Nat) : ∀ f ss (e e' : Nat → Word) (m : Nat → Half),
    Stmt.withinL u ss = true → (∀ l, u l = true → e' (r l) = e l) →
    Same r u (execG G P' f top (Stmt.renL r S ss) e' m) (execG G P f (top - 4 * S) ss e m) := by
  intro f
  induction f with
  | zero => intro ss e e' m _ _; simp only [execG, Same]
  | succ f ih =>
    intro ss e e' m hw he
    cases ss with
    | nil => simp only [Stmt.renL, execG, Same]; exact ⟨trivial, trivial, he⟩
    | cons s rest =>
      simp only [Stmt.withinL, Bool.and_eq_true] at hw
      obtain ⟨hs, hrest⟩ := hw
      -- after an inner list: the same case on both sides
      have inner := fun ss' h' => ih ss' e e' m h' he
      cases s with
      | assign l rv =>
        simp only [Stmt.within, Bool.and_eq_true] at hs
        simp only [Stmt.renL, Stmt.ren, execG, Rvalue.ren_evalG (G := G) he m top rv hs.2]
        cases rv.evalG G e m (top - 4 * S) with
        | none => simp only [Same]
        | some v => exact ih rest _ _ m hrest (setL_ren hr he hs.1 v)
      | store w p v =>
        simp only [Stmt.within, Bool.and_eq_true] at hs
        simp only [Stmt.renL, Stmt.ren, execG, Operand.ren_val he p hs.1, Operand.ren_val he v hs.2]
        split
        · exact ih rest _ _ _ hrest he
        · simp only [Same]
      | call l g args =>
        cases g with
        | fn name => simp [Stmt.within] at hs
        | foreign g =>
          simp only [Stmt.within, Bool.and_eq_true, List.all_eq_true] at hs
          have ha : (args.map (·.ren r)).map (·.val e') = args.map (·.val e) := by
            rw [List.map_map]
            exact List.map_congr_left fun o ho => Operand.ren_val he o (hs.2 o ho)
          simp only [Stmt.renL, Stmt.ren]
          rw [execG_foreign, execG_foreign, ha]
          split
          · refine ih rest _ _ _ hrest ?_
            unfold Foreign.put
            split
            · exact setL_ren hr he hs.1 _
            · exact he
          · simp only [Same]
      | cond o a b =>
        simp only [Stmt.within, Bool.and_eq_true] at hs
        have h1 : Same r u
            (execG G P' f top (if (o.ren r).val e' ≠ 0#32 then Stmt.renL r S a else Stmt.renL r S b) e' m)
            (execG G P f (top - 4 * S) (if o.val e ≠ 0#32 then a else b) e m) := by
          rw [Operand.ren_val he o hs.1.1]
          split
          · exact inner a hs.1.2
          · exact inner b hs.2
        simp only [Stmt.renL, Stmt.ren, execG]
        revert h1
        generalize execG G P' f top _ e' m = x
        generalize execG G P f (top - 4 * S) (if o.val e ≠ 0#32 then a else b) e m = y
        intro h1
        rcases x with _ | ⟨a1, e1, m1⟩ <;> rcases y with _ | ⟨a2, e2, m2⟩ <;> simp only [Same] at h1 ⊢
        obtain ⟨rfl, rfl, h1⟩ := h1
        cases a1 with
        | done => exact ih rest _ _ _ hrest h1
        | _ => exact ⟨rfl, rfl, h1⟩
      | block b =>
        have h1 := inner b hs
        simp only [Stmt.renL, Stmt.ren, execG]
        revert h1
        generalize execG G P' f top _ e' m = x
        generalize execG G P f (top - 4 * S) b e m = y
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
        simp only [Stmt.renL, Stmt.ren, execG]
        revert h1
        generalize execG G P' f top (Stmt.renL r S b) e' m = x
        generalize execG G P f (top - 4 * S) b e m = y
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
      | exit d => simp only [Stmt.renL, Stmt.ren, execG, Same]; exact ⟨trivial, trivial, he⟩
      | ret o =>
        simp only [Stmt.renL, Stmt.ren, execG, Same, Operand.ren_val he o hs]
        exact ⟨trivial, trivial, he⟩
      | abort => simp only [Stmt.renL, Stmt.ren, execG, Same]; exact ⟨trivial, trivial, he⟩
end

/-- The same for an operand. -/
theorem Operand.has_ren {r : Nat → Nat} {u : Nat → Bool} {x : Nat} (o : Operand) (hw : o.within u = true) (h : (o.ren r).has x = true) :
    ∃ l, u l = true ∧ r l = x := by
  cases o with
  | loc i => exact ⟨i, hw, by simpa [Operand.ren, Operand.has] using h⟩
  | const v => simp [Operand.ren, Operand.has] at h

mutual
/-- A local that the renamed statement names is the new number of an old one. -/
theorem Stmt.has_ren {r : Nat → Nat} {u : Nat → Bool} {S x : Nat} : ∀ s : Stmt, s.within u = true → (s.ren r S).has x = true →
    ∃ l, u l = true ∧ r l = x
  | .assign l rv, hw, h => by
    simp only [Stmt.within, Bool.and_eq_true] at hw
    simp only [Stmt.ren, Stmt.has, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with h | h
    · exact ⟨l, hw.1, h⟩
    · cases rv with
      | binary op a b =>
        simp only [Rvalue.within, Bool.and_eq_true] at hw
        simp only [Rvalue.ren, Rvalue.has, Bool.or_eq_true] at h
        exact h.elim (Operand.has_ren _ hw.2.1) (Operand.has_ren _ hw.2.2)
      | elem a b =>
        simp only [Rvalue.within, Bool.and_eq_true] at hw
        simp only [Rvalue.ren, Rvalue.has, Bool.or_eq_true] at h
        exact h.elim (Operand.has_ren _ hw.2.1) (Operand.has_ren _ hw.2.2)
      | elemH _ a b =>
        simp only [Rvalue.within, Bool.and_eq_true] at hw
        simp only [Rvalue.ren, Rvalue.has, Bool.or_eq_true] at h
        exact h.elim (Operand.has_ren _ hw.2.1) (Operand.has_ren _ hw.2.2)
      | addrOf l => simp [Rvalue.ren, Rvalue.has] at h
      | _ => exact Operand.has_ren _ hw.2 h
  | .store w p v, hw, h => by
    simp only [Stmt.within, Bool.and_eq_true] at hw
    simp only [Stmt.ren, Stmt.has, Bool.or_eq_true] at h
    exact h.elim (Operand.has_ren _ hw.1) (Operand.has_ren _ hw.2)
  | .call l (.foreign g) args, hw, h => by
    simp only [Stmt.within, Bool.and_eq_true, List.all_eq_true] at hw
    simp only [Stmt.ren, Stmt.has, Bool.or_eq_true, Nat.beq_eq, List.any_map, List.any_eq_true, Function.comp] at h
    rcases h with h | ⟨o, ho, h⟩
    · exact ⟨l, hw.1, h⟩
    · exact Operand.has_ren o (hw.2 o ho) h
  | .call _ (.fn _) _, hw, _ => by simp [Stmt.within] at hw
  | .cond o a b, hw, h => by
    simp only [Stmt.within, Bool.and_eq_true] at hw
    simp only [Stmt.ren, Stmt.has, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact Operand.has_ren o hw.1.1 h
    · exact Stmt.hasL_ren a hw.1.2 h
    · exact Stmt.hasL_ren b hw.2 h
  | .block b, hw, h => Stmt.hasL_ren b (by simpa only [Stmt.within] using hw) (by simpa only [Stmt.ren, Stmt.has] using h)
  | .loop b, hw, h => Stmt.hasL_ren b (by simpa only [Stmt.within] using hw) (by simpa only [Stmt.ren, Stmt.has] using h)
  | .exit _, _, h => by simp [Stmt.ren, Stmt.has] at h
  | .ret o, hw, h => Operand.has_ren o (by simpa only [Stmt.within] using hw) (by simpa only [Stmt.ren, Stmt.has] using h)
  | .abort, _, h => by simp [Stmt.ren, Stmt.has] at h
theorem Stmt.hasL_ren {r : Nat → Nat} {u : Nat → Bool} {S x : Nat} : ∀ ss : List Stmt, Stmt.withinL u ss = true →
    Stmt.hasL x (Stmt.renL r S ss) = true → ∃ l, u l = true ∧ r l = x
  | [], _, h => by simp [Stmt.renL, Stmt.hasL] at h
  | s :: rest, hw, h => by
    simp only [Stmt.withinL, Bool.and_eq_true] at hw
    simp only [Stmt.renL, Stmt.hasL, Bool.or_eq_true] at h
    exact h.elim (Stmt.has_ren s hw.1) (Stmt.hasL_ren rest hw.2)
end

mutual
theorem Stmt.takesAddr_ren (r : Nat → Nat) (S : Nat) : ∀ s : Stmt, (s.ren r S).takesAddr = s.takesAddr
  | .assign l rv => by cases rv <;> rfl
  | .store .. | .call .. | .exit _ | .ret _ | .abort => rfl
  | .cond _ a b => by simp only [Stmt.ren, Stmt.takesAddr, Stmt.takesAddrL_ren]
  | .block b | .loop b => by simp only [Stmt.ren, Stmt.takesAddr, Stmt.takesAddrL_ren]
theorem Stmt.takesAddrL_ren (r : Nat → Nat) (S : Nat) : ∀ ss : List Stmt, Stmt.takesAddrL (Stmt.renL r S ss) = Stmt.takesAddrL ss
  | [] => rfl
  | s :: rest => by simp only [Stmt.renL, Stmt.takesAddrL, Stmt.takesAddr_ren r S s, Stmt.takesAddrL_ren r S rest]
end

/-- **The arrays keep their addresses**: the words of the stack arrays, seen from the caller's frame, are such words in the new layout. -/
theorem layAs_arrAt {g : Fn} {names : List Nat} (hok : g.layOk names = true) {top k h : Nat}
    (hh : g.arrAt (calleeTop top g.locals k) h = true) : (g.layAs names).arrAt (calleeTop top (g.layAs names).locals k) h = true := by
  obtain ⟨h1, h0, l, hl, h2, h3⟩ := Fn.arrAt_iff.mp hh
  simp only [Fn.isArr, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Bool.not_eq_true'] at h2
  refine Fn.arrAt_iff.mpr ⟨by simpa only [Fn.layAs, Stmt.takesAddrL_ren] using h1, h0, l + names.length, by simp only [Fn.layAs]; omega, ?_, ?_⟩
  · simp only [Fn.isArr, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Bool.not_eq_true']
    refine ⟨⟨by simp only [Fn.layAs]; omega, by simp only [Fn.layAs]; omega⟩, ?_⟩
    cases hb : Stmt.hasL (l + names.length) (g.layAs names).body with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨a, ha, he⟩ := Stmt.hasL_ren g.body hok hb
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at ha
      unfold layNum at he
      split at he
      · omega
      · have := List.idxOf_lt_length_of_mem (ha.resolve_left (by assumption)); omega
  · rw [h3]; simp only [calleeTop, Fn.layAs]; congr 1; omega

/-- One function: called from the same frame, the new one ends as the old one. -/
theorem layAs_runG (G : Nat → Bool) (P P' : Program) (g : Fn) (names : List Nat) (hok : g.layOk names = true)
    (f top k : Nat) (args : List Word) (hargs : args.length ≤ g.params) (m : Nat → Half) (x : Res × (Nat → Word) × (Nat → Half))
    (hx : execG G P f (calleeTop top g.locals k) g.body (fun i => if h : i < args.length then args[i] else 0#32) m = some x) :
    ∃ e1, execG G P' f (calleeTop top (g.layAs names).locals k) (g.layAs names).body
      (fun i => if h : i < args.length then args[i] else 0#32) m = some (x.1, e1, x.2.2) := by
  have htop : calleeTop top (g.layAs names).locals k - 4 * names.length =
      calleeTop top g.locals k := by
    simp only [calleeTop, Fn.layAs]; omega
  have h := ren_execG G (r := layNum g.params names) (S := names.length)
    (u := fun l => l < g.params || names.contains l)
    (fun a b ha hb => layNum_inj ha hb) P P' (calleeTop top (g.layAs names).locals k) f g.body
    (fun i => if h : i < args.length then args[i] else 0#32)
    (fun i => if h : i < args.length then args[i] else 0#32) m hok (by
      intro l hl
      unfold layNum
      split
      · rfl
      · rw [dif_neg (by omega), dif_neg (by omega)])
  rw [htop, hx] at h
  revert h
  show Same _ _ (execG G P' f _ (Stmt.renL _ _ g.body) _ m) _ → _
  simp only [Fn.layAs]
  generalize execG G P' f _ (Stmt.renL _ _ g.body) _ m = y
  intro h
  rcases y with _ | ⟨a1, e1, m1⟩ <;> simp only [Same] at h
  obtain ⟨rfl, rfl, _⟩ := h
  exact ⟨e1, rfl⟩

/-- A map that lays out some functions, each with names that cover its body, and leaves the others. -/
def LayPass (F : Fn → Fn) : Prop := ∀ g, F g = g ∨ ∃ names, g.layOk names = true ∧ F g = g.layAs names

theorem LayPass.name {F : Fn → Fn} (h : LayPass F) (g : Fn) : (F g).name = g.name := by
  rcases h g with h | ⟨_, _, h⟩ <;> rw [h] <;> rfl

theorem LayPass.params {F : Fn → Fn} (h : LayPass F) (g : Fn) : (F g).params = g.params := by
  rcases h g with h | ⟨_, _, h⟩ <;> rw [h] <;> rfl

theorem lay_execG_map (P : Program) {F : Fn → Fn} (hF : LayPass F) (hP : ∀ g ∈ P, Stmt.arityL P g.body = true) :
    ∀ f G top ss e m x, Stmt.arityL P ss = true → execG G P f top ss e m = some x → execG G (P.map F) f top ss e m = some x := by
  intro f
  induction f with
  | zero => intro G top ss e m x _ h; simp [execG] at h
  | succ f ih =>
    intro G top ss e m x ha h
    cases ss with
    | nil => simpa only [execG] using h
    | cons s rest =>
      simp only [Stmt.arityL, Bool.and_eq_true] at ha
      obtain ⟨hs, hr⟩ := ha
      cases s with
      | assign l rv =>
        simp only [execG] at h ⊢
        cases hv : rv.evalG G e m top with
        | none => rw [hv] at h; simp at h
        | some v => rw [hv] at h; exact ih _ _ _ _ _ _ hr h
      | store w p v =>
        simp only [execG] at h ⊢
        split at h
        · rw [if_pos ‹_›]; exact ih _ _ _ _ _ _ hr h
        · simp at h
      | call l g args =>
        cases g with
        | foreign g =>
          rw [execG_foreign] at h ⊢
          split at h
          · rw [if_pos ‹_›]; exact ih _ _ _ _ _ _ hr h
          · simp at h
        | fn name =>
          simp only [execG, find_map hF.name] at h ⊢
          cases hg : P.find? (·.name == name) with
          | none => rw [hg] at h; simp at h
          | some g =>
            rw [hg] at h
            simp only [Stmt.arity, hg, decide_eq_true_eq] at hs
            simp only [Option.map_some] at h ⊢
            have hb := hP g (List.mem_of_find?_eq_some hg)
            cases hc : called (Stmt.takesAddrL g.body) G (execG (plus G (g.arrAt (calleeTop top g.locals (args.length - 6)))) P f
                (calleeTop top g.locals (args.length - 6)) g.body (fun i => if h : i < args.length then args[i].val e else 0#32)) m with
            | none => rw [hc] at h; simp at h
            | some y =>
            rw [hc] at h
            have ho : ∃ e1, called (Stmt.takesAddrL (F g).body) G
                (execG (plus G ((F g).arrAt (calleeTop top (F g).locals (args.length - 6)))) (P.map F) f
                  (calleeTop top (F g).locals (args.length - 6)) (F g).body
                  (fun i => if h : i < args.length then args[i].val e else 0#32)) m = some (y.1, e1, y.2.2) := by
              rcases hF g with h | ⟨names, h1, h2⟩
              · rw [h]; exact ⟨y.2.1, called_mono (fun _ _ hx => ih _ _ _ _ _ _ hb hx) hc⟩
              · rw [h2]
                obtain ⟨f0, e1, h3⟩ := called_carry (arr' := Stmt.takesAddrL (g.layAs names).body)
                  (fun h => by simpa only [Fn.layAs, Stmt.takesAddrL_ren] using h) (fun _ _ _ _ _ hx => hx)
                  (run' := fun _ => execG (plus G ((g.layAs names).arrAt (calleeTop top (g.layAs names).locals (args.length - 6))))
                    (P.map F) f (calleeTop top (g.layAs names).locals (args.length - 6)) (g.layAs names).body
                    (fun i => if h : i < args.length then args[i].val e else 0#32)) (fun m0 x hx => by
                    obtain ⟨e1, h4⟩ := layAs_runG _ P (P.map F) g names h1 f top (args.length - 6) (args.map (·.val e))
                      (by simpa using hs) m0 x (by simpa only [List.length_map, List.getElem_map] using hx)
                    refine ⟨0, e1, execG_guard f (fun a ha => ?_) _ _ _ _ _ (by simpa only [List.length_map, List.getElem_map] using h4)⟩
                    simp only [plus, Bool.or_eq_true] at ha ⊢
                    exact ha.imp id (layAs_arrAt h1)) hc
                exact ⟨e1, h3 f0 (Nat.le_refl _)⟩
            obtain ⟨e1, ho⟩ := ho
            rw [ho]
            obtain ⟨r1, e2, m2⟩ := y
            cases r1 with
            | ret v => exact ih _ _ _ _ _ _ hr h
            | _ => exact h
      | cond o a b =>
        simp only [Stmt.arity, Bool.and_eq_true] at hs
        have hab : Stmt.arityL P (if o.val e ≠ 0#32 then a else b) = true := by
          split
          · exact hs.1
          · exact hs.2
        simp only [execG] at h ⊢
        cases hc : execG G P f top (if o.val e ≠ 0#32 then a else b) e m with
        | none => rw [hc] at h; simp at h
        | some y =>
        rw [hc] at h; rw [ih _ _ _ _ _ _ hab hc]
        obtain ⟨r1, e1, m1⟩ := y
        cases r1 with
        | done => exact ih _ _ _ _ _ _ hr h
        | _ => exact h
      | block b =>
        simp only [Stmt.arity] at hs
        simp only [execG] at h ⊢
        cases hc : execG G P f top b e m with
        | none => rw [hc] at h; simp at h
        | some y =>
        rw [hc] at h; rw [ih _ _ _ _ _ _ hs hc]
        obtain ⟨r1, e1, m1⟩ := y
        cases r1 with
        | done => exact ih _ _ _ _ _ _ hr h
        | exit d => cases d with
          | zero => exact ih _ _ _ _ _ _ hr h
          | succ d => exact h
        | _ => exact h
      | loop b =>
        have hl : Stmt.arityL P (.loop b :: rest) = true := by
          simp only [Stmt.arityL, Bool.and_eq_true]; exact ⟨hs, hr⟩
        simp only [Stmt.arity] at hs
        simp only [execG] at h ⊢
        cases hc : execG G P f top b e m with
        | none => rw [hc] at h; simp at h
        | some y =>
        rw [hc] at h; rw [ih _ _ _ _ _ _ hs hc]
        obtain ⟨r1, e1, m1⟩ := y
        cases r1 with
        | done => exact ih _ _ _ _ _ _ hl h
        | exit d => cases d with
          | zero => exact ih _ _ _ _ _ _ hl h
          | succ d => exact h
        | _ => exact h
      | exit d => simpa only [execG] using h
      | ret o => simpa only [execG] using h
      | abort => simpa only [execG] using h

theorem layPass_carries (G : Nat → Bool) (P : Program) {F : Fn → Fn} (hF : LayPass F) :
    Carries G P (if P.all (Stmt.arityL P ·.body) then P.map F else P) where
  params name := by
    split
    · exact params_map hF.name hF.params P name
    · rfl
  run f top l name args e m r ha h := by
    split
    · next hP => exact ⟨f, lay_execG_map P hF (fun g hg => List.all_eq_true.mp hP g hg) f G top _ e m _ ha h⟩
    · exact ⟨f, h⟩

theorem lay_carries (G : Nat → Bool) (P : Program) : Carries G P P.lay :=
  layPass_carries G P (F := Fn.lay) fun g => g.lay_cases.imp id fun ⟨h1, h2⟩ => ⟨g.scalars, h1, h2⟩

/-- `Program.lay` with the names written down, by function: the kernel can compute this one, but not the sorting in `Fn.scalars`. -/
def Program.layBy (names : List (String × List Nat)) (P : Program) : Program :=
  if P.all (Stmt.arityL P ·.body) then P.map fun g => match names.lookup g.name with
    | some ns => if g.layOk ns then g.layAs ns else g
    | none => g
  else P

theorem layBy_carries (G : Nat → Bool) (names : List (String × List Nat)) (P : Program) : Carries G P (P.layBy names) :=
  layPass_carries G P fun g => by
    cases names.lookup g.name with
    | none => exact .inl rfl
    | some ns =>
      dsimp only
      split
      · next h => exact .inr ⟨ns, h, rfl⟩
      · exact .inl rfl

/-! ## Branches computed on both sides -/

/-- The functions with an `if` for `Ifs.lean` or an address for `Stride.lean` that have hardly a local to spare, with the names for `layBy`: it gives
them as many again. These passes and `Const.lean` need locals that nobody reads. -/
def Program.room (P : Program) : List (String × List Nat) := P.filterMap fun f =>
  let names := f.scalars
  let spare := (List.range f.locals).filter fun l => f.params ≤ l && !(Stmt.readsL f.body).has l
  if spare.length < 8 && !names.isEmpty && !Stmt.takesAddrL f.body && f.layOk names then
    -- only where a pass then has something to do: the frame grows
    let g := f.layAs names
    if Stmt.hasIfL g.ifsPlan g.body || f.nextPtr.isNone && g.nextPtr.isSome then some (f.name, names) else none
  else none

/-- `Program.ifs`, and what it leaves behind cleared away. -/
def Program.choose (P : Program) : Program := P.ifs.simp.dce 16

theorem ifs_carries (G : Nat → Bool) (P : Program) : Carries G P P.ifs where
  params name := params_map (F := fun f => f.keep f.ifs) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keep_params _ _) P name
  run f top l name args e m r _ h := ifs_exec G P f top l (.fn name) args e m r h

theorem choose_carries (G : Nat → Bool) (P : Program) : Carries G P P.choose :=
  ((ifs_carries G P).trans (simp_carries G _)).trans (dce_carries 16 G _)

/-! ## The call from C -/

/-- **A run of a call is a run of the called body**, from the frame that the call gives it. `callee_from` gives that run from the memory
of the machine. -/
theorem call_body {G : Nat → Bool} {P : Program} {f top l : Nat} {name : String} {args : List Operand} {e : Nat → Word} {m : Nat → Half}
    {r : Res × (Nat → Word) × (Nat → Half)} {g : Fn} (hg : P.find? (·.name == name) = some g)
    (h : execG G P f top [.call l (.fn name) args] e m = some r) :
    ∃ f' r1 e1, called (Stmt.takesAddrL g.body) G (execG (plus G (g.arrAt (calleeTop top g.locals (args.length - 6)))) P f'
        (calleeTop top g.locals (args.length - 6)) g.body (fun i => if h : i < args.length then args[i].val e else 0#32)) m =
          some (r1, e1, r.2.2) ∧
      ((r1 = .abort ∧ r = (.abort, e, r.2.2)) ∨ ∃ v, r1 = .ret v ∧ r = (.done, setL e l v, r.2.2)) := by
  cases f with
  | zero => simp [execG] at h
  | succ f =>
  simp only [execG, hg] at h
  cases hc : called (Stmt.takesAddrL g.body) G (execG (plus G (g.arrAt (calleeTop top g.locals (args.length - 6)))) P f
      (calleeTop top g.locals (args.length - 6)) g.body (fun i => if h : i < args.length then args[i].val e else 0#32)) m with
  | none => rw [hc] at h; simp at h
  | some y =>
  rw [hc] at h
  obtain ⟨r1, e1, m1⟩ := y
  cases r1 with
  | done => simp at h
  | exit d => simp at h
  | abort =>
    simp only [Option.some.injEq] at h; subst h
    exact ⟨f, .abort, e1, hc, .inl ⟨rfl, rfl⟩⟩
  | ret v =>
    cases f with
    | zero => simp [execG] at h
    | succ f =>
    simp only [execG, Option.some.injEq] at h; subst h
    exact ⟨f + 1, .ret v, e1, hc, .inr ⟨v, rfl, rfl⟩⟩

end Vspa.Backend.Mir
