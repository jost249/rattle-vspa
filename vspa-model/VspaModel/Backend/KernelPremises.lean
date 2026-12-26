/-
The conditions an own kernel has on its call, one by one, at the calls of a program (docs/OWN_KERNELS.md).

`execG` has a result only if every called routine's `pre` holds. Here that premise is taken apart, so that a theorem can name each condition.

- `CallForm` is a condition on the arguments and the memory, in a form that `CallForm.test` can decide where the arguments are known. `CallForm.other` is any proposition; no test decides it.
- `Program.asks S R` is the program in which the routines with a symbol in `S` ask `R sym` instead of their `pre`.
- `AtCalls G P S sym C …`: where the program runs if the routines in `S` ask for nothing, it runs if `sym` asks for `C`. That is: `C` holds at every call of `sym` that the run reaches.
- `meets`: with one `AtCalls` for each condition, the program itself runs.
- `walkFn` follows the known values of the locals to the calls; `atCalls_of_walk` makes an `AtCalls` of it.
-/
import VspaModel.Backend.Simp

namespace Vspa.Backend.Mir
open Vspa.Backend

/-! ## Conditions -/

/-- A condition on the call of a routine. Arguments are counted from 0, addresses and sizes are in bytes. -/
inductive CallForm where
  /-- The argument is this number. -/
  | argIs (i : Nat) (v : Nat)
  /-- `lo ≤ argument ≤ hi`. -/
  | argIn (i lo hi : Nat)
  /-- The argument is a multiple of `k`. -/
  | argMul (i k : Nat)
  /-- `n` bytes at one argument and `k` bytes at another have none in common. -/
  | apart (i n j k : Nat)
  /-- `n` bytes at an argument and `k` bytes at a fixed address have none in common. -/
  | apartAt (i n at_ k : Nat)
  /-- By a count, the argument `l`: `n + a * count` bytes at argument `i` and `k + b * count` bytes at argument `j` have none in common. With `same`, the two arguments may also be one address. -/
  | apartBy (same : Bool) (l i n a j k b : Nat)
  /-- Any other condition. `text` is Lean source for `holds`; it is written into the generated theorem, and Lean compares the two. -/
  | other (text : String) (holds : List Word → (Nat → Half) → Prop)

/-- The `i`-th argument, as a number. -/
def argN (vals : List Word) (i : Nat) : Nat := (vals.getD i 0#32).toNat

def CallForm.holds : CallForm → List Word → (Nat → Half) → Prop
  | .argIs i v => fun vals _ => argN vals i = v
  | .argIn i lo hi => fun vals _ => lo ≤ argN vals i ∧ argN vals i ≤ hi
  | .argMul i k => fun vals _ => argN vals i % k = 0
  | .apart i n j k => fun vals _ => argN vals i + n ≤ argN vals j ∨ argN vals j + k ≤ argN vals i
  | .apartAt i n a k => fun vals _ => argN vals i + n ≤ a ∨ a + k ≤ argN vals i
  | .apartBy same l i n a j k b => fun vals _ => (same = true ∧ argN vals i = argN vals j) ∨ argN vals i + (n + a * argN vals l) ≤ argN vals j ∨
      argN vals j + (k + b * argN vals l) ≤ argN vals i
  | .other _ h => h

/-- A named condition. The name is a part of the premise's name in the generated theorem. -/
structure CallCond where
  name : String
  /-- In plain words, for the head of the generated file. -/
  says : String
  form : CallForm

/-- A `pre` that is not taken apart. -/
def wholePre (g : Foreign) : List CallCond :=
  [⟨"pre", "the whole precondition, which the list does not take apart", .other s!"(OwnKernel.pres prgOwn {repr g.sym})" g.pre⟩]

/-- The `i`-th argument, if it is known. -/
def knownN (ks : List (Option Word)) (i : Nat) : Option Nat :=
  match ks[i]? with
  | some (some v) => some v.toNat
  | _ => none

/-- The condition holds, whatever the arguments are that are not known. -/
def CallForm.test : CallForm → List (Option Word) → Bool
  | .argIs i v, ks => match knownN ks i with | some a => Nat.beq a v | none => false
  | .argIn i lo hi, ks => match knownN ks i with | some a => Nat.ble lo a && Nat.ble a hi | none => false
  | .argMul i k, ks => match knownN ks i with | some a => Nat.beq (a % k) 0 | none => false
  | .apart i n j k, ks => match knownN ks i, knownN ks j with
    | some a, some b => Nat.ble (a + n) b || Nat.ble (b + k) a
    | _, _ => false
  | .apartAt i n b k, ks => match knownN ks i with | some a => Nat.ble (a + n) b || Nat.ble (b + k) a | none => false
  | .apartBy same l i n a j k b, ks => match knownN ks i, knownN ks j, knownN ks l with
    | some x, some y, some c => (same && Nat.beq x y) || (Nat.ble (x + (n + a * c)) y || Nat.ble (y + (k + b * c)) x)
    | _, _, _ => false
  | .other .., _ => false

/-- The values are the known ones where one is known. -/
def ArgsAgree (ks : List (Option Word)) (vals : List Word) : Prop := ∀ (i : Nat) (v : Word), ks[i]? = some (some v) → vals[i]? = some v

theorem knownN_eq {ks : List (Option Word)} {vals : List Word} (h : ArgsAgree ks vals) {i a : Nat} (hk : knownN ks i = some a) : argN vals i = a := by
  unfold knownN at hk
  split at hk
  · next v hv => cases hk; simp only [argN, List.getD_eq_getElem?_getD, h i v hv, Option.getD_some]
  · cases hk

theorem CallForm.test_ok {F : CallForm} {ks : List (Option Word)} {vals : List Word} (h : ArgsAgree ks vals) (ht : F.test ks = true) (m : Nat → Half) :
    F.holds vals m := by
  cases F with
  | other => simp [CallForm.test] at ht
  | apart i n j k =>
    simp only [CallForm.test] at ht
    split at ht
    · next a b ha hb =>
      simp only [Bool.or_eq_true, Nat.ble_eq] at ht
      simp only [CallForm.holds, knownN_eq h ha, knownN_eq h hb]; exact ht
    · cases ht
  | apartBy same l i n a j k b =>
    simp only [CallForm.test] at ht
    split at ht
    · next x y c hx hy hc =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at ht
      simp only [CallForm.holds, knownN_eq h hx, knownN_eq h hy, knownN_eq h hc]; exact ht
    · cases ht
  | _ =>
    simp only [CallForm.test] at ht
    split at ht
    · next a ha =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at ht
      simp only [CallForm.holds, knownN_eq h ha]; exact ht
    · cases ht

/-- It fails, whatever the arguments are that are not known. For the message only. -/
def CallForm.fails : CallForm → List (Option Word) → Bool
  | .other .., _ => false
  | .apart i n j k, ks => (knownN ks i).isSome && (knownN ks j).isSome && !(CallForm.apart i n j k).test ks
  | .argIs i v, ks => (knownN ks i).isSome && !(CallForm.argIs i v).test ks
  | .argIn i a b, ks => (knownN ks i).isSome && !(CallForm.argIn i a b).test ks
  | .argMul i k, ks => (knownN ks i).isSome && !(CallForm.argMul i k).test ks
  | .apartAt i n a k, ks => (knownN ks i).isSome && !(CallForm.apartAt i n a k).test ks
  | .apartBy same l i n a j k b, ks => (knownN ks i).isSome && (knownN ks j).isSome && (knownN ks l).isSome && !(CallForm.apartBy same l i n a j k b).test ks

/-- `holds` as Lean source. -/
def CallForm.text : CallForm → String
  | .argIs i v => s!"fun vals _ => argN vals {i} = {v}"
  | .argIn i lo hi => s!"fun vals _ => {lo} ≤ argN vals {i} ∧ argN vals {i} ≤ {hi}"
  | .argMul i k => s!"fun vals _ => argN vals {i} % {k} = 0"
  | .apart i n j k => s!"fun vals _ => argN vals {i} + {n} ≤ argN vals {j} ∨ argN vals {j} + {k} ≤ argN vals {i}"
  | .apartAt i n a k => s!"fun vals _ => argN vals {i} + {n} ≤ {a} ∨ {a} + {k} ≤ argN vals {i}"
  | .apartBy same l i n a j k b => s!"fun vals _ => ({same} = true ∧ argN vals {i} = argN vals {j}) ∨ argN vals {i} + ({n} + {a} * argN vals {l}) ≤ argN vals {j} ∨ argN vals {j} + ({k} + {b} * argN vals {l}) ≤ argN vals {i}"
  | .other t _ => t

/-! ## The program with other conditions -/

/-- What each routine asks for, by its symbol. -/
abbrev Asks := String → List Word → (Nat → Half) → Prop

def Foreign.asks (S : List String) (R : Asks) (g : Foreign) : Foreign :=
  match S.contains g.sym with
  | true => { g with pre := R g.sym }
  | false => g

mutual
def Stmt.asks (S : List String) (R : Asks) : Stmt → Stmt
  | .call l (.foreign g) args => .call l (.foreign (g.asks S R)) args
  | .cond o a b => .cond o (Stmt.asksL S R a) (Stmt.asksL S R b)
  | .block b => .block (Stmt.asksL S R b)
  | .loop b => .loop (Stmt.asksL S R b)
  | s => s
def Stmt.asksL (S : List String) (R : Asks) : List Stmt → List Stmt
  | [] => []
  | s :: r => s.asks S R :: Stmt.asksL S R r
end

def Fn.asks (S : List String) (R : Asks) (f : Fn) : Fn := { f with body := Stmt.asksL S R f.body }

/-- The routines with a symbol in `S` ask `R` instead of their own `pre`. -/
def Program.asks (P : Program) (S : List String) (R : Asks) : Program := P.map (Fn.asks S R)

/-- They ask for nothing. -/
def Asks.nothing : Asks := fun _ _ _ => True

/-- The routine `sym` asks for `C`, the others for nothing. -/
def Asks.only (sym : String) (C : List Word → (Nat → Half) → Prop) : Asks := fun s vals m => s = sym → C vals m

section
variable {S : List String} {R : Asks}

open Classical in
/-- `execG` at a call of such a routine. -/
theorem execG_asks (G : Nat → Bool) (prog : Program) (f top l : Nat) (g : Foreign) (args : List Operand) (rest : List Stmt) (e : Nat → Word) (m : Nat → Half) :
    execG G prog (f + 1) top (.call l (.foreign (g.asks S R)) args :: rest) e m =
      if (g.sem (args.map (·.val e)) m).2.all (fun w => G w.1) = true ∧ (g.asks S R).pre (args.map (·.val e)) m ∧
          ∀ h, g.reads (args.map (·.val e)) h → G h = true then
        execG G prog f top rest (g.put e l (g.sem (args.map (·.val e)) m).1) (applyWrites m (g.sem (args.map (·.val e)) m).2)
      else none := by
  rw [execG_foreign]; unfold Foreign.asks; split <;> rfl

mutual
theorem Stmt.writes_asks : ∀ s : Stmt, (s.asks S R).writes = s.writes
  | .call _ (.foreign _) _ | .call _ (.fn _) _ | .assign .. | .store .. | .exit _ | .ret _ | .abort => rfl
  | .cond _ a b => by simp only [Stmt.asks, Stmt.writes, Stmt.writesL_asks a, Stmt.writesL_asks b]
  | .block b | .loop b => by simp only [Stmt.asks, Stmt.writes, Stmt.writesL_asks b]
theorem Stmt.writesL_asks : ∀ b : List Stmt, Stmt.writesL (Stmt.asksL S R b) = Stmt.writesL b
  | [] => rfl
  | s :: r => by simp only [Stmt.asksL, Stmt.writesL, Stmt.writes_asks s, Stmt.writesL_asks r]
end

mutual
theorem Stmt.takesAddr_asks : ∀ s : Stmt, (s.asks S R).takesAddr = s.takesAddr
  | .call _ (.foreign _) _ | .call _ (.fn _) _ | .assign .. | .store .. | .exit _ | .ret _ | .abort => rfl
  | .cond _ a b => by simp only [Stmt.asks, Stmt.takesAddr, Stmt.takesAddrL_asks a, Stmt.takesAddrL_asks b]
  | .block b | .loop b => by simp only [Stmt.asks, Stmt.takesAddr, Stmt.takesAddrL_asks b]
theorem Stmt.takesAddrL_asks : ∀ b : List Stmt, Stmt.takesAddrL (Stmt.asksL S R b) = Stmt.takesAddrL b
  | [] => rfl
  | s :: r => by simp only [Stmt.asksL, Stmt.takesAddrL, Stmt.takesAddr_asks s, Stmt.takesAddrL_asks r]
end

mutual
theorem Stmt.has_asks (l : Nat) : ∀ s : Stmt, Stmt.has l (s.asks S R) = Stmt.has l s
  | .call _ (.foreign _) _ | .call _ (.fn _) _ | .assign .. | .store .. | .exit _ | .ret _ | .abort => rfl
  | .cond _ a b => by simp only [Stmt.asks, Stmt.has, Stmt.hasL_asks l a, Stmt.hasL_asks l b]
  | .block b | .loop b => by simp only [Stmt.asks, Stmt.has, Stmt.hasL_asks l b]
theorem Stmt.hasL_asks (l : Nat) : ∀ b : List Stmt, Stmt.hasL l (Stmt.asksL S R b) = Stmt.hasL l b
  | [] => rfl
  | s :: r => by simp only [Stmt.asksL, Stmt.hasL, Stmt.has_asks l s, Stmt.hasL_asks l r]
end

theorem Fn.arrAt_asks (f : Fn) : (f.asks S R).arrAt = f.arrAt := by
  funext top h; simp only [Fn.arrAt, Fn.asks, Fn.isArr, Stmt.takesAddrL_asks, Stmt.hasL_asks]

theorem find_asks (P : Program) (name : String) : (P.asks S R).find? (·.name == name) = (P.find? (·.name == name)).map (Fn.asks S R) := by
  unfold Program.asks
  induction P with
  | nil => rfl
  | cons g P ih =>
    simp only [List.map_cons, List.find?_cons, show (g.asks S R).name = g.name from rfl]
    split
    · rfl
    · exact ih

end

/-! ## Two runs that ask for different things -/

/-- `execG_meet` at a call. -/
theorem called_meet {arr : Bool} {G : Nat → Bool} {rA rB rC : (Nat → Half) → Option (Res × (Nat → Word) × (Nat → Half))} {m : Nat → Half}
    {x y : Res × (Nat → Word) × (Nat → Half)} (h : ∀ m0 x y, rA m0 = some x → rB m0 = some y → y = x ∧ rC m0 = some x)
    (ha : called arr G rA m = some x) (hb : called arr G rB m = some y) : y = x ∧ called arr G rC m = some x := by
  obtain ⟨a1, a2⟩ := called_some.mp ha
  obtain ⟨b1, b2⟩ := called_some.mp hb
  obtain ⟨e, c⟩ := h _ _ _ a1 b1
  refine ⟨e, called_some.mpr ⟨c, fun q m0 hm => ?_⟩⟩
  obtain ⟨e1, m1, a3, a4⟩ := a2 q m0 hm
  obtain ⟨e2, m2, b3, -⟩ := b2 q m0 hm
  exact ⟨e1, m1, (h _ _ _ a3 b3).2, a4⟩

/-- **Two runs give a third.** Where the program runs with the conditions `A`, and also with `B`, it runs with every `C` that follows from both, and all three
end in the same way. -/
theorem execG_meet {S : List String} {A B C : Asks} (hC : ∀ s vals m, A s vals m → B s vals m → C s vals m) (P : Program) : ∀ f {G : Nat → Bool} top ss e m x y,
    execG G (P.asks S A) f top (Stmt.asksL S A ss) e m = some x → execG G (P.asks S B) f top (Stmt.asksL S B ss) e m = some y →
    y = x ∧ execG G (P.asks S C) f top (Stmt.asksL S C ss) e m = some x := by
  intro f
  induction f with
  | zero => intro G top ss e m x y h; simp [execG] at h
  | succ f ih =>
  intro G top ss e m x y ha hb
  cases ss with
  | nil => simp only [Stmt.asksL, execG, Option.some.injEq] at ha hb ⊢; exact ⟨hb.symm.trans ha, ha⟩
  | cons s rest =>
  simp only [Stmt.asksL] at ha hb ⊢
  cases s with
  | assign l rv =>
    simp only [Stmt.asks, execG] at ha hb ⊢
    cases hv : rv.evalG G e m top with
    | none => rw [hv] at ha; simp at ha
    | some v => rw [hv] at ha hb; exact ih _ _ _ _ _ _ ha hb
  | store w p v =>
    simp only [Stmt.asks, execG] at ha hb ⊢
    split at ha
    · next hs => rw [if_pos hs] at hb ⊢; exact ih _ _ _ _ _ _ ha hb
    · simp at ha
  | call l g args =>
    cases g with
    | fn name =>
      simp only [Stmt.asks, execG, find_asks] at ha hb ⊢
      cases hf : P.find? (·.name == name) with
      | none => rw [hf] at ha; simp at ha
      | some fn =>
      rw [hf] at ha hb
      simp only [Option.map_some, Fn.arrAt_asks, show ∀ R, (fn.asks S R).locals = fn.locals from fun _ => rfl,
        show ∀ R, (fn.asks S R).body = Stmt.asksL S R fn.body from fun _ => rfl, Stmt.takesAddrL_asks] at ha hb ⊢
      split at ha
      · next a1 a2 a3 qa =>
        split at hb
        · next b1 b2 b3 qb =>
          obtain ⟨e1, e2⟩ := called_meet (fun _ _ _ => ih _ _ _ _ _ _) qa qb
          cases e1; rw [e2]; exact ih _ _ _ _ _ _ ha hb
        · next b2 b3 qb => cases (called_meet (fun _ _ _ => ih _ _ _ _ _ _) qa qb).1
        · simp at hb
      · next a2 a3 qa =>
        split at hb
        · next b1 b2 b3 qb => cases (called_meet (fun _ _ _ => ih _ _ _ _ _ _) qa qb).1
        · next b2 b3 qb =>
          obtain ⟨e1, e2⟩ := called_meet (fun _ _ _ => ih _ _ _ _ _ _) qa qb
          cases e1; rw [e2]; exact ⟨Option.some.inj (hb.symm.trans ha), ha⟩
        · simp at hb
      · simp at ha
    | foreign g =>
      simp only [Stmt.asks, execG_asks] at ha hb ⊢
      split at ha
      · next h1 =>
        split at hb
        · next h2 =>
          have hp : (g.asks S C).pre (args.map (·.val e)) m := by
            have h1 := h1.2.1; have h2 := h2.2.1
            unfold Foreign.asks at h1 h2 ⊢
            split
            · next q => rw [q] at h1 h2; exact hC _ _ _ h1 h2
            · next q => rw [q] at h1; exact h1
          rw [if_pos ⟨h1.1, hp, h1.2.2⟩]
          exact ih _ _ _ _ _ _ ha hb
        · simp at hb
      · simp at ha
  | cond o a b =>
    simp only [Stmt.asks, execG, ← apply_ite (Stmt.asksL S _)] at ha hb ⊢
    cases qa : execG G (P.asks S A) f top (Stmt.asksL S A (if o.val e ≠ 0#32 then a else b)) e m with
    | none => rw [qa] at ha; simp at ha
    | some y1 =>
    cases qb : execG G (P.asks S B) f top (Stmt.asksL S B (if o.val e ≠ 0#32 then a else b)) e m with
    | none => rw [qb] at hb; simp at hb
    | some y2 =>
    obtain ⟨e1, e2⟩ := ih _ _ _ _ _ _ qa qb
    subst e1
    rw [qa] at ha; rw [qb] at hb; rw [e2]
    obtain ⟨r1, e1, m1⟩ := y2
    cases r1 with
    | done => exact ih _ _ _ _ _ _ ha hb
    | _ => exact ⟨Option.some.inj (hb.symm.trans ha), ha⟩
  | block b =>
    simp only [Stmt.asks, execG] at ha hb ⊢
    cases qa : execG G (P.asks S A) f top (Stmt.asksL S A b) e m with
    | none => rw [qa] at ha; simp at ha
    | some y1 =>
    cases qb : execG G (P.asks S B) f top (Stmt.asksL S B b) e m with
    | none => rw [qb] at hb; simp at hb
    | some y2 =>
    obtain ⟨e1, e2⟩ := ih _ _ _ _ _ _ qa qb
    subst e1
    rw [qa] at ha; rw [qb] at hb; rw [e2]
    obtain ⟨r1, e1, m1⟩ := y2
    cases r1 with
    | done => exact ih _ _ _ _ _ _ ha hb
    | exit d => cases d with
      | zero => exact ih _ _ _ _ _ _ ha hb
      | succ d => exact ⟨Option.some.inj (hb.symm.trans ha), ha⟩
    | _ => exact ⟨Option.some.inj (hb.symm.trans ha), ha⟩
  | loop b =>
    simp only [Stmt.asks, execG] at ha hb ⊢
    cases qa : execG G (P.asks S A) f top (Stmt.asksL S A b) e m with
    | none => rw [qa] at ha; simp at ha
    | some y1 =>
    cases qb : execG G (P.asks S B) f top (Stmt.asksL S B b) e m with
    | none => rw [qb] at hb; simp at hb
    | some y2 =>
    obtain ⟨e1, e2⟩ := ih _ _ _ _ _ _ qa qb
    subst e1
    rw [qa] at ha; rw [qb] at hb; rw [e2]
    obtain ⟨r1, e1, m1⟩ := y2
    cases r1 with
    | done => exact ih _ (.loop b :: rest) _ _ _ _ ha hb
    | exit d => cases d with
      | zero => exact ih _ (.loop b :: rest) _ _ _ _ ha hb
      | succ d => exact ⟨Option.some.inj (hb.symm.trans ha), ha⟩
    | _ => exact ⟨Option.some.inj (hb.symm.trans ha), ha⟩
  | exit d => simp only [Stmt.asks, execG, Option.some.injEq] at ha hb ⊢; exact ⟨hb.symm.trans ha, ha⟩
  | ret o => simp only [Stmt.asks, execG, Option.some.injEq] at ha hb ⊢; exact ⟨hb.symm.trans ha, ha⟩
  | abort => simp only [Stmt.asks, execG, Option.some.injEq] at ha hb ⊢; exact ⟨hb.symm.trans ha, ha⟩

/-! ## The conditions at the calls -/

/-- **`C` holds at the calls of `sym`** that the run of `ss` reaches: wherever `ss`, a call of a function of `P`, ends if the routines in `S` ask for nothing, it also
ends if `sym` asks for `C`. -/
def AtCalls (G : Nat → Bool) (P : Program) (S : List String) (sym : String) (C : List Word → (Nat → Half) → Prop) (top : Nat) (ss : List Stmt)
    (e : Nat → Word) (m : Nat → Half) : Prop :=
  ∀ f, execG G (P.asks S .nothing) f top ss e m ≠ none → execG G (P.asks S (.only sym C)) f top ss e m ≠ none

/-- `p` for each member, as a chain of `∧`. -/
def Each {α : Type _} (p : α → Prop) : List α → Prop
  | [] => True
  | a :: r => p a ∧ Each p r

theorem Each.of_mem {α : Type _} {p : α → Prop} : ∀ {l : List α}, Each p l → ∀ a ∈ l, p a
  | _ :: _, h, _, ha => (List.mem_cons.mp ha).elim (fun e => e ▸ h.1) (Each.of_mem h.2 _)

theorem Each.imp {α : Type _} {p q : α → Prop} (h : ∀ a, p a → q a) : ∀ {l : List α}, Each p l → Each q l
  | [], _ => trivial
  | _ :: _, H => ⟨h _ H.1, Each.imp h H.2⟩

/-- What a list of conditions, each with its routine, asks for. -/
def Asks.all (cs : List (String × CallCond)) : Asks := fun s vals m => ∀ c ∈ cs, s = c.1 → c.2.form.holds vals m

/-- **All conditions together**: where the program ends if the routines ask for nothing, it ends in the same way if each asks for all its conditions. -/
theorem meets {G : Nat → Bool} {P : Program} {S : List String} {top : Nat} {ss : List Stmt} (hs : ∀ R, Stmt.asksL S R ss = ss) {e : Nat → Word} {m : Nat → Half} :
    ∀ {cs : List (String × CallCond)}, Each (fun c => AtCalls G P S c.1 c.2.form.holds top ss e m) cs → ∀ {f x},
      execG G (P.asks S .nothing) f top ss e m = some x → execG G (P.asks S (.all cs)) f top ss e m = some x
  | [], _, f, x, h => by
    have := (execG_meet (S := S) (A := .nothing) (B := .nothing) (C := .all []) (fun _ _ _ _ _ _ h => by cases h) P f top ss e m x x (by rw [hs]; exact h) (by rw [hs]; exact h)).2
    rwa [hs] at this
  | c :: cs, hc, f, x, h => by
    have h2 := meets hs hc.2 h
    cases h1 : execG G (P.asks S (.only c.1 c.2.form.holds)) f top ss e m with
    | none => exact absurd h1 (hc.1 f (by rw [h]; simp))
    | some y =>
    have := (execG_meet (S := S) (A := .all cs) (B := .only c.1 c.2.form.holds) (C := .all (c :: cs)) (fun s vals m a b d hd => by
      rcases List.mem_cons.mp hd with rfl | hd
      · exact b
      · exact a d hd) P f top ss e m x y (by rw [hs]; exact h2) (by rw [hs]; exact h1)).2
    rwa [hs] at this

/-- And with whatever follows from them. -/
theorem meets_of {G : Nat → Bool} {P : Program} {S : List String} {top : Nat} {ss : List Stmt} (hs : ∀ R, Stmt.asksL S R ss = ss) {e : Nat → Word} {m : Nat → Half}
    {cs : List (String × CallCond)} {R : Asks} (hR : ∀ s vals m, Asks.all cs s vals m → R s vals m)
    (hc : Each (fun c => AtCalls G P S c.1 c.2.form.holds top ss e m) cs) {f x}
    (h : execG G (P.asks S .nothing) f top ss e m = some x) : execG G (P.asks S R) f top ss e m = some x := by
  have h2 := meets hs hc h
  have := (execG_meet (S := S) (C := R) (fun s vals m a _ => hR s vals m a) P f top ss e m x x (by rw [hs]; exact h2) (by rw [hs]; exact h2)).2
  rwa [hs] at this

/-! ## The known values -/

/-- The locals whose value is known. -/
abbrev KnownLocals := List (Nat × Word)

def KnownLocals.Hold (K : KnownLocals) (e : Nat → Word) : Prop := ∀ l v, K.lookup l = some v → e l = v

def KnownLocals.drop (K : KnownLocals) (W : LSet) : KnownLocals := K.filter fun x => !W.has x.1

def Operand.known (K : KnownLocals) : Operand → Option Word
  | .loc i => K.lookup i
  | .const v => some v

def Rvalue.known (K : KnownLocals) : Rvalue → Option Word
  | .use o => o.known K
  | .unary op o => (o.known K).map (applyUnary op)
  | .binary op a b => match a.known K, b.known K with
    | some x, some y => if canApplyB op y then some (apply op x y) else none
    | _, _ => none
  | _ => none

def KnownLocals.set (K : KnownLocals) (l : Nat) : Option Word → KnownLocals
  | some v => (l, v) :: K.drop (LSet.one l)
  | none => K.drop (LSet.one l)

/-- The arguments of a call, as the first values of the callee's locals. -/
def argsKnown : Nat → List (Option Word) → KnownLocals
  | _, [] => []
  | i, some v :: r => (i, v) :: argsKnown (i + 1) r
  | i, none :: r => argsKnown (i + 1) r

/-- At every call of a routine that this list may reach, `T` accepts what is known of the arguments. `n` bounds the steps. -/
def walk (P : Program) (T : String → List (Option Word) → Bool) : Nat → KnownLocals → List Stmt → Bool
  | 0, _, _ => false
  | _ + 1, _, [] => true
  | n + 1, K, s :: rest => match s with
    | .assign l rv => walk P T n (K.set l (rv.known K)) rest
    | .store .. => walk P T n K rest
    | .call l (.fn name) args => match P.find? (·.name == name) with
      | none => true
      | some fn => walk P T n (argsKnown 0 (args.map (·.known K))) fn.body && walk P T n (K.drop (LSet.one l)) rest
    | .call l (.foreign g) args => T g.sym (args.map (·.known K)) && walk P T n (K.drop (LSet.one l)) rest
    | .cond o a b => (match o.known K with
        | some v => if v ≠ 0#32 then walk P T n K a else walk P T n K b
        | none => walk P T n K a && walk P T n K b) && walk P T n (K.drop (Stmt.writesL a ||| Stmt.writesL b)) rest
    | .block b => walk P T n K b && walk P T n (K.drop (Stmt.writesL b)) rest
    | .loop b => walk P T n (K.drop (Stmt.writesL b)) b && walk P T n (K.drop (Stmt.writesL b)) rest
    | _ => true

theorem known_mem {K : KnownLocals} {l : Nat} {v : Word} (h : K.lookup l = some v) : (l, v) ∈ K := by
  induction K with
  | nil => cases h
  | cons a K ih =>
    obtain ⟨k, w⟩ := a
    rw [List.lookup_cons] at h
    split at h
    · next q => cases h; rw [eq_of_beq q]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

theorem lookup_drop {K : KnownLocals} {W : LSet} {l : Nat} : (K.drop W).lookup l = if W.has l then none else K.lookup l := by
  unfold KnownLocals.drop
  induction K with
  | nil => simp
  | cons a K ih =>
    obtain ⟨k, w⟩ := a
    rw [List.filter_cons]
    by_cases hk : l = k
    · subst hk
      cases hw : W.has l with
      | true => simp only [hw, Bool.not_true, Bool.false_eq_true, if_false, if_true, ih]
      | false => simp only [Bool.not_false, if_true, List.lookup_cons, beq_self_eq_true, Bool.false_eq_true, if_false]
    · have hb : (l == k) = false := beq_false_of_ne hk
      split
      · rw [List.lookup_cons, hb, List.lookup_cons, hb]; exact ih
      · rw [List.lookup_cons, hb]; exact ih

theorem KnownLocals.Hold.drop {K : KnownLocals} {e e1 : Nat → Word} (h : K.Hold e) {W : LSet} (hW : ∀ i, W.has i = false → e1 i = e i) : (K.drop W).Hold e1 := by
  intro l v hl
  rw [lookup_drop] at hl
  split at hl
  · cases hl
  · next q => rw [hW l (by simpa using q)]; exact h l v hl

theorem KnownLocals.drop_drop (K : KnownLocals) (W : LSet) : (K.drop W).drop W = K.drop W := by
  simp only [KnownLocals.drop, List.filter_filter, Bool.and_self]

theorem Operand.known_ok {K : KnownLocals} {e : Nat → Word} (h : K.Hold e) {o : Operand} {v : Word} (ho : o.known K = some v) : o.val e = v := by
  cases o with
  | loc i => exact h i v ho
  | const w => exact Option.some.inj ho

theorem Rvalue.known_ok {K : KnownLocals} {e : Nat → Word} (h : K.Hold e) {rv : Rvalue} {v w : Word} {G : Nat → Bool} {m : Nat → Half} {top : Nat}
    (hk : rv.known K = some v) (hw : rv.evalG G e m top = some w) : w = v := by
  have hw := Rvalue.evalG_eval hw
  cases rv with
  | use o => simp only [Rvalue.known, Rvalue.eval, Option.some.injEq] at hk hw; rw [← hw, Operand.known_ok h hk]
  | unary op o =>
    simp only [Rvalue.known, Rvalue.eval, Option.some.injEq, Option.map_eq_some_iff] at hk hw
    obtain ⟨a, h1, h2⟩ := hk
    rw [← hw, Operand.known_ok h h1, h2]
  | binary op a b =>
    simp only [Rvalue.known] at hk
    split at hk
    · next x y hx hy =>
      simp only [Rvalue.eval, Operand.known_ok h hx, Operand.known_ok h hy] at hw
      exact Option.some.inj (hw.symm.trans hk)
    · cases hk
  | load w p => cases hk
  | elem b i => cases hk
  | elemH x b i => cases hk
  | addrOf l => cases hk

theorem KnownLocals.Hold.set {K : KnownLocals} {e : Nat → Word} (h : K.Hold e) (l : Nat) {o : Option Word} {w : Word} (ho : ∀ v, o = some v → w = v) :
    (K.set l o).Hold (setL e l w) := by
  have hd : (K.drop (LSet.one l)).Hold (setL e l w) := h.drop fun i hi => setL_other i hi
  cases o with
  | none => exact hd
  | some v =>
    intro i u hi
    simp only [KnownLocals.set, List.lookup_cons] at hi
    split at hi
    · next q => rw [eq_of_beq q, setL, if_pos rfl]; exact (ho v rfl).trans (Option.some.inj hi)
    · exact hd i u hi

theorem argsKnown_get : ∀ {ks : List (Option Word)} {i l : Nat} {v : Word}, (argsKnown i ks).lookup l = some v → i ≤ l ∧ ks[l - i]? = some (some v)
  | [], _, _, _, h => by cases h
  | none :: r, i, l, v, h => by
    obtain ⟨a, b⟩ := argsKnown_get (ks := r) h
    exact ⟨by omega, by rw [show l - i = (l - (i + 1)) + 1 by omega, List.getElem?_cons_succ]; exact b⟩
  | some w :: r, i, l, v, h => by
    simp only [argsKnown, List.lookup_cons] at h
    split at h
    · next q => rw [eq_of_beq q]; exact ⟨Nat.le_refl _, by rw [Nat.sub_self]; exact congrArg some h⟩
    · obtain ⟨a, b⟩ := argsKnown_get (ks := r) h
      exact ⟨by omega, by rw [show l - i = (l - (i + 1)) + 1 by omega, List.getElem?_cons_succ]; exact b⟩

theorem agree_args {K : KnownLocals} {e : Nat → Word} (h : K.Hold e) (args : List Operand) : ArgsAgree (args.map (·.known K)) (args.map (·.val e)) := by
  intro i v hi
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hi ⊢
  obtain ⟨o, h1, h2⟩ := hi
  exact ⟨o, h1, Operand.known_ok h h2⟩

/-- The callee's locals begin as known. -/
theorem hold_args {ks : List (Option Word)} {args : List Operand} {e : Nat → Word} (h : ArgsAgree ks (args.map (·.val e))) :
    (argsKnown 0 ks).Hold fun i => if h : i < args.length then args[i].val e else 0#32 := by
  intro l v hl
  have := h _ _ (argsKnown_get hl).2
  simp only [Nat.sub_zero, List.getElem?_map, Option.map_eq_some_iff] at this
  obtain ⟨o, h1, h2⟩ := this
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.mp h1
  simp only [h3, dif_pos, h4, h2]

/-- **What the walk accepts, holds at the calls.** -/
theorem execG_walk {S : List String} {B : Asks} {T : String → List (Option Word) → Bool}
    (hT : ∀ s ks vals m, ArgsAgree ks vals → T s ks = true → B s vals m) (P : Program) : ∀ f {G : Nat → Bool} n K top ss e m x, K.Hold e → walk P T n K ss = true →
    execG G (P.asks S .nothing) f top (Stmt.asksL S .nothing ss) e m = some x → execG G (P.asks S B) f top (Stmt.asksL S B ss) e m = some x := by
  intro f
  induction f with
  | zero => intro G n K top ss e m x _ _ h; simp [execG] at h
  | succ f ih =>
  intro G n K top ss e m x hK hw ha
  cases n with
  | zero => cases hw
  | succ n =>
  cases ss with
  | nil => simpa only [Stmt.asksL, execG] using ha
  | cons s rest =>
  simp only [Stmt.asksL] at ha ⊢
  cases s with
  | assign l rv =>
    simp only [Stmt.asks, execG] at ha ⊢
    cases hv : rv.evalG G e m top with
    | none => rw [hv] at ha; simp at ha
    | some v => rw [hv] at ha; exact ih _ _ _ _ _ _ _ (hK.set l fun v' hv' => Rvalue.known_ok hK hv' hv) hw ha
  | store w p v =>
    simp only [Stmt.asks, execG] at ha ⊢
    split at ha
    · next hs => rw [if_pos hs]; exact ih _ _ _ _ _ _ _ hK hw ha
    · simp at ha
  | call l g args =>
    cases g with
    | fn name =>
      simp only [Stmt.asks, execG, find_asks] at ha ⊢
      simp only [walk] at hw
      cases hf : P.find? (·.name == name) with
      | none => rw [hf] at ha; simp at ha
      | some fn =>
      rw [hf] at ha hw
      simp only [Bool.and_eq_true] at hw
      simp only [Option.map_some, Fn.arrAt_asks, show ∀ R, (fn.asks S R).locals = fn.locals from fun _ => rfl,
        show ∀ R, (fn.asks S R).body = Stmt.asksL S R fn.body from fun _ => rfl, Stmt.takesAddrL_asks] at ha ⊢
      have hc := fun x => called_mono (x := x) (arr := Stmt.takesAddrL fn.body) (G := G) (m := m) (fun m0 y (q : execG (plus G (fn.arrAt (calleeTop top fn.locals (args.length - 6)))) (P.asks S .nothing) f (calleeTop top fn.locals (args.length - 6))
        (Stmt.asksL S .nothing fn.body) (fun i => if h : i < args.length then args[i].val e else 0#32) m0 = some y) => ih n _ _ _ _ _ _ (hold_args (agree_args hK args)) hw.1 q)
      split at ha
      · next a1 a2 a3 qa => rw [hc _ qa]; exact ih _ _ _ _ _ _ _ (hK.drop fun i hi => setL_other i hi) hw.2 ha
      · next a2 a3 qa => rw [hc _ qa]; exact ha
      · simp at ha
    | foreign g =>
      simp only [walk, Bool.and_eq_true] at hw
      simp only [Stmt.asks, execG_asks] at ha ⊢
      split at ha
      · next h1 =>
        have hp : (g.asks S B).pre (args.map (·.val e)) m := by
          have h1 := h1.2.1
          unfold Foreign.asks at h1 ⊢
          split
          · exact hT _ _ _ _ (agree_args hK args) hw.1
          · next q => rw [q] at h1; exact h1
        rw [if_pos ⟨h1.1, hp, h1.2.2⟩]
        refine ih _ _ _ _ _ _ _ (hK.drop fun i hi => ?_) hw.2 ha
        unfold Foreign.put; split
        · exact setL_other i hi
        · rfl
      · simp at ha
  | cond o a b =>
    simp only [Stmt.asks, execG, ← apply_ite (Stmt.asksL S _)] at ha ⊢
    simp only [walk, Bool.and_eq_true] at hw
    cases qa : execG G (P.asks S .nothing) f top (Stmt.asksL S .nothing (if o.val e ≠ 0#32 then a else b)) e m with
    | none => rw [qa] at ha; simp at ha
    | some y1 =>
    have h1 : walk P T n K (if o.val e ≠ 0#32 then a else b) = true := by
      have h1 := hw.1
      split at h1
      · next v hv =>
        rw [Operand.known_ok hK hv]
        split at h1
        · next q => rw [if_pos q]; exact h1
        · next q => rw [if_neg q]; exact h1
      · rw [Bool.and_eq_true] at h1
        split
        · exact h1.1
        · exact h1.2
    rw [ih _ _ _ _ _ _ _ hK h1 qa]
    rw [qa] at ha
    obtain ⟨r1, e1, m1⟩ := y1
    have hd : (K.drop (Stmt.writesL a ||| Stmt.writesL b)).Hold e1 := hK.drop fun i hi =>
      execG_kept _ _ _ _ _ _ _ _ _ _ qa i (by
        rw [Stmt.writesL_asks]; split
        · exact LSet.has_writes_left hi
        · exact LSet.has_writes_right hi)
    cases r1 with
    | done => exact ih _ _ _ _ _ _ _ hd hw.2 ha
    | _ => exact ha
  | block b =>
    simp only [Stmt.asks, execG] at ha ⊢
    simp only [walk, Bool.and_eq_true] at hw
    cases qa : execG G (P.asks S .nothing) f top (Stmt.asksL S .nothing b) e m with
    | none => rw [qa] at ha; simp at ha
    | some y1 =>
    rw [ih _ _ _ _ _ _ _ hK hw.1 qa]
    rw [qa] at ha
    obtain ⟨r1, e1, m1⟩ := y1
    have hd : (K.drop (Stmt.writesL b)).Hold e1 := hK.drop fun i hi => execG_kept _ _ _ _ _ _ _ _ _ _ qa i (by rw [Stmt.writesL_asks]; exact hi)
    cases r1 with
    | done => exact ih _ _ _ _ _ _ _ hd hw.2 ha
    | exit d => cases d with
      | zero => exact ih _ _ _ _ _ _ _ hd hw.2 ha
      | succ d => exact ha
    | _ => exact ha
  | loop b =>
    simp only [Stmt.asks, execG] at ha ⊢
    have hw' := hw
    simp only [walk, Bool.and_eq_true] at hw
    cases qa : execG G (P.asks S .nothing) f top (Stmt.asksL S .nothing b) e m with
    | none => rw [qa] at ha; simp at ha
    | some y1 =>
    rw [ih _ _ _ _ _ _ _ (hK.drop fun _ _ => rfl) hw.1 qa]
    rw [qa] at ha
    obtain ⟨r1, e1, m1⟩ := y1
    have hd : (K.drop (Stmt.writesL b)).Hold e1 := hK.drop fun i hi => execG_kept _ _ _ _ _ _ _ _ _ _ qa i (by rw [Stmt.writesL_asks]; exact hi)
    have hl : walk P T (n + 1) (K.drop (Stmt.writesL b)) (.loop b :: rest) = true := by
      simp only [walk, KnownLocals.drop_drop, Bool.and_eq_true]; exact hw
    cases r1 with
    | done => exact ih _ _ _ (.loop b :: rest) _ _ _ hd hl ha
    | exit d => cases d with
      | zero => exact ih _ _ _ (.loop b :: rest) _ _ _ hd hl ha
      | succ d => exact ha
    | _ => exact ha
  | exit d => simpa only [Stmt.asks, execG] using ha
  | ret o => simpa only [Stmt.asks, execG] using ha
  | abort => simpa only [Stmt.asks, execG] using ha

/-- The walk through the function `name`, called with arguments of which `ks` are known: `F` is met at each call of `sym`. -/
def walkFn (P : Program) (n : Nat) (sym : String) (F : CallForm) (name : String) (ks : List (Option Word)) : Bool :=
  match P.find? (·.name == name) with
  | none => true
  | some fn => walk P (fun s as => !(s == sym) || F.test as) n (argsKnown 0 ks) fn.body

/-- A list of arguments of which those in `prs` are known. -/
def argsGiven (n : Nat) (prs : List (Nat × Word)) : List (Option Word) := (List.range n).map (prs.lookup ·)

theorem agree_of {n : Nat} {prs : List (Nat × Word)} {val : Nat → Word} (h : Each (fun x => val x.1 = x.2) prs) {args : List Operand} {e : Nat → Word}
    (ha : args.map (·.val e) = (List.range n).map val) : ArgsAgree (argsGiven n prs) (args.map (·.val e)) := by
  intro i v hi
  rw [ha]
  simp only [argsGiven, List.getElem?_map, Option.map_eq_some_iff] at hi ⊢
  obtain ⟨j, h1, h2⟩ := hi
  exact ⟨j, h1, h.of_mem _ (known_mem h2)⟩

theorem agree_none (vals : List Word) : ArgsAgree (argsGiven 0 []) vals := fun i v h => by cases i <;> cases h

/-- **The walk proves the condition.** `ks` are the arguments known to the caller. -/
theorem atCalls_of_walk {G : Nat → Bool} {P : Program} {S : List String} {n : Nat} {sym : String} {F : CallForm} {top l : Nat} {name : String}
    {args : List Operand} {e : Nat → Word} {m : Nat → Half} {ks : List (Option Word)} (hk : ArgsAgree ks (args.map (·.val e)))
    (h : walkFn P n sym F name ks = true) : AtCalls G P S sym F.holds top [.call l (.fn name) args] e m := by
  intro f hf
  cases f with
  | zero => simp [execG] at hf
  | succ f =>
  cases hx : execG G (P.asks S .nothing) (f + 1) top [.call l (.fn name) args] e m with
  | none => exact absurd hx hf
  | some x =>
  suffices execG G (P.asks S (.only sym F.holds)) (f + 1) top [.call l (.fn name) args] e m = some x by rw [this]; simp
  have hT : ∀ s ks vals m, ArgsAgree ks vals → (!(s == sym) || F.test ks) = true → Asks.only sym F.holds s vals m := by
    intro s ks vals m ha ht hs
    subst hs
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_or] at ht
    exact F.test_ok ha ht m
  simp only [execG, find_asks] at hx ⊢
  unfold walkFn at h
  cases hq : P.find? (·.name == name) with
  | none => rw [hq] at hx; simp at hx
  | some fn =>
  rw [hq] at hx h
  simp only [Option.map_some, Fn.arrAt_asks, show ∀ R, (fn.asks S R).locals = fn.locals from fun _ => rfl,
    show ∀ R, (fn.asks S R).body = Stmt.asksL S R fn.body from fun _ => rfl, Stmt.takesAddrL_asks] at hx ⊢
  have hc := fun x => called_mono (x := x) (arr := Stmt.takesAddrL fn.body) (G := G) (m := m) (fun m0 y (q : execG (plus G (fn.arrAt (calleeTop top fn.locals (args.length - 6)))) (P.asks S .nothing) f (calleeTop top fn.locals (args.length - 6))
    (Stmt.asksL S .nothing fn.body) (fun i => if h : i < args.length then args[i].val e else 0#32) m0 = some y) => execG_walk hT P f n _ _ _ _ _ _ (hold_args hk) h q)
  have hn : ∀ e' m', execG G (P.asks S .nothing) f top [] e' m' = execG G (P.asks S (.only sym F.holds)) f top [] e' m' := by
    intro e' m'; cases f <;> simp only [execG]
  split at hx
  · next a1 a2 a3 qa => rw [hc _ qa]; exact (hn _ _).symm.trans hx
  · next a2 a3 qa => rw [hc _ qa]; exact hx
  · simp at hx

end Vspa.Backend.Mir
