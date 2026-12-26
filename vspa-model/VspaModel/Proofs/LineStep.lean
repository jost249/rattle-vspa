/-
One bundle of a line kernel: what `bundleD` (LineCheck.lean) says after it is true of the machine's state (docs/PROOFS.md, "Line kernels").

`Rel e T d s`: `d` is true of the state `s` in the round whose first line is `T`, where `e` gives the lines of the inputs at the entry. Each phase of the machine's data path
keeps it, and does not stop where the check's phase does not.
-/
import VspaModel.Proofs.LineVal

namespace Vspa.Machine.Lines
open Vspa.Proofs
open Vspa.Machine.Walk
open Vspa.Arith.Lane (Prec SignMod wrConv cmadLane zero)

/-! ## A list that is known at its beginning -/

/-- `f` relates `l` and the beginning of `k`, and `P` holds of the rest of `k`. -/
def Pre {α β : Type} (f : α → β → Prop) (P : List β → Prop) : List α → List β → Prop
  | [], k => P k
  | x :: l, y :: k => f x y ∧ Pre f P l k
  | _ :: _, [] => False

theorem Pre.imp {α β : Type} {f g : α → β → Prop} {P Q : List β → Prop} (hf : ∀ x y, f x y → g x y) (hP : ∀ k, P k → Q k) :
    ∀ (l : List α) (k : List β), Pre f P l k → Pre g Q l k
  | [], k, h => hP k h
  | _ :: l, _ :: k, h => ⟨hf _ _ h.1, Pre.imp hf hP l k h.2⟩
  | _ :: _, [], h => h.elim

theorem Pre.map {α β γ δ : Type} {f : α → β → Prop} {g : γ → δ → Prop} {P : List β → Prop} {Q : List δ → Prop} (a : α → γ) (b : β → δ) (hf : ∀ x y, f x y → g (a x) (b y))
    (hP : ∀ k, P k → Q (k.map b)) : ∀ (l : List α) (k : List β), Pre f P l k → Pre g Q (l.map a) (k.map b)
  | [], k, h => hP k h
  | _ :: l, _ :: k, h => ⟨hf _ _ h.1, Pre.map a b hf hP l k h.2⟩
  | _ :: _, [], h => h.elim

theorem Pre.take {α β : Type} {f : α → β → Prop} {P : List β → Prop} (hP : ∀ k n, P k → P (k.take n)) :
    ∀ (n : Nat) (l : List α) (k : List β), l.length ≤ n → Pre f P l k → Pre f P l (k.take n)
  | n, [], k, _, h => hP k n h
  | n + 1, _ :: l, _ :: k, hn, h => ⟨h.1, Pre.take hP n l k (by simpa using hn) h.2⟩
  | _, _ :: _, [], _, h => h.elim
  | 0, _ :: _, _ :: _, hn, _ => by simp at hn

/-- The first with a property. -/
theorem Pre.find {α β : Type} {f : α → β → Prop} {P : List β → Prop} (p : α → Bool) (q : β → Bool) (hpq : ∀ x y, f x y → p x = q y) :
    ∀ (l : List α) (k : List β), Pre f P l k → (∀ x, l.find? p = some x → ∃ y, k.find? q = some y ∧ f x y) ∧ (l.find? p = none → ∃ r, P r ∧ k.find? q = r.find? q)
  | [], k, h => ⟨(fun _ e => nomatch e), fun _ => ⟨k, h, rfl⟩⟩
  | x :: l, y :: k, h => by
    have e := hpq x y h.1
    obtain ⟨a, b⟩ := Pre.find p q hpq l k h.2
    rw [List.find?_cons, List.find?_cons, ← e]
    cases hx : p x with
    | true => exact ⟨fun z hz => by cases hz; exact ⟨y, rfl, h.1⟩, fun h => nomatch h⟩
    | false => exact ⟨a, b⟩
  | _ :: _, [], h => h.elim

theorem Pre.upTo {α β : Type} {f : α → β → Prop} {P : List β → Prop} {Q : List β → Prop} (p : α → Bool) (hQ : ∀ k, Q k) (hP : ∀ k, P k → Q k) :
    ∀ (l : List α) (k : List β), Pre f P l k → Pre f Q (upTo p l) k
  | [], k, h => hP k h
  | x :: l, y :: k, h => by
    unfold Lines.upTo
    split
    · exact ⟨h.1, hQ k⟩
    · exact ⟨h.1, Pre.upTo p hQ hP l k h.2⟩
  | _ :: _, [], h => h.elim

/-- If none of the list has the property, `upTo` leaves it as it is. -/
theorem upTo_none {α : Type} (p : α → Bool) : ∀ l : List α, l.any p = false → upTo p l = l
  | [], _ => rfl
  | x :: l, h => by
    rw [List.any_cons, Bool.or_eq_false_iff] at h
    unfold Lines.upTo
    rw [h.1, upTo_none p l h.2]; rfl

/-! ## What the abstract state says -/

/-- The age `a` stands for itself below `c`, and `c` for `c` or more. -/
def AgeOk (c a a' : Nat) : Prop := if a < c then a' = a else c ≤ a'

theorem AgeOk.le {c a a' : Nat} (h : AgeOk c a a') : decide (c ≤ a) = decide (c ≤ a') := by
  unfold AgeOk at h
  split at h
  · rw [h]
  · rw [decide_eq_true (by omega : c ≤ a), decide_eq_true h]

theorem AgeOk.next {c a a' : Nat} (h : AgeOk c a a') : AgeOk c (min (a + 1) c) (a' + 1) := by
  unfold AgeOk at h ⊢
  split at h <;> split <;> omega

/-- The value `v` is `f`, as far as it is known. -/
def VOk (e : Env) (T : Int) (n : Nat) (v : V) (f : Nat → Word) : Prop := ∀ x, v = .ok x → ∀ i, i < n → f i = x.val e T i

/-- The same for a half of which only the beginning is known. -/
def POk (e : Env) (T : Int) (v : V) (f : Nat → Word) : Prop := ∀ m x, v = .part m x → ∀ i, i < 16 → i < m → f i = x.val e T i

def SnapOk (e : Env) (T : Int) (x : Nat × V) (y : Snap) : Prop := AgeOk 2 x.1 y.age ∧ VOk e T 64 x.2 (fun i => y.v[i]!)

def OpOk (e : Env) (T : Int) (x : Au) (y : OpRes) : Prop :=
  AgeOk 4 x.age y.age ∧ VOk e T 64 x.v (fun i => y.v[i]!) ∧ (x.real = true → y.kind = .real) ∧ (x.whole = true → y.kind ≠ .cplx) ∧ (x.cplx = true → y.kind = .cplx)

/-- What is known of the caller's results. -/
def OldOk (old : Option Nat) (k : List OpRes) : Prop := ∀ a, old = some a → ∀ o, k.head? = some o → a ≤ o.age ∧ o.kind = .real

def LineOk (e : Env) (T : Int) (l : Ln) (L : Landing) : Prop := (L.off = l.off ∧ l.off < 64 ∧ l.off % 2 = 0) ∧ ∀ i, i < 32 → L.line[i]! = e l.b (if l.fixed then l.k else T + l.k).toNat i

def FlyOk (e : Env) (T : Int) (x : Nat × Ln) (L : Landing) : Prop := L.due = x.1 ∧ LineOk e T x.2 L

/-- `Vprec` before the last bundles. -/
def hist (h : VHist) : List Prec := [h.h1, h.h2, h.h3, h.h4, h.h5, h.h6]

structure Rel (e : Env) (T : Int) (d : D) (s : St) : Prop where
  vs : s.vra.size = 256
  vl : d.vra.length = 16
  vra : ∀ i : Nat, i < 16 → VOk e T 16 (d.vra[i]?.getD (.bad ⟨0, 0⟩)) (fun j => s.vraWord (i / 2) (16 * (i % 2) + j))
  part : ∀ i : Nat, i < 16 → POk e T (d.vra[i]?.getD (.bad ⟨0, 0⟩)) (fun j => s.vraWord (i / 2) (16 * (i % 2) + j))
  us : s.vraU.size = 512
  ps : s.sprec.size = 3
  rag : ∀ (q : Nat) (g : Rag), q < 5 → d.rag[q]?.getD none = some g → s.rag[q]! = g ∧ s.rag.size = 5
  prec : ∀ p, d.prec = some p → (s.sprec[0]! = p.1 ∧ s.sprec[1]! = p.2.1 ∧ s.sprec[2]! = p.2.2.1) ∧ s.auPrec = p.2.2.2
  vp : ∀ p, d.vp = some p → s.vPrec = p
  vh : ∀ (i : Nat) (p : Prec), d.vh[i]?.getD none = some p → (hist s.vHist)[i]? = some p
  ms : s.mode.size = 3
  ml : d.mode.length = 3
  sl : d.snaps.length = 3
  sg : s.mode[1]!.sign = {} ∧ s.mode[2]!.sign = {}
  mode : ∀ (q : Nat) (m : PortMode), q < 3 → d.mode[q]?.getD none = some m → s.mode[q]! = m
  ss : s.snaps.size = 3
  snaps : ∀ q : Nat, q < 3 → Pre (SnapOk e T) (fun _ => True) (d.snaps[q]?.getD []) s.snaps[q]!
  ops : Pre (OpOk e T) (OldOk d.old) d.ops s.ops
  fly : Pre (FlyOk e T) (· = []) d.fly s.inflight
  dat : ∀ l, d.dat = some l → ∃ L, s.dataReg = some L ∧ LineOk e T l L
  flt : s.fault = none
  rot : ∀ b, d.rot = some b → (b = 0 ∧ s.rot = some "r0r1r2") ∨ (b = 2 ∧ s.rot = some "r2r3r2")
  fft : ∀ v, d.fft = some v → s.cregD 15 = v

/-- `Rel` looks at the vector side only. -/
structure Vec (s t : St) : Prop where
  vra : t.vra = s.vra
  vraU : t.vraU = s.vraU
  rag : t.rag = s.rag
  sprec : t.sprec = s.sprec
  auPrec : t.auPrec = s.auPrec
  vPrec : t.vPrec = s.vPrec
  mode : t.mode = s.mode
  snaps : t.snaps = s.snaps
  ops : t.ops = s.ops
  inflight : t.inflight = s.inflight
  dataReg : t.dataReg = s.dataReg
  fault : t.fault = s.fault
  vHist : t.vHist = s.vHist
  rot : t.rot = s.rot
  creg : t.creg = s.creg

theorem Rel.vec {e : Env} {T : Int} {d : D} {s t : St} (h : Rel e T d s) (k : Vec s t) : Rel e T d t := by
  have w : ∀ r j, t.vraWord r j = s.vraWord r j := fun r j => by unfold St.vraWord; rw [k.vra]
  exact { vs := by rw [k.vra]; exact h.vs, vl := h.vl, vra := fun i hi x hx j hj => (w _ _).trans (h.vra i hi x hx j hj), part := fun i hi m x hx j hj hm => (w _ _).trans (h.part i hi m x hx j hj hm), us := by rw [k.vraU]; exact h.us, ps := by rw [k.sprec]; exact h.ps,
          rag := by rw [k.rag]; exact h.rag, prec := by rw [k.sprec, k.auPrec]; exact h.prec, vp := by rw [k.vPrec]; exact h.vp, vh := by rw [k.vHist]; exact h.vh,
          ms := by rw [k.mode]; exact h.ms, ml := h.ml, sl := h.sl, sg := by rw [k.mode]; exact h.sg, mode := by rw [k.mode]; exact h.mode, ss := by rw [k.snaps]; exact h.ss,
          snaps := by rw [k.snaps]; exact h.snaps, ops := by rw [k.ops]; exact h.ops, fly := by rw [k.inflight]; exact h.fly, dat := by rw [k.dataReg]; exact h.dat,
          flt := by rw [k.fault]; exact h.flt, rot := by rw [k.rot]; exact h.rot,
          fft := by unfold St.cregD; rw [k.creg]; exact h.fft }

theorem vec_setReg (s : St) (r : Reg) (v : Word) : Vec s (s.setReg r v) := by unfold St.setReg; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem VOk.sh {e : Env} {T : Int} {n : Nat} {v : V} {f : Nat → Word} (u : Int) (h : VOk e T n v f) : VOk e (T - u) n (v.sh u) f := by
  intro x hx i hi
  cases v with
  | bad | part => cases hx
  | ok y => cases hx; rw [Tm.val_sh, show T - u + u = T by omega]; exact h y rfl i hi

theorem POk.sh {e : Env} {T : Int} {v : V} {f : Nat → Word} (u : Int) (h : POk e T v f) : POk e (T - u) (v.sh u) f := by
  intro m x hx i hi hm
  cases v with
  | bad | ok => cases hx
  | part n y => cases hx; rw [Tm.val_sh, show T - u + u = T by omega]; exact h _ y rfl i hi hm

/-- The same state, seen from another round. -/
theorem Rel.sh {e : Env} {T : Int} {d : D} {s : St} (u o : Int) (h : Rel e T d s) : Rel e (T - u) (d.sh u o) s := by
  have ln : ∀ l L, LineOk e T l L → LineOk e (T - u) (l.sh u) L := fun l L h => ⟨by have := h.1; unfold Ln.sh; split <;> exact this, fun i hi => by
    rw [h.2 i hi]
    unfold Ln.sh
    cases hf : l.fixed
    · simp only [Bool.false_eq_true, if_false]; rw [show T - u + (l.k + u) = T + l.k by omega]
    · simp only [if_true, hf]⟩
  exact {
    vs := h.vs, vl := by unfold D.sh; dsimp only; rw [List.length_map]; exact h.vl
    vra := fun i hi => by
      have := (h.vra i hi).sh u
      unfold D.sh; dsimp only
      rw [List.getElem?_map]
      cases hd : d.vra[i]? with
      | none => rw [hd] at this; exact this
      | some v => rw [hd] at this; exact this
    part := fun i hi => by
      have := (h.part i hi).sh u
      unfold D.sh; dsimp only
      rw [List.getElem?_map]
      cases hd : d.vra[i]? with
      | none => rw [hd] at this; exact this
      | some v => rw [hd] at this; exact this
    us := h.us, ps := h.ps, rag := h.rag, prec := h.prec, vp := h.vp, vh := h.vh, ms := h.ms, ml := h.ml, sg := h.sg, mode := h.mode, ss := h.ss
    sl := by unfold D.sh; dsimp only; rw [List.length_map]; exact h.sl
    snaps := fun q hq => by
      have := Pre.map (Q := fun _ => True) (g := SnapOk e (T - u)) (fun x : Nat × V => (x.1, x.2.sh u)) id (fun x y (h : SnapOk e T x y) => ⟨h.1, h.2.sh u⟩) (fun _ _ => trivial) _ _ (h.snaps q hq)
      rw [List.map_id] at this
      unfold D.sh; dsimp only
      rw [List.getElem?_map]
      cases hd : d.snaps[q]? with
      | none => rw [hd] at this; exact this
      | some v => rw [hd] at this; exact this
    ops := by
      have := Pre.map (Q := OldOk d.old) (g := OpOk e (T - u)) (fun o : Au => { o with v := o.v.sh u }) id (fun x y (h : OpOk e T x y) => ⟨h.1, h.2.1.sh u, h.2.2⟩)
        (fun k hk => by rw [List.map_id]; exact hk) _ _ h.ops
      rw [List.map_id] at this; exact this
    fly := by
      have := Pre.map (Q := (· = [])) (g := FlyOk e (T - u)) (fun x : Nat × Ln => (x.1, x.2.sh u)) id (fun x y (h : FlyOk e T x y) => ⟨h.1, ln _ _ h.2⟩)
        (fun k hk => by rw [List.map_id]; exact hk) _ _ h.fly
      rw [List.map_id] at this; exact this
    dat := fun l hl => by
      unfold D.sh at hl; dsimp only at hl
      cases hd : d.dat with
      | none => rw [hd] at hl; cases hl
      | some l' => rw [hd] at hl; cases hl; obtain ⟨L, h1, h2⟩ := h.dat l' hd; exact ⟨L, h1, ln _ _ h2⟩
    flt := h.flt, rot := h.rot, fft := h.fft }

/-! ## Folds -/

theorem fold_ok {A B I : Type} (f : B → I → M B) (g : A → I → M A) (R : A → B → Prop) : ∀ (l : List I) (d d' : A) (t : B),
    (∀ i ∈ l, ∀ d t d', R d t → g d i = .ok d' → ∃ t', f t i = .ok t' ∧ R d' t') → R d t → l.foldlM g d = .ok d' → ∃ t', l.foldlM f t = .ok t' ∧ R d' t'
  | [], d, d', t, _, h, e => by cases e; exact ⟨t, rfl, h⟩
  | i :: l, d, d', t, one, h, e => by
    rw [List.foldlM_cons] at e
    cases hi : g d i with
    | error _ => rw [hi] at e; cases e
    | ok d1 =>
      rw [hi] at e
      obtain ⟨t1, h1, h2⟩ := one i (.head _) d t d1 h hi
      obtain ⟨t2, h3, h4⟩ := fold_ok f g R l d1 d' t1 (fun j hj => one j (.tail _ hj)) h2 e
      exact ⟨t2, by rw [List.foldlM_cons, h1]; exact h3, h4⟩

/-! ## Modes -/

theorem getD_set {α : Type} (l : List (Option α)) (p q : Nat) (v : Option α) (hp : p < l.length) : (l.set p v)[q]?.getD none = if q = p then v else l[q]?.getD none := by
  by_cases h : q = p
  · subst h; rw [if_pos rfl, List.getElem?_set_self hp]; rfl
  · rw [if_neg h, List.getElem?_set_ne (Ne.symm h)]

/-- What `applySmode` has gathered after some items, and what the check has. -/
def SmOk (md : List (Option PortMode)) (named : Bool) (a : Array PortMode) : Prop :=
  a.size = 3 ∧ md.length = 3 ∧ a[1]!.sign = {} ∧ a[2]!.sign = {} ∧ ∀ q m, q < 3 → md[q]?.getD none = some m → (if q = 0 ∧ named = true then a[q]!.mode = m.mode else a[q]! = m)

theorem port_lt (it : String) (p : Nat) (m : SMode) (sg : Option String) (h : parseSmodeItem it = .ok (some (p, m), sg)) : p < 3 := by
  unfold parseSmodeItem at h
  split at h <;> first | (cases h; decide) | (cases h; done) | skip
  unfold parseSmodePerm at h
  split at h <;> first | (cases h; decide) | (cases h; done) | skip
  all_goals (simp only [throw, throwThe, MonadExceptOf.throw] at h; cases h)

/-- `applySmode` as a fold. -/
def smItem (x : Array PortMode × SignMod × Bool × Bool) (it : String) : M (Array PortMode × SignMod × Bool × Bool) := do
  let (pm, sg) ← parseSmodeItem it
  let (md, named) := match pm with
    | some (p, m) => (x.1.set! p { (x.1[p]!) with mode := m }, x.2.2.1 || p == 0)
    | none => (x.1, x.2.2.1)
  match sg with
  | some g => pure (md, (match g with | "conj" => { x.2.1 with conj := true } | "chs" => { x.2.1 with chs := true } | _ => { x.2.1 with abs := true }), named, true)
  | none => pure (md, x.2.1, named, x.2.2.2)

theorem forIn_fold {A I : Type} (f : I → A → M (ForInStep A)) (g : A → I → M A) (hf : ∀ i a, f i a = (g a i >>= fun b => pure (.yield b))) :
    ∀ (l : List I) (a : A), forIn l a f = l.foldlM g a
  | [], a => rfl
  | i :: l, a => by
    rw [List.forIn_cons, List.foldlM_cons, hf]
    cases g a i with
    | error _ => rfl
    | ok b => exact forIn_fold f g hf l b

theorem applySmode_eq (s : St) (its : List String) : applySmode s its = (its.foldlM smItem (s.mode, {}, false, false) >>= fun x =>
    if x.2.2.2 && !x.2.2.1 then throw "set.Smode with an S0 sign modifier but no S0 mode" else
      if signStop x.2.1 its then throw "set.Smode: S0conj with S0group2nc, or a sign with S0zeros (not modelled)" else
      pure { s with mode := if x.2.2.1 then x.1.set! 0 { (x.1[0]!) with sign := x.2.1 } else x.1 }) := by
  unfold applySmode
  dsimp only
  rw [forIn_fold _ smItem]
  · cases its.foldlM smItem (s.mode, {}, false, false) with
    | error _ => rfl
    | ok x =>
      obtain ⟨a, b, n, y⟩ := x
      cases hg : signStop b its <;> cases n <;> cases y <;> simp only [bind, Except.bind, hg] <;> rfl
  · intro it a
    unfold smItem
    cases parseSmodeItem it with
    | error _ => rfl
    | ok x =>
      obtain ⟨pm, sg⟩ := x
      obtain ⟨a, b, n, y⟩ := a
      cases pm with
      | none => cases sg with
        | none => rfl
        | some g => dsimp only [bind, Except.bind]; split <;> first | rfl | (simp_all [pure, Except.pure]; done)
      | some z =>
        obtain ⟨p, m⟩ := z
        dsimp only [bind, Except.bind]
        cases hp : p == 0 <;> cases sg with
        | none => simp [pure, Except.pure]
        | some g => simp only [if_true, if_false, Bool.false_eq_true, Bool.or_true, Bool.or_false]; split <;> first | rfl | (simp_all [pure, Except.pure]; done)

theorem sm_item (x : List (Option PortMode) × SignMod × Bool × Bool) (y : Array PortMode × SignMod × Bool × Bool) (it : String) (x' : List (Option PortMode) × SignMod × Bool × Bool)
    (h : SmOk x.1 x.2.2.1 y.1 ∧ x.2 = y.2) (hx : modeItem x it = .ok x') : ∃ y', smItem y it = .ok y' ∧ SmOk x'.1 x'.2.2.1 y'.1 ∧ x'.2 = y'.2 := by
  obtain ⟨md, sg0, n, an⟩ := x
  obtain ⟨a, sg0', n', an'⟩ := y
  obtain ⟨h, e⟩ := h
  cases e
  unfold modeItem at hx
  unfold smItem
  cases hp : parseSmodeItem it with
  | error _ => rw [hp] at hx; cases hx
  | ok z =>
    rw [hp] at hx
    obtain ⟨pm, sg⟩ := z
    have key : ∀ p m, pm = some (p, m) → SmOk (md.set p (some ⟨m, {}⟩)) (n || p == 0) (a.set! p { (a[p]!) with mode := m }) := by
      intro p m e
      subst e
      have hp3 := port_lt it p m sg hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      dsimp only at h1 h2 h3 h4 h5
      have g : ∀ q, (a.set! p { (a[p]!) with mode := m })[q]! = if q = p then { (a[p]!) with mode := m } else a[q]! := fun q => set_get a p q _ (by omega)
      refine ⟨by simp [h1], by simp [h2], ?_, ?_, fun q m' hq hm => ?_⟩
      · rw [g]; split
        · rename_i e; subst e; exact h3
        · exact h3
      · rw [g]; split
        · rename_i e; subst e; exact h4
        · exact h4
      · rw [getD_set _ _ _ _ (by omega)] at hm
        rw [g]
        by_cases e : q = p
        · rw [if_pos e] at hm ⊢
          cases hm
          subst e
          match q, hq with
          | 0, _ => simp
          | 1, _ => simp [h3]
          | 2, _ => simp [h4]
        · rw [if_neg e] at hm ⊢
          have := h5 q m' hq hm
          by_cases q0 : q = 0
          · rw [show (p == 0) = false by simp; omega, Bool.or_false]; exact this
          · rw [if_neg (fun k => q0 k.1)] at this ⊢; exact this
    cases pm with
    | none =>
      cases sg with
      | none => cases hx; exact ⟨_, rfl, h, rfl⟩
      | some g => cases hx; exact ⟨_, rfl, h, rfl⟩
    | some z =>
      obtain ⟨p, m⟩ := z
      cases sg with
      | none => cases hx; exact ⟨_, rfl, key p m rfl, rfl⟩
      | some g => cases hx; exact ⟨_, rfl, key p m rfl, rfl⟩

/-- Everything but the modes and precisions stays. -/
structure ModeOnly (d d' : D) (t t' : St) : Prop where
  st : t' = { t with sprec := t'.sprec, auPrec := t'.auPrec, vPrec := t'.vPrec, mode := t'.mode }
  ds : d' = { d with prec := d'.prec, vp := d'.vp, mode := d'.mode }
  len : d'.mode.length = 3

theorem mode_ok {e : Env} {T : Int} (c : Ctx) {d d' : D} {t : St} (i : Instr) (h : Rel e T d t) (hd : modeD d i = .ok d') :
    ∃ t', phaseMode c t i = .ok t' ∧ Rel e T d' t' ∧ ModeOnly d d' t t' := by
  have hl := h.ml
  cases i
  case setPrec ps =>
    cases hd
    refine ⟨_, rfl, ?_, ⟨rfl, rfl, hl⟩⟩
    exact { h with ps := rfl, prec := fun p hp => by cases hp; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩, vp := fun p hp => by cases hp; rfl }
  case setSmode its =>
    unfold modeD at hd
    unfold phaseMode
    dsimp only at hd ⊢
    rw [applySmode_eq]
    cases hf : its.foldlM modeItem (d.mode, {}, false, false) with
    | error _ => rw [hf] at hd; cases hd
    | ok x =>
      rw [hf] at hd
      obtain ⟨y, h1, h2, h3⟩ := fold_ok smItem modeItem (fun x y => SmOk x.1 x.2.2.1 y.1 ∧ x.2 = y.2) its (d.mode, {}, false, false) x (t.mode, {}, false, false)
        (fun it _ d t d' h k => sm_item d t it d' h k) ⟨⟨h.ms, hl, h.sg.1, h.sg.2, fun q m hq hm => by rw [if_neg (fun k => nomatch k.2)]; exact h.mode q m hq hm⟩, rfl⟩ hf
      rw [h1]
      obtain ⟨md, sg, n, an⟩ := x
      obtain ⟨a, sg', n', an'⟩ := y
      cases h3
      obtain ⟨k1, k2, k3, k4, k5⟩ := h2
      dsimp only [bind, Except.bind] at hd ⊢
      dsimp only at k1 k2 k3 k4 k5
      split at hd
      · cases hd
      · rename_i hc
        split at hd; · cases hd
        rename_i hg
        rw [if_neg hc, if_neg hg]
        cases hd
        refine ⟨_, rfl, ?_, ⟨rfl, rfl, ?_⟩⟩
        · cases n with
          | false => exact { h with ms := k1, ml := k2, sg := ⟨k3, k4⟩, mode := fun q m hq hm => by have := k5 q m hq hm; rw [if_neg (fun k => nomatch k.2)] at this; exact this }
          | true =>
            have g : ∀ q, (a.set! 0 { (a[0]!) with sign := sg })[q]! = if q = 0 then { (a[0]!) with sign := sg } else a[q]! := fun q => set_get a 0 q _ (by omega)
            refine { h with ms := by simp [k1], ml := by simp [k2], sg := ⟨by simp only [if_true]; rw [g, if_neg (by decide)]; exact k3, by simp only [if_true]; rw [g, if_neg (by decide)]; exact k4⟩, mode := fun q m hq hm => ?_ }
            simp only [if_true] at hm ⊢
            rw [getD_set _ _ _ _ (by omega)] at hm
            rw [g]
            by_cases q0 : q = 0
            · rw [if_pos q0] at hm ⊢
              cases hz : md[0]?.getD none with
              | none => rw [hz] at hm; cases hm
              | some m0 =>
                rw [hz] at hm; cases hm
                have := k5 0 m0 (by decide) hz
                rw [if_pos ⟨rfl, rfl⟩] at this
                show (⟨a[0]!.mode, sg⟩ : PortMode) = ⟨m0.mode, sg⟩
                rw [this]
            · rw [if_neg q0] at hm ⊢
              have := k5 q m hq hm
              rwa [if_neg (fun k => q0 k.1)] at this
        · cases n
          · exact k2
          · simp [k2]
  all_goals (cases hd; exact ⟨_, rfl, h, ⟨rfl, rfl, hl⟩⟩)

/-! ## `rd` -/

theorem vraWord_mod (s : St) (r j : Nat) : s.vraWord (r % 8) j = s.vraWord r j := by unfold St.vraWord; rw [Nat.mod_mod]

theorem Rel.half {e : Env} {T : Int} {d : D} {s : St} (h : Rel e T d s) (r q : Nat) (hq : q < 2) : VOk e T 16 (d.vra[2 * (r % 8) + q]?.getD (.bad ⟨0, 0⟩)) (fun j => s.vraWord r (16 * q + j)) := by
  intro x hx j hj
  have := h.vra (2 * (r % 8) + q) (by omega) x hx j hj
  rw [show (2 * (r % 8) + q) / 2 = r % 8 by omega, show (2 * (r % 8) + q) % 2 = q by omega] at this
  exact (vraWord_mod s r _).symm.trans this

theorem Rel.reg {e : Env} {T : Int} {d : D} {s : St} (h : Rel e T d s) (r : Nat) (x y : Tm) (hx : d.vra[2 * (r % 8)]?.getD (.bad ⟨0, 0⟩) = .ok x)
    (hy : d.vra[2 * (r % 8) + 1]?.getD (.bad ⟨0, 0⟩) = .ok y) (i : Nat) (hi : i < 32) : s.vraWord r i = if i < 16 then x.val e T i else y.val e T (i - 16) := by
  split
  · rename_i h1
    have := h.half r 0 (by decide) x hx i h1
    simpa using this
  · have := h.half r 1 (by decide) y hy (i - 16) (by omega)
    dsimp only at this
    rwa [show 16 * 1 + (i - 16) = i by omega] at this

theorem both_ok {a b : V} {f : Tm → Tm → V} {x : Tm} (h : a.both b f = .ok x) : ∃ y z, a = .ok y ∧ b = .ok z ∧ f y z = .ok x := by
  cases a <;> cases b <;> first | exact ⟨_, _, rfl, rfl, h⟩ | cases h

/-- What `rdV` says is what `readPort` gives. -/
theorem rdV_ok {e : Env} {T : Int} {d0 : D} {s0 mp : St} (h : Rel e T d0 s0) (q : Nat) (hq : q < 3) (m : PortMode) (p : Prec) (g : Rag) (hg : s0.rag[q]!.ptr = g.ptr)
    (h1 : mp.mode[q]! = m) (p1 : mp.sprec[q]! = p) (a1 : mp.auPrec = .single) (hm : okMode m.mode = true) (hf : isFft m.mode = true → q ≠ 1 ∧ m.sign = {} ∧ mp.fftOn = true) :
    ∃ v u, readPort s0 mp q s0.rag[q]!.ptr = .ok (v, u) ∧ VOk e T 64 (rdV d0 m q p (g.ptr / 64) (g.ptr % 64)) (fun i => v[i]!) := by
  rw [hg]
  obtain ⟨v, u, e1, e0⟩ := rd_val s0 mp q g.ptr hq m p h1 p1 a1 hm hf (g.ptr % 64) (fun i => if i < 32 then s0.vraWord (g.ptr / 64) i else s0.vraWord (g.ptr / 64 ||| 1) (i - 32))
    fun _ => ⟨rfl, fun i hi => by rw [if_pos hi], fun _ i hi => by rw [if_neg (by omega), show 32 + i - 32 = i by omega]⟩
  refine ⟨v, u, e1, fun x hx i hi => ?_⟩
  have fin : ∀ (off : Nat) (r0 r1 r2 r3 : Tm), (constMode m.mode = false → off = g.ptr % 64 ∧
      (∀ i, i < 32 → s0.vraWord (g.ptr / 64) i = join (r0.val e T) (r1.val e T) (r2.val e T) (r3.val e T) i) ∧
      (p = .single → ∀ i, i < 32 → s0.vraWord (g.ptr / 64 ||| 1) i = join (r0.val e T) (r1.val e T) (r2.val e T) (r3.val e T) (32 + i))) →
      v[i]! = (Tm.rd m.mode m.sign q p off r0 r1 r2 r3).val e T i := by
    intro off r0 r1 r2 r3 hc
    obtain ⟨v', u', e2, e3⟩ := rd_val s0 mp q g.ptr hq m p h1 p1 a1 hm hf off _ hc
    rw [e1] at e2
    cases e2
    exact e3 i
  have lo : ∀ (r : Nat) (x y z w : Tm), d0.vra[2 * (r % 8)]?.getD (.bad ⟨0, 0⟩) = .ok x → d0.vra[2 * (r % 8) + 1]?.getD (.bad ⟨0, 0⟩) = .ok y →
      ∀ i, i < 32 → s0.vraWord r i = join (x.val e T) (y.val e T) (z.val e T) (w.val e T) i := fun r x y z w hx hy i hi => by
    rw [h.reg r x y hx hy i hi]
    unfold join
    by_cases k : i < 16
    · rw [if_pos k, if_pos k]
    · rw [if_neg k, if_neg k, if_pos hi]
  have hi' : ∀ (r : Nat) (x y z w : Tm), d0.vra[2 * (r % 8)]?.getD (.bad ⟨0, 0⟩) = .ok z → d0.vra[2 * (r % 8) + 1]?.getD (.bad ⟨0, 0⟩) = .ok w →
      ∀ i, i < 32 → s0.vraWord r i = join (x.val e T) (y.val e T) (z.val e T) (w.val e T) (32 + i) := fun r x y z w hx hy i hi => by
    rw [h.reg r z w hx hy i hi]
    unfold join
    rw [if_neg (show ¬ 32 + i < 16 by omega), if_neg (show ¬ 32 + i < 32 by omega)]
    by_cases k : i < 16
    · rw [if_pos k, if_pos (show 32 + i < 48 by omega), show 32 + i - 32 = i by omega]
    · rw [if_neg k, if_neg (show ¬ 32 + i < 48 by omega), show 32 + i - 48 = i - 16 by omega]
  unfold rdV at hx
  dsimp only at hx
  split at hx
  · rename_i hk
    cases hx
    exact fin _ _ _ _ _ fun k => by rw [hk] at k; cases k
  · rename_i hcm
    have g64 : g.ptr % 64 < 64 := Nat.mod_lt _ (by decide)
    -- the lanes, by the words of the register
    have look : ∀ w : Nat → Word, (∀ i, i < 64 → rdVal m.mode m.sign q p (g.ptr % 64) (fun i => if i < 32 then s0.vraWord (g.ptr / 64) i else s0.vraWord (g.ptr / 64 ||| 1) (i - 32)) i =
        rdVal m.mode m.sign q p (g.ptr % 64) w i) → ∀ i, i < 64 → v[i]! = rdVal m.mode m.sign q p (g.ptr % 64) w i := fun w hw i hi => (e0 i).trans (hw i hi)
    have fftq : ∀ n, m.mode = .fft n → n ≤ 4 ∧ q ≠ 1 ∧ m.sign = {} := fun n k => by
      have := hf (by rw [k]; rfl)
      rw [k] at hm
      exact ⟨by simpa [okMode] using hm, this.1, this.2.1⟩
    split at hx
    · rename_i hn
      obtain ⟨y, z, hy, hz, hx⟩ := both_ok hx
      cases hz
      cases hx
      obtain ⟨n4, n1, n2⟩ := fftq 0 hn
      have hh := h.half (g.ptr / 64) (g.ptr % 64 / 32) (by omega) y hy
      split
      · rename_i hlt
        refine look _ (fun i hi => ?_) i hi
        rw [hn, n2]
        refine look_fft 0 q n4 hq n1 p _ g64 _ _ (fun j hj k => ?_) i hi
        have := k rfl
        rw [if_pos hj]
        unfold join
        rw [if_pos (by omega)]
        have := hh j (by omega)
        dsimp only at this
        rwa [show 16 * (g.ptr % 64 / 32) + j = j by omega] at this
      · rename_i hlt
        refine look _ (fun i hi => ?_) i hi
        rw [hn, n2]
        refine look_fft 0 q n4 hq n1 p _ g64 _ _ (fun j hj k => ?_) i hi
        have := k rfl
        rw [if_pos hj]
        unfold join
        rw [if_neg (by omega), if_pos hj]
        have := hh (j - 16) (by omega)
        dsimp only at this
        rwa [show 16 * (g.ptr % 64 / 32) + (j - 16) = j by omega] at this
    obtain ⟨y, z, hy, hz, hx⟩ := both_ok hx
    split at hx
    · obtain ⟨y', z', hy', hz', hx⟩ := both_ok hx
      cases hx
      exact fin _ _ _ _ _ fun _ => ⟨rfl, lo _ _ _ _ _ hy hz, fun _ => hi' _ _ _ _ _ hy' hz'⟩
    · rename_i hp
      cases hx
      by_cases hs : p = .single
      · refine look _ (fun i hi => ?_) i hi
        have eq : ∀ j, j < 32 → (fun i => if i < 32 then s0.vraWord (g.ptr / 64) i else s0.vraWord (g.ptr / 64 ||| 1) (i - 32)) j = join (y.val e T) (z.val e T) ((Tm.nil).val e T) ((Tm.nil).val e T) j :=
          fun j hj => (if_pos hj).trans (lo _ _ _ _ _ hy hz j hj)
        by_cases hff : isFft m.mode = true
        · obtain ⟨n, hn⟩ : ∃ n, m.mode = .fft n := by revert hff; cases m.mode <;> intro hff <;> first | (cases hff; done) | exact ⟨_, rfl⟩
          obtain ⟨n4, n1, n2⟩ := fftq n hn
          rw [hn, n2]
          exact look_fft n q n4 hq n1 p _ g64 _ _ (fun j hj _ => eq j hj) i hi
        · have hl : m.mode = .hlinecplx := Decidable.byContradiction fun k => hp ⟨hs, by simpa using hff, k⟩
          rw [hl, hs]
          exact look_hline m.sign q hq _ g64 _ _ eq i hi
      · exact fin _ _ _ _ _ fun _ => ⟨rfl, lo _ _ _ _ _ hy hz, fun k => absurd k hs⟩

theorem arr_set {α : Type} [Inhabited α] (z : Array α) (n w : Nat) (v : α) (hz : n < z.size) : (z.set! n v)[w]! = if w = n then v else z[w]! := set_get z n w v hz

theorem listD_set {α : Type} (l : List (List α)) (p q : Nat) (v : List α) (hv : l[p]?.getD [] ≠ [] ∨ p < l.length) (hp : p < l.length) : (l.set p v)[q]?.getD [] = if q = p then v else l[q]?.getD [] := by
  by_cases h : q = p
  · subst h; rw [if_pos rfl, List.getElem?_set_self hp]; rfl
  · rw [if_neg h, List.getElem?_set_ne (Ne.symm h)]

/-- What every phase leaves alone, from `s` to `t`. -/
structure Kept (d d' : D) (s t : St) : Prop where
  rag : t.rag = s.rag
  dmem : t.dmem = s.dmem
  vh : t.vHist = s.vHist
  dr : d'.rag = d.rag
  done : d'.done = d.done
  len : d'.snaps.length = d.snaps.length

theorem Kept.rfl {d : D} {s : St} : Kept d d s s := ⟨Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _⟩
theorem Kept.trans {a b c : D} {s t u : St} (h : Kept a b s t) (k : Kept b c t u) : Kept a c s u :=
  ⟨k.1.trans h.1, k.2.trans h.2, k.3.trans h.3, k.4.trans h.4, k.5.trans h.5, k.6.trans h.6⟩

theorem rd_ok {e : Env} {T : Int} (c : Ctx) {d0 dm d d' : D} {t : St} (i : Instr) (hi : okIns i = true) (h0 : Rel e T d0 c.s0) (hm : Rel e T dm c.sm) (h : Rel e T d t)
    (hcr : c.sm.creg = c.s0.creg) (hd : rdD d0 dm d i = .ok d') : ∃ t', phaseRd c t i = .ok t' ∧ Rel e T d' t' ∧ Kept d d' t t' := by
  have hl := h.sl
  cases i
  case rd q =>
    have hq : q < 3 := by simpa [okIns] using hi
    unfold rdD at hd
    dsimp only at hd
    split at hd
    · rename_i m p g e1 e2 e3
      split at hd; · cases hd
      rename_i ha
      split at hd; · cases hd
      rename_i hk
      split at hd; · cases hd
      rename_i hfft
      split at hd; · cases hd
      split at hd; · cases hd
      rename_i hlen
      cases hd
      have ha : p.2.2.2 = .single := by cases hz : p.2.2.2 <;> first | rfl | (rw [hz] at ha; exact absurd rfl ha)
      have hk : okMode m.mode = true := by simpa using hk
      obtain ⟨⟨s1, s2, s3⟩, s4⟩ := h0.prec p e2
      have hff : isFft m.mode = true → q ≠ 1 ∧ m.sign = {} ∧ ({ c.sm with sprec := c.s0.sprec, auPrec := c.s0.auPrec } : St).fftOn = true := fun k => by
        rw [k] at hfft
        cases hv : d0.fft with
        | none => rw [hv] at hfft; simp at hfft
        | some v =>
          rw [hv] at hfft
          have hfft : (q ≠ 1 ∧ m.sign = {}) ∧ v % 2 = 1 := by simpa using hfft
          refine ⟨hfft.1.1, hfft.1.2, ?_⟩
          have : c.sm.cregD 15 = v := by unfold St.cregD; rw [hcr]; exact h0.fft v hv
          show (c.sm.cregD 15 % 2 == 1) = true
          rw [this, hfft.2]; rfl
      have hs : c.s0.sprec[q]! = precAt p q := match q, hq with
        | 0, _ => s1 | 1, _ => s2 | 2, _ => s3
      obtain ⟨v, u, r1, r2⟩ := rdV_ok (mp := { c.sm with sprec := c.s0.sprec, auPrec := c.s0.auPrec }) h0 q hq m (precAt p q) g (by rw [(h0.rag q g (by omega) e3).1]) (hm.mode q m hq e1) hs (s4.trans ha) hk hff
      have hn : (q == 1 && c.sm.mode[1]!.mode == .nco) = false := by
        by_cases q1 : q = 1
        · subst q1; rw [hm.mode 1 m hq e1]; revert hk; cases m.mode <;> intro hk <;> first | rfl | exact absurd hk (by decide)
        · simp [q1]
      refine ⟨{ t with snaps := t.snaps.set! q ((⟨0, v, u, c.s0.vPrec⟩ :: t.snaps[q]!).take 4) }, ?_, ?_, ⟨rfl, rfl, rfl, rfl, rfl, by simp⟩⟩
      · have un : unalias { c.sm with sprec := c.s0.sprec, auPrec := c.s0.auPrec } q = { c.sm with sprec := c.s0.sprec, auPrec := c.s0.auPrec } := by
          unfold unalias
          dsimp only
          rw [hm.mode q m hq e1]
          by_cases k : isFft m.mode = true
          · have on := (hff k).2.2
            revert k; cases m.mode <;> intro k <;> first | (cases k; done) | (dsimp only; rw [if_pos on])
          · revert k; cases m.mode <;> intro k <;> first | rfl | exact absurd rfl k
        unfold phaseRd
        dsimp only
        rw [un, r1]
        dsimp only
        rw [hn]; rfl
      · refine { h with ss := by simp [h.ss], sl := by simp [hl], snaps := fun q' hq' => ?_ }
        dsimp only
        rw [listD_set _ _ _ _ (.inr (by omega)) (by omega), arr_set _ _ _ _ (by rw [h.ss]; exact hq)]
        by_cases e : q' = q
        · subst e
          rw [if_pos rfl, if_pos rfl]
          exact Pre.take (fun _ _ _ => trivial) 4 _ _ (by simp at hlen ⊢; omega) ⟨⟨rfl, r2⟩, h.snaps q' hq'⟩
        · rw [if_neg e, if_neg e]; exact h.snaps q' hq'
    · cases hd
    · cases hd
    · cases hd
  all_goals (cases hd; exact ⟨t, rfl, h, .rfl⟩)

/-! ## AU ops -/

theorem auOp_mad (s : St) (op : AuK) (pc : Nat) : ∃ o n, auOp s (match op with | .rmad => .rmad | .cmad => .cmad) pc = .ok (o, n) ∧ o.age = 0 ∧ (o.kind = if op = .rmad then .real else .cplx) ∧
    ∀ i, i < 64 → o.v[i]! = auVal op (fun j => (auSrc s.snaps[0]! s.vPrec).v[j]!) (fun j => (auSrc s.snaps[1]! s.vPrec).v[j]!) (fun j => (auSrc s.snaps[2]! s.vPrec).v[j]!) i := by
  cases op with
  | rmad => exact ⟨_, _, auOp_rmad s pc, rfl, rfl, fun i hi => arr_get 64 i hi _⟩
  | cmad =>
    unfold auOp auSrc
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', show ([:3] : Std.Legacy.Range).size = 3 from rfl,
      show List.range' 0 3 1 = [0, 1, 2] from rfl, List.forIn_cons, List.forIn_nil]
    cases h0 : newestSnap s.snaps[0]! <;> cases h1 : newestSnap s.snaps[1]! <;> cases h2 : newestSnap s.snaps[2]! <;>
      simp only [pure_bind] <;> split <;> refine ⟨_, _, rfl, rfl, rfl, fun i hi => ?_⟩ <;> refine (arr_get 64 i hi _).trans ?_ <;> simp [auVal]

/-- `clr.au`, `rmac` and `cmac`. -/
theorem auOp_clr (s : St) (pc : Nat) : ∃ o n, auOp s .clrAU pc = .ok (o, n) ∧ o.age = 0 ∧ o.kind = .clr ∧ ∀ i, i < 64 → o.v[i]! = zero := by
  unfold auOp
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', show ([:3] : Std.Legacy.Range).size = 3 from rfl,
    show List.range' 0 3 1 = [0, 1, 2] from rfl, List.forIn_cons, List.forIn_nil]
  have z : ∀ i, i < 64 → zeroLanes[i]! = zero := fun i hi => by simp [zeroLanes, nLanes, hi]; rfl
  cases h0 : newestSnap s.snaps[0]! <;> cases h1 : newestSnap s.snaps[1]! <;> cases h2 : newestSnap s.snaps[2]! <;>
    simp only [pure_bind] <;> split <;> exact ⟨_, _, rfl, rfl, rfl, z⟩

theorem auOp_mac (s : St) (op : AuK) (pc : Nat) (a : OpRes) (l : List OpRes) (ha : s.ops = a :: l) :
    ∃ o n, auAccOp s (match op with | .rmad => .rmac | .cmad => .cmac) pc = .ok (o, n) ∧ o.age = 0 ∧ (o.kind = if op = .rmad then .real else .cplx) ∧
      ∀ i, i < 64 → o.v[i]! = auVal op (fun j => (auSrc s.snaps[0]! s.vPrec).v[j]!) (fun j => (auSrc s.snaps[1]! s.vPrec).v[j]!) (fun j => a.v[j]!) i := by
  cases op <;> (
    unfold auAccOp auSrc auTap
    simp only [ha, List.head?_cons, Std.Legacy.Range.forIn_eq_forIn_range', show ([:3] : Std.Legacy.Range).size = 3 from rfl,
      show List.range' 0 3 1 = [0, 1, 2] from rfl, List.forIn_cons, List.forIn_nil]
    cases h0 : newestSnap s.snaps[0]! <;> cases h1 : newestSnap s.snaps[1]! <;> cases h2 : newestSnap s.snaps[2]! <;>
      simp only [show ([0, 1] : List Nat).contains 0 = true from rfl, show ([0, 1] : List Nat).contains 1 = true from rfl, show ([0, 1] : List Nat).contains 2 = false from rfl,
        if_true, List.map_cons, List.map_nil, pure_bind, Option.isNone_some, Bool.false_and, Bool.false_eq_true, if_false] <;> split <;> refine ⟨_, _, rfl, rfl, rfl, fun i hi => ?_⟩ <;> refine (arr_get 64 i hi _).trans ?_ <;> first | rfl | simp [auVal, Vspa.Arith.Lane.cmacLane] )

theorem src_ok {e : Env} {T : Int} {d : D} {s : St} (h : Rel e T d s) (pc q : Nat) (hq : q < 3) (vp : Prec) :
    VOk e T 64 (srcD pc (d.snaps[q]?.getD [])) (fun j => (auSrc s.snaps[q]! vp).v[j]!) := by
  intro x hx
  unfold srcD at hx
  obtain ⟨a, _⟩ := Pre.find (fun x : Nat × V => 2 ≤ x.1) (fun y : Snap => 2 ≤ y.age) (fun x y h => h.1.le) _ _ (h.snaps q hq)
  split at hx
  · rename_i z hz
    obtain ⟨y, h1, h2⟩ := a z hz
    have : newestSnap s.snaps[q]! = some y := h1
    unfold auSrc
    rw [this]
    exact h2.2 x hx
  · cases hx

theorem auV_ok {op : AuK} {a b c : V} {x : Tm} (h : auV op a b c = .ok x) : ∃ p q r, a = .ok p ∧ b = .ok q ∧ c = .ok r ∧ x = .au op p q r := by
  cases a <;> cases b <;> cases c <;> first | (cases h; done) | (cases h; exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩)

theorem auVal_congr (op : AuK) (x y z x' y' z' : Nat → Word) (h1 : ∀ i, i < 64 → x i = x' i) (h2 : ∀ i, i < 64 → y i = y' i) (h3 : ∀ i, i < 64 → z i = z' i) (i : Nat) (hi : i < 64) :
    auVal op x y z i = auVal op x' y' z' i := by
  unfold auVal
  cases op with
  | rmad => dsimp only; rw [h1 i hi, h2 i hi, h3 i hi]
  | cmad =>
    dsimp only
    split
    · rw [h1 i hi, h2 i hi, h3 i hi, h1 (i + 1) (by omega), h2 (i + 1) (by omega)]
    · rfl

theorem stepV_ok {e : Env} {sum : Option Tm} (H : SumOk e sum) {T : Int} (hT : 0 ≤ T) {v : V} {f : Nat → Word} (h : VOk e T 64 v f) : VOk e T 64 (stepV sum v) f := by
  unfold stepV
  split
  · rename_i t s
    split
    · rename_i k hk
      split
      · rename_i hc
        intro x hx i hi
        cases hx
        rw [h t rfl i hi, hc.2, Tm.val_sh]
        obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ T + k)
        rw [hn, (H s rfl).2 n]
        show _ = e accB (T + (k + 1)).toNat i
        rw [show (T + (k + 1)).toNat = n + 1 by omega]
      · exact h
    · exact h
  · exact h

theorem push_ok {e : Env} {T : Int} {d d' : D} {t : St} (h : Rel e T d t) {v : V} {re wh : Bool} (hd : auPush d v re wh = .ok d') (o : OpRes) (n : Array String) (h2 : o.age = 0)
    (hv : VOk e T 64 v (fun i => o.v[i]!)) (hr : re = true → o.kind = .real) (hw : wh = true → o.kind ≠ .cplx) (hc : wh = false → o.kind = .cplx) :
    Rel e T d' { t with ops := (o :: t.ops).take 8, notes := t.notes ++ n } ∧ Kept d d' t { t with ops := (o :: t.ops).take 8, notes := t.notes ++ n } := by
  unfold auPush at hd
  split at hd; · cases hd
  rename_i hlen
  cases hd
  refine ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  refine { h with ops := ?_, vra := h.vra }
  refine Pre.take (P := OldOk d.old) (fun k n hk a ha o ho => ?_) 8 _ _ (by simp at hlen ⊢; omega) ⟨⟨h2, hv, hr, hw, fun k => hc (by simpa using k)⟩, h.ops⟩
  cases n with
  | zero => rw [List.take_zero] at ho; cases ho
  | succ n => cases k with
    | nil => cases ho
    | cons y k => cases ho; exact hk a ha _ rfl

theorem au_ok {e : Env} {T : Int} {sum : Option Tm} (H : SumOk e sum) (hT : 0 ≤ T) {first : Bool} (hf : first = true → T = 0) (c : Ctx) {dm d d' : D} {t : St} (i : Instr) (hi : okIns i = true)
    (hm : Rel e T dm c.sm) (h : Rel e T d t) (hd : auD sum first c.pc dm d i = .ok d') : ∃ t', phaseAU c t i = .ok t' ∧ Rel e T d' t' ∧ Kept d d' t t' := by
  have mad : ∀ op re wh, auPush d (auV op (srcD c.pc (dm.snaps[0]?.getD [])) (srcD c.pc (dm.snaps[1]?.getD [])) (srcD c.pc (dm.snaps[2]?.getD []))) re wh = .ok d' →
      (re = true → op = .rmad) → (wh = true → op = .rmad) → (wh = false → op = .cmad) → ∃ t', phaseAU c t (match op with | .rmad => .rmad | .cmad => .cmad) = .ok t' ∧ Rel e T d' t' ∧ Kept d d' t t' := by
    intro op re wh hd h5 h6 h7
    obtain ⟨o, n, h1, h2, h3, h4⟩ := auOp_mad c.sm op c.pc
    refine ⟨{ t with ops := (o :: t.ops).take 8, notes := t.notes ++ n }, ?_, push_ok h hd o n h2 ?_ (fun k => by rw [h3, h5 k]; rfl) (fun k => by rw [h3, h6 k]; exact fun h => nomatch h) (fun k => by rw [h3, h7 k]; rfl)⟩
    · cases op <;> (unfold phaseAU; dsimp only at h1 ⊢; rw [h1]; rfl)
    · intro x hx i hi
      obtain ⟨p, q, r, e1, e2, e3, rfl⟩ := auV_ok hx
      dsimp only
      rw [h4 i hi]
      exact auVal_congr op _ _ _ _ _ _ (src_ok hm c.pc 0 (by decide) _ p e1) (src_ok hm c.pc 1 (by decide) _ q e2) (src_ok hm c.pc 2 (by decide) _ r e3) i hi
  have mac : ∀ op a l re wh, dm.ops = a :: l → auPush d (stepV sum (auV op (srcD c.pc (dm.snaps[0]?.getD [])) (srcD c.pc (dm.snaps[1]?.getD [])) a.v)) re wh = .ok d' →
      (re = true → op = .rmad) → (wh = true → op = .rmad) → (wh = false → op = .cmad) → ∃ t', phaseAU c t (match op with | .rmad => .rmac | .cmad => .cmac) = .ok t' ∧ Rel e T d' t' ∧ Kept d d' t t' := by
    intro op a l re wh ha hd h5 h6 h7
    have ho := hm.ops
    rw [ha] at ho
    cases hs : c.sm.ops with
    | nil => rw [hs] at ho; exact ho.elim
    | cons b k =>
      rw [hs] at ho
      obtain ⟨o, n, h1, h2, h3, h4⟩ := auOp_mac c.sm op c.pc b k hs
      refine ⟨{ t with ops := (o :: t.ops).take 8, notes := t.notes ++ n }, ?_, push_ok h hd o n h2 (stepV_ok H hT ?_) (fun k => by rw [h3, h5 k]; rfl) (fun k => by rw [h3, h6 k]; exact fun h => nomatch h) (fun k => by rw [h3, h7 k]; rfl)⟩
      · cases op <;> (unfold phaseAU; dsimp only at h1 ⊢; rw [h1]; rfl)
      · intro x hx i hi
        obtain ⟨p, q, r, e1, e2, e3, rfl⟩ := auV_ok hx
        dsimp only
        rw [h4 i hi]
        exact auVal_congr op _ _ _ _ _ _ (src_ok hm c.pc 0 (by decide) _ p e1) (src_ok hm c.pc 1 (by decide) _ q e2) (ho.1.2.1 r e3) i hi
  cases i
  case rmad => exact mad .rmad _ _ hd (fun _ => rfl) (fun _ => rfl) (fun h => nomatch h)
  case cmad => exact mad .cmad _ _ hd (fun h => nomatch h) (fun h => nomatch h) (fun _ => rfl)
  case rmac =>
    unfold auD at hd
    dsimp only at hd
    split at hd; · cases hd
    rename_i a l ha
    split at hd; · cases hd
    exact mac .rmad a l _ _ ha hd (fun _ => rfl) (fun _ => rfl) (fun h => nomatch h)
  case cmac =>
    unfold auD at hd
    dsimp only at hd
    split at hd; · cases hd
    rename_i a l ha
    exact mac .cmad a l _ _ ha hd (fun h => nomatch h) (fun h => nomatch h) (fun _ => rfl)
  case clrAU =>
    obtain ⟨o, n, h1, h2, h3, h4⟩ := auOp_clr c.sm c.pc
    refine ⟨{ t with ops := (o :: t.ops).take 8, notes := t.notes ++ n }, by unfold phaseAU; rw [h1]; rfl, push_ok h hd o n h2 ?_ (fun k => nomatch k) (fun _ => by rw [h3]; exact fun h => nomatch h) (fun k => nomatch k)⟩
    intro x hx i hi
    dsimp only
    rw [h4 i hi]
    split at hx
    · rename_i hc
      rw [Bool.and_eq_true] at hc
      cases hx
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hc.2
      rw [hf hc.1]
      exact ((H s hs).1 i).symm
    · cases hx; rfl
  all_goals first | (cases hi; done) | (cases hd; exact ⟨t, rfl, h, .rfl⟩)

end Vspa.Machine.Lines
