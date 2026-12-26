/-
A guarded run that may only read what was written (docs/TRANSLATION.md). `execU` is `execG` with one more part of the state, the
bytes that may be read: a store adds the bytes that it writes, and a call of a function begins without those of its stack arrays.

`execG` has `Settled` at a call of a function with stack arrays, which compares the callee's runs from all memories that the caller can't tell
apart. `execU` has nothing of that kind, one run is enough: where it has a result, `execG` has the same (`execU_execG`).
-/
import VspaModel.Backend.TranslationExecG
import VspaModel.Backend.TranslationStmts

namespace Vspa.Backend.Mir
open Vspa.Backend

/-- The bytes that a load or a store of width `w` at byte address `p` touches, as `loadValue` and `storeEffect` round it. -/
def bytesAt (w : Width) (p : Nat) : List Nat :=
  match w with
  | .bits8 => [p]
  | .bits16 => [2 * (p / 2), 2 * (p / 2) + 1]
  | .bits32 => [4 * (p / 4), 4 * (p / 4) + 1, 4 * (p / 4) + 2, 4 * (p / 4) + 3]

/-- A load reads only bytes in `R`. -/
def Rvalue.readOk (R : Nat → Bool) (e : Nat → Word) : Rvalue → Bool
  | .load w p => (bytesAt w (p.val e).toNat).all R
  | .elem b i => (bytesAt .bits32 (elemAddr (b.val e) (i.val e)).toNat).all R
  | .elemH _ b i => (bytesAt .bits16 (halfAddr (b.val e) (i.val e)).toNat).all R
  | _ => true

/-- `R` and the bytes of a store. -/
def withStore (R : Nat → Bool) (w : Width) (p : Nat) (b : Nat) : Bool := R b || (bytesAt w p).contains b

/-- `R` and the bytes of the half-words that a routine outside Rattle writes. -/
def withWrites (R : Nat → Bool) (ws : List (Nat × Half)) (b : Nat) : Bool := R b || ws.any fun w => Nat.beq w.1 (b / 2)

/-- What a callee may read at its start: what its caller may, without the callee's stack arrays `A`. -/
def without (G R A : Nat → Bool) (b : Nat) : Bool := G (b / 2) && R b && !A (b / 2)

/-- What the caller may read afterwards: nothing of the callee's frame. -/
def inGuard (G R : Nat → Bool) (b : Nat) : Bool := G (b / 2) && R b

open Classical in
/-- `execG`, with the bytes `R` that may be read. A call of a routine outside Rattle also asks that its meaning reads no more than `reads`
says (`SemReads`, proved for the kernels). -/
noncomputable def execU : (Nat → Bool) → (Nat → Bool) → Program → Nat → Nat → List Stmt → (Nat → Word) → (Nat → Half) →
    Option (Res × (Nat → Word) × (Nat → Half) × (Nat → Bool))
  | _, _, _, 0, _, _, _, _ => none
  | _, R, _, _ + 1, _, [], e, m => some (.done, e, m, R)
  | G, R, prog, f + 1, top, s :: rest, e, m =>
    match s with
    | .assign l rv => match (if rv.readOk R e then rv.evalG G e m top else none) with
      | some v => execU G R prog f top rest (setL e l v) m
      | none => none
    | .store w p v =>
      if storeOk G w (p.val e) then
        execU G (withStore R w (p.val e).toNat) prog f top rest e (storeEffect m w (p.val e) (v.val e))
      else none
    | .call l (.fn name) args => match prog.find? (·.name == name) with
      | none => none
      | some fn =>
        let e0 : Nat → Word := fun i => if h : i < args.length then args[i].val e else 0#32
        let A := fn.arrAt (calleeTop top fn.locals (args.length - 6))
        match execU (plus G A) (without G R A) prog f (calleeTop top fn.locals (args.length - 6)) fn.body e0 m with
        | some (.ret v, _, m', R') => execU G (inGuard G R') prog f top rest (setL e l v) m'
        | some (.abort, _, m', R') => some (.abort, e, m', inGuard G R')
        | _ => none
    | .call l (.foreign g) args =>
      if (g.sem (args.map (·.val e)) m).2.all (fun w => G w.1) = true ∧ g.pre (args.map (·.val e)) m ∧
          (∀ h, g.reads (args.map (·.val e)) h → G h = true ∧ R (2 * h) = true ∧ R (2 * h + 1) = true) ∧ g.SemReads then
        execU G (withWrites R (g.sem (args.map (·.val e)) m).2) prog f top rest (g.put e l (g.sem (args.map (·.val e)) m).1)
          (applyWrites m (g.sem (args.map (·.val e)) m).2)
      else none
    | .cond o a b => match execU G R prog f top (if o.val e ≠ 0#32 then a else b) e m with
      | some (.done, e', m', R') => execU G R' prog f top rest e' m'
      | r => r
    | .block b => match execU G R prog f top b e m with
      | some (.done, e', m', R') | some (.exit 0, e', m', R') => execU G R' prog f top rest e' m'
      | some (.exit (d + 1), e', m', R') => some (.exit d, e', m', R')
      | r => r
    | .loop b => match execU G R prog f top b e m with
      | some (.done, e', m', R') | some (.exit 0, e', m', R') => execU G R' prog f top (.loop b :: rest) e' m'
      | some (.exit (d + 1), e', m', R') => some (.exit d, e', m', R')
      | r => r
    | .exit d => some (.exit d, e, m, R)
    | .ret o => some (.ret (o.val e), e, m, R)
    | .abort => some (.abort, e, m, R)

/-! ## Memories that are equal on some bytes -/

/-- The two memories hold the same byte at `b`. -/
def SameAt (m0 m : Nat → Half) (b : Nat) : Prop := byteView m0 b = byteView m b

theorem half_same {m0 m : Nat → Half} {h : Nat} (h0 : SameAt m0 m (2 * h)) (h1 : SameAt m0 m (2 * h + 1)) : m0 h = m h := by
  have a := half_bytes m0 (2 * h) (by omega)
  have b := half_bytes m (2 * h) (by omega)
  rw [show 2 * h / 2 = h by omega] at a b
  rw [a, b, h0, h1]

theorem same_half {m0 m : Nat → Half} {b : Nat} (h : m0 (b / 2) = m (b / 2)) : SameAt m0 m b := by
  unfold SameAt byteView; rw [h]

theorem load_same {m0 m : Nat → Half} {w : Width} {p : Word} (h : ∀ b ∈ bytesAt w p.toNat, SameAt m0 m b) :
    loadValue m0 w p = loadValue m w p := by
  cases w with
  | bits8 => exact congrArg (BitVec.setWidth 32) (h _ (.head _))
  | bits16 => exact congrArg (BitVec.setWidth 32) (half_same (h _ (.head _)) (h _ (.tail _ (.head _))))
  | bits32 =>
    have a : m0 (2 * (p.toNat / 4)) = m (2 * (p.toNat / 4)) :=
      half_same (by have := h _ (.head _); rwa [show 4 * (p.toNat / 4) = 2 * (2 * (p.toNat / 4)) by omega] at this)
        (by have := h _ (.tail _ (.head _)); rwa [show 4 * (p.toNat / 4) + 1 = 2 * (2 * (p.toNat / 4)) + 1 by omega] at this)
    have b : m0 (2 * (p.toNat / 4) + 1) = m (2 * (p.toNat / 4) + 1) :=
      half_same (by have := h _ (.tail _ (.tail _ (.head _))); rwa [show 4 * (p.toNat / 4) + 2 = 2 * (2 * (p.toNat / 4) + 1) by omega] at this)
        (by have := h _ (.tail _ (.tail _ (.tail _ (.head _)))); rwa [show 4 * (p.toNat / 4) + 3 = 2 * (2 * (p.toNat / 4) + 1) + 1 by omega] at this)
    show m0 (p.toNat / 2 - p.toNat / 2 % 2 + 1) ++ m0 (p.toNat / 2 - p.toNat / 2 % 2) =
      m (p.toNat / 2 - p.toNat / 2 % 2 + 1) ++ m (p.toNat / 2 - p.toNat / 2 % 2)
    rw [show p.toNat / 2 - p.toNat / 2 % 2 = 2 * (p.toNat / 4) by omega, a, b]

theorem byte_ext {a b : BitVec 8} (h : ∀ i, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 → a.getLsbD i = b.getLsbD i) : a = b :=
  BitVec.eq_of_getLsbD_eq fun i hi => h i (by omega)

theorem setByte_same (h0 h : Half) (k : Nat) (hk : k < 2) (x : Word) :
    (setByte h0 k x).extractLsb' (8 * k) 8 = (setByte h k x).extractLsb' (8 * k) 8 := by
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl <;> refine byte_ext fun i hi => ?_ <;>
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [setByte]

theorem setByte_other (h : Half) (k j : Nat) (hk : k < 2) (hj : j < 2) (hne : j ≠ k) (x : Word) :
    (setByte h k x).extractLsb' (8 * j) 8 = h.extractLsb' (8 * j) 8 := by
  have : (k = 0 ∧ j = 1) ∨ (k = 1 ∧ j = 0) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine byte_ext fun i hi => ?_ <;>
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [setByte]

theorem store_same {m0 m : Nat → Half} {w : Width} {p x : Word} {b : Nat} (h : b ∈ bytesAt w p.toNat ∨ SameAt m0 m b) :
    SameAt (storeEffect m0 w p x) (storeEffect m w p x) b := by
  cases w with
  | bits8 =>
    unfold SameAt byteView
    show (updMem m0 (p.toNat / 2) _ (b / 2)).extractLsb' _ 8 = (updMem m (p.toNat / 2) _ (b / 2)).extractLsb' _ 8
    unfold updMem
    by_cases c : b / 2 = p.toNat / 2
    · rw [if_pos c, if_pos c]
      by_cases d : b % 2 = p.toNat % 2
      · rw [d]; exact setByte_same _ _ _ (by omega) _
      · rw [setByte_other _ _ _ (by omega) (by omega) d, setByte_other _ _ _ (by omega) (by omega) d, ← c]
        exact h.resolve_left fun hb => d (by rw [List.mem_singleton.mp hb])
    · rw [if_neg c, if_neg c]
      exact h.resolve_left fun hb => c (by rw [List.mem_singleton.mp hb])
  | bits16 =>
    unfold SameAt byteView
    show (updMem m0 (p.toNat / 2) _ (b / 2)).extractLsb' _ 8 = (updMem m (p.toNat / 2) _ (b / 2)).extractLsb' _ 8
    unfold updMem
    by_cases c : b / 2 = p.toNat / 2
    · rw [if_pos c, if_pos c]
    · rw [if_neg c, if_neg c]
      refine h.resolve_left fun hb => c ?_
      simp only [bytesAt, List.mem_cons, List.not_mem_nil, or_false] at hb
      omega
  | bits32 =>
    unfold SameAt byteView
    show (updMem (updMem m0 _ _) _ _ (b / 2)).extractLsb' _ 8 = (updMem (updMem m _ _) _ _ (b / 2)).extractLsb' _ 8
    unfold updMem
    by_cases c : b / 2 = p.toNat / 2 - p.toNat / 2 % 2 + 1
    · rw [if_pos c, if_pos c]
    · rw [if_neg c, if_neg c]
      by_cases d : b / 2 = p.toNat / 2 - p.toNat / 2 % 2
      · rw [if_pos d, if_pos d]
      · rw [if_neg d, if_neg d]
        refine h.resolve_left fun hb => ?_
        simp only [bytesAt, List.mem_cons, List.not_mem_nil, or_false] at hb
        omega

theorem applyWrites_same (ws : List (Nat × Half)) (h : Nat) : ∀ m0 m : Nat → Half, (m0 h = m h ∨ ∃ w ∈ ws, w.1 = h) →
    applyWrites m0 ws h = applyWrites m ws h := by
  induction ws with
  | nil => intro m0 m hh; exact hh.elim id fun ⟨_, hw, _⟩ => absurd hw List.not_mem_nil
  | cons w ws ih =>
    intro m0 m hh
    refine ih (updMem m0 w.1 w.2) (updMem m w.1 w.2) ?_
    unfold updMem
    by_cases c : h = w.1
    · left; rw [if_pos c, if_pos c]
    · rw [if_neg c, if_neg c]
      refine hh.imp id fun ⟨w', hw, he⟩ => ⟨w', (List.mem_cons.mp hw).resolve_left fun c' => c (by rw [← he, c']), he⟩

theorem writes_same {m0 m : Nat → Half} {ws : List (Nat × Half)} {b : Nat} (h : ws.any (fun w => Nat.beq w.1 (b / 2)) = true ∨ SameAt m0 m b) :
    SameAt (applyWrites m0 ws) (applyWrites m ws) b := by
  by_cases c : ∃ w ∈ ws, w.1 = b / 2
  · exact same_half (applyWrites_same ws _ m0 m (.inr c))
  · have hn : ∀ w ∈ ws, w.1 ≠ b / 2 := fun w hw he => c ⟨w, hw, he⟩
    have hs : SameAt m0 m b := h.resolve_left fun ha => by
      obtain ⟨w, hw, he⟩ := List.any_eq_true.mp ha
      exact hn w hw (Nat.eq_of_beq_eq_true he)
    unfold SameAt byteView
    rw [applyWrites_other m0 ws _ hn, applyWrites_other m ws _ hn]
    exact hs

/-! ## What may not be read does not matter -/

/-- A run from `m0` that ends as the one from `m` did, but for the memory: equal where the end may be read, and where the start was equal. -/
def Follows (run : Option (Res × (Nat → Word) × (Nat → Half) × (Nat → Bool))) (m0 m : Nat → Half)
    (x : Res × (Nat → Word) × (Nat → Half) × (Nat → Bool)) : Prop :=
  ∃ m1, run = some (x.1, x.2.1, m1, x.2.2.2) ∧ ∀ b, x.2.2.2 b = true ∨ SameAt m0 m b → SameAt m1 x.2.2.1 b

/-- A run that goes on where another ended. -/
theorem Follows.after {run : Option (Res × (Nat → Word) × (Nat → Half) × (Nat → Bool))} {m0 m m0' m' : Nat → Half}
    {x : Res × (Nat → Word) × (Nat → Half) × (Nat → Bool)} (hs : ∀ b, SameAt m0 m b → SameAt m0' m' b)
    (h : Follows run m0' m' x) : Follows run m0 m x := by
  obtain ⟨m1, h1, h2⟩ := h
  exact ⟨m1, h1, fun b hb => h2 b (hb.imp id (hs b))⟩

/-- **A run reads nothing outside `R`**: from every memory that holds the same bytes there it ends in the same way. -/
theorem execU_same {P : Program} : ∀ f (G R : Nat → Bool) top ss e m x, execU G R P f top ss e m = some x →
    ∀ m0, (∀ b, R b = true → SameAt m0 m b) → Follows (execU G R P f top ss e m0) m0 m x := by
  intro f
  induction f with
  | zero => intro G R top ss e m x h; simp [execU] at h
  | succ f ih =>
  intro G R top ss e m x h m0 hR
  have stop : ∀ r, some (r, e, m, R) = some x → Follows (some (r, e, m0, R)) m0 m x := fun r h => by
    obtain rfl := Option.some.inj h
    exact ⟨m0, rfl, fun b hb => hb.elim (hR b) id⟩
  cases ss with
  | nil => simp only [execU] at h ⊢; exact stop _ h
  | cons s rest =>
  cases s with
  | assign l rv =>
    simp only [execU] at h ⊢
    by_cases hr : rv.readOk R e = true
    · rw [if_pos hr] at h ⊢
      have hv : rv.evalG G e m0 top = rv.evalG G e m top := by
        cases rv with
        | load w p =>
          have hl : loadValue m0 w (p.val e) = loadValue m w (p.val e) :=
            load_same fun b hb => hR b (List.all_eq_true.mp hr b hb)
          cases w <;> simp only [Rvalue.evalG, Rvalue.eval, hl]
        | elem b i =>
          have hl : loadValue m0 .bits32 (elemAddr (b.val e) (i.val e)) = loadValue m .bits32 (elemAddr (b.val e) (i.val e)) :=
            load_same fun x hx => hR x (List.all_eq_true.mp hr x hx)
          simp only [Rvalue.evalG, Rvalue.eval, hl]
        | elemH x b i =>
          have hl : loadValue m0 .bits16 (halfAddr (b.val e) (i.val e)) = loadValue m .bits16 (halfAddr (b.val e) (i.val e)) :=
            load_same fun x hx => hR x (List.all_eq_true.mp hr x hx)
          simp only [Rvalue.evalG, Rvalue.eval, hl]
        | _ => rfl
      rw [hv]
      cases hc : rv.evalG G e m top with
      | none => rw [hc] at h; simp at h
      | some v => rw [hc] at h; exact ih _ _ _ _ _ _ _ h _ hR
    · rw [if_neg hr] at h; simp at h
  | store w p v =>
    simp only [execU] at h ⊢
    split at h
    · next hs =>
      rw [if_pos hs]
      refine (ih _ _ _ _ _ _ _ h _ fun b hb => store_same ?_).after fun b hb => store_same (.inr hb)
      simp only [withStore, Bool.or_eq_true, List.contains_iff_mem] at hb
      exact hb.symm.imp id (hR b)
    · simp at h
  | call l g args =>
    cases g with
    | fn name =>
      simp only [execU] at h ⊢
      cases hf : P.find? (·.name == name) with
      | none => rw [hf] at h; simp at h
      | some fn =>
      rw [hf] at h; simp only at h ⊢
      generalize fn.arrAt (calleeTop top fn.locals (args.length - 6)) = A at h ⊢
      cases hc : execU (plus G A) (without G R A) P f (calleeTop top fn.locals (args.length - 6)) fn.body
          (fun i => if h : i < args.length then args[i].val e else 0#32) m with
      | none => rw [hc] at h; simp at h
      | some y =>
      obtain ⟨m1, h1, h2⟩ := ih _ _ _ _ _ _ _ hc m0 fun b hb => hR b (by
        simp only [without, Bool.and_eq_true] at hb; exact hb.1.2)
      rw [hc] at h; rw [h1]
      obtain ⟨r1, e1, m2, R1⟩ := y
      have hin : ∀ b, inGuard G R1 b = true → SameAt m1 m2 b := fun b hb => h2 b (.inl (by
        simp only [inGuard, Bool.and_eq_true] at hb; exact hb.2))
      cases r1 with
      | ret v => exact (ih _ _ _ _ _ _ _ h _ hin).after fun b hb => h2 b (.inr hb)
      | abort =>
        obtain rfl := Option.some.inj h
        exact ⟨m1, rfl, fun b hb => hb.elim (hin b) fun hb => h2 b (.inr hb)⟩
      | _ => simp at h
    | foreign g =>
      simp only [execU] at h ⊢
      split at h
      · next hs =>
        obtain ⟨hw, hp, hr, hsem⟩ := hs
        have hp0 : g.pre (args.map (·.val e)) m0 :=
          hsem.pre _ _ _ (fun a ha => (half_same (hR _ (hr a ha).2.1) (hR _ (hr a ha).2.2)).symm) hp
        have e1 : g.sem (args.map (·.val e)) m0 = g.sem (args.map (·.val e)) m :=
          hsem.sem _ _ _ hp0 fun a ha => half_same (hR _ (hr a ha).2.1) (hR _ (hr a ha).2.2)
        rw [e1, if_pos ⟨hw, hp0, hr, hsem⟩]
        refine (ih _ _ _ _ _ _ _ h _ fun b hb => writes_same ?_).after fun b hb => writes_same (.inr hb)
        simp only [withWrites, Bool.or_eq_true] at hb
        exact hb.symm.imp id (hR b)
      · simp at h
  | cond o a b =>
    simp only [execU] at h ⊢
    cases hc : execU G R P f top (if o.val e ≠ 0#32 then a else b) e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    obtain ⟨m1, h1, h2⟩ := ih _ _ _ _ _ _ _ hc m0 hR
    rw [hc] at h; rw [h1]
    obtain ⟨r1, e1, m2, R1⟩ := y
    cases r1 with
    | done => exact (ih _ _ _ _ _ _ _ h _ fun b hb => h2 b (.inl hb)).after fun b hb => h2 b (.inr hb)
    | _ => obtain rfl := Option.some.inj h; exact ⟨m1, rfl, h2⟩
  | block b =>
    simp only [execU] at h ⊢
    cases hc : execU G R P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    obtain ⟨m1, h1, h2⟩ := ih _ _ _ _ _ _ _ hc m0 hR
    rw [hc] at h; rw [h1]
    obtain ⟨r1, e1, m2, R1⟩ := y
    cases r1 with
    | done => exact (ih _ _ _ _ _ _ _ h _ fun b hb => h2 b (.inl hb)).after fun b hb => h2 b (.inr hb)
    | exit d => cases d with
      | zero => exact (ih _ _ _ _ _ _ _ h _ fun b hb => h2 b (.inl hb)).after fun b hb => h2 b (.inr hb)
      | succ d => obtain rfl := Option.some.inj h; exact ⟨m1, rfl, h2⟩
    | _ => obtain rfl := Option.some.inj h; exact ⟨m1, rfl, h2⟩
  | loop b =>
    simp only [execU] at h ⊢
    cases hc : execU G R P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    obtain ⟨m1, h1, h2⟩ := ih _ _ _ _ _ _ _ hc m0 hR
    rw [hc] at h; rw [h1]
    obtain ⟨r1, e1, m2, R1⟩ := y
    cases r1 with
    | done => exact (ih _ _ _ _ _ _ _ h _ fun b hb => h2 b (.inl hb)).after fun b hb => h2 b (.inr hb)
    | exit d => cases d with
      | zero => exact (ih _ _ _ _ _ _ _ h _ fun b hb => h2 b (.inl hb)).after fun b hb => h2 b (.inr hb)
      | succ d => obtain rfl := Option.some.inj h; exact ⟨m1, rfl, h2⟩
    | _ => obtain rfl := Option.some.inj h; exact ⟨m1, rfl, h2⟩
  | exit d => simp only [execU] at h ⊢; exact stop _ h
  | ret o => simp only [execU] at h ⊢; exact stop _ h
  | abort => simp only [execU] at h ⊢; exact stop _ h

/-- **Where `execU` has a result, `execG` has the same**, and with it every call its `Settled`. -/
theorem execU_execG {P : Program} : ∀ f (G R : Nat → Bool) top ss e m r e' m' R',
    execU G R P f top ss e m = some (r, e', m', R') → execG G P f top ss e m = some (r, e', m') := by
  intro f
  induction f with
  | zero => intro G R top ss e m r e' m' R' h; simp [execU] at h
  | succ f ih =>
  intro G R top ss e m r e' m' R' h
  have stop : ∀ r1, some (r1, e, m, R) = some (r, e', m', R') → some (r1, e, m) = some (r, e', m') := fun r1 h => by cases h; rfl
  cases ss with
  | nil => simp only [execU, execG] at h ⊢; exact stop _ h
  | cons s rest =>
  cases s with
  | assign l rv =>
    simp only [execU, execG] at h ⊢
    by_cases hr : rv.readOk R e = true
    · rw [if_pos hr] at h
      cases hc : rv.evalG G e m top with
      | none => rw [hc] at h; simp at h
      | some v => rw [hc] at h; exact ih _ _ _ _ _ _ _ _ _ _ h
    · rw [if_neg hr] at h; simp at h
  | store w p v =>
    simp only [execU, execG] at h ⊢
    split at h
    · next hs => rw [if_pos hs]; exact ih _ _ _ _ _ _ _ _ _ _ h
    · simp at h
  | call l g args =>
    cases g with
    | fn name =>
      simp only [execU, execG] at h ⊢
      cases hf : P.find? (·.name == name) with
      | none => rw [hf] at h; simp at h
      | some fn =>
      rw [hf] at h; simp only at h ⊢
      generalize fn.arrAt (calleeTop top fn.locals (args.length - 6)) = A at h ⊢
      cases hc : execU (plus G A) (without G R A) P f (calleeTop top fn.locals (args.length - 6)) fn.body
          (fun i => if h : i < args.length then args[i].val e else 0#32) m with
      | none => rw [hc] at h; simp at h
      | some y =>
      have hcall : called (Stmt.takesAddrL fn.body) G (execG (plus G A) P f (calleeTop top fn.locals (args.length - 6)) fn.body
          (fun i => if h : i < args.length then args[i].val e else 0#32)) m = some (y.1, y.2.1, y.2.2.1) :=
        called_some.mpr ⟨ih _ _ _ _ _ _ _ _ _ _ hc, fun _ m0 hm => by
          obtain ⟨m1, h1, h2⟩ := execU_same _ _ _ _ _ _ _ _ hc m0 fun b hb => same_half (hm _ (.inl (by
            simp only [without, Bool.and_eq_true] at hb; exact hb.1.1)))
          exact ⟨_, m1, ih _ _ _ _ _ _ _ _ _ _ h1, fun a ha =>
            half_same (h2 _ (.inr (same_half (by rwa [show 2 * a / 2 = a by omega]))))
              (h2 _ (.inr (same_half (by rwa [show (2 * a + 1) / 2 = a by omega]))))⟩⟩
      rw [hc] at h; rw [hcall]
      obtain ⟨r1, e1, m2, R1⟩ := y
      cases r1 with
      | ret v => exact ih _ _ _ _ _ _ _ _ _ _ h
      | abort => cases h; rfl
      | _ => simp at h
    | foreign g =>
      simp only [execU, execG] at h ⊢
      split at h
      · next hs =>
        rw [if_pos ⟨hs.1, hs.2.1, fun a ha => (hs.2.2.1 a ha).1⟩]
        exact ih _ _ _ _ _ _ _ _ _ _ h
      · simp at h
  | cond o a b =>
    simp only [execU, execG] at h ⊢
    cases hc : execU G R P f top (if o.val e ≠ 0#32 then a else b) e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    obtain ⟨r1, e1, m2, R1⟩ := y
    rw [hc] at h; rw [ih _ _ _ _ _ _ _ _ _ _ hc]
    cases r1 with
    | done => exact ih _ _ _ _ _ _ _ _ _ _ h
    | _ => cases h; rfl
  | block b =>
    simp only [execU, execG] at h ⊢
    cases hc : execU G R P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    obtain ⟨r1, e1, m2, R1⟩ := y
    rw [hc] at h; rw [ih _ _ _ _ _ _ _ _ _ _ hc]
    cases r1 with
    | done => exact ih _ _ _ _ _ _ _ _ _ _ h
    | exit d => cases d with
      | zero => exact ih _ _ _ _ _ _ _ _ _ _ h
      | succ d => cases h; rfl
    | _ => cases h; rfl
  | loop b =>
    simp only [execU, execG] at h ⊢
    cases hc : execU G R P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    obtain ⟨r1, e1, m2, R1⟩ := y
    rw [hc] at h; rw [ih _ _ _ _ _ _ _ _ _ _ hc]
    cases r1 with
    | done => exact ih _ _ _ _ _ _ _ _ _ _ h
    | exit d => cases d with
      | zero => exact ih _ _ _ _ _ _ _ _ _ _ h
      | succ d => cases h; rfl
    | _ => cases h; rfl
  | exit d => simp only [execU, execG] at h ⊢; exact stop _ h
  | ret o => simp only [execU, execG] at h ⊢; exact stop _ h
  | abort => simp only [execU, execG] at h ⊢; exact stop _ h

end Vspa.Backend.Mir
