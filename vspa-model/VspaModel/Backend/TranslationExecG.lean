/-
The guarded interpreter of the translation proof (docs/TRANSLATION.md).

`execG G` is `Mir.exec` with a guard `G` on half-word addresses: a load or a store that
touches a half outside `G`, or a kernel call that reads or writes one or whose precondition `pre`
fails, has no result. `G` is where the
machine's memory and `Mir.exec`'s agree: the program's buffers and stack arrays, without the slots
the machine keeps scalar locals in. Where `execG` has a result, `Mir.exec` has the same
(`execG_exec`). `Runs` puts runs together without fuel arithmetic.
-/
import VspaModel.Backend.ArrWords

namespace Vspa.Backend.Mir

open Vspa.Backend

/-- Both halves of the word at half-word `h` (rounded down to even) are in `G`. -/
def wordOk (G : Nat → Bool) (h : Nat) : Bool := G (h - h % 2) && G (h - h % 2 + 1)

/-- A store of width `w` at byte address `p` touches only halves in `G`. -/
def storeOk (G : Nat → Bool) (w : Width) (p : Word) : Bool :=
  match w with
  | .bits32 => wordOk G (p.toNat / 2)
  | _ => G (p.toNat / 2)

/-- `Rvalue.eval` where a load reads halves in `G` (`none` otherwise). -/
def Rvalue.evalG (G : Nat → Bool) (e : Nat → Word) (m : Nat → Half) (top : Nat) (rv : Rvalue) :
    Option Word :=
  match rv with
  | .load .bits32 p => if wordOk G ((p.val e).toNat / 2) then rv.eval e m top else none
  | .load _ p => if G ((p.val e).toNat / 2) then rv.eval e m top else none
  | .elem b i => if wordOk G ((elemAddr (b.val e) (i.val e)).toNat / 2) then rv.eval e m top else none
  | .elemH _ b i => if G ((halfAddr (b.val e) (i.val e)).toNat / 2) then rv.eval e m top else none
  | _ => rv.eval e m top

theorem Rvalue.evalG_eval {G : Nat → Bool} {e : Nat → Word} {m : Nat → Half} {top : Nat}
    {rv : Rvalue} {v : Word} (h : rv.evalG G e m top = some v) : rv.eval e m top = some v := by
  unfold Rvalue.evalG at h
  split at h
  · split at h
    · exact h
    · simp at h
  · split at h
    · exact h
    · simp at h
  · split at h
    · exact h
    · simp at h
  · split at h
    · exact h
    · simp at h
  · exact h

/-- The guard `G` with the half-words of `A`. -/
def plus (G A : Nat → Bool) (h : Nat) : Bool := G h || A h

theorem plus_plain {G A : Nat → Bool} (hA : A = fun _ => false) : plus G A = G := by
  funext h; simp [plus, hA]

/-- What a call needs beyond the run from `m` that ends as `x`: the content of the memory outside the caller's guard `G`, the callee's
stack arrays among it, does not matter. From every such memory the callee ends in the same way, and what began equal ends equal. -/
def Settled (G : Nat → Bool) (run : (Nat → Half) → Option (Res × (Nat → Word) × (Nat → Half))) (m : Nat → Half)
    (x : Res × (Nat → Word) × (Nat → Half)) : Prop :=
  ∀ m0 : Nat → Half, (∀ h, G h = true ∨ 2 ^ 31 ≤ h → m0 h = m h) →
    ∃ e1 m1, run m0 = some (x.1, e1, m1) ∧ ∀ h, m0 h = m h → m1 h = x.2.2 h

open Classical in
/-- The body of a called function: as `run` says; with stack arrays (`arr`) only where the run is `Settled`. -/
noncomputable def called (arr : Bool) (G : Nat → Bool) (run : (Nat → Half) → Option (Res × (Nat → Word) × (Nat → Half)))
    (m : Nat → Half) : Option (Res × (Nat → Word) × (Nat → Half)) :=
  match run m with
  | none => none
  | some x => if arr = true → Settled G run m x then some x else none

theorem called_some {arr : Bool} {G : Nat → Bool} {run : (Nat → Half) → Option (Res × (Nat → Word) × (Nat → Half))} {m : Nat → Half}
    {x : Res × (Nat → Word) × (Nat → Half)} :
    called arr G run m = some x ↔ run m = some x ∧ (arr = true → Settled G run m x) := by
  unfold called
  cases run m with
  | none => simp
  | some y =>
    dsimp only
    split
    · next h => exact ⟨fun hx => by obtain rfl := Option.some.inj hx; exact ⟨rfl, h⟩, fun hx => hx.1⟩
    · next h => exact ⟨fun hx => by simp at hx, fun hx => by obtain ⟨h1, h2⟩ := hx; obtain rfl := Option.some.inj h1; exact absurd h2 h⟩

theorem called_plain {arr : Bool} {G : Nat → Bool} {run : (Nat → Half) → Option (Res × (Nat → Word) × (Nat → Half))} {m : Nat → Half}
    (ha : arr = false) : called arr G run m = run m := by
  unfold called
  cases run m with
  | none => rfl
  | some x => simp [ha]

/-- A callee that ends wherever another does, in the same way: the call too. -/
theorem called_mono {arr : Bool} {G : Nat → Bool} {run run' : (Nat → Half) → Option (Res × (Nat → Word) × (Nat → Half))} {m : Nat → Half}
    {x : Res × (Nat → Word) × (Nat → Half)} (hr : ∀ m0 x, run m0 = some x → run' m0 = some x) (h : called arr G run m = some x) :
    called arr G run' m = some x := by
  obtain ⟨h1, h2⟩ := called_some.mp h
  refine called_some.mpr ⟨hr _ _ h1, fun ha m0 hm => ?_⟩
  obtain ⟨e1, m1, h3, h4⟩ := h2 ha m0 hm
  exact ⟨e1, m1, hr _ _ h3, h4⟩

/-- A caller with a larger guard asks less of its callee. -/
theorem called_guard {arr : Bool} {G G' : Nat → Bool} (hG : ∀ h, G h = true → G' h = true)
    {run : (Nat → Half) → Option (Res × (Nat → Word) × (Nat → Half))} {m : Nat → Half} {x : Res × (Nat → Word) × (Nat → Half)}
    (h : called arr G run m = some x) : called arr G' run m = some x := by
  obtain ⟨h1, h2⟩ := called_some.mp h
  exact called_some.mpr ⟨h1, fun ha m0 hm => h2 ha m0 fun h hh => hm h (hh.imp (hG h) id)⟩

/-- One bound for all values of a half-word. -/
theorem bound_half {Q : Nat → Half → Prop} (mono : ∀ f f' v, f ≤ f' → Q f v → Q f' v) (h : ∀ v, ∃ f, Q f v) : ∃ f, ∀ v, Q f v := by
  have key : ∀ k, ∃ f, ∀ v : Half, v.toNat < k → Q f v := by
    intro k
    induction k with
    | zero => exact ⟨0, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨f1, h1⟩ := ih
      obtain ⟨f2, h2⟩ := h (BitVec.ofNat 16 k)
      refine ⟨max f1 f2, fun v hv => ?_⟩
      by_cases hk : v.toNat < k
      · exact mono _ _ _ (Nat.le_max_left _ _) (h1 v hk)
      · have : v = BitVec.ofNat 16 k := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        rw [this]; exact mono _ _ _ (Nat.le_max_right _ _) h2
  obtain ⟨f, hf⟩ := key (2 ^ 16)
  exact ⟨f, fun v => hf v v.isLt⟩

/-- One bound for all contents of the first `n` half-words. -/
theorem bound_mem (m : Nat → Half) : ∀ (n : Nat) (Q : Nat → (Nat → Half) → Prop), (∀ f f' m0, f ≤ f' → Q f m0 → Q f' m0) →
    (∀ m0, (∀ h, n ≤ h → m0 h = m h) → ∃ f, Q f m0) → ∃ f, ∀ m0, (∀ h, n ≤ h → m0 h = m h) → Q f m0 := by
  intro n
  induction n with
  | zero =>
    intro Q _ h
    obtain ⟨f, hf⟩ := h m fun _ _ => rfl
    exact ⟨f, fun m0 hm => by rw [show m0 = m from funext fun h => hm h (Nat.zero_le _)]; exact hf⟩
  | succ n ih =>
    intro Q mono h
    obtain ⟨f, hf⟩ := ih (fun f m0 => ∀ v, Q f (fun h => if h = n then v else m0 h)) (fun f f' m0 hle hq v => mono _ _ _ hle (hq v))
      fun m0 hm => bound_half (Q := fun f v => Q f (fun h => if h = n then v else m0 h)) (fun f f' v => mono f f' _) fun v =>
        h _ fun h hh => by rw [if_neg (by omega)]; exact hm h (by omega)
    refine ⟨f, fun m0 hm => ?_⟩
    have := hf (fun h => if h = n then m n else m0 h) (fun h hh => by
      split
      · next he => rw [he]
      · exact hm h (by omega)) (m0 n)
    rwa [show (fun h => if h = n then m0 n else if h = n then m n else m0 h) = m0 from funext fun h => by
      by_cases he : h = n <;> simp [he]] at this

/-- **A pass at a call.** Wherever the old body ends, the new one ends in the same way from some fuel on (which may depend on the memory):
then the call does too. -/
theorem called_carry {arr arr' : Bool} (harr : arr' = true → arr = true) {G : Nat → Bool}
    {run : (Nat → Half) → Option (Res × (Nat → Word) × (Nat → Half))}
    {run' : Nat → (Nat → Half) → Option (Res × (Nat → Word) × (Nat → Half))} {m : Nat → Half} {x : Res × (Nat → Word) × (Nat → Half)}
    (mono : ∀ f f' m0 x, f ≤ f' → run' f m0 = some x → run' f' m0 = some x)
    (hr : ∀ m0 x, run m0 = some x → ∃ f' e1, run' f' m0 = some (x.1, e1, x.2.2)) (h : called arr G run m = some x) :
    ∃ f0 e1, ∀ f', f0 ≤ f' → called arr' G (run' f') m = some (x.1, e1, x.2.2) := by
  obtain ⟨h1, h2⟩ := called_some.mp h
  obtain ⟨f1, e1, hf1⟩ := hr _ _ h1
  have key : ∃ f2, ∀ m0, (∀ h, 2 ^ 31 ≤ h → m0 h = m h) → arr' = true → (∀ h, G h = true → m0 h = m h) →
      ∃ e1 m1, run' f2 m0 = some (x.1, e1, m1) ∧ ∀ h, m0 h = m h → m1 h = x.2.2 h := by
    refine bound_mem m (2 ^ 31) (fun f m0 => arr' = true → (∀ h, G h = true → m0 h = m h) →
      ∃ e1 m1, run' f m0 = some (x.1, e1, m1) ∧ ∀ h, m0 h = m h → m1 h = x.2.2 h) ?_ ?_
    · intro f f' m0 hle hq ha hg
      obtain ⟨e1, m1, h3, h4⟩ := hq ha hg
      exact ⟨e1, m1, mono _ _ _ _ hle h3, h4⟩
    · intro m0 hm
      by_cases hg : arr' = true ∧ ∀ h, G h = true → m0 h = m h
      · obtain ⟨e2, m1, h3, h4⟩ := h2 (harr hg.1) m0 fun h hh => hh.elim (hg.2 h) (hm h)
        obtain ⟨f', e3, h5⟩ := hr _ _ h3
        exact ⟨f', fun _ _ => ⟨e3, m1, h5, h4⟩⟩
      · exact ⟨0, fun ha hg' => absurd ⟨ha, hg'⟩ hg⟩
  obtain ⟨f2, hf2⟩ := key
  refine ⟨max f1 f2, e1, fun f' hf => called_some.mpr ⟨mono _ _ _ _ (by omega) hf1, fun ha m0 hm => ?_⟩⟩
  obtain ⟨e3, m1, h3, h4⟩ := hf2 m0 (fun h hh => hm h (.inr hh)) ha fun h hh => hm h (.inl hh)
  exact ⟨e3, m1, mono _ _ _ _ (by omega) h3, h4⟩

open Classical in
noncomputable def execG : (Nat → Bool) → Program → Nat → Nat → List Stmt → (Nat → Word) → (Nat → Half) →
    Option (Res × (Nat → Word) × (Nat → Half))
  | _, _, 0, _, _, _, _ => none
  | _, _, _ + 1, _, [], e, m => some (.done, e, m)
  | G, prog, f + 1, top, s :: rest, e, m =>
    match s with
    | .assign l rv => match rv.evalG G e m top with
      | some v => execG G prog f top rest (setL e l v) m
      | none => none
    | .store w p v =>
      if storeOk G w (p.val e) then execG G prog f top rest e (storeEffect m w (p.val e) (v.val e))
      else none
    | .call l (.fn name) args => match prog.find? (·.name == name) with
      | none => none
      | some fn =>
        let e0 : Nat → Word := fun i => if h : i < args.length then args[i].val e else 0#32
        let top' := calleeTop top fn.locals (args.length - 6)
        match called (Stmt.takesAddrL fn.body) G (execG (plus G (fn.arrAt top')) prog f top' fn.body e0) m with
        | some (.ret v, _, m') => execG G prog f top rest (setL e l v) m'
        | some (.abort, _, m') => some (.abort, e, m')
        | _ => none
    | .call l (.foreign g) args =>
      let (v, ws) := g.sem (args.map (·.val e)) m
      if ws.all (fun w => G w.1) = true ∧ g.pre (args.map (·.val e)) m ∧
          ∀ h, g.reads (args.map (·.val e)) h → G h = true then
        execG G prog f top rest (g.put e l v) (applyWrites m ws)
      else none
    | .cond o a b => match execG G prog f top (if o.val e ≠ 0#32 then a else b) e m with
      | some (.done, e', m') => execG G prog f top rest e' m'
      | r => r
    | .block b => match execG G prog f top b e m with
      | some (.done, e', m') | some (.exit 0, e', m') => execG G prog f top rest e' m'
      | some (.exit (d + 1), e', m') => some (.exit d, e', m')
      | r => r
    | .loop b => match execG G prog f top b e m with
      | some (.done, e', m') | some (.exit 0, e', m') => execG G prog f top (.loop b :: rest) e' m'
      | some (.exit (d + 1), e', m') => some (.exit d, e', m')
      | r => r
    | .exit d => some (.exit d, e, m)
    | .ret o => some (.ret (o.val e), e, m)
    | .abort => some (.abort, e, m)

/-- A called function without stack arrays: its body, with the caller's guard. -/
theorem execG_plain {G : Nat → Bool} {P : Program} {f top : Nat} {fn : Fn} (ha : Stmt.takesAddrL fn.body = false) {e : Nat → Word}
    {m : Nat → Half} : called (Stmt.takesAddrL fn.body) G (execG (plus G (fn.arrAt top)) P f top fn.body e) m = execG G P f top fn.body e m := by
  rw [called_plain ha, plus_plain (Fn.arrAt_plain ha top)]

/-- For `simp` at a concrete callee without stack arrays. -/
theorem called_false {G : Nat → Bool} {run : (Nat → Half) → Option (Res × (Nat → Word) × (Nat → Half))} {m : Nat → Half} :
    called false G run m = run m := called_plain rfl

theorem plus_arrAt {G : Nat → Bool} {g : Fn} {top : Nat} (h : Stmt.takesAddrL g.body = false) : plus G (g.arrAt top) = G :=
  plus_plain (Fn.arrAt_plain h top)

open Classical in
/-- `execG` at a call of a C routine. -/
theorem execG_foreign (G : Nat → Bool) (prog : Program) (f top l : Nat) (g : Foreign)
    (args : List Operand) (rest : List Stmt) (e : Nat → Word) (m : Nat → Half) :
    execG G prog (f + 1) top (.call l (.foreign g) args :: rest) e m =
      if (g.sem (args.map (·.val e)) m).2.all (fun w => G w.1) = true ∧ g.pre (args.map (·.val e)) m ∧
          ∀ h, g.reads (args.map (·.val e)) h → G h = true then
        execG G prog f top rest (g.put e l (g.sem (args.map (·.val e)) m).1)
          (applyWrites m (g.sem (args.map (·.val e)) m).2)
      else none := rfl

/-- Where `execR` has a result, `Mir.exec` has the same. -/
theorem execG_exec (G : Nat → Bool) (P : Program) : ∀ f top ss e m x,
    execG G P f top ss e m = some x → exec P f top ss e m = some x := by
  intro f
  induction f generalizing G with
  | zero => intro top ss e m x h; simp [execG] at h
  | succ f ih =>
  intro top ss e m x h
  cases ss with
  | nil => simpa [execG, exec] using h
  | cons s rest =>
  cases s with
  | assign l rv =>
    simp only [execG] at h; simp only [exec]
    cases hv : rv.evalG G e m top with
    | none => rw [hv] at h; simp at h
    | some v => rw [hv] at h; rw [Rvalue.evalG_eval hv]; exact ih _ _ _ _ _ _ h
  | store w p v =>
    simp only [execG] at h; simp only [exec]
    split at h
    · exact ih _ _ _ _ _ _ h
    · simp at h
  | call l g args =>
    cases g with
    | fn name =>
      simp only [execG] at h; simp only [exec]
      cases hf : P.find? (·.name == name) with
      | none => rw [hf] at h; simp at h
      | some fn =>
      rw [hf] at h; simp only at h ⊢
      cases hc : called (Stmt.takesAddrL fn.body) G (execG (plus G (fn.arrAt (calleeTop top fn.locals (args.length - 6)))) P f (calleeTop top fn.locals (args.length - 6)) fn.body
          (fun i => if h : i < args.length then args[i].val e else 0#32)) m with
      | none => rw [hc] at h; simp at h
      | some y =>
      rw [hc] at h
      rw [ih _ _ _ _ _ _ (called_some.mp hc).1]
      obtain ⟨r1, e1, m1⟩ := y
      cases r1 with
      | ret v => exact ih _ _ _ _ _ _ h
      | _ => exact h
    | foreign g =>
      simp only [execG] at h; simp only [exec]
      split at h
      · exact ih _ _ _ _ _ _ h
      · simp at h
  | cond o a b =>
    simp only [execG] at h; simp only [exec]
    cases hc : execG G P f top (if o.val e ≠ 0#32 then a else b) e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h; rw [ih _ _ _ _ _ _ hc]
    obtain ⟨r1, e1, m1⟩ := y
    cases r1 with
    | done => exact ih _ _ _ _ _ _ h
    | _ => exact h
  | block b =>
    simp only [execG] at h; simp only [exec]
    cases hc : execG G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h; rw [ih _ _ _ _ _ _ hc]
    obtain ⟨r1, e1, m1⟩ := y
    cases r1 with
    | done => exact ih _ _ _ _ _ _ h
    | exit d => cases d with
      | zero => exact ih _ _ _ _ _ _ h
      | succ d => exact h
    | _ => exact h
  | loop b =>
    simp only [execG] at h; simp only [exec]
    cases hc : execG G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h; rw [ih _ _ _ _ _ _ hc]
    obtain ⟨r1, e1, m1⟩ := y
    cases r1 with
    | done => exact ih _ _ _ _ _ _ h
    | exit d => cases d with
      | zero => exact ih _ _ _ _ _ _ h
      | succ d => exact h
    | _ => exact h
  | exit d => simpa [execG, exec] using h
  | ret o => simpa [execG, exec] using h
  | abort => simpa [execG, exec] using h


/-! ## Fuel -/

/-- More fuel gives the same result. -/
theorem execG_succ {P : Program} : ∀ f {G : Nat → Bool} top ss e m x,
    execG G P f top ss e m = some x → execG G P (f + 1) top ss e m = some x := by
  intro f
  induction f with
  | zero => intro G top ss e m x h; simp [execG] at h
  | succ f ih =>
  intro G top ss e m x h
  cases ss with
  | nil => simpa [execG] using h
  | cons s rest =>
  cases s with
  | assign l rv =>
    simp only [execG] at h ⊢
    cases hv : rv.evalG G e m top with
    | none => rw [hv] at h; simp at h
    | some v => rw [hv] at h; exact ih _ _ _ _ _ h
  | store w p v =>
    simp only [execG] at h ⊢
    split at h
    · rw [if_pos ‹_›]; exact ih _ _ _ _ _ h
    · simp at h
  | call l g args =>
    cases g with
    | fn name =>
      simp only [execG] at h ⊢
      cases hf : P.find? (·.name == name) with
      | none => rw [hf] at h; simp at h
      | some fn =>
      rw [hf] at h; simp only at h ⊢
      cases hc : called (Stmt.takesAddrL fn.body) G (execG (plus G (fn.arrAt (calleeTop top fn.locals (args.length - 6)))) P f (calleeTop top fn.locals (args.length - 6)) fn.body
          (fun i => if h : i < args.length then args[i].val e else 0#32)) m with
      | none => rw [hc] at h; simp at h
      | some y =>
      rw [hc] at h; rw [called_mono (fun _ _ h => ih _ _ _ _ _ h) hc]
      obtain ⟨r1, e1, m1⟩ := y
      cases r1 with
      | ret v => exact ih _ _ _ _ _ h
      | _ => exact h
    | foreign g =>
      simp only [execG] at h ⊢
      split at h
      · rw [if_pos ‹_›]; exact ih _ _ _ _ _ h
      · simp at h
  | cond o a b =>
    simp only [execG] at h ⊢
    cases hc : execG G P f top (if o.val e ≠ 0#32 then a else b) e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h; rw [ih _ _ _ _ _ hc]
    obtain ⟨r1, e1, m1⟩ := y
    cases r1 with
    | done => exact ih _ _ _ _ _ h
    | _ => exact h
  | block b =>
    simp only [execG] at h ⊢
    cases hc : execG G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h; rw [ih _ _ _ _ _ hc]
    obtain ⟨r1, e1, m1⟩ := y
    cases r1 with
    | done => exact ih _ _ _ _ _ h
    | exit d => cases d with
      | zero => exact ih _ _ _ _ _ h
      | succ d => exact h
    | _ => exact h
  | loop b =>
    simp only [execG] at h ⊢
    cases hc : execG G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h; rw [ih _ _ _ _ _ hc]
    obtain ⟨r1, e1, m1⟩ := y
    cases r1 with
    | done => exact ih _ _ _ _ _ h
    | exit d => cases d with
      | zero => exact ih _ _ _ _ _ h
      | succ d => exact h
    | _ => exact h
  | exit d => simpa [execG] using h
  | ret o => simpa [execG] using h
  | abort => simpa [execG] using h

theorem execG_add {G : Nat → Bool} {P : Program} (k : Nat) : ∀ f top ss e m x,
    execG G P f top ss e m = some x → execG G P (f + k) top ss e m = some x := by
  induction k with
  | zero => intro f top ss e m x h; exact h
  | succ k ih => intro f top ss e m x h; exact execG_succ _ _ _ _ _ _ (ih _ _ _ _ _ _ h)

/-- A list that ends `done`, then another. -/
theorem execG_append {G : Nat → Bool} {P : Program} {top : Nat} (g : Nat) {ys : List Stmt}
    {r : Res × (Nat → Word) × (Nat → Half)} :
    ∀ f (xs : List Stmt) (e e1 : Nat → Word) (m m1 : Nat → Half),
    execG G P f top xs e m = some (.done, e1, m1) → execG G P g top ys e1 m1 = some r →
    execG G P (f + g) top (xs ++ ys) e m = some r := by
  intro f
  induction f with
  | zero => intro xs e e1 m m1 h; simp [execG] at h
  | succ f ih =>
  intro xs e e1 m m1 h hy
  have hfg : f + 1 + g = (f + g) + 1 := by omega
  cases xs with
  | nil =>
    simp [execG] at h; obtain ⟨rfl, rfl⟩ := h
    have := execG_add (f + 1) _ _ _ _ _ _ hy
    simpa [Nat.add_comm] using this
  | cons s rest =>
  rw [hfg, List.cons_append]
  cases s with
  | assign l rv =>
    simp only [execG] at h ⊢
    cases hv : rv.evalG G e m top with
    | none => rw [hv] at h; simp at h
    | some v => rw [hv] at h; exact ih _ _ _ _ _ h hy
  | store w p v =>
    simp only [execG] at h ⊢
    split at h
    · rw [if_pos ‹_›]; exact ih _ _ _ _ _ h hy
    · simp at h
  | call l g' args =>
    cases g' with
    | fn name =>
      simp only [execG] at h ⊢
      cases hf : P.find? (·.name == name) with
      | none => rw [hf] at h; simp at h
      | some fn =>
      rw [hf] at h; simp only at h ⊢
      cases hc : called (Stmt.takesAddrL fn.body) G (execG (plus G (fn.arrAt (calleeTop top fn.locals (args.length - 6)))) P f (calleeTop top fn.locals (args.length - 6)) fn.body
          (fun i => if h : i < args.length then args[i].val e else 0#32)) m with
      | none => rw [hc] at h; simp at h
      | some y =>
      rw [hc] at h; rw [called_mono (fun _ _ h => execG_add g _ _ _ _ _ _ h) hc]
      obtain ⟨r1, e2, m2⟩ := y
      cases r1 with
      | ret v => exact ih _ _ _ _ _ h hy
      | _ => simp at h
    | foreign g' =>
      simp only [execG] at h ⊢
      split at h
      · rw [if_pos ‹_›]; exact ih _ _ _ _ _ h hy
      · simp at h
  | cond o a b =>
    simp only [execG] at h ⊢
    cases hc : execG G P f top (if o.val e ≠ 0#32 then a else b) e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h; rw [execG_add g _ _ _ _ _ _ hc]
    obtain ⟨r1, e2, m2⟩ := y
    cases r1 with
    | done => exact ih _ _ _ _ _ h hy
    | _ => simp at h
  | block b =>
    simp only [execG] at h ⊢
    cases hc : execG G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h; rw [execG_add g _ _ _ _ _ _ hc]
    obtain ⟨r1, e2, m2⟩ := y
    cases r1 with
    | done => exact ih _ _ _ _ _ h hy
    | exit d => cases d with
      | zero => exact ih _ _ _ _ _ h hy
      | succ d => simp at h
    | _ => simp at h
  | loop b =>
    simp only [execG] at h ⊢
    cases hc : execG G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h; rw [execG_add g _ _ _ _ _ _ hc]
    obtain ⟨r1, e2, m2⟩ := y
    cases r1 with
    | done => exact ih (.loop b :: rest) _ _ _ _ h hy
    | exit d => cases d with
      | zero => exact ih (.loop b :: rest) _ _ _ _ h hy
      | succ d => simp at h
    | _ => simp at h
  | exit d => simp [execG] at h
  | ret o => simp [execG] at h
  | abort => simp [execG] at h

theorem execG_block_exit0 {G : Nat → Bool} {P : Program} {f top : Nat} {b rest : List Stmt}
    {e e1 : Nat → Word} {m m1 : Nat → Half} (h : execG G P f top b e m = some (.exit 0, e1, m1)) :
    execG G P (f + 1) top (.block b :: rest) e m = execG G P f top rest e1 m1 := by
  simp [execG, h]

theorem execG_block_done {G : Nat → Bool} {P : Program} {f top : Nat} {b rest : List Stmt}
    {e e1 : Nat → Word} {m m1 : Nat → Half} (h : execG G P f top b e m = some (.done, e1, m1)) :
    execG G P (f + 1) top (.block b :: rest) e m = execG G P f top rest e1 m1 := by
  simp [execG, h]

theorem execG_loop_done {G : Nat → Bool} {P : Program} {f top : Nat} {b rest : List Stmt}
    {e e1 : Nat → Word} {m m1 : Nat → Half} (h : execG G P f top b e m = some (.done, e1, m1)) :
    execG G P (f + 1) top (.loop b :: rest) e m = execG G P f top (.loop b :: rest) e1 m1 := by
  simp [execG, h]

theorem execG_loop_exit1 {G : Nat → Bool} {P : Program} {f top : Nat} {b rest : List Stmt}
    {e e1 : Nat → Word} {m m1 : Nat → Half} (h : execG G P f top b e m = some (.exit 1, e1, m1)) :
    execG G P (f + 1) top (.loop b :: rest) e m = some (.exit 0, e1, m1) := by
  simp [execG, h]

theorem execG_ret {G : Nat → Bool} {P : Program} {f top : Nat} {o : Operand} {rest : List Stmt}
    {e : Nat → Word} {m : Nat → Half} :
    execG G P (f + 1) top (.ret o :: rest) e m = some (.ret (o.val e), e, m) := by
  simp [execG]

/-! ## Runs at enough fuel

`Runs G P top ss e m r`: from some fuel on, `execG` of `ss` gives `r`. The fuel then needs no
bookkeeping when lists are put together. -/

def Runs (G : Nat → Bool) (P : Program) (top : Nat) (ss : List Stmt) (e : Nat → Word)
    (m : Nat → Half) (r : Res × (Nat → Word) × (Nat → Half)) : Prop :=
  ∃ f0, ∀ f, f0 ≤ f → execG G P f top ss e m = some r

theorem Runs.of {G : Nat → Bool} {P : Program} {top f : Nat} {ss : List Stmt} {e : Nat → Word}
    {m : Nat → Half} {r : Res × (Nat → Word) × (Nat → Half)}
    (h : execG G P f top ss e m = some r) : Runs G P top ss e m r :=
  ⟨f, fun f' hf => by
    have := execG_add (f' - f) _ _ _ _ _ _ h
    rwa [show f + (f' - f) = f' from by omega] at this⟩

theorem Runs.append {G : Nat → Bool} {P : Program} {top : Nat} {xs ys : List Stmt}
    {e e1 : Nat → Word} {m m1 : Nat → Half} {r : Res × (Nat → Word) × (Nat → Half)}
    (hx : Runs G P top xs e m (.done, e1, m1)) (hy : Runs G P top ys e1 m1 r) :
    Runs G P top (xs ++ ys) e m r := by
  obtain ⟨fx, hx⟩ := hx
  obtain ⟨fy, hy⟩ := hy
  refine ⟨fx + fy, fun f hf => ?_⟩
  have := execG_append (f - fx) fx xs e e1 m m1 (hx fx (Nat.le_refl _)) (hy _ (by omega))
  rwa [show fx + (f - fx) = f from by omega] at this

theorem Runs.block0 {G : Nat → Bool} {P : Program} {top : Nat} {b rest : List Stmt}
    {e e1 : Nat → Word} {m m1 : Nat → Half} {r : Res × (Nat → Word) × (Nat → Half)}
    (hb : Runs G P top b e m (.exit 0, e1, m1)) (hr : Runs G P top rest e1 m1 r) :
    Runs G P top (.block b :: rest) e m r := by
  obtain ⟨fb, hb⟩ := hb
  obtain ⟨fr, hr⟩ := hr
  refine ⟨fb + fr + 1, fun f hf => ?_⟩
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  rw [execG_block_exit0 (hb f' (by omega))]
  exact hr f' (by omega)

theorem Runs.blockDone {G : Nat → Bool} {P : Program} {top : Nat} {b rest : List Stmt}
    {e e1 : Nat → Word} {m m1 : Nat → Half} {r : Res × (Nat → Word) × (Nat → Half)}
    (hb : Runs G P top b e m (.done, e1, m1)) (hr : Runs G P top rest e1 m1 r) :
    Runs G P top (.block b :: rest) e m r := by
  obtain ⟨fb, hb⟩ := hb
  obtain ⟨fr, hr⟩ := hr
  refine ⟨fb + fr + 1, fun f hf => ?_⟩
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  rw [execG_block_done (hb f' (by omega))]
  exact hr f' (by omega)

/-- A block left by `exit (d+1)`: the list is left by `exit d`. -/
theorem Runs.blockOut {G : Nat → Bool} {P : Program} {top d : Nat} {b rest : List Stmt}
    {e e1 : Nat → Word} {m m1 : Nat → Half}
    (hb : Runs G P top b e m (.exit (d + 1), e1, m1)) :
    Runs G P top (.block b :: rest) e m (.exit d, e1, m1) := by
  obtain ⟨fb, hb⟩ := hb
  refine ⟨fb + 1, fun f hf => ?_⟩
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  simp [execG, hb f' (by omega)]

theorem Runs.ret {G : Nat → Bool} {P : Program} {top : Nat} {o : Operand} {rest : List Stmt}
    {e : Nat → Word} {m : Nat → Half} : Runs G P top (.ret o :: rest) e m (.ret (o.val e), e, m) :=
  ⟨1, fun f hf => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    exact execG_ret⟩

theorem Runs.exit {G : Nat → Bool} {P : Program} {top d : Nat} {rest : List Stmt}
    {e : Nat → Word} {m : Nat → Half} : Runs G P top (.exit d :: rest) e m (.exit d, e, m) :=
  ⟨1, fun f hf => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp [execG]⟩

theorem Runs.call {G : Nat → Bool} {P : Program} {top l : Nat} {name : String}
    {args : List Operand} {rest : List Stmt} {e e2 : Nat → Word} {m m2 : Nat → Half} {fn : Fn}
    {v : Word} {r : Res × (Nat → Word) × (Nat → Half)} (hf : P.find? (·.name == name) = some fn)
    (ha : Stmt.takesAddrL fn.body = false)
    (hc : Runs G P (calleeTop top fn.locals (args.length - 6)) fn.body
      (fun i => if h : i < args.length then args[i].val e else 0#32) m (.ret v, e2, m2))
    (hr : Runs G P top rest (setL e l v) m2 r) :
    Runs G P top (.call l (.fn name) args :: rest) e m r := by
  obtain ⟨fc, hc⟩ := hc
  obtain ⟨fr, hr⟩ := hr
  refine ⟨fc + fr + 1, fun f hf' => ?_⟩
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  simp only [execG, hf, execG_plain ha, hc f' (by omega)]
  exact hr f' (by omega)

/-! ## A larger guard -/

/-- **What a guard allows, a larger one does**, with the same result. -/
theorem execG_guard {P : Program} : ∀ f {G G' : Nat → Bool} (_ : ∀ h, G h = true → G' h = true) top ss e m x,
    execG G P f top ss e m = some x → execG G' P f top ss e m = some x := by
  intro f
  induction f with
  | zero => intro G G' _ top ss e m x h; simp [execG] at h
  | succ f ih =>
  intro G G' hG top ss e m x h
  have hw : ∀ a, wordOk G a = true → wordOk G' a = true := fun a ha => by
    simp only [wordOk, Bool.and_eq_true] at ha ⊢; exact ⟨hG _ ha.1, hG _ ha.2⟩
  cases ss with
  | nil => simpa [execG] using h
  | cons s rest =>
  cases s with
  | assign l rv =>
    simp only [execG] at h ⊢
    cases hv : rv.evalG G e m top with
    | none => rw [hv] at h; simp at h
    | some v =>
      have : rv.evalG G' e m top = some v := by
        cases rv with
        | load w p =>
          cases w <;> simp only [Rvalue.evalG] at hv ⊢ <;> split at hv
          all_goals first
            | (next hc => rw [if_pos (hG _ hc)]; exact hv)
            | (next hc => rw [if_pos (hw _ hc)]; exact hv)
            | simp at hv
        | elem b i =>
          simp only [Rvalue.evalG] at hv ⊢; split at hv
          · next hc => rw [if_pos (hw _ hc)]; exact hv
          · cases hv
        | elemH x b i =>
          simp only [Rvalue.evalG] at hv ⊢; split at hv
          · next hc => rw [if_pos (hG _ hc)]; exact hv
          · cases hv
        | _ => exact hv
      rw [hv] at h; rw [this]; exact ih hG _ _ _ _ _ h
  | store w p v =>
    simp only [execG] at h ⊢
    split at h
    · next hs =>
      rw [if_pos (show storeOk G' w (p.val e) = true by
        cases w <;> simp only [storeOk] at hs ⊢
        all_goals first | exact hG _ hs | exact hw _ hs)]
      exact ih hG _ _ _ _ _ h
    · simp at h
  | call l g args =>
    cases g with
    | fn name =>
      simp only [execG] at h ⊢
      cases hf : P.find? (·.name == name) with
      | none => rw [hf] at h; simp at h
      | some fn =>
      rw [hf] at h; simp only at h ⊢
      cases hc : called (Stmt.takesAddrL fn.body) G (execG (plus G (fn.arrAt (calleeTop top fn.locals (args.length - 6)))) P f (calleeTop top fn.locals (args.length - 6)) fn.body
          (fun i => if h : i < args.length then args[i].val e else 0#32)) m with
      | none => rw [hc] at h; simp at h
      | some y =>
      rw [hc] at h
      rw [called_guard hG (called_mono (fun _ _ h => ih (G' := plus G' _) (fun h hh => by
        simp only [plus, Bool.or_eq_true] at hh ⊢; exact hh.imp (hG h) id) _ _ _ _ _ h) hc)]
      obtain ⟨r1, e1, m1⟩ := y
      cases r1 with
      | ret v => exact ih hG _ _ _ _ _ h
      | _ => exact h
    | foreign g =>
      simp only [execG] at h ⊢
      split at h
      · next hs =>
        rw [if_pos ⟨List.all_eq_true.mpr fun w hw => hG _ (List.all_eq_true.mp hs.1 w hw), hs.2.1, fun a ha => hG _ (hs.2.2 a ha)⟩]
        exact ih hG _ _ _ _ _ h
      · simp at h
  | cond o a b =>
    simp only [execG] at h ⊢
    cases hc : execG G P f top (if o.val e ≠ 0#32 then a else b) e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h; rw [ih hG _ _ _ _ _ hc]
    obtain ⟨r1, e1, m1⟩ := y
    cases r1 with
    | done => exact ih hG _ _ _ _ _ h
    | _ => exact h
  | block b =>
    simp only [execG] at h ⊢
    cases hc : execG G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h; rw [ih hG _ _ _ _ _ hc]
    obtain ⟨r1, e1, m1⟩ := y
    cases r1 with
    | done => exact ih hG _ _ _ _ _ h
    | exit d => cases d with
      | zero => exact ih hG _ _ _ _ _ h
      | succ d => exact h
    | _ => exact h
  | loop b =>
    simp only [execG] at h ⊢
    cases hc : execG G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h; rw [ih hG _ _ _ _ _ hc]
    obtain ⟨r1, e1, m1⟩ := y
    cases r1 with
    | done => exact ih hG _ _ _ _ _ h
    | exit d => cases d with
      | zero => exact ih hG _ _ _ _ _ h
      | succ d => exact h
    | _ => exact h
  | exit d => simpa [execG] using h
  | ret o => simpa [execG] using h
  | abort => simpa [execG] using h

/-- **A pass at a call**: where the old body ends, the new one ends in the same way from some fuel on. The new function keeps the frame
and the words of the stack arrays (`Fn.keep`). -/
theorem pass_call {G : Nat → Bool} {P P' : Program} {f top : Nat} {fn fn' : Fn} {e : Nat → Word} {m : Nat → Half}
    {x : Res × (Nat → Word) × (Nat → Half)} (hk : fn.keeps fn' = true)
    (hr : ∀ m0 x, execG (plus G (fn.arrAt top)) P f top fn.body e m0 = some x →
      ∃ e1, Runs (plus G (fn.arrAt top)) P' top fn'.body e m0 (x.1, e1, x.2.2))
    (h : called (Stmt.takesAddrL fn.body) G (execG (plus G (fn.arrAt top)) P f top fn.body e) m = some x) :
    ∃ f0, ∀ f', f0 ≤ f' → ∃ e1, called (Stmt.takesAddrL fn'.body) G (execG (plus G (fn'.arrAt top)) P' f' top fn'.body e) m =
      some (x.1, e1, x.2.2) := by
  obtain ⟨-, -, h3, -⟩ := Fn.keeps_spec hk
  obtain ⟨f0, e1, h4⟩ := called_carry (arr' := Stmt.takesAddrL fn'.body) (fun h => h3 ▸ h)
    (run' := fun f' => execG (plus G (fn'.arrAt top)) P' f' top fn'.body e)
    (fun f f' m0 x hle hx => by
      have := execG_add (f' - f) _ _ _ _ _ _ hx
      rwa [show f + (f' - f) = f' by omega] at this)
    (fun m0 x hx => by
      obtain ⟨e1, f1, h1⟩ := hr m0 x hx
      exact ⟨f1, e1, execG_guard f1 (fun a ha => by
        simp only [plus, Bool.or_eq_true] at ha ⊢; exact ha.imp id (Fn.keeps_arr hk)) _ _ _ _ _ (h1 f1 (Nat.le_refl _))⟩) h
  exact ⟨f0, fun f' hf => ⟨e1, h4 f' hf⟩⟩

/-- A callee that ends, ends with more fuel. -/
theorem called_more {G G' : Nat → Bool} {P : Program} {f top : Nat} {ss : List Stmt} {arr : Bool} {e : Nat → Word} {m : Nat → Half}
    {x : Res × (Nat → Word) × (Nat → Half)} (h : called arr G (execG G' P f top ss e) m = some x) :
    ∃ f0, ∀ f', f0 ≤ f' → ∃ e1, called arr G (execG G' P f' top ss e) m = some (x.1, e1, x.2.2) :=
  ⟨f, fun f' hf => ⟨x.2.1, called_mono (fun m0 x h => by
    have := execG_add (f' - f) _ _ _ _ _ _ h
    rwa [show f + (f' - f) = f' by omega] at this) h⟩⟩

/-- A call in a run: the callee ends from some fuel on, by `ret`, then the rest. -/
theorem Runs.callG {G : Nat → Bool} {P : Program} {top l : Nat} {name : String} {args : List Operand} {rest : List Stmt} {e : Nat → Word}
    {m m2 : Nat → Half} {fn : Fn} {v : Word} {r : Res × (Nat → Word) × (Nat → Half)} (hf : P.find? (·.name == name) = some fn)
    (hc : ∃ f0, ∀ f, f0 ≤ f → ∃ e1, called (Stmt.takesAddrL fn.body) G (execG (plus G (fn.arrAt (calleeTop top fn.locals (args.length - 6)))) P f
      (calleeTop top fn.locals (args.length - 6)) fn.body (fun i => if h : i < args.length then args[i].val e else 0#32)) m = some (.ret v, e1, m2))
    (hr : Runs G P top rest (setL e l v) m2 r) : Runs G P top (.call l (.fn name) args :: rest) e m r := by
  obtain ⟨fc, hc⟩ := hc
  obtain ⟨fr, hr⟩ := hr
  refine ⟨fc + fr + 1, fun f hf' => ?_⟩
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  obtain ⟨e1, hc⟩ := hc f' (by omega)
  simp only [execG, hf, hc]
  exact hr f' (by omega)

/-- The callee ends by `abort`, and the call with it. -/
theorem Runs.callAbort {G : Nat → Bool} {P : Program} {top l : Nat} {name : String} {args : List Operand} {rest : List Stmt} {e : Nat → Word}
    {m m2 : Nat → Half} {fn : Fn} (hf : P.find? (·.name == name) = some fn)
    (hc : ∃ f0, ∀ f, f0 ≤ f → ∃ e1, called (Stmt.takesAddrL fn.body) G (execG (plus G (fn.arrAt (calleeTop top fn.locals (args.length - 6)))) P f
      (calleeTop top fn.locals (args.length - 6)) fn.body (fun i => if h : i < args.length then args[i].val e else 0#32)) m = some (.abort, e1, m2)) :
    Runs G P top (.call l (.fn name) args :: rest) e m (.abort, e, m2) := by
  obtain ⟨fc, hc⟩ := hc
  refine ⟨fc + 1, fun f hf' => ?_⟩
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  obtain ⟨e1, hc⟩ := hc f' (by omega)
  simp only [execG, hf, hc]

/-- **The callee as the machine runs it.** `mm` is the machine's memory, equal to the interpreter's `m` where the caller's guard is. Then
the body runs, with the callee's stack arrays in the guard, from a memory `m0` that is `mm` on all of that guard; it ends as the call
says, with the memory the caller goes on with. -/
theorem callee_from {G : Nat → Bool} {P : Program} {f top : Nat} {fn : Fn} {e : Nat → Word} {m mm : Nat → Half}
    {x : Res × (Nat → Word) × (Nat → Half)}
    (h : called (Stmt.takesAddrL fn.body) G (execG (plus G (fn.arrAt top)) P f top fn.body e) m = some x) (hm : ∀ h, G h = true → mm h = m h) :
    ∃ m0 e1 m1, (∀ h, plus G (fn.arrAt top) h = true → mm h = m0 h) ∧
      execG (plus G (fn.arrAt top)) P f top fn.body e m0 = some (x.1, e1, m1) ∧ ∀ h, G h = true → m1 h = x.2.2 h := by
  obtain ⟨h1, h2⟩ := called_some.mp h
  cases ha : Stmt.takesAddrL fn.body with
  | false =>
    refine ⟨m, x.2.1, x.2.2, fun h hh => hm h ?_, h1, fun _ _ => rfl⟩
    rwa [plus_plain (Fn.arrAt_plain ha top)] at hh
  | true =>
    obtain ⟨e1, m1, h3, h4⟩ := h2 ha (fun h => if h < 2 ^ 31 then mm h else m h) fun h hh => by
      split
      · next hl => exact hm h (hh.resolve_right (by omega))
      · rfl
    refine ⟨_, e1, m1, fun h hh => ?_, h3, fun h hh => h4 h ?_⟩
    · simp only [plus, Bool.or_eq_true] at hh
      split
      · rfl
      · exact hm h (hh.resolve_right fun ha => by have := (Fn.arrAt_iff.mp ha).2.1; omega)
    · split
      · exact hm h hh
      · rfl

/-! ## Array elements -/

/-- The half address of word `j` of the array at byte address `B`. -/
def elemH (B : Word) (j : Nat) : Nat := (B + BitVec.ofNat 32 j <<< 2).toNat / 2

/-- The half address of word `j` of an array, when it does not wrap. -/
theorem elemH_eq (B : Word) (j : Nat) (h : B.toNat + 4 * j < 2 ^ 32) :
    elemH B j = B.toNat / 2 + 2 * j := by
  have hj : j < 2 ^ 30 := by omega
  have hs : (BitVec.ofNat 32 j <<< 2).toNat = 4 * j := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (a := j) (by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [elemH]
  rw [BitVec.toNat_add, hs, Nat.mod_eq_of_lt (by omega)]
  omega

end Vspa.Backend.Mir
