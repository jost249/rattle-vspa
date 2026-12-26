/-
From one body to the whole program (docs/TRANSLATION.md): a pass whose new bodies end as the old ones, in one and the same program, keeps
every run of the program. The pass proofs (Init, Fill, CopyLoop, Simp, Order) are about bodies; calls, and the stack arrays of the called
functions, are here.
-/
import VspaModel.Backend.Layout
import VspaModel.Backend.TranslationExecG

namespace Vspa.Backend.Mir
open Vspa.Backend

theorem find_mapF {F : Fn → Fn} (hn : ∀ g, (F g).name = g.name) (P : Program) (name : String) :
    (P.map F).find? (·.name == name) = (P.find? (·.name == name)).map F := by
  induction P with
  | nil => rfl
  | cons g P ih =>
    simp only [List.map_cons, List.find?_cons, hn]
    split
    · rfl
    · exact ih

/-- A run made of a first part with fuel to spare and a rest. -/
theorem Runs.step {G : Nat → Bool} {P : Program} {top : Nat} {ss : List Stmt} {e : Nat → Word} {m : Nat → Half}
    {r : Res × (Nat → Word) × (Nat → Half)} (f0 : Nat)
    (h : ∀ f, f0 ≤ f → execG G P (f + 1) top ss e m = some r) : Runs G P top ss e m r :=
  ⟨f0 + 1, fun f hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    exact h f (by omega)⟩

/-- **A pass on bodies is a pass on programs.** `hL`: in the new program the new body of a function ends as the old one, from the locals a
call gives it. `z`: the calls pass at most as many arguments as the callee takes, so the other locals are zero. `K` is what the body proof
needs of the guard. -/
theorem prog_pass {P : Program} {F : Fn → Fn} (hname : ∀ g, (F g).name = g.name) (hkeep : ∀ g : Fn, g.keeps (F g) = true)
    {K : (Nat → Bool) → Prop} (hK : ∀ G g top, K G → K (plus G (Fn.arrAt g top))) (z : Bool)
    (hP : z = true → ∀ g ∈ P, Stmt.arityL P g.body = true)
    (hL : ∀ g G top e m x, K G → (z = true → ∀ l, g.params ≤ l → e l = 0#32) → Runs G (P.map F) top g.body e m x →
      ∃ e1, Runs G (P.map F) top (F g).body e m (x.1, e1, x.2.2)) :
    ∀ f G top ss e m x, K G → (z = true → Stmt.arityL P ss = true) → execG G P f top ss e m = some x →
      Runs G (P.map F) top ss e m x := by
  intro f
  induction f with
  | zero => intro G top ss e m r _ _ h; simp [execG] at h
  | succ f ih =>
  intro G top ss e m r hg ha h
  cases ss with
  | nil => exact .of (f := 1) (by simpa only [execG] using h)
  | cons s rest =>
  have hs : z = true → s.arity P = true := fun hz => by
    have := ha hz; simp only [Stmt.arityL, Bool.and_eq_true] at this; exact this.1
  have hr : z = true → Stmt.arityL P rest = true := fun hz => by
    have := ha hz; simp only [Stmt.arityL, Bool.and_eq_true] at this; exact this.2
  cases s with
  | assign l rv =>
    simp only [execG] at h
    cases hv : rv.evalG G e m top with
    | none => rw [hv] at h; simp at h
    | some v =>
      rw [hv] at h
      obtain ⟨f0, h0⟩ := ih _ _ _ _ _ _ hg hr h
      exact .step f0 fun k hk => by simp only [execG, hv]; exact h0 k hk
  | store w p v =>
    simp only [execG] at h
    split at h
    · next hc =>
      obtain ⟨f0, h0⟩ := ih _ _ _ _ _ _ hg hr h
      exact .step f0 fun k hk => by simp only [execG, if_pos hc]; exact h0 k hk
    · simp at h
  | call l g args =>
    cases g with
    | foreign g =>
      rw [execG_foreign] at h
      split at h
      · next hc =>
        obtain ⟨f0, h0⟩ := ih _ _ _ _ _ _ hg hr h
        exact .step f0 fun k hk => by rw [execG_foreign, if_pos hc]; exact h0 k hk
      · simp at h
    | fn name =>
      simp only [execG] at h
      cases hf : P.find? (·.name == name) with
      | none => rw [hf] at h; simp at h
      | some fn =>
      rw [hf] at h; simp only at h
      have hf' : (P.map F).find? (·.name == name) = some (F fn) := by rw [find_mapF hname, hf]; rfl
      cases hc : called (Stmt.takesAddrL fn.body) G (execG (plus G (fn.arrAt (calleeTop top fn.locals (args.length - 6)))) P f
          (calleeTop top fn.locals (args.length - 6)) fn.body (fun i => if h : i < args.length then args[i].val e else 0#32)) m with
      | none => rw [hc] at h; simp at h
      | some y =>
      rw [hc] at h
      have h1 := pass_call (hkeep fn) (P' := P.map F) (fun m0 x hx => hL fn _ _ _ _ _ (hK _ _ _ hg) (fun hz l hl => by
          have := hs hz
          simp only [Stmt.arity, hf, decide_eq_true_eq] at this
          simp [show ¬ l < args.length by omega])
        (ih _ _ _ _ _ _ (hK _ _ _ hg) (fun hz => hP hz fn (List.mem_of_find?_eq_some hf)) hx)) hc
      rw [← (Fn.keeps_spec (hkeep fn)).1] at h1
      obtain ⟨r1, e1, m1⟩ := y
      cases r1 with
      | ret v => exact .callG hf' h1 (ih _ _ _ _ _ _ hg hr h)
      | abort => simp only [Option.some.injEq] at h; subst h; exact .callAbort hf' h1
      | done => simp at h
      | exit d => simp at h
  | cond o a b =>
    simp only [execG] at h
    have hab : z = true → Stmt.arityL P (if o.val e ≠ 0#32 then a else b) = true := fun hz => by
      have := hs hz; simp only [Stmt.arity, Bool.and_eq_true] at this
      split
      · exact this.1
      · exact this.2
    cases hc : execG G P f top (if o.val e ≠ 0#32 then a else b) e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    obtain ⟨f1, h1⟩ := ih _ _ _ _ _ _ hg hab hc
    obtain ⟨r1, e1, m1⟩ := y
    cases r1 with
    | done =>
      obtain ⟨f0, h0⟩ := ih _ _ _ _ _ _ hg hr h
      exact .step (f0 + f1) fun k hk => by simp only [execG, h1 k (by omega)]; exact h0 k (by omega)
    | _ => exact .step f1 fun k hk => by simp only [execG, h1 k hk]; exact h
  | block b =>
    simp only [execG] at h
    cases hc : execG G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    obtain ⟨f1, h1⟩ := ih _ _ _ _ _ _ hg (fun hz => by simpa only [Stmt.arity] using hs hz) hc
    obtain ⟨r1, e1, m1⟩ := y
    cases r1 with
    | done =>
      obtain ⟨f0, h0⟩ := ih _ _ _ _ _ _ hg hr h
      exact .step (f0 + f1) fun k hk => by simp only [execG, h1 k (by omega)]; exact h0 k (by omega)
    | exit d =>
      cases d with
      | zero =>
        obtain ⟨f0, h0⟩ := ih _ _ _ _ _ _ hg hr h
        exact .step (f0 + f1) fun k hk => by simp only [execG, h1 k (by omega)]; exact h0 k (by omega)
      | succ d => exact .step f1 fun k hk => by simp only [execG, h1 k hk]; exact h
    | _ => exact .step f1 fun k hk => by simp only [execG, h1 k hk]; exact h
  | loop b =>
    simp only [execG] at h
    cases hc : execG G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    obtain ⟨f1, h1⟩ := ih _ _ _ _ _ _ hg (fun hz => by simpa only [Stmt.arity] using hs hz) hc
    obtain ⟨r1, e1, m1⟩ := y
    cases r1 with
    | done =>
      obtain ⟨f0, h0⟩ := ih _ _ _ _ _ _ hg ha h
      exact .step (f0 + f1) fun k hk => by simp only [execG, h1 k (by omega)]; exact h0 k (by omega)
    | exit d =>
      cases d with
      | zero =>
        obtain ⟨f0, h0⟩ := ih _ _ _ _ _ _ hg ha h
        exact .step (f0 + f1) fun k hk => by simp only [execG, h1 k (by omega)]; exact h0 k (by omega)
      | succ d => exact .step f1 fun k hk => by simp only [execG, h1 k hk]; exact h
    | _ => exact .step f1 fun k hk => by simp only [execG, h1 k hk]; exact h
  | exit d => exact .of (f := 1) (by simpa only [execG] using h)
  | ret o => exact .of (f := 1) (by simpa only [execG] using h)
  | abort => exact .of (f := 1) (by simpa only [execG] using h)

/-- The guard keeps its last word free. -/
theorem plus_last {G : Nat → Bool} (h : G (2 ^ 31 - 2) = false) (g : Fn) (top : Nat) : plus G (g.arrAt top) (2 ^ 31 - 2) = false := by
  have : g.arrAt top (2 ^ 31 - 2) = false := by
    cases ha : g.arrAt top (2 ^ 31 - 2) with
    | false => rfl
    | true => exact absurd (Fn.arrAt_iff.mp ha).2.1 (Nat.lt_irrefl _)
  simp only [plus, h, this, Bool.or_self]

end Vspa.Backend.Mir
