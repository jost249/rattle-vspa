/-
The conditions of own kernels as premises of the generated theorems (docs/OWN_KERNELS.md, "The conditions of the call").

`Backend/KernelPremises.lean` says what `AtCalls` is. Here are the two forms in which `ProgFile.lean` uses it:

- `calls_of`: the run that the theorems for a routine start from, from the run in which own kernels ask for nothing and one `AtCalls` for each condition.
- `answers_of`: the same for `Answers`, the premise of the message program, where the program stands with any routine `c` for `complete`.
-/
import VspaModel.Pack.OwnKernel
import VspaModel.Pack.MessageClosed


namespace Vspa.Backend
open Mir

theorem calls_of {P : Program} {L : List OwnKernel} {S : List String} (hP : P.asks S (OwnKernel.pres L) = P)
    {G : Nat → Bool} {top l : Nat} {name : String} {args : List Operand} {e : Nat → Word} {m : Nat → Half}
    (hc : Each (fun c => AtCalls G P S c.1 c.2.form.holds top [.call l (.fn name) args] e m) (OwnKernel.allConds L)) {f x}
    (h : execG G (P.asks S .nothing) f top [.call l (.fn name) args] e m = some x) : execG G P f top [.call l (.fn name) args] e m = some x := by
  have := meets_of (ss := [.call l (.fn name) args]) (fun _ => rfl) (OwnKernel.pres_of L) hc h
  rwa [hP] at this

/-! ## With a routine for `complete` -/

section
variable {S : List String} {R : Asks} {c : Mir.Foreign}

mutual
theorem Mir.Stmt.put_asks (hc : c.sym = completeSym) (hS : S.contains completeSym = false) : ∀ s : Mir.Stmt, (s.put c).asks S R = (s.asks S R).put c
  | .call l (.foreign g) args => by
    simp only [Mir.Stmt.put, Stmt.asks]
    by_cases hg : (g.sym == completeSym) = true
    · have h1 : g.asks S R = g := by unfold Foreign.asks; rw [eq_of_beq hg, hS]
      have h2 : c.asks S R = c := by unfold Foreign.asks; rw [hc, hS]
      rw [if_pos hg, h1, if_pos hg, h2]
    · have h1 : (g.asks S R).sym = g.sym := by unfold Foreign.asks; split <;> rfl
      rw [if_neg hg, h1, if_neg hg]
  | .call _ (.fn _) _ | .assign .. | .store .. | .exit _ | .ret _ | .abort => rfl
  | .cond _ a b => by simp only [Mir.Stmt.put, Stmt.asks, Mir.Stmt.putL_asks hc hS a, Mir.Stmt.putL_asks hc hS b]
  | .block b | .loop b => by simp only [Mir.Stmt.put, Stmt.asks, Mir.Stmt.putL_asks hc hS b]
theorem Mir.Stmt.putL_asks (hc : c.sym = completeSym) (hS : S.contains completeSym = false) : ∀ b : List Mir.Stmt, Stmt.asksL S R (Mir.Stmt.putL c b) = Mir.Stmt.putL c (Stmt.asksL S R b)
  | [] => rfl
  | s :: r => by simp only [Mir.Stmt.putL, Stmt.asksL, Mir.Stmt.put_asks hc hS s, Mir.Stmt.putL_asks hc hS r]
end

theorem putC_asks (hc : c.sym = completeSym) (hS : S.contains completeSym = false) (P : Program) : (putC P c).asks S R = putC (P.asks S R) c := by
  simp only [putC, Program.asks, List.map_map]
  refine List.map_congr_left fun f _ => ?_
  simp only [Function.comp, Fn.asks, Mir.Stmt.putL_asks hc hS]

mutual
theorem Mir.Stmt.writes_put : ∀ s : Mir.Stmt, (s.put c).writes = s.writes
  | .call _ (.foreign _) _ | .call _ (.fn _) _ | .assign .. | .store .. | .exit _ | .ret _ | .abort => rfl
  | .cond _ a b => by simp only [Mir.Stmt.put, Stmt.writes, Mir.Stmt.writesL_put a, Mir.Stmt.writesL_put b]
  | .block b | .loop b => by simp only [Mir.Stmt.put, Stmt.writes, Mir.Stmt.writesL_put b]
theorem Mir.Stmt.writesL_put : ∀ b : List Mir.Stmt, Stmt.writesL (Mir.Stmt.putL c b) = Stmt.writesL b
  | [] => rfl
  | s :: r => by simp only [Mir.Stmt.putL, Stmt.writesL, Mir.Stmt.writes_put s, Mir.Stmt.writesL_put r]
end

theorem find_put (P : Program) (name : String) :
    (putC P c).find? (·.name == name) = (P.find? (·.name == name)).map fun f => { f with body := Mir.Stmt.putL c f.body } := by
  unfold putC
  induction P with
  | nil => rfl
  | cons g P ih =>
    simp only [List.map_cons, List.find?_cons]
    split
    · rfl
    · exact ih

/-- The walk sees only the name of `c`. -/
theorem walk_put (hc : c.sym = completeSym) (P : Program) (T : String → List (Option Word) → Bool) : ∀ n K ss, walk (putC P c) T n K (Mir.Stmt.putL c ss) = walk P T n K ss := by
  intro n
  induction n with
  | zero => intro K ss; rfl
  | succ n ih =>
  intro K ss
  cases ss with
  | nil => rfl
  | cons s rest =>
  cases s with
  | call l g args =>
    cases g with
    | fn name =>
      simp only [Mir.Stmt.putL, Mir.Stmt.put, walk, find_put]
      cases P.find? (·.name == name) with
      | none => rfl
      | some fn => simp only [Option.map_some, ih]
    | foreign g =>
      have hs : (if g.sym == completeSym then c else g).sym = g.sym := by
        split
        · next h => rw [hc, eq_of_beq h]
        · rfl
      simp only [Mir.Stmt.putL, Mir.Stmt.put, walk, ih, hs]
  | _ => simp only [Mir.Stmt.putL, Mir.Stmt.put, walk, ih, Mir.Stmt.writesL_put]

theorem walkFn_put (hc : c.sym = completeSym) (P : Program) (n : Nat) (sym : String) (F : CallForm) (name : String) (ks : List (Option Word)) :
    walkFn (putC P c) n sym F name ks = walkFn P n sym F name ks := by
  unfold walkFn
  rw [find_put]
  cases P.find? (·.name == name) with
  | none => rfl
  | some fn => simp only [Option.map_some, walk_put hc]
end

/-- **`C` holds at the calls of `sym` in the message program**, with whatever routine stands for `complete` and whatever memory the run may touch beside the message. -/
def AtCallsM (P : Program) (q : EntryCalls.Place) (S : List String) (sym : String) (C : List Word → (Nat → Half) → Prop) (name : String) (top : Nat)
    (e : Nat → Word) (m : Nat → Half) : Prop :=
  ∀ c, LikeComplete q c → ∀ G : Nat → Bool, (∀ x, q.inMsg x = true → G x = true) → AtCalls G (putC P c) S sym C top [.call 0 (.fn name) []] e m

theorem atCallsM_of_walk {P : Program} {q : EntryCalls.Place} {S : List String} {n : Nat} {sym : String} {F : CallForm} {name : String} {top : Nat} {e : Nat → Word}
    {m : Nat → Half} (h : walkFn P n sym F name [] = true) : AtCallsM P q S sym F.holds name top e m := fun c hc G _ =>
  atCalls_of_walk (ks := []) (fun i v h => by cases i <;> cases h) (by rw [walkFn_put hc.sym]; exact h)

/-- The answer of the program, from the one in which own kernels ask for nothing and their conditions. -/
theorem answers_of {P : Program} {L : List OwnKernel} {S : List String} (hP : P.asks S (OwnKernel.pres L) = P) (hS : S.contains completeSym = false)
    {q : EntryCalls.Place} {name : String} {top : Nat} {e : Nat → Word} {m : Nat → Half} {After : Word → (Nat → Half) → Prop}
    (hc : Each (fun c => AtCallsM P q S c.1 c.2.form.holds name top e m) (OwnKernel.allConds L))
    (h : Answers (fun c => (putC P c).asks S .nothing) name q top e m After) : Answers (putC P) name q top e m After := by
  intro c hl C hw hC G hG hCG
  obtain ⟨fuel, e1, mm, status, h1, h2, h3⟩ := h c hl C hw hC G hG hCG
  refine ⟨fuel, e1, mm, status, h1, h2, ?_⟩
  refine calls_of (P := putC P c) (L := L) (S := S) (by rw [putC_asks hl.sym hS, hP]) ?_ h3
  exact hc.imp fun a h => h c hl G hG

end Vspa.Backend
