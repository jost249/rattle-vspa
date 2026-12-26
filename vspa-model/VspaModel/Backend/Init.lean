/-
A local that is read before it is written.

MIR of an exhaustive `match` tests every variant and falls through behind the last one, to code that reads the
result nobody wrote. `Mir.exec` starts such a local at 0; code with homes (docs/REGALLOC.md) finds whatever the
register held, so `Alloc.ok` refuses the function. `Fn.init` writes the 0 at the start of the body. `init_exec`:
the new program ends as the old one, with the same locals and memory.
-/
import VspaModel.Backend.Layout
import VspaModel.Backend.Live
import VspaModel.Backend.ProgPass

namespace Vspa.Backend.Mir

open Vspa.Backend

/-- The locals behind the parameters that the body may read before it writes them. -/
def Fn.unset (f : Fn) : List Nat :=
  let S := Stmt.liveL 0 [] 0 f.body
  (List.range f.locals).filter fun l => Nat.ble f.params l && S.has l

def zeros (L : List Nat) : List Stmt := L.map fun l => .assign l (.use (.const 0#32))

/-- The pass on one function. -/
def Fn.init (f : Fn) : Fn := f.keep { f with body := zeros f.unset ++ f.body }

/-- The pass on a program: only where no call passes more arguments than the callee takes. -/
def Program.init (P : Program) : Program :=
  if P.all (Stmt.arityL P ·.body) then P.map Fn.init else P

theorem find_init (P : Program) (name : String) :
    (P.map Fn.init).find? (·.name == name) = (P.find? (·.name == name)).map Fn.init := find_mapF (fun _ => Fn.keep_name _ _) P name

theorem Fn.unset_ge {f : Fn} {l : Nat} (h : l ∈ f.unset) : f.params ≤ l := by
  simp only [Fn.unset, List.mem_filter, Bool.and_eq_true] at h
  exact Nat.le_of_ble_eq_true h.2.1

section
variable {G : Nat → Bool} {P : Program} {top : Nat}

theorem runs_zeros {e : Nat → Word} {m : Nat → Half} : ∀ L : List Nat, (∀ l ∈ L, e l = 0#32) →
    Runs G P top (zeros L) e m (.done, e, m)
  | [], _ => .of (f := 1) (by simp [zeros, execG])
  | l :: L, h => by
    obtain ⟨f0, hr⟩ := runs_zeros L fun i hi => h i (List.mem_cons_of_mem _ hi)
    have he : setL e l 0#32 = e := by
      funext i; simp only [setL]; split
      · next hi => rw [hi, h l List.mem_cons_self]
      · rfl
    refine ⟨f0 + 1, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    show execG G P (f + 1) top (.assign l (.use (.const 0#32)) :: zeros L) e m = _
    simp only [execG, Rvalue.evalG, Rvalue.eval, Operand.val, he]
    exact hr f (by omega)

/-- Behind the zeros the body runs as before. -/
theorem Fn.init_runs {g : Fn} {e : Nat → Word} {m : Nat → Half} {r : Res × (Nat → Word) × (Nat → Half)}
    (h0 : ∀ l, g.params ≤ l → e l = 0#32) (h : Runs G P top g.body e m r) : Runs G P top g.init.body e m r :=
  Fn.keep_cases (C := fun x => Runs G P top x.body e m r) h fun _ => (runs_zeros _ fun l hl => h0 l (Fn.unset_ge hl)).append h

end

theorem init_exec_map (G : Nat → Bool) (P : Program) (hP : ∀ g ∈ P, Stmt.arityL P g.body = true) :
    ∀ f top ss e m r, Stmt.arityL P ss = true →
      execG G P f top ss e m = some r → Runs G (P.map Fn.init) top ss e m r :=
  fun f top ss e m r ha h => prog_pass (F := Fn.init) (K := fun _ => True) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keeps_keep _ _)
    (fun _ _ _ _ => trivial) true (fun _ => hP) (fun g G top e m x _ h0 hx => ⟨x.2.1, Fn.init_runs (h0 rfl) hx⟩) f G top ss e m r trivial (fun _ => ha) h

/-- **The pass keeps every run**: where the guarded interpreter ends in the old program, it ends in the new one with
the same result, locals and memory. The code `ss` calls with at most as many arguments as the callee takes. -/
theorem init_exec (G : Nat → Bool) (P : Program) {f top : Nat} {ss : List Stmt} {e : Nat → Word} {m : Nat → Half}
    {r : Res × (Nat → Word) × (Nat → Half)} (ha : Stmt.arityL P ss = true) (h : execG G P f top ss e m = some r) :
    ∃ f', execG G P.init f' top ss e m = some r := by
  unfold Program.init
  split
  · next hP =>
    obtain ⟨f0, h0⟩ := init_exec_map G P (fun g hg => List.all_eq_true.mp hP g hg) f top ss e m r ha h
    exact ⟨f0, h0 f0 (Nat.le_refl _)⟩
  · exact ⟨f, h⟩

/-- The same for the body of a function of the program, from a start with its own locals at 0: what the premise of the
program theorem (`Pack/ProgPacked.lean`) needs for the new program. -/
theorem init_exec_body (G : Nat → Bool) (P : Program) {g : Fn} (hg : g ∈ P) {f top : Nat} {e : Nat → Word} {m : Nat → Half}
    {r : Res × (Nat → Word) × (Nat → Half)} (h0 : ∀ l, g.params ≤ l → e l = 0#32)
    (hP : P.all (Stmt.arityL P ·.body) = true) (h : execG G P f top g.body e m = some r) :
    ∃ f', execG G P.init f' top g.init.body e m = some r := by
  unfold Program.init
  rw [if_pos hP]
  have hP' := fun g hg => List.all_eq_true.mp hP g hg
  obtain ⟨f0, h1⟩ := Fn.init_runs h0 (init_exec_map G P hP' f top g.body e m r (hP' g hg) h)
  exact ⟨f0, h1 f0 (Nat.le_refl _)⟩

end Vspa.Backend.Mir
