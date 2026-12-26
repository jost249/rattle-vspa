/-
The fill pass and the kernels a program calls (docs/BACKEND.md): the only C routine it adds
is `Mir.copy`, whose effect `knownKernels` names and whose contract is proved (`copy_fok`). So the
theorems over a whole program (`ForeignsOk knownKernels P`) hold for the program after the pass
with no new premise.
-/
import VspaModel.Backend.Fill
import VspaModel.Backend.TranslationKernels

variable [Vspa.Backend.Outs]

namespace Vspa.Backend.Mir

open Vspa.Backend

omit [Vspa.Backend.Outs] in
theorem Stmt.foreignsOfL_append (a b : List Stmt) :
    Stmt.foreignsOfL (a ++ b) = Stmt.foreignsOfL a ++ Stmt.foreignsOfL b := by
  induction a with
  | nil => rfl
  | cons s a ih => simp [Stmt.foreignsOfL, ih]

omit [Vspa.Backend.Outs] in
theorem FillLoop.copies_foreigns (s : FillLoop) : ∀ fuel lo h,
    ∀ g ∈ Stmt.foreignsOfL (s.copies fuel lo h), g = Mir.copy
  | 0, _, _, g, hg => by simp [FillLoop.copies, Stmt.foreignsOfL] at hg
  | fuel + 1, lo, h, g, hg => by
    unfold FillLoop.copies at hg
    split at hg
    · simp [Stmt.foreignsOfL] at hg
    · simp only [Stmt.foreignsOfL_append, Stmt.foreignsOfL, Stmt.foreignsOf, List.nil_append,
        List.append_nil, List.mem_append, List.mem_singleton] at hg
      rcases hg with rfl | hg
      · rfl
      · exact FillLoop.copies_foreigns s fuel _ _ g hg

omit [Vspa.Backend.Outs] in
theorem FillLoop.code_foreigns (s : FillLoop) (k : Word) : ∀ g ∈ Stmt.foreignsOfL (s.code k), g = Mir.copy := by
  intro g hg
  simp only [FillLoop.code, FillLoop.body, Stmt.foreignsOfL, Stmt.foreignsOf, Stmt.foreignsOfL_append,
    List.nil_append, List.append_nil] at hg
  exact s.copies_foreigns _ _ _ g hg

omit [Vspa.Backend.Outs] in
mutual
theorem Stmt.fill_foreigns (F : Facts) : ∀ s : Stmt,
    ∀ g ∈ Stmt.foreignsOfL (s.fill F), g = Mir.copy ∨ g ∈ s.foreignsOf
  | .block b => by
    intro g hg
    unfold Stmt.fill at hg
    split at hg
    · exact .inl (FillLoop.code_foreigns _ _ g hg)
    · simp only [Stmt.foreignsOfL, Stmt.foreignsOf, List.append_nil] at hg ⊢
      exact Stmt.fillL_foreigns F b g hg
  | .cond o a b => by
    intro g hg
    simp only [Stmt.fill, Stmt.foreignsOfL, Stmt.foreignsOf, List.append_nil, List.mem_append] at hg ⊢
    rcases hg with hg | hg
    · exact (Stmt.fillL_foreigns F a g hg).imp id .inl
    · exact (Stmt.fillL_foreigns F b g hg).imp id .inr
  | .loop b => by
    intro g hg
    simp only [Stmt.fill, Stmt.foreignsOfL, Stmt.foreignsOf, List.append_nil] at hg ⊢
    exact Stmt.fillL_foreigns [] b g hg
  | .assign .. | .store .. | .call .. | .exit .. | .ret .. | .abort => fun g hg => by
    simp only [Stmt.fill, Stmt.foreignsOfL, List.append_nil] at hg
    exact .inr hg
theorem Stmt.fillL_foreigns (F : Facts) : ∀ ss : List Stmt,
    ∀ g ∈ Stmt.foreignsOfL (Stmt.fillL F ss), g = Mir.copy ∨ g ∈ Stmt.foreignsOfL ss
  | [] => fun g hg => .inr hg
  | s :: rest => by
    intro g hg
    simp only [Stmt.fillL, Stmt.foreignsOfL_append, Stmt.foreignsOfL, List.mem_append] at hg ⊢
    rcases hg with hg | hg
    · exact (Stmt.fill_foreigns F s g hg).imp id .inl
    · exact (Stmt.fillL_foreigns _ rest g hg).imp id .inr
end

/-- **The pass needs no premise of its own.** Where every C routine of a program is known, every one
of the program after the pass is. -/
theorem fill_foreignsOk {P : Program} (h : ForeignsOk knownKernels P) :
    ForeignsOk knownKernels P.fill := by
  intro f hf g hg
  obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
  revert hg
  refine Fn.keep_cases (C := fun f => g ∈ Stmt.foreignsOfL f.body → _) (h f0 hf0 g) fun _ hg => ?_
  rcases Stmt.fillL_foreigns [] f0.body g hg with rfl | hg
  · exact copy_fok
  · exact h f0 hf0 g hg

end Vspa.Backend.Mir
