/-
The C routines of a program with an entry of its own (docs/BACKEND.md): the proved kernels, and
`complete` beside them.
-/
import VspaModel.Pack.CompletePacked
import VspaModel.Pack.ProgPanic

variable [Vspa.Backend.Outs]

namespace Vspa.Pack.ProgPacked
open Vspa.Backend Vspa.Backend.Mir Vspa.Pack.BlockRun

def entryKernels : List (String × (Backend.St → Backend.St)) := (completeSym, completeEff) :: knownKernels

omit [Vspa.Backend.Outs] in
theorem entryKernels_ok : KsOk entryKernels := by
  intro name eff hk s
  rw [entryKernels, List.lookup_cons] at hk
  split at hk
  · cases hk; exact ⟨fun _ => rfl, fun h => h, rfl, rfl, rfl⟩
  · exact knownKernels_ok name eff hk s

/-- A proved kernel stays one beside `complete`. -/
theorem fok_entry {g : Foreign} (h : FOk knownKernels g) : FOk entryKernels g := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun vals hl s hp hI => ?_⟩
  obtain ⟨eff, he, h3⟩ := h2 vals hl s hp hI
  refine ⟨eff, ?_, h3⟩
  rw [entryKernels, List.lookup_cons]
  split
  · next hh => rw [eq_of_beq hh, show knownKernels.lookup completeSym = none by rfl] at he; cases he
  · exact he

theorem complete_entry : FOk entryKernels Mir.complete := complete_fok rfl

end Vspa.Pack.ProgPacked
