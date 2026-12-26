/-
The output of a kernel's machine code (`outAt`) is where its meaning in the MIR writes (`OutIn`, docs/PROOFS.md, "Inside a kernel").

`execG` asks that every write of the meaning lies in the guarded region. So the output does, and with it every store of the machine code.
-/
import VspaModel.Backend.TranslationStmts

variable [Vspa.Backend.Outs]

namespace Vspa.Backend.Mir
open Vspa.Proofs

omit [Vspa.Backend.Outs] in
/-- Consecutive words from an even address on cover their half-words. -/
theorem words_cover (y N : Nat) (hy : y % 2 = 0) (f : Nat → Word) (x : Nat) (h1 : y ≤ x) (h2 : x < y + 2 * N) :
    ∃ w ∈ (List.range N).flatMap fun g => wordWrites (y + 2 * g) (f g), w.1 = x := by
  refine ⟨if x % 2 = 0 then (x, (f ((x - y) / 2)).extractLsb' 0 16) else (x, (f ((x - y) / 2)).extractLsb' 16 16), ?_, by split <;> rfl⟩
  refine List.mem_flatMap.mpr ⟨(x - y) / 2, List.mem_range.mpr (by omega), ?_⟩
  unfold wordWrites
  split
  · rw [show y + 2 * ((x - y) / 2) - (y + 2 * ((x - y) / 2)) % 2 = x by omega]; exact List.mem_cons_self ..
  · rw [show y + 2 * ((x - y) / 2) - (y + 2 * ((x - y) / 2)) % 2 + 1 = x by omega]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

theorem sumLo2_outIn : OutIn sumLo2 := fun _ _ _ _ u _ _ x h => (outAt_taken (by decide) (by decide) u x h).elim

omit [Vspa.Backend.Outs] in
/-- The four that write `n` lines from their first argument on. -/
theorem lines_cover {y n : Word} {u : St} (f : Nat → Word) (h0 : u.a 0 = y >>> 1) (hn : u.g 0 = n) (hy : (y >>> 1).toNat % 64 = 0) {x : Nat}
    (h : linesH (u.a 0) (u.g 0).toNat x) : ∃ w ∈ (List.range (32 * n.toNat)).flatMap fun g => wordWrites (y.toNat / 2 + 2 * g) (f g), w.1 = x := by
  obtain ⟨h1, h2⟩ := h
  rw [h0, toNat_shr1] at h1
  rw [h0, toNat_shr1, hn] at h2
  rw [toNat_shr1] at hy
  exact words_cover _ _ (by omega) f x h1 (by omega)

theorem copy_outIn : OutIn copy := by
  intro vals hl m hpre u _ har x hx
  match vals, hl with
  | [y, z, n], _ =>
    have har : ArgRegs [y, z] [n] u := har
    exact lines_cover _ (har.1 0 (by simp) 0 rfl) (har.2 0 (by simp)) hpre.1.y_align hx

theorem copybits_outIn : OutIn copybits := by
  intro vals hl m hpre u _ har x hx
  match vals, hl with
  | [y, z, n], _ =>
    have har : ArgRegs [y, z] [n] u := har
    exact lines_cover _ (har.1 0 (by simp) 0 rfl) (har.2 0 (by simp)) hpre.1.y_align hx

theorem vecAdd_outIn : OutIn vecAdd := by
  intro vals hl m hpre u _ har x hx
  match vals, hl with
  | [y, z, b, n], _ =>
    have har : ArgRegs [y, z, b] [n] u := har
    exact lines_cover _ (har.1 0 (by simp) 0 rfl) (har.2 0 (by simp)) hpre.1.y_align hx

theorem vecMul_outIn : OutIn vecMul := by
  intro vals hl m hpre u _ har x hx
  match vals, hl with
  | [y, z, b, n], _ =>
    have har : ArgRegs [y, z, b] [n] u := har
    exact lines_cover _ (har.1 0 (by simp) 0 rfl) (har.2 0 (by simp)) hpre.1.y_align hx

omit [Vspa.Backend.Outs] in
/-- The same with the words in the order of `rev10`. -/
theorem rev_cover (y : Nat) (hy : y % 2 = 0) (f : Nat → Word) (x : Nat) (h1 : y ≤ x) (h2 : x < y + 2 * 1024) :
    ∃ w ∈ (List.range 1024).flatMap fun g => wordWrites (y + 2 * rev10 g) (f g), w.1 = x := by
  obtain ⟨w, hw, hx⟩ := words_cover y 1024 hy (fun g => f (rev10 g)) x h1 h2
  obtain ⟨g, hg, hw⟩ := List.mem_flatMap.mp hw
  have hg := List.mem_range.mp hg
  refine ⟨w, List.mem_flatMap.mpr ⟨rev10 g, List.mem_range.mpr (rev10_lt_all g hg), ?_⟩, hx⟩
  rw [rev10_rev10_all g hg]; exact hw

/-- `rev10` is its own inverse, so every word of the output is written. -/
theorem bitrev_outIn : OutIn bitrev := by
  intro vals hl m hpre u _ har x hx
  match vals, hl with
  | [y, z], _ =>
    have har : ArgRegs [y, z] [] u := har
    have h0 : u.a 0 = y >>> 1 := har.1 0 (by simp) 0 rfl
    obtain ⟨h1, h2⟩ : linesH (u.a 0) 32 x := hx
    have hy : (y >>> 1).toNat % 2048 = 0 := hpre.1.a_align
    rw [h0, toNat_shr1] at h1 h2
    rw [toNat_shr1] at hy
    have key := rev_cover (y.toNat / 2) (by omega) (fun g => readWord m (z.toNat / 2 + 2 * g)) x h1 (by omega)
    simp only [bitrev, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero]
    exact key

end Vspa.Backend.Mir
