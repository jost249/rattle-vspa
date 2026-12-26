/-
Kernel calls in a chain (docs/PROOFS.md, "After another routine"): a `rest` kernel, a scalar gap
(`ScalarStep`, `Gap.lean`), and any kernel after it. The gap keeps what `AuReady` reads (V's
records only grow older, S-mode and S-precision registers are untouched), so `AuRest` of the
first kernel gives `AuReady` at the second one. `Fresh` at the second call is the caller's to
give: the gap leaves the control state free.
-/
import VspaModel.Proofs.Kernel
import VspaModel.Proofs.Gap

namespace Vspa.Proofs

open Vspa Vspa.Machine

/-- A gap keeps `AuReady`: ages grow, kinds, modes and precisions stay. -/
theorem Gap.ready {F : Nat → Prop} {n : Nat} {s t : St} (g : Gap F n s t) (h : AuReady s) : AuReady t := by
  refine ⟨?_, by rw [g.mode]; exact h.mode_size, by rw [g.mode]; exact h.sign1, by rw [g.mode]; exact h.sign2,
    by rw [g.sprec]; exact h.sprec_size⟩
  rw [g.ops]
  rcases h.ops with h0 | ⟨o, r, h0, hk⟩
  · left; rw [h0]; rfl
  · right; rw [h0]; exact ⟨_, _, rfl, hk⟩

theorem ScalarStep.ready {F : Nat → Prop} {s t : St} (g : ScalarStep F s t) (h : AuReady s) : AuReady t :=
  let ⟨_, g⟩ := g; g.ready h

/-- **Two kernel calls with a scalar gap.** `k1` meets its spec and leaves `AuRest`; the caller
runs scalar code (`ScalarStep F`) to a state `u` that is `Fresh` and meets `k2.pre`; then `k2`
meets its spec on `u`, whatever AU records `k1` left. -/
theorem KernelSpec.chain (k1 k2 : KernelSpec) (h1 : k1.Holds) (hr : k1.rest = true) (h2 : k2.Holds)
    (p1 p2 : MProg) (hp1 : (p1.code, p1.labels, p1.loopEnd) = (k1.code, k1.labels, k1.loopEnd))
    (hp2 : (p2.code, p2.labels, p2.loopEnd) = (k2.code, k2.labels, k2.loopEnd))
    (s : St) (hs : Fresh s) (hidle : k1.idle = true → AuReady s) (hpre : k1.pre s.view) :
    ∃ t1, run p1 k1.entry s = .ok t1 ∧ k1.post s.view t1.view ∧
      ∀ (F : Nat → Prop) (u : St), ScalarStep F t1 u → Fresh u → k2.pre u.view →
        ∃ t2, run p2 k2.entry u = .ok t2 ∧ k2.post u.view t2.view ∧
          kept k2.clobA 20 t2.a = kept k2.clobA 20 u.a ∧ kept k2.clobG 12 t2.g = kept k2.clobG 12 u.g ∧
          t2.sload = [] ∧ (k2.rest = true → AuRest t2) := by
  obtain ⟨t1, hrun1, hpost1, -, -, -, hrest1⟩ := h1 p1 hp1 s hs hidle hpre
  refine ⟨t1, hrun1, hpost1, fun F u hg hu hpre2 => ?_⟩
  exact h2 p2 hp2 u hu (fun _ => hg.ready (hrest1 hr).ready) hpre2

/-- `sumLo2Spec` reads only its first 32 words. -/
theorem sumLo2Spec_congr (f h : Nat → Word) (e : ∀ i, i < 32 → f i = h i) : sumLo2Spec f = sumLo2Spec h := by
  have key : ∀ l : List Nat, (∀ i, i ∈ l → f i = h i) → ∀ acc : Word,
      l.foldl (fun acc i => acc + (f i &&& 0x7FFF#32)) acc = l.foldl (fun acc i => acc + (h i &&& 0x7FFF#32)) acc := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons a l ih =>
      intro hl acc
      simp only [List.foldl_cons]
      rw [hl a (List.mem_cons_self ..)]
      exact ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) _
  unfold sumLo2Spec
  rw [key (List.range 32) (fun i hi => e i (List.mem_range.mp hi)) 0]

end Vspa.Proofs
