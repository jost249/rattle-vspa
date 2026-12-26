/-
`pf_copybits_sx` as a routine that Rattle code calls: its meaning for MIR (`Mir.copybits`) and the proof that the
effect in `knownKernels` is right for it (`copybits_fok`). As for `pf_copy_sx` in KernelSem.lean to
TranslationKernels.lean.
-/
import VspaModel.Backend.TranslationKernels

variable [Vspa.Backend.Outs]

namespace Vspa.Backend.Mir

open Vspa.Backend Vspa.Proofs

omit [Vspa.Backend.Outs] in
theorem copybits_sem_ok (s : St) (y x n : Word) (hy : s.a 0 = y >>> 1) (hx : s.a 1 = x >>> 1)
    (hn : s.g 0 = n) (hpre : copybitsPreB [y, x, n]) :
    (copybitsEff s).mem = applyWrites s.mem (copybits.sem [y, x, n] s.mem).2 := by
  obtain ⟨hc, hye, hxe⟩ := hpre
  have hya : (y >>> 1).toNat % 64 = 0 := hc.y_align
  have hxa : (x >>> 1).toNat % 64 = 0 := hc.x_align
  rw [toNat_shr1] at hya hxa
  show halves (copybitsMemW s) = applyWrites s.mem ((List.range (32 * n.toNat)).flatMap
    fun g => wordWrites (y.toNat / 2 + 2 * g) (readWord s.mem (x.toNat / 2 + 2 * g)))
  rw [applyWrites_words _ _ (by omega)]
  funext h
  rw [halves_eq]
  unfold copybitsMemW
  rw [hy, hx, hn, toNat_shr1, toNat_shr1]
  have hrw := congrFun (halves_readWord s.mem) h
  rw [halves_eq] at hrw
  revert hrw
  repeat' split
  all_goals intro hrw
  all_goals first | (exfalso; omega) | with_reducible rfl |
    (rw [show 2 * (x.toNat / 2 / 2 + (h / 2 - y.toNat / 2 / 2)) = x.toNat / 2 + 2 * ((h - y.toNat / 2) / 2) by omega]) |
    exact hrw

omit [Vspa.Backend.Outs] in
theorem copybits_semReads : copybits.SemReads := by
  refine ⟨fun _ _ _ _ h => h, ?_⟩
  intro args m m' hpre h
  obtain ⟨hc, -, hxe⟩ := hpre
  have hxa := hc.x_align
  rw [toNat_shr1] at hxa
  have h : ∀ a, (args.getD 1 0#32).toNat / 2 ≤ a → a < (args.getD 1 0#32).toNat / 2 + 64 * (args.getD 2 0#32).toNat →
    m a = m' a := fun a h1 h2 => h a ⟨h1, h2⟩
  show (0#32, (List.range (32 * (args.getD 2 0#32).toNat)).flatMap fun g =>
      wordWrites ((args.headD 0#32).toNat / 2 + 2 * g) (readWord m ((args.getD 1 0#32).toNat / 2 + 2 * g))) =
    (0#32, (List.range (32 * (args.getD 2 0#32).toNat)).flatMap fun g =>
      wordWrites ((args.headD 0#32).toNat / 2 + 2 * g) (readWord m' ((args.getD 1 0#32).toNat / 2 + 2 * g)))
  rw [flatMap_range_congr _ _ _ (fun g hg => by
    rw [readWord_congr m m' _ (by omega) (h _ (by omega) (by omega)) (h _ (by omega) (by omega))])]

omit [Vspa.Backend.Outs] in
theorem copybits_call_eff (s u : St) (hu : CallPre s u) (y x n : Word) (h0 : u.a 0 = y >>> 1)
    (h1 : u.a 1 = x >>> 1) (hn : u.g 0 = n) (hpre : copybitsPreB [y, x, n]) :
    CallEff copybits [y, x, n] s (copybitsEff (kentry u)) := by
  rw [kentry_eq u hu.quiet]
  have hm := copybits_sem_ok { u with trap := false, jump := none } y x n h0 h1 hn hpre
  refine ⟨hu.quiet, hu.sp, hu.keeps.rs, ?_, fun h => absurd h (by decide), fun j hj => ?_,
    fun z hz => ?_⟩
  · rw [hm]; show applyWrites u.mem (copybits.sem [y, x, n] u.mem).2 = _; rw [hu.mem]
  · show (if j.val ∈ ([] : List Nat) then poison else u.g j) = _
    rw [if_neg (by simp), hu.g8 j hj]
  · show (if z.val ∈ [0, 1, 2] then poison else u.a z) = _
    rw [if_neg (by simp; omega), hu.a10 z (by omega) (a12_ne_ta z hz)]

omit [Vspa.Backend.Outs] in
theorem copybits_effOk (y x n : Word) (hpre : copybitsPreB [y, x, n]) (s : St) :
    EffOk copybits copybitsEff [y, x, n] [y, x] [n] s := by
  intro u hu har
  refine ⟨copybits_call_eff _ u hu y x n (har.1 0 (by simp) 0 rfl) (har.1 1 (by simp) 1 rfl)
    (har.2 0 (by simp)) hpre, ?_, ?_⟩ <;> (rw [kentry_eq u hu.quiet]; rfl)

omit [Vspa.Backend.Outs] in
theorem kernelSym_copybits : kernelSym copybitsKernel = "pf_copybits_sx" := rfl

omit [Vspa.Backend.Outs] in
theorem knownKernels_copybits : knownKernels.lookup copybits.sym = some copybitsEff := by
  simp only [knownKernels, copybits, kernelSym_sumLo2, kernelSym_copy, kernelSym_copybits]; rfl

theorem copybits_fok : FOk knownKernels copybits := by
  refine ⟨⟨copybits_semReads, copybits_outIn⟩, fun vals hl s hpre _ => ⟨copybitsEff, knownKernels_copybits, ?_⟩⟩
  match vals, hl with
  | [y, x, n], _ => exact copybits_effOk y x n hpre s

end Vspa.Backend.Mir
