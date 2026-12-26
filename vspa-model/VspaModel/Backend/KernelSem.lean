/-
The kernels' `Mir.Foreign` meanings against their effects (docs/PROOFS.md, "Kernel effects for the backend"):
under the kernel's precondition on the byte arguments, the effect's memory is `applyWrites` of
the meaning's writes, and `pf_sum_lo2_sx`'s `g0` is the meaning's value (`*_sem_ok`); the meaning
reads only its footprint (`*_sem_reads`), so it does not depend on scalar stack slots.
-/
import VspaModel.Backend.Mir
import VspaModel.Backend.KernelPre

namespace Vspa.Backend

open Vspa.Proofs Vspa.Backend.Mir

/-! ## Writes of whole words -/

theorem applyWrites_append (m : Nat → Half) (a b : List (Nat × Half)) :
    applyWrites m (a ++ b) = applyWrites (applyWrites m a) b := by
  simp [applyWrites, List.foldl_append]

theorem halves_eq (f : Nat → Word) (h : Nat) :
    halves f h = if h % 2 = 0 then (f (h / 2)).extractLsb' 0 16 else (f (h / 2)).extractLsb' 16 16 := rfl

/-- `N` words written from the even half-word address `y` on. -/
theorem applyWrites_words (m : Nat → Half) (y : Nat) (hy : y % 2 = 0) (v : Nat → Word) (N : Nat) :
    applyWrites m ((List.range N).flatMap fun g => wordWrites (y + 2 * g) (v g)) =
      fun h => if y ≤ h ∧ h < y + 2 * N then
        (if h % 2 = 0 then (v ((h - y) / 2)).extractLsb' 0 16 else (v ((h - y) / 2)).extractLsb' 16 16)
      else m h := by
  induction N with
  | zero =>
    funext h
    simp only [List.range_zero, List.flatMap_nil, applyWrites, List.foldl_nil]
    split <;> first | rfl | (exfalso; omega)
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, applyWrites_append, ih]
    have e : (y + 2 * N) % 2 = 0 := by omega
    funext h
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, wordWrites, applyWrites,
      List.foldl_cons, List.foldl_nil, updMem, e, Nat.sub_zero]
    repeat' split
    all_goals first | with_reducible rfl | (exfalso; omega) | (rw [show (h - y) / 2 = N by omega])

theorem flatMap_range_congr {α : Type} (N : Nat) (f g : Nat → List α) (h : ∀ i, i < N → f i = g i) :
    (List.range N).flatMap f = (List.range N).flatMap g := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, ih (fun i hi => h i (by omega))]
    simp [h N (by omega)]

theorem toNat_shr1 (x : Word) : (x >>> 1).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem readWord_congr (m m' : Nat → Half) (h : Nat) (he : h % 2 = 0) (h0 : m h = m' h)
    (h1 : m (h + 1) = m' (h + 1)) : readWord m h = readWord m' h := by
  show m (h - h % 2 + 1) ++ m (h - h % 2) = m' (h - h % 2 + 1) ++ m' (h - h % 2)
  rw [show h - h % 2 = h by omega, h0, h1]

/-! ## `pf_sum_lo2_sx` -/

theorem sumLo2_sem_ok (s : St) (q : Word) (ha : s.a 0 = q >>> 1) :
    (sumLo2Eff s).g 0 = (Mir.sumLo2.sem [q] s.mem).1 ∧
    (sumLo2Eff s).mem = applyWrites s.mem (Mir.sumLo2.sem [q] s.mem).2 := by
  refine ⟨?_, rfl⟩
  show sumLo2Spec (fun j => readWord s.mem ((s.a 0).toNat + 2 * j)) =
    sumLo2Spec (fun i => readWord s.mem (q.toNat / 2 + 2 * i))
  rw [ha, toNat_shr1]

theorem sumLo2_sem_reads (q : Word) (hpre : sumLo2PreB [q]) (m m' : Nat → Half)
    (h : ∀ x, sumLo2Reads [q] x → m x = m' x) : Mir.sumLo2.sem [q] m = Mir.sumLo2.sem [q] m' := by
  have hq : q.toNat % 4 = 0 := hpre.1
  have h : ∀ x, q.toNat / 2 ≤ x → x < q.toNat / 2 + 64 → m x = m' x := fun x a b => h x ⟨a, b⟩
  show (sumLo2Spec (fun i => readWord m (q.toNat / 2 + 2 * i)), ([] : List (Nat × Half))) =
    (sumLo2Spec (fun i => readWord m' (q.toNat / 2 + 2 * i)), [])
  rw [sumLo2Spec_congr _ _ (fun i hi => readWord_congr m m' _ (by omega)
    (h _ (by omega) (by omega)) (h _ (by omega) (by omega)))]

/-! ## `pf_copy_sx` -/

theorem copy_sem_ok (s : St) (y x n : Word) (hy : s.a 0 = y >>> 1) (hx : s.a 1 = x >>> 1)
    (hn : s.g 0 = n) (hpre : copyPreB [y, x, n]) :
    (copyEff s).mem = applyWrites s.mem (Mir.copy.sem [y, x, n] s.mem).2 := by
  obtain ⟨hc, hye, hxe⟩ := hpre
  have hya : (y >>> 1).toNat % 64 = 0 := hc.y_align
  have hxa : (x >>> 1).toNat % 64 = 0 := hc.x_align
  rw [toNat_shr1] at hya hxa
  show halves (copyMemW s) = applyWrites s.mem ((List.range (32 * n.toNat)).flatMap
    fun g => wordWrites (y.toNat / 2 + 2 * g) (copyWord (readWord s.mem (x.toNat / 2 + 2 * g))))
  rw [applyWrites_words _ _ (by omega)]
  funext h
  rw [halves_eq]
  unfold copyMemW
  rw [hy, hx, hn, toNat_shr1, toNat_shr1]
  have hrw := congrFun (halves_readWord s.mem) h
  rw [halves_eq] at hrw
  revert hrw
  repeat' split
  all_goals intro hrw
  all_goals first | (exfalso; omega) | with_reducible rfl |
    (rw [show 2 * (x.toNat / 2 / 2 + (h / 2 - y.toNat / 2 / 2)) = x.toNat / 2 + 2 * ((h - y.toNat / 2) / 2) by omega]) |
    exact hrw

theorem copy_sem_reads (y x n : Word) (hpre : copyPreB [y, x, n]) (m m' : Nat → Half)
    (h : ∀ a, copyReads [y, x, n] a → m a = m' a) : Mir.copy.sem [y, x, n] m = Mir.copy.sem [y, x, n] m' := by
  obtain ⟨hc, -, hxe⟩ := hpre
  have hxa : (x >>> 1).toNat % 64 = 0 := hc.x_align
  rw [toNat_shr1] at hxa
  have h : ∀ a, x.toNat / 2 ≤ a → a < x.toNat / 2 + 64 * n.toNat → m a = m' a := fun a h1 h2 => h a ⟨h1, h2⟩
  show (0#32, (List.range (32 * n.toNat)).flatMap
      fun g => wordWrites (y.toNat / 2 + 2 * g) (copyWord (readWord m (x.toNat / 2 + 2 * g)))) =
    (0#32, (List.range (32 * n.toNat)).flatMap
      fun g => wordWrites (y.toNat / 2 + 2 * g) (copyWord (readWord m' (x.toNat / 2 + 2 * g))))
  rw [flatMap_range_congr _ _ _ (fun g hg => by
    rw [readWord_congr m m' _ (by omega) (h _ (by omega) (by omega)) (h _ (by omega) (by omega))])]

end Vspa.Backend
