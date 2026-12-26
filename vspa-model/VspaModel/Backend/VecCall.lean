/-
`pf_bitrev_sx`, `pf_add_sx` and `pf_mul_sx` as routines that Rattle code calls, as CopybitsCall.lean for
`pf_copybits_sx`: the effects in `knownKernels` are right for `Mir.bitrev`, `Mir.vecAdd` and `Mir.vecMul`
(`bitrev_fok`, `vecAdd_fok`, `vecMul_fok`).
-/
import VspaModel.Backend.CopybitsCall
import VspaModel.Backend.ClauseText

variable [Vspa.Backend.Outs]

namespace Vspa.Backend.Mir

open Vspa.Backend Vspa.Proofs

omit [Vspa.Backend.Outs] in
theorem kernelSym_bitrev : kernelSym bitrevKernel = "pf_bitrev_sx" := rfl
omit [Vspa.Backend.Outs] in
theorem kernelSym_vecAdd : kernelSym addKernel = "pf_add_sx" := rfl
omit [Vspa.Backend.Outs] in
theorem kernelSym_vecMul : kernelSym mulKernel = "pf_mul_sx" := rfl

/-! ## `pf_bitrev_sx` -/

omit [Vspa.Backend.Outs] in
/-- The effect's memory is `Mir.bitrev`'s: `bitrev_mem` (ClauseText.lean) for the effect. -/
theorem bitrevEff_sem (s : St) (y x : Word) (hy : s.a 0 = y >>> 1) (hx : s.a 1 = x >>> 1) (hpre : bitrevPreB [y, x]) :
    (bitrevEff s).mem = applyWrites s.mem (bitrev.sem [y, x] s.mem).2 := by
  have h := bitrev_mem (fun w => readWord s.mem (2 * w)) (bitrevMemW s) y x ((bitrevReq_iff y x).mpr hpre)
    (fun g hg => by
      have := rev10_lt hg
      unfold bitrevMemW
      rw [hy, hx, toNat_shr1, toNat_shr1, if_pos (by omega),
        show y.toNat / 4 + rev10 g - y.toNat / 2 / 2 = rev10 g by omega, rev10_rev10_all g hg,
        show x.toNat / 2 / 2 + g = x.toNat / 4 + g by omega])
    (fun w hw => by
      unfold bitrevMemW
      rw [hy, toNat_shr1, if_neg (by omega)])
  rw [halves_readWord s.mem] at h
  exact h

omit [Vspa.Backend.Outs] in
theorem bitrev_semReads : bitrev.SemReads := by
  refine ⟨fun _ _ _ _ h => h, ?_⟩
  intro args m m' hpre h
  obtain ⟨hc, -, hxe⟩ := hpre
  have hxa := hc.x_align
  rw [toNat_shr1] at hxa
  have h : ∀ a, (args.getD 1 0#32).toNat / 2 ≤ a → a < (args.getD 1 0#32).toNat / 2 + 2048 →
    m a = m' a := fun a h1 h2 => h a ⟨h1, h2⟩
  show (0#32, (List.range 1024).flatMap fun g =>
      wordWrites ((args.headD 0#32).toNat / 2 + 2 * rev10 g) (readWord m ((args.getD 1 0#32).toNat / 2 + 2 * g))) =
    (0#32, (List.range 1024).flatMap fun g =>
      wordWrites ((args.headD 0#32).toNat / 2 + 2 * rev10 g) (readWord m' ((args.getD 1 0#32).toNat / 2 + 2 * g)))
  rw [flatMap_range_congr _ _ _ (fun g hg => by
    have := rev10_lt hg
    rw [readWord_congr m m' _ (by omega) (h _ (by omega) (by omega)) (h _ (by omega) (by omega))])]

omit [Vspa.Backend.Outs] in
theorem bitrev_call_eff (s u : St) (hu : CallPre s u) (y x : Word) (h0 : u.a 0 = y >>> 1)
    (h1 : u.a 1 = x >>> 1) (hpre : bitrevPreB [y, x]) :
    CallEff bitrev [y, x] s (bitrevEff (kentry u)) := by
  rw [kentry_eq u hu.quiet]
  have hm := bitrevEff_sem { u with trap := false, jump := none } y x h0 h1 hpre
  refine ⟨hu.quiet, hu.sp, hu.keeps.rs, ?_, fun h => absurd h (by decide), fun j hj => ?_,
    fun z hz => ?_⟩
  · rw [hm]; show applyWrites u.mem (bitrev.sem [y, x] u.mem).2 = _; rw [hu.mem]
  · show (if j.val ∈ ([] : List Nat) then poison else u.g j) = _
    rw [if_neg (by simp), hu.g8 j hj]
  · show (if z.val ∈ [0, 1, 2] then poison else u.a z) = _
    rw [if_neg (by simp; omega), hu.a10 z (by omega) (a12_ne_ta z hz)]

omit [Vspa.Backend.Outs] in
theorem bitrev_effOk (y x : Word) (hpre : bitrevPreB [y, x]) (s : St) :
    EffOk bitrev bitrevEff [y, x] [y, x] [] s := by
  intro u hu har
  refine ⟨bitrev_call_eff _ u hu y x (har.1 0 (by simp) 0 rfl) (har.1 1 (by simp) 1 rfl) hpre, ?_, ?_⟩ <;>
    (rw [kentry_eq u hu.quiet]; rfl)

omit [Vspa.Backend.Outs] in
theorem knownKernels_bitrev : knownKernels.lookup bitrev.sym = some bitrevEff := by
  simp only [knownKernels, bitrev, kernelSym_sumLo2, kernelSym_copy, kernelSym_copybits, kernelSym_bitrev]; rfl

theorem bitrev_fok : FOk knownKernels bitrev := by
  refine ⟨⟨bitrev_semReads, bitrev_outIn⟩, fun vals hl s hpre _ => ⟨bitrevEff, knownKernels_bitrev, ?_⟩⟩
  match vals, hl with
  | [y, x], _ => exact bitrev_effOk y x hpre s

/-! ## Two sources, word by word -/

omit [Vspa.Backend.Outs] in
/-- The writes of `twoMemW f` for arguments `y x b n`. -/
theorem two_sem_ok (f : Word → Word → Word) (s : St) (y x b n : Word) (hy : s.a 0 = y >>> 1) (hx : s.a 1 = x >>> 1)
    (hb : s.a 2 = b >>> 1) (hn : s.g 0 = n) (hya : y.toNat / 2 % 64 = 0) (hxa : x.toNat / 2 % 64 = 0)
    (hba : b.toNat / 2 % 64 = 0) :
    halves (twoMemW f s) = applyWrites s.mem ((List.range (32 * n.toNat)).flatMap fun g =>
      wordWrites (y.toNat / 2 + 2 * g) (f (readWord s.mem (x.toNat / 2 + 2 * g)) (readWord s.mem (b.toNat / 2 + 2 * g)))) := by
  rw [applyWrites_words _ _ (by omega)]
  funext h
  rw [halves_eq]
  unfold twoMemW
  rw [hy, hx, hb, hn, toNat_shr1, toNat_shr1, toNat_shr1]
  have hrw := congrFun (halves_readWord s.mem) h
  rw [halves_eq] at hrw
  revert hrw
  repeat' split
  all_goals intro hrw
  all_goals first | (exfalso; omega) |
    (rw [show 2 * (x.toNat / 2 / 2 + (h / 2 - y.toNat / 2 / 2)) = x.toNat / 2 + 2 * ((h - y.toNat / 2) / 2) by omega,
      show 2 * (b.toNat / 2 / 2 + (h / 2 - y.toNat / 2 / 2)) = b.toNat / 2 + 2 * ((h - y.toNat / 2) / 2) by omega]) |
    exact hrw

omit [Vspa.Backend.Outs] in
/-- The meaning reads only `twoReads`. -/
theorem two_reads (f : Word → Word → Word) (args : List Word) (m m' : Nat → Half)
    (hxa : (args.getD 1 0#32).toNat / 2 % 64 = 0) (hba : (args.getD 2 0#32).toNat / 2 % 64 = 0)
    (h : ∀ a, twoReads args a → m a = m' a) :
    ((List.range (32 * (args.getD 3 0#32).toNat)).flatMap fun g => wordWrites ((args.headD 0#32).toNat / 2 + 2 * g)
      (f (readWord m ((args.getD 1 0#32).toNat / 2 + 2 * g)) (readWord m ((args.getD 2 0#32).toNat / 2 + 2 * g)))) =
    ((List.range (32 * (args.getD 3 0#32).toNat)).flatMap fun g => wordWrites ((args.headD 0#32).toNat / 2 + 2 * g)
      (f (readWord m' ((args.getD 1 0#32).toNat / 2 + 2 * g)) (readWord m' ((args.getD 2 0#32).toNat / 2 + 2 * g)))) := by
  refine flatMap_range_congr _ _ _ fun g hg => ?_
  rw [readWord_congr m m' _ (by omega) (h _ (.inl ⟨by omega, by omega⟩)) (h _ (.inl ⟨by omega, by omega⟩)),
    readWord_congr m m' ((args.getD 2 0#32).toNat / 2 + 2 * g) (by omega) (h _ (.inr ⟨by omega, by omega⟩))
      (h _ (.inr ⟨by omega, by omega⟩))]

/-! ## `pf_add_sx` -/

omit [Vspa.Backend.Outs] in
theorem vecAdd_sem_ok (s : St) (y x b n : Word) (hy : s.a 0 = y >>> 1) (hx : s.a 1 = x >>> 1) (hb : s.a 2 = b >>> 1)
    (hn : s.g 0 = n) (hpre : vecAddPreB [y, x, b, n]) :
    (vecAddEff s).mem = applyWrites s.mem (vecAdd.sem [y, x, b, n] s.mem).2 := by
  obtain ⟨hc, -⟩ := hpre
  have hya : (y >>> 1).toNat % 64 = 0 := hc.y_align
  have hxa : (x >>> 1).toNat % 64 = 0 := hc.x_align
  have hba : (b >>> 1).toNat % 64 = 0 := hc.a_align
  rw [toNat_shr1] at hya hxa hba
  exact two_sem_ok addWord s y x b n hy hx hb hn hya hxa hba

omit [Vspa.Backend.Outs] in
theorem vecAdd_semReads : vecAdd.SemReads := by
  refine ⟨fun _ _ _ _ h => h, ?_⟩
  intro args m m' hpre h
  obtain ⟨hc, -⟩ := hpre
  have hxa := hc.x_align
  have hba := hc.a_align
  rw [toNat_shr1] at hxa hba
  exact congrArg (Prod.mk 0#32) (two_reads addWord args m m' hxa hba h)

omit [Vspa.Backend.Outs] in
theorem vecAdd_call_eff (s u : St) (hu : CallPre s u) (y x b n : Word) (h0 : u.a 0 = y >>> 1)
    (h1 : u.a 1 = x >>> 1) (h2 : u.a 2 = b >>> 1) (hn : u.g 0 = n) (hpre : vecAddPreB [y, x, b, n]) :
    CallEff vecAdd [y, x, b, n] s (vecAddEff (kentry u)) := by
  rw [kentry_eq u hu.quiet]
  have hm := vecAdd_sem_ok { u with trap := false, jump := none } y x b n h0 h1 h2 hn hpre
  refine ⟨hu.quiet, hu.sp, hu.keeps.rs, ?_, fun h => absurd h (by decide), fun j hj => ?_,
    fun z hz => ?_⟩
  · rw [hm]; show applyWrites u.mem (vecAdd.sem [y, x, b, n] u.mem).2 = _; rw [hu.mem]
  · show (if j.val ∈ ([] : List Nat) then poison else u.g j) = _
    rw [if_neg (by simp), hu.g8 j hj]
  · show (if z.val ∈ [0, 1, 2] then poison else u.a z) = _
    rw [if_neg (by simp; omega), hu.a10 z (by omega) (a12_ne_ta z hz)]

omit [Vspa.Backend.Outs] in
theorem vecAdd_effOk (y x b n : Word) (hpre : vecAddPreB [y, x, b, n]) (s : St) :
    EffOk vecAdd vecAddEff [y, x, b, n] [y, x, b] [n] s := by
  intro u hu har
  refine ⟨vecAdd_call_eff _ u hu y x b n (har.1 0 (by simp) 0 rfl) (har.1 1 (by simp) 1 rfl) (har.1 2 (by simp) 2 rfl)
    (har.2 0 (by simp)) hpre, ?_, ?_⟩ <;> (rw [kentry_eq u hu.quiet]; rfl)

omit [Vspa.Backend.Outs] in
theorem knownKernels_vecAdd : knownKernels.lookup vecAdd.sym = some vecAddEff := by
  simp only [knownKernels, vecAdd, kernelSym_sumLo2, kernelSym_copy, kernelSym_copybits, kernelSym_bitrev,
    kernelSym_vecAdd, kernelSym_vecMul]; rfl

theorem vecAdd_fok : FOk knownKernels vecAdd := by
  refine ⟨⟨vecAdd_semReads, vecAdd_outIn⟩, fun vals hl s hpre _ => ⟨vecAddEff, knownKernels_vecAdd, ?_⟩⟩
  match vals, hl with
  | [y, x, b, n], _ => exact vecAdd_effOk y x b n hpre s

/-! ## `pf_mul_sx` -/

omit [Vspa.Backend.Outs] in
theorem vecMul_sem_ok (s : St) (y x b n : Word) (hy : s.a 0 = y >>> 1) (hx : s.a 1 = x >>> 1) (hb : s.a 2 = b >>> 1)
    (hn : s.g 0 = n) (hpre : vecMulPreB [y, x, b, n]) :
    (vecMulEff s).mem = applyWrites s.mem (vecMul.sem [y, x, b, n] s.mem).2 := by
  obtain ⟨hc, -⟩ := hpre
  have hya : (y >>> 1).toNat % 64 = 0 := hc.y_align
  have hxa : (x >>> 1).toNat % 64 = 0 := hc.x_align
  have hba : (b >>> 1).toNat % 64 = 0 := hc.a_align
  rw [toNat_shr1] at hya hxa hba
  exact two_sem_ok mulWord s y x b n hy hx hb hn hya hxa hba

omit [Vspa.Backend.Outs] in
theorem vecMul_semReads : vecMul.SemReads := by
  refine ⟨fun _ _ _ _ h => h, ?_⟩
  intro args m m' hpre h
  obtain ⟨hc, -⟩ := hpre
  have hxa := hc.x_align
  have hba := hc.a_align
  rw [toNat_shr1] at hxa hba
  exact congrArg (Prod.mk 0#32) (two_reads mulWord args m m' hxa hba h)

omit [Vspa.Backend.Outs] in
theorem vecMul_call_eff (s u : St) (hu : CallPre s u) (y x b n : Word) (h0 : u.a 0 = y >>> 1)
    (h1 : u.a 1 = x >>> 1) (h2 : u.a 2 = b >>> 1) (hn : u.g 0 = n) (hpre : vecMulPreB [y, x, b, n]) :
    CallEff vecMul [y, x, b, n] s (vecMulEff (kentry u)) := by
  rw [kentry_eq u hu.quiet]
  have hm := vecMul_sem_ok { u with trap := false, jump := none } y x b n h0 h1 h2 hn hpre
  refine ⟨hu.quiet, hu.sp, hu.keeps.rs, ?_, fun h => absurd h (by decide), fun j hj => ?_,
    fun z hz => ?_⟩
  · rw [hm]; show applyWrites u.mem (vecMul.sem [y, x, b, n] u.mem).2 = _; rw [hu.mem]
  · show (if j.val ∈ ([] : List Nat) then poison else u.g j) = _
    rw [if_neg (by simp), hu.g8 j hj]
  · show (if z.val ∈ [0, 1, 2] then poison else u.a z) = _
    rw [if_neg (by simp; omega), hu.a10 z (by omega) (a12_ne_ta z hz)]

omit [Vspa.Backend.Outs] in
theorem vecMul_effOk (y x b n : Word) (hpre : vecMulPreB [y, x, b, n]) (s : St) :
    EffOk vecMul vecMulEff [y, x, b, n] [y, x, b] [n] s := by
  intro u hu har
  refine ⟨vecMul_call_eff _ u hu y x b n (har.1 0 (by simp) 0 rfl) (har.1 1 (by simp) 1 rfl) (har.1 2 (by simp) 2 rfl)
    (har.2 0 (by simp)) hpre, ?_, ?_⟩ <;> (rw [kentry_eq u hu.quiet]; rfl)

omit [Vspa.Backend.Outs] in
theorem knownKernels_vecMul : knownKernels.lookup vecMul.sym = some vecMulEff := by
  simp only [knownKernels, vecMul, kernelSym_sumLo2, kernelSym_copy, kernelSym_copybits, kernelSym_bitrev,
    kernelSym_vecAdd, kernelSym_vecMul]; rfl

theorem vecMul_fok : FOk knownKernels vecMul := by
  refine ⟨⟨vecMul_semReads, vecMul_outIn⟩, fun vals hl s hpre _ => ⟨vecMulEff, knownKernels_vecMul, ?_⟩⟩
  match vals, hl with
  | [y, x, b, n], _ => exact vecMul_effOk y x b n hpre s

end Vspa.Backend.Mir
