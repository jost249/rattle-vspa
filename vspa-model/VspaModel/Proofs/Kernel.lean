/-
Kernel contracts at the call interface (docs/PROOFS.md §"Kernels at the ABI", docs/BACKEND.md).

The backend calls a vector kernel as a leaf `asm fn` with `jsr` and gets control back by its
`rts`. What the call site may assume is a `KernelSpec`:

* the arguments: pointers in `a0 … a(nA-1)`, integers in `g0 … g(nG-1)` (§4.1), and the
  precondition `pre` reads nothing else (registers above the arguments, VRA, AU state are
  whatever the caller left: `Fresh` only fixes control state and array sizes);
* the result: `post` relates the caller's view before and after (result registers, memory);
* the frame: every `a`/`g` register not in `clobA`/`clobG` is unchanged, and the clobber lists
  are caller-saved (`a0`–`a11`, `g0`–`g7`), so the callee-saved set `a12`–`a19`, `g8`–`g11` is
  kept (`KernelSpec.callee_saved`);
* the return: `run` ends with `.ok` only after the routine's `rts` and its two delay slots
  (`Machine.run`), without a fault, and the state is quiet: no scalar load is still in flight
  (`t.sload = []`), so no `a`/`g` register changes after the return. `sload` is the model's
  only kind of delayed register write; vector loads and AU results land in the VRA, the data
  register and V, which the caller's view does not contain.

`sp` and the hardware return stack are not part of the machine model: no machine instruction
reads or writes them, so a kernel keeps both by construction; the bridge to the backend's
scalar model (`Backend/Scalar.lean`, which has `sp` and `rs`) states this as the kernel call's
effect.
-/
import VspaModel.Proofs.SumLo2
import VspaModel.Proofs.Bitrev
import VspaModel.Proofs.CopyFree
import VspaModel.Proofs.AddFree
import VspaModel.Proofs.MulFree

namespace Vspa.Proofs

open Vspa Vspa.Machine Vspa.Proofs.Programs

/-- What a caller sees of a machine state: the `a`/`g` registers, DMEM by word address
(halfword address / 2), and each DMEM word's unknown flag (`St.memWordU`, docs/PROOFS.md
"Known outputs"; the scalar side has no unknown words, hence the default). -/
structure View where
  a    : Nat → Word
  g    : Nat → Word
  mem  : Nat → Word
  memU : Nat → Bool := fun _ => false

def _root_.Vspa.Machine.St.view (s : St) : View :=
  ⟨fun i => s.a[i]!, fun i => s.g[i]!, s.memWord, s.memWordU⟩

/-- The callee-saved registers of NXP's C convention (docs/BACKEND.md). -/
def calleeSavedA : List Nat := [12, 13, 14, 15, 16, 17, 18, 19]
def calleeSavedG : List Nat := [8, 9, 10, 11]

/-- A kernel at the call interface. `code`, `labels`, `loopEnd` identify the decoded program
(as in every contract, linked to the source text by `*_load`). -/
structure KernelSpec where
  code    : Array (List Instr)
  labels  : List (String × Nat)
  loopEnd : List (Nat × Nat)
  entry   : String
  /-- Number of pointer arguments (`a0 …`) and integer arguments (`g0 …`). -/
  nA      : Nat
  nG      : Nat
  /-- The registers the kernel may change. -/
  clobA   : List Nat
  clobG   : List Nat
  pre     : View → Prop
  /-- Caller's view at the call, caller's view after the return. -/
  post    : View → View → Prop
  args_ok : nA ≤ 6 ∧ nG ≤ 6
  /-- The kernel changes only caller-saved registers. -/
  clob_ok : (clobA.all (· < 12) && clobG.all (· < 8)) = true
  /-- The precondition reads only the arguments and memory (with its unknown flags). -/
  pre_args : ∀ v w : View, (∀ i, i < nA → v.a i = w.a i) → (∀ i, i < nG → v.g i = w.g i) →
    v.mem = w.mem → v.memU = w.memU → pre v → pre w
  /-- The kernel reads AU records at entry (`AuReady`): its first `rd`/`rmad`/`wr` run before
  its own records exist, and `wr.straight` of a caller's `cmad` record faults. -/
  idle    : Bool := false
  /-- The kernel leaves `AuRest` (control state at rest, `AuReady`), so an `idle` kernel may
  follow it. -/
  rest    : Bool := false

/-- The kernel meets its spec: for every program with its decoded text and every entry state
(`Fresh`: control state at rest, array sizes architectural; `AuReady` for an `idle` kernel)
whose view meets `pre`, the routine returns without a fault, `post` holds, every register
outside the clobber lists is kept, no register write is still in flight (`sload = []`), and a
`rest` kernel leaves `AuRest`. -/
def KernelSpec.Holds (k : KernelSpec) : Prop :=
  ∀ p : MProg, (p.code, p.labels, p.loopEnd) = (k.code, k.labels, k.loopEnd) →
  ∀ s : St, Fresh s → (k.idle = true → AuReady s) → k.pre s.view →
  ∃ t, run p k.entry s = .ok t ∧ k.post s.view t.view ∧
    kept k.clobA 20 t.a = kept k.clobA 20 s.a ∧ kept k.clobG 12 t.g = kept k.clobG 12 s.g ∧
    t.sload = [] ∧ (k.rest = true → AuRest t)

/-- Every register outside the clobber lists is kept. -/
theorem KernelSpec.keeps {k : KernelSpec} {s t : St}
    (ha : kept k.clobA 20 t.a = kept k.clobA 20 s.a) (hg : kept k.clobG 12 t.g = kept k.clobG 12 s.g) :
    (∀ i, i < 20 → i ∉ k.clobA → t.view.a i = s.view.a i) ∧
    (∀ i, i < 12 → i ∉ k.clobG → t.view.g i = s.view.g i) :=
  ⟨fun i hi hc => kept_get ha i hi hc, fun i hi hc => kept_get hg i hi hc⟩

/-- … in particular the callee-saved registers `a12`–`a19`, `g8`–`g11`. -/
theorem KernelSpec.callee_saved {k : KernelSpec} {s t : St}
    (ha : kept k.clobA 20 t.a = kept k.clobA 20 s.a) (hg : kept k.clobG 12 t.g = kept k.clobG 12 s.g) :
    (∀ i, i ∈ calleeSavedA → t.view.a i = s.view.a i) ∧
    (∀ i, i ∈ calleeSavedG → t.view.g i = s.view.g i) := by
  have hc := k.clob_ok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hka, hkg⟩ := KernelSpec.keeps ha hg
  refine ⟨fun i hi => hka i ?_ ?_, fun i hi => hkg i ?_ ?_⟩
  · simp [calleeSavedA] at hi; omega
  · intro hm; have := hc.1 i hm; simp [calleeSavedA] at hi; omega
  · simp [calleeSavedG] at hi; omega
  · intro hm; have := hc.2 i hm; simp [calleeSavedG] at hi; omega

/-! ## `pf_sum_lo2_sx` -/

/-- `uint32_t pf_sum_lo2_sx(const uint32_t *line)`: `a0` = line (halfword address). -/
def sumLo2Kernel : KernelSpec where
  code := timedomainCode
  labels := timedomainLabels
  loopEnd := timedomainLoopEnd
  entry := "_pf_sum_lo2_sx"
  nA := 1
  nG := 0
  clobA := sumLo2ClobA
  clobG := sumLo2ClobG
  pre v := (v.a 0).toNat % 2 = 0 ∧ (v.a 0).toNat + 64 ≤ 2 ^ 32
  post v w := w.g 0 = sumLo2Spec (fun i => v.mem ((v.a 0).toNat / 2 + i)) ∧ w.mem = v.mem ∧ w.memU = v.memU
  args_ok := by decide
  clob_ok := by decide
  pre_args := fun v w ha _ _ _ h => by rw [← ha 0 (by decide)]; exact h

theorem sumLo2Kernel_holds : sumLo2Kernel.Holds := by
  intro p hp s hs _ hpre
  obtain ⟨t, hrun, hg0, hd, hdu, ha, hg, hq⟩ := sumLo2_contract p hp s hs hpre.1 hpre.2
  refine ⟨t, hrun, ⟨hg0, ?_, ?_⟩, ha, hg, hq, fun h => absurd h (by decide)⟩
  case refine_2 =>
    funext w
    show t.memWordU w = s.memWordU w
    unfold St.memWordU
    rw [hd, hdu]
  funext w
  show t.dmem.getD w 0#32 = s.dmem.getD w 0#32
  rw [hd]

/-! ## `pf_bitrev_sx` -/

/-- `void pf_bitrev_sx(uint32_t *dst, const uint32_t *src)`: `a0` = dst, `a1` = src (halfword
addresses). -/
def bitrevKernel : KernelSpec where
  code := bitrevCode
  labels := bitrevLabels
  loopEnd := bitrevLoopEnd
  entry := "_pf_bitrev_sx"
  nA := 2
  nG := 0
  clobA := bitrevClobA
  clobG := []
  pre v := Pre (v.a 0) (v.a 1)
  -- With the known-flag part: if the 1024 source words are known, the dst words are known and
  -- every other flag is kept.
  post v w :=
    (∀ g, g < 1024 → w.mem ((v.a 0).toNat / 2 + rev10 g) = v.mem ((v.a 1).toNat / 2 + g)) ∧
    (∀ x, (x < (v.a 0).toNat / 2 ∨ (v.a 0).toNat / 2 + 1024 ≤ x) → w.mem x = v.mem x) ∧
    (BrKnown (v.a 1) v.memU →
      (∀ g, g < 1024 → w.memU ((v.a 0).toNat / 2 + rev10 g) = false) ∧
      (∀ x, (x < (v.a 0).toNat / 2 ∨ (v.a 0).toNat / 2 + 1024 ≤ x) → w.memU x = v.memU x))
  args_ok := by decide
  clob_ok := by decide
  pre_args := fun v w ha _ _ _ h => by rw [← ha 0 (by decide), ← ha 1 (by decide)]; exact h

theorem bitrevKernel_holds : bitrevKernel.Holds := by
  intro p hp s hs _ hpre
  obtain ⟨t, hrun, hmap, hrest, ha, hg, hq, hU⟩ := bitrev_contract p hp s hs hpre
  exact ⟨t, hrun, ⟨hmap, hrest, hU⟩, ha, hg, hq, fun h => absurd h (by decide)⟩

/-! ## `pf_copy_sx` -/

/-- `void pf_copy_sx(uint32_t *Y, const uint32_t *X, unsigned n)`: `a0` = Y, `a1` = X (halfword
addresses), `g0` = n lines. -/
def copyKernel : KernelSpec where
  code := timedomainCode
  labels := timedomainLabels
  loopEnd := timedomainLoopEnd
  entry := "_pf_copy_sx"
  nA := 2
  nG := 1
  clobA := [0, 1]
  clobG := []
  pre v := CpPre (v.a 1) (v.a 0) (v.g 0).toNat
  -- With the known-flag part: if the words copy reads (the `32 (n + 5)` words from X, five
  -- lines past the last copied one) are known, Y is known and every other flag is kept.
  post v w :=
    (∀ g, g < 32 * (v.g 0).toNat → w.mem ((v.a 0).toNat / 2 + g) = copyWord (v.mem ((v.a 1).toNat / 2 + g))) ∧
    (∀ x, (x < (v.a 0).toNat / 2 ∨ (v.a 0).toNat / 2 + 32 * (v.g 0).toNat ≤ x) → w.mem x = v.mem x) ∧
    (CpKnown (v.a 1) (v.g 0).toNat v.memU →
      (∀ g, g < 32 * (v.g 0).toNat → w.memU ((v.a 0).toNat / 2 + g) = false) ∧
      (∀ x, (x < (v.a 0).toNat / 2 ∨ (v.a 0).toNat / 2 + 32 * (v.g 0).toNat ≤ x) → w.memU x = v.memU x))
  args_ok := by decide
  clob_ok := by decide
  pre_args := fun v w ha hg _ _ h => by
    rw [← ha 0 (by decide), ← ha 1 (by decide), ← hg 0 (by decide)]; exact h
  idle := true
  rest := true

theorem copyKernel_holds : copyKernel.Holds := by
  intro p hp s hs hidle hpre
  obtain ⟨t, hrun, hmap, hrest, ha, hg, hq, -, -, hr, hU⟩ := copy_ready p hp s hs (hidle rfl) hpre
  exact ⟨t, hrun, ⟨hmap, hrest, hU⟩, ha, hg, hq, fun _ => hr⟩

/-! ## `pf_add_sx` -/

/-- `void pf_add_sx(uint32_t *Y, const uint32_t *X, const uint32_t *A, unsigned n)`: `a0` = Y,
`a1` = X, `a2` = A (halfword addresses), `g0` = n lines. -/
def addKernel : KernelSpec where
  code := timedomainCode
  labels := timedomainLabels
  loopEnd := timedomainLoopEnd
  entry := "_pf_add_sx"
  nA := 3
  nG := 1
  clobA := [0, 1, 2]
  clobG := []
  pre v := AdPre (v.a 1) (v.a 2) (v.a 0) (v.g 0).toNat
  post v w :=
    (∀ g, g < 32 * (v.g 0).toNat → w.mem ((v.a 0).toNat / 2 + g) =
      addWord (v.mem ((v.a 1).toNat / 2 + g)) (v.mem ((v.a 2).toNat / 2 + g))) ∧
    (∀ x, (x < (v.a 0).toNat / 2 ∨ (v.a 0).toNat / 2 + 32 * (v.g 0).toNat ≤ x) → w.mem x = v.mem x) ∧
    -- With the known-flag part: if the `n + 4` lines it reads from X and from A are known, Y is
    -- known and every other flag is kept.
    (AdKnown (v.a 1) (v.a 2) (v.g 0).toNat v.memU →
      (∀ g, g < 32 * (v.g 0).toNat → w.memU ((v.a 0).toNat / 2 + g) = false) ∧
      (∀ x, (x < (v.a 0).toNat / 2 ∨ (v.a 0).toNat / 2 + 32 * (v.g 0).toNat ≤ x) → w.memU x = v.memU x))
  args_ok := by decide
  clob_ok := by decide
  pre_args := fun v w ha hg _ _ h => by
    rw [← ha 0 (by decide), ← ha 1 (by decide), ← ha 2 (by decide), ← hg 0 (by decide)]; exact h
  idle := true
  rest := true

theorem addKernel_holds : addKernel.Holds := by
  intro p hp s hs hidle hpre
  obtain ⟨t, hrun, hmap, hrest, ha, hg, hq, -, -, hr, hU⟩ := add_ready p hp s hs (hidle rfl) hpre
  exact ⟨t, hrun, ⟨hmap, hrest, hU⟩, ha, hg, hq, fun _ => hr⟩

/-! ## `pf_mul_sx` -/

/-- `void pf_mul_sx(uint32_t *Y, const uint32_t *X, const uint32_t *B, unsigned n)`: `a0` = Y,
`a1` = X, `a2` = B (halfword addresses), `g0` = n lines. -/
def mulKernel : KernelSpec where
  code := timedomainCode
  labels := timedomainLabels
  loopEnd := timedomainLoopEnd
  entry := "_pf_mul_sx"
  nA := 3
  nG := 1
  clobA := [0, 1, 2]
  clobG := []
  pre v := MuPre (v.a 1) (v.a 2) (v.a 0) (v.g 0).toNat
  post v w :=
    (∀ g, g < 32 * (v.g 0).toNat → w.mem ((v.a 0).toNat / 2 + g) =
      mulWord (v.mem ((v.a 1).toNat / 2 + g)) (v.mem ((v.a 2).toNat / 2 + g))) ∧
    (∀ x, (x < (v.a 0).toNat / 2 ∨ (v.a 0).toNat / 2 + 32 * (v.g 0).toNat ≤ x) → w.mem x = v.mem x) ∧
    -- With the known-flag part: if the `n + 4` lines it reads from X and from B are known, Y is
    -- known and every other flag is kept.
    (AdKnown (v.a 1) (v.a 2) (v.g 0).toNat v.memU →
      (∀ g, g < 32 * (v.g 0).toNat → w.memU ((v.a 0).toNat / 2 + g) = false) ∧
      (∀ x, (x < (v.a 0).toNat / 2 ∨ (v.a 0).toNat / 2 + 32 * (v.g 0).toNat ≤ x) → w.memU x = v.memU x))
  args_ok := by decide
  clob_ok := by decide
  pre_args := fun v w ha hg _ _ h => by
    rw [← ha 0 (by decide), ← ha 1 (by decide), ← ha 2 (by decide), ← hg 0 (by decide)]; exact h
  idle := true
  rest := true

theorem mulKernel_holds : mulKernel.Holds := by
  intro p hp s hs hidle hpre
  obtain ⟨t, hrun, hmap, hrest, ha, hg, hq, -, -, hr, hU⟩ := mul_ready p hp s hs (hidle rfl) hpre
  exact ⟨t, hrun, ⟨hmap, hrest, hU⟩, ha, hg, hq, fun _ => hr⟩

end Vspa.Proofs
