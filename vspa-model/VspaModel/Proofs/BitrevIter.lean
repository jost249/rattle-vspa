/-
The second proved kernel contract: `pf_bitrev_sx` of bitrev.sx (docs/PROOFS.md), the first one
with hardware loops.

    void pf_bitrev_sx(uint32_t *dst, const uint32_t *src);   // dst[bitrev10(i)] = src[i]

Shape of the run (1164 bundles):
* prologue, bundles 0–7: `set.br`, the first line load, `set.loop 32, 5`, `set.rot`, and the
  first bundle of the outer loop (`ld.normal R0; loop_begin`);
* outer loop, 32 iterations of bundles 8, 9, 10 (the 1-bundle inner loop, 32 times), 11 and,
  except after the last one, 7 again: 36 bundles, the last iteration 35;
* epilogue, bundles 12–16: `nop; nop; rts; fnop; fnop`.

The proof runs one outer iteration symbolically (`iter_run`) from a normal form whose data
(pointers, latch, line, DMEM, the rest of the VRA) are variables, and glues the iterations with
`iterate`. Caveat (docs/RULES.md T9): the 1-bundle inner loop ends 1 bundle before the end of
the outer loop, which ISA 03g §4.17.5 rule 7 calls non-deterministic. The model executes hardware
loops by address, as the ISS does; the contract is about the model, and silicon may differ.
-/
import VspaModel.Proofs.Ror
import VspaModel.Proofs.BitrevArith
import VspaModel.Proofs.Flags
import VspaModel.Proofs.Programs.Bitrev

namespace Vspa.Proofs

open Vspa Vspa.Machine Vspa.Proofs.Programs

/-! ## Parity, decided during symbolic execution

Every `st.w.br` checks that its address is even. In the normal form a0 is `p + p` and the latch
`2 * l`, so these rewrites settle the checks while `cbv` runs (otherwise each check leaves an
undecided `if` holding a copy of the state). -/

@[cbv_eval] theorem mod2_brAddr (c a : Nat) : Nat.mod (brAddr c a) 2 = Nat.mod a 2 := brAddr_mod2 c a

@[cbv_eval] theorem mod2_two_mul (x : Nat) : Nat.mod (Nat.mul 2 x) 2 = 0 := by
  show 2 * x % 2 = 0; omega

@[cbv_eval] theorem mod2_toNat_add_self (x : Word) : Nat.mod (BitVec.toNat (BitVec.add x x)) 2 = 0 := by
  show (x + x).toNat % 2 = 0
  rw [BitVec.toNat_add]; rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 32)]; omega

@[cbv_eval] theorem mod2_toNat_add_self_lit (x : Word) (c : Fin (2 ^ 32)) :
    Nat.mod (BitVec.toNat (BitVec.add (BitVec.add x x) (BitVec.ofFin c))) 2 = Nat.mod c.val 2 := by
  show (x + x + BitVec.ofFin c).toNat % 2 = c.val % 2
  rw [BitVec.toNat_add, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 32)]
  simp only [BitVec.toNat_ofFin]
  rw [Nat.add_mod (_ % _), Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 32)]
  omega

/-- A result `r` that is `.ok t` with `P t`. -/
def OkWith (P : St → Prop) (r : M St) : Prop := ∃ t, r = .ok t ∧ P t

/-! ## One outer iteration -/

/-- The normal form at bundle 8 of an outer iteration: control constants, literal register
files and VRA; pointers `P` (a0) and `Q` (a1), the latch `L` of the bit-reversal unit, the
DMEM and the rest of the state are free. `left` is the outer loop's remaining iterations. -/
def iterSt (t : St) (P Q : Word) (B : Std.HashMap Nat (Nat × Nat)) (L : Nat) (left : Nat) : St :=
  { t with
    pc := 8, halted := false, jump := none, fault := none, loops := [⟨7, 11, left⟩],
    inflight := [], sload := [],
    rot := some "r0r1r2",
    a := #[P + P, Q, BitVec.ofFin 2, t.a[3]!, t.a[4]!, t.a[5]!, t.a[6]!, t.a[7]!, t.a[8]!, t.a[9]!, t.a[10]!,
           t.a[11]!, t.a[12]!, t.a[13]!, t.a[14]!, t.a[15]!, t.a[16]!, t.a[17]!, t.a[18]!, t.a[19]!],
    br := B.insert 0 (5, 2 * L),
    rag := #[t.rag[0]!, t.rag[1]!, t.rag[2]!, t.rag[3]!, ({} : Rag)],
    snaps := #[t.snaps[0]!, t.snaps[1]!, t.snaps[2]!],
    vra := lit t.vra 256, vraU := lit t.vraU 512 }

/-- The DMEM word address of store `j` of an iteration, as the machine computes it: the first
store uses the latch, store j + 1 the mirrored a0 of store j. -/
def runKey (P : Word) (L : Nat) : Nat → Nat
  | 0 => L / 2
  | 1 => brAddr 5 P.toNat / 2
  | j + 2 => brAddr 5 (P + BitVec.ofNat 32 (2 * (j + 1))).toNat / 2

/-- What one iteration from `iterSt t P Q B L left` leaves. -/
structure IterPost (t : St) (P Q : Word) (L left : Nat) (t' : St) : Prop where
  pc       : t'.pc = if 1 < left then 8 else 12
  loops    : t'.loops = if 1 < left then [⟨7, 11, left - 1⟩] else []
  halted   : t'.halted = false
  jump     : t'.jump = none
  inflight : t'.inflight = []
  sload    : t'.sload = []
  rot      : t'.rot = some "r0r1r2"
  a_size   : t'.a.size = 20
  a0       : t'.a[0]! = P + BitVec.ofNat 32 64
  a1       : t'.a[1]! = Q + BitVec.ofNat 32 64
  a2       : t'.a[2]! = BitVec.ofFin 2
  rag_size : t'.rag.size = 5
  rag4     : t'.rag[4]! = {}
  snaps_size : t'.snaps.size = 3
  vra_size : t'.vra.size = 256
  vraU_size : t'.vraU.size = 512
  br       : ∃ B' : Std.HashMap Nat (Nat × Nat), t'.br = B'.insert 0 (5, brAddr 5 (P + BitVec.ofNat 32 62).toNat)
  fault    : t'.fault = none
  dmem     : t'.dmem = insChain t.dmem (runKey P L) (fun j => t.vra[j]!) 32
  /-- The next source line is in R0 (when the loop goes on). -/
  r0       : 1 < left → t'.vra.toList.take 32 =
               (List.range 32).map (fun j => t.dmem.getD (Q.toNat / 64 * 32 + j) 0#32)
  /-- The routine writes no `g` register and no `a` register but `a0`–`a2`. -/
  g_eq     : t'.g = t.g
  kept_a   : kept [0, 1, 2] 20 t'.a = kept [0, 1, 2] 20 t.a
  /-- Known flags: the stores take their flags from R0 (halves 0–63), so a known R0 erases the
  stored words from the unknown set; … -/
  dmemU    : KnownA 64 t.vraU → t'.dmemU = ersChain t.dmemU (runKey P L) 32
  /-- … and the next line, loaded from `Q` before any store, brings its flags into R0. -/
  vraU_ok  : 1 < left → MemOk t.dmem t.dmemU Q.toNat → UOkN 64 t'.vraU

/-- The machine program of bitrev.sx (only `code`, `labels`, `loopEnd` matter). -/
def bitrevProg (file : String) (bundles : Array Bundle) : MProg :=
  ⟨file, bundles, bitrevCode, bitrevLabels, bitrevLoopEnd⟩

/-- The `dmemU` field: the parity checks of the store addresses as in `dmem`, then the flag
atoms of R0 rewritten to `false`. -/
macro "br_flags" : tactic => `(tactic| (
  intro hk
  simp only [KnownA] at hk
  try dsimp only
  try simp only [mod2_brAddr, mod2_toNat_add_self_lit, mod2_toNat_add_self, mod2_two_mul, decide_true,
    Bool.false_eq_true, if_false]
  simp (disch := decide) only [hk, Bool.false_eq_true, Bool.or_false, Bool.false_or, ↓reduceIte]
  rfl))

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **One outer iteration**, run symbolically: 34 bundles (8, 9, 32 × 10) for any `left`, then
bundle 11 and, if the loop goes on, bundle 7. -/
theorem iter_run (file : String) (bundles : Array Bundle) (t : St) (P Q : Word)
    (B : Std.HashMap Nat (Nat × Nat)) (L left : Nat) (hleft : 0 < left)
 :
    OkWith (IterPost t (P + P) Q (2 * L) left)
      (steps (bitrevProg file bundles) (if 1 < left then 36 else 35) (iterSt t P Q B L left)) := by
  by_cases hl : 1 < left
  · obtain ⟨m, rfl⟩ : ∃ m, left = m + 2 := ⟨left - 2, by omega⟩
    have h : steps (bitrevProg file bundles) 36 (iterSt t P Q B L (m+2)) = steps (bitrevProg file bundles) 36 (iterSt t P Q B L (m+2)) := rfl
    conv at h => rhs; cbv
    rw [if_pos hl]
    refine ⟨_, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      simp only [mod2_brAddr, mod2_toNat_add_self_lit, mod2_toNat_add_self, mod2_two_mul, decide_true,
        Bool.false_eq_true, if_false]
      rfl
    · intro _; rfl
    · rfl
    · rfl
    · br_flags
    · intro _; mk_flags
  · obtain rfl : left = 1 := by omega
    have h : steps (bitrevProg file bundles) 35 (iterSt t P Q B L 1) = steps (bitrevProg file bundles) 35 (iterSt t P Q B L 1) := rfl
    conv at h => rhs; cbv
    rw [if_neg hl]
    refine ⟨_, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      simp only [mod2_brAddr, mod2_toNat_add_self_lit, mod2_toNat_add_self, mod2_two_mul, decide_true,
        Bool.false_eq_true, if_false]
      rfl
    · intro h; exact absurd h hl
    · rfl
    · rfl
    · br_flags
    · intro h; exact absurd h hl

end Vspa.Proofs
