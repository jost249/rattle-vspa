/-
Proofs that the selected sequences implement the word operators on the scalar VCPU model
(`Backend.Scalar`), for all register values (docs/BACKEND.md). Each theorem starts from a
`Quiet` state (nothing in flight) and names the scratch registers that must differ.

* `binary_ok`, `binary_frame`, `binary_quiet`: every `Words.Binary` operator (15).
* `unary_ok`: zero and sign extension from 8, 16, 32 bits.
* `load8_ok`, `load16_ok`, `load32_ok`, `store8_ok`, `store16_ok`, `store32_ok`: accesses at a
  Rattle byte address; `byteView`, `half_bytes`, `readWord_bytes` give the bytes MIR sees
  (byte `b` is byte `b % 2` of half-word `b / 2`, little-endian).
* `if_ok`: compare-and-branch for every condition with a `jmp` form, delay slots included.

The model itself is checked against the ISS by `tests/backend` (vspa-isel-test).
-/
import VspaModel.Backend.Isel
import Std.Tactic.BVDecide

namespace Vspa.Backend

set_option linter.unusedSimpArgs false

/-! ## Arithmetic and tests -/

theorem binary_ok (op : Binary) (d x y tmp : G) (s : St) (hq : s.Quiet) (ht : tmp ≠ d) (hx : tmp ≠ x)
    (hc : CanApply op (s.g y)) :
    (runOps (selBinary op d x y tmp) s).g d = apply op (s.g x) (s.g y) := by
  obtain ⟨hp, hf⟩ := hq
  cases op <;>
    simp [selBinary, selTest, nops, runOps, step, exec, age, St.write, upd, hp, hf, Alu.eval,
      Alu.latency, apply, Cond.holds, CanApply] at hc ⊢ <;>
    (try split) <;> simp_all [bit, upd, Ne.symm hx]

theorem binary_frame (op : Binary) (d x y tmp r : G) (s : St) (hq : s.Quiet) (hr : r ≠ d)
    (hr' : r ≠ tmp) :
    (runOps (selBinary op d x y tmp) s).g r = s.g r := by
  obtain ⟨hp, hf⟩ := hq
  cases op <;>
    simp [selBinary, selTest, nops, runOps, step, exec, age, St.write, upd, hp, hf, Alu.eval,
      Alu.latency, apply, Cond.holds] <;>
    (try split) <;> simp_all [upd]

theorem binary_quiet (op : Binary) (d x y tmp : G) (s : St) (hq : s.Quiet) :
    (runOps (selBinary op d x y tmp) s).Quiet ∧ (runOps (selBinary op d x y tmp) s).mem = s.mem ∧
    (runOps (selBinary op d x y tmp) s).a = s.a := by
  obtain ⟨hp, hf⟩ := hq
  cases op <;>
    simp [St.Quiet, selBinary, selTest, nops, runOps, step, exec, age, St.write, upd, hp, hf,
      Alu.eval, Alu.latency, apply, Cond.holds] <;>
    (try split) <;> simp_all [upd]

theorem sext8 (v : BitVec 32) : (v <<< 24).sshiftRight 24 = (v.setWidth 8).signExtend 32 := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp [BitVec.getElem_sshiftRight, BitVec.getElem_signExtend, BitVec.msb_eq_getLsbD_last]
  by_cases h : i < 8 <;> simp [h]
  · rw [dif_pos (by omega)]; simp [BitVec.getLsbD_eq_getElem hi]
  · intro h'; omega

theorem sext16 (v : BitVec 32) : (v <<< 16).sshiftRight 16 = (v.setWidth 16).signExtend 32 := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp [BitVec.getElem_sshiftRight, BitVec.getElem_signExtend, BitVec.msb_eq_getLsbD_last]
  by_cases h : i < 16 <;> simp [h]
  · rw [dif_pos (by omega)]; simp [BitVec.getLsbD_eq_getElem hi]
  · intro h'; omega

theorem unary_ok (op : Unary) (d x : G) (s : St) (hq : s.Quiet) :
    (runOps (selUnary op d x) s).g d = applyUnary op (s.g x) := by
  obtain ⟨hp, hf⟩ := hq
  cases op with
  | zeroExtend w =>
    cases w <;>
      simp [selUnary, runOps, step, exec, age, St.write, upd, hp, hf, Alu.eval, Alu.latency,
        applyUnary, Width.bits] <;> bv_decide
  | signExtendFrom w =>
    cases w
    · simp [selUnary, runOps, step, exec, age, St.write, upd, hp, hf, Alu.eval, Alu.latency,
        applyUnary, Width.bits]
      exact sext8 _
    · simp [selUnary, runOps, step, exec, age, St.write, upd, hp, hf, Alu.eval, Alu.latency,
        applyUnary, Width.bits]
      exact sext16 _
    · simp [selUnary, runOps, step, exec, age, St.write, upd, hp, hf, Alu.eval, Alu.latency,
        applyUnary, Width.bits]

/-! ## Memory at Rattle byte addresses -/

/-- The MIR byte at byte address `b`: byte `b % 2` (0 low, 1 high) of half-word `b / 2`. -/
def byteView (m : Nat → Half) (b : Nat) : BitVec 8 := (m (b / 2)).extractLsb' (8 * (b % 2)) 8

theorem half_split (h : BitVec 16) : h = h.extractLsb' 8 8 ++ h.extractLsb' 0 8 := by bv_decide

theorem half_bytes (m : Nat → Half) (p : Nat) (hp : p % 2 = 0) :
    m (p / 2) = byteView m (p + 1) ++ byteView m p := by
  have h1 : (p + 1) / 2 = p / 2 := by omega
  have h2 : (p + 1) % 2 = 1 := by omega
  simp only [byteView, h1, h2, hp]
  exact half_split _

theorem readWord_bytes (m : Nat → Half) (p : Nat) (hp : p % 4 = 0) :
    readWord m (p / 2) =
      byteView m (p + 3) ++ byteView m (p + 2) ++ byteView m (p + 1) ++ byteView m p := by
  have e : p / 2 - p / 2 % 2 = p / 2 := by omega
  have h3 : (p + 3) / 2 = p / 2 + 1 := by omega
  have h2 : (p + 2) / 2 = p / 2 + 1 := by omega
  have h1 : (p + 1) / 2 = p / 2 := by omega
  simp only [readWord, byteView, e, h3, h2, h1, (by omega : (p + 3) % 2 = 1),
    (by omega : (p + 2) % 2 = 0), (by omega : (p + 1) % 2 = 1), (by omega : p % 2 = 0)]
  generalize m (p / 2 + 1) = a
  generalize m (p / 2) = b
  delta Vspa.Half at a b
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c1 : i < 8 <;> by_cases c2 : i < 16 <;> by_cases c3 : i < 24 <;>
    simp [c1, c2, c3] <;> (try omega) <;> (repeat' split) <;> simp_all [BitVec.getLsbD_eq_getElem, Nat.sub_sub] <;> (try (rw [decide_eq_true (by omega)]; simp)) <;> (try omega) <;> (try (congr 1; omega))

theorem bits255 : ∀ i (hi : i < 32), (255#32)[i] = decide (i < 8) := by
  intro i hi
  rw [BitVec.getElem_eq_testBit_toNat]
  have : ∀ j, j < 32 → Nat.testBit 255 j = decide (j < 8) := by decide
  simpa using this i hi

theorem pick_byte (h : Half) (k : Nat) (hk : k < 2) :
    (h.setWidth 32 >>> (k <<< 3 % 32)) &&& 255#32 = (h.extractLsb' (8 * k) 8).setWidth 32 := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp <;>
  · apply BitVec.eq_of_getElem_eq; intro i hi
    simp [BitVec.getElem_and, BitVec.getElem_setWidth, BitVec.getLsbD_extractLsb', bits255 i hi]
    by_cases h8 : i < 8 <;> simp [h8]
    all_goals (try intro _); all_goals (try omega)

/-- **The byte → half-word conversion is exact for every 32-bit byte address** (the hazard is a
signed or partial conversion): `selAddress` shifts the *whole* address
logically, so the address register gets `⌊p / 2⌋` with no range premise; there is no sign to
get wrong because no pass converts a partial (offset or stepped) address. A later pass that
keeps half-word addresses across a loop must keep this, or prove its pointers stay below 2^31. -/
theorem selAddress_exact (p tmp : G) (ta' : A) (s : St) (hq : s.Quiet) :
    ((runOps (selAddress p tmp ta') s).a ta').toNat = (s.g p).toNat / 2 := by
  obtain ⟨hp, hf⟩ := hq
  simp [selAddress, runOps, step, exec, age, St.write, upd, hp, hf, Alu.eval, Alu.latency,
    Nat.shiftRight_eq_div_pow]

theorem load8_ok (d p tmp : G) (ta : A) (s : St) (hq : s.Quiet) (ht : tmp ≠ d) (hp' : tmp ≠ p) :
    (runOps (selLoad .bits8 d p tmp ta) s).g d = (byteView s.mem (s.g p).toNat).setWidth 32 := by
  obtain ⟨hp, hf⟩ := hq
  simp [selLoad, selAddress, runOps, step, exec, age, St.write, upd, hp, hf, Alu.eval,
    Alu.latency, St.addr, half_mod, byteView, ht, hp', Ne.symm ht, Ne.symm hp', Nat.shiftRight_eq_div_pow]
  exact pick_byte _ _ (Nat.mod_lt _ (by decide))

/-- With `p % 4 = 0` the word is the four MIR bytes at `p` (`readWord_bytes`). -/
theorem load32_ok (d p tmp : G) (ta : A) (s : St) (hq : s.Quiet) :
    (runOps (selLoad .bits32 d p tmp ta) s).g d = readWord s.mem ((s.g p).toNat / 2) := by
  obtain ⟨hp, hf⟩ := hq
  simp [selLoad, selAddress, nops, runOps, step, exec, age, St.write, upd, hp, hf, Alu.eval,
    Alu.latency, St.addr, half_mod, Nat.shiftRight_eq_div_pow]

/-- With `p % 2 = 0` the half-word is the two MIR bytes at `p` (`half_bytes`). -/
theorem load16_ok (d p tmp : G) (ta : A) (s : St) (hq : s.Quiet) :
    (runOps (selLoad .bits16 d p tmp ta) s).g d = (s.mem ((s.g p).toNat / 2)).setWidth 32 := by
  obtain ⟨hp, hf⟩ := hq
  simp [selLoad, selAddress, nops, runOps, step, exec, age, St.write, upd, hp, hf, Alu.eval,
    Alu.latency, St.addr, half_mod, Nat.shiftRight_eq_div_pow]

/-- Half-word `h` with its byte `k` (0 low, 1 high) replaced by the low byte of `v`. -/
def setByte (h : Half) (k : Nat) (v : Word) : Half :=
  let b := v.setWidth 16 &&& 0x00FF#16
  if k = 0 then (h &&& 0xFF00#16) ||| b else (h &&& 0x00FF#16) ||| (b <<< 8)

theorem merge_byte (h : BitVec 16) (w : BitVec 32) (k : Nat) (hk : k < 2) :
    (h &&& ~~~(255#16 <<< (k <<< 3 % 32)) ||| (w.setWidth 16 &&& 255#16) <<< (k <<< 3 % 32)) =
      setByte h k w := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · simp only [setByte, if_pos rfl, show (0 : Nat) <<< 3 % 32 = 0 from rfl]
    delta Vspa.Half Vspa.Word; bv_decide
  · simp only [setByte, if_neg (by decide : (1 : Nat) ≠ 0), show (1 : Nat) <<< 3 % 32 = 8 from rfl]
    delta Vspa.Half Vspa.Word; bv_decide

/-- The read-modify-write of an 8-bit store changes only its byte of the half-word. -/
theorem store8_ok (p v tmp tmp2 tmp3 : G) (ta : A) (s : St) (hq : s.Quiet)
    (h1 : tmp ≠ p) (h4 : tmp ≠ v) (h5 : tmp2 ≠ v) (h6 : tmp3 ≠ v)
    (h7 : tmp ≠ tmp2) (h8 : tmp ≠ tmp3) (h9 : tmp2 ≠ tmp3) :
    (runOps (selStore .bits8 p v tmp tmp2 tmp3 ta) s).mem =
      updMem s.mem ((s.g p).toNat / 2)
        (setByte (s.mem ((s.g p).toNat / 2)) ((s.g p).toNat % 2) (s.g v)) := by
  obtain ⟨hp, hf⟩ := hq
  simp [selStore, selAddress, nops, runOps, step, exec, age, St.write, upd, hp, hf, Alu.eval,
    Alu.latency, St.addr, half_mod, Nat.shiftRight_eq_div_pow, h1, h4, h5, h6, h7, h8, h9, Ne.symm h1,
    Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7, Ne.symm h8, Ne.symm h9]
  congr 1
  exact merge_byte _ _ _ (Nat.mod_lt _ (by decide))

theorem store16_ok (p v tmp : G) (ta : A) (s : St) (hq : s.Quiet) (h1 : tmp ≠ v) :
    (runOps (selStore .bits16 p v tmp tmp tmp ta) s).mem =
      updMem s.mem ((s.g p).toNat / 2) ((s.g v).setWidth 16) := by
  obtain ⟨hp, hf⟩ := hq
  simp [selStore, selAddress, runOps, step, exec, age, St.write, upd, hp, hf, Alu.eval,
    Alu.latency, St.addr, half_mod, Nat.shiftRight_eq_div_pow, Ne.symm h1]

theorem store32_ok (p v tmp : G) (ta : A) (s : St) (hq : s.Quiet) (h1 : tmp ≠ v) :
    (runOps (selStore .bits32 p v tmp tmp tmp ta) s).mem =
      writeWord s.mem ((s.g p).toNat / 2) (s.g v) := by
  obtain ⟨hp, hf⟩ := hq
  simp [selStore, selAddress, runOps, step, exec, age, St.write, upd, hp, hf, Alu.eval,
    Alu.latency, St.addr, half_mod, Nat.shiftRight_eq_div_pow, Ne.symm h1]

/-! ## Control -/

theorem negJmp_holds (c n : Cond) (h : c.negJmp = some n) (x y : Word) :
    n.holds x y = !c.holds x y := by
  delta Vspa.Word at x y
  cases c <;> simp [Cond.negJmp] at h <;> subst h <;>
    simp [Cond.holds, bne, BitVec.slt, BitVec.sle, BitVec.ult, BitVec.ule] <;>
    (cases h1 : decide (x.toInt < y.toInt) <;> cases h2 : decide (y.toInt < x.toInt) <;>
     cases h3 : decide (x.toNat < y.toNat) <;> cases h4 : decide (y.toNat < x.toNat) <;>
     simp_all <;> omega)

/-- `if c(x, y) then d := 1 else d := 2`, run with jumps and delay slots from op 0. -/
theorem if_ok (c : Cond) (hc : c ≠ .mi) (x y d : G) (s : St) (hq : s.Quiet) (hj : s.jump = none)
    (hpc : s.pc = 0) (htr : s.trap = false) :
    (run ((selIf c x y [.mvi d 1#32] [.mvi d 2#32] 0).getD []).toArray 12 s).g d =
      if c.holds (s.g x) (s.g y) then 1#32 else 2#32 := by
  obtain ⟨hp, hf⟩ := hq
  obtain ⟨n, hn0⟩ : ∃ n, c.negJmp = some n := by cases c <;> simp_all [Cond.negJmp]
  have hn := negJmp_holds c n hn0 (s.g x) (s.g y)
  cases hh : c.holds (s.g x) (s.g y) <;> rw [hh] at hn <;>
    simp [selIf, hn0, run, advance, step, exec, age, St.write, upd, hp, hf, hj, hpc, hn, htr]

end Vspa.Backend
