/-
The first proved kernel contract: `pf_sum_lo2_sx` of timedomain.sx (docs/PROOFS.md).

    // g0 = 2 * sum over the 32 words of (word & 0x7FFF)
    uint32_t pf_sum_lo2_sx(const uint32_t *line)

103 straight-line bundles: 32 scalar loads with a 3-bundle latency, software-pipelined with
the `and`/`add` chain, two `fnop` load shadows, `rts` with two delay slots.
-/
import VspaModel.Proofs.Tactics
import VspaModel.Proofs.Programs.Timedomain

namespace Vspa.Proofs

open Vspa Vspa.Machine Vspa.Proofs.Programs

/-- The spec: twice the sum of the low 15 bits of the 32 words (mod 2³², which never wraps:
see `sumLo2Spec_toNat`). -/
def sumLo2Spec (w : Nat → Word) : Word :=
  let acc := (List.range 32).foldl (fun acc i => acc + (w i &&& 0x7FFF#32)) 0
  acc + acc

/-- The registers the routine writes: `a0` (post-incremented) and `g0 g1 g3 g4 g6`. -/
def sumLo2ClobA : List Nat := [0]
def sumLo2ClobG : List Nat := [0, 1, 3, 4, 6]

/-! A scalar load also puts its whole memory line into the vector load data register. The routine
never commits it, so the run keeps the line's words and unknown flags as two atoms. -/

def lineWs (m : Std.HashMap Nat Word) (ha : Nat) : Array Word :=
  (List.range lineWords).toArray.map fun i => m.getD (ha / lineHalves * lineWords + i) 0#32

def lineUs (m : Std.HashMap Nat Word) (u : Std.HashSet Nat) (ha : Nat) : Array Bool :=
  (List.range lineWords).toArray.map fun i =>
    !m.contains (ha / lineHalves * lineWords + i) || u.contains (ha / lineHalves * lineWords + i)

attribute [local cbv_opaque] lineWs lineUs

theorem memLine_atoms (s : St) (ha : Nat) :
    s.memLine ha = (lineWs s.dmem ha, lineUs s.dmem s.dmemU ha) := rfl

attribute [local cbv_eval] memLine_atoms

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **Contract of `pf_sum_lo2_sx`.** For every program whose decoded text is timedomain.sx
(`timedomain_load`), every fresh machine state whose `a0` holds an even halfword address with
the 64 halfwords after it in range: the routine returns without a fault and leaves in `g0` the
spec over the 32 words at `a0`. -/
theorem sumLo2_contract (p : MProg)
    (hp : (p.code, p.labels, p.loopEnd) = (timedomainCode, timedomainLabels, timedomainLoopEnd))
    (s : St) (hs : Fresh s)
    (ha : (s.a[0]!).toNat % 2 = 0) (hb : (s.a[0]!).toNat + 64 ≤ 2 ^ 32) :
    ∃ t, run p "_pf_sum_lo2_sx" s = .ok t ∧
      t.g[0]! = sumLo2Spec (fun i => s.memWord ((s.a[0]!).toNat / 2 + i)) ∧
      t.dmem = s.dmem ∧ t.dmemU = s.dmemU ∧ kept sumLo2ClobA 20 t.a = kept sumLo2ClobA 20 s.a ∧
      kept sumLo2ClobG 12 t.g = kept sumLo2ClobG 12 s.g ∧ t.sload = [] := by
  obtain ⟨file, bundles, code, labels, loopEnd⟩ := p
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl, rfl⟩ := hp
  suffices h : (run ⟨file, bundles, _, _, _⟩ "_pf_sum_lo2_sx" s).map
      (fun t : St => (t.g[0]!, t.dmem, t.dmemU, kept sumLo2ClobA 20 t.a, kept sumLo2ClobG 12 t.g, t.sload)) =
      .ok (sumLo2Spec (fun i => s.memWord ((s.a[0]!).toNat / 2 + i)), s.dmem, s.dmemU,
        kept sumLo2ClobA 20 s.a, kept sumLo2ClobG 12 s.g, []) by
    obtain ⟨t, h1, h2⟩ := Except.exists_of_map h
    simp only [Prod.mk.injEq] at h2
    exact ⟨t, h1, h2⟩
  rw [run_eq _ _ _ 79 (by rfl), hs.eq]
  generalize hA : s.a[0]! = A at ha hb ⊢
  have ha' : Nat.mod A.toNat 2 = 0 := ha
  simp only [freshSt]
  rw [hA]
  have hmod : ∀ c : Word, c.toNat < 64 →
      Nat.mod (BitVec.toNat (BitVec.add A c)) 2 = Nat.mod c.toNat 2 :=
    fun c hc => addr_mod2 A c ha (by omega)
  have hdiv : ∀ c : Word, c.toNat < 64 → Nat.mod c.toNat 2 = 0 →
      Nat.div (BitVec.toNat (BitVec.add A c)) 2 = Nat.div A.toNat 2 + Nat.div c.toNat 2 :=
    fun c hc he => addr_div2 A c ha (by omega) he
  -- run the 103 bundles; what is left is the fault check of the 32 loads
  conv => lhs; cbv
  simp (config := { maxSteps := 10000000 }) only [hmod, ha', BitVec.toNat_ofFin, Nat.reduceLT]
  -- no fault: finish the run, then name the loaded words
  conv => lhs; cbv
  simp (config := { maxSteps := 10000000 }) only [hdiv, BitVec.toNat_ofFin, Nat.reduceLT]
  rfl

/-- The same for the program `load` makes of timedomain.sx (this step trusts `native_decide`,
via `timedomain_load`). -/
theorem sumLo2_contract_loaded (p : MProg)
    (hl : load "timedomain.sx" timedomainSrc (Vspa.Sx.predefined 16) = .ok p)
    (s : St) (hs : Fresh s)
    (ha : (s.a[0]!).toNat % 2 = 0) (hb : (s.a[0]!).toNat + 64 ≤ 2 ^ 32) :
    ∃ t, run p "_pf_sum_lo2_sx" s = .ok t ∧
      t.g[0]! = sumLo2Spec (fun i => s.memWord ((s.a[0]!).toNat / 2 + i)) ∧
      t.dmem = s.dmem ∧ t.dmemU = s.dmemU ∧ kept sumLo2ClobA 20 t.a = kept sumLo2ClobA 20 s.a ∧
      kept sumLo2ClobG 12 t.g = kept sumLo2ClobG 12 s.g ∧ t.sload = [] := by
  have h := timedomain_load
  rw [hl] at h
  simp only [Except.toOption, Option.map_some, Option.some.injEq] at h
  exact sumLo2_contract p h s hs ha hb

/-! ### What the spec means in numbers -/

/-- The partial sums never wrap: after n words the accumulator is the Nat sum of the low
15 bits. -/
theorem sumLo2_acc_toNat (w : Nat → Word) (n : Nat) (hn : n ≤ 32) :
    ((List.range n).foldl (fun acc i => acc + (w i &&& 0x7FFF#32)) 0).toNat =
      (List.range n).foldl (fun acc i => acc + (w i).toNat % 2 ^ 15) 0 ∧
    (List.range n).foldl (fun acc i => acc + (w i).toNat % 2 ^ 15) 0 ≤ n * (2 ^ 15 - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hm : (w n &&& 0x7FFF#32).toNat = (w n).toNat % 2 ^ 15 := by
      rw [BitVec.toNat_and, show (0x7FFF#32).toNat = 2 ^ 15 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    have hlt : (w n).toNat % 2 ^ 15 < 2 ^ 15 := Nat.mod_lt _ (by decide)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨?_, by omega⟩
    rw [BitVec.toNat_add, h1, hm, Nat.mod_eq_of_lt (by omega)]

/-- `g0` = 2 · Σ (word mod 2^15), exactly. -/
theorem sumLo2Spec_toNat (w : Nat → Word) :
    (sumLo2Spec w).toNat = 2 * (List.range 32).foldl (fun acc i => acc + (w i).toNat % 2 ^ 15) 0 := by
  obtain ⟨h1, h2⟩ := sumLo2_acc_toNat w 32 (by omega)
  simp only [sumLo2Spec]
  rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

end Vspa.Proofs
