/-
`pf_copy_sx` of timedomain.sx, part 2: the prologue, bundles 55–73, run symbolically from the
entry (docs/PROOFS.md). It ends before the first `loop_begin` in the normal form `cpStA0` of
`CopyIter.lean`: lines 0–3 loaded (R0 = line 3), line 4 in flight, the newest S0 snapshot is
line 2, the newest results are lines 1 and 0.
-/
import VspaModel.Proofs.CopyIter

namespace Vspa.Proofs

open Vspa Vspa.Machine Vspa.Proofs.Programs
open Vspa.Arith.Lane (Prec SignMod srcConv wrConv one zero rmad)

/-- `set.Smode S0straight, S1real1, S2zeros` on the mode registers. -/
def smodeCopy (m0 : Array PortMode) : Array PortMode :=
  let m1 := m0.set! 0 { (m0[0]!) with mode := .straight }
  let m2 := m1.set! 1 { (m1[1]!) with mode := .real1 }
  let m3 := m2.set! 2 { (m2[2]!) with mode := .zeros }
  m3.set! 0 { (m3[0]!) with sign := {} }

/-- `cbv` cannot evaluate the string matching of `applySmode` (it overflows the stack); the
result for this instruction, by evaluation in the kernel. -/
@[cbv_eval] theorem applySmode_copy (t : St) :
    applySmode t ["s0straight", "s1real1", "s2zeros"] = .ok { t with mode := smodeCopy t.mode } := by
  rfl

/-- The entry state in normal form: literal register files, VRA and mode registers, an idle AU
pipeline, `a0` = `Y`, `a1` = `X` and `g0` = `G` (the line count). -/
def cpEntry (s : St) (Y X G : Word) : St :=
  { s with
    pc := 55, halted := false, jump := none, loops := [], sload := [], inflight := [], fault := none,
    ops := [], dataReg := none, snaps := #[[], [], []],
    mode := #[s.mode[0]!, ⟨(s.mode[1]!).mode, {}⟩, ⟨(s.mode[2]!).mode, {}⟩],
    a := #[Y, X, s.a[2]!, s.a[3]!, s.a[4]!, s.a[5]!, s.a[6]!, s.a[7]!, s.a[8]!,
           s.a[9]!, s.a[10]!, s.a[11]!, s.a[12]!, s.a[13]!, s.a[14]!, s.a[15]!, s.a[16]!,
           s.a[17]!, s.a[18]!, s.a[19]!],
    g := #[G, s.g[1]!, s.g[2]!, s.g[3]!, s.g[4]!, s.g[5]!, s.g[6]!, s.g[7]!, s.g[8]!,
           s.g[9]!, s.g[10]!, s.g[11]!],
    vra := lit s.vra 256, vraU := lit s.vraU 512 }

/-- The five lines the prologue loads (`X + 64 k`, `k ≤ 4`) are known, with the line addresses
in the form the symbolic run computes them. -/
def CpProK (s : St) (X : Word) : Prop :=
  MemOk s.dmem s.dmemU X.toNat ∧
  MemOk s.dmem s.dmemU (BitVec.add X (BitVec.ofFin ⟨64, by decide⟩)).toNat ∧
  MemOk s.dmem s.dmemU (BitVec.add X (BitVec.ofFin ⟨128, by decide⟩)).toNat ∧
  MemOk s.dmem s.dmemU (BitVec.add X (BitVec.ofFin ⟨192, by decide⟩)).toNat ∧
  MemOk s.dmem s.dmemU (BitVec.add X (BitVec.ofFin ⟨256, by decide⟩)).toNat

/-- `mk_flags` under the premise `CpProK`. -/
macro "cp_flags" : tactic => `(tactic| (
  intro hk
  simp only [CpProK] at hk
  try constructor
  all_goals mk_flags))

/-- The state the prologue leaves at bundle 74 (`X` = a1, `Y` = a0 at entry). -/
structure CpPro (s : St) (Y X G : Word) (m : Nat) (t : St) : Prop where
  pc       : t.pc = 74
  loops    : t.loops = []
  loopCnt  : t.loopCnt = some (Nat.succ m)
  halted   : t.halted = false
  jump     : t.jump = none
  fault    : t.fault = none
  sload    : t.sload = []
  a_size   : t.a.size = 20
  a0       : t.a[0]! = Y
  a1       : t.a[1]! = X + BitVec.ofNat 32 320
  kept_a   : kept [0, 1] 20 t.a = kept [0, 1] 20 s.a
  g_eq     : t.g = #[G, s.g[1]!, s.g[2]!, s.g[3]!, s.g[4]!, s.g[5]!, s.g[6]!, s.g[7]!, s.g[8]!,
                     s.g[9]!, s.g[10]!, s.g[11]!]
  rag      : t.rag = cpRag
  mode     : t.mode = cpMode
  sprec    : t.sprec = cpSprec
  auPrec   : t.auPrec = .single
  vPrec    : (t.vPrec, t.vHist) = (.halfFixed, .const .halfFixed)
  snaps_size : t.snaps.size = 3
  vra_size : t.vra.size = 256
  vraU_size : t.vraU.size = 512
  inflight : ∃ o u, t.inflight = [⟨1, lineOf s.dmem (X + BitVec.ofNat 32 256).toNat, o, u⟩] ∧
    (CpProK s X → UOkN 32 u)
  snaps0   : ∃ U r, t.snaps[0]! = ⟨2, s0Of (lineOf s.dmem (X + BitVec.ofNat 32 128).toNat), U, .halfFixed⟩ :: r ∧
    (CpProK s X → UOkN 64 U)
  snaps1   : ∃ r, t.snaps[1]! = ⟨2, ones, known, .halfFixed⟩ :: r
  snaps2   : ∃ r, t.snaps[2]! = ⟨2, zeros, known, .halfFixed⟩ :: r
  ops      : ∃ U1 U2 r, t.ops =
    ⟨2, rmadOf (s0Of (lineOf s.dmem (X + BitVec.ofNat 32 64).toNat)), .real, .halfFixed, 72, U1⟩ ::
    ⟨4, rmadOf (s0Of (lineOf s.dmem X.toNat)), .real, .halfFixed, 70, U2⟩ :: r ∧
    (CpProK s X → UOkN 64 U1 ∧ UOkN 64 U2)
  r0       : t.vra.toList.take 32 = (List.range 32).map ((lineOf s.dmem (X + BitVec.ofNat 32 192).toNat)[·]!)
  dmem     : t.dmem = s.dmem
  dmemU    : t.dmemU = s.dmemU
  vraU_ok  : CpProK s X → UOk kR0 t.vraU

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **The prologue**, bundles 55–73, for a count `m + 1`. -/
theorem cp_pro (file : String) (bundles : Array Bundle) (s : St) (Y X : Word) (m : Nat)
    (hm : Nat.succ m < 2 ^ 32) :
    OkWith (CpPro s Y X (BitVec.ofFin ⟨Nat.succ m, hm⟩) m)
      (steps (tdProg file bundles) 19 (cpEntry s Y X (BitVec.ofFin ⟨Nat.succ m, hm⟩))) := by
  have h : steps (tdProg file bundles) 19 (cpEntry s Y X (BitVec.ofFin ⟨Nat.succ m, hm⟩)) =
      steps (tdProg file bundles) 19 (cpEntry s Y X (BitVec.ofFin ⟨Nat.succ m, hm⟩)) := rfl
  cases s
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, ⟨_, _, rfl, by cp_flags⟩, ⟨_, _, rfl, by cp_flags⟩, ⟨_, rfl⟩, ⟨_, rfl⟩,
    ⟨_, _, _, rfl, by cp_flags⟩, rfl, rfl, rfl, by cp_flags⟩

end Vspa.Proofs
