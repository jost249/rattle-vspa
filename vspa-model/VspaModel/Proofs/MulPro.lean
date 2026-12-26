/-
`pf_mul_sx` of timedomain.sx, part 2: the prologue, bundles 0–20, run symbolically from the
entry (docs/PROOFS.md). It ends before the first `loop_begin` in the normal form `muStA0` of
`MulIter.lean`: X and B lines 0–2 committed, X line 3 lands in bundle 21 and B line 3 in bundle
22; the S0 snapshot the next `rmad` reads is X line 2, the S1 one B line 2; the newest results
are lines 1 and 0.
-/
import VspaModel.Proofs.MulIter

namespace Vspa.Proofs

open Vspa Vspa.Machine Vspa.Proofs.Programs
open Vspa.Arith.Lane (Prec SignMod srcConv wrConv one zero rmad)

/-- `set.Smode S0straight, S1straight, S2zeros` on the mode registers. -/
def smodeMul (m0 : Array PortMode) : Array PortMode :=
  let m1 := m0.set! 0 { (m0[0]!) with mode := .straight }
  let m2 := m1.set! 1 { (m1[1]!) with mode := .straight }
  let m3 := m2.set! 2 { (m2[2]!) with mode := .zeros }
  m3.set! 0 { (m3[0]!) with sign := {} }

/-- `cbv` cannot evaluate the string matching of `applySmode` (it overflows the stack); the
result for this instruction, by evaluation in the kernel. -/
@[cbv_eval] theorem applySmode_mul (t : St) :
    applySmode t ["s0straight", "s1straight", "s2zeros"] = .ok { t with mode := smodeMul t.mode } := by
  rfl

/-- The entry state in normal form: as `cpEntry`, with `a2` = `B`. -/
def muEntry (s : St) (Y X A G : Word) : St :=
  { s with
    pc := 0, halted := false, jump := none, loops := [], sload := [], inflight := [], fault := none,
    ops := [], dataReg := none, snaps := #[[], [], []],
    mode := #[s.mode[0]!, ⟨(s.mode[1]!).mode, {}⟩, ⟨(s.mode[2]!).mode, {}⟩],
    a := #[Y, X, A, s.a[3]!, s.a[4]!, s.a[5]!, s.a[6]!, s.a[7]!, s.a[8]!,
           s.a[9]!, s.a[10]!, s.a[11]!, s.a[12]!, s.a[13]!, s.a[14]!, s.a[15]!, s.a[16]!,
           s.a[17]!, s.a[18]!, s.a[19]!],
    g := #[G, s.g[1]!, s.g[2]!, s.g[3]!, s.g[4]!, s.g[5]!, s.g[6]!, s.g[7]!, s.g[8]!,
           s.g[9]!, s.g[10]!, s.g[11]!],
    vra := lit s.vra 256, vraU := lit s.vraU 512 }

/-- The state the prologue leaves at bundle 21. -/
structure MuPro (s : St) (Y X A G : Word) (m : Nat) (t : St) : Prop where
  pc       : t.pc = 21
  loops    : t.loops = []
  loopCnt  : t.loopCnt = some (Nat.succ m)
  halted   : t.halted = false
  jump     : t.jump = none
  fault    : t.fault = none
  sload    : t.sload = []
  a_size   : t.a.size = 20
  a0       : t.a[0]! = Y
  a1       : t.a[1]! = X + BitVec.ofNat 32 256
  a2       : t.a[2]! = A + BitVec.ofNat 32 256
  kept_a   : kept [0, 1, 2] 20 t.a = kept [0, 1, 2] 20 s.a
  g_eq     : t.g = #[G, s.g[1]!, s.g[2]!, s.g[3]!, s.g[4]!, s.g[5]!, s.g[6]!, s.g[7]!, s.g[8]!,
                     s.g[9]!, s.g[10]!, s.g[11]!]
  rag      : t.rag = muRag
  mode     : t.mode = muMode
  sprec    : t.sprec = cpSprec
  auPrec   : t.auPrec = .single
  vPrec    : (t.vPrec, t.vHist) = (.halfFixed, .const .halfFixed)
  snaps_size : t.snaps.size = 3
  vra_size : t.vra.size = 256
  vraU_size : t.vraU.size = 512
  inflight : ∃ oX uX oA uA, t.inflight =
    [⟨0, lineOf s.dmem (X + BitVec.ofNat 32 192).toNat, oX, uX⟩,
     ⟨1, lineOf s.dmem (A + BitVec.ofNat 32 192).toNat, oA, uA⟩] ∧
    (AdProK s X A → UOkN 32 uX ∧ UOkN 32 uA)
  snaps0   : ∃ U r, t.snaps[0]! = ⟨2, s0Of (lineOf s.dmem (X + BitVec.ofNat 32 128).toNat), U, .halfFixed⟩ :: r ∧
    (AdProK s X A → UOkN 64 U)
  snaps1   : ∃ U r, t.snaps[1]! = ⟨1, s0Of (lineOf s.dmem (A + BitVec.ofNat 32 128).toNat), U, .halfFixed⟩ :: r ∧
    (AdProK s X A → UOkN 64 U)
  snaps2   : ∃ r, t.snaps[2]! = ⟨1, zeros, known, .halfFixed⟩ :: r
  ops      : ∃ U1 U0 r, t.ops =
    ⟨1, mulOf (s0Of (lineOf s.dmem (X + BitVec.ofNat 32 64).toNat))
      (s0Of (lineOf s.dmem (A + BitVec.ofNat 32 64).toNat)), .real, .halfFixed, 20, U1⟩ ::
    ⟨4, mulOf (s0Of (lineOf s.dmem X.toNat)) (s0Of (lineOf s.dmem A.toNat)), .real, .halfFixed, 17, U0⟩ :: r ∧
    (AdProK s X A → UOkN 64 U1 ∧ UOkN 64 U0)
  dmem     : t.dmem = s.dmem
  dmemU    : t.dmemU = s.dmemU
  vraU_ok  : AdProK s X A → UOk kR1 t.vraU

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **The prologue**, bundles 0–20, for a count `m + 1`. -/
theorem mu_pro (file : String) (bundles : Array Bundle) (s : St) (Y X A : Word) (m : Nat)
    (hm : Nat.succ m < 2 ^ 32) :
    OkWith (MuPro s Y X A (BitVec.ofFin ⟨Nat.succ m, hm⟩) m)
      (steps (tdProg file bundles) 21 (muEntry s Y X A (BitVec.ofFin ⟨Nat.succ m, hm⟩))) := by
  have h : steps (tdProg file bundles) 21 (muEntry s Y X A (BitVec.ofFin ⟨Nat.succ m, hm⟩)) =
      steps (tdProg file bundles) 21 (muEntry s Y X A (BitVec.ofFin ⟨Nat.succ m, hm⟩)) := rfl
  cases s
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, ⟨_, _, _, _, rfl, by ad_flags⟩, ⟨_, _, rfl, by ad_flags⟩, ⟨_, _, rfl, by ad_flags⟩, ⟨_, rfl⟩,
    ⟨_, _, _, rfl, by ad_flags⟩, rfl, rfl, by ad_flags⟩

end Vspa.Proofs
