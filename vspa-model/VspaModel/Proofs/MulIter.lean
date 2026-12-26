/-
`pf_mul_sx` of timedomain.sx, part 1: the three bundles of the software-pipelined loop, each
run symbolically from a normal form of the AU pipeline (docs/PROOFS.md, as for `pf_add_sx` in
`AddIter.lean`).

    // Y = hfx(X * B), lane by lane.
    void pf_mul_sx(uint32_t *Y, const uint32_t *X, const uint32_t *B, unsigned n)

The loop body is three bundles, laid out as in `pf_add_sx`:

* 21 `ld.laddr [a1]+1; ld.normal R0; wr.straight; loop_begin`
* 22 `ld.laddr [a2]+1; ld.normal R1; rd S0`
* 23 `st.laddr [a0]+1; rd S1; rd S2; rmad; loop_end`

The only differences from `pf_add_sx` are the ports: S1 reads R1 (the B line) with
`S1straight` and S2 gives zeros (`S2zeros`), so `rmad` computes `X · B + 0`. In the normal forms
the S1 snapshot list therefore carries the variable lanes and the S2 list the constant `zeros`
(the reverse of `pf_add_sx`, where S1 is `ones` and S2 the A line).
-/
import VspaModel.Proofs.AddIter

namespace Vspa.Proofs

open Vspa Vspa.Machine Vspa.Proofs.Programs
open Vspa.Arith.Lane (Prec SignMod srcConv wrConv one zero rmad)

-- The `set.loop` guard stays symbolic (see `CopyIter.lean`).
attribute [local cbv_opaque] loopOver

/-- The RAG settings of `pf_mul_sx` (rS0 → R0, rS1 → R1, rS2 → R3, rV → R2, rSt → R2). -/
def muRag : Array Rag := #[{ ptr := 0 }, { ptr := 64 }, { ptr := 192 }, { ptr := 128 }, { ptr := 2 }]
/-- `set.Smode S0straight, S1straight, S2zeros`. -/
def muMode : Array PortMode := #[{ mode := .straight }, { mode := .straight }, { mode := .zeros }]

/-- `rmad` with S0 = `V`, S1 = `S` and S2 = 0. -/
def mulOf (V S : Lanes) : Lanes := ((List.range 64).map fun k => rmad V[k]! S[k]! zero).toArray

/-! ## The normal form at bundle 21 (`ld.laddr [a1]`, `ld.normal R0`, `wr.straight`, `loop_begin`) -/

/-- `P`, `Q`, `R` = a0 (Y), a1 (X), a2 (B); `LX` lands now, `LA` next bundle; `V` the S0
snapshot the next `rmad` reads, `S` the S1 one (the B line); `W1`, `W0` the newest results (`W0` is written
to R2 now). -/
def muStA (t : St) (P Q R : Word) (LX LA : Array Word) (oX oA : Nat) (uX uA : Array Bool)
    (V S W1 W0 : Lanes) (U Us U1 U0 : Array Bool) (l1 l0 : Nat) (r0 r1 r2 : List Snap) (ro : List OpRes)
    (left : Nat) : St :=
  { t with
    pc := 21, halted := false, jump := none, fault := none,
    loops := [⟨21, 23, left⟩],
    inflight := [⟨0, LX, oX, uX⟩, ⟨1, LA, oA, uA⟩], sload := [],
    a := #[P, Q, R, t.a[3]!, t.a[4]!, t.a[5]!, t.a[6]!, t.a[7]!, t.a[8]!, t.a[9]!, t.a[10]!,
           t.a[11]!, t.a[12]!, t.a[13]!, t.a[14]!, t.a[15]!, t.a[16]!, t.a[17]!, t.a[18]!, t.a[19]!],
    rag := muRag, sprec := cpSprec, auPrec := .single, vPrec := .halfFixed,
    vHist := .const .halfFixed, mode := muMode,
    snaps := #[⟨2, V, U, .halfFixed⟩ :: r0, ⟨1, S, Us, .halfFixed⟩ :: r1,
               ⟨1, zeros, known, .halfFixed⟩ :: r2],
    ops := ⟨1, W1, .real, .halfFixed, l1, U1⟩ :: ⟨4, W0, .real, .halfFixed, l0, U0⟩ :: ro,
    vra := lit t.vra 256, vraU := lit t.vraU 512 }

/-- What bundle 21 leaves: X line `Q` in flight, R0 = `LX`, R2 written from `W0`. -/
structure MuPostA (t : St) (P Q R : Word) (LX LA : Array Word) (oA : Nat) (uA : Array Bool)
    (V S W1 W0 : Lanes) (U Us U1 : Array Bool) (l1 : Nat) (left : Nat) (uX U0 : Array Bool) (t' : St) : Prop where
  pc       : t'.pc = 22
  loops    : t'.loops = [⟨21, 23, left⟩]
  halted   : t'.halted = false
  jump     : t'.jump = none
  fault    : t'.fault = none
  sload    : t'.sload = []
  a_size   : t'.a.size = 20
  a0       : t'.a[0]! = P
  a1       : t'.a[1]! = Q + BitVec.ofNat 32 64
  a2       : t'.a[2]! = R
  kept_a   : kept [0, 1, 2] 20 t'.a = kept [0, 1, 2] 20 t.a
  g_eq     : t'.g = t.g
  rag      : t'.rag = muRag
  mode     : t'.mode = muMode
  sprec    : t'.sprec = cpSprec
  auPrec   : t'.auPrec = .single
  vPrec    : (t'.vPrec, t'.vHist) = (.halfFixed, .const .halfFixed)
  snaps_size : t'.snaps.size = 3
  vra_size : t'.vra.size = 256
  vraU_size : t'.vraU.size = 512
  inflight : ∃ u, t'.inflight = [⟨0, LA, oA, uA⟩, ⟨2, lineOf t.dmem Q.toNat, Q.toNat % 64, u⟩] ∧
    u = ((List.range 32).map fun j => mwU t.dmem t.dmemU (lineKey Q.toNat j)).toArray
  snaps0   : ∃ r, t'.snaps[0]! = ⟨3, V, U, .halfFixed⟩ :: r
  snaps1   : ∃ r, t'.snaps[1]! = ⟨2, S, Us, .halfFixed⟩ :: r
  snaps2   : ∃ r, t'.snaps[2]! = ⟨2, zeros, known, .halfFixed⟩ :: r
  ops      : ∃ r, t'.ops = ⟨2, W1, .real, .halfFixed, l1, U1⟩ :: r
  r0       : t'.vra.toList.take 32 = (List.range 32).map (LX[·]!)
  r2       : (t'.vra.toList.drop 64).take 32 = (List.range 32).map (fun j => wrOf (t.vra[64 + j]!) W0 j)
  dmem     : t'.dmem = t.dmem
  vraU_ok  : KnownU kR1 t.vraU → KnownL uX → KnownA 64 U0 → UOk kAd t'.vraU
  dmemU    : t'.dmemU = t.dmemU

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **Bundle 21** inside the loop (its `loop_begin` finds the loop's frame). -/
theorem mu_a (file : String) (bundles : Array Bundle) (t : St) (P Q R : Word) (LX LA : Array Word)
    (oX oA : Nat) (uX uA : Array Bool) (V S W1 W0 : Lanes) (U Us U1 U0 : Array Bool) (l1 l0 : Nat)
    (r0 r1 r2 : List Snap) (ro : List OpRes) (left : Nat) :
    OkWith (MuPostA t P Q R LX LA oA uA V S W1 W0 U Us U1 l1 left uX U0)
      (steps (tdProg file bundles) 1
        (muStA t P Q R LX LA oX oA uX uA V S W1 W0 U Us U1 U0 l1 l0 r0 r1 r2 ro left)) := by
  have h : steps (tdProg file bundles) 1
        (muStA t P Q R LX LA oX oA uX uA V S W1 W0 U Us U1 U0 l1 l0 r0 r1 r2 ro left) =
      steps (tdProg file bundles) 1
        (muStA t P Q R LX LA oX oA uX uA V S W1 W0 U Us U1 U0 l1 l0 r0 r1 r2 ro left) := rfl
  cases t
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl, rfl, by mk_flags, rfl⟩

/-- Bundle 21 of the first iteration: no loop frame yet, the count from `set.loop g0, 3`. -/
def muStA0 (t : St) (P Q R : Word) (LX LA : Array Word) (oX oA : Nat) (uX uA : Array Bool)
    (V S W1 W0 : Lanes) (U Us U1 U0 : Array Bool) (l1 l0 : Nat) (r0 r1 r2 : List Snap) (ro : List OpRes)
    (m : Nat) : St :=
  { muStA t P Q R LX LA oX oA uX uA V S W1 W0 U Us U1 U0 l1 l0 r0 r1 r2 ro 0 with
    loops := [], loopCnt := some (Nat.succ m) }

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **Bundle 21 of the first iteration**: its `loop_begin` enters the loop with `m + 1`
iterations. -/
theorem mu_a0 (file : String) (bundles : Array Bundle) (t : St) (P Q R : Word) (LX LA : Array Word)
    (oX oA : Nat) (uX uA : Array Bool) (V S W1 W0 : Lanes) (U Us U1 U0 : Array Bool) (l1 l0 : Nat)
    (r0 r1 r2 : List Snap) (ro : List OpRes) (m : Nat) (hc : Nat.succ m ≤ 65536) :
    OkWith (MuPostA t P Q R LX LA oA uA V S W1 W0 U Us U1 l1 (Nat.succ m) uX U0)
      (steps (tdProg file bundles) 1
        (muStA0 t P Q R LX LA oX oA uX uA V S W1 W0 U Us U1 U0 l1 l0 r0 r1 r2 ro m)) := by
  have h : steps (tdProg file bundles) 1
        (muStA0 t P Q R LX LA oX oA uX uA V S W1 W0 U Us U1 U0 l1 l0 r0 r1 r2 ro m) =
      steps (tdProg file bundles) 1
        (muStA0 t P Q R LX LA oX oA uX uA V S W1 W0 U Us U1 U0 l1 l0 r0 r1 r2 ro m) := rfl
  have hb : loopOver (Nat.succ m) = false := by simp only [loopOver, decide_eq_false_iff_not]; omega
  cases t
  conv at h => rhs; cbv
  simp only [hb] at h
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl, rfl, by mk_flags, rfl⟩

/-! ## The normal form at bundle 22 (`ld.laddr [a2]`, `ld.normal R1`, `rd S0`) -/

def muStB (t : St) (P Q R : Word) (LA LX : Array Word) (oA oX : Nat) (uA uX : Array Bool)
    (V S W1 : Lanes) (U Us U1 : Array Bool) (l1 : Nat) (r0 r1 r2 : List Snap) (ro : List OpRes)
    (left : Nat) : St :=
  { t with
    pc := 22, halted := false, jump := none, fault := none,
    loops := [⟨21, 23, left⟩],
    inflight := [⟨0, LA, oA, uA⟩, ⟨2, LX, oX, uX⟩], sload := [],
    a := #[P, Q, R, t.a[3]!, t.a[4]!, t.a[5]!, t.a[6]!, t.a[7]!, t.a[8]!, t.a[9]!, t.a[10]!,
           t.a[11]!, t.a[12]!, t.a[13]!, t.a[14]!, t.a[15]!, t.a[16]!, t.a[17]!, t.a[18]!, t.a[19]!],
    rag := muRag, sprec := cpSprec, auPrec := .single, vPrec := .halfFixed,
    vHist := .const .halfFixed, mode := muMode,
    snaps := #[⟨3, V, U, .halfFixed⟩ :: r0, ⟨2, S, Us, .halfFixed⟩ :: r1,
               ⟨2, zeros, known, .halfFixed⟩ :: r2],
    ops := ⟨2, W1, .real, .halfFixed, l1, U1⟩ :: ro,
    vra := lit t.vra 256, vraU := lit t.vraU 512 }

/-- What bundle 22 leaves: B line `R` in flight, R1 = `LA`, a new S0 snapshot of R0; R2 kept. -/
structure MuPostB (t : St) (P Q R : Word) (LA LX : Array Word) (oX : Nat) (uX : Array Bool)
    (V S W1 : Lanes) (U Us U1 : Array Bool) (l1 : Nat) (left : Nat) (uA : Array Bool) (t' : St) : Prop where
  pc       : t'.pc = 23
  loops    : t'.loops = [⟨21, 23, left⟩]
  halted   : t'.halted = false
  jump     : t'.jump = none
  fault    : t'.fault = none
  sload    : t'.sload = []
  a_size   : t'.a.size = 20
  a0       : t'.a[0]! = P
  a1       : t'.a[1]! = Q
  a2       : t'.a[2]! = R + BitVec.ofNat 32 64
  kept_a   : kept [0, 1, 2] 20 t'.a = kept [0, 1, 2] 20 t.a
  g_eq     : t'.g = t.g
  rag      : t'.rag = muRag
  mode     : t'.mode = muMode
  sprec    : t'.sprec = cpSprec
  auPrec   : t'.auPrec = .single
  vPrec    : (t'.vPrec, t'.vHist) = (.halfFixed, .const .halfFixed)
  snaps_size : t'.snaps.size = 3
  vra_size : t'.vra.size = 256
  vraU_size : t'.vraU.size = 512
  inflight : ∃ u, t'.inflight = [⟨1, LX, oX, uX⟩, ⟨2, lineOf t.dmem R.toNat, R.toNat % 64, u⟩] ∧
    u = ((List.range 32).map fun j => mwU t.dmem t.dmemU (lineKey R.toNat j)).toArray
  snaps0   : ∃ U' r, t'.snaps[0]! = ⟨1, s0Of t.vra, U', .halfFixed⟩ :: ⟨4, V, U, .halfFixed⟩ :: r ∧
    (KnownU kR0 t.vraU → UOkN 64 U')
  snaps1   : ∃ r, t'.snaps[1]! = ⟨3, S, Us, .halfFixed⟩ :: r
  snaps2   : ∃ r, t'.snaps[2]! = ⟨3, zeros, known, .halfFixed⟩ :: r
  ops      : ∃ r, t'.ops = ⟨3, W1, .real, .halfFixed, l1, U1⟩ :: r
  r1       : (t'.vra.toList.drop 32).take 32 = (List.range 32).map (LA[·]!)
  r2       : (t'.vra.toList.drop 64).take 32 = (List.range 32).map (fun j => t.vra[64 + j]!)
  dmem     : t'.dmem = t.dmem
  vraU_ok  : KnownU kR02 t.vraU → KnownL uA → UOk kAd t'.vraU
  dmemU    : t'.dmemU = t.dmemU

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **Bundle 22.** -/
theorem mu_b (file : String) (bundles : Array Bundle) (t : St) (P Q R : Word) (LA LX : Array Word)
    (oA oX : Nat) (uA uX : Array Bool) (V S W1 : Lanes) (U Us U1 : Array Bool) (l1 : Nat)
    (r0 r1 r2 : List Snap) (ro : List OpRes) (left : Nat) :
    OkWith (MuPostB t P Q R LA LX oX uX V S W1 U Us U1 l1 left uA)
      (steps (tdProg file bundles) 1
        (muStB t P Q R LA LX oA oX uA uX V S W1 U Us U1 l1 r0 r1 r2 ro left)) := by
  have h : steps (tdProg file bundles) 1
        (muStB t P Q R LA LX oA oX uA uX V S W1 U Us U1 l1 r0 r1 r2 ro left) =
      steps (tdProg file bundles) 1
        (muStB t P Q R LA LX oA oX uA uX V S W1 U Us U1 l1 r0 r1 r2 ro left) := rfl
  cases t
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, ⟨_, rfl, rfl⟩, ⟨_, _, rfl, by mk_flags⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl, rfl, by mk_flags, rfl⟩

/-! ## The normal form at bundle 23 (`st.laddr [a0]`, `rd S1`, `rd S2`, `rmad`, `loop_end`) -/

def muStC (t : St) (P Q R : Word) (LX LA : Array Word) (oX oA : Nat) (uX uA : Array Bool)
    (V3 V S W1 : Lanes) (U3 U Us U1 : Array Bool) (l1 : Nat) (r0 r1 r2 : List Snap) (ro : List OpRes)
    (left : Nat) : St :=
  { t with
    pc := 23, halted := false, jump := none, fault := none,
    loops := [⟨21, 23, left⟩],
    inflight := [⟨1, LX, oX, uX⟩, ⟨2, LA, oA, uA⟩], sload := [],
    a := #[P, Q, R, t.a[3]!, t.a[4]!, t.a[5]!, t.a[6]!, t.a[7]!, t.a[8]!, t.a[9]!, t.a[10]!,
           t.a[11]!, t.a[12]!, t.a[13]!, t.a[14]!, t.a[15]!, t.a[16]!, t.a[17]!, t.a[18]!, t.a[19]!],
    rag := muRag, sprec := cpSprec, auPrec := .single, vPrec := .halfFixed,
    vHist := .const .halfFixed, mode := muMode,
    snaps := #[⟨1, V3, U3, .halfFixed⟩ :: ⟨4, V, U, .halfFixed⟩ :: r0, ⟨3, S, Us, .halfFixed⟩ :: r1,
               ⟨3, zeros, known, .halfFixed⟩ :: r2],
    ops := ⟨3, W1, .real, .halfFixed, l1, U1⟩ :: ro,
    vra := lit t.vra 256, vraU := lit t.vraU 512 }

/-- What bundle 23 leaves when the loop goes on: R2 stored at Y, a new S1 snapshot of R1, the
`rmad` of `V` and `S`. -/
structure MuPostC (t : St) (P Q R : Word) (LX LA : Array Word) (oX oA : Nat) (uX uA : Array Bool)
    (V3 V S W1 : Lanes) (U3 U1 : Array Bool) (l1 : Nat) (left : Nat) (U Us : Array Bool) (t' : St) : Prop where
  pc       : t'.pc = 21
  loops    : t'.loops = [⟨21, 23, left - 1⟩]
  halted   : t'.halted = false
  jump     : t'.jump = none
  fault    : t'.fault = none
  sload    : t'.sload = []
  a_size   : t'.a.size = 20
  a0       : t'.a[0]! = P + BitVec.ofNat 32 64
  a1       : t'.a[1]! = Q
  a2       : t'.a[2]! = R
  kept_a   : kept [0, 1, 2] 20 t'.a = kept [0, 1, 2] 20 t.a
  g_eq     : t'.g = t.g
  rag      : t'.rag = muRag
  mode     : t'.mode = muMode
  sprec    : t'.sprec = cpSprec
  auPrec   : t'.auPrec = .single
  vPrec    : (t'.vPrec, t'.vHist) = (.halfFixed, .const .halfFixed)
  snaps_size : t'.snaps.size = 3
  vra_size : t'.vra.size = 256
  vraU_size : t'.vraU.size = 512
  inflight : t'.inflight = [⟨0, LX, oX, uX⟩, ⟨1, LA, oA, uA⟩]
  snaps0   : ∃ r, t'.snaps[0]! = ⟨2, V3, U3, .halfFixed⟩ :: r
  snaps1   : ∃ U' r, t'.snaps[1]! = ⟨1, s1Of t.vra, U', .halfFixed⟩ :: r ∧ (KnownU kR1 t.vraU → UOkN 64 U')
  snaps2   : ∃ r, t'.snaps[2]! = ⟨1, zeros, known, .halfFixed⟩ :: r
  ops      : ∃ U' r, t'.ops = ⟨1, mulOf V S, .real, .halfFixed, 23, U'⟩ :: ⟨4, W1, .real, .halfFixed, l1, U1⟩ :: r ∧
    (KnownA 64 U → KnownA 64 Us → UOkN 64 U')
  dmem     : t'.dmem = insChain t.dmem (lineKey P.toNat) (fun j => t.vra[64 + j]!) 32
  vraU_ok  : KnownU kAd t.vraU → UOk kAd t'.vraU
  dmemU    : KnownU kR2 t.vraU → t'.dmemU = ersChain t.dmemU (lineKey P.toNat) 32

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **Bundle 23** while the loop goes on. -/
theorem mu_c (file : String) (bundles : Array Bundle) (t : St) (P Q R : Word) (LX LA : Array Word)
    (oX oA : Nat) (uX uA : Array Bool) (V3 V S W1 : Lanes) (U3 U Us U1 : Array Bool) (l1 : Nat)
    (r0 r1 r2 : List Snap) (ro : List OpRes) (m : Nat) :
    OkWith (MuPostC t P Q R LX LA oX oA uX uA V3 V S W1 U3 U1 l1 (m + 2) U Us)
      (steps (tdProg file bundles) 1
        (muStC t P Q R LX LA oX oA uX uA V3 V S W1 U3 U Us U1 l1 r0 r1 r2 ro (m + 2))) := by
  have h : steps (tdProg file bundles) 1
        (muStC t P Q R LX LA oX oA uX uA V3 V S W1 U3 U Us U1 l1 r0 r1 r2 ro (m + 2)) =
      steps (tdProg file bundles) 1
        (muStC t P Q R LX LA oX oA uX uA V3 V S W1 U3 U Us U1 l1 r0 r1 r2 ro (m + 2)) := rfl
  cases t
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, ⟨_, rfl⟩, ⟨_, _, rfl, by mk_flags⟩, ⟨_, rfl⟩, ⟨_, _, rfl, by mk_flags⟩, rfl, by mk_flags, by mk_flags⟩

/-- What the last iteration and the return leave. -/
structure MuLast (t : St) (P : Word) (t' : St) : Prop where
  halted   : t'.halted = true
  fault    : t'.fault = none
  kept_a   : kept [0, 1, 2] 20 t'.a = kept [0, 1, 2] 20 t.a
  g_eq     : t'.g = t.g
  dmem     : t'.dmem = insChain t.dmem (lineKey P.toNat) (fun j => t.vra[64 + j]!) 32
  sload    : t'.sload = []
  /-- What the next routine needs at its entry (`AuRest`). -/
  loops    : t'.loops = []
  jump     : t'.jump = none
  inflight : t'.inflight = []
  a_size   : t'.a.size = 20
  mode     : t'.mode = muMode
  sprec    : t'.sprec = cpSprec
  snaps_size : t'.snaps.size = 3
  vra_size : t'.vra.size = 256
  vraU_size : t'.vraU.size = 512
  ops_real : ∃ o r, t'.ops = o :: r ∧ o.kind = .real
  dmemU    : KnownU kR2 t.vraU → t'.dmemU = ersChain t.dmemU (lineKey P.toNat) 32

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **The last iteration's bundle 23** (the loop ends) and the return (bundles 24–26). -/
theorem mu_last (file : String) (bundles : Array Bundle) (t : St) (P Q R : Word) (LX LA : Array Word)
    (oX oA : Nat) (uX uA : Array Bool) (V3 V S W1 : Lanes) (U3 U Us U1 : Array Bool) (l1 : Nat)
    (r0 r1 r2 : List Snap) (ro : List OpRes) :
    OkWith (MuLast t P)
      (steps (tdProg file bundles) 4
        (muStC t P Q R LX LA oX oA uX uA V3 V S W1 U3 U Us U1 l1 r0 r1 r2 ro 1)) := by
  have h : steps (tdProg file bundles) 4
        (muStC t P Q R LX LA oX oA uX uA V3 V S W1 U3 U Us U1 l1 r0 r1 r2 ro 1) =
      steps (tdProg file bundles) 4
        (muStC t P Q R LX LA oX oA uX uA V3 V S W1 U3 U Us U1 l1 r0 r1 r2 ro 1) := rfl
  cases t
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨_, _, rfl, rfl⟩, by mk_flags⟩

end Vspa.Proofs
