/-
`pf_add_sx` of timedomain.sx, part 1: the three bundles of the software-pipelined loop, each
run symbolically from a normal form of the AU pipeline (docs/PROOFS.md, "AU-pipeline normal
forms", as for `pf_copy_sx` in `CopyIter.lean`).

    // Y = hfx(A + X), lane by lane.
    void pf_add_sx(uint32_t *Y, const uint32_t *X, const uint32_t *A, unsigned n)

The loop body is three bundles:

* 49 `ld.laddr [a1]+1; ld.normal R0; wr.straight; loop_begin`
* 50 `ld.laddr [a2]+1; ld.normal R1; rd S0`
* 51 `st.laddr [a0]+1; rd S1; rd S2; rmad; loop_end`

In iteration `i`: bundle 49 loads X line `i+4`, commits X line `i+3` to R0 and writes the
result of line `i` (issued four bundles earlier) to R2; bundle 50 loads A line `i+4`, commits A
line `i+3` to R1 and snapshots R0 on S0; bundle 51 stores R2 at Y line `i`, snapshots R1 on S2
and issues the `rmad` of line `i+2` (S0 from bundle 50 of the previous iteration, S2 from bundle
51 of the previous iteration: the newest snapshots at least two bundles old).

There is one normal form before each bundle (`adStA`, `adStB`, `adStC`) and one for the first
`loop_begin` (`adStA0`); each bundle is one symbolic run. The data register is not part of the
normal forms: bundles 49 and 50 replace it before they read it, bundle 51 does not read it.
-/
import VspaModel.Proofs.CopyIter

namespace Vspa.Proofs

open Vspa Vspa.Machine Vspa.Proofs.Programs
open Vspa.Arith.Lane (Prec SignMod srcConv wrConv one zero rmad)

-- The `set.loop` guard stays symbolic (see `CopyIter.lean`).
attribute [local cbv_opaque] loopOver

/-- VRA halves by register (R0, R1, R2 are halves 0–63, 64–127, 128–191). -/
def kR1 (i : Nat) : Bool := i / 64 == 1
def kR2 (i : Nat) : Bool := i / 64 == 2
def kR02 (i : Nat) : Bool := i / 64 == 0 || i / 64 == 2
/-- The VRA halves the loop reads: R0, R1 (the sources) and R2 (the line it stores). -/
def kAd (i : Nat) : Bool := i / 64 == 0 || i / 64 == 1 || i / 64 == 2

/-- The four lines of each source the prologue loads (`X + 64 k`, `A + 64 k`, `k ≤ 3`) are known,
with the line addresses in the form the symbolic run computes them (as `CpProK`). -/
def AdProK (s : St) (X A : Word) : Prop :=
  MemOk s.dmem s.dmemU X.toNat ∧
  MemOk s.dmem s.dmemU (BitVec.add X (BitVec.ofFin ⟨64, by decide⟩)).toNat ∧
  MemOk s.dmem s.dmemU (BitVec.add X (BitVec.ofFin ⟨128, by decide⟩)).toNat ∧
  MemOk s.dmem s.dmemU (BitVec.add X (BitVec.ofFin ⟨192, by decide⟩)).toNat ∧
  MemOk s.dmem s.dmemU A.toNat ∧
  MemOk s.dmem s.dmemU (BitVec.add A (BitVec.ofFin ⟨64, by decide⟩)).toNat ∧
  MemOk s.dmem s.dmemU (BitVec.add A (BitVec.ofFin ⟨128, by decide⟩)).toNat ∧
  MemOk s.dmem s.dmemU (BitVec.add A (BitVec.ofFin ⟨192, by decide⟩)).toNat

/-- `mk_flags` under the premise `AdProK`. -/
macro "ad_flags" : tactic => `(tactic| (
  intro hk
  simp only [AdProK] at hk
  try constructor
  all_goals mk_flags))

/-- The RAG settings of `pf_add_sx` (rS0 → R0, rS1 → R1, rS2 → R1, rV → R2, rSt → R2). -/
def adRag : Array Rag := #[{ ptr := 0 }, { ptr := 64 }, { ptr := 64 }, { ptr := 128 }, { ptr := 2 }]
/-- `set.Smode S0straight, S1real1, S2straight`. -/
def adMode : Array PortMode := #[{ mode := .straight }, { mode := .real1 }, { mode := .straight }]

/-- The S2 lanes of R1 (`half_fixed`, `S2straight`): lane `k` is halfword `k` of words 32–63 of
the VRA. -/
def s1Of (A : Array Word) : Lanes :=
  ((List.range 64).map fun k =>
    srcConv .halfFixed ((if k % 2 == 0 then (A[32 + k / 2]!).setWidth 16
      else ((A[32 + k / 2]!) >>> 16).setWidth 16).setWidth 32)).toArray

/-- `rmad` with S0 = `V`, S1 = 1 and S2 = `S`. -/
def addOf (V S : Lanes) : Lanes := ((List.range 64).map fun k => rmad V[k]! one S[k]!).toArray

/-! ## The normal form at bundle 49 (`ld.laddr [a1]`, `ld.normal R0`, `wr.straight`, `loop_begin`) -/

/-- `P`, `Q`, `R` = a0 (Y), a1 (X), a2 (A); `LX` lands now, `LA` next bundle; `V` the S0
snapshot the next `rmad` reads, `S` the S2 one; `W1`, `W0` the newest results (`W0` is written
to R2 now). -/
def adStA (t : St) (P Q R : Word) (LX LA : Array Word) (oX oA : Nat) (uX uA : Array Bool)
    (V S W1 W0 : Lanes) (U Us U1 U0 : Array Bool) (l1 l0 : Nat) (r0 r1 r2 : List Snap) (ro : List OpRes)
    (left : Nat) : St :=
  { t with
    pc := 49, halted := false, jump := none, fault := none,
    loops := [⟨49, 51, left⟩],
    inflight := [⟨0, LX, oX, uX⟩, ⟨1, LA, oA, uA⟩], sload := [],
    a := #[P, Q, R, t.a[3]!, t.a[4]!, t.a[5]!, t.a[6]!, t.a[7]!, t.a[8]!, t.a[9]!, t.a[10]!,
           t.a[11]!, t.a[12]!, t.a[13]!, t.a[14]!, t.a[15]!, t.a[16]!, t.a[17]!, t.a[18]!, t.a[19]!],
    rag := adRag, sprec := cpSprec, auPrec := .single, vPrec := .halfFixed,
    vHist := .const .halfFixed, mode := adMode,
    snaps := #[⟨2, V, U, .halfFixed⟩ :: r0, ⟨1, ones, known, .halfFixed⟩ :: r1,
               ⟨1, S, Us, .halfFixed⟩ :: r2],
    ops := ⟨1, W1, .real, .halfFixed, l1, U1⟩ :: ⟨4, W0, .real, .halfFixed, l0, U0⟩ :: ro,
    vra := lit t.vra 256, vraU := lit t.vraU 512 }

/-- What bundle 49 leaves: X line `Q` in flight, R0 = `LX`, R2 written from `W0`. -/
structure AdPostA (t : St) (P Q R : Word) (LX LA : Array Word) (oA : Nat) (uA : Array Bool)
    (V S W1 W0 : Lanes) (U Us U1 : Array Bool) (l1 : Nat) (left : Nat) (uX U0 : Array Bool) (t' : St) : Prop where
  pc       : t'.pc = 50
  loops    : t'.loops = [⟨49, 51, left⟩]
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
  rag      : t'.rag = adRag
  mode     : t'.mode = adMode
  sprec    : t'.sprec = cpSprec
  auPrec   : t'.auPrec = .single
  vPrec    : (t'.vPrec, t'.vHist) = (.halfFixed, .const .halfFixed)
  snaps_size : t'.snaps.size = 3
  vra_size : t'.vra.size = 256
  vraU_size : t'.vraU.size = 512
  inflight : ∃ u, t'.inflight = [⟨0, LA, oA, uA⟩, ⟨2, lineOf t.dmem Q.toNat, Q.toNat % 64, u⟩] ∧
    u = ((List.range 32).map fun j => mwU t.dmem t.dmemU (lineKey Q.toNat j)).toArray
  snaps0   : ∃ r, t'.snaps[0]! = ⟨3, V, U, .halfFixed⟩ :: r
  snaps1   : ∃ r, t'.snaps[1]! = ⟨2, ones, known, .halfFixed⟩ :: r
  snaps2   : ∃ r, t'.snaps[2]! = ⟨2, S, Us, .halfFixed⟩ :: r
  ops      : ∃ r, t'.ops = ⟨2, W1, .real, .halfFixed, l1, U1⟩ :: r
  r0       : t'.vra.toList.take 32 = (List.range 32).map (LX[·]!)
  r2       : (t'.vra.toList.drop 64).take 32 = (List.range 32).map (fun j => wrOf (t.vra[64 + j]!) W0 j)
  dmem     : t'.dmem = t.dmem
  vraU_ok  : KnownU kR1 t.vraU → KnownL uX → KnownA 64 U0 → UOk kAd t'.vraU
  dmemU    : t'.dmemU = t.dmemU

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **Bundle 49** inside the loop (its `loop_begin` finds the loop's frame). -/
theorem ad_a (file : String) (bundles : Array Bundle) (t : St) (P Q R : Word) (LX LA : Array Word)
    (oX oA : Nat) (uX uA : Array Bool) (V S W1 W0 : Lanes) (U Us U1 U0 : Array Bool) (l1 l0 : Nat)
    (r0 r1 r2 : List Snap) (ro : List OpRes) (left : Nat) :
    OkWith (AdPostA t P Q R LX LA oA uA V S W1 W0 U Us U1 l1 left uX U0)
      (steps (tdProg file bundles) 1
        (adStA t P Q R LX LA oX oA uX uA V S W1 W0 U Us U1 U0 l1 l0 r0 r1 r2 ro left)) := by
  have h : steps (tdProg file bundles) 1
        (adStA t P Q R LX LA oX oA uX uA V S W1 W0 U Us U1 U0 l1 l0 r0 r1 r2 ro left) =
      steps (tdProg file bundles) 1
        (adStA t P Q R LX LA oX oA uX uA V S W1 W0 U Us U1 U0 l1 l0 r0 r1 r2 ro left) := rfl
  cases t
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl, rfl, by mk_flags, rfl⟩

/-- Bundle 49 of the first iteration: no loop frame yet, the count from `set.loop g0, 3`. -/
def adStA0 (t : St) (P Q R : Word) (LX LA : Array Word) (oX oA : Nat) (uX uA : Array Bool)
    (V S W1 W0 : Lanes) (U Us U1 U0 : Array Bool) (l1 l0 : Nat) (r0 r1 r2 : List Snap) (ro : List OpRes)
    (m : Nat) : St :=
  { adStA t P Q R LX LA oX oA uX uA V S W1 W0 U Us U1 U0 l1 l0 r0 r1 r2 ro 0 with
    loops := [], loopCnt := some (Nat.succ m) }

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **Bundle 49 of the first iteration**: its `loop_begin` enters the loop with `m + 1`
iterations. -/
theorem ad_a0 (file : String) (bundles : Array Bundle) (t : St) (P Q R : Word) (LX LA : Array Word)
    (oX oA : Nat) (uX uA : Array Bool) (V S W1 W0 : Lanes) (U Us U1 U0 : Array Bool) (l1 l0 : Nat)
    (r0 r1 r2 : List Snap) (ro : List OpRes) (m : Nat) (hc : Nat.succ m ≤ 65536) :
    OkWith (AdPostA t P Q R LX LA oA uA V S W1 W0 U Us U1 l1 (Nat.succ m) uX U0)
      (steps (tdProg file bundles) 1
        (adStA0 t P Q R LX LA oX oA uX uA V S W1 W0 U Us U1 U0 l1 l0 r0 r1 r2 ro m)) := by
  have h : steps (tdProg file bundles) 1
        (adStA0 t P Q R LX LA oX oA uX uA V S W1 W0 U Us U1 U0 l1 l0 r0 r1 r2 ro m) =
      steps (tdProg file bundles) 1
        (adStA0 t P Q R LX LA oX oA uX uA V S W1 W0 U Us U1 U0 l1 l0 r0 r1 r2 ro m) := rfl
  have hb : loopOver (Nat.succ m) = false := by simp only [loopOver, decide_eq_false_iff_not]; omega
  cases t
  conv at h => rhs; cbv
  simp only [hb] at h
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl, rfl, by mk_flags, rfl⟩

/-! ## The normal form at bundle 50 (`ld.laddr [a2]`, `ld.normal R1`, `rd S0`) -/

def adStB (t : St) (P Q R : Word) (LA LX : Array Word) (oA oX : Nat) (uA uX : Array Bool)
    (V S W1 : Lanes) (U Us U1 : Array Bool) (l1 : Nat) (r0 r1 r2 : List Snap) (ro : List OpRes)
    (left : Nat) : St :=
  { t with
    pc := 50, halted := false, jump := none, fault := none,
    loops := [⟨49, 51, left⟩],
    inflight := [⟨0, LA, oA, uA⟩, ⟨2, LX, oX, uX⟩], sload := [],
    a := #[P, Q, R, t.a[3]!, t.a[4]!, t.a[5]!, t.a[6]!, t.a[7]!, t.a[8]!, t.a[9]!, t.a[10]!,
           t.a[11]!, t.a[12]!, t.a[13]!, t.a[14]!, t.a[15]!, t.a[16]!, t.a[17]!, t.a[18]!, t.a[19]!],
    rag := adRag, sprec := cpSprec, auPrec := .single, vPrec := .halfFixed,
    vHist := .const .halfFixed, mode := adMode,
    snaps := #[⟨3, V, U, .halfFixed⟩ :: r0, ⟨2, ones, known, .halfFixed⟩ :: r1,
               ⟨2, S, Us, .halfFixed⟩ :: r2],
    ops := ⟨2, W1, .real, .halfFixed, l1, U1⟩ :: ro,
    vra := lit t.vra 256, vraU := lit t.vraU 512 }

/-- What bundle 50 leaves: A line `R` in flight, R1 = `LA`, a new S0 snapshot of R0; R2 kept. -/
structure AdPostB (t : St) (P Q R : Word) (LA LX : Array Word) (oX : Nat) (uX : Array Bool)
    (V S W1 : Lanes) (U Us U1 : Array Bool) (l1 : Nat) (left : Nat) (uA : Array Bool) (t' : St) : Prop where
  pc       : t'.pc = 51
  loops    : t'.loops = [⟨49, 51, left⟩]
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
  rag      : t'.rag = adRag
  mode     : t'.mode = adMode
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
  snaps1   : ∃ r, t'.snaps[1]! = ⟨3, ones, known, .halfFixed⟩ :: r
  snaps2   : ∃ r, t'.snaps[2]! = ⟨3, S, Us, .halfFixed⟩ :: r
  ops      : ∃ r, t'.ops = ⟨3, W1, .real, .halfFixed, l1, U1⟩ :: r
  r1       : (t'.vra.toList.drop 32).take 32 = (List.range 32).map (LA[·]!)
  r2       : (t'.vra.toList.drop 64).take 32 = (List.range 32).map (fun j => t.vra[64 + j]!)
  dmem     : t'.dmem = t.dmem
  vraU_ok  : KnownU kR02 t.vraU → KnownL uA → UOk kAd t'.vraU
  dmemU    : t'.dmemU = t.dmemU

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **Bundle 50.** -/
theorem ad_b (file : String) (bundles : Array Bundle) (t : St) (P Q R : Word) (LA LX : Array Word)
    (oA oX : Nat) (uA uX : Array Bool) (V S W1 : Lanes) (U Us U1 : Array Bool) (l1 : Nat)
    (r0 r1 r2 : List Snap) (ro : List OpRes) (left : Nat) :
    OkWith (AdPostB t P Q R LA LX oX uX V S W1 U Us U1 l1 left uA)
      (steps (tdProg file bundles) 1
        (adStB t P Q R LA LX oA oX uA uX V S W1 U Us U1 l1 r0 r1 r2 ro left)) := by
  have h : steps (tdProg file bundles) 1
        (adStB t P Q R LA LX oA oX uA uX V S W1 U Us U1 l1 r0 r1 r2 ro left) =
      steps (tdProg file bundles) 1
        (adStB t P Q R LA LX oA oX uA uX V S W1 U Us U1 l1 r0 r1 r2 ro left) := rfl
  cases t
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, ⟨_, rfl, rfl⟩, ⟨_, _, rfl, by mk_flags⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl, rfl, by mk_flags, rfl⟩

/-! ## The normal form at bundle 51 (`st.laddr [a0]`, `rd S1`, `rd S2`, `rmad`, `loop_end`) -/

def adStC (t : St) (P Q R : Word) (LX LA : Array Word) (oX oA : Nat) (uX uA : Array Bool)
    (V3 V S W1 : Lanes) (U3 U Us U1 : Array Bool) (l1 : Nat) (r0 r1 r2 : List Snap) (ro : List OpRes)
    (left : Nat) : St :=
  { t with
    pc := 51, halted := false, jump := none, fault := none,
    loops := [⟨49, 51, left⟩],
    inflight := [⟨1, LX, oX, uX⟩, ⟨2, LA, oA, uA⟩], sload := [],
    a := #[P, Q, R, t.a[3]!, t.a[4]!, t.a[5]!, t.a[6]!, t.a[7]!, t.a[8]!, t.a[9]!, t.a[10]!,
           t.a[11]!, t.a[12]!, t.a[13]!, t.a[14]!, t.a[15]!, t.a[16]!, t.a[17]!, t.a[18]!, t.a[19]!],
    rag := adRag, sprec := cpSprec, auPrec := .single, vPrec := .halfFixed,
    vHist := .const .halfFixed, mode := adMode,
    snaps := #[⟨1, V3, U3, .halfFixed⟩ :: ⟨4, V, U, .halfFixed⟩ :: r0, ⟨3, ones, known, .halfFixed⟩ :: r1,
               ⟨3, S, Us, .halfFixed⟩ :: r2],
    ops := ⟨3, W1, .real, .halfFixed, l1, U1⟩ :: ro,
    vra := lit t.vra 256, vraU := lit t.vraU 512 }

/-- What bundle 51 leaves when the loop goes on: R2 stored at Y, a new S2 snapshot of R1, the
`rmad` of `V` and `S`. -/
structure AdPostC (t : St) (P Q R : Word) (LX LA : Array Word) (oX oA : Nat) (uX uA : Array Bool)
    (V3 V S W1 : Lanes) (U3 U1 : Array Bool) (l1 : Nat) (left : Nat) (U Us : Array Bool) (t' : St) : Prop where
  pc       : t'.pc = 49
  loops    : t'.loops = [⟨49, 51, left - 1⟩]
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
  rag      : t'.rag = adRag
  mode     : t'.mode = adMode
  sprec    : t'.sprec = cpSprec
  auPrec   : t'.auPrec = .single
  vPrec    : (t'.vPrec, t'.vHist) = (.halfFixed, .const .halfFixed)
  snaps_size : t'.snaps.size = 3
  vra_size : t'.vra.size = 256
  vraU_size : t'.vraU.size = 512
  inflight : t'.inflight = [⟨0, LX, oX, uX⟩, ⟨1, LA, oA, uA⟩]
  snaps0   : ∃ r, t'.snaps[0]! = ⟨2, V3, U3, .halfFixed⟩ :: r
  snaps1   : ∃ r, t'.snaps[1]! = ⟨1, ones, known, .halfFixed⟩ :: r
  snaps2   : ∃ U' r, t'.snaps[2]! = ⟨1, s1Of t.vra, U', .halfFixed⟩ :: r ∧ (KnownU kR1 t.vraU → UOkN 64 U')
  ops      : ∃ U' r, t'.ops = ⟨1, addOf V S, .real, .halfFixed, 51, U'⟩ :: ⟨4, W1, .real, .halfFixed, l1, U1⟩ :: r ∧
    (KnownA 64 U → KnownA 64 Us → UOkN 64 U')
  dmem     : t'.dmem = insChain t.dmem (lineKey P.toNat) (fun j => t.vra[64 + j]!) 32
  vraU_ok  : KnownU kAd t.vraU → UOk kAd t'.vraU
  dmemU    : KnownU kR2 t.vraU → t'.dmemU = ersChain t.dmemU (lineKey P.toNat) 32

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **Bundle 51** while the loop goes on. -/
theorem ad_c (file : String) (bundles : Array Bundle) (t : St) (P Q R : Word) (LX LA : Array Word)
    (oX oA : Nat) (uX uA : Array Bool) (V3 V S W1 : Lanes) (U3 U Us U1 : Array Bool) (l1 : Nat)
    (r0 r1 r2 : List Snap) (ro : List OpRes) (m : Nat) :
    OkWith (AdPostC t P Q R LX LA oX oA uX uA V3 V S W1 U3 U1 l1 (m + 2) U Us)
      (steps (tdProg file bundles) 1
        (adStC t P Q R LX LA oX oA uX uA V3 V S W1 U3 U Us U1 l1 r0 r1 r2 ro (m + 2))) := by
  have h : steps (tdProg file bundles) 1
        (adStC t P Q R LX LA oX oA uX uA V3 V S W1 U3 U Us U1 l1 r0 r1 r2 ro (m + 2)) =
      steps (tdProg file bundles) 1
        (adStC t P Q R LX LA oX oA uX uA V3 V S W1 U3 U Us U1 l1 r0 r1 r2 ro (m + 2)) := rfl
  cases t
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, _, rfl, by mk_flags⟩, ⟨_, _, rfl, by mk_flags⟩, rfl, by mk_flags, by mk_flags⟩

/-- What the last iteration and the return leave. -/
structure AdLast (t : St) (P : Word) (t' : St) : Prop where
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
  mode     : t'.mode = adMode
  sprec    : t'.sprec = cpSprec
  snaps_size : t'.snaps.size = 3
  vra_size : t'.vra.size = 256
  vraU_size : t'.vraU.size = 512
  ops_real : ∃ o r, t'.ops = o :: r ∧ o.kind = .real
  dmemU    : KnownU kR2 t.vraU → t'.dmemU = ersChain t.dmemU (lineKey P.toNat) 32

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **The last iteration's bundle 51** (the loop ends) and the return (bundles 52–54). -/
theorem ad_last (file : String) (bundles : Array Bundle) (t : St) (P Q R : Word) (LX LA : Array Word)
    (oX oA : Nat) (uX uA : Array Bool) (V3 V S W1 : Lanes) (U3 U Us U1 : Array Bool) (l1 : Nat)
    (r0 r1 r2 : List Snap) (ro : List OpRes) :
    OkWith (AdLast t P)
      (steps (tdProg file bundles) 4
        (adStC t P Q R LX LA oX oA uX uA V3 V S W1 U3 U Us U1 l1 r0 r1 r2 ro 1)) := by
  have h : steps (tdProg file bundles) 4
        (adStC t P Q R LX LA oX oA uX uA V3 V S W1 U3 U Us U1 l1 r0 r1 r2 ro 1) =
      steps (tdProg file bundles) 4
        (adStC t P Q R LX LA oX oA uX uA V3 V S W1 U3 U Us U1 l1 r0 r1 r2 ro 1) := rfl
  cases t
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨_, _, rfl, rfl⟩, by mk_flags⟩

end Vspa.Proofs
