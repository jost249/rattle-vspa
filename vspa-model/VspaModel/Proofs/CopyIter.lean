/-
`pf_copy_sx` of timedomain.sx, part 1: one iteration of the software-pipelined loop, run
symbolically from a normal form of the AU pipeline (docs/PROOFS.md, "AU-pipeline normal forms").

    // Y = hfx(X * 1): copy through the AU.
    void pf_copy_sx(uint32_t *Y, const uint32_t *X, unsigned n)

The loop body is two bundles, 74 (`ld.laddr [a1]+1; rd S0; rd S1; rd S2; rmad; wr.straight;
loop_begin`) and 75 (`st.laddr [a0]+1; ld.normal R0; loop_end`); five iterations of the
pipeline are in flight. There is a normal form before each of the two bundles, and each bundle
is one symbolic run (`cp_b`, `cp_a`); a run of both at once would load the next line from the
DMEM that the store has just changed, and matching that against the spec is slow. At bundle
75 of iteration `i`:

* two line loads in flight: line `i+4` lands in this bundle (`ld.normal R0` commits it), line
  `i+5` two bundles later;
* the newest `rd S0` snapshot (age 1) holds line `i+3`; S1/S2 hold the constants 1 and 0;
* the two newest `rmad` results (ages 1 and 3) are lines `i+2` and `i+1`;
* R2 holds the result of line `i`, which this bundle stores.

Ages are relative (`Machine/State.lean`), so the control state is the same in every iteration;
the pipeline's older entries (snapshots and results that no instruction will read again) are
an arbitrary list tail.
-/
import VspaModel.Proofs.BitrevIter
import VspaModel.Proofs.Flags
import VspaModel.Proofs.Programs.Timedomain

namespace Vspa.Proofs

open Vspa Vspa.Machine Vspa.Proofs.Programs
open Vspa.Arith.Lane (Prec SignMod srcConv wrConv one zero rmad)

-- The `set.loop` guard stays symbolic: the first `loop_begin` meets it with a symbolic count
-- (`cp_a0`, `ad_a0`, `mu_a0` rewrite it by the count's bound and run on).
attribute [local cbv_opaque] loopOver

/-! The lane arithmetic stays symbolic: `cbv` must not unfold the float operations. -/
attribute [cbv_opaque] srcConv wrConv rmad BitVec.setWidth BitVec.ushiftRight BitVec.or BitVec.shiftLeft

/-- The machine program of timedomain.sx. -/
def tdProg (file : String) (bundles : Array Bundle) : MProg :=
  ⟨file, bundles, timedomainCode, timedomainLabels, timedomainLoopEnd⟩

/-- The RAG settings of `pf_copy_sx` (rS0 → R0, rS1 → R1, rS2 → R3, rV → R2, rSt → R2). -/
def cpRag : Array Rag := #[{ ptr := 0 }, { ptr := 64 }, { ptr := 192 }, { ptr := 128 }, { ptr := 2 }]
/-- `set.Smode S0straight, S1real1, S2zeros`. -/
def cpMode : Array PortMode := #[{ mode := .straight }, { mode := .real1 }, { mode := .zeros }]
def cpSprec : Array Prec := #[.halfFixed, .halfFixed, .halfFixed]

def ones : Lanes := Array.replicate 64 one
def zeros : Lanes := Array.replicate 64 zero
def known : Array Bool := Array.replicate 64 false

/-- The VRA halves the loop reads: R0 (the S0 source) and R2 (the line it stores). -/
def kCp (i : Nat) : Bool := i / 64 == 0 || i / 64 == 2

/-- R0 alone (bundle 74 rewrites R2 before it is stored). -/
def kR0 (i : Nat) : Bool := i / 64 == 0

/-! ## What the pipeline computes, lane by lane -/

/-- The S0 lanes of a line in R0 (`half_fixed` sources, `S0straight`): lane `k` is halfword
`k` of the line (the low half of word `k/2` for even `k`). -/
def s0Of (A : Array Word) : Lanes :=
  ((List.range 64).map fun k =>
    srcConv .halfFixed ((if k % 2 == 0 then (A[k / 2]!).setWidth 16
      else ((A[k / 2]!) >>> 16).setWidth 16).setWidth 32)).toArray

/-- `rmad` with S1 = 1 and S2 = 0. -/
def rmadOf (V : Lanes) : Lanes := ((List.range 64).map fun k => rmad V[k]! one zero).toArray

/-- The DMEM line at halfword address `ha`. -/
def lineOf (D : Std.HashMap Nat Word) (ha : Nat) : Array Word :=
  ((List.range 32).map fun j => D.getD (Nat.add (Nat.mul (Nat.div ha 64) 32) j) 0#32).toArray

/-- The VRA word `wr.straight` (Vprec `half_fixed`) leaves from lanes `2j` and `2j+1` over the
old word `old`: low half, then high half (`St.setVraHalf`). -/
def wrWord (old : Word) (x y : BitVec 16) : Word :=
  (((old &&& 0xFFFF0000#32) ||| x.setWidth 32) &&& 0x0000FFFF#32) ||| (y.setWidth 32 <<< 16)

/-- Word `j` of R2 after `wr.straight` of the result `W`, over the old R2 word `old`. -/
def wrOf (old : Word) (W : Lanes) (j : Nat) : Word :=
  wrWord old ((wrConv .halfFixed W[2 * j]!).setWidth 16) ((wrConv .halfFixed W[2 * j + 1]!).setWidth 16)

/-! ## The normal form at bundle 75 (`st.laddr`, `ld.normal R0`, `loop_end`) -/

/-- `P` = a0 (Y), `Q` = a1 (X); `L4`/`L5` the lines in flight; `V` the newest S0 snapshot;
`W1`, `W2` the newest results; `left` the loop's remaining iterations, this one included. -/
def cpStB (t : St) (P Q : Word) (L4 L5 : Array Word) (o4 o5 : Nat) (u4 u5 : Array Bool)
    (V W1 W2 : Lanes) (U U1 U2 : Array Bool) (l1 l2 : Nat) (r0 r1 r2 : List Snap) (ro : List OpRes)
    (left : Nat) : St :=
  { t with
    pc := 75, halted := false, jump := none, fault := none,
    loops := [⟨74, 75, left⟩],
    inflight := [⟨0, L4, o4, u4⟩, ⟨2, L5, o5, u5⟩], sload := [],
    a := #[P, Q, t.a[2]!, t.a[3]!, t.a[4]!, t.a[5]!, t.a[6]!, t.a[7]!, t.a[8]!, t.a[9]!, t.a[10]!,
           t.a[11]!, t.a[12]!, t.a[13]!, t.a[14]!, t.a[15]!, t.a[16]!, t.a[17]!, t.a[18]!, t.a[19]!],
    rag := cpRag, sprec := cpSprec, auPrec := .single, vPrec := .halfFixed,
    vHist := .const .halfFixed, mode := cpMode,
    snaps := #[⟨1, V, U, .halfFixed⟩ :: r0, ⟨1, ones, known, .halfFixed⟩ :: r1,
               ⟨1, zeros, known, .halfFixed⟩ :: r2],
    ops := ⟨1, W1, .real, .halfFixed, l1, U1⟩ :: ⟨3, W2, .real, .halfFixed, l2, U2⟩ :: ro,
    vra := lit t.vra 256, vraU := lit t.vraU 512 }

/-- The store key of word `j` of the line at halfword address `ha` (as the machine computes it). -/
def lineKey (ha j : Nat) : Nat := Nat.add (Nat.mul (Nat.div ha 64) 32) j

/-- What bundle 75 leaves when the loop goes on: R0 = `L4`, the old R2 stored at Y. -/
structure CpPostB (t : St) (P Q : Word) (L4 L5 : Array Word) (o5 : Nat) (u5 : Array Bool)
    (V W1 W2 : Lanes) (U U1 U2 : Array Bool) (l1 l2 : Nat) (left : Nat) (u4 : Array Bool) (t' : St) : Prop where
  pc       : t'.pc = 74
  loops    : t'.loops = [⟨74, 75, left - 1⟩]
  halted   : t'.halted = false
  jump     : t'.jump = none
  fault    : t'.fault = none
  sload    : t'.sload = []
  a_size   : t'.a.size = 20
  a0       : t'.a[0]! = P + BitVec.ofNat 32 64
  a1       : t'.a[1]! = Q
  kept_a   : kept [0, 1] 20 t'.a = kept [0, 1] 20 t.a
  g_eq     : t'.g = t.g
  rag      : t'.rag = cpRag
  mode     : t'.mode = cpMode
  sprec    : t'.sprec = cpSprec
  auPrec   : t'.auPrec = .single
  vPrec    : (t'.vPrec, t'.vHist) = (.halfFixed, .const .halfFixed)
  snaps_size : t'.snaps.size = 3
  vra_size : t'.vra.size = 256
  vraU_size : t'.vraU.size = 512
  inflight : t'.inflight = [⟨1, L5, o5, u5⟩]
  snaps0   : ∃ r, t'.snaps[0]! = ⟨2, V, U, .halfFixed⟩ :: r
  snaps1   : ∃ r, t'.snaps[1]! = ⟨2, ones, known, .halfFixed⟩ :: r
  snaps2   : ∃ r, t'.snaps[2]! = ⟨2, zeros, known, .halfFixed⟩ :: r
  ops      : ∃ r, t'.ops = ⟨2, W1, .real, .halfFixed, l1, U1⟩ :: ⟨4, W2, .real, .halfFixed, l2, U2⟩ :: r
  r0       : t'.vra.toList.take 32 = (List.range 32).map (L4[·]!)
  dmem     : t'.dmem = insChain t.dmem (lineKey P.toNat) (fun j => t.vra[64 + j]!) 32
  vraU_ok  : KnownU kCp t.vraU → KnownL u4 → UOk kCp t'.vraU
  dmemU    : KnownU kCp t.vraU → t'.dmemU = ersChain t.dmemU (lineKey P.toNat) 32

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **Bundle 75** while the loop goes on. -/
theorem cp_b (file : String) (bundles : Array Bundle) (t : St) (P Q : Word) (L4 L5 : Array Word)
    (o4 o5 : Nat) (u4 u5 : Array Bool) (V W1 W2 : Lanes) (U U1 U2 : Array Bool) (l1 l2 : Nat) (r0 r1 r2 : List Snap)
    (ro : List OpRes) (m : Nat) :
    OkWith (CpPostB t P Q L4 L5 o5 u5 V W1 W2 U U1 U2 l1 l2 (m + 2) u4)
      (steps (tdProg file bundles) 1 (cpStB t P Q L4 L5 o4 o5 u4 u5 V W1 W2 U U1 U2 l1 l2 r0 r1 r2 ro (m + 2))) := by
  have h : steps (tdProg file bundles) 1 (cpStB t P Q L4 L5 o4 o5 u4 u5 V W1 W2 U U1 U2 l1 l2 r0 r1 r2 ro (m + 2)) =
      steps (tdProg file bundles) 1 (cpStB t P Q L4 L5 o4 o5 u4 u5 V W1 W2 U U1 U2 l1 l2 r0 r1 r2 ro (m + 2)) := rfl
  cases t
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl, by mk_flags, by mk_flags⟩

/-- What the last iteration and the return leave. -/
structure CpLast (t : St) (P : Word) (t' : St) : Prop where
  halted   : t'.halted = true
  fault    : t'.fault = none
  kept_a   : kept [0, 1] 20 t'.a = kept [0, 1] 20 t.a
  g_eq     : t'.g = t.g
  dmem     : t'.dmem = insChain t.dmem (lineKey P.toNat) (fun j => t.vra[64 + j]!) 32
  sload    : t'.sload = []
  /-- What the next routine needs at its entry (`Fresh` up to `halted`, `AuReady`). -/
  loops    : t'.loops = []
  jump     : t'.jump = none
  inflight : t'.inflight = []
  a_size   : t'.a.size = 20
  mode     : t'.mode = cpMode
  sprec    : t'.sprec = cpSprec
  snaps_size : t'.snaps.size = 3
  vra_size : t'.vra.size = 256
  vraU_size : t'.vraU.size = 512
  ops_real : ∃ o r, t'.ops = o :: r ∧ o.kind = .real
  dmemU    : KnownU kCp t.vraU → t'.dmemU = ersChain t.dmemU (lineKey P.toNat) 32

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **The last iteration's bundle 75** (the loop ends) and the return (bundles 76–78). -/
theorem cp_last (file : String) (bundles : Array Bundle) (t : St) (P Q : Word) (L4 L5 : Array Word)
    (o4 o5 : Nat) (u4 u5 : Array Bool) (V W1 W2 : Lanes) (U U1 U2 : Array Bool) (l1 l2 : Nat) (r0 r1 r2 : List Snap)
    (ro : List OpRes) :
    OkWith (CpLast t P)
      (steps (tdProg file bundles) 4 (cpStB t P Q L4 L5 o4 o5 u4 u5 V W1 W2 U U1 U2 l1 l2 r0 r1 r2 ro 1)) := by
  have h : steps (tdProg file bundles) 4 (cpStB t P Q L4 L5 o4 o5 u4 u5 V W1 W2 U U1 U2 l1 l2 r0 r1 r2 ro 1) =
      steps (tdProg file bundles) 4 (cpStB t P Q L4 L5 o4 o5 u4 u5 V W1 W2 U U1 U2 l1 l2 r0 r1 r2 ro 1) := rfl
  cases t
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨_, _, rfl, rfl⟩, by mk_flags⟩

/-! ## The normal form at bundle 74 (`ld.laddr`, `rd`, `rmad`, `wr.straight`, `loop_begin`) -/

def cpStA (t : St) (P Q : Word) (L5 : Array Word) (o5 : Nat) (u5 : Array Bool)
    (V W1 W2 : Lanes) (U U1 U2 : Array Bool) (l1 l2 : Nat) (r0 r1 r2 : List Snap) (ro : List OpRes)
    (left : Nat) : St :=
  { t with
    pc := 74, halted := false, jump := none, fault := none,
    loops := [⟨74, 75, left⟩],
    inflight := [⟨1, L5, o5, u5⟩], sload := [],
    a := #[P, Q, t.a[2]!, t.a[3]!, t.a[4]!, t.a[5]!, t.a[6]!, t.a[7]!, t.a[8]!, t.a[9]!, t.a[10]!,
           t.a[11]!, t.a[12]!, t.a[13]!, t.a[14]!, t.a[15]!, t.a[16]!, t.a[17]!, t.a[18]!, t.a[19]!],
    rag := cpRag, sprec := cpSprec, auPrec := .single, vPrec := .halfFixed,
    vHist := .const .halfFixed, mode := cpMode,
    snaps := #[⟨2, V, U, .halfFixed⟩ :: r0, ⟨2, ones, known, .halfFixed⟩ :: r1,
               ⟨2, zeros, known, .halfFixed⟩ :: r2],
    ops := ⟨2, W1, .real, .halfFixed, l1, U1⟩ :: ⟨4, W2, .real, .halfFixed, l2, U2⟩ :: ro,
    vra := lit t.vra 256, vraU := lit t.vraU 512 }

/-- What bundle 74 leaves: the next line in flight, a new snapshot of R0, a new result, and R2
written from `W2`. -/
structure CpPostA (t : St) (P Q : Word) (L5 : Array Word) (o5 : Nat) (u5 : Array Bool)
    (V W1 W2 : Lanes) (l1 : Nat) (left : Nat) (U U1 U2 : Array Bool) (t' : St) : Prop where
  pc       : t'.pc = 75
  loops    : t'.loops = [⟨74, 75, left⟩]
  halted   : t'.halted = false
  jump     : t'.jump = none
  fault    : t'.fault = none
  sload    : t'.sload = []
  a_size   : t'.a.size = 20
  a0       : t'.a[0]! = P
  a1       : t'.a[1]! = Q + BitVec.ofNat 32 64
  kept_a   : kept [0, 1] 20 t'.a = kept [0, 1] 20 t.a
  g_eq     : t'.g = t.g
  rag      : t'.rag = cpRag
  mode     : t'.mode = cpMode
  sprec    : t'.sprec = cpSprec
  auPrec   : t'.auPrec = .single
  vPrec    : (t'.vPrec, t'.vHist) = (.halfFixed, .const .halfFixed)
  snaps_size : t'.snaps.size = 3
  vra_size : t'.vra.size = 256
  vraU_size : t'.vraU.size = 512
  inflight : ∃ u6, t'.inflight = [⟨0, L5, o5, u5⟩, ⟨2, lineOf t.dmem Q.toNat, Q.toNat % 64, u6⟩] ∧
    u6 = ((List.range 32).map fun j => mwU t.dmem t.dmemU (lineKey Q.toNat j)).toArray
  snaps0   : ∃ U' r, t'.snaps[0]! = ⟨1, s0Of t.vra, U', .halfFixed⟩ :: r ∧ (KnownU kR0 t.vraU → UOkN 64 U')
  snaps1   : ∃ r, t'.snaps[1]! = ⟨1, ones, known, .halfFixed⟩ :: r
  snaps2   : ∃ r, t'.snaps[2]! = ⟨1, zeros, known, .halfFixed⟩ :: r
  ops      : ∃ U' U'' r, t'.ops = ⟨1, rmadOf V, .real, .halfFixed, 74, U'⟩ :: ⟨3, W1, .real, .halfFixed, l1, U''⟩ :: r ∧
    (KnownA 64 U → UOkN 64 U') ∧ U'' = U1
  r2       : (t'.vra.toList.drop 64).take 32 = (List.range 32).map (fun j => wrOf (t.vra[64 + j]!) W2 j)
  dmem     : t'.dmem = t.dmem
  vraU_ok  : KnownU kR0 t.vraU → KnownA 64 U2 → UOk kCp t'.vraU
  dmemU    : t'.dmemU = t.dmemU

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **Bundle 74** inside the loop (its `loop_begin` finds the loop's frame). -/
theorem cp_a (file : String) (bundles : Array Bundle) (t : St) (P Q : Word) (L5 : Array Word)
    (o5 : Nat) (u5 : Array Bool) (V W1 W2 : Lanes) (U U1 U2 : Array Bool) (l1 l2 : Nat) (r0 r1 r2 : List Snap)
    (ro : List OpRes) (left : Nat) :
    OkWith (CpPostA t P Q L5 o5 u5 V W1 W2 l1 left U U1 U2)
      (steps (tdProg file bundles) 1 (cpStA t P Q L5 o5 u5 V W1 W2 U U1 U2 l1 l2 r0 r1 r2 ro left)) := by
  have h : steps (tdProg file bundles) 1 (cpStA t P Q L5 o5 u5 V W1 W2 U U1 U2 l1 l2 r0 r1 r2 ro left) =
      steps (tdProg file bundles) 1 (cpStA t P Q L5 o5 u5 V W1 W2 U U1 U2 l1 l2 r0 r1 r2 ro left) := rfl
  cases t
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, ⟨_, rfl, rfl⟩, ⟨_, _, rfl, by mk_flags⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, _, _, rfl, by mk_flags, rfl⟩, rfl, rfl,
    by mk_flags, rfl⟩

/-- Bundle 74 of the first iteration: no loop frame yet, the count from `set.loop g0, 2`. -/
def cpStA0 (t : St) (P Q : Word) (L5 : Array Word) (o5 : Nat) (u5 : Array Bool)
    (V W1 W2 : Lanes) (U U1 U2 : Array Bool) (l1 l2 : Nat) (r0 r1 r2 : List Snap) (ro : List OpRes)
    (m : Nat) : St :=
  { cpStA t P Q L5 o5 u5 V W1 W2 U U1 U2 l1 l2 r0 r1 r2 ro 0 with loops := [], loopCnt := some (Nat.succ m) }

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **Bundle 74 of the first iteration**: its `loop_begin` enters the loop with `m + 1`
iterations. -/
theorem cp_a0 (file : String) (bundles : Array Bundle) (t : St) (P Q : Word) (L5 : Array Word)
    (o5 : Nat) (u5 : Array Bool) (V W1 W2 : Lanes) (U U1 U2 : Array Bool) (l1 l2 : Nat) (r0 r1 r2 : List Snap)
    (ro : List OpRes) (m : Nat) (hc : Nat.succ m ≤ 65536) :
    OkWith (CpPostA t P Q L5 o5 u5 V W1 W2 l1 (Nat.succ m) U U1 U2)
      (steps (tdProg file bundles) 1 (cpStA0 t P Q L5 o5 u5 V W1 W2 U U1 U2 l1 l2 r0 r1 r2 ro m)) := by
  have h : steps (tdProg file bundles) 1 (cpStA0 t P Q L5 o5 u5 V W1 W2 U U1 U2 l1 l2 r0 r1 r2 ro m) =
      steps (tdProg file bundles) 1 (cpStA0 t P Q L5 o5 u5 V W1 W2 U U1 U2 l1 l2 r0 r1 r2 ro m) := rfl
  have hb : loopOver (Nat.succ m) = false := by simp only [loopOver, decide_eq_false_iff_not]; omega
  cases t
  conv at h => rhs; cbv
  simp only [hb] at h
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, ⟨_, rfl, rfl⟩, ⟨_, _, rfl, by mk_flags⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, _, _, rfl, by mk_flags, rfl⟩, rfl, rfl,
    by mk_flags, rfl⟩

end Vspa.Proofs
