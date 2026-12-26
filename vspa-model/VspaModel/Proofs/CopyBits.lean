/-
`pf_copybits_sx` of copybits.sx: a line copy that keeps every bit (docs/PROOFS.md).

    // Y[i] = X[i] for n lines of 32 words
    void pf_copybits_sx(uint32_t *Y, const uint32_t *X, unsigned n)

3n + 8 bundles: a prologue (0–4), the loop body 5–7 n times, and 8–10. The routine has no AU
instruction, so it neither needs an idle AU nor changes what the next routine finds there.

The invariant is stated before bundle 6 of iteration `i`: line `p = i - 1` (line 0 for `i = 0`) is
in R0 and is stored next, through `a2 = Y + 64 p`; line `i` is in flight. Line 0 is stored twice,
by iterations 0 and 1, so the number of lines already stored is `cbCnt i`.
-/
import VspaModel.Proofs.Copy
import VspaModel.Proofs.Programs.Copybits

namespace Vspa.Proofs

open Vspa Vspa.Machine Vspa.Proofs.Programs

attribute [local cbv_opaque] loopOver

def cbProg (file : String) (bundles : Array Bundle) : MProg :=
  ⟨file, bundles, copybitsCode, copybitsLabels, copybitsLoopEnd⟩

/-! ## The three pieces, run symbolically -/

/-- Before bundle 6: line `L` in flight, R0 to be stored through `a2 = R`. -/
def cbStB (t : St) (P Q R : Word) (L : Array Word) (o : Nat) (u : Array Bool) (left : Nat) : St :=
  { t with
    pc := 6, halted := false, jump := none, fault := none,
    loops := [⟨5, 7, left⟩], inflight := [⟨2, L, o, u⟩], sload := [],
    a := #[P, Q, R, t.a[3]!, t.a[4]!, t.a[5]!, t.a[6]!, t.a[7]!, t.a[8]!, t.a[9]!, t.a[10]!,
           t.a[11]!, t.a[12]!, t.a[13]!, t.a[14]!, t.a[15]!, t.a[16]!, t.a[17]!, t.a[18]!, t.a[19]!],
    rag := #[{}, {}, {}, {}, {}],
    snaps := #[t.snaps[0]!, t.snaps[1]!, t.snaps[2]!],
    vra := lit t.vra 256, vraU := lit t.vraU 512 }

/-- Before bundle 5: line `L` arrives in this bundle, the next one is at `a1 = Q`. -/
def cbStA (t : St) (P Q R : Word) (L : Array Word) (o : Nat) (u : Array Bool) (left : Nat) : St :=
  { cbStB t P Q R L o u left with pc := 5, inflight := [⟨0, L, o, u⟩] }

/-- What no bundle of the routine changes, and what each leaves. -/
structure CbKeep (t t' : St) : Prop where
  halted   : t'.halted = false
  jump     : t'.jump = none
  fault    : t'.fault = none
  sload    : t'.sload = []
  a_size   : t'.a.size = 20
  kept_a   : kept [0, 1, 2] 20 t'.a = kept [0, 1, 2] 20 t.a
  g_eq     : t'.g = t.g
  rag      : t'.rag = #[{}, {}, {}, {}, {}]
  snaps_size : t'.snaps.size = 3
  vra_size : t'.vra.size = 256
  vraU_size : t'.vraU.size = 512
  mode     : t'.mode = t.mode
  sprec    : t'.sprec = t.sprec
  kind     : t'.ops.head?.map (·.kind) = t.ops.head?.map (·.kind)

/-- The AU's records only grow older: the newest result keeps its kind. -/
macro "cb_kind" : tactic => `(tactic| (
  dsimp only
  rename_i ops _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  cases ops <;> rfl))

structure CbPostB (t : St) (P Q R : Word) (L : Array Word) (o : Nat) (u : Array Bool) (left : Nat)
    (t' : St) : Prop extends CbKeep t t' where
  pc       : t'.pc = 5
  loops    : t'.loops = [⟨5, 7, left⟩]
  inflight : t'.inflight = [⟨0, L, o, u⟩]
  a0       : t'.a[0]! = P + BitVec.ofNat 32 64
  a1       : t'.a[1]! = Q
  a2       : t'.a[2]! = P
  dmem     : t'.dmem = insChain t.dmem (lineKey R.toNat) (fun j => t.vra[j]!) 32
  dmemU    : KnownU kR0 t.vraU → t'.dmemU = ersChain t.dmemU (lineKey R.toNat) 32

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **Bundles 6 and 7** while the loop goes on: R0 is stored, the pointers step. -/
theorem cb_b (file : String) (bundles : Array Bundle) (t : St) (P Q R : Word) (L : Array Word)
    (o : Nat) (u : Array Bool) (m : Nat) :
    OkWith (CbPostB t P Q R L o u (m + 1)) (steps (cbProg file bundles) 2 (cbStB t P Q R L o u (m + 2))) := by
  have h : steps (cbProg file bundles) 2 (cbStB t P Q R L o u (m + 2)) =
      steps (cbProg file bundles) 2 (cbStB t P Q R L o u (m + 2)) := rfl
  cases t
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by cb_kind⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, by mk_flags⟩

structure CbPostA (t : St) (P Q R : Word) (L : Array Word) (u : Array Bool) (left : Nat)
    (t' : St) : Prop extends CbKeep t t' where
  pc       : t'.pc = 6
  loops    : t'.loops = [⟨5, 7, left⟩]
  inflight : ∃ u', t'.inflight = [⟨2, lineOf t.dmem Q.toNat, Q.toNat % 64, u'⟩] ∧
    u' = ((List.range 32).map fun j => mwU t.dmem t.dmemU (lineKey Q.toNat j)).toArray
  a0       : t'.a[0]! = P
  a1       : t'.a[1]! = Q + BitVec.ofNat 32 64
  a2       : t'.a[2]! = R
  r0       : t'.vra.toList.take 32 = (List.range 32).map (L[·]!)
  dmem     : t'.dmem = t.dmem
  dmemU    : t'.dmemU = t.dmemU
  vraU_ok  : KnownL u → UOk kR0 t'.vraU

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **Bundle 5** inside the loop: the line that arrives goes to R0, the next one is loaded. -/
theorem cb_a (file : String) (bundles : Array Bundle) (t : St) (P Q R : Word) (L : Array Word)
    (o : Nat) (u : Array Bool) (left : Nat) :
    OkWith (CbPostA t P Q R L u left) (steps (cbProg file bundles) 1 (cbStA t P Q R L o u left)) := by
  have h : steps (cbProg file bundles) 1 (cbStA t P Q R L o u left) =
      steps (cbProg file bundles) 1 (cbStA t P Q R L o u left) := rfl
  cases t
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by cb_kind⟩,
    rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, by mk_flags⟩

/-- The entry state in normal form. -/
def cbEntry (s : St) (Y X G : Word) : St :=
  { s with
    pc := 0, halted := false, jump := none, loops := [], sload := [], inflight := [], fault := none,
    snaps := #[s.snaps[0]!, s.snaps[1]!, s.snaps[2]!],
    a := #[Y, X, s.a[2]!, s.a[3]!, s.a[4]!, s.a[5]!, s.a[6]!, s.a[7]!, s.a[8]!,
           s.a[9]!, s.a[10]!, s.a[11]!, s.a[12]!, s.a[13]!, s.a[14]!, s.a[15]!, s.a[16]!,
           s.a[17]!, s.a[18]!, s.a[19]!],
    g := #[G, s.g[1]!, s.g[2]!, s.g[3]!, s.g[4]!, s.g[5]!, s.g[6]!, s.g[7]!, s.g[8]!,
           s.g[9]!, s.g[10]!, s.g[11]!],
    vra := lit s.vra 256, vraU := lit s.vraU 512 }

structure CbPro (s : St) (Y X G : Word) (m : Nat) (t : St) : Prop where
  halted   : t.halted = false
  jump     : t.jump = none
  fault    : t.fault = none
  sload    : t.sload = []
  a_size   : t.a.size = 20
  kept_a   : kept [0, 1, 2] 20 t.a = kept [0, 1, 2] 20 s.a
  kept_g   : kept [] 12 t.g = G :: kept [0] 12 s.g
  g_size   : t.g.size = 12
  rag      : t.rag = #[{}, {}, {}, {}, {}]
  snaps_size : t.snaps.size = 3
  vra_size : t.vra.size = 256
  vraU_size : t.vraU.size = 512
  mode     : t.mode = s.mode
  sprec    : t.sprec = s.sprec
  kind     : t.ops.head?.map (·.kind) = s.ops.head?.map (·.kind)
  pc       : t.pc = 6
  loops    : t.loops = [⟨5, 7, Nat.succ m⟩]
  a1       : t.a[1]! = X + BitVec.ofNat 32 64
  /-- `X'` is `a1` after the first load, which steps it by no lines. -/
  inflight : ∃ X' : Word, X' = X + BitVec.ofNat 32 0 ∧ ∃ u', t.inflight = [⟨2, lineOf s.dmem X'.toNat, X'.toNat % 64, u'⟩] ∧
    u' = ((List.range 32).map fun j => mwU s.dmem s.dmemU (lineKey X'.toNat j)).toArray
  a0       : t.a[0]! = Y
  a2       : t.a[2]! = Y
  r0       : t.vra.toList.take 32 = (List.range 32).map ((lineOf s.dmem X.toNat)[·]!)
  dmem     : t.dmem = s.dmem
  dmemU    : t.dmemU = s.dmemU
  vraU_ok  : MemOk s.dmem s.dmemU X.toNat → UOk kR0 t.vraU

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **The prologue and the first bundle 5**, for a count `m + 1`: its `loop_begin` enters the loop. -/
theorem cb_pro (file : String) (bundles : Array Bundle) (s : St) (Y X : Word) (m : Nat)
    (hm : Nat.succ m < 2 ^ 32) (hc : Nat.succ m ≤ 65536) :
    OkWith (CbPro s Y X (BitVec.ofFin ⟨Nat.succ m, hm⟩) m)
      (steps (cbProg file bundles) 6 (cbEntry s Y X (BitVec.ofFin ⟨Nat.succ m, hm⟩))) := by
  have h : steps (cbProg file bundles) 6 (cbEntry s Y X (BitVec.ofFin ⟨Nat.succ m, hm⟩)) =
      steps (cbProg file bundles) 6 (cbEntry s Y X (BitVec.ofFin ⟨Nat.succ m, hm⟩)) := rfl
  have hb : loopOver (Nat.succ m) = false := by simp only [loopOver, decide_eq_false_iff_not]; omega
  cases s
  conv at h => rhs; cbv
  simp only [hb] at h
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by cb_kind,
    rfl, rfl, rfl, ⟨_, rfl, _, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, by mk_flags⟩

/-- What the last iteration and the return leave. -/
structure CbLast (t : St) (P Q R : Word) (L : Array Word) (u : Array Bool) (t' : St) : Prop where
  halted   : t'.halted = true
  jump     : t'.jump = none
  fault    : t'.fault = none
  sload    : t'.sload = []
  loops    : t'.loops = []
  inflight : t'.inflight = []
  a_size   : t'.a.size = 20
  kept_a   : kept [0, 1, 2] 20 t'.a = kept [0, 1, 2] 20 t.a
  g_eq     : t'.g = t.g
  snaps_size : t'.snaps.size = 3
  vra_size : t'.vra.size = 256
  vraU_size : t'.vraU.size = 512
  mode     : t'.mode = t.mode
  sprec    : t'.sprec = t.sprec
  kind     : t'.ops.head?.map (·.kind) = t.ops.head?.map (·.kind)
  a0       : t'.a[0]! = P + BitVec.ofNat 32 64
  a1       : t'.a[1]! = Q
  a2       : t'.a[2]! = P + BitVec.ofNat 32 0
  dmem     : t'.dmem = insChain (insChain t.dmem (lineKey R.toNat) (fun j => t.vra[j]!) 32)
    (lineKey P.toNat) (fun j => L[j]!) 32
  dmemU    : KnownU kR0 t.vraU → KnownL u → t'.dmemU = ersChain (ersChain t.dmemU (lineKey R.toNat) 32)
    (lineKey P.toNat) 32

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- **Bundles 6–10**, when the loop ends: R0 and the last line are stored, the routine returns. -/
theorem cb_last (file : String) (bundles : Array Bundle) (t : St) (P Q R : Word) (L : Array Word)
    (o : Nat) (u : Array Bool) :
    OkWith (CbLast t P Q R L u) (steps (cbProg file bundles) 5 (cbStB t P Q R L o u 1)) := by
  have h : steps (cbProg file bundles) 5 (cbStB t P Q R L o u 1) =
      steps (cbProg file bundles) 5 (cbStB t P Q R L o u 1) := rfl
  cases t
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by cb_kind,
    rfl, rfl, rfl, rfl, by mk_flags⟩

/-! ## Memory with the first `k` lines copied -/

/-- DMEM after the first `k` lines of X were copied to Y. -/
def cbSpec (X Y : Word) (orig : Nat → Word) (k w : Nat) : Word :=
  if Y.toNat / 2 ≤ w ∧ w < Y.toNat / 2 + 32 * k then orig (X.toNat / 2 + (w - Y.toNat / 2)) else orig w

structure CbPre (X Y : Word) (n : Nat) : Prop where
  n_pos    : 0 < n
  x_align  : X.toNat % 64 = 0
  y_align  : Y.toNat % 64 = 0
  x_range  : X.toNat + 64 * n < 2 ^ 32
  y_range  : Y.toNat + 64 * n < 2 ^ 32
  disjoint : X.toNat / 2 + 32 * n ≤ Y.toNat / 2 ∨ Y.toNat / 2 + 32 * n ≤ X.toNat / 2
  /-- The `set.loop` count: the ISS stops on more than 65536 (`Machine.loopOver`). -/
  n_le     : n ≤ 65536

/-- Storing line `p` after `k ≥ p` lines. -/
theorem cbSpec_store {X Y P : Word} {orig : Nat → Word} {k p : Nat} {D : Std.HashMap Nat Word} {v : Nat → Word}
    (hy : Y.toNat % 64 = 0) (hP : P.toNat = Y.toNat + 64 * p) (hpk : p ≤ k)
    (hD : ∀ w, D.getD w 0#32 = cbSpec X Y orig k w)
    (hv : ∀ j, j < 32 → v j = orig (X.toNat / 2 + 32 * p + j)) (w : Nat) :
    (insChain D (lineKey P.toNat) v 32).getD w 0#32 = cbSpec X Y orig (max k (p + 1)) w := by
  have hkey : ∀ j, lineKey P.toNat j = Y.toNat / 2 + 32 * p + j := fun j => by
    show P.toNat / 64 * 32 + j = _
    rw [hP]; omega
  rw [getD_insChain]
  by_cases hw : Y.toNat / 2 + 32 * p ≤ w ∧ w < Y.toNat / 2 + 32 * p + 32
  · rw [updChain_hit _ _ _ 32 w (w - (Y.toNat / 2 + 32 * p)) (by omega) (by rw [hkey]; omega)
      (fun j _ hne => by rw [hkey]; omega), hv _ (by omega)]
    unfold cbSpec
    rw [if_pos ⟨by omega, by omega⟩]
    congr 1; omega
  · rw [updChain_miss _ _ _ 32 w (fun j hj => by rw [hkey]; omega)]
    refine (hD w).trans ?_
    unfold cbSpec
    by_cases h : Y.toNat / 2 ≤ w ∧ w < Y.toNat / 2 + 32 * k
    · rw [if_pos h, if_pos ⟨h.1, by omega⟩]
    · rw [if_neg h, if_neg (by omega)]

theorem cbSpecU_store {Y P : Word} {origU : Nat → Bool} {k p : Nat} {D : Std.HashMap Nat Word}
    {U : Std.HashSet Nat} {v : Nat → Word}
    (hy : Y.toNat % 64 = 0) (hP : P.toNat = Y.toNat + 64 * p) (hpk : p ≤ k)
    (hU : ∀ w, mwU D U w = cpSpecU Y origU k w) (w : Nat) :
    mwU (insChain D (lineKey P.toNat) v 32) (ersChain U (lineKey P.toNat) 32) w =
      cpSpecU Y origU (max k (p + 1)) w := by
  have hkey : ∀ j, lineKey P.toNat j = Y.toNat / 2 + 32 * p + j := fun j => by
    show P.toNat / 64 * 32 + j = _
    rw [hP]; omega
  by_cases hw : Y.toNat / 2 + 32 * p ≤ w ∧ w < Y.toNat / 2 + 32 * p + 32
  · have hj : lineKey P.toNat (w - (Y.toNat / 2 + 32 * p)) = w := by rw [hkey]; omega
    conv => lhs; rw [← hj]
    rw [mwU_chain_self _ _ _ _ 32 _ (by omega)]
    unfold cpSpecU
    rw [if_pos ⟨by omega, by omega⟩]
  · rw [mwU_chain_ne _ _ _ _ 32 w (fun j hj => by rw [hkey]; omega), hU]
    unfold cpSpecU
    by_cases h : Y.toNat / 2 ≤ w ∧ w < Y.toNat / 2 + 32 * k
    · rw [if_pos h, if_pos ⟨h.1, by omega⟩]
    · rw [if_neg h, if_neg (by omega)]

/-- The source lines stay. -/
theorem cbSpec_src {X Y : Word} {orig : Nat → Word} {n k w : Nat} (hk : k ≤ n)
    (hw : X.toNat / 2 ≤ w ∧ w < X.toNat / 2 + 32 * n)
    (hd : X.toNat / 2 + 32 * n ≤ Y.toNat / 2 ∨ Y.toNat / 2 + 32 * n ≤ X.toNat / 2) :
    cbSpec X Y orig k w = orig w := by
  unfold cbSpec; rw [if_neg (by omega)]

/-- The lines stored before bundle 6 of iteration `i`. -/
def cbCnt (i : Nat) : Nat := if i = 0 then 0 else max 1 (i - 1)

theorem cbCnt_succ (i : Nat) : max (cbCnt i) (i - 1 + 1) = cbCnt (i + 1) ∧ i - 1 ≤ cbCnt i := by
  unfold cbCnt
  split <;> simp <;> omega

/-- The words the routine reads are known. -/
def CbKnown (X : Word) (n : Nat) (origU : Nat → Bool) : Prop :=
  ∀ w, X.toNat / 2 ≤ w → w < X.toNat / 2 + 32 * n → origU w = false

/-! ## The loop -/

structure CbInv (s : St) (X Y : Word) (n : Nat) (kg : List Word) (i : Nat) (t : St) : Prop where
  halted   : t.halted = false
  jump     : t.jump = none
  fault    : t.fault = none
  sload    : t.sload = []
  a_size   : t.a.size = 20
  ka       : kept [0, 1, 2] 20 t.a = kept [0, 1, 2] 20 s.a
  kg       : kept [] 12 t.g = kg
  g_size   : t.g.size = 12
  rag      : t.rag = #[{}, {}, {}, {}, {}]
  snaps_size : t.snaps.size = 3
  vra_size : t.vra.size = 256
  vraU_size : t.vraU.size = 512
  mode     : t.mode = s.mode
  sprec    : t.sprec = s.sprec
  kind     : t.ops.head?.map (·.kind) = s.ops.head?.map (·.kind)
  pc       : t.pc = 6
  loops    : t.loops = [⟨5, 7, n - i⟩]
  inflight : ∃ o u, t.inflight = [⟨2, srcLine s.memWord X i, o, u⟩] ∧ (CbKnown X n s.memWordU → KnownL u)
  a0       : (t.a[0]!).toNat = Y.toNat + 64 * i
  a1       : (t.a[1]!).toNat = X.toNat + 64 * (i + 1)
  a2       : (t.a[2]!).toNat = Y.toNat + 64 * (i - 1)
  r0       : ∀ j, j < 32 → t.vra[j]! = s.memWord (X.toNat / 2 + 32 * (i - 1) + j)
  mem      : ∀ w, t.memWord w = cbSpec X Y s.memWord (cbCnt i) w
  vraU_ok  : CbKnown X n s.memWordU → KnownU kR0 t.vraU
  memU     : CbKnown X n s.memWordU → ∀ w, t.memWordU w = cpSpecU Y s.memWordU (cbCnt i) w

theorem cbStB_eq (t : St) (L : Array Word) (o : Nat) (u : Array Bool) (left : Nat) (hpc : t.pc = 6)
    (hh : t.halted = false) (hj : t.jump = none) (hf : t.fault = none) (hl : t.loops = [⟨5, 7, left⟩])
    (hi : t.inflight = [⟨2, L, o, u⟩]) (hs : t.sload = []) (ha : t.a.size = 20)
    (hrag : t.rag = #[{}, {}, {}, {}, {}]) (hn : t.snaps.size = 3) (hv : t.vra.size = 256)
    (hu : t.vraU.size = 512) : t = cbStB t (t.a[0]!) (t.a[1]!) (t.a[2]!) L o u left := by
  have hA := Array.eq_lit20 t.a ha
  have hN := Array.eq_lit3 t.snaps hn
  rcases t with ⟨a, g, creg, vra, vraU, rag, sprec, auPrec, vPrec, mode, snaps, ops, inflight, sload,
    dataReg, dmem, dmemU, loops, br, rot, loopCnt, pc0, k, jump, halted, notes, fault, nco⟩
  simp only at hpc hh hj hf hl hi hs hrag hA hN hv hu ⊢
  subst hpc hh hj hf hl hi hs hrag
  simp only [cbStB, lit_eq _ _ hv, lit_eq _ _ hu]
  rw [← hN, ← hA]

theorem cbStA_eq (t : St) (L : Array Word) (o : Nat) (u : Array Bool) (left : Nat) (hpc : t.pc = 5)
    (hh : t.halted = false) (hj : t.jump = none) (hf : t.fault = none) (hl : t.loops = [⟨5, 7, left⟩])
    (hi : t.inflight = [⟨0, L, o, u⟩]) (hs : t.sload = []) (ha : t.a.size = 20)
    (hrag : t.rag = #[{}, {}, {}, {}, {}]) (hn : t.snaps.size = 3) (hv : t.vra.size = 256)
    (hu : t.vraU.size = 512) : t = cbStA t (t.a[0]!) (t.a[1]!) (t.a[2]!) L o u left := by
  have hA := Array.eq_lit20 t.a ha
  have hN := Array.eq_lit3 t.snaps hn
  rcases t with ⟨a, g, creg, vra, vraU, rag, sprec, auPrec, vPrec, mode, snaps, ops, inflight, sload,
    dataReg, dmem, dmemU, loops, br, rot, loopCnt, pc0, k, jump, halted, notes, fault, nco⟩
  simp only at hpc hh hj hf hl hi hs hrag hA hN hv hu ⊢
  subst hpc hh hj hf hl hi hs hrag
  simp only [cbStA, cbStB, lit_eq _ _ hv, lit_eq _ _ hu]
  rw [← hN, ← hA]

theorem cb_step (file : String) (bundles : Array Bundle) (s : St) (X Y : Word) (n : Nat) (kg : List Word)
    (hpre : CbPre X Y n) (i : Nat) (hi : i + 1 < n) (t : St) (hI : CbInv s X Y n kg i t) :
    OkWith (CbInv s X Y n kg (i + 1)) (steps (cbProg file bundles) 3 t) := by
  obtain ⟨o, u, hinf, kinf⟩ := hI.inflight
  obtain ⟨m, hm⟩ : ∃ m, n - i = m + 2 := ⟨n - i - 2, by omega⟩
  have hxr := hpre.x_range; have hyr := hpre.y_range; have hxa := hpre.x_align
  have ht := cbStB_eq t _ o u (m + 2) hI.pc hI.halted hI.jump hI.fault (by rw [hI.loops, hm]) hinf hI.sload
    hI.a_size hI.rag hI.snaps_size hI.vra_size hI.vraU_size
  obtain ⟨t1, h1, B⟩ := cb_b file bundles t (t.a[0]!) (t.a[1]!) (t.a[2]!) (srcLine s.memWord X i) o u m
  have h1 : steps (cbProg file bundles) 2 t = .ok t1 := (congrArg _ ht).trans h1
  have ht1 := cbStA_eq t1 _ o u (m + 1) B.pc B.halted B.jump B.fault B.loops B.inflight B.sload B.a_size B.rag
    B.snaps_size B.vra_size B.vraU_size
  obtain ⟨t2, h2, A⟩ := cb_a file bundles t1 (t1.a[0]!) (t1.a[1]!) (t1.a[2]!) (srcLine s.memWord X i) o u (m + 1)
  have h2 : steps (cbProg file bundles) 1 t1 = .ok t2 := (congrArg _ ht1).trans h2
  obtain ⟨c1, c2⟩ := cbCnt_succ i
  have hcn : cbCnt (i + 1) ≤ n := by unfold cbCnt; split <;> simp <;> omega
  have hmem1 : ∀ w, t1.dmem.getD w 0#32 = cbSpec X Y s.memWord (cbCnt (i + 1)) w := fun w => by
    rw [B.dmem, ← c1]
    exact cbSpec_store hpre.y_align hI.a2 c2 hI.mem hI.r0 w
  have hU1 : CbKnown X n s.memWordU → ∀ w, mwU t1.dmem t1.dmemU w = cpSpecU Y s.memWordU (cbCnt (i + 1)) w :=
    fun hk w => by
      rw [B.dmem, B.dmemU (hI.vraU_ok hk), ← c1]
      exact cbSpecU_store hpre.y_align hI.a2 c2 (hI.memU hk) w
  have hQ : (t1.a[1]!).toNat = X.toNat + 64 * (i + 1) := by rw [B.a1, hI.a1]
  refine ⟨t2, steps_trans h1 h2, ?_⟩
  exact
    { halted := A.halted, jump := A.jump, fault := A.fault, sload := A.sload, a_size := A.a_size
      ka := by rw [A.kept_a, B.kept_a]; exact hI.ka
      kg := by rw [A.g_eq, B.g_eq]; exact hI.kg
      g_size := by rw [A.g_eq, B.g_eq]; exact hI.g_size
      rag := A.rag, snaps_size := A.snaps_size, vra_size := A.vra_size, vraU_size := A.vraU_size
      mode := by rw [A.mode, B.mode]; exact hI.mode
      sprec := by rw [A.sprec, B.sprec]; exact hI.sprec
      kind := by rw [A.kind, B.kind]; exact hI.kind
      pc := A.pc
      loops := by rw [A.loops, show n - (i + 1) = m + 1 by omega]
      inflight := by
        obtain ⟨u', h, e⟩ := A.inflight
        refine ⟨(t1.a[1]!).toNat % 64, u', ?_, fun hk => ?_⟩
        · rw [h, lineOf_eq t1.dmem s.memWord X (i + 1) _ hxa hQ (fun j hj => by
            rw [hmem1, cbSpec_src hcn (by omega) hpre.disjoint])]
        · rw [e]
          apply knownL_of
          intro j hj
          have ek : lineKey (t1.a[1]!).toNat j = X.toNat / 2 + 32 * (i + 1) + j := by
            show (t1.a[1]!).toNat / 64 * 32 + j = _
            rw [hQ]; omega
          have hd := hpre.disjoint
          rw [ek, hU1 hk, cpSpecU_miss _ _ _ _ (by omega)]
          exact hk _ (by omega) (by omega)
      a0 := by rw [A.a0, B.a0, toNat_add_lit _ _ (by rw [hI.a0]; omega), hI.a0]; omega
      a1 := by rw [A.a1, toNat_add_lit _ _ (by rw [hQ]; omega), hQ]; omega
      a2 := by rw [A.a2, B.a2, hI.a0]; simp
      r0 := fun j hj => by
        rw [getElem!_of_take _ _ A.r0 j hj (by rw [A.vra_size]; omega), map_range_getElem! _ _ _ hj,
          srcLine_get _ _ _ _ hj]
        simp
      mem := fun w => by
        show t2.dmem.getD w 0#32 = _
        rw [A.dmem]; exact hmem1 w
      vraU_ok := fun hk => UOk.known (A.vraU_ok (kinf hk))
      memU := fun hk w => by
        show mwU t2.dmem t2.dmemU w = _
        rw [A.dmem, A.dmemU]; exact hU1 hk w }


/-! ## The contract -/

theorem cbEntry_eq (s : St) (hs : Fresh s) :
    { s with pc := 0 } = cbEntry s (s.a[0]!) (s.a[1]!) (s.g[0]!) := by
  rw [hs.eq 0]
  simp only [cbEntry, freshSt, lit_eq _ _ hs.vra_size, lit_eq _ _ hs.vraU_size]

theorem cb_start (file : String) (bundles : Array Bundle) (s : St) (Y X : Word) (m : Nat)
    (hm : Nat.succ m < 2 ^ 32) (hpre : CbPre X Y (Nat.succ m)) :
    OkWith (CbInv s X Y (Nat.succ m) (BitVec.ofFin ⟨Nat.succ m, hm⟩ :: kept [0] 12 s.g) 0)
      (steps (cbProg file bundles) 6 (cbEntry s Y X (BitVec.ofFin ⟨Nat.succ m, hm⟩))) := by
  obtain ⟨t, h, P⟩ := cb_pro file bundles s Y X m hm hpre.n_le
  refine ⟨t, h, ?_⟩
  have hxa := hpre.x_align; have hxr := hpre.x_range
  have hl : lineOf s.dmem X.toNat = srcLine s.memWord X 0 :=
    lineOf_eq s.dmem s.memWord X 0 _ hxa (by omega) (fun _ _ => rfl)
  have hk0 : ∀ j, lineKey X.toNat j = X.toNat / 2 + j := fun j => by
    show X.toNat / 64 * 32 + j = _
    omega
  have hKn : CbKnown X (Nat.succ m) s.memWordU → ∀ j, j < 32 → mwU s.dmem s.dmemU (lineKey X.toNat j) = false :=
    fun hk j hj => by rw [hk0]; exact hk _ (by omega) (by omega)
  exact
    { halted := P.halted, jump := P.jump, fault := P.fault, sload := P.sload, a_size := P.a_size
      ka := P.kept_a, kg := P.kept_g, g_size := P.g_size, rag := P.rag, snaps_size := P.snaps_size
      vra_size := P.vra_size, vraU_size := P.vraU_size, mode := P.mode, sprec := P.sprec, kind := P.kind
      pc := P.pc, loops := by rw [P.loops, Nat.sub_zero]
      inflight := by
        obtain ⟨X', e', u', h, e⟩ := P.inflight
        rw [BitVec.add_zero] at e'
        rw [e'] at h e
        exact ⟨X.toNat % 64, u', by rw [h, hl], fun hk => by rw [e]; exact knownL_of _ (hKn hk)⟩
      a0 := by rw [P.a0]; omega
      a1 := by rw [P.a1, toNat_add_lit _ _ (by omega)]
      a2 := by rw [P.a2]; omega
      r0 := fun j hj => by
        rw [getElem!_of_take _ _ P.r0 j hj (by rw [P.vra_size]; omega), map_range_getElem! _ _ _ hj, hl,
          srcLine_get _ _ _ _ hj]
      mem := fun w => by
        show t.dmem.getD w 0#32 = _
        rw [P.dmem]
        unfold cbSpec
        rw [if_neg (by simp [cbCnt])]; rfl
      vraU_ok := fun hk => UOk.known (P.vraU_ok (hKn hk))
      memU := fun _ w => by
        show mwU t.dmem t.dmemU w = _
        rw [P.dmem, P.dmemU, cpSpecU_miss _ _ _ _ (by simp [cbCnt]; omega)]; rfl }

theorem cbProg_eq (p : MProg)
    (hp : (p.code, p.labels, p.loopEnd) = (copybitsCode, copybitsLabels, copybitsLoopEnd)) :
    p = cbProg p.file p.bundles := by
  obtain ⟨file, bundles, code, labels, loopEnd⟩ := p
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl, rfl⟩ := hp
  rfl

/-- **Contract of `pf_copybits_sx`.** For every program whose decoded text is copybits.sx and every
fresh machine state whose `a0` (Y), `a1` (X) and `g0` (n) meet `CbPre`, whatever the AU holds: the
routine returns without a fault; word `g` of Y is word `g` of X for every `g < 32 n`; DMEM outside Y
is unchanged, and so are `a3`–`a19` and all `g` registers; `a0`, `a1` end behind Y and X, `a2` at
Y's last line. The control state is at rest, and the AU is as ready for the next routine as before. If
the words of X are known, so are those of Y, and every other word keeps its flag. -/
theorem copybits_contract (p : MProg)
    (hp : (p.code, p.labels, p.loopEnd) = (copybitsCode, copybitsLabels, copybitsLoopEnd))
    (s : St) (hs : Fresh s) (hpre : CbPre (s.a[1]!) (s.a[0]!) (s.g[0]!).toNat) :
    ∃ t, run p "_pf_copybits_sx" s = .ok t ∧
      (∀ g, g < 32 * (s.g[0]!).toNat →
        t.memWord ((s.a[0]!).toNat / 2 + g) = s.memWord ((s.a[1]!).toNat / 2 + g)) ∧
      (∀ w, (w < (s.a[0]!).toNat / 2 ∨ (s.a[0]!).toNat / 2 + 32 * (s.g[0]!).toNat ≤ w) →
        t.memWord w = s.memWord w) ∧
      kept [0, 1, 2] 20 t.a = kept [0, 1, 2] 20 s.a ∧ kept [] 12 t.g = kept [] 12 s.g ∧ t.sload = [] ∧
      (t.a[0]!).toNat = (s.a[0]!).toNat + 64 * (s.g[0]!).toNat ∧
      (t.a[1]!).toNat = (s.a[1]!).toNat + 64 * (s.g[0]!).toNat ∧
      (t.a[2]!).toNat = (s.a[0]!).toNat + 64 * ((s.g[0]!).toNat - 1) ∧
      t.fault = none ∧ Fresh { t with halted := false } ∧ (AuReady s → AuReady t) ∧
      (CbKnown (s.a[1]!) (s.g[0]!).toNat s.memWordU →
        (∀ g, g < 32 * (s.g[0]!).toNat → t.memWordU ((s.a[0]!).toNat / 2 + g) = false) ∧
        (∀ w, (w < (s.a[0]!).toNat / 2 ∨ (s.a[0]!).toNat / 2 + 32 * (s.g[0]!).toNat ≤ w) →
          t.memWordU w = s.memWordU w)) := by
  rw [cbProg_eq p hp]
  generalize p.file = file
  generalize p.bundles = bundles
  rw [run_eq _ _ _ 0 rfl, cbEntry_eq s hs]
  have hkg : kept [] 12 s.g = s.g[0]! :: kept [0] 12 s.g := by
    rw [Array.eq_lit12 s.g hs.g_size]; rfl
  rw [hkg]
  generalize hY : s.a[0]! = Y at hpre ⊢
  generalize hX : s.a[1]! = X at hpre ⊢
  obtain ⟨m, hm⟩ : ∃ m, (s.g[0]!).toNat = Nat.succ m := ⟨(s.g[0]!).toNat - 1, by have := hpre.n_pos; omega⟩
  have hlt : Nat.succ m < 2 ^ 32 := hm ▸ (s.g[0]!).isLt
  have hG : s.g[0]! = BitVec.ofFin ⟨Nat.succ m, hlt⟩ := BitVec.eq_of_toNat_eq (by rw [hm]; rfl)
  rw [hm] at hpre ⊢
  rw [hG]
  obtain ⟨t1, h1, I0⟩ := cb_start file bundles s Y X m hlt hpre
  obtain ⟨tn, hn, In⟩ := iterate (p := cbProg file bundles)
    (I := CbInv s X Y (Nat.succ m) (BitVec.ofFin ⟨Nat.succ m, hlt⟩ :: kept [0] 12 s.g))
    (L := 3) (N := m) (fun i hi t hI => cb_step file bundles s X Y _ _ hpre i (by omega) t hI) m (Nat.le_refl _) t1 I0
  obtain ⟨o, u, hinf, kinf⟩ := In.inflight
  have htn := cbStB_eq tn _ o u 1 In.pc In.halted In.jump In.fault
    (by rw [In.loops, show Nat.succ m - m = 1 by omega]) hinf In.sload In.a_size In.rag In.snaps_size In.vra_size
    In.vraU_size
  obtain ⟨tf, hf, C⟩ := cb_last file bundles tn (tn.a[0]!) (tn.a[1]!) (tn.a[2]!) (srcLine s.memWord X m) o u
  have hf : steps (cbProg file bundles) 5 tn = .ok tf := (congrArg _ htn).trans hf
  have hall := steps_trans (steps_trans h1 hn) hf
  have hnl := hpre.n_le; have hyr := hpre.y_range; have hya := hpre.y_align
  obtain ⟨c1, c2⟩ := cbCnt_succ m
  have hcl : max (cbCnt (m + 1)) (m + 1) = m + 1 ∧ m ≤ cbCnt (m + 1) := by
    unfold cbCnt; simp <;> omega
  have hmem : ∀ w, tf.memWord w = cbSpec X Y s.memWord (m + 1) w := fun w => by
    show tf.dmem.getD w 0#32 = _
    rw [C.dmem, ← hcl.1]
    refine cbSpec_store hya In.a0 hcl.2 (fun w => ?_) (fun j hj => srcLine_get _ _ _ _ hj) w
    rw [← c1]
    exact cbSpec_store hya In.a2 c2 In.mem In.r0 w
  have hmemU : CbKnown X (Nat.succ m) s.memWordU → ∀ w, tf.memWordU w = cpSpecU Y s.memWordU (m + 1) w :=
    fun hk w => by
      show mwU tf.dmem tf.dmemU w = _
      rw [C.dmem, C.dmemU (In.vraU_ok hk) (kinf hk), ← hcl.1]
      refine cbSpecU_store hya In.a0 hcl.2 (fun w => ?_) w
      rw [← c1]
      exact cbSpecU_store hya In.a2 c2 (In.memU hk) w
  refine ⟨tf, ?_, fun g hg => ?_, fun w hw => ?_, by rw [C.kept_a]; exact In.ka, by rw [C.g_eq]; exact In.kg,
    C.sload, ?_, ?_, ?_, C.fault, ⟨C.a_size, by show tf.g.size = 12; rw [C.g_eq]; exact In.g_size, C.snaps_size, rfl, C.jump,
      C.loops, C.sload, C.inflight, C.fault, C.vra_size, C.vraU_size⟩, fun hr => ?_,
    fun hk => ⟨fun g hg => ?_, fun w hw => ?_⟩⟩
  · rw [show (10000000 : Nat) = (6 + m * 3 + 5) + (10000000 - (6 + m * 3 + 5) - 1 + 1) by omega,
      runFuel_of_steps hall, runFuel_halted _ _ _ C.halted C.fault]
  · rw [hmem]; unfold cbSpec
    rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  · rw [hmem]; unfold cbSpec
    rw [if_neg (by omega)]
  · rw [C.a0, toNat_add_lit _ _ (by rw [In.a0]; omega), In.a0]; omega
  · rw [C.a1, In.a1]
  · rw [C.a2, BitVec.add_zero, In.a0]; simp
  · refine ⟨?_, by rw [C.mode, In.mode]; exact hr.mode_size, by rw [C.mode, In.mode]; exact hr.sign1,
      by rw [C.mode, In.mode]; exact hr.sign2, by rw [C.sprec, In.sprec]; exact hr.sprec_size⟩
    have hkd := C.kind.trans In.kind
    rcases hr.ops with h | ⟨o', r, h, h'⟩
    · rw [h] at hkd
      cases ho : tf.ops with
      | nil => exact .inl rfl
      | cons x xs => rw [ho] at hkd; simp at hkd
    · rw [h] at hkd
      cases ho : tf.ops with
      | nil => exact .inl rfl
      | cons x xs =>
        rw [ho] at hkd
        simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hkd
        exact .inr ⟨x, xs, rfl, hkd.trans h'⟩
  · rw [hmemU hk]; exact cpSpecU_hit _ _ _ _ hg
  · rw [hmemU hk]; exact cpSpecU_miss _ _ _ _ hw

end Vspa.Proofs
