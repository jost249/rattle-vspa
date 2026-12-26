/-
`pf_copy_sx` of timedomain.sx, part 2: the loop invariant over the AU-pipeline normal forms of
`CopyIter.lean`, the prologue, and the contract (docs/PROOFS.md).

    // Y = hfx(X * 1): copy through the AU.
    void pf_copy_sx(uint32_t *Y, const uint32_t *X, unsigned n)

Shape of the run (22 + 2n bundles): set-up 55–63 (`clr.VRA`, pointers, precisions, S-modes,
`set.loop g0, 2`), five pipeline-filling iterations 64–73, the loop body 74–75 n times,
`rts` and two `fnop`s.
-/
import VspaModel.Proofs.CopyPro
import VspaModel.Proofs.Bitrev

namespace Vspa.Proofs

open Vspa Vspa.Machine Vspa.Proofs.Programs
open Vspa.Arith.Lane (Prec SignMod srcConv wrConv one zero rmad)

/-! ## The specification -/

/-- One halfword through the AU: `hfx(x · 1 + 0)` (`half_fixed` source, `rmad` with S1 = 1 and
S2 = 0, `half_fixed` write-back). -/
def cpHalf (h : BitVec 16) : BitVec 16 :=
  (wrConv .halfFixed (rmad (srcConv .halfFixed (h.setWidth 32)) one zero)).setWidth 16

/-- One word through the AU, halfword by halfword. -/
def copyWord (w : Word) : Word :=
  (cpHalf (w.setWidth 16)).setWidth 32 ||| ((cpHalf ((w >>> 16).setWidth 16)).setWidth 32 <<< 16)

/-- DMEM after the first `n` lines were copied: word `g` of Y is `copyWord` of word `g` of X. -/
def cpSpec (X Y : Word) (orig : Nat → Word) (n : Nat) : Nat → Word :=
  updChain orig (fun g => Y.toNat / 2 + g) (fun g => copyWord (orig (X.toNat / 2 + g))) (32 * n)

/-- Line `k` of X, as the array a line load delivers. -/
def srcLine (orig : Nat → Word) (X : Word) (k : Nat) : Array Word :=
  ((List.range 32).map fun j => orig (X.toNat / 2 + 32 * k + j)).toArray

/-- The preconditions: `n ≥ 1` lines, both buffers line aligned and in range, and the `n + 5`
lines the routine reads from X (it loads five lines ahead) disjoint from the `n` lines of Y. -/
structure CpPre (X Y : Word) (n : Nat) : Prop where
  n_pos    : 0 < n
  x_align  : X.toNat % 64 = 0
  y_align  : Y.toNat % 64 = 0
  x_range  : X.toNat + 64 * (n + 6) < 2 ^ 32
  y_range  : Y.toNat + 64 * (n + 1) < 2 ^ 32
  disjoint : X.toNat / 2 + 32 * (n + 5) ≤ Y.toNat / 2 ∨ Y.toNat / 2 + 32 * n ≤ X.toNat / 2
  /-- The `set.loop` count: the ISS stops on more than 65536 (`Machine.loopOver`); the run
  (`22 + 2n` bundles) then fits the fuel of `Machine.run`. -/
  n_le     : n ≤ 65536

/-- The AU pipeline holds nothing from the caller: no result in V, no source snapshot, no line
in the data register. (The routine's first `wr` and `rmad` run before its own results and
snapshots exist; in the model they then read the caller's, and a caller's `cmad` result would
make `wr.straight` fail.) -/
structure AuIdle (s : St) : Prop where
  ops     : s.ops = []
  snaps   : s.snaps = #[[], [], []]
  dataReg : s.dataReg = none
  /-- The three S-mode registers; S1 and S2 have no sign modifiers (only `set.Smode` writes
  them, and it writes S0's only). -/
  mode_size : s.mode.size = 3
  sign1   : (s.mode[1]!).sign = {}
  sign2   : (s.mode[2]!).sign = {}
  /-- The three S-port precisions (`set.prec` writes all three). -/
  sprec_size : s.sprec.size = 3

/-! ## Lane lemmas -/

theorem wrWord_eq (old : Word) (x y : BitVec 16) :
    wrWord old x y = x.setWidth 32 ||| (y.setWidth 32 <<< 16) := by
  unfold wrWord
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_setWidth, BitVec.getElem_shiftLeft]
  by_cases h : i < 16
  · simp [h, hiMask_lo i hi h, loMask_lo i hi h]
  · simp [h, loMask_hi i hi h, BitVec.getLsbD_of_ge x i (by omega)]

theorem list_toArray_getElem! {α : Type} [Inhabited α] (f : Nat → α) (n k : Nat) (hk : k < n) :
    ((List.range n).map f).toArray[k]! = f k := by
  rw [getElem!_pos _ k (by simp; omega)]
  simp

theorem s0Of_even (A : Array Word) (j : Nat) (hj : j < 32) :
    (s0Of A)[2 * j]! = srcConv .halfFixed (((A[j]!).setWidth 16).setWidth 32) := by
  unfold s0Of
  rw [list_toArray_getElem! _ _ _ (by omega)]
  have e1 : (2 * j % 2 == 0) = true := by simp
  have e2 : 2 * j / 2 = j := by omega
  simp only [e1, e2, if_true]

theorem s0Of_odd (A : Array Word) (j : Nat) (hj : j < 32) :
    (s0Of A)[2 * j + 1]! = srcConv .halfFixed ((((A[j]!) >>> 16).setWidth 16).setWidth 32) := by
  unfold s0Of
  rw [list_toArray_getElem! _ _ _ (by omega)]
  have e1 : ((2 * j + 1) % 2 == 0) = false := by simp
  have e2 : (2 * j + 1) / 2 = j := by omega
  simp only [e1, e2, Bool.false_eq_true, if_false]

theorem rmadOf_get (V : Lanes) (k : Nat) (hk : k < 64) : (rmadOf V)[k]! = rmad V[k]! one zero := by
  unfold rmadOf
  rw [list_toArray_getElem! _ _ _ hk]

/-- R2 after `wr.straight` of `rmad(S0 = line A, 1, 0)`: the copied words of `A`. -/
theorem wrOf_copy (old : Word) (A : Array Word) (j : Nat) (hj : j < 32) :
    wrOf old (rmadOf (s0Of A)) j = copyWord (A[j]!) := by
  unfold wrOf copyWord cpHalf
  rw [wrWord_eq, rmadOf_get _ _ (by omega), rmadOf_get _ _ (by omega), s0Of_even _ _ hj, s0Of_odd _ _ hj]

/-- `s0Of` reads only the first 32 words. -/
theorem s0Of_congr (A B : Array Word) (h : ∀ j, j < 32 → A[j]! = B[j]!) : s0Of A = s0Of B := by
  unfold s0Of
  congr 1
  apply List.map_congr_left
  intro k hk
  have hk' : k / 2 < 32 := by simp at hk; omega
  rw [h _ hk']

theorem srcLine_get (orig : Nat → Word) (X : Word) (k j : Nat) (hj : j < 32) :
    (srcLine orig X k)[j]! = orig (X.toNat / 2 + 32 * k + j) :=
  list_toArray_getElem! _ _ _ hj

/-- A line read from a DMEM that agrees with `orig` on it. -/
theorem lineOf_eq (D : Std.HashMap Nat Word) (orig : Nat → Word) (X : Word) (k ha : Nat)
    (hx : X.toNat % 64 = 0) (hha : ha = X.toNat + 64 * k)
    (hD : ∀ j, j < 32 → D.getD (X.toNat / 2 + 32 * k + j) 0#32 = orig (X.toNat / 2 + 32 * k + j)) :
    lineOf D ha = srcLine orig X k := by
  unfold lineOf srcLine
  congr 1
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  have e : Nat.add (Nat.mul (Nat.div ha 64) 32) j = X.toNat / 2 + 32 * k + j := by
    show ha / 64 * 32 + j = _
    subst hha; omega
  rw [e, hD j hj]

/-- Word `j` of a list-shaped array window. -/
theorem getElem!_of_drop_take (v : Array Word) (l : List Word) (h : (v.toList.drop 64).take 32 = l)
    (j : Nat) (hj : j < 32) (hs : 96 ≤ v.size) : v[64 + j]! = l[j]! := by
  rw [← h]
  rw [getElem!_pos v (64 + j) (by omega)]
  have hl : j < ((v.toList.drop 64).take 32).length := by simp; omega
  rw [getElem!_pos _ j hl]
  simp

/-! ## The invariant at bundle 75 of iteration `i` -/

/-! ## Unknown flags (docs/PROOFS.md, "Known outputs") -/

/-- The words the routine reads are known: lines `0 … n + 4` of X (the loop loads five lines
ahead). -/
def CpKnown (X : Word) (n : Nat) (origU : Nat → Bool) : Prop :=
  ∀ w, X.toNat / 2 ≤ w → w < X.toNat / 2 + 32 * (n + 5) → origU w = false

/-- The unknown flags after `i` lines are stored: the stored words of Y are known, every other
word as at entry. -/
def cpSpecU (Y : Word) (origU : Nat → Bool) (i w : Nat) : Bool :=
  if Y.toNat / 2 ≤ w ∧ w < Y.toNat / 2 + 32 * i then false else origU w

theorem KnownU.mono {k k' : Nat → Bool} {U : Array Bool} (hk : ∀ i, k' i = true → k i = true)
    (h : KnownU k U) : KnownU k' U :=
  fun i hi h' => h i hi (hk i h')

theorem kR0_kCp (i : Nat) (h : kR0 i = true) : kCp i = true := by
  simp only [kR0, kCp, Bool.or_eq_true] at h ⊢
  exact Or.inl h

/-- The store of line `i` on the flags. -/
theorem cpSpecU_succ (Y : Word) (origU : Nat → Bool) (i : Nat) (D : Std.HashMap Nat Word)
    (U : Std.HashSet Nat) (P : Word) (v : Nat → Word) (hy : Y.toNat % 64 = 0)
    (hP : P.toNat = Y.toNat + 64 * i) (hU : ∀ w, mwU D U w = cpSpecU Y origU i w) (w : Nat) :
    mwU (insChain D (lineKey P.toNat) v 32) (ersChain U (lineKey P.toNat) 32) w = cpSpecU Y origU (i + 1) w := by
  by_cases hw : Y.toNat / 2 + 32 * i ≤ w ∧ w < Y.toNat / 2 + 32 * i + 32
  · have hjw : lineKey P.toNat (w - (Y.toNat / 2 + 32 * i)) = w := by
      show P.toNat / 64 * 32 + (w - (Y.toNat / 2 + 32 * i)) = w
      rw [hP]; omega
    conv => lhs; rw [← hjw]
    rw [mwU_chain_self _ _ _ _ 32 _ (by omega)]
    unfold cpSpecU
    rw [if_pos ⟨by omega, by omega⟩]
  · rw [mwU_chain_ne _ _ _ _ 32 w (fun j hj e => hw (by
      have e' : P.toNat / 64 * 32 + j = w := e
      rw [hP] at e'; omega)), hU]
    unfold cpSpecU
    by_cases h1 : Y.toNat / 2 ≤ w ∧ w < Y.toNat / 2 + 32 * i
    · rw [if_pos h1, if_pos ⟨h1.1, by omega⟩]
    · rw [if_neg h1, if_neg (fun h2 => hw ⟨by omega, by omega⟩)]

theorem cpSpecU_hit (Y : Word) (origU : Nat → Bool) (n g : Nat) (hg : g < 32 * n) :
    cpSpecU Y origU n (Y.toNat / 2 + g) = false := by
  unfold cpSpecU; rw [if_pos ⟨by omega, by omega⟩]

theorem cpSpecU_miss (Y : Word) (origU : Nat → Bool) (n w : Nat)
    (hw : w < Y.toNat / 2 ∨ Y.toNat / 2 + 32 * n ≤ w) : cpSpecU Y origU n w = origU w := by
  unfold cpSpecU; rw [if_neg (by omega)]

/-- A line of X the loop loads is known. -/
theorem cp_line_known (X Y : Word) (origU : Nat → Bool) (n i k : Nat) (hpre : CpPre X Y n)
    (hk : CpKnown X n origU) (D : Std.HashMap Nat Word) (U : Std.HashSet Nat)
    (hU : ∀ w, mwU D U w = cpSpecU Y origU i w) (hi : i ≤ n) (Q : Word) (hQ : Q.toNat = X.toNat + 64 * k)
    (hkn : k ≤ n + 4) : KnownL ((List.range 32).map fun j => mwU D U (lineKey Q.toNat j)).toArray := by
  apply knownL_of
  intro j hj
  have e : lineKey Q.toNat j = X.toNat / 2 + 32 * k + j := by
    show Q.toNat / 64 * 32 + j = _
    have := hpre.x_align
    rw [hQ]; omega
  rw [e, hU, cpSpecU_miss _ _ _ _ (by have := hpre.disjoint; omega)]
  exact hk _ (by omega) (by omega)

structure CpInv (X Y : Word) (orig : Nat → Word) (origU : Nat → Bool) (ka kg : List Word) (n i : Nat)
    (t : St) : Prop where
  pc       : t.pc = 75
  loops    : t.loops = [⟨74, 75, n - i⟩]
  halted   : t.halted = false
  jump     : t.jump = none
  fault    : t.fault = none
  sload    : t.sload = []
  a_size   : t.a.size = 20
  a0       : (t.a[0]!).toNat = Y.toNat + 64 * i
  a1       : (t.a[1]!).toNat = X.toNat + 64 * (i + 6)
  ka       : kept [0, 1] 20 t.a = ka
  kg       : kept [] 12 t.g = kg
  g_size   : t.g.size = 12
  rag      : t.rag = cpRag
  mode     : t.mode = cpMode
  sprec    : t.sprec = cpSprec
  auPrec   : t.auPrec = .single
  vPrec    : (t.vPrec, t.vHist) = (.halfFixed, .const .halfFixed)
  snaps_size : t.snaps.size = 3
  vra_size : t.vra.size = 256
  vraU_size : t.vraU.size = 512
  inflight : ∃ o4 u4 o5 u5, t.inflight =
    [⟨0, srcLine orig X (i + 4), o4, u4⟩, ⟨2, srcLine orig X (i + 5), o5, u5⟩] ∧
    (CpKnown X n origU → KnownL u4 ∧ KnownL u5)
  snaps0   : ∃ U r, t.snaps[0]! = ⟨1, s0Of (srcLine orig X (i + 3)), U, .halfFixed⟩ :: r ∧
    (CpKnown X n origU → KnownA 64 U)
  snaps1   : ∃ r, t.snaps[1]! = ⟨1, ones, known, .halfFixed⟩ :: r
  snaps2   : ∃ r, t.snaps[2]! = ⟨1, zeros, known, .halfFixed⟩ :: r
  ops      : ∃ U1 l1 U2 l2 r, t.ops =
    ⟨1, rmadOf (s0Of (srcLine orig X (i + 2))), .real, .halfFixed, l1, U1⟩ ::
    ⟨3, rmadOf (s0Of (srcLine orig X (i + 1))), .real, .halfFixed, l2, U2⟩ :: r ∧
    (CpKnown X n origU → KnownA 64 U1 ∧ KnownA 64 U2)
  /-- R2 holds the copied line `i`, which this bundle stores. -/
  r2       : ∀ j, j < 32 → t.vra[64 + j]! = copyWord (orig (X.toNat / 2 + 32 * i + j))
  mem      : ∀ w, t.memWord w = cpSpec X Y orig i w
  vraU_ok  : CpKnown X n origU → KnownU kCp t.vraU
  memU     : CpKnown X n origU → ∀ w, t.memWordU w = cpSpecU Y origU i w

/-! ## Normal forms from facts -/

theorem cpStB_eq (t : St) (L4 L5 : Array Word) (o4 o5 : Nat) (u4 u5 : Array Bool)
    (V W1 W2 : Lanes) (U U1 U2 : Array Bool) (l1 l2 : Nat) (r0 r1 r2 : List Snap) (ro : List OpRes)
    (left : Nat) (hpc : t.pc = 75) (hh : t.halted = false) (hj : t.jump = none) (hf : t.fault = none)
    (hl : t.loops = [⟨74, 75, left⟩]) (hi : t.inflight = [⟨0, L4, o4, u4⟩, ⟨2, L5, o5, u5⟩])
    (hs : t.sload = []) (ha : t.a.size = 20) (hrag : t.rag = cpRag) (hsp : t.sprec = cpSprec)
    (hau : t.auPrec = .single)
    (hvp : (t.vPrec, t.vHist) = (.halfFixed, .const .halfFixed))
    (hmode : t.mode = cpMode)
    (hn : t.snaps.size = 3) (hn0 : t.snaps[0]! = ⟨1, V, U, .halfFixed⟩ :: r0)
    (hn1 : t.snaps[1]! = ⟨1, ones, known, .halfFixed⟩ :: r1)
    (hn2 : t.snaps[2]! = ⟨1, zeros, known, .halfFixed⟩ :: r2)
    (hops : t.ops = ⟨1, W1, .real, .halfFixed, l1, U1⟩ :: ⟨3, W2, .real, .halfFixed, l2, U2⟩ :: ro)
    (hv : t.vra.size = 256) (hu : t.vraU.size = 512) :
    t = cpStB t (t.a[0]!) (t.a[1]!) L4 L5 o4 o5 u4 u5 V W1 W2 U U1 U2 l1 l2 r0 r1 r2 ro left := by
  have hA := Array.eq_lit20 t.a ha
  have hN := Array.eq_lit3 t.snaps hn
  rcases t with ⟨a, g, creg, vra, vraU, rag, sprec, auPrec, vPrec, mode, snaps, ops, inflight, sload,
    dataReg, dmem, dmemU, loops, br, rot, loopCnt, pc0, k, jump, halted, notes, fault, nco⟩
  simp only at hpc hh hj hf hl hi hs hrag hsp hau hvp hmode hn0 hn1 hn2 hops hA hN hv hu ⊢
  obtain ⟨hvp, hvh⟩ := Prod.mk.inj hvp
  subst hpc hh hj hf hl hi hs hrag hsp hau hvp hvh hmode hops
  simp only [cpStB, lit_eq _ _ hv, lit_eq _ _ hu]
  rw [← hn0, ← hn1, ← hn2, ← hN, ← hA]

theorem cpStA_eq (t : St) (L5 : Array Word) (o5 : Nat) (u5 : Array Bool)
    (V W1 W2 : Lanes) (U U1 U2 : Array Bool) (l1 l2 : Nat) (r0 r1 r2 : List Snap) (ro : List OpRes)
    (left : Nat) (hpc : t.pc = 74) (hh : t.halted = false) (hj : t.jump = none) (hf : t.fault = none)
    (hl : t.loops = [⟨74, 75, left⟩]) (hi : t.inflight = [⟨1, L5, o5, u5⟩])
    (hs : t.sload = []) (ha : t.a.size = 20) (hrag : t.rag = cpRag) (hsp : t.sprec = cpSprec)
    (hau : t.auPrec = .single)
    (hvp : (t.vPrec, t.vHist) = (.halfFixed, .const .halfFixed))
    (hmode : t.mode = cpMode)
    (hn : t.snaps.size = 3) (hn0 : t.snaps[0]! = ⟨2, V, U, .halfFixed⟩ :: r0)
    (hn1 : t.snaps[1]! = ⟨2, ones, known, .halfFixed⟩ :: r1)
    (hn2 : t.snaps[2]! = ⟨2, zeros, known, .halfFixed⟩ :: r2)
    (hops : t.ops = ⟨2, W1, .real, .halfFixed, l1, U1⟩ :: ⟨4, W2, .real, .halfFixed, l2, U2⟩ :: ro)
    (hv : t.vra.size = 256) (hu : t.vraU.size = 512) :
    t = cpStA t (t.a[0]!) (t.a[1]!) L5 o5 u5 V W1 W2 U U1 U2 l1 l2 r0 r1 r2 ro left := by
  have hA := Array.eq_lit20 t.a ha
  have hN := Array.eq_lit3 t.snaps hn
  rcases t with ⟨a, g, creg, vra, vraU, rag, sprec, auPrec, vPrec, mode, snaps, ops, inflight, sload,
    dataReg, dmem, dmemU, loops, br, rot, loopCnt, pc0, k, jump, halted, notes, fault, nco⟩
  simp only at hpc hh hj hf hl hi hs hrag hsp hau hvp hmode hn0 hn1 hn2 hops hA hN hv hu ⊢
  obtain ⟨hvp, hvh⟩ := Prod.mk.inj hvp
  subst hpc hh hj hf hl hi hs hrag hsp hau hvp hvh hmode hops
  simp only [cpStA, lit_eq _ _ hv, lit_eq _ _ hu]
  rw [← hn0, ← hn1, ← hn2, ← hN, ← hA]

/-! ## DMEM facts -/

/-- X stays as it was while Y is written. -/
theorem cpSpec_src (X Y : Word) (orig : Nat → Word) (n k w : Nat) (hk : k ≤ n)
    (hw : X.toNat / 2 ≤ w ∧ w < X.toNat / 2 + 32 * (n + 5))
    (hd : X.toNat / 2 + 32 * (n + 5) ≤ Y.toNat / 2 ∨ Y.toNat / 2 + 32 * n ≤ X.toNat / 2) :
    cpSpec X Y orig k w = orig w := by
  unfold cpSpec
  apply updChain_miss
  intro j hj
  omega

/-- The store of line `i`. -/
theorem cpSpec_succ (X Y : Word) (orig : Nat → Word) (i : Nat) (D : Std.HashMap Nat Word) (P : Word)
    (vra : Array Word) (hy : Y.toNat % 64 = 0) (hP : P.toNat = Y.toNat + 64 * i)
    (hmem : ∀ w, D.getD w 0#32 = cpSpec X Y orig i w)
    (hr2 : ∀ j, j < 32 → vra[64 + j]! = copyWord (orig (X.toNat / 2 + 32 * i + j))) (w : Nat) :
    (insChain D (lineKey P.toNat) (fun j => vra[64 + j]!) 32).getD w 0#32 = cpSpec X Y orig (i + 1) w := by
  rw [getD_insChain]
  rw [updChain_ext (fun w => D.getD w 0#32) (cpSpec X Y orig i) _ _ _ hmem]
  rw [updChain_congr _ _ (fun j => Y.toNat / 2 + (32 * i + j)) _
    (fun j => copyWord (orig (X.toNat / 2 + (32 * i + j)))) 32 (fun j hj => ⟨by
      show P.toNat / 64 * 32 + j = _
      rw [hP]; omega, by rw [hr2 j hj, Nat.add_assoc]⟩)]
  unfold cpSpec
  rw [show 32 * (i + 1) = 32 * i + 32 by omega, updChain_add]

/-! ## One iteration on the invariant -/

set_option maxRecDepth 100000 in
theorem cp_step (file : String) (bundles : Array Bundle) (X Y : Word) (orig : Nat → Word) (origU : Nat → Bool)
    (ka kg : List Word)
    (n : Nat) (hpre : CpPre X Y n) (i : Nat) (hi : i + 1 < n) (t : St) (hI : CpInv X Y orig origU ka kg n i t) :
    OkWith (CpInv X Y orig origU ka kg n (i + 1)) (steps (tdProg file bundles) 2 t) := by
  obtain ⟨o4, u4, o5, u5, hinf, kinf⟩ := hI.inflight
  obtain ⟨U, r0, hs0, ks0⟩ := hI.snaps0
  obtain ⟨r1, hs1⟩ := hI.snaps1
  obtain ⟨r2, hs2⟩ := hI.snaps2
  obtain ⟨U1, l1, U2, l2, ro, hops, kops⟩ := hI.ops
  obtain ⟨m, hm⟩ : ∃ m, n - i = m + 2 := ⟨n - i - 2, by omega⟩
  have hcX : X.toNat + 64 * (i + 6) + 64 < 2 ^ 32 := by have := hpre.x_range; omega
  have hcY : Y.toNat + 64 * i + 64 < 2 ^ 32 := by have := hpre.y_range; omega
  have hl : t.loops = [⟨74, 75, m + 2⟩] := by rw [hI.loops, hm]
  have ht := cpStB_eq t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI.pc hI.halted hI.jump hI.fault hl hinf
    hI.sload hI.a_size hI.rag hI.sprec hI.auPrec hI.vPrec hI.mode hI.snaps_size hs0 hs1 hs2 hops hI.vra_size
    hI.vraU_size
  rw [ht]
  obtain ⟨t1, h1, B⟩ := cp_b file bundles t (t.a[0]!) (t.a[1]!) (srcLine orig X (i + 4)) (srcLine orig X (i + 5))
    o4 o5 u4 u5 (s0Of (srcLine orig X (i + 3))) (rmadOf (s0Of (srcLine orig X (i + 2))))
    (rmadOf (s0Of (srcLine orig X (i + 1)))) U U1 U2 l1 l2 r0 r1 r2 ro m
  obtain ⟨r0', hb0⟩ := B.snaps0
  obtain ⟨r1', hb1⟩ := B.snaps1
  obtain ⟨r2', hb2⟩ := B.snaps2
  obtain ⟨ro', hbo⟩ := B.ops
  have ht1 := cpStA_eq t1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (m + 1) B.pc B.halted B.jump B.fault B.loops
    B.inflight B.sload B.a_size B.rag B.sprec B.auPrec B.vPrec B.mode B.snaps_size hb0 hb1 hb2 hbo B.vra_size
    B.vraU_size
  obtain ⟨t2, h2, A⟩ := cp_a file bundles t1 (t1.a[0]!) (t1.a[1]!) (srcLine orig X (i + 5)) o5 u5
    (s0Of (srcLine orig X (i + 3))) (rmadOf (s0Of (srcLine orig X (i + 2))))
    (rmadOf (s0Of (srcLine orig X (i + 1)))) U U1 U2 l1 l2 r0' r1' r2' ro' (m + 1)
  have h2' : steps (tdProg file bundles) 1 t1 = .ok t2 := by rw [ht1]; exact h2
  have h12 := steps_trans h1 h2'
  refine ⟨t2, h12, ?_⟩
  have hyr := hpre.y_range
  have hxr := hpre.x_range
  have hxa := hpre.x_align
  -- DMEM after the store of line i
  have hmem : ∀ w, t2.memWord w = cpSpec X Y orig (i + 1) w := by
    intro w
    show t2.dmem.getD w 0#32 = _
    rw [A.dmem, B.dmem]
    exact cpSpec_succ X Y orig i t.dmem (t.a[0]!) t.vra hpre.y_align hI.a0 hI.mem hI.r2 w
  have hX : ∀ k, k ≤ n + 4 → ∀ j, j < 32 →
      t1.dmem.getD (X.toNat / 2 + 32 * k + j) 0#32 = orig (X.toNat / 2 + 32 * k + j) := by
    intro k hk j hj
    have e : t1.dmem.getD (X.toNat / 2 + 32 * k + j) 0#32 = t2.memWord (X.toNat / 2 + 32 * k + j) := by
      show _ = t2.dmem.getD _ 0#32
      rw [A.dmem]
    rw [e, hmem, cpSpec_src X Y orig n (i + 1) _ (by omega) (by omega) hpre.disjoint]
  have hQ : (t1.a[1]!).toNat = X.toNat + 64 * (i + 6) := by rw [B.a1, hI.a1]
  have hR0 : ∀ j, j < 32 → t1.vra[j]! = (srcLine orig X (i + 4))[j]! := by
    intro j hj
    rw [getElem!_of_take _ _ B.r0 j hj (by rw [B.vra_size]; omega), map_range_getElem! _ _ _ hj]
  -- unknown flags
  have hU1 : CpKnown X n origU → ∀ w, t1.memWordU w = cpSpecU Y origU (i + 1) w := by
    intro hk w
    show mwU t1.dmem t1.dmemU w = _
    rw [B.dmem, B.dmemU (hI.vraU_ok hk)]
    exact cpSpecU_succ Y origU i t.dmem t.dmemU (t.a[0]!) _ hpre.y_align hI.a0 (hI.memU hk) w
  have hV1 : CpKnown X n origU → KnownU kCp t1.vraU := fun hk =>
    UOk.known (B.vraU_ok (hI.vraU_ok hk) (kinf hk).1)
  refine
    { pc := A.pc
      loops := by rw [A.loops, show n - (i + 1) = m + 1 by omega]
      halted := A.halted, jump := A.jump, fault := A.fault, sload := A.sload, a_size := A.a_size
      a0 := by
        have hc : (t.a[0]!).toNat + 64 < 2 ^ 32 := by rw [hI.a0]; exact hcY
        rw [A.a0, B.a0, toNat_add_lit _ _ hc, hI.a0]; omega
      a1 := by
        have hc : (t1.a[1]!).toNat + 64 < 2 ^ 32 := by rw [hQ]; exact hcX
        rw [A.a1, toNat_add_lit _ _ hc, hQ]; omega
      ka := by rw [A.kept_a, B.kept_a]; exact hI.ka
      kg := by rw [A.g_eq, B.g_eq]; exact hI.kg
      g_size := by rw [A.g_eq, B.g_eq]; exact hI.g_size
      rag := A.rag, mode := A.mode, sprec := A.sprec, auPrec := A.auPrec, vPrec := A.vPrec
      snaps_size := A.snaps_size, vra_size := A.vra_size, vraU_size := A.vraU_size
      inflight := by
        obtain ⟨u6, h6, e6⟩ := A.inflight
        refine ⟨o5, u5, (t1.a[1]!).toNat % 64, u6, ?_, fun hk => ⟨(kinf hk).2, ?_⟩⟩
        · rw [h6, lineOf_eq t1.dmem orig X (i + 6) _ hxa hQ (hX (i + 6) (by omega))]
          all_goals rfl
        · rw [e6]
          exact cp_line_known X Y origU n (i + 1) (i + 6) hpre hk _ _ (hU1 hk) (by omega) _ hQ (by omega)
      snaps0 := by
        obtain ⟨U', r, h0, k0⟩ := A.snaps0
        refine ⟨U', r, ?_, fun hk => UOkN.known (k0 (KnownU.mono kR0_kCp (hV1 hk)))⟩
        rw [h0, s0Of_congr _ _ hR0]
      snaps1 := A.snaps1, snaps2 := A.snaps2
      ops := by
        obtain ⟨U', U'', r, h0, k0, e0⟩ := A.ops
        refine ⟨U', 74, U'', l1, r, h0, fun hk => ⟨UOkN.known (k0 (ks0 hk)), ?_⟩⟩
        rw [e0]; exact (kops hk).1
      r2 := by
        intro j hj
        rw [getElem!_of_drop_take _ _ A.r2 j hj (by rw [A.vra_size]; omega), map_range_getElem! _ _ _ hj,
          wrOf_copy _ _ _ hj, srcLine_get _ _ _ _ hj]
      mem := hmem
      vraU_ok := fun hk => UOk.known (A.vraU_ok (KnownU.mono kR0_kCp (hV1 hk)) (kops hk).2)
      memU := by
        intro hk w
        show mwU t2.dmem t2.dmemU w = _
        rw [A.dmem, A.dmemU]
        exact hU1 hk w }

/-! ## The last iteration, the return -/

/-- The AU pipeline a routine needs at its entry, and that every routine with a proved contract
leaves (`AuRest.ready`): V is empty or its newest record is a real result (`wr.straight` of a
`cmad` record faults); snapshots and data register are arbitrary. S-mode and S-precision
registers as in `AuIdle`. -/
structure AuReady (s : St) : Prop where
  ops       : s.ops = [] ∨ ∃ o r, s.ops = o :: r ∧ o.kind = .real
  mode_size : s.mode.size = 3
  sign1     : (s.mode[1]!).sign = {}
  sign2     : (s.mode[2]!).sign = {}
  sprec_size : s.sprec.size = 3

theorem AuIdle.ready {s : St} (h : AuIdle s) : AuReady s :=
  ⟨.inl h.ops, h.mode_size, h.sign1, h.sign2, h.sprec_size⟩

/-- What a routine leaves for the next one: the control state at rest (`Fresh` but for
`halted`) and `AuReady`. -/
structure AuRest (t : St) : Prop where
  loops    : t.loops = []
  jump     : t.jump = none
  inflight : t.inflight = []
  a_size   : t.a.size = 20
  g_size   : t.g.size = 12
  snaps_size : t.snaps.size = 3
  vra_size : t.vra.size = 256
  vraU_size : t.vraU.size = 512
  ops_real : ∃ o r, t.ops = o :: r ∧ o.kind = .real
  mode_size : t.mode.size = 3
  sign1    : (t.mode[1]!).sign = {}
  sign2    : (t.mode[2]!).sign = {}
  sprec_size : t.sprec.size = 3

theorem AuRest.ready {t : St} (h : AuRest t) : AuReady t :=
  ⟨.inr h.ops_real, h.mode_size, h.sign1, h.sign2, h.sprec_size⟩

/-- With `halted` cleared, what a routine leaves is `Fresh`. -/
theorem AuRest.fresh {t : St} (h : AuRest t) (hf : t.fault = none) (hsl : t.sload = []) :
    Fresh { t with halted := false } :=
  ⟨h.a_size, h.g_size, h.snaps_size, rfl, h.jump, h.loops, hsl, h.inflight, hf, h.vra_size, h.vraU_size⟩

set_option maxRecDepth 100000 in
theorem cp_finish (file : String) (bundles : Array Bundle) (X Y : Word) (orig : Nat → Word)
    (origU : Nat → Bool) (ka kg : List Word)
    (n : Nat) (hpre : CpPre X Y n) (i : Nat) (hi : i + 1 = n) (t : St) (hI : CpInv X Y orig origU ka kg n i t) :
    OkWith (fun t' => t'.halted = true ∧ t'.fault = none ∧ (∀ w, t'.memWord w = cpSpec X Y orig n w) ∧
      kept [0, 1] 20 t'.a = ka ∧ kept [] 12 t'.g = kg ∧ t'.sload = [] ∧ AuRest t' ∧
      (CpKnown X n origU → ∀ w, t'.memWordU w = cpSpecU Y origU n w)) (steps (tdProg file bundles) 4 t) := by
  obtain ⟨o4, u4, o5, u5, hinf, -⟩ := hI.inflight
  obtain ⟨U, r0, hs0, -⟩ := hI.snaps0
  obtain ⟨r1, hs1⟩ := hI.snaps1
  obtain ⟨r2, hs2⟩ := hI.snaps2
  obtain ⟨U1, l1, U2, l2, ro, hops, -⟩ := hI.ops
  have hl : t.loops = [⟨74, 75, 1⟩] := by rw [hI.loops, show n - i = 1 by omega]
  have ht := cpStB_eq t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI.pc hI.halted hI.jump hI.fault hl hinf
    hI.sload hI.a_size hI.rag hI.sprec hI.auPrec hI.vPrec hI.mode hI.snaps_size hs0 hs1 hs2 hops hI.vra_size
    hI.vraU_size
  rw [ht]
  obtain ⟨t', h', C⟩ := cp_last file bundles t (t.a[0]!) (t.a[1]!) (srcLine orig X (i + 4))
    (srcLine orig X (i + 5)) o4 o5 u4 u5 (s0Of (srcLine orig X (i + 3))) (rmadOf (s0Of (srcLine orig X (i + 2))))
    (rmadOf (s0Of (srcLine orig X (i + 1)))) U U1 U2 l1 l2 r0 r1 r2 ro
  refine ⟨t', h', C.halted, C.fault, ?_, by rw [C.kept_a]; exact hI.ka, by rw [C.g_eq]; exact hI.kg, C.sload,
    ⟨C.loops, C.jump, C.inflight, C.a_size, by rw [C.g_eq]; exact hI.g_size, C.snaps_size,
      C.vra_size, C.vraU_size, C.ops_real, by rw [C.mode]; rfl, by rw [C.mode]; rfl, by rw [C.mode]; rfl,
      by rw [C.sprec]; rfl⟩, ?_⟩
  · intro w
    show t'.dmem.getD w 0#32 = _
    rw [C.dmem, ← hi]
    exact cpSpec_succ X Y orig i t.dmem (t.a[0]!) t.vra hpre.y_align hI.a0 hI.mem hI.r2 w
  · intro hk w
    show mwU t'.dmem t'.dmemU w = _
    rw [C.dmem, C.dmemU (hI.vraU_ok hk), ← hi]
    exact cpSpecU_succ Y origU i t.dmem t.dmemU (t.a[0]!) _ hpre.y_align hI.a0 (hI.memU hk) w

/-! ## The entry and the first iteration -/

theorem cpEntry_eq (s : St) (hs : Fresh s) (hau : AuIdle s) :
    { s with pc := 55 } = cpEntry s (s.a[0]!) (s.a[1]!) (s.g[0]!) := by
  have ha := Array.eq_lit20 s.a hs.a_size
  have hg := Array.eq_lit12 s.g hs.g_size
  have hmd := Array.eq_lit3 s.mode hau.mode_size
  have hv := hs.vra_size
  have hu := hs.vraU_size
  have e1 : (⟨(s.mode[1]!).mode, {}⟩ : PortMode) = s.mode[1]! := by rw [← hau.sign1]
  have e2 : (⟨(s.mode[2]!).mode, {}⟩ : PortMode) = s.mode[2]! := by rw [← hau.sign2]
  rcases s with ⟨a, g, creg, vra, vraU, rag, sprec, auPrec, vPrec, mode, snaps, ops, inflight, sload,
    dataReg, dmem, dmemU, loops, br, rot, loopCnt, pc0, k, jump, halted, notes, fault, nco⟩
  obtain ⟨_, _, _, hh, hj, hl, hsl, hi, hf, _, _⟩ := hs
  obtain ⟨ho, hn, hd, _, _, _, _⟩ := hau
  simp only at hh hj hl hsl hi hf ho hn hd ha hg hmd e1 e2 hv hu ⊢
  subst hh hj hl hsl hi hf ho hn hd
  simp only [cpEntry, lit_eq _ _ hv, lit_eq _ _ hu]
  rw [e1, e2, ← hmd, ← ha, ← hg]

theorem cpStA0_eq (t : St) (L5 : Array Word) (o5 : Nat) (u5 : Array Bool)
    (V W1 W2 : Lanes) (U U1 U2 : Array Bool) (l1 l2 : Nat) (r0 r1 r2 : List Snap) (ro : List OpRes)
    (m : Nat) (hpc : t.pc = 74) (hh : t.halted = false) (hj : t.jump = none) (hf : t.fault = none)
    (hl : t.loops = []) (hc : t.loopCnt = some (Nat.succ m)) (hi : t.inflight = [⟨1, L5, o5, u5⟩])
    (hs : t.sload = []) (ha : t.a.size = 20) (hrag : t.rag = cpRag) (hsp : t.sprec = cpSprec)
    (hau : t.auPrec = .single)
    (hvp : (t.vPrec, t.vHist) = (.halfFixed, .const .halfFixed))
    (hmode : t.mode = cpMode)
    (hn : t.snaps.size = 3) (hn0 : t.snaps[0]! = ⟨2, V, U, .halfFixed⟩ :: r0)
    (hn1 : t.snaps[1]! = ⟨2, ones, known, .halfFixed⟩ :: r1)
    (hn2 : t.snaps[2]! = ⟨2, zeros, known, .halfFixed⟩ :: r2)
    (hops : t.ops = ⟨2, W1, .real, .halfFixed, l1, U1⟩ :: ⟨4, W2, .real, .halfFixed, l2, U2⟩ :: ro)
    (hv : t.vra.size = 256) (hu : t.vraU.size = 512) :
    t = cpStA0 t (t.a[0]!) (t.a[1]!) L5 o5 u5 V W1 W2 U U1 U2 l1 l2 r0 r1 r2 ro m := by
  have hA := Array.eq_lit20 t.a ha
  have hN := Array.eq_lit3 t.snaps hn
  rcases t with ⟨a, g, creg, vra, vraU, rag, sprec, auPrec, vPrec, mode, snaps, ops, inflight, sload,
    dataReg, dmem, dmemU, loops, br, rot, loopCnt, pc0, k, jump, halted, notes, fault, nco⟩
  simp only at hpc hh hj hf hl hc hi hs hrag hsp hau hvp hmode hn0 hn1 hn2 hops hA hN hv hu ⊢
  obtain ⟨hvp, hvh⟩ := Prod.mk.inj hvp
  subst hpc hh hj hf hl hc hi hs hrag hsp hau hvp hvh hmode hops
  simp only [cpStA0, cpStA, lit_eq _ _ hv, lit_eq _ _ hu]
  rw [← hn0, ← hn1, ← hn2, ← hN, ← hA]

/-- A line of the entry DMEM at `X + 64 k`. -/
theorem lineOf_entry (s : St) (X : Word) (k : Nat) (hx : X.toNat % 64 = 0) (hr : X.toNat + 64 * k < 2 ^ 32) :
    lineOf s.dmem (X + BitVec.ofNat 32 (64 * k)).toNat = srcLine s.memWord X k :=
  lineOf_eq s.dmem s.memWord X k _ hx (toNat_add_lit _ _ hr) (fun _ _ => rfl)

/-! ## The contract -/

theorem cpSpec_hit (X Y : Word) (orig : Nat → Word) (n g : Nat) (hg : g < 32 * n) :
    cpSpec X Y orig n (Y.toNat / 2 + g) = copyWord (orig (X.toNat / 2 + g)) := by
  unfold cpSpec
  apply updChain_hit _ _ _ _ _ g hg rfl
  intro j _ hne e
  exact hne (by omega)

theorem cpSpec_miss (X Y : Word) (orig : Nat → Word) (n w : Nat)
    (hw : w < Y.toNat / 2 ∨ Y.toNat / 2 + 32 * n ≤ w) : cpSpec X Y orig n w = orig w := by
  unfold cpSpec
  apply updChain_miss
  intro j hj
  omega

theorem tdProg_eq (p : MProg)
    (hp : (p.code, p.labels, p.loopEnd) = (timedomainCode, timedomainLabels, timedomainLoopEnd)) :
    p = tdProg p.file p.bundles := by
  obtain ⟨file, bundles, code, labels, loopEnd⟩ := p
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl, rfl⟩ := hp
  rfl

/-- `CpProK` from the known words of the first five lines. -/
theorem cpProK_of (s : St) (X : Word) (hx : X.toNat % 64 = 0) (hr : X.toNat + 320 < 2 ^ 32)
    (h : ∀ w, X.toNat / 2 ≤ w → w < X.toNat / 2 + 160 → s.memWordU w = false) : CpProK s X := by
  have key : ∀ k, k ≤ 4 → ∀ B : Word, B.toNat = X.toNat + 64 * k → MemOk s.dmem s.dmemU B.toNat := by
    intro k hk B hB j hj
    have e : Nat.add (Nat.mul (Nat.div B.toNat 64) 32) j = X.toNat / 2 + 32 * k + j := by
      show B.toNat / 64 * 32 + j = _
      rw [hB]; omega
    rw [e]
    exact h _ (by omega) (by omega)
  refine ⟨key 0 (by omega) X (by omega), key 1 (by omega) _ ?_, key 2 (by omega) _ ?_, key 3 (by omega) _ ?_,
    key 4 (by omega) _ ?_⟩
  · exact (toNat_add_lit X 64 (by omega)).trans (by omega)
  · exact (toNat_add_lit X 128 (by omega)).trans (by omega)
  · exact (toNat_add_lit X 192 (by omega)).trans (by omega)
  · exact (toNat_add_lit X 256 (by omega)).trans (by omega)

set_option maxRecDepth 100000 in
/-- The first iteration's bundle 74 from the prologue's state: the invariant at iteration 0.
`E` is any entry state the prologue (19 bundles) takes to `CpPro`. -/
theorem cp_start_of (file : String) (bundles : Array Bundle) (s : St) (Y X : Word) (m : Nat)
    (hm : Nat.succ m < 2 ^ 32) (hpre : CpPre X Y (Nat.succ m)) (E : St)
    (hpro : OkWith (CpPro s Y X (BitVec.ofFin ⟨Nat.succ m, hm⟩) m) (steps (tdProg file bundles) 19 E)) :
    OkWith (CpInv X Y s.memWord s.memWordU (kept [0, 1] 20 s.a) (BitVec.ofFin ⟨Nat.succ m, hm⟩ :: kept [0] 12 s.g)
      (Nat.succ m) 0) (steps (tdProg file bundles) 20 E) := by
  obtain ⟨t0, h0, Pr⟩ := hpro
  obtain ⟨o, u, hinf, kinf⟩ := Pr.inflight
  obtain ⟨U, r0, hs0, ks0⟩ := Pr.snaps0
  obtain ⟨r1, hs1⟩ := Pr.snaps1
  obtain ⟨r2, hs2⟩ := Pr.snaps2
  obtain ⟨U1, U2, ro, hops, kops⟩ := Pr.ops
  have ht0 := cpStA0_eq t0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m Pr.pc Pr.halted Pr.jump Pr.fault Pr.loops
    Pr.loopCnt hinf Pr.sload Pr.a_size Pr.rag Pr.sprec Pr.auPrec Pr.vPrec Pr.mode Pr.snaps_size hs0 hs1 hs2 hops
    Pr.vra_size Pr.vraU_size
  obtain ⟨t1, h1, A⟩ := cp_a0 file bundles t0 (t0.a[0]!) (t0.a[1]!) _ o u _ _ _ U U1 U2 72 70 r0 r1 r2 ro m
    hpre.n_le
  have h1' : steps (tdProg file bundles) 1 t0 = .ok t1 := by rw [ht0]; exact h1
  have h01 := steps_trans h0 h1'
  refine ⟨t1, h01, ?_⟩
  have hxa := hpre.x_align
  have hxr := hpre.x_range
  have hl : ∀ k, k ≤ 6 → lineOf s.dmem (X + BitVec.ofNat 32 (64 * k)).toNat = srcLine s.memWord X k :=
    fun k hk => lineOf_entry s X k hxa (by omega)
  have hl0 : lineOf s.dmem X.toNat = srcLine s.memWord X 0 :=
    lineOf_eq s.dmem s.memWord X 0 _ hxa (by omega) (fun _ _ => rfl)
  have hR0 : ∀ j, j < 32 → t0.vra[j]! = (srcLine s.memWord X 3)[j]! := by
    intro j hj
    rw [getElem!_of_take _ _ Pr.r0 j hj (by rw [Pr.vra_size]; omega), map_range_getElem! _ _ _ hj]
    rw [← hl 3 (by omega)]
  -- unknown flags
  have hK : CpKnown X (Nat.succ m) s.memWordU → CpProK s X := fun hk =>
    cpProK_of s X hxa (by omega) (fun w h1 h2 => hk w h1 (by omega))
  have hU0 : ∀ w, mwU t0.dmem t0.dmemU w = cpSpecU Y s.memWordU 0 w := by
    intro w
    rw [Pr.dmem, Pr.dmemU, cpSpecU_miss _ _ _ _ (by omega)]
    rfl
  have hV0 : CpKnown X (Nat.succ m) s.memWordU → KnownU kR0 t0.vraU := fun hk => UOk.known (Pr.vraU_ok (hK hk))
  refine
    { pc := A.pc
      loops := by rw [A.loops, Nat.sub_zero]
      halted := A.halted, jump := A.jump, fault := A.fault, sload := A.sload, a_size := A.a_size
      a0 := by rw [A.a0, Pr.a0]; omega
      a1 := by
        have hc : (t0.a[1]!).toNat + 64 < 2 ^ 32 := by
          rw [Pr.a1, toNat_add_lit _ _ (by omega)]; omega
        rw [A.a1, toNat_add_lit _ _ hc, Pr.a1, toNat_add_lit _ _ (by omega)]
      ka := by rw [A.kept_a]; exact Pr.kept_a
      kg := by rw [A.g_eq, Pr.g_eq]; rfl
      g_size := by rw [A.g_eq, Pr.g_eq]; rfl
      rag := A.rag, mode := A.mode, sprec := A.sprec, auPrec := A.auPrec, vPrec := A.vPrec
      snaps_size := A.snaps_size, vra_size := A.vra_size, vraU_size := A.vraU_size
      inflight := by
        obtain ⟨u6, h6, e6⟩ := A.inflight
        refine ⟨o, u, (t0.a[1]!).toNat % 64, u6, ?_, fun hk => ⟨UOkN.known (kinf (hK hk)), ?_⟩⟩
        · have e : lineOf t0.dmem (t0.a[1]!).toNat = srcLine s.memWord X 5 := by
            rw [Pr.dmem, Pr.a1]; exact hl 5 (by omega)
          rw [h6, e, ← hl 4 (by omega)]
          all_goals rfl
        · rw [e6]
          exact cp_line_known X Y s.memWordU (Nat.succ m) 0 5 hpre hk _ _ hU0 (by omega) _
            (by rw [Pr.a1, toNat_add_lit X 320 (by omega)]) (by omega)
      snaps0 := by
        obtain ⟨U', r, h0, k0⟩ := A.snaps0
        refine ⟨U', r, ?_, fun hk => UOkN.known (k0 (hV0 hk))⟩
        rw [h0, s0Of_congr _ _ hR0]
      snaps1 := A.snaps1, snaps2 := A.snaps2
      ops := by
        obtain ⟨U', U'', r, h0, k0, e0⟩ := A.ops
        refine ⟨U', 74, U'', 72, r, ?_, fun hk => ⟨UOkN.known (k0 (UOkN.known (ks0 (hK hk)))), ?_⟩⟩
        · rw [h0, hl 2 (by omega), ← hl 1 (by omega)]
          all_goals rfl
        · rw [e0]; exact UOkN.known (kops (hK hk)).1
      r2 := by
        intro j hj
        rw [getElem!_of_drop_take _ _ A.r2 j hj (by rw [A.vra_size]; omega), map_range_getElem! _ _ _ hj, hl0,
          wrOf_copy _ _ _ hj, srcLine_get _ _ _ _ hj]
      mem := by
        intro w
        show t1.dmem.getD w 0#32 = _
        rw [A.dmem, Pr.dmem]
        rfl
      vraU_ok := fun hk => UOk.known (A.vraU_ok (hV0 hk) (UOkN.known (kops (hK hk)).2))
      memU := by
        intro _ w
        show mwU t1.dmem t1.dmemU w = _
        rw [A.dmem, A.dmemU]
        exact hU0 w }

theorem cp_start (file : String) (bundles : Array Bundle) (s : St) (Y X : Word) (m : Nat)
    (hm : Nat.succ m < 2 ^ 32) (hpre : CpPre X Y (Nat.succ m)) :
    OkWith (CpInv X Y s.memWord s.memWordU (kept [0, 1] 20 s.a) (BitVec.ofFin ⟨Nat.succ m, hm⟩ :: kept [0] 12 s.g)
      (Nat.succ m) 0) (steps (tdProg file bundles) 20 (cpEntry s Y X (BitVec.ofFin ⟨Nat.succ m, hm⟩))) :=
  cp_start_of file bundles s Y X m hm hpre _ (cp_pro file bundles s Y X m hm)

set_option maxRecDepth 100000 in
/-- `pf_copy_sx` from any entry normal form `E` that equals the entry state and whose prologue
reaches `CpPro`: the contract of `copy_contract`, and `AuRest` for the next routine. -/
theorem copy_core (p : MProg)
    (hp : (p.code, p.labels, p.loopEnd) = (timedomainCode, timedomainLabels, timedomainLoopEnd))
    (s : St) (hs : Fresh s) (hpre : CpPre (s.a[1]!) (s.a[0]!) (s.g[0]!).toNat)
    (E : Word → Word → Word → St) (hE : { s with pc := 55 } = E (s.a[0]!) (s.a[1]!) (s.g[0]!))
    (hpro : ∀ file bundles Y X m (hm : Nat.succ m < 2 ^ 32),
      OkWith (CpPro s Y X (BitVec.ofFin ⟨Nat.succ m, hm⟩) m)
        (steps (tdProg file bundles) 19 (E Y X (BitVec.ofFin ⟨Nat.succ m, hm⟩)))) :
    ∃ t, run p "_pf_copy_sx" s = .ok t ∧
      (∀ g, g < 32 * (s.g[0]!).toNat →
        t.memWord ((s.a[0]!).toNat / 2 + g) = copyWord (s.memWord ((s.a[1]!).toNat / 2 + g))) ∧
      (∀ w, (w < (s.a[0]!).toNat / 2 ∨ (s.a[0]!).toNat / 2 + 32 * (s.g[0]!).toNat ≤ w) →
        t.memWord w = s.memWord w) ∧
      kept [0, 1] 20 t.a = kept [0, 1] 20 s.a ∧ kept [] 12 t.g = kept [] 12 s.g ∧ t.sload = [] ∧
      t.halted = true ∧ t.fault = none ∧ AuRest t ∧
      (CpKnown (s.a[1]!) (s.g[0]!).toNat s.memWordU →
        (∀ g, g < 32 * (s.g[0]!).toNat → t.memWordU ((s.a[0]!).toNat / 2 + g) = false) ∧
        (∀ w, (w < (s.a[0]!).toNat / 2 ∨ (s.a[0]!).toNat / 2 + 32 * (s.g[0]!).toNat ≤ w) →
          t.memWordU w = s.memWordU w)) := by
  rw [tdProg_eq p hp]
  generalize p.file = file
  generalize p.bundles = bundles
  rw [run_eq _ _ _ 55 rfl, hE]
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
  obtain ⟨t1, h1, I0⟩ := cp_start_of file bundles s Y X m hlt hpre _ (hpro file bundles Y X m hlt)
  obtain ⟨tn, hn, In⟩ := iterate (p := tdProg file bundles)
    (I := CpInv X Y s.memWord s.memWordU (kept [0, 1] 20 s.a) (BitVec.ofFin ⟨Nat.succ m, hlt⟩ :: kept [0] 12 s.g) (Nat.succ m))
    (L := 2) (N := m) (fun i hi t hI => cp_step file bundles X Y _ _ _ _ _ hpre i (by omega) t hI) m (Nat.le_refl _) t1 I0
  obtain ⟨tf, hf, hh, hflt, hmem, hka, hkg', hsl, hrest, hmemU⟩ :=
    cp_finish file bundles X Y _ _ _ _ _ hpre m rfl tn In
  have hall := steps_trans (steps_trans h1 hn) hf
  have hnl := hpre.n_le
  refine ⟨tf, ?_, ?_, ?_, hka, hkg', hsl, hh, hflt, hrest, fun hk => ⟨fun g hg => ?_, fun w hw => ?_⟩⟩
  · rw [show (10000000 : Nat) = (20 + m * 2 + 4) + (10000000 - (20 + m * 2 + 4) - 1 + 1) by omega,
      runFuel_of_steps hall, runFuel_halted _ _ _ hh hflt]
  · intro g hg
    rw [hmem, cpSpec_hit _ _ _ _ g hg]
  · intro w hw
    rw [hmem, cpSpec_miss _ _ _ _ w hw]
  · rw [hmemU hk, cpSpecU_hit _ _ _ _ hg]
  · rw [hmemU hk, cpSpecU_miss _ _ _ _ hw]

set_option maxRecDepth 100000 in
/-- **Contract of `pf_copy_sx`.** For every program whose decoded text is timedomain.sx, every
fresh machine state with an idle AU pipeline whose `a0` (Y), `a1` (X) and `g0` (n) meet `CpPre`:
the routine returns without a fault; word `g` of Y holds `copyWord` of word `g` of X for every
`g < 32 n`; DMEM outside Y is unchanged; `a2`–`a19` and all `g` registers are kept. -/
theorem copy_contract (p : MProg)
    (hp : (p.code, p.labels, p.loopEnd) = (timedomainCode, timedomainLabels, timedomainLoopEnd))
    (s : St) (hs : Fresh s) (hau : AuIdle s) (hpre : CpPre (s.a[1]!) (s.a[0]!) (s.g[0]!).toNat) :
    ∃ t, run p "_pf_copy_sx" s = .ok t ∧
      (∀ g, g < 32 * (s.g[0]!).toNat →
        t.memWord ((s.a[0]!).toNat / 2 + g) = copyWord (s.memWord ((s.a[1]!).toNat / 2 + g))) ∧
      (∀ w, (w < (s.a[0]!).toNat / 2 ∨ (s.a[0]!).toNat / 2 + 32 * (s.g[0]!).toNat ≤ w) →
        t.memWord w = s.memWord w) ∧
      kept [0, 1] 20 t.a = kept [0, 1] 20 s.a ∧ kept [] 12 t.g = kept [] 12 s.g ∧ t.sload = [] := by
  obtain ⟨t, h, h1, h2, h3, h4, h5, -, -, -, -⟩ :=
    copy_core p hp s hs hpre (cpEntry s) (cpEntry_eq s hs hau) (fun file bundles => cp_pro file bundles s)
  exact ⟨t, h, h1, h2, h3, h4, h5⟩

end Vspa.Proofs
