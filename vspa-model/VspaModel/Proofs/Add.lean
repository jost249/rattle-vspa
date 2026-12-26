/-
`pf_add_sx` of timedomain.sx, part 3: the loop invariant over the AU-pipeline normal forms of
`AddIter.lean`, the prologue, and the contract (docs/PROOFS.md).

    // Y = hfx(A + X), lane by lane.
    void pf_add_sx(uint32_t *Y, const uint32_t *X, const uint32_t *A, unsigned n)

Shape of the run (25 + 3n bundles): set-up 27–36 (`clr.VRA`, pointers, precisions, S-modes,
`set.loop g0, 3`), four pipeline-filling iterations 37–48, the loop body 49–51 n times, `rts`
and two `fnop`s.
-/
import VspaModel.Proofs.AddPro
import VspaModel.Proofs.Copy

namespace Vspa.Proofs

open Vspa Vspa.Machine Vspa.Proofs.Programs
open Vspa.Arith.Lane (Prec SignMod srcConv wrConv one zero rmad)

/-! ## The specification -/

/-- One halfword pair through the AU: `hfx(x · 1 + a)` (`half_fixed` sources, `rmad` with
S1 = 1, `half_fixed` write-back). -/
def addHalf (x a : BitVec 16) : BitVec 16 :=
  (wrConv .halfFixed (rmad (srcConv .halfFixed (x.setWidth 32)) one (srcConv .halfFixed (a.setWidth 32)))).setWidth 16

/-- One word pair through the AU, halfword by halfword. -/
def addWord (x a : Word) : Word :=
  (addHalf (x.setWidth 16) (a.setWidth 16)).setWidth 32 |||
    ((addHalf ((x >>> 16).setWidth 16) ((a >>> 16).setWidth 16)).setWidth 32 <<< 16)

/-- DMEM after the first `n` lines were written: word `g` of Y is `addWord` of word `g` of X
and word `g` of A. -/
def adSpec (X A Y : Word) (orig : Nat → Word) (n : Nat) : Nat → Word :=
  updChain orig (fun g => Y.toNat / 2 + g)
    (fun g => addWord (orig (X.toNat / 2 + g)) (orig (A.toNat / 2 + g))) (32 * n)

/-- The preconditions: `n ≥ 1` lines, the three buffers line aligned and in range, and the
`n + 4` lines the routine reads from X and from A (it loads four lines ahead) disjoint from the
`n` lines of Y. -/
structure AdPre (X A Y : Word) (n : Nat) : Prop where
  n_pos    : 0 < n
  x_align  : X.toNat % 64 = 0
  a_align  : A.toNat % 64 = 0
  y_align  : Y.toNat % 64 = 0
  x_range  : X.toNat + 64 * (n + 5) < 2 ^ 32
  a_range  : A.toNat + 64 * (n + 5) < 2 ^ 32
  y_range  : Y.toNat + 64 * (n + 1) < 2 ^ 32
  disj_x   : X.toNat / 2 + 32 * (n + 4) ≤ Y.toNat / 2 ∨ Y.toNat / 2 + 32 * n ≤ X.toNat / 2
  disj_a   : A.toNat / 2 + 32 * (n + 4) ≤ Y.toNat / 2 ∨ Y.toNat / 2 + 32 * n ≤ A.toNat / 2
  /-- The `set.loop` count: the ISS stops on more than 65536 (`Machine.loopOver`); the run
  (`25 + 3n` bundles) then fits the fuel of `Machine.run`. -/
  n_le     : n ≤ 65536

/-! ## Lane lemmas -/

theorem addOf_get (V S : Lanes) (k : Nat) (hk : k < 64) : (addOf V S)[k]! = rmad V[k]! one S[k]! := by
  unfold addOf
  rw [list_toArray_getElem! _ _ _ hk]

/-- R2 after `wr.straight` of `rmad(S0 = line LX, 1, S2 = line LA)`: the added words. -/
theorem wrOf_add (old : Word) (LX LA : Array Word) (j : Nat) (hj : j < 32) :
    wrOf old (addOf (s0Of LX) (s0Of LA)) j = addWord (LX[j]!) (LA[j]!) := by
  unfold wrOf addWord addHalf
  rw [wrWord_eq, addOf_get _ _ _ (by omega), addOf_get _ _ _ (by omega), s0Of_even _ _ hj, s0Of_odd _ _ hj,
    s0Of_even _ _ hj, s0Of_odd _ _ hj]

/-- The S2 lanes of R1 are the `s0Of` lanes of the line in R1. -/
theorem s1Of_eq (v : Array Word) (L : Array Word) (h : ∀ j, j < 32 → v[32 + j]! = L[j]!) : s1Of v = s0Of L := by
  unfold s1Of s0Of
  congr 1
  apply List.map_congr_left
  intro k hk
  have hk' : k / 2 < 32 := by simp at hk; omega
  rw [h _ hk']

/-- Word `j` of a list-shaped VRA window at offset `o`. -/
theorem getElem!_of_window (v : Array Word) (o : Nat) (l : List Word) (h : (v.toList.drop o).take 32 = l)
    (j : Nat) (hj : j < 32) (hs : o + 32 ≤ v.size) : v[o + j]! = l[j]! := by
  rw [← h]
  rw [getElem!_pos v (o + j) (by omega)]
  have hl : j < ((v.toList.drop o).take 32).length := by simp; omega
  rw [getElem!_pos _ j hl]
  simp

/-! ## Unknown flags (docs/PROOFS.md, "Known outputs") -/

/-- The words the routine reads are known: lines `0 … n + 3` of X and of A (the loop loads four
lines ahead). -/
def AdKnown (X A : Word) (n : Nat) (origU : Nat → Bool) : Prop :=
  (∀ w, X.toNat / 2 ≤ w → w < X.toNat / 2 + 32 * (n + 4) → origU w = false) ∧
  (∀ w, A.toNat / 2 ≤ w → w < A.toNat / 2 + 32 * (n + 4) → origU w = false)

theorem kR0_kAd (i : Nat) (h : kR0 i = true) : kAd i = true := by
  simp only [kR0, kAd, Bool.or_eq_true, beq_iff_eq] at h ⊢; omega
theorem kR1_kAd (i : Nat) (h : kR1 i = true) : kAd i = true := by
  simp only [kR1, kAd, Bool.or_eq_true, beq_iff_eq] at h ⊢; omega
theorem kR2_kAd (i : Nat) (h : kR2 i = true) : kAd i = true := by
  simp only [kR2, kAd, Bool.or_eq_true, beq_iff_eq] at h ⊢; omega
theorem kR02_kAd (i : Nat) (h : kR02 i = true) : kAd i = true := by
  simp only [kR02, kAd, Bool.or_eq_true, beq_iff_eq] at h ⊢; omega

/-- A line of a source buffer `B` (X or A) the loop loads is known. -/
theorem ad_line_known (B Y : Word) (origU : Nat → Bool) (n i k : Nat) (hb : B.toNat % 64 = 0)
    (hd : B.toNat / 2 + 32 * (n + 4) ≤ Y.toNat / 2 ∨ Y.toNat / 2 + 32 * n ≤ B.toNat / 2)
    (hk : ∀ w, B.toNat / 2 ≤ w → w < B.toNat / 2 + 32 * (n + 4) → origU w = false)
    (D : Std.HashMap Nat Word) (U : Std.HashSet Nat)
    (hU : ∀ w, mwU D U w = cpSpecU Y origU i w) (hi : i ≤ n) (Q : Word) (hQ : Q.toNat = B.toNat + 64 * k)
    (hkn : k ≤ n + 3) : KnownL ((List.range 32).map fun j => mwU D U (lineKey Q.toNat j)).toArray := by
  apply knownL_of
  intro j hj
  have e : lineKey Q.toNat j = B.toNat / 2 + 32 * k + j := by
    show Q.toNat / 64 * 32 + j = _
    rw [hQ]; omega
  rw [e, hU, cpSpecU_miss _ _ _ _ (by omega)]
  exact hk _ (by omega) (by omega)

/-- `AdProK` from the known words of the first four lines of X and of A. -/
theorem adProK_of (s : St) (X A : Word) (hx : X.toNat % 64 = 0) (ha : A.toNat % 64 = 0)
    (hxr : X.toNat + 256 < 2 ^ 32) (har : A.toNat + 256 < 2 ^ 32)
    (hX : ∀ w, X.toNat / 2 ≤ w → w < X.toNat / 2 + 128 → s.memWordU w = false)
    (hA : ∀ w, A.toNat / 2 ≤ w → w < A.toNat / 2 + 128 → s.memWordU w = false) : AdProK s X A := by
  have key : ∀ (S : Word), S.toNat % 64 = 0 →
      (∀ w, S.toNat / 2 ≤ w → w < S.toNat / 2 + 128 → s.memWordU w = false) →
      ∀ k, k ≤ 3 → ∀ B : Word, B.toNat = S.toNat + 64 * k → MemOk s.dmem s.dmemU B.toNat := by
    intro S hs h k hk B hB j hj
    have e : Nat.add (Nat.mul (Nat.div B.toNat 64) 32) j = S.toNat / 2 + 32 * k + j := by
      show B.toNat / 64 * 32 + j = _
      rw [hB]; omega
    rw [e]
    exact h _ (by omega) (by omega)
  refine ⟨key X hx hX 0 (by omega) X (by omega), key X hx hX 1 (by omega) _ ?_, key X hx hX 2 (by omega) _ ?_,
    key X hx hX 3 (by omega) _ ?_, key A ha hA 0 (by omega) A (by omega), key A ha hA 1 (by omega) _ ?_,
    key A ha hA 2 (by omega) _ ?_, key A ha hA 3 (by omega) _ ?_⟩
  · exact (toNat_add_lit X 64 (by omega)).trans (by omega)
  · exact (toNat_add_lit X 128 (by omega)).trans (by omega)
  · exact (toNat_add_lit X 192 (by omega)).trans (by omega)
  · exact (toNat_add_lit A 64 (by omega)).trans (by omega)
  · exact (toNat_add_lit A 128 (by omega)).trans (by omega)
  · exact (toNat_add_lit A 192 (by omega)).trans (by omega)

/-! ## The invariant at bundle 51 of iteration `i` -/

structure AdInv (X A Y : Word) (orig : Nat → Word) (origU : Nat → Bool) (ka kg : List Word) (n i : Nat)
    (t : St) : Prop where
  pc       : t.pc = 51
  loops    : t.loops = [⟨49, 51, n - i⟩]
  halted   : t.halted = false
  jump     : t.jump = none
  fault    : t.fault = none
  sload    : t.sload = []
  a_size   : t.a.size = 20
  a0       : (t.a[0]!).toNat = Y.toNat + 64 * i
  a1       : (t.a[1]!).toNat = X.toNat + 64 * (i + 5)
  a2       : (t.a[2]!).toNat = A.toNat + 64 * (i + 5)
  ka       : kept [0, 1, 2] 20 t.a = ka
  kg       : kept [] 12 t.g = kg
  g_size   : t.g.size = 12
  rag      : t.rag = adRag
  mode     : t.mode = adMode
  sprec    : t.sprec = cpSprec
  auPrec   : t.auPrec = .single
  vPrec    : (t.vPrec, t.vHist) = (.halfFixed, .const .halfFixed)
  snaps_size : t.snaps.size = 3
  vra_size : t.vra.size = 256
  vraU_size : t.vraU.size = 512
  inflight : ∃ oX uX oA uA, t.inflight =
    [⟨1, srcLine orig X (i + 4), oX, uX⟩, ⟨2, srcLine orig A (i + 4), oA, uA⟩] ∧
    (AdKnown X A n origU → KnownL uX ∧ KnownL uA)
  snaps0   : ∃ U3 U r, t.snaps[0]! =
    ⟨1, s0Of (srcLine orig X (i + 3)), U3, .halfFixed⟩ :: ⟨4, s0Of (srcLine orig X (i + 2)), U, .halfFixed⟩ :: r ∧
    (AdKnown X A n origU → KnownA 64 U3 ∧ KnownA 64 U)
  snaps1   : ∃ r, t.snaps[1]! = ⟨3, ones, known, .halfFixed⟩ :: r
  snaps2   : ∃ U r, t.snaps[2]! = ⟨3, s0Of (srcLine orig A (i + 2)), U, .halfFixed⟩ :: r ∧
    (AdKnown X A n origU → KnownA 64 U)
  ops      : ∃ U l r, t.ops =
    ⟨3, addOf (s0Of (srcLine orig X (i + 1))) (s0Of (srcLine orig A (i + 1))), .real, .halfFixed, l, U⟩ :: r ∧
    (AdKnown X A n origU → KnownA 64 U)
  /-- R1 holds A line `i + 3`, which this bundle's `rd S2` reads. -/
  r1       : ∀ j, j < 32 → t.vra[32 + j]! = (srcLine orig A (i + 3))[j]!
  /-- R2 holds the sum of line `i`, which this bundle stores. -/
  r2       : ∀ j, j < 32 → t.vra[64 + j]! =
    addWord (orig (X.toNat / 2 + 32 * i + j)) (orig (A.toNat / 2 + 32 * i + j))
  mem      : ∀ w, t.memWord w = adSpec X A Y orig i w
  vraU_ok  : AdKnown X A n origU → KnownU kAd t.vraU
  memU     : AdKnown X A n origU → ∀ w, t.memWordU w = cpSpecU Y origU i w

/-! ## Normal forms from facts -/

theorem adStA_eq (t : St) (LX LA : Array Word) (oX oA : Nat) (uX uA : Array Bool)
    (V S W1 W0 : Lanes) (U Us U1 U0 : Array Bool) (l1 l0 : Nat) (r0 r1 r2 : List Snap) (ro : List OpRes)
    (left : Nat) (hpc : t.pc = 49) (hh : t.halted = false) (hj : t.jump = none) (hf : t.fault = none)
    (hl : t.loops = [⟨49, 51, left⟩]) (hi : t.inflight = [⟨0, LX, oX, uX⟩, ⟨1, LA, oA, uA⟩])
    (hs : t.sload = []) (ha : t.a.size = 20) (hrag : t.rag = adRag) (hsp : t.sprec = cpSprec)
    (hau : t.auPrec = .single)
    (hvp : (t.vPrec, t.vHist) = (.halfFixed, .const .halfFixed))
    (hmode : t.mode = adMode)
    (hn : t.snaps.size = 3) (hn0 : t.snaps[0]! = ⟨2, V, U, .halfFixed⟩ :: r0)
    (hn1 : t.snaps[1]! = ⟨1, ones, known, .halfFixed⟩ :: r1)
    (hn2 : t.snaps[2]! = ⟨1, S, Us, .halfFixed⟩ :: r2)
    (hops : t.ops = ⟨1, W1, .real, .halfFixed, l1, U1⟩ :: ⟨4, W0, .real, .halfFixed, l0, U0⟩ :: ro)
    (hv : t.vra.size = 256) (hu : t.vraU.size = 512) :
    t = adStA t (t.a[0]!) (t.a[1]!) (t.a[2]!) LX LA oX oA uX uA V S W1 W0 U Us U1 U0 l1 l0 r0 r1 r2 ro left := by
  have hA := Array.eq_lit20 t.a ha
  have hN := Array.eq_lit3 t.snaps hn
  rcases t with ⟨a, g, creg, vra, vraU, rag, sprec, auPrec, vPrec, mode, snaps, ops, inflight, sload,
    dataReg, dmem, dmemU, loops, br, rot, loopCnt, pc0, k, jump, halted, notes, fault, nco⟩
  simp only at hpc hh hj hf hl hi hs hrag hsp hau hvp hmode hn0 hn1 hn2 hops hA hN hv hu ⊢
  obtain ⟨hvp, hvh⟩ := Prod.mk.inj hvp
  subst hpc hh hj hf hl hi hs hrag hsp hau hvp hvh hmode hops
  simp only [adStA, lit_eq _ _ hv, lit_eq _ _ hu]
  rw [← hn0, ← hn1, ← hn2, ← hN, ← hA]

theorem adStA0_eq (t : St) (LX LA : Array Word) (oX oA : Nat) (uX uA : Array Bool)
    (V S W1 W0 : Lanes) (U Us U1 U0 : Array Bool) (l1 l0 : Nat) (r0 r1 r2 : List Snap) (ro : List OpRes)
    (m : Nat) (hpc : t.pc = 49) (hh : t.halted = false) (hj : t.jump = none) (hf : t.fault = none)
    (hl : t.loops = []) (hc : t.loopCnt = some (Nat.succ m))
    (hi : t.inflight = [⟨0, LX, oX, uX⟩, ⟨1, LA, oA, uA⟩])
    (hs : t.sload = []) (ha : t.a.size = 20) (hrag : t.rag = adRag) (hsp : t.sprec = cpSprec)
    (hau : t.auPrec = .single)
    (hvp : (t.vPrec, t.vHist) = (.halfFixed, .const .halfFixed))
    (hmode : t.mode = adMode)
    (hn : t.snaps.size = 3) (hn0 : t.snaps[0]! = ⟨2, V, U, .halfFixed⟩ :: r0)
    (hn1 : t.snaps[1]! = ⟨1, ones, known, .halfFixed⟩ :: r1)
    (hn2 : t.snaps[2]! = ⟨1, S, Us, .halfFixed⟩ :: r2)
    (hops : t.ops = ⟨1, W1, .real, .halfFixed, l1, U1⟩ :: ⟨4, W0, .real, .halfFixed, l0, U0⟩ :: ro)
    (hv : t.vra.size = 256) (hu : t.vraU.size = 512) :
    t = adStA0 t (t.a[0]!) (t.a[1]!) (t.a[2]!) LX LA oX oA uX uA V S W1 W0 U Us U1 U0 l1 l0 r0 r1 r2 ro m := by
  have hA := Array.eq_lit20 t.a ha
  have hN := Array.eq_lit3 t.snaps hn
  rcases t with ⟨a, g, creg, vra, vraU, rag, sprec, auPrec, vPrec, mode, snaps, ops, inflight, sload,
    dataReg, dmem, dmemU, loops, br, rot, loopCnt, pc0, k, jump, halted, notes, fault, nco⟩
  simp only at hpc hh hj hf hl hc hi hs hrag hsp hau hvp hmode hn0 hn1 hn2 hops hA hN hv hu ⊢
  obtain ⟨hvp, hvh⟩ := Prod.mk.inj hvp
  subst hpc hh hj hf hl hc hi hs hrag hsp hau hvp hvh hmode hops
  simp only [adStA0, adStA, lit_eq _ _ hv, lit_eq _ _ hu]
  rw [← hn0, ← hn1, ← hn2, ← hN, ← hA]

theorem adStB_eq (t : St) (LA LX : Array Word) (oA oX : Nat) (uA uX : Array Bool)
    (V S W1 : Lanes) (U Us U1 : Array Bool) (l1 : Nat) (r0 r1 r2 : List Snap) (ro : List OpRes)
    (left : Nat) (hpc : t.pc = 50) (hh : t.halted = false) (hj : t.jump = none) (hf : t.fault = none)
    (hl : t.loops = [⟨49, 51, left⟩]) (hi : t.inflight = [⟨0, LA, oA, uA⟩, ⟨2, LX, oX, uX⟩])
    (hs : t.sload = []) (ha : t.a.size = 20) (hrag : t.rag = adRag) (hsp : t.sprec = cpSprec)
    (hau : t.auPrec = .single)
    (hvp : (t.vPrec, t.vHist) = (.halfFixed, .const .halfFixed))
    (hmode : t.mode = adMode)
    (hn : t.snaps.size = 3) (hn0 : t.snaps[0]! = ⟨3, V, U, .halfFixed⟩ :: r0)
    (hn1 : t.snaps[1]! = ⟨2, ones, known, .halfFixed⟩ :: r1)
    (hn2 : t.snaps[2]! = ⟨2, S, Us, .halfFixed⟩ :: r2)
    (hops : t.ops = ⟨2, W1, .real, .halfFixed, l1, U1⟩ :: ro)
    (hv : t.vra.size = 256) (hu : t.vraU.size = 512) :
    t = adStB t (t.a[0]!) (t.a[1]!) (t.a[2]!) LA LX oA oX uA uX V S W1 U Us U1 l1 r0 r1 r2 ro left := by
  have hA := Array.eq_lit20 t.a ha
  have hN := Array.eq_lit3 t.snaps hn
  rcases t with ⟨a, g, creg, vra, vraU, rag, sprec, auPrec, vPrec, mode, snaps, ops, inflight, sload,
    dataReg, dmem, dmemU, loops, br, rot, loopCnt, pc0, k, jump, halted, notes, fault, nco⟩
  simp only at hpc hh hj hf hl hi hs hrag hsp hau hvp hmode hn0 hn1 hn2 hops hA hN hv hu ⊢
  obtain ⟨hvp, hvh⟩ := Prod.mk.inj hvp
  subst hpc hh hj hf hl hi hs hrag hsp hau hvp hvh hmode hops
  simp only [adStB, lit_eq _ _ hv, lit_eq _ _ hu]
  rw [← hn0, ← hn1, ← hn2, ← hN, ← hA]

theorem adStC_eq (t : St) (LX LA : Array Word) (oX oA : Nat) (uX uA : Array Bool)
    (V3 V S W1 : Lanes) (U3 U Us U1 : Array Bool) (l1 : Nat) (r0 r1 r2 : List Snap) (ro : List OpRes)
    (left : Nat) (hpc : t.pc = 51) (hh : t.halted = false) (hj : t.jump = none) (hf : t.fault = none)
    (hl : t.loops = [⟨49, 51, left⟩]) (hi : t.inflight = [⟨1, LX, oX, uX⟩, ⟨2, LA, oA, uA⟩])
    (hs : t.sload = []) (ha : t.a.size = 20) (hrag : t.rag = adRag) (hsp : t.sprec = cpSprec)
    (hau : t.auPrec = .single)
    (hvp : (t.vPrec, t.vHist) = (.halfFixed, .const .halfFixed))
    (hmode : t.mode = adMode)
    (hn : t.snaps.size = 3) (hn0 : t.snaps[0]! = ⟨1, V3, U3, .halfFixed⟩ :: ⟨4, V, U, .halfFixed⟩ :: r0)
    (hn1 : t.snaps[1]! = ⟨3, ones, known, .halfFixed⟩ :: r1)
    (hn2 : t.snaps[2]! = ⟨3, S, Us, .halfFixed⟩ :: r2)
    (hops : t.ops = ⟨3, W1, .real, .halfFixed, l1, U1⟩ :: ro)
    (hv : t.vra.size = 256) (hu : t.vraU.size = 512) :
    t = adStC t (t.a[0]!) (t.a[1]!) (t.a[2]!) LX LA oX oA uX uA V3 V S W1 U3 U Us U1 l1 r0 r1 r2 ro left := by
  have hA := Array.eq_lit20 t.a ha
  have hN := Array.eq_lit3 t.snaps hn
  rcases t with ⟨a, g, creg, vra, vraU, rag, sprec, auPrec, vPrec, mode, snaps, ops, inflight, sload,
    dataReg, dmem, dmemU, loops, br, rot, loopCnt, pc0, k, jump, halted, notes, fault, nco⟩
  simp only at hpc hh hj hf hl hi hs hrag hsp hau hvp hmode hn0 hn1 hn2 hops hA hN hv hu ⊢
  obtain ⟨hvp, hvh⟩ := Prod.mk.inj hvp
  subst hpc hh hj hf hl hi hs hrag hsp hau hvp hvh hmode hops
  simp only [adStC, lit_eq _ _ hv, lit_eq _ _ hu]
  rw [← hn0, ← hn1, ← hn2, ← hN, ← hA]

theorem adEntry_eq (s : St) (hs : Fresh s) (hau : AuIdle s) :
    { s with pc := 27 } = adEntry s (s.a[0]!) (s.a[1]!) (s.a[2]!) (s.g[0]!) := by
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
  simp only [adEntry, lit_eq _ _ hv, lit_eq _ _ hu]
  rw [e1, e2, ← hmd, ← ha, ← hg]

/-! ## DMEM facts -/

/-- A source buffer (X or A) stays as it was while Y is written. -/
theorem adSpec_src (X A Y B : Word) (orig : Nat → Word) (n k w : Nat) (hk : k ≤ n)
    (hw : B.toNat / 2 ≤ w ∧ w < B.toNat / 2 + 32 * (n + 4))
    (hd : B.toNat / 2 + 32 * (n + 4) ≤ Y.toNat / 2 ∨ Y.toNat / 2 + 32 * n ≤ B.toNat / 2) :
    adSpec X A Y orig k w = orig w := by
  unfold adSpec
  apply updChain_miss
  intro j hj
  omega

/-- The store of line `i`. -/
theorem adSpec_succ (X A Y : Word) (orig : Nat → Word) (i : Nat) (D : Std.HashMap Nat Word) (P : Word)
    (vra : Array Word) (hy : Y.toNat % 64 = 0) (hP : P.toNat = Y.toNat + 64 * i)
    (hmem : ∀ w, D.getD w 0#32 = adSpec X A Y orig i w)
    (hr2 : ∀ j, j < 32 → vra[64 + j]! =
      addWord (orig (X.toNat / 2 + 32 * i + j)) (orig (A.toNat / 2 + 32 * i + j))) (w : Nat) :
    (insChain D (lineKey P.toNat) (fun j => vra[64 + j]!) 32).getD w 0#32 = adSpec X A Y orig (i + 1) w := by
  rw [getD_insChain]
  rw [updChain_ext (fun w => D.getD w 0#32) (adSpec X A Y orig i) _ _ _ hmem]
  rw [updChain_congr _ _ (fun j => Y.toNat / 2 + (32 * i + j)) _
    (fun j => addWord (orig (X.toNat / 2 + (32 * i + j))) (orig (A.toNat / 2 + (32 * i + j)))) 32
    (fun j hj => ⟨by
      show P.toNat / 64 * 32 + j = _
      rw [hP]; omega, by rw [hr2 j hj]; simp only [Nat.add_assoc]⟩)]
  unfold adSpec
  rw [show 32 * (i + 1) = 32 * i + 32 by omega, updChain_add]

/-! ## One iteration on the invariant -/

set_option maxRecDepth 100000 in
theorem ad_step (file : String) (bundles : Array Bundle) (X A Y : Word) (orig : Nat → Word)
    (origU : Nat → Bool) (ka kg : List Word) (n : Nat) (hpre : AdPre X A Y n) (i : Nat) (hi : i + 1 < n)
    (t : St) (hI : AdInv X A Y orig origU ka kg n i t) :
    OkWith (AdInv X A Y orig origU ka kg n (i + 1)) (steps (tdProg file bundles) 3 t) := by
  obtain ⟨oX, uX, oA, uA, hinf, kinf⟩ := hI.inflight
  obtain ⟨U3, U, r0, hs0, ks0⟩ := hI.snaps0
  obtain ⟨r1, hs1⟩ := hI.snaps1
  obtain ⟨Us, r2, hs2, ks2⟩ := hI.snaps2
  obtain ⟨U1, l1, ro, hops, kops⟩ := hI.ops
  obtain ⟨m, hm⟩ : ∃ m, n - i = m + 2 := ⟨n - i - 2, by omega⟩
  have hl : t.loops = [⟨49, 51, m + 2⟩] := by rw [hI.loops, hm]
  have hxr := hpre.x_range
  have har := hpre.a_range
  have hyr := hpre.y_range
  have hxa := hpre.x_align
  have haa := hpre.a_align
  -- bundle 51
  have ht := adStC_eq t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI.pc hI.halted hI.jump hI.fault hl hinf
    hI.sload hI.a_size hI.rag hI.sprec hI.auPrec hI.vPrec hI.mode hI.snaps_size hs0 hs1 hs2 hops hI.vra_size
    hI.vraU_size
  rw [ht]
  obtain ⟨t1, h1, C⟩ := ad_c file bundles t (t.a[0]!) (t.a[1]!) (t.a[2]!) (srcLine orig X (i + 4))
    (srcLine orig A (i + 4)) oX oA uX uA (s0Of (srcLine orig X (i + 3))) (s0Of (srcLine orig X (i + 2)))
    (s0Of (srcLine orig A (i + 2))) (addOf (s0Of (srcLine orig X (i + 1))) (s0Of (srcLine orig A (i + 1))))
    U3 U Us U1 l1 r0 r1 r2 ro m
  -- bundle 49
  obtain ⟨r0', hc0⟩ := C.snaps0
  obtain ⟨r1', hc1⟩ := C.snaps1
  obtain ⟨Us', r2', hc2, kc2⟩ := C.snaps2
  obtain ⟨Uo, ro', hco, kco⟩ := C.ops
  have ht1 := adStA_eq t1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (m + 1) C.pc C.halted C.jump C.fault
    C.loops C.inflight C.sload C.a_size C.rag C.sprec C.auPrec C.vPrec C.mode C.snaps_size hc0 hc1 hc2 hco
    C.vra_size C.vraU_size
  obtain ⟨t2, h2, Ap⟩ := ad_a file bundles t1 (t1.a[0]!) (t1.a[1]!) (t1.a[2]!) (srcLine orig X (i + 4))
    (srcLine orig A (i + 4)) oX oA uX uA (s0Of (srcLine orig X (i + 3))) (s1Of t.vra)
    (addOf (s0Of (srcLine orig X (i + 2))) (s0Of (srcLine orig A (i + 2))))
    (addOf (s0Of (srcLine orig X (i + 1))) (s0Of (srcLine orig A (i + 1)))) U3 Us' Uo U1 51 l1 r0' r1' r2' ro'
    (m + 1)
  have h2' : steps (tdProg file bundles) 1 t1 = .ok t2 := by rw [ht1]; exact h2
  -- bundle 50
  obtain ⟨u5, ha_inf, ea5⟩ := Ap.inflight
  obtain ⟨r0'', ha0⟩ := Ap.snaps0
  obtain ⟨r1'', ha1⟩ := Ap.snaps1
  obtain ⟨r2'', ha2⟩ := Ap.snaps2
  obtain ⟨ro'', hao⟩ := Ap.ops
  have ht2 := adStB_eq t2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (m + 1) Ap.pc Ap.halted Ap.jump Ap.fault
    Ap.loops ha_inf Ap.sload Ap.a_size Ap.rag Ap.sprec Ap.auPrec Ap.vPrec Ap.mode Ap.snaps_size ha0 ha1 ha2 hao
    Ap.vra_size Ap.vraU_size
  obtain ⟨t3, h3, B⟩ := ad_b file bundles t2 (t2.a[0]!) (t2.a[1]!) (t2.a[2]!) (srcLine orig A (i + 4))
    (lineOf t1.dmem (t1.a[1]!).toNat) oA ((t1.a[1]!).toNat % 64) uA u5 (s0Of (srcLine orig X (i + 3))) (s1Of t.vra)
    (addOf (s0Of (srcLine orig X (i + 2))) (s0Of (srcLine orig A (i + 2)))) U3 Us' Uo 51 r0'' r1'' r2'' ro''
    (m + 1)
  have h3' : steps (tdProg file bundles) 1 t2 = .ok t3 := by rw [ht2]; exact h3
  have h123 := steps_trans (steps_trans h1 h2') h3'
  refine ⟨t3, h123, ?_⟩
  -- DMEM after the store of line i
  have hmem1 : ∀ w, t1.memWord w = adSpec X A Y orig (i + 1) w := by
    intro w
    show t1.dmem.getD w 0#32 = _
    rw [C.dmem]
    exact adSpec_succ X A Y orig i t.dmem (t.a[0]!) t.vra hpre.y_align hI.a0 hI.mem hI.r2 w
  have hmem : ∀ w, t3.memWord w = adSpec X A Y orig (i + 1) w := by
    intro w
    show t3.dmem.getD w 0#32 = _
    rw [B.dmem, Ap.dmem]
    exact hmem1 w
  have hSrc : ∀ B : Word, (B.toNat / 2 + 32 * (n + 4) ≤ Y.toNat / 2 ∨ Y.toNat / 2 + 32 * n ≤ B.toNat / 2) →
      ∀ k, k ≤ n + 3 → ∀ j, j < 32 →
      t1.dmem.getD (B.toNat / 2 + 32 * k + j) 0#32 = orig (B.toNat / 2 + 32 * k + j) := by
    intro B hd k hk j hj
    show t1.memWord _ = _
    rw [hmem1, adSpec_src X A Y B orig n (i + 1) _ (by omega) (by omega) hd]
  have hQ : (t1.a[1]!).toNat = X.toNat + 64 * (i + 5) := by rw [C.a1, hI.a1]
  have hR : (t2.a[2]!).toNat = A.toNat + 64 * (i + 5) := by rw [Ap.a2, C.a2, hI.a2]
  have hR0 : ∀ j, j < 32 → t2.vra[j]! = (srcLine orig X (i + 4))[j]! := by
    intro j hj
    rw [getElem!_of_take _ _ Ap.r0 j hj (by rw [Ap.vra_size]; omega), map_range_getElem! _ _ _ hj]
  have hS2 : s1Of t.vra = s0Of (srcLine orig A (i + 3)) := s1Of_eq _ _ hI.r1
  -- unknown flags
  have hU1 : AdKnown X A n origU → ∀ w, mwU t1.dmem t1.dmemU w = cpSpecU Y origU (i + 1) w := by
    intro hk w
    rw [C.dmem, C.dmemU (KnownU.mono kR2_kAd (hI.vraU_ok hk))]
    exact cpSpecU_succ Y origU i t.dmem t.dmemU (t.a[0]!) _ hpre.y_align hI.a0 (hI.memU hk) w
  have hV1 : AdKnown X A n origU → KnownU kAd t1.vraU := fun hk => UOk.known (C.vraU_ok (hI.vraU_ok hk))
  have hV2 : AdKnown X A n origU → KnownU kAd t2.vraU := fun hk =>
    UOk.known (Ap.vraU_ok (KnownU.mono kR1_kAd (hV1 hk)) (kinf hk).1 (kops hk))
  have hV3 : AdKnown X A n origU → KnownU kAd t3.vraU := fun hk =>
    UOk.known (B.vraU_ok (KnownU.mono kR02_kAd (hV2 hk)) (kinf hk).2)
  refine
    { pc := B.pc
      loops := by rw [B.loops, show n - (i + 1) = m + 1 by omega]
      halted := B.halted, jump := B.jump, fault := B.fault, sload := B.sload, a_size := B.a_size
      a0 := by
        have hc : (t.a[0]!).toNat + 64 < 2 ^ 32 := by rw [hI.a0]; omega
        rw [B.a0, Ap.a0, C.a0, toNat_add_lit _ _ hc, hI.a0]; omega
      a1 := by
        have hc : (t1.a[1]!).toNat + 64 < 2 ^ 32 := by rw [hQ]; omega
        rw [B.a1, Ap.a1, toNat_add_lit _ _ hc, hQ]; omega
      a2 := by
        have hc : (t2.a[2]!).toNat + 64 < 2 ^ 32 := by rw [hR]; omega
        rw [B.a2, toNat_add_lit _ _ hc, hR]; omega
      ka := by rw [B.kept_a, Ap.kept_a, C.kept_a]; exact hI.ka
      kg := by rw [B.g_eq, Ap.g_eq, C.g_eq]; exact hI.kg
      g_size := by rw [B.g_eq, Ap.g_eq, C.g_eq]; exact hI.g_size
      rag := B.rag, mode := B.mode, sprec := B.sprec, auPrec := B.auPrec, vPrec := B.vPrec
      snaps_size := B.snaps_size, vra_size := B.vra_size, vraU_size := B.vraU_size
      inflight := by
        obtain ⟨u6, h6, e6⟩ := B.inflight
        refine ⟨(t1.a[1]!).toNat % 64, u5, (t2.a[2]!).toNat % 64, u6, ?_, fun hk => ⟨?_, ?_⟩⟩
        rotate_left 1
        · rw [ea5]
          exact ad_line_known X Y origU n (i + 1) (i + 5) hxa hpre.disj_x hk.1 _ _ (hU1 hk) (by omega) _ hQ
            (by omega)
        · rw [e6, Ap.dmem, Ap.dmemU]
          exact ad_line_known A Y origU n (i + 1) (i + 5) haa hpre.disj_a hk.2 _ _ (hU1 hk) (by omega) _ hR
            (by omega)
        have eX : lineOf t1.dmem (t1.a[1]!).toNat = srcLine orig X (i + 5) :=
          lineOf_eq t1.dmem orig X (i + 5) _ hxa hQ (hSrc X hpre.disj_x (i + 5) (by omega))
        have eA : lineOf t2.dmem (t2.a[2]!).toNat = srcLine orig A (i + 5) := by
          rw [Ap.dmem]
          exact lineOf_eq t1.dmem orig A (i + 5) _ haa hR (hSrc A hpre.disj_a (i + 5) (by omega))
        rw [h6, eX, eA]
      snaps0 := by
        obtain ⟨U', r, h0, k0⟩ := B.snaps0
        refine ⟨U', U3, r, ?_, fun hk => ⟨UOkN.known (k0 (KnownU.mono kR0_kAd (hV2 hk))), (ks0 hk).1⟩⟩
        rw [h0, s0Of_congr _ _ hR0]
      snaps1 := B.snaps1
      snaps2 := by
        obtain ⟨r, h0⟩ := B.snaps2
        exact ⟨Us', r, by rw [h0, hS2], fun hk => UOkN.known (kc2 (KnownU.mono kR1_kAd (hI.vraU_ok hk)))⟩
      ops := by
        obtain ⟨r, h0⟩ := B.ops
        exact ⟨Uo, 51, r, h0, fun hk => UOkN.known (kco (ks0 hk).2 (ks2 hk))⟩
      r1 := by
        intro j hj
        rw [getElem!_of_window _ 32 _ B.r1 j hj (by rw [B.vra_size]; omega), map_range_getElem! _ _ _ hj]
      r2 := by
        intro j hj
        rw [getElem!_of_window _ 64 _ B.r2 j hj (by rw [B.vra_size]; omega), map_range_getElem! _ _ _ hj,
          getElem!_of_window _ 64 _ Ap.r2 j hj (by rw [Ap.vra_size]; omega), map_range_getElem! _ _ _ hj,
          wrOf_add _ _ _ _ hj, srcLine_get _ _ _ _ hj, srcLine_get _ _ _ _ hj]
      mem := hmem
      vraU_ok := hV3
      memU := by
        intro hk w
        show mwU t3.dmem t3.dmemU w = _
        rw [B.dmem, B.dmemU, Ap.dmem, Ap.dmemU]
        exact hU1 hk w }

/-! ## The last iteration, the return -/

set_option maxRecDepth 100000 in
theorem ad_finish (file : String) (bundles : Array Bundle) (X A Y : Word) (orig : Nat → Word)
    (origU : Nat → Bool) (ka kg : List Word) (n : Nat) (hpre : AdPre X A Y n) (i : Nat) (hi : i + 1 = n)
    (t : St) (hI : AdInv X A Y orig origU ka kg n i t) :
    OkWith (fun t' => t'.halted = true ∧ t'.fault = none ∧ (∀ w, t'.memWord w = adSpec X A Y orig n w) ∧
      kept [0, 1, 2] 20 t'.a = ka ∧ kept [] 12 t'.g = kg ∧ t'.sload = [] ∧ AuRest t' ∧
      (AdKnown X A n origU → ∀ w, t'.memWordU w = cpSpecU Y origU n w)) (steps (tdProg file bundles) 4 t) := by
  obtain ⟨oX, uX, oA, uA, hinf, -⟩ := hI.inflight
  obtain ⟨U3, U, r0, hs0, -⟩ := hI.snaps0
  obtain ⟨r1, hs1⟩ := hI.snaps1
  obtain ⟨Us, r2, hs2, -⟩ := hI.snaps2
  obtain ⟨U1, l1, ro, hops, -⟩ := hI.ops
  have hl : t.loops = [⟨49, 51, 1⟩] := by rw [hI.loops, show n - i = 1 by omega]
  have ht := adStC_eq t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI.pc hI.halted hI.jump hI.fault hl hinf
    hI.sload hI.a_size hI.rag hI.sprec hI.auPrec hI.vPrec hI.mode hI.snaps_size hs0 hs1 hs2 hops hI.vra_size
    hI.vraU_size
  rw [ht]
  obtain ⟨t', h', L⟩ := ad_last file bundles t (t.a[0]!) (t.a[1]!) (t.a[2]!) (srcLine orig X (i + 4))
    (srcLine orig A (i + 4)) oX oA uX uA (s0Of (srcLine orig X (i + 3))) (s0Of (srcLine orig X (i + 2)))
    (s0Of (srcLine orig A (i + 2))) (addOf (s0Of (srcLine orig X (i + 1))) (s0Of (srcLine orig A (i + 1))))
    U3 U Us U1 l1 r0 r1 r2 ro
  refine ⟨t', h', L.halted, L.fault, ?_, by rw [L.kept_a]; exact hI.ka, by rw [L.g_eq]; exact hI.kg, L.sload,
    ⟨L.loops, L.jump, L.inflight, L.a_size, by rw [L.g_eq]; exact hI.g_size, L.snaps_size, L.vra_size,
      L.vraU_size, L.ops_real, by rw [L.mode]; rfl, by rw [L.mode]; rfl, by rw [L.mode]; rfl,
      by rw [L.sprec]; rfl⟩, ?_⟩
  · intro w
    show t'.dmem.getD w 0#32 = _
    rw [L.dmem, ← hi]
    exact adSpec_succ X A Y orig i t.dmem (t.a[0]!) t.vra hpre.y_align hI.a0 hI.mem hI.r2 w
  · intro hk w
    show mwU t'.dmem t'.dmemU w = _
    rw [L.dmem, L.dmemU (KnownU.mono kR2_kAd (hI.vraU_ok hk)), ← hi]
    exact cpSpecU_succ Y origU i t.dmem t.dmemU (t.a[0]!) _ hpre.y_align hI.a0 (hI.memU hk) w

/-! ## The entry and the first iteration -/

set_option maxRecDepth 100000 in
/-- The prologue, the first iteration's bundles 49 and 50: the invariant at iteration 0. -/
theorem ad_start_of (file : String) (bundles : Array Bundle) (s : St) (Y X A : Word) (m : Nat)
    (hm : Nat.succ m < 2 ^ 32) (hpre : AdPre X A Y (Nat.succ m)) (E : St)
    (hpro : OkWith (AdPro s Y X A (BitVec.ofFin ⟨Nat.succ m, hm⟩) m) (steps (tdProg file bundles) 22 E)) :
    OkWith (AdInv X A Y s.memWord s.memWordU (kept [0, 1, 2] 20 s.a)
      (BitVec.ofFin ⟨Nat.succ m, hm⟩ :: kept [0] 12 s.g) (Nat.succ m) 0) (steps (tdProg file bundles) 24 E) := by
  obtain ⟨t0, h0, Pr⟩ := hpro
  obtain ⟨oX, uX, oA, uA, hinf, kinf⟩ := Pr.inflight
  obtain ⟨U, r0, hs0, ks0⟩ := Pr.snaps0
  obtain ⟨r1, hs1⟩ := Pr.snaps1
  obtain ⟨Us, r2, hs2, ks2⟩ := Pr.snaps2
  obtain ⟨U1, U0, ro, hops, kops⟩ := Pr.ops
  have ht0 := adStA0_eq t0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m Pr.pc Pr.halted Pr.jump Pr.fault Pr.loops
    Pr.loopCnt hinf Pr.sload Pr.a_size Pr.rag Pr.sprec Pr.auPrec Pr.vPrec Pr.mode Pr.snaps_size hs0 hs1 hs2 hops
    Pr.vra_size Pr.vraU_size
  obtain ⟨t1, h1, Ap⟩ := ad_a0 file bundles t0 (t0.a[0]!) (t0.a[1]!) (t0.a[2]!) _ _ oX oA uX uA _ _ _ _
    U Us U1 U0 48 45 r0 r1 r2 ro m hpre.n_le
  have h1' : steps (tdProg file bundles) 1 t0 = .ok t1 := by rw [ht0]; exact h1
  obtain ⟨u5, ha_inf, ea5⟩ := Ap.inflight
  obtain ⟨r0', ha0⟩ := Ap.snaps0
  obtain ⟨r1', ha1⟩ := Ap.snaps1
  obtain ⟨r2', ha2⟩ := Ap.snaps2
  obtain ⟨ro', hao⟩ := Ap.ops
  have ht1 := adStB_eq t1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.succ m) Ap.pc Ap.halted Ap.jump Ap.fault
    Ap.loops ha_inf Ap.sload Ap.a_size Ap.rag Ap.sprec Ap.auPrec Ap.vPrec Ap.mode Ap.snaps_size ha0 ha1 ha2 hao
    Ap.vra_size Ap.vraU_size
  obtain ⟨t2, h2, B⟩ := ad_b file bundles t1 (t1.a[0]!) (t1.a[1]!) (t1.a[2]!) _ _ oA ((t0.a[1]!).toNat % 64)
    uA u5 _ _ _ U Us U1 48 r0' r1' r2' ro' (Nat.succ m)
  have h2' : steps (tdProg file bundles) 1 t1 = .ok t2 := by rw [ht1]; exact h2
  have h012 := steps_trans (steps_trans h0 h1') h2'
  refine ⟨t2, h012, ?_⟩
  have hxa := hpre.x_align
  have hxr := hpre.x_range
  have haa := hpre.a_align
  have har := hpre.a_range
  have hlX : ∀ k, k ≤ 5 → lineOf s.dmem (X + BitVec.ofNat 32 (64 * k)).toNat = srcLine s.memWord X k :=
    fun k hk => lineOf_entry s X k hxa (by omega)
  have hlA : ∀ k, k ≤ 5 → lineOf s.dmem (A + BitVec.ofNat 32 (64 * k)).toNat = srcLine s.memWord A k :=
    fun k hk => lineOf_entry s A k haa (by omega)
  have hlX0 : lineOf s.dmem X.toNat = srcLine s.memWord X 0 :=
    lineOf_eq s.dmem s.memWord X 0 _ hxa (by omega) (fun _ _ => rfl)
  have hlA0 : lineOf s.dmem A.toNat = srcLine s.memWord A 0 :=
    lineOf_eq s.dmem s.memWord A 0 _ haa (by omega) (fun _ _ => rfl)
  have hR0 : ∀ j, j < 32 → t1.vra[j]! = (srcLine s.memWord X 3)[j]! := by
    intro j hj
    rw [getElem!_of_take _ _ Ap.r0 j hj (by rw [Ap.vra_size]; omega), map_range_getElem! _ _ _ hj]
    rw [← hlX 3 (by omega)]
  have hX1 : (X + BitVec.ofNat 32 256).toNat + 64 < 2 ^ 32 := by
    rw [toNat_add_lit _ _ (by omega)]; omega
  have hA1 : (A + BitVec.ofNat 32 256).toNat + 64 < 2 ^ 32 := by
    rw [toNat_add_lit _ _ (by omega)]; omega
  -- unknown flags
  have hK : AdKnown X A (Nat.succ m) s.memWordU → AdProK s X A := fun hk =>
    adProK_of s X A hxa haa (by omega) (by omega) (fun w h1 h2 => hk.1 w h1 (by omega))
      (fun w h1 h2 => hk.2 w h1 (by omega))
  have hU0 : ∀ w, mwU t0.dmem t0.dmemU w = cpSpecU Y s.memWordU 0 w := by
    intro w
    rw [Pr.dmem, Pr.dmemU, cpSpecU_miss _ _ _ _ (by omega)]
    rfl
  have hV0 : AdKnown X A (Nat.succ m) s.memWordU → KnownU kR1 t0.vraU := fun hk => UOk.known (Pr.vraU_ok (hK hk))
  have hV1 : AdKnown X A (Nat.succ m) s.memWordU → KnownU kAd t1.vraU := fun hk =>
    UOk.known (Ap.vraU_ok (hV0 hk) (UOkN.known (kinf (hK hk)).1) (UOkN.known (kops (hK hk)).2))
  have hV2 : AdKnown X A (Nat.succ m) s.memWordU → KnownU kAd t2.vraU := fun hk =>
    UOk.known (B.vraU_ok (KnownU.mono kR02_kAd (hV1 hk)) (UOkN.known (kinf (hK hk)).2))
  refine
    { pc := B.pc
      loops := by rw [B.loops, Nat.sub_zero]
      halted := B.halted, jump := B.jump, fault := B.fault, sload := B.sload, a_size := B.a_size
      a0 := by rw [B.a0, Ap.a0, Pr.a0]; omega
      a1 := by
        rw [B.a1, Ap.a1, Pr.a1, toNat_add_lit _ _ hX1, toNat_add_lit _ _ (by omega)]
      a2 := by
        have hc : (t1.a[2]!).toNat + 64 < 2 ^ 32 := by rw [Ap.a2, Pr.a2]; exact hA1
        rw [B.a2, toNat_add_lit _ _ hc, Ap.a2, Pr.a2, toNat_add_lit _ _ (by omega)]
      ka := by rw [B.kept_a, Ap.kept_a]; exact Pr.kept_a
      kg := by rw [B.g_eq, Ap.g_eq, Pr.g_eq]; rfl
      g_size := by rw [B.g_eq, Ap.g_eq, Pr.g_eq]; rfl
      rag := B.rag, mode := B.mode, sprec := B.sprec, auPrec := B.auPrec, vPrec := B.vPrec
      snaps_size := B.snaps_size, vra_size := B.vra_size, vraU_size := B.vraU_size
      inflight := by
        obtain ⟨u6, h6, e6⟩ := B.inflight
        refine ⟨(t0.a[1]!).toNat % 64, u5, (t1.a[2]!).toNat % 64, u6, ?_, fun hk => ⟨?_, ?_⟩⟩
        rotate_left 1
        · rw [ea5]
          exact ad_line_known X Y s.memWordU (Nat.succ m) 0 4 hxa hpre.disj_x hk.1 _ _ hU0 (by omega) _
            (by rw [Pr.a1, toNat_add_lit X 256 (by omega)]) (by omega)
        · rw [e6, Ap.dmem, Ap.dmemU]
          exact ad_line_known A Y s.memWordU (Nat.succ m) 0 4 haa hpre.disj_a hk.2 _ _ hU0 (by omega) _
            (by rw [Ap.a2, Pr.a2, toNat_add_lit A 256 (by omega)]) (by omega)
        have eX : lineOf t0.dmem (t0.a[1]!).toNat = srcLine s.memWord X 4 := by
          rw [Pr.dmem, Pr.a1]; exact hlX 4 (by omega)
        have eA : lineOf t1.dmem (t1.a[2]!).toNat = srcLine s.memWord A 4 := by
          rw [Ap.dmem, Pr.dmem, Ap.a2, Pr.a2]; exact hlA 4 (by omega)
        rw [h6, eX, eA]
      snaps0 := by
        obtain ⟨U', r, h0, k0⟩ := B.snaps0
        refine ⟨U', U, r, ?_, fun hk => ⟨UOkN.known (k0 (KnownU.mono kR0_kAd (hV1 hk))), UOkN.known (ks0 (hK hk))⟩⟩
        rw [h0, s0Of_congr _ _ hR0, hlX 2 (by omega)]
      snaps1 := B.snaps1
      snaps2 := by
        obtain ⟨r, h0⟩ := B.snaps2
        refine ⟨Us, r, ?_, fun hk => UOkN.known (ks2 (hK hk))⟩
        rw [h0, hlA 2 (by omega)]
      ops := by
        obtain ⟨r, h0⟩ := B.ops
        refine ⟨U1, 48, r, ?_, fun hk => UOkN.known (kops (hK hk)).1⟩
        rw [h0, hlX 1 (by omega), hlA 1 (by omega)]
      r1 := by
        intro j hj
        rw [getElem!_of_window _ 32 _ B.r1 j hj (by rw [B.vra_size]; omega), map_range_getElem! _ _ _ hj,
          hlA 3 (by omega)]
      r2 := by
        intro j hj
        rw [getElem!_of_window _ 64 _ B.r2 j hj (by rw [B.vra_size]; omega), map_range_getElem! _ _ _ hj,
          getElem!_of_window _ 64 _ Ap.r2 j hj (by rw [Ap.vra_size]; omega), map_range_getElem! _ _ _ hj,
          hlX0, hlA0, wrOf_add _ _ _ _ hj, srcLine_get _ _ _ _ hj, srcLine_get _ _ _ _ hj]
      mem := by
        intro w
        show t2.dmem.getD w 0#32 = _
        rw [B.dmem, Ap.dmem, Pr.dmem]
        rfl
      vraU_ok := hV2
      memU := by
        intro _ w
        show mwU t2.dmem t2.dmemU w = _
        rw [B.dmem, B.dmemU, Ap.dmem, Ap.dmemU]
        exact hU0 w }

/-! ## The contract -/

theorem adSpec_hit (X A Y : Word) (orig : Nat → Word) (n g : Nat) (hg : g < 32 * n) :
    adSpec X A Y orig n (Y.toNat / 2 + g) = addWord (orig (X.toNat / 2 + g)) (orig (A.toNat / 2 + g)) := by
  unfold adSpec
  apply updChain_hit _ _ _ _ _ g hg rfl
  intro j _ hne e
  exact hne (by omega)

theorem adSpec_miss (X A Y : Word) (orig : Nat → Word) (n w : Nat)
    (hw : w < Y.toNat / 2 ∨ Y.toNat / 2 + 32 * n ≤ w) : adSpec X A Y orig n w = orig w := by
  unfold adSpec
  apply updChain_miss
  intro j hj
  omega

theorem ad_start (file : String) (bundles : Array Bundle) (s : St) (Y X A : Word) (m : Nat)
    (hm : Nat.succ m < 2 ^ 32) (hpre : AdPre X A Y (Nat.succ m)) :
    OkWith (AdInv X A Y s.memWord s.memWordU (kept [0, 1, 2] 20 s.a)
      (BitVec.ofFin ⟨Nat.succ m, hm⟩ :: kept [0] 12 s.g) (Nat.succ m) 0)
      (steps (tdProg file bundles) 24 (adEntry s Y X A (BitVec.ofFin ⟨Nat.succ m, hm⟩))) :=
  ad_start_of file bundles s Y X A m hm hpre _ (ad_pro file bundles s Y X A m hm)

set_option maxRecDepth 100000 in
/-- `pf_add_sx` from any entry normal form `E` that equals the entry state and whose prologue
reaches `AdPro`: the contract, and `AuRest` for the next routine. -/
theorem add_core (p : MProg)
    (hp : (p.code, p.labels, p.loopEnd) = (timedomainCode, timedomainLabels, timedomainLoopEnd))
    (s : St) (hs : Fresh s) (hpre : AdPre (s.a[1]!) (s.a[2]!) (s.a[0]!) (s.g[0]!).toNat)
    (E : Word → Word → Word → Word → St)
    (hE : { s with pc := 27 } = E (s.a[0]!) (s.a[1]!) (s.a[2]!) (s.g[0]!))
    (hpro : ∀ file bundles Y X A m (hm : Nat.succ m < 2 ^ 32),
      OkWith (AdPro s Y X A (BitVec.ofFin ⟨Nat.succ m, hm⟩) m)
        (steps (tdProg file bundles) 22 (E Y X A (BitVec.ofFin ⟨Nat.succ m, hm⟩)))) :
    ∃ t, run p "_pf_add_sx" s = .ok t ∧
      (∀ g, g < 32 * (s.g[0]!).toNat →
        t.memWord ((s.a[0]!).toNat / 2 + g) =
          addWord (s.memWord ((s.a[1]!).toNat / 2 + g)) (s.memWord ((s.a[2]!).toNat / 2 + g))) ∧
      (∀ w, (w < (s.a[0]!).toNat / 2 ∨ (s.a[0]!).toNat / 2 + 32 * (s.g[0]!).toNat ≤ w) →
        t.memWord w = s.memWord w) ∧
      kept [0, 1, 2] 20 t.a = kept [0, 1, 2] 20 s.a ∧ kept [] 12 t.g = kept [] 12 s.g ∧ t.sload = [] ∧
      t.halted = true ∧ t.fault = none ∧ AuRest t ∧
      (AdKnown (s.a[1]!) (s.a[2]!) (s.g[0]!).toNat s.memWordU →
        (∀ g, g < 32 * (s.g[0]!).toNat → t.memWordU ((s.a[0]!).toNat / 2 + g) = false) ∧
        (∀ w, (w < (s.a[0]!).toNat / 2 ∨ (s.a[0]!).toNat / 2 + 32 * (s.g[0]!).toNat ≤ w) →
          t.memWordU w = s.memWordU w)) := by
  rw [tdProg_eq p hp]
  generalize p.file = file
  generalize p.bundles = bundles
  rw [run_eq _ _ _ 27 rfl, hE]
  have hkg : kept [] 12 s.g = s.g[0]! :: kept [0] 12 s.g := by
    rw [Array.eq_lit12 s.g hs.g_size]; rfl
  rw [hkg]
  generalize hY : s.a[0]! = Y at hpre ⊢
  generalize hX : s.a[1]! = X at hpre ⊢
  generalize hA : s.a[2]! = A at hpre ⊢
  obtain ⟨m, hm⟩ : ∃ m, (s.g[0]!).toNat = Nat.succ m := ⟨(s.g[0]!).toNat - 1, by have := hpre.n_pos; omega⟩
  have hlt : Nat.succ m < 2 ^ 32 := hm ▸ (s.g[0]!).isLt
  have hG : s.g[0]! = BitVec.ofFin ⟨Nat.succ m, hlt⟩ := BitVec.eq_of_toNat_eq (by rw [hm]; rfl)
  rw [hm] at hpre ⊢
  rw [hG]
  obtain ⟨t1, h1, I0⟩ := ad_start_of file bundles s Y X A m hlt hpre _ (hpro file bundles Y X A m hlt)
  obtain ⟨tn, hn, In⟩ := iterate (p := tdProg file bundles)
    (I := AdInv X A Y s.memWord s.memWordU (kept [0, 1, 2] 20 s.a)
      (BitVec.ofFin ⟨Nat.succ m, hlt⟩ :: kept [0] 12 s.g) (Nat.succ m))
    (L := 3) (N := m) (fun i hi t hI => ad_step file bundles X A Y _ _ _ _ _ hpre i (by omega) t hI) m
    (Nat.le_refl _) t1 I0
  obtain ⟨tf, hf, hh, hflt, hmem, hka, hkg', hsl, hrest, hmemU⟩ :=
    ad_finish file bundles X A Y _ _ _ _ _ hpre m rfl tn In
  have hall := steps_trans (steps_trans h1 hn) hf
  have hnl := hpre.n_le
  refine ⟨tf, ?_, ?_, ?_, hka, hkg', hsl, hh, hflt, hrest, fun hk => ⟨fun g hg => ?_, fun w hw => ?_⟩⟩
  · rw [show (10000000 : Nat) = (24 + m * 3 + 4) + (10000000 - (24 + m * 3 + 4) - 1 + 1) by omega,
      runFuel_of_steps hall, runFuel_halted _ _ _ hh hflt]
  · intro g hg
    rw [hmem, adSpec_hit _ _ _ _ _ g hg]
  · intro w hw
    rw [hmem, adSpec_miss _ _ _ _ _ w hw]
  · rw [hmemU hk, cpSpecU_hit _ _ _ _ hg]
  · rw [hmemU hk, cpSpecU_miss _ _ _ _ hw]

set_option maxRecDepth 100000 in
/-- **Contract of `pf_add_sx`.** For every program whose decoded text is timedomain.sx, every
fresh machine state with an idle AU pipeline whose `a0` (Y), `a1` (X), `a2` (A) and `g0` (n)
meet `AdPre`: the routine returns without a fault; word `g` of Y holds `addWord` of word `g` of
X and word `g` of A for every `g < 32 n`; DMEM outside Y is unchanged; `a3`–`a19` and all `g`
registers are kept. -/
theorem add_contract (p : MProg)
    (hp : (p.code, p.labels, p.loopEnd) = (timedomainCode, timedomainLabels, timedomainLoopEnd))
    (s : St) (hs : Fresh s) (hau : AuIdle s) (hpre : AdPre (s.a[1]!) (s.a[2]!) (s.a[0]!) (s.g[0]!).toNat) :
    ∃ t, run p "_pf_add_sx" s = .ok t ∧
      (∀ g, g < 32 * (s.g[0]!).toNat →
        t.memWord ((s.a[0]!).toNat / 2 + g) =
          addWord (s.memWord ((s.a[1]!).toNat / 2 + g)) (s.memWord ((s.a[2]!).toNat / 2 + g))) ∧
      (∀ w, (w < (s.a[0]!).toNat / 2 ∨ (s.a[0]!).toNat / 2 + 32 * (s.g[0]!).toNat ≤ w) →
        t.memWord w = s.memWord w) ∧
      kept [0, 1, 2] 20 t.a = kept [0, 1, 2] 20 s.a ∧ kept [] 12 t.g = kept [] 12 s.g ∧ t.sload = [] := by
  obtain ⟨t, h, h1, h2, h3, h4, h5, -⟩ :=
    add_core p hp s hs hpre (adEntry s) (adEntry_eq s hs hau) (fun file bundles => ad_pro file bundles s)
  exact ⟨t, h, h1, h2, h3, h4, h5⟩

end Vspa.Proofs
