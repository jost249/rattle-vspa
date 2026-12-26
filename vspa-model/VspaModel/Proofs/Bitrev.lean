/-
The contract of `pf_bitrev_sx` (bitrev.sx), assembled from the symbolic run of one outer
iteration (`BitrevIter.lean`), the loop lemma `iterate`, and a symbolic run of the prologue
and of the epilogue (docs/PROOFS.md).

    void pf_bitrev_sx(uint32_t *dst, const uint32_t *src);   // dst[bitrev10(i)] = src[i]
-/
import VspaModel.Proofs.BitrevIter

namespace Vspa.Proofs

open Vspa Vspa.Machine Vspa.Proofs.Programs

/-! ## The specification -/

/-- DMEM after the first `32 n` source words were scattered: `src[g]` at `dst + bitrev10(g)`. -/
def memSpec (A X : Word) (orig : Nat → Word) (n : Nat) : Nat → Word :=
  updChain orig (fun g => A.toNat / 2 + rev10 g) (fun g => orig (X.toNat / 2 + g)) (32 * n)

/-- The preconditions: `dst` aligned to 2048 halfwords (the bit-reversal unit mirrors address
bits [10:1]), `src` line aligned, both in range, the two buffers disjoint. -/
structure Pre (A X : Word) : Prop where
  a_align : A.toNat % 2048 = 0
  a_range : A.toNat + 2048 + 64 < 2 ^ 32
  x_align : X.toNat % 64 = 0
  x_range : X.toNat + 64 * 33 < 2 ^ 32
  disjoint : X.toNat / 2 + 1024 ≤ A.toNat / 2 ∨ A.toNat / 2 + 1024 ≤ X.toNat / 2

/-- The words the routine reads are known: the 1024 source words. -/
def BrKnown (X : Word) (origU : Nat → Bool) : Prop :=
  ∀ g, g < 1024 → origU (X.toNat / 2 + g) = false

/-- The unknown flags after the first `n` source words were scattered: the stored words are
known, every other word as at entry. -/
def brSpecU (A : Word) (origU : Nat → Bool) : Nat → Nat → Bool
  | 0 => origU
  | n + 1 => fun w => if A.toNat / 2 + rev10 n == w then false else brSpecU A origU n w

/-- The registers `bitrev.sx` writes: `a0`–`a2` (no `g` register). -/
def bitrevClobA : List Nat := [0, 1, 2]

/-- The loop invariant at bundle 8 of outer iteration `i` (at bundle 12 for `i = 32`); `ka`
and `kg` are the registers the routine must keep, as at entry. -/
structure Inv (A X : Word) (orig : Nat → Word) (origU : Nat → Bool) (ka kg : List Word) (i : Nat) (t : St) :
    Prop where
  pc       : t.pc = if i < 32 then 8 else 12
  loops    : t.loops = if i < 32 then [⟨7, 11, 32 - i⟩] else []
  halted   : t.halted = false
  jump     : t.jump = none
  fault    : t.fault = none
  inflight : t.inflight = []
  sload    : t.sload = []
  rot      : t.rot = some "r0r1r2"
  a_size   : t.a.size = 20
  a0       : (t.a[0]!).toNat = A.toNat + 2 + 64 * i
  a1       : (t.a[1]!).toNat = X.toNat + 64 * (i + 1)
  a2       : t.a[2]! = BitVec.ofFin 2
  rag_size : t.rag.size = 5
  rag4     : t.rag[4]! = {}
  snaps_size : t.snaps.size = 3
  vra_size : t.vra.size = 256
  vraU_size : t.vraU.size = 512
  br       : ∃ B : Std.HashMap Nat (Nat × Nat), t.br = B.insert 0 (5, brAddr 5 (A.toNat + 64 * i))
  /-- R0 holds source line `i`. -/
  r0       : i < 32 → ∀ j, j < 32 → t.vra[j]! = orig (X.toNat / 2 + 32 * i + j)
  mem      : ∀ w, t.memWord w = memSpec A X orig i w
  ka       : kept bitrevClobA 20 t.a = ka
  kg       : kept [] 12 t.g = kg
  /-- If the source is known, so is R0 while it holds a source line, … -/
  vraU_ok  : i < 32 → BrKnown X origU → KnownA 64 t.vraU
  /-- … and the unknown flags follow `brSpecU`. -/
  memU     : BrKnown X origU → ∀ w, t.memWordU w = brSpecU A origU (32 * i) w

/-! ## Arithmetic facts -/

theorem half_add_half (x : Word) (h : x.toNat % 2 = 0) : (x >>> 1) + (x >>> 1) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem toNat_add_lit (x : Word) (c : Nat) (hc : x.toNat + c < 2 ^ 32) :
    (x + BitVec.ofNat 32 c).toNat = x.toNat + c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 32), Nat.mod_eq_of_lt hc]

/-- The keys of the source region are not keys of the destination region. -/
theorem memSpec_src (A X : Word) (orig : Nat → Word) (n k : Nat) (hn : n ≤ 32) (hk : k < 1024)
    (hd : X.toNat / 2 + 1024 ≤ A.toNat / 2 ∨ A.toNat / 2 + 1024 ≤ X.toNat / 2) :
    memSpec A X orig n (X.toNat / 2 + k) = orig (X.toNat / 2 + k) := by
  unfold memSpec
  apply updChain_miss
  intro j hj
  have := rev10_lt (show j < 1024 by omega)
  omega

/-- A point store of a known word on the flags. -/
theorem mwU_ins_ers (D : Std.HashMap Nat Word) (U : Std.HashSet Nat) (k : Nat) (x : Word) (w : Nat) :
    mwU (D.insert k x) (U.erase k) w = if k == w then false else mwU D U w := by
  unfold mwU
  by_cases h : k = w
  · subst h; simp
  · have hb : (k == w) = false := by simpa using h
    simp [Std.HashMap.contains_insert, Std.HashSet.contains_erase, hb]

/-- The stores of one line on the flags. -/
theorem brSpecU_chain (A : Word) (origU : Nat → Bool) (D : Std.HashMap Nat Word) (U : Std.HashSet Nat)
    (κ : Nat → Nat) (v : Nat → Word) (m n : Nat) (hκ : ∀ j, j < n → κ j = A.toNat / 2 + rev10 (m + j))
    (hU : ∀ w, mwU D U w = brSpecU A origU m w) :
    ∀ w, mwU (insChain D κ v n) (ersChain U κ n) w = brSpecU A origU (m + n) w := by
  induction n with
  | zero => exact hU
  | succ n ih =>
    intro w
    simp only [insChain, ersChain]
    rw [mwU_ins_ers, ih (fun j hj => hκ j (by omega)), hκ n (by omega)]
    rfl

theorem brSpecU_hit (A : Word) (origU : Nat → Bool) (n g : Nat) (hg : g < n) :
    brSpecU A origU n (A.toNat / 2 + rev10 g) = false := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [brSpecU]
    split
    · rfl
    · next h =>
      have hne : g ≠ n := fun e => by subst e; simp at h
      exact ih (by omega)

theorem brSpecU_miss (A : Word) (origU : Nat → Bool) (n w : Nat)
    (h : ∀ j, j < n → A.toNat / 2 + rev10 j ≠ w) : brSpecU A origU n w = origU w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [brSpecU]
    rw [if_neg (by simpa using h n (by omega)), ih (fun j hj => h j (by omega))]

/-- R0 of a literal VRA: the first 32 words. -/
theorem getElem!_of_take (v : Array Word) (l : List Word) (h : v.toList.take 32 = l) (j : Nat) (hj : j < 32)
    (hs : 32 ≤ v.size) : v[j]! = l[j]! := by
  rw [← h]
  have hj' : j < v.size := by omega
  rw [getElem!_pos v j hj']
  have hl : j < (v.toList.take 32).length := by simp; omega
  rw [getElem!_pos (v.toList.take 32) j hl]
  simp

theorem map_range_getElem! (f : Nat → Word) (n j : Nat) (hj : j < n) :
    ((List.range n).map f)[j]! = f j := by
  rw [getElem!_pos _ j (by simp; omega)]
  simp

/-! ## Normal form at the start of an iteration -/

theorem Array.eq_lit5 {α : Type} [Inhabited α] (A : Array α) (h : A.size = 5) :
    A = #[A[0]!, A[1]!, A[2]!, A[3]!, A[4]!] := by
  rcases A with ⟨l⟩
  simp only [List.size_toArray] at h
  match l, h with
  | [x0, x1, x2, x3, x4], _ => rfl

theorem iterSt_eq (t : St) (B : Std.HashMap Nat (Nat × Nat)) (lat left : Nat)
    (hpc : t.pc = 8) (hh : t.halted = false) (hj : t.jump = none) (hf : t.fault = none)
    (hl : t.loops = [⟨7, 11, left⟩]) (hi : t.inflight = []) (hs : t.sload = []) (hr : t.rot = some "r0r1r2")
    (ha : t.a.size = 20) (ha0 : (t.a[0]!).toNat % 2 = 0) (ha2 : t.a[2]! = BitVec.ofFin 2)
    (hb : t.br = B.insert 0 (5, lat)) (hlat : lat % 2 = 0)
    (hg : t.rag.size = 5) (hg4 : t.rag[4]! = {}) (hn : t.snaps.size = 3)
    (hv : t.vra.size = 256) (hu : t.vraU.size = 512) :
    t = iterSt t (t.a[0]! >>> 1) (t.a[1]!) B (lat / 2) left := by
  have hA := Array.eq_lit20 t.a ha
  have hR := Array.eq_lit5 t.rag hg
  have hN := Array.eq_lit3 t.snaps hn
  have h2 : 2 * (lat / 2) = lat := by omega
  have hP := half_add_half _ ha0
  rcases t with ⟨a, g, creg, vra, vraU, rag, sprec, auPrec, vPrec, mode, snaps, ops, inflight, sload,
    dataReg, dmem, dmemU, loops, br, rot, loopCnt, pc0, k, jump, halted, notes, fault, nco⟩
  simp only at hpc hh hj hf hl hi hs hr hb hA hR hN ha2 hg4 hv hu hP ⊢
  subst hpc hh hj hf hl hi hs hr hb
  simp only [iterSt, h2, hP, lit_eq _ _ hv, lit_eq _ _ hu]
  rw [← ha2, ← hg4, ← hA, ← hR, ← hN]

/-! ## One iteration on the invariant -/

theorem prog_eq (p : MProg)
    (hp : (p.code, p.labels, p.loopEnd) = (bitrevCode, bitrevLabels, bitrevLoopEnd)) :
    p = bitrevProg p.file p.bundles := by
  obtain ⟨file, bundles, code, labels, loopEnd⟩ := p
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl, rfl⟩ := hp
  rfl

theorem iter_step (file : String) (bundles : Array Bundle) (A X : Word) (orig : Nat → Word)
    (origU : Nat → Bool) (ka kg : List Word) (hpre : Pre A X) (i : Nat) (hi : i < 32) (t : St)
    (hI : Inv A X orig origU ka kg i t) :
    OkWith (Inv A X orig origU ka kg (i + 1)) (steps (bitrevProg file bundles) (if i < 31 then 36 else 35) t) := by
  obtain ⟨B, hB⟩ := hI.br
  have hA := hpre.a_align
  have hAr := hpre.a_range
  have hXa := hpre.x_align
  have hXr := hpre.x_range
  -- the latch of store 0 and its parity
  have hlat : brAddr 5 (A.toNat + 64 * i) = A.toNat + 2 * rev10 (32 * i) := by
    rw [show A.toNat + 64 * i = A.toNat + 2 * (32 * i) by omega]
    exact brAddr_key _ _ hA (by omega)
  have hlat2 : brAddr 5 (A.toNat + 64 * i) % 2 = 0 := by rw [hlat]; omega
  have ha0 : (t.a[0]!).toNat % 2 = 0 := by rw [hI.a0]; omega
  have hlt : i < 32 := hi
  have hloops : t.loops = [⟨7, 11, 32 - i⟩] := by rw [hI.loops, if_pos hlt]
  have hpc : t.pc = 8 := by rw [hI.pc, if_pos hlt]
  have ht := iterSt_eq t B _ (32 - i) hpc hI.halted hI.jump hI.fault hloops hI.inflight hI.sload hI.rot
    hI.a_size ha0 hI.a2 hB hlat2 hI.rag_size hI.rag4 hI.snaps_size hI.vra_size hI.vraU_size
  have hcnt : (if i < 31 then 36 else 35) = (if 1 < 32 - i then 36 else 35) := by
    by_cases h : i < 31
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  rw [hcnt, ht]
  obtain ⟨t', hrun, post⟩ := iter_run file bundles t (t.a[0]! >>> 1) (t.a[1]!) B
    (brAddr 5 (A.toNat + 64 * i) / 2) (32 - i) (by omega)
  refine ⟨t', hrun, ?_⟩
  -- the pointers
  have hP : (t.a[0]! >>> 1) + (t.a[0]! >>> 1) = t.a[0]! := half_add_half _ ha0
  rw [hP] at post
  have h2 : 2 * (brAddr 5 (A.toNat + 64 * i) / 2) = brAddr 5 (A.toNat + 64 * i) := by omega
  rw [h2] at post
  have hcond : (1 < 32 - i) = (i + 1 < 32) := by apply propext; omega
  have ha0' : (t.a[0]! + BitVec.ofNat 32 64).toNat = A.toNat + 2 + 64 * (i + 1) := by
    rw [toNat_add_lit _ _ (by rw [hI.a0]; omega), hI.a0]; omega
  have ha1' : (t.a[1]! + BitVec.ofNat 32 64).toNat = X.toNat + 64 * (i + 1 + 1) := by
    rw [toNat_add_lit _ _ (by rw [hI.a1]; omega), hI.a1]; omega
  -- the store keys of this iteration
  have hkey : ∀ j, j < 32 → runKey (t.a[0]!) (brAddr 5 (A.toNat + 64 * i)) j = A.toNat / 2 + rev10 (32 * i + j) := by
    intro j hj
    match j, hj with
    | 0, _ => simp only [runKey, hlat, Nat.add_zero]; omega
    | 1, _ =>
      simp only [runKey]
      have e : (t.a[0]!).toNat = A.toNat + 2 * (32 * i + 1) := by rw [hI.a0]; omega
      rw [e, brAddr_key _ _ hA (by omega)]; omega
    | j + 2, hj =>
      simp only [runKey]
      have e : (t.a[0]! + BitVec.ofNat 32 (2 * (j + 1))).toNat = A.toNat + 2 * (32 * i + (j + 2)) := by
        rw [toNat_add_lit _ _ (by rw [hI.a0]; omega), hI.a0]; omega
      rw [e, brAddr_key _ _ hA (by omega)]; omega
  refine
    { pc := by rw [post.pc]; simp only [hcond]
      loops := by
        rw [post.loops]; simp only [hcond]
        split
        · rw [show 32 - i - 1 = 32 - (i + 1) by omega]
        · rfl
      halted := post.halted, jump := post.jump, fault := post.fault, inflight := post.inflight,
      sload := post.sload, rot := post.rot, a_size := post.a_size,
      a0 := by rw [post.a0, ha0'],
      a1 := by rw [post.a1, ha1'],
      a2 := post.a2, rag_size := post.rag_size, rag4 := post.rag4, snaps_size := post.snaps_size,
      vra_size := post.vra_size, vraU_size := post.vraU_size,
      br := by
        obtain ⟨B', hB'⟩ := post.br
        refine ⟨B', ?_⟩
        rw [hB', toNat_add_lit _ _ (by rw [hI.a0]; omega), hI.a0]
        congr 3; omega
      r0 := by
        intro hi1 j hj
        have hq : (t.a[1]!).toNat / 64 * 32 + j = X.toNat / 2 + 32 * (i + 1) + j := by rw [hI.a1]; omega
        rw [getElem!_of_take _ _ (post.r0 (by omega)) j hj (by rw [post.vra_size]; omega),
          map_range_getElem! _ _ _ hj, hq]
        show t.memWord _ = _
        rw [hI.mem, Nat.add_assoc, memSpec_src A X orig i _ (by omega) (by omega) hpre.disjoint]
      mem := by
        intro w
        show t'.dmem.getD w 0#32 = _
        rw [post.dmem, getD_insChain]
        rw [updChain_ext (fun w => t.dmem.getD w 0#32) (memSpec A X orig i) _ _ _ hI.mem]
        rw [updChain_congr _ _ (fun j => A.toNat / 2 + rev10 (32 * i + j))
          _ (fun j => orig (X.toNat / 2 + (32 * i + j))) 32 (fun j hj => ⟨hkey j hj, by
            rw [hI.r0 hlt j hj, Nat.add_assoc]⟩)]
        unfold memSpec
        rw [show 32 * (i + 1) = 32 * i + 32 by omega, updChain_add]
      ka := by rw [← hI.ka]; exact post.kept_a
      kg := by rw [← hI.kg, post.g_eq]
      vraU_ok := fun hi1 hk => UOkN.known (post.vraU_ok (by omega) (by
        intro j hj
        show t.memWordU ((t.a[1]!).toNat / 64 * 32 + j) = false
        have hd := hpre.disjoint
        have hq : (t.a[1]!).toNat / 64 * 32 + j = X.toNat / 2 + (32 * (i + 1) + j) := by rw [hI.a1]; omega
        rw [hq, hI.memU hk, brSpecU_miss _ _ _ _ (fun j' hj' => by
          have := rev10_lt (show j' < 1024 by omega); omega)]
        exact hk _ (by omega)))
      memU := fun hk w => by
        show mwU t'.dmem t'.dmemU w = _
        rw [post.dmem, post.dmemU (hI.vraU_ok hlt hk), show 32 * (i + 1) = 32 * i + 32 by omega]
        exact brSpecU_chain A origU t.dmem t.dmemU _ _ (32 * i) 32 hkey (fun w => hI.memU hk w) w }

/-! ## Prologue and epilogue -/

/-- The entry state with a literal VRA. -/
def proSt (s : St) : St := { freshSt s 0 with vra := lit s.vra 256, vraU := lit s.vraU 512 }

theorem proSt_eq (s : St) (hs : Fresh s) : { s with pc := 0 } = proSt s := by
  rw [hs.eq 0]
  simp only [proSt, freshSt, lit_eq _ _ hs.vra_size, lit_eq _ _ hs.vraU_size]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- The flags of the prologue: a known first source line leaves R0 known. The state is split
first, so the run's flag atoms are variables that `mk_flags` can rewrite; the line address is
stated with the `Inhabited` instance the run reads `a1` with. -/
theorem prologue_flags (file : String) (bundles : Array Bundle) (s : St) :
    OkWith (fun t => MemOk s.dmem s.dmemU (@Array.get!Internal (BitVec 32) ⟨BitVec.ofNatLT 0 (by decide)⟩ s.a 1).toNat →
      UOkN 64 t.vraU)
      (steps (bitrevProg file bundles) 8 (proSt s)) := by
  have h : steps (bitrevProg file bundles) 8 (proSt s) = steps (bitrevProg file bundles) 8 (proSt s) := rfl
  rcases s with ⟨a, g, creg, vra, vraU, rag, sprec, auPrec, vPrec, mode, snaps, ops, inflight, sload,
    dataReg, dmem, dmemU, loops, br, rot, loopCnt, pc0, k, jump, halted, notes, fault, nco⟩
  conv at h => rhs; cbv
  refine ⟨_, h, ?_⟩
  clear h
  intro hM
  dsimp only
  -- `simp` does not match the address term (its `Inhabited` instance carries a different
  -- proof); `generalize` abstracts it up to defeq
  generalize (@Array.get!Internal (BitVec 32) ⟨BitVec.ofNatLT 0 (by decide)⟩ a 1).toNat = x at hM ⊢
  revert hM
  mk_flags

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- Bundles 0–7: `set.br`, the first source line into R0, the outer loop entered. -/
theorem prologue (file : String) (bundles : Array Bundle) (s : St) (hpre : Pre (s.a[0]!) (s.a[1]!)) :
    OkWith (Inv (s.a[0]!) (s.a[1]!) s.memWord s.memWordU (kept bitrevClobA 20 s.a) (kept [] 12 s.g) 0)
      (steps (bitrevProg file bundles) 8 (proSt s)) := by
  have h : steps (bitrevProg file bundles) 8 (proSt s) = steps (bitrevProg file bundles) 8 (proSt s) := rfl
  conv at h => rhs; cbv
  refine ⟨_, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · show (s.a[0]! + BitVec.ofNat 32 2).toNat = _
    rw [toNat_add_lit _ _ (by have := hpre.a_range; omega)]
  · show (s.a[1]! + BitVec.ofNat 32 64).toNat = _
    rw [toNat_add_lit _ _ (by have := hpre.x_range; omega)]
  · intro _ j hj
    refine (getElem!_of_take _
      ((List.range 32).map (fun j => s.dmem.getD ((s.a.get!Internal 1).toNat / 64 * 32 + j) 0#32)) rfl j hj
      (Nat.le_trans (by decide : 32 ≤ 256) (Nat.le_of_eq rfl))).trans ?_
    rw [map_range_getElem! _ _ _ hj]
    have e : s.a.get!Internal 1 = s.a[1]! := Array.get!Internal_eq_getElem! _ _
    have hx := hpre.x_align
    have e2 : (s.a[1]!).toNat / 64 * 32 + j = (s.a[1]!).toNat / 2 + 32 * 0 + j := by omega
    rw [e, e2]
    rfl
  · intro w; rfl
  · intro _ hk
    obtain ⟨t1, h1, hF⟩ := prologue_flags file bundles s
    rw [h] at h1
    cases h1
    apply UOkN.known
    apply hF
    intro j hj
    show s.memWordU ((s.a[1]!).toNat / 64 * 32 + j) = false
    have hx := hpre.x_align
    rw [show (s.a[1]!).toNat / 64 * 32 + j = (s.a[1]!).toNat / 2 + j by omega]
    exact hk j (by omega)
  · intro _ w; rfl

/-- The state at bundle 12 in normal form. -/
def epiSt (t : St) : St :=
  { t with pc := 12, halted := false, jump := none, loops := [], inflight := [], sload := [],
           fault := none, snaps := #[t.snaps[0]!, t.snaps[1]!, t.snaps[2]!] }

theorem epiSt_eq (A X : Word) (orig : Nat → Word) (origU : Nat → Bool) (ka kg : List Word) (t : St)
    (hI : Inv A X orig origU ka kg 32 t) : t = epiSt t := by
  have hN := Array.eq_lit3 t.snaps hI.snaps_size
  have hpc := hI.pc; have hl := hI.loops
  simp only [show ¬ (32 < 32) by decide, if_false] at hpc hl
  have hh := hI.halted; have hj := hI.jump; have hi := hI.inflight; have hs := hI.sload; have hf := hI.fault
  rcases t with ⟨a, g, creg, vra, vraU, rag, sprec, auPrec, vPrec, mode, snaps, ops, inflight, sload,
    dataReg, dmem, dmemU, loops, br, rot, loopCnt, pc0, k, jump, halted, notes, fault, nco⟩
  simp only at hpc hh hj hf hl hi hs hN ⊢
  subst hpc hh hj hf hl hi hs
  simp only [epiSt]
  rw [← hN]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
/-- Bundles 12–16: `nop; nop; rts; fnop; fnop`; the routine returns, DMEM untouched. -/
theorem epilogue (file : String) (bundles : Array Bundle) (t : St) :
    OkWith (fun t' => t'.halted = true ∧ t'.fault = none ∧ t'.dmem = t.dmem ∧ t'.a = t.a ∧ t'.g = t.g ∧
      t'.sload = [] ∧ t'.dmemU = t.dmemU)
      (steps (bitrevProg file bundles) 5 (epiSt t)) := by
  have h : steps (bitrevProg file bundles) 5 (epiSt t) = steps (bitrevProg file bundles) 5 (epiSt t) := rfl
  conv at h => rhs; cbv
  exact ⟨_, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The contract -/

/-- `memSpec` after all 32 lines: every destination word holds its source word. -/
theorem memSpec_hit (A X : Word) (orig : Nat → Word) (g : Nat) (hg : g < 1024) :
    memSpec A X orig 32 (A.toNat / 2 + rev10 g) = orig (X.toNat / 2 + g) := by
  unfold memSpec
  apply updChain_hit _ _ _ _ _ g (by omega) rfl
  intro j hj hne e
  exact hne (rev10_inj (by omega) hg (by omega))

/-- … and every other word keeps its value. -/
theorem memSpec_miss (A X : Word) (orig : Nat → Word) (w : Nat)
    (hw : w < A.toNat / 2 ∨ A.toNat / 2 + 1024 ≤ w) : memSpec A X orig 32 w = orig w := by
  unfold memSpec
  apply updChain_miss
  intro j hj
  have := rev10_lt (show j < 1024 by omega)
  omega

/-- **Contract of `pf_bitrev_sx`.** For every program whose decoded text is bitrev.sx, every
fresh machine state whose `a0` (dst) and `a1` (src) meet `Pre`: the routine returns without a
fault, word `bitrev10(g)` of dst holds word `g` of src for every g < 1024, and DMEM outside dst
is unchanged; if the source words are known (`BrKnown`), so are the dst words, and every other
word keeps its flag. (A statement about the model: see the rule-7 caveat in the module header.) -/
theorem bitrev_contract (p : MProg)
    (hp : (p.code, p.labels, p.loopEnd) = (bitrevCode, bitrevLabels, bitrevLoopEnd))
    (s : St) (hs : Fresh s) (hpre : Pre (s.a[0]!) (s.a[1]!)) :
    ∃ t, run p "_pf_bitrev_sx" s = .ok t ∧
      (∀ g, g < 1024 → t.memWord ((s.a[0]!).toNat / 2 + rev10 g) = s.memWord ((s.a[1]!).toNat / 2 + g)) ∧
      (∀ w, (w < (s.a[0]!).toNat / 2 ∨ (s.a[0]!).toNat / 2 + 1024 ≤ w) → t.memWord w = s.memWord w) ∧
      kept bitrevClobA 20 t.a = kept bitrevClobA 20 s.a ∧ kept [] 12 t.g = kept [] 12 s.g ∧
      t.sload = [] ∧
      (BrKnown (s.a[1]!) s.memWordU →
        (∀ g, g < 1024 → t.memWordU ((s.a[0]!).toNat / 2 + rev10 g) = false) ∧
        (∀ w, (w < (s.a[0]!).toNat / 2 ∨ (s.a[0]!).toNat / 2 + 1024 ≤ w) → t.memWordU w = s.memWordU w)) := by
  rw [prog_eq p hp]
  generalize p.file = file
  generalize p.bundles = bundles
  rw [run_eq _ _ _ 0 rfl, proSt_eq s hs]
  -- prologue
  obtain ⟨t0, h0, I0⟩ := prologue file bundles s hpre
  -- 31 iterations of 36 bundles
  obtain ⟨t31, h31, I31⟩ := iterate (p := bitrevProg file bundles) (I := Inv (s.a[0]!) (s.a[1]!) s.memWord s.memWordU (kept bitrevClobA 20 s.a) (kept [] 12 s.g))
    (L := 36) (N := 31) (fun i hi t hI => by
      have := iter_step file bundles _ _ _ _ _ _ hpre i (by omega) t hI
      rwa [if_pos hi] at this) 31 (Nat.le_refl _) t0 I0
  -- the last iteration, 35 bundles
  obtain ⟨t32, h32, I32⟩ := iter_step file bundles _ _ _ _ _ _ hpre 31 (by omega) t31 I31
  rw [if_neg (by decide)] at h32
  -- epilogue
  obtain ⟨t', h', hh, hf, hd, hea, heg, hsl, hdu⟩ := epilogue file bundles t32
  rw [← epiSt_eq _ _ _ _ _ _ t32 I32] at h'
  have hall := steps_trans (steps_trans (steps_trans h0 h31) h32) h'
  refine ⟨t', ?_, ?_, ?_, ?_, ?_, hsl, ?_⟩
  · rw [show (10000000 : Nat) = (8 + 31 * 36 + 35 + 5) + (10000000 - 1164 - 1 + 1) by rfl,
      runFuel_of_steps hall, runFuel_halted _ _ _ hh hf]
  · intro g hg
    show t'.dmem.getD _ 0#32 = _
    rw [hd]
    exact (I32.mem _).trans (memSpec_hit _ _ _ g hg)
  · intro w hw
    show t'.dmem.getD _ 0#32 = _
    rw [hd]
    exact (I32.mem _).trans (memSpec_miss _ _ _ w hw)
  · rw [hea]; exact I32.ka
  · rw [heg]; exact I32.kg
  · intro hk
    have hU := I32.memU hk
    have e : ∀ x, t'.memWordU x = t32.memWordU x := by intro x; unfold St.memWordU; rw [hd, hdu]
    refine ⟨fun g hg => ?_, fun w hw => ?_⟩
    · rw [e, hU]; exact brSpecU_hit _ _ _ _ (by omega)
    · rw [e, hU, brSpecU_miss _ _ _ _ (fun j hj => by have := rev10_lt (show j < 1024 by omega); omega)]

/-- The same for the program `load` makes of bitrev.sx (this step trusts `native_decide`, via
`bitrev_load`). -/
theorem bitrev_contract_loaded (p : MProg)
    (hl : load "bitrev.sx" bitrevSrc (Vspa.Sx.predefined 16) = .ok p)
    (s : St) (hs : Fresh s) (hpre : Pre (s.a[0]!) (s.a[1]!)) :
    ∃ t, run p "_pf_bitrev_sx" s = .ok t ∧
      (∀ g, g < 1024 → t.memWord ((s.a[0]!).toNat / 2 + rev10 g) = s.memWord ((s.a[1]!).toNat / 2 + g)) ∧
      (∀ w, (w < (s.a[0]!).toNat / 2 ∨ (s.a[0]!).toNat / 2 + 1024 ≤ w) → t.memWord w = s.memWord w) ∧
      kept bitrevClobA 20 t.a = kept bitrevClobA 20 s.a ∧ kept [] 12 t.g = kept [] 12 s.g ∧
      t.sload = [] ∧
      (BrKnown (s.a[1]!) s.memWordU →
        (∀ g, g < 1024 → t.memWordU ((s.a[0]!).toNat / 2 + rev10 g) = false) ∧
        (∀ w, (w < (s.a[0]!).toNat / 2 ∨ (s.a[0]!).toNat / 2 + 1024 ≤ w) → t.memWordU w = s.memWordU w)) := by
  have h := bitrev_load
  rw [hl] at h
  simp only [Except.toOption, Option.map_some, Option.some.injEq] at h
  exact bitrev_contract p h s hs hpre

end Vspa.Proofs
