/-
Store loops for the translation proof (docs/TRANSLATION.md): a MIR loop that stores to an
array, run by `execG`, as `storeLoop`, and the memory read back.
-/
import VspaModel.Backend.TranslationStmts
import VspaModel.Backend.TranslationLiterals

namespace Vspa.Backend.Mir

open Vspa.Backend

/-! ## Store loops

The front end's loops that fill an array with one word, or copy one array to another, have the
shapes `fillBody` and `copyBody` (the zeroing of `[0u32; n]` and the moves of arrays on the
stack). Their memory after `r` rounds from round `k` is `storeLoop`. -/

/-- The memory after rounds `k … k+r-1` of a loop that stores `val j m` at half `addr j`. -/
def storeLoop (addr : Nat → Nat) (val : Nat → (Nat → Half) → Word) :
    (Nat → Half) → Nat → Nat → (Nat → Half)
  | m, _, 0 => m
  | m, k, r + 1 => storeLoop addr val (writeWord m (addr k) (val k m)) (k + 1) r

theorem ofNat_ult (k n : Nat) (hk : k < 2 ^ 32) (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 k).ult (BitVec.ofNat 32 n) = decide (k < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hn]

theorem fill_round {G : Nat → Bool} {P : Program} {top : Nat} {i c t a base v : Nat} {N : Word}
    (hic : i ≠ c) (hit : i ≠ t) (hia : i ≠ a) (hib : i ≠ base) (hiv : i ≠ v)
    (hcb : c ≠ base) (hcv : c ≠ v) (htb : t ≠ base) (htv : t ≠ v) (hab : a ≠ base) (hav : a ≠ v)
    (hta : t ≠ a)
    (e : Nat → Word) (m : Nat → Half) (k : Nat) (hk : k < N.toNat) (he : e i = BitVec.ofNat 32 k)
    (hG : storeOk G .bits32 (e base + BitVec.ofNat 32 k <<< 2) = true) :
    ∃ e', execG G P 7 top (fillBody i c t a base v N) e m =
      some (.done, e', writeWord m (elemH (e base) k) (e v)) ∧
      e' i = BitVec.ofNat 32 (k + 1) ∧ e' base = e base ∧ e' v = e v ∧
      ∀ j, j ≠ i → j ≠ c → j ≠ t → j ≠ a → e' j = e j := by
  have hN := N.isLt
  have hlt : (BitVec.ofNat 32 k).ult N = true := by
    have := ofNat_ult k N.toNat (by omega) hN
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    rw [this]; simp [hk]
  have h : execG G P 7 top (fillBody i c t a base v N) e m =
      execG G P 7 top (fillBody i c t a base v N) e m := rfl
  conv at h => rhs; simp [execG, fillBody, Rvalue.evalG, Rvalue.eval, Operand.val, setL, apply, bit,
    canApplyB, he, hlt, hic, hit, hia, hib, hiv, hcb, hcv, htb, htv, hab, hav, hta, Ne.symm hic,
    Ne.symm hit, Ne.symm hia, Ne.symm hib, Ne.symm hiv, Ne.symm hcb, Ne.symm hcv, Ne.symm htb,
    Ne.symm htv, Ne.symm hab, Ne.symm hav, Ne.symm hta, hG, storeEffect, -BitVec.toNat_add,
    -BitVec.toNat_shiftLeft]
  refine ⟨_, h, ?_, ?_, ?_, ?_⟩
  · simp [setL, he, BitVec.ofNat_add]
  · simp [setL, hib, hcb, htb, hab, Ne.symm hib, Ne.symm hcb, Ne.symm htb, Ne.symm hab]
  · simp [setL, hiv, hcv, htv, hav, Ne.symm hiv, Ne.symm hcv, Ne.symm htv, Ne.symm hav]
  · intro j h1 h2 h3 h4; simp [setL, h1, h2, h3, h4]

theorem fill_end {G : Nat → Bool} {P : Program} {top : Nat} {i c t a base v : Nat} {N : Word}
    (hic : i ≠ c) (e : Nat → Word) (m : Nat → Half) (he : e i = N) :
    ∃ e', execG G P 7 top (fillBody i c t a base v N) e m = some (.exit 1, e', m) ∧
      e' i = N ∧ ∀ j, j ≠ c → e' j = e j := by
  have hlt : N.ult N = false := by simp [BitVec.ult]
  have h : execG G P 7 top (fillBody i c t a base v N) e m =
      execG G P 7 top (fillBody i c t a base v N) e m := rfl
  conv at h => rhs; simp [execG, fillBody, Rvalue.evalG, Rvalue.eval, Operand.val, setL, apply, bit,
    canApplyB, he, hlt]
  refine ⟨_, h, by simp [setL, hic, he], fun j hj => by simp [setL, hj]⟩

/-- The fill loop from round `k` to its end. -/
theorem fill_loop {G : Nat → Bool} {P : Program} {top : Nat} {i c t a base v : Nat} {N : Word}
    (hic : i ≠ c) (hit : i ≠ t) (hia : i ≠ a) (hib : i ≠ base) (hiv : i ≠ v)
    (hcb : c ≠ base) (hcv : c ≠ v) (htb : t ≠ base) (htv : t ≠ v) (hab : a ≠ base) (hav : a ≠ v)
    (hta : t ≠ a) :
    ∀ r k (e : Nat → Word) (m : Nat → Half), k + r = N.toNat → e i = BitVec.ofNat 32 k →
      (∀ j, k ≤ j → j < N.toNat → storeOk G .bits32 (e base + BitVec.ofNat 32 j <<< 2) = true) →
      ∃ e', execG G P (r + 8) top [.loop (fillBody i c t a base v N)] e m =
        some (.exit 0, e', storeLoop (elemH (e base)) (fun _ _ => e v) m k r) ∧
        ∀ j, j ≠ i → j ≠ c → j ≠ t → j ≠ a → e' j = e j := by
  intro r
  induction r with
  | zero =>
    intro k e m hkr he _
    have hN : e i = N := by rw [he]; apply BitVec.eq_of_toNat_eq; simp; omega
    obtain ⟨e', hb, _, hrest⟩ := fill_end (G := G) (P := P) (top := top) (t := t) (a := a)
      (base := base) (v := v) hic e m hN
    refine ⟨e', ?_, fun j h1 h2 _ _ => hrest j h2⟩
    have hb' := execG_add 0 _ _ _ _ _ _ hb
    rw [show (0 + 8 : Nat) = 7 + 1 from rfl, execG_loop_exit1 hb']
    rfl
  | succ r ih =>
    intro k e m hkr he hG
    obtain ⟨e1, hb, h1i, h1b, h1v, h1r⟩ := fill_round hic hit hia hib hiv hcb hcv htb htv hab hav hta
      (P := P) (top := top) (N := N) e m k (by omega) he (hG k (Nat.le_refl _) (by omega))
    obtain ⟨e', hl, hr⟩ := ih (k + 1) e1 _ (by omega) h1i
      (fun j h1 h2 => by rw [h1b]; exact hG j (by omega) h2)
    refine ⟨e', ?_, fun j h1 h2 h3 h4 => (hr j h1 h2 h3 h4).trans (h1r j h1 h2 h3 h4)⟩
    have hb' := execG_add (r + 1) _ _ _ _ _ _ hb
    rw [show 7 + (r + 1) = r + 8 from by omega] at hb'
    rw [show r + 1 + 8 = (r + 8) + 1 from by omega, execG_loop_done hb', hl, h1b, h1v]
    rfl

theorem copy_round {G : Nat → Bool} {P : Program} {top : Nat} {i c t a x src dst : Nat} {N : Word}
    (hd : [i, c, t, a, x, src, dst].Nodup)
    (e : Nat → Word) (m : Nat → Half) (k : Nat) (hk : k < N.toNat) (he : e i = BitVec.ofNat 32 k)
    (hL : wordOk G ((e src + BitVec.ofNat 32 k <<< 2).toNat / 2) = true)
    (hG : storeOk G .bits32 (e dst + BitVec.ofNat 32 k <<< 2) = true) :
    ∃ e', execG G P 9 top (copyBody i c t a x src dst N) e m =
      some (.done, e', writeWord m (elemH (e dst) k) (readWord m (elemH (e src) k))) ∧
      e' i = BitVec.ofNat 32 (k + 1) ∧
      ∀ j, j ≠ i → j ≠ c → j ≠ t → j ≠ a → j ≠ x → e' j = e j := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
    List.nodup_nil, and_true, not_false_eq_true] at hd
  obtain ⟨⟨hic, hit, hia, hix, his, hid⟩, ⟨hct, hca, hcx, hcs, hcd⟩, ⟨hta, htx, hts, htd⟩,
    ⟨hax, has, had⟩, ⟨hxs, hxd⟩, hsd⟩ := hd
  have hN := N.isLt
  have hlt : (BitVec.ofNat 32 k).ult N = true := by
    have := ofNat_ult k N.toNat (by omega) hN
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    rw [this]; simp [hk]
  have h : execG G P 9 top (copyBody i c t a x src dst N) e m =
      execG G P 9 top (copyBody i c t a x src dst N) e m := rfl
  conv at h => rhs; simp [execG, copyBody, Rvalue.evalG, Rvalue.eval, Operand.val, setL, apply, bit,
    canApplyB, he, hlt, hic, hit, hia, hix, his, hid, hct, hca, hcx, hcs, hcd, hta, htx, hts, htd,
    hax, has, had, hxs, hxd, hsd, Ne.symm hic, Ne.symm hit, Ne.symm hia, Ne.symm hix, Ne.symm his,
    Ne.symm hid, Ne.symm hct, Ne.symm hca, Ne.symm hcx, Ne.symm hcs, Ne.symm hcd, Ne.symm hta,
    Ne.symm htx, Ne.symm hts, Ne.symm htd, Ne.symm hax, Ne.symm has, Ne.symm had, Ne.symm hxs,
    Ne.symm hxd, Ne.symm hsd, hL, hG, storeEffect, loadValue, -BitVec.toNat_add,
    -BitVec.toNat_shiftLeft]
  refine ⟨_, h, ?_, ?_⟩
  · simp [setL, he, BitVec.ofNat_add]
  · intro j h1 h2 h3 h4 h5; simp [setL, h1, h2, h3, h4, h5]

theorem copy_end {G : Nat → Bool} {P : Program} {top : Nat} {i c t a x src dst : Nat} {N : Word}
    (hic : i ≠ c) (e : Nat → Word) (m : Nat → Half) (he : e i = N) :
    ∃ e', execG G P 9 top (copyBody i c t a x src dst N) e m = some (.exit 1, e', m) ∧
      ∀ j, j ≠ c → e' j = e j := by
  have hlt : N.ult N = false := by simp [BitVec.ult]
  have h : execG G P 9 top (copyBody i c t a x src dst N) e m =
      execG G P 9 top (copyBody i c t a x src dst N) e m := rfl
  conv at h => rhs; simp [execG, copyBody, Rvalue.evalG, Rvalue.eval, Operand.val, setL, apply, bit,
    canApplyB, he, hlt]
  exact ⟨_, h, fun j hj => by simp [setL, hj]⟩

/-- The copy loop from round `k` to its end. -/
theorem copy_loop {G : Nat → Bool} {P : Program} {top : Nat} {i c t a x src dst : Nat} {N : Word}
    (hd : [i, c, t, a, x, src, dst].Nodup) :
    ∀ r k (e : Nat → Word) (m : Nat → Half), k + r = N.toNat → e i = BitVec.ofNat 32 k →
      (∀ j, k ≤ j → j < N.toNat →
        wordOk G ((e src + BitVec.ofNat 32 j <<< 2).toNat / 2) = true ∧
        storeOk G .bits32 (e dst + BitVec.ofNat 32 j <<< 2) = true) →
      ∃ e', execG G P (r + 10) top [.loop (copyBody i c t a x src dst N)] e m =
        some (.exit 0, e', storeLoop (elemH (e dst)) (fun j mm => readWord mm (elemH (e src) j))
          m k r) ∧
        ∀ j, j ≠ i → j ≠ c → j ≠ t → j ≠ a → j ≠ x → e' j = e j := by
  have hic : i ≠ c := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hd; exact hd.1.1
  have hsrc : src ≠ i ∧ src ≠ c ∧ src ≠ t ∧ src ≠ a ∧ src ≠ x ∧
      dst ≠ i ∧ dst ≠ c ∧ dst ≠ t ∧ dst ≠ a ∧ dst ≠ x := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
      List.nodup_nil, and_true, not_false_eq_true] at hd
    obtain ⟨⟨_, _, _, _, his, hid⟩, ⟨_, _, _, hcs, hcd⟩, ⟨_, _, hts, htd⟩, ⟨_, has, had⟩,
      ⟨hxs, hxd⟩, _⟩ := hd
    exact ⟨Ne.symm his, Ne.symm hcs, Ne.symm hts, Ne.symm has, Ne.symm hxs, Ne.symm hid,
      Ne.symm hcd, Ne.symm htd, Ne.symm had, Ne.symm hxd⟩
  intro r
  induction r with
  | zero =>
    intro k e m hkr he _
    have hN : e i = N := by rw [he]; apply BitVec.eq_of_toNat_eq; simp; omega
    obtain ⟨e', hb, hrest⟩ := copy_end (G := G) (P := P) (top := top) (t := t) (a := a) (x := x)
      (src := src) (dst := dst) hic e m hN
    refine ⟨e', ?_, fun j _ h2 _ _ _ => hrest j h2⟩
    have hb' := execG_add 0 _ _ _ _ _ _ hb
    rw [show (0 + 10 : Nat) = 9 + 1 from rfl, execG_loop_exit1 hb']
    rfl
  | succ r ih =>
    intro k e m hkr he hG
    obtain ⟨hL, hS⟩ := hG k (Nat.le_refl _) (by omega)
    obtain ⟨e1, hb, h1i, h1r⟩ := copy_round hd (P := P) (top := top) (N := N) e m k (by omega) he hL hS
    obtain ⟨hs1, hs2, hs3, hs4, hs5, hd1, hd2, hd3, hd4, hd5⟩ := hsrc
    have h1s : e1 src = e src := h1r src hs1 hs2 hs3 hs4 hs5
    have h1d : e1 dst = e dst := h1r dst hd1 hd2 hd3 hd4 hd5
    obtain ⟨e', hl, hr⟩ := ih (k + 1) e1 _ (by omega) h1i
      (fun j h1 h2 => by rw [h1s, h1d]; exact hG j (by omega) h2)
    refine ⟨e', ?_, fun j h1 h2 h3 h4 h5 => (hr j h1 h2 h3 h4 h5).trans (h1r j h1 h2 h3 h4 h5)⟩
    have hb' := execG_add (r + 1) _ _ _ _ _ _ hb
    rw [show 9 + (r + 1) = r + 10 from by omega] at hb'
    rw [show r + 1 + 10 = (r + 10) + 1 from by omega, execG_loop_done hb', hl, h1s, h1d]
    rfl

/-! ## Reading after a store loop -/

/-- A half outside the words a store loop writes keeps its value. -/
theorem storeLoop_other (addr : Nat → Nat) (val : Nat → (Nat → Half) → Word) (h : Nat) :
    ∀ r k (m : Nat → Half), (∀ j, k ≤ j → j < k + r → h - h % 2 ≠ addr j - addr j % 2) →
      storeLoop addr val m k r h = m h := by
  intro r
  induction r with
  | zero => intro k m _; rfl
  | succ r ih =>
    intro k m hh
    simp only [storeLoop]
    rw [ih (k + 1) _ (fun j h1 h2 => hh j (by omega) (by omega))]
    exact writeWord_other _ _ _ _ (hh k (Nat.le_refl _) (by omega))

/-- Word `j` of an array a store loop wrote (at even half `A`): what round `j` stored. -/
theorem storeLoop_word (A : Nat) (hA : A % 2 = 0) (val : Nat → (Nat → Half) → Word) :
    ∀ r k (m : Nat → Half) j, k ≤ j → j < k + r →
      readWord (storeLoop (fun j => A + 2 * j) val m k r) (A + 2 * j) =
        val j (storeLoop (fun j => A + 2 * j) val m k (j - k)) := by
  intro r
  induction r with
  | zero => intro k m j h1 h2; omega
  | succ r ih =>
    intro k m j h1 h2
    simp only [storeLoop]
    rcases Nat.lt_or_ge k j with hkj | hkj
    · rw [ih (k + 1) _ j (by omega) (by omega)]
      rw [show j - k = (j - (k + 1)) + 1 from by omega]
      rfl
    · have hjk : j = k := by omega
      subst hjk
      have hw : ∀ hh, hh = A + 2 * j ∨ hh = A + 2 * j + 1 →
          storeLoop (fun j => A + 2 * j) val (writeWord m (A + 2 * j) (val j m)) (j + 1) r hh =
            writeWord m (A + 2 * j) (val j m) hh := by
        intro hh hhh
        apply storeLoop_other
        intro j' h1 _
        omega
      simp only [readWord]
      have he : A + 2 * j - (A + 2 * j) % 2 = A + 2 * j := by omega
      rw [he, hw _ (Or.inl rfl), hw _ (Or.inr rfl)]
      have := readWord_writeWord m (A + 2 * j) (val j m)
      simp only [readWord, he] at this
      rw [this, Nat.sub_self]
      rfl

/-- A store loop over an array that does not wrap, in half addresses. -/
theorem storeLoop_elemH (B : Word) (val : Nat → (Nat → Half) → Word) :
    ∀ r k (m : Nat → Half), B.toNat + 4 * (k + r) ≤ 2 ^ 32 →
      storeLoop (elemH B) val m k r = storeLoop (fun j => B.toNat / 2 + 2 * j) val m k r := by
  intro r
  induction r with
  | zero => intro k m _; rfl
  | succ r ih =>
    intro k m h
    simp only [storeLoop]
    rw [elemH_eq B k (by omega), ih (k + 1) _ (by omega)]

end Vspa.Backend.Mir
