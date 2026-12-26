/-
`ror` under `R0R1r2` and `R2R3r2` at word level (docs/PROOFS.md).

The machine rotates the R0:R1 chain halfword by halfword (`rorR0R1`, 128 `setVraHalf`). Two
halfword writes of the two halves of one word write that word, so the rotation is the same as
64 word writes (`rorWord`). Symbolic execution uses the word form: it moves the symbolic words
instead of building bit-field expressions out of them.
-/
import VspaModel.Proofs.Tactics

namespace Vspa.Proofs

open Vspa Vspa.Machine

theorem getElem!_set!_self {α : Type} [Inhabited α] (v : Array α) (i : Nat) (x : α) (h : i < v.size) :
    (v.set! i x)[i]! = x := by
  simp [Array.set!_eq_setIfInBounds, h]

theorem set!_set!_self {α : Type} (v : Array α) (i : Nat) (x y : α) :
    (v.set! i x).set! i y = v.set! i y := by
  simp [Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds]

theorem set!_oob {α : Type} (v : Array α) (i : Nat) (x : α) (h : ¬ i < v.size) : v.set! i x = v := by
  simp [Array.set!_eq_setIfInBounds, Array.setIfInBounds, h]

theorem hiMask_lo : ∀ i (h : i < 32), i < 16 → (0xFFFF0000#32)[i] = false := by decide
theorem loMask_lo : ∀ i (h : i < 32), i < 16 → (0x0000FFFF#32)[i] = true := by decide
theorem loMask_hi : ∀ i (h : i < 32), ¬ i < 16 → (0x0000FFFF#32)[i] = false := by decide

/-- Bit by bit (no `bv_decide`, so no native code in the trust base). -/
theorem halves_word (v w : BitVec 32) :
    (((w &&& 0xFFFF0000#32) ||| (v.setWidth 16).setWidth 32) &&& 0x0000FFFF#32) |||
      (((v >>> 16).setWidth 16).setWidth 32 <<< 16) = v := by
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_setWidth, BitVec.getElem_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 16
  · simp [h, hiMask_lo i hi h, loMask_lo i hi h, BitVec.getLsbD_eq_getElem hi]
  · simp [h, loMask_hi i hi h]
    rw [show 16 + (i - 16) = i by omega, BitVec.getLsbD_eq_getElem hi]
    simp; omega

/-- Writing both halves of a VRA word from one word `x` writes `x`. -/
theorem setVraHalf_pair (t : St) (r m : Nat) (hm : m < 32) (x : Word) (u0 u1 : Bool) :
    (t.setVraHalf r (2 * m) (x.setWidth 16) u0).setVraHalf r (2 * m + 1) ((x >>> 16).setWidth 16) u1 =
      { t with vra := t.vra.set! ((r % 8) * 32 + m) x,
               vraU := (t.vraU.set! ((r % 8) * 64 + 2 * m) u0).set! ((r % 8) * 64 + 2 * m + 1) u1 } := by
  have e5 : (2 * m) % 64 = 2 * m := by omega
  have e6 : (2 * m + 1) % 64 = 2 * m + 1 := by omega
  have e7 : ((2 * m) % 2 == 0) = true := by simp
  have e8 : ((2 * m + 1) % 2 == 0) = false := by simp
  have e9 : 2 * m / 2 = m := by omega
  have e10 : (2 * m + 1) / 2 = m := by omega
  have e11 : m % 32 = m := by omega
  simp only [St.setVraHalf, St.vraWord, e5, e6, e7, e8, e9, e10, e11, if_true,
    Bool.false_eq_true, if_false, Nat.add_assoc]
  by_cases h : (r % 8) * 32 + m < t.vra.size
  · rw [getElem!_set!_self _ _ _ h, set!_set!_self, halves_word]
  · rw [set!_oob _ _ _ h, set!_oob _ _ _ h, set!_oob _ _ _ h]

/-- `rorR0R1` at word level: word w of the R0:R1 chain (w < 64) gets word w + 1 (mod 64). -/
def rorWord (s0 t : St) : St :=
  (List.range 64).foldl (fun t w =>
    let j := (w + 1) % 64
    { t with vra := t.vra.set! ((w / 32 % 8) * 32 + w % 32) (s0.vraWord (j / 32) (j % 32)),
             vraU := (t.vraU.set! ((w / 32 % 8) * 64 + 2 * (w % 32)) (s0.vraHalfU (j / 32) (2 * (j % 32)))).set!
                       ((w / 32 % 8) * 64 + 2 * (w % 32) + 1) (s0.vraHalfU (j / 32) (2 * (j % 32) + 1)) }) t

theorem foldl_range_double {β : Type} (f : β → Nat → β) (n : Nat) (b : β) :
    (List.range (2 * n)).foldl f b = (List.range n).foldl (fun b w => f (f b (2 * w)) (2 * w + 1)) b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ, List.range_succ, List.foldl_append,
      List.foldl_append, ih, List.range_succ, List.foldl_append]
    rfl

theorem foldl_range_congr {β : Type} (f g : β → Nat → β) (n : Nat) (b : β)
    (h : ∀ b w, w < n → f b w = g b w) :
    (List.range n).foldl f b = (List.range n).foldl g b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, ih _ (fun b w hw => h b w (by omega))]
    simp only [List.foldl_cons, List.foldl_nil]
    exact h _ n (by omega)

theorem rorR0R1_eq_rorWord (s0 t : St) : rorR0R1 s0 t = rorWord s0 t := by
  unfold rorR0R1 rorWord
  rw [show (128 : Nat) = 2 * 64 by rfl, foldl_range_double]
  apply foldl_range_congr
  intro t w hw
  have j0 : (2 * w + 2) % 128 = 2 * ((w + 1) % 64) := by omega
  have j1 : (2 * w + 1 + 2) % 128 = 2 * ((w + 1) % 64) + 1 := by omega
  have i0 : 2 * w / 64 = w / 32 := by omega
  have i1 : (2 * w + 1) / 64 = w / 32 := by omega
  have k0 : 2 * w % 64 = 2 * (w % 32) := by omega
  have k1 : (2 * w + 1) % 64 = 2 * (w % 32) + 1 := by omega
  have l0 : ∀ q : Nat, q < 64 → 2 * q / 64 = q / 32 := fun q _ => by omega
  have l1 : ∀ q : Nat, q < 64 → (2 * q + 1) / 64 = q / 32 := fun q _ => by omega
  have m0 : ∀ q : Nat, 2 * q % 64 = 2 * (q % 32) := fun q => by omega
  have m1 : ∀ q : Nat, (2 * q + 1) % 64 = 2 * (q % 32) + 1 := fun q => by omega
  have hq : (w + 1) % 64 < 64 := Nat.mod_lt _ (by omega)
  simp only [j0, j1, i0, i1, k0, k1, l0 _ hq, l1 _ hq, m0, m1]
  have hh0 : ∀ (s : St) (r q : Nat), q < 32 → s.vraHalf r (2 * q) = (s.vraWord r q).setWidth 16 := by
    intro s r q hq; simp only [St.vraHalf]; rw [show 2 * q / 2 = q by omega]; simp
  have hh1 : ∀ (s : St) (r q : Nat), q < 32 → s.vraHalf r (2 * q + 1) = ((s.vraWord r q) >>> 16).setWidth 16 := by
    intro s r q hq; simp only [St.vraHalf]; rw [show (2 * q + 1) / 2 = q by omega]; simp
  rw [hh0 _ _ _ (Nat.mod_lt _ (by omega)), hh1 _ _ _ (Nat.mod_lt _ (by omega)),
    setVraHalf_pair _ _ _ (Nat.mod_lt _ (by omega))]

/-! ### The fast form for symbolic execution

On literal arrays, 64 + 128 single `set!`s cost `cbv` a list walk each. `rorFast` builds the
new prefix of the arrays in one go. -/

theorem foldl_set_prefix {α : Type} (f : Nat → α) (n : Nat) (v : Array α) (h : n ≤ v.size) :
    (List.range n).foldl (fun v w => v.set! w (f w)) v = ⟨(List.range n).map f ++ v.toList.drop n⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, Array.set!_eq_setIfInBounds, List.map_append, List.map_cons,
      List.map_nil]
    have hn : n < v.toList.length := by simp; omega
    rw [List.drop_eq_getElem_cons hn]
    simp [Array.setIfInBounds, List.set_append_right]

/-- The source word of word `w` of the rotated chain. -/
def rorSrcWord (s0 : St) (w : Nat) : Word := s0.vraWord (((w + 1) % 64) / 32) (((w + 1) % 64) % 32)

/-- The source "unknown" flag of halfword `h` of the rotated chain. -/
def rorSrcU (s0 : St) (h : Nat) : Bool :=
  s0.vraHalfU (((h / 2 + 1) % 64) / 32) (2 * (((h / 2 + 1) % 64) % 32) + h % 2)

def rorFast (s0 t : St) : St :=
  if 64 ≤ t.vra.size ∧ 128 ≤ t.vraU.size then
    { t with vra := ⟨(List.range 64).map (rorSrcWord s0) ++ t.vra.toList.drop 64⟩,
             vraU := ⟨(List.range 128).map (rorSrcU s0) ++ t.vraU.toList.drop 128⟩ }
  else rorWord s0 t

theorem rorWord_split (s0 t : St) :
    rorWord s0 t =
      { t with
        vra := (List.range 64).foldl (fun v w =>
          v.set! ((w / 32 % 8) * 32 + w % 32) (s0.vraWord (((w + 1) % 64) / 32) (((w + 1) % 64) % 32))) t.vra,
        vraU := (List.range 64).foldl (fun u w =>
          (u.set! ((w / 32 % 8) * 64 + 2 * (w % 32)) (s0.vraHalfU (((w + 1) % 64) / 32) (2 * (((w + 1) % 64) % 32)))).set!
            ((w / 32 % 8) * 64 + 2 * (w % 32) + 1) (s0.vraHalfU (((w + 1) % 64) / 32) (2 * (((w + 1) % 64) % 32) + 1)))
          t.vraU } := by
  unfold rorWord
  generalize List.range 64 = l
  induction l generalizing t with
  | nil => rfl
  | cons w l ih => simp only [List.foldl_cons]; rw [ih]

theorem rorR0R1_eq_rorFast (s0 t : St) : rorR0R1 s0 t = rorFast s0 t := by
  rw [rorR0R1_eq_rorWord, rorFast]
  split
  · rename_i h
    have hv : (List.range 64).foldl (fun v w =>
          v.set! ((w / 32 % 8) * 32 + w % 32) (s0.vraWord (((w + 1) % 64) / 32) (((w + 1) % 64) % 32))) t.vra =
        ⟨(List.range 64).map (rorSrcWord s0) ++ t.vra.toList.drop 64⟩ := by
      rw [foldl_range_congr _ (fun v w => v.set! w (rorSrcWord s0 w)) 64 _ (fun v w hw => by
          rw [show (w / 32 % 8) * 32 + w % 32 = w by omega]; rfl),
        foldl_set_prefix _ _ _ h.1]
    have hu : (List.range 64).foldl (fun u w =>
          (u.set! ((w / 32 % 8) * 64 + 2 * (w % 32)) (s0.vraHalfU (((w + 1) % 64) / 32) (2 * (((w + 1) % 64) % 32)))).set!
            ((w / 32 % 8) * 64 + 2 * (w % 32) + 1) (s0.vraHalfU (((w + 1) % 64) / 32) (2 * (((w + 1) % 64) % 32) + 1)))
          t.vraU =
        ⟨(List.range 128).map (rorSrcU s0) ++ t.vraU.toList.drop 128⟩ := by
      rw [foldl_range_congr _ (fun u w => (u.set! (2 * w) (rorSrcU s0 (2 * w))).set! (2 * w + 1) (rorSrcU s0 (2 * w + 1)))
          64 _ (fun u w hw => by
            rw [show (w / 32 % 8) * 64 + 2 * (w % 32) = 2 * w by omega]
            simp only [rorSrcU]
            rw [show 2 * w / 2 = w by omega, show (2 * w + 1) / 2 = w by omega, show 2 * w % 2 = 0 by omega,
              show (2 * w + 1) % 2 = 1 by omega]
            rfl),
        ← foldl_range_double (fun (u : Array Bool) h => u.set! h (rorSrcU s0 h)) 64,
        show (128 : Nat) = 2 * 64 from rfl, foldl_set_prefix _ _ _ h.2]
    rw [rorWord_split, hv, hu]
  · rfl

/-! ### Rotation as list surgery

`rorFast` still reads each source element by index (a list walk each under `cbv`). When the
source arrays are long enough, the new prefix is a rotation of the old one: drop and append. -/

theorem rot_map_eq {α : Type} [Inhabited α] (l : List α) (n k : Nat) (hk : k ≤ n) (hl : n ≤ l.length)
    (f : Nat → α) (hf : ∀ i, i < n → f i = l[(i + k) % n]!) :
    (List.range n).map f = (l.take n).drop k ++ l.take k := by
  have hd : ((l.take n).drop k).length = n - k := by simp; omega
  have ht : (l.take k).length = k := by simp; omega
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have hi1 : i < n := by simpa using h1
    rw [List.getElem_map, List.getElem_range, hf i hi1]
    by_cases hi : i < n - k
    · rw [List.getElem_append_left (by rw [hd]; omega), List.getElem_drop, List.getElem_take,
        getElem!_pos l _ (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hl)]
      congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [List.getElem_append_right (by rw [hd]; omega), List.getElem_take,
        getElem!_pos l _ (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hl)]
      congr 1
      rw [hd, show i + k = (i - (n - k)) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

def rorFast2 (s0 t : St) : St :=
  if 64 ≤ t.vra.size ∧ 128 ≤ t.vraU.size ∧ 64 ≤ s0.vra.size ∧ 128 ≤ s0.vraU.size then
    { t with vra := ⟨((s0.vra.toList.take 64).drop 1 ++ s0.vra.toList.take 1) ++ t.vra.toList.drop 64⟩,
             vraU := ⟨((s0.vraU.toList.take 128).drop 2 ++ s0.vraU.toList.take 2) ++ t.vraU.toList.drop 128⟩ }
  else rorWord s0 t

theorem array_getElem!_toList {α : Type} [Inhabited α] (v : Array α) (i : Nat) : v[i]! = v.toList[i]! := by
  by_cases h : i < v.size
  · rw [getElem!_pos v i h, getElem!_pos v.toList i (by simpa using h)]; simp
  · rw [getElem!_neg v i h, getElem!_neg v.toList i (by simpa using h)]

@[cbv_eval] theorem rorR0R1_eq (s0 t : St) : rorR0R1 s0 t = rorFast2 s0 t := by
  rw [rorR0R1_eq_rorFast, rorFast, rorFast2]
  by_cases h : 64 ≤ t.vra.size ∧ 128 ≤ t.vraU.size
  · rw [if_pos h]
    by_cases h' : 64 ≤ s0.vra.size ∧ 128 ≤ s0.vraU.size
    · rw [if_pos ⟨h.1, h.2, h'.1, h'.2⟩]
      have hw : (List.range 64).map (rorSrcWord s0) = (s0.vra.toList.take 64).drop 1 ++ s0.vra.toList.take 1 := by
        apply rot_map_eq _ _ _ (by omega) (by simp; omega)
        intro i hi
        simp only [rorSrcWord, St.vraWord, ← array_getElem!_toList]
        congr 1; omega
      have hu : (List.range 128).map (rorSrcU s0) = (s0.vraU.toList.take 128).drop 2 ++ s0.vraU.toList.take 2 := by
        apply rot_map_eq _ _ _ (by omega) (by simp; omega)
        intro i hi
        simp only [rorSrcU, St.vraHalfU, ← array_getElem!_toList]
        congr 1; omega
      rw [hw, hu]
    · rw [if_neg (fun h2 => h' ⟨h2.2.2.1, h2.2.2.2⟩)]
      have e := rorR0R1_eq_rorFast s0 t
      rw [rorR0R1_eq_rorWord, rorFast, if_pos h] at e
      exact e.symm
  · rw [if_neg h, if_neg (fun h2 => h ⟨h2.1, h2.2.1⟩)]

/-! ### The second window

`rorR2R3` is the same on R2:R3. On the arrays it is again list surgery, 64 words (128 half-words) further on. -/

theorem foldl_set_at {α : Type} (f : Nat → α) (o n : Nat) (v : Array α) (h : o + n ≤ v.size) :
    (List.range n).foldl (fun v w => v.set! (o + w) (f w)) v =
      ⟨v.toList.take o ++ ((List.range n).map f ++ v.toList.drop (o + n))⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, Array.set!_eq_setIfInBounds, List.map_append, List.map_cons, List.map_nil]
    have hn : o + n < v.toList.length := by simp; omega
    rw [List.drop_eq_getElem_cons hn]
    have hl : (v.toList.take o).length = o := by simp; omega
    simp [Array.setIfInBounds, List.set_append_right, hl, Nat.add_assoc]

/-- Word `w` of R2:R3 after the rotation, and the unknown flag of half-word `h`. -/
def rorSrcWord2 (s0 : St) (w : Nat) : Word := s0.vraWord ((w + 1) % 64 / 32 + 2) ((w + 1) % 64 % 32)
def rorSrcU2 (s0 : St) (h : Nat) : Bool :=
  s0.vraHalfU ((h / 2 + 1) % 64 / 32 + 2) (2 * ((h / 2 + 1) % 64 % 32) + h % 2)

theorem rorR2R3_split (s0 t : St) :
    rorR2R3 s0 t = { t with vra := (List.range 64).foldl (fun v w => v.set! (64 + w) (rorSrcWord2 s0 w)) t.vra,
                            vraU := (List.range 128).foldl (fun u h => u.set! (128 + h) (rorSrcU2 s0 h)) t.vraU } := by
  have hs : rorR2R3 s0 t = (List.range 64).foldl (fun t w =>
      { t with vra := t.vra.set! (64 + w) (rorSrcWord2 s0 w),
               vraU := (t.vraU.set! (128 + 2 * w) (rorSrcU2 s0 (2 * w))).set! (128 + (2 * w + 1)) (rorSrcU2 s0 (2 * w + 1)) }) t := by
    unfold rorR2R3
    rw [show (128 : Nat) = 2 * 64 by rfl, foldl_range_double]
    apply foldl_range_congr
    intro t w hw
    have j0 : (2 * w + 2) % (2 * 64) = 2 * ((w + 1) % 64) := by omega
    have j1 : (2 * w + 1 + 2) % (2 * 64) = 2 * ((w + 1) % 64) + 1 := by omega
    have i0 : 2 * w / 64 = w / 32 := by omega
    have i1 : (2 * w + 1) / 64 = w / 32 := by omega
    have k0 : 2 * w % 64 = 2 * (w % 32) := by omega
    have k1 : (2 * w + 1) % 64 = 2 * (w % 32) + 1 := by omega
    have hq : (w + 1) % 64 < 64 := Nat.mod_lt _ (by omega)
    have l0 : 2 * ((w + 1) % 64) / 64 = (w + 1) % 64 / 32 := by omega
    have l1 : (2 * ((w + 1) % 64) + 1) / 64 = (w + 1) % 64 / 32 := by omega
    have m0 : 2 * ((w + 1) % 64) % 64 = 2 * ((w + 1) % 64 % 32) := by omega
    have m1 : (2 * ((w + 1) % 64) + 1) % 64 = 2 * ((w + 1) % 64 % 32) + 1 := by omega
    simp only [j0, j1, i0, i1, k0, k1, l0, l1, m0, m1]
    have hh0 : ∀ (s : St) (r q : Nat), q < 32 → s.vraHalf r (2 * q) = (s.vraWord r q).setWidth 16 := by
      intro s r q hq; simp only [St.vraHalf]; rw [show 2 * q / 2 = q by omega]; simp
    have hh1 : ∀ (s : St) (r q : Nat), q < 32 → s.vraHalf r (2 * q + 1) = ((s.vraWord r q) >>> 16).setWidth 16 := by
      intro s r q hq; simp only [St.vraHalf]; rw [show (2 * q + 1) / 2 = q by omega]; simp
    rw [hh0 _ _ _ (Nat.mod_lt _ (by omega)), hh1 _ _ _ (Nat.mod_lt _ (by omega)),
      setVraHalf_pair _ _ _ (Nat.mod_lt _ (by omega))]
    have a0 : (w / 32 + 2) % 8 * 32 + w % 32 = 64 + w := by omega
    have a1 : (w / 32 + 2) % 8 * 64 + 2 * (w % 32) = 128 + 2 * w := by omega
    rw [a0, a1]
    simp only [rorSrcU2, rorSrcWord2]
    rw [show 2 * w / 2 = w by omega, show (2 * w + 1) / 2 = w by omega, show 2 * w % 2 = 0 by omega,
      show (2 * w + 1) % 2 = 1 by omega]
    rfl
  rw [hs, show (128 : Nat) = 2 * 64 from rfl, foldl_range_double (fun (u : Array Bool) h => u.set! (2 * 64 + h) (rorSrcU2 s0 h)) 64]
  generalize List.range 64 = l
  clear hs
  induction l generalizing t with
  | nil => rfl
  | cons w l ih => simp only [List.foldl_cons]; rw [ih]

def rorFast3 (s0 t : St) : St :=
  if 128 ≤ t.vra.size ∧ 256 ≤ t.vraU.size ∧ 128 ≤ s0.vra.size ∧ 256 ≤ s0.vraU.size then
    let w := (s0.vra.toList.drop 64).take 64
    let u := (s0.vraU.toList.drop 128).take 128
    { t with vra := ⟨t.vra.toList.take 64 ++ ((w.drop 1 ++ w.take 1) ++ t.vra.toList.drop 128)⟩,
             vraU := ⟨t.vraU.toList.take 128 ++ ((u.drop 2 ++ u.take 2) ++ t.vraU.toList.drop 256)⟩ }
  else { t with vra := (List.range 64).foldl (fun v w => v.set! (64 + w) (rorSrcWord2 s0 w)) t.vra,
                vraU := (List.range 128).foldl (fun u h => u.set! (128 + h) (rorSrcU2 s0 h)) t.vraU }

theorem drop_getElem! {α : Type} [Inhabited α] (l : List α) (o i : Nat) : (l.drop o)[i]! = l[o + i]! := by
  by_cases h : o + i < l.length
  · rw [getElem!_pos l _ h, getElem!_pos (l.drop o) i (by simp; omega)]; simp
  · rw [getElem!_neg l _ h, getElem!_neg (l.drop o) i (by simp; omega)]

@[cbv_eval] theorem rorR2R3_eq (s0 t : St) : rorR2R3 s0 t = rorFast3 s0 t := by
  rw [rorR2R3_split, rorFast3]
  split
  · rename_i h
    have hw : (List.range 64).map (rorSrcWord2 s0) =
        ((s0.vra.toList.drop 64).take 64).drop 1 ++ (s0.vra.toList.drop 64).take 1 := by
      apply rot_map_eq _ _ _ (by omega) (by simp; omega)
      intro i hi
      rw [drop_getElem!]
      simp only [rorSrcWord2, St.vraWord, ← array_getElem!_toList]
      congr 1; omega
    have hu : (List.range 128).map (rorSrcU2 s0) =
        ((s0.vraU.toList.drop 128).take 128).drop 2 ++ (s0.vraU.toList.drop 128).take 2 := by
      apply rot_map_eq _ _ _ (by omega) (by simp; omega)
      intro i hi
      rw [drop_getElem!]
      simp only [rorSrcU2, St.vraHalfU, ← array_getElem!_toList]
      congr 1; omega
    rw [foldl_set_at _ _ _ _ h.1, foldl_set_at _ _ _ _ h.2.1, hw, hu]
    simp only [List.take_take]
    rfl
  · rfl

end Vspa.Proofs
