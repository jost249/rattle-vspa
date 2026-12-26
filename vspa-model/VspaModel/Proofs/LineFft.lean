/-
What the terms of a radix-2 butterfly are worth: `cmad` with `S0fftn`, `S1hlinecplx` and `S2fftn` is eight butterflies (`bf_val`), and `wr.fft<n>` puts their results in order (`wr_line`, `wr_pair`).
-/
import VspaModel.Proofs.LineLanes
import VspaModel.Arith.Dft
namespace Vspa.Machine.Lines
open Vspa.Proofs
open Vspa.Arith.Lane (Prec SignMod srcConv wrConv cmadLane zero)

/-- A complex number, real part first. -/
abbrev Cx2 := Word × Word
def neg (x : Word) : Word := x ^^^ 0x80000000#32

/-- The two results of a butterfly, rounded as `cmad` does it: `Dft.up` and `Dft.down` with the chip's addition and multiplication. -/
def up : Cx2 → Cx2 × Cx2 → Cx2 → Cx2 := Arith.Dft.up (Arith.sadd Arith.Cfg.manual) (Arith.smul Arith.Cfg.manual) neg
def down : Cx2 → Cx2 × Cx2 → Cx2 → Cx2 := Arith.Dft.down (Arith.sadd Arith.Cfg.manual) (Arith.smul Arith.Cfg.manual) neg

/-- Factor `m` (0 to 7) of a table line. -/
def factor (l : Nat → Word) (m : Nat) : Cx2 × Cx2 := ((l (2 * m), l (2 * m + 1)), (l (16 + 2 * m), l (16 + 2 * m + 1)))

/-- Element `c` (0 to 7) of half a register in single precision. -/
def eltS (f : Nat → Word) (c : Nat) : Cx2 := (f (2 * c), f (2 * c + 1))
/-- Element `c` (0 to 15) of half a register of half words, as the arithmetic unit reads it. -/
def eltH (p : Prec) (f : Nat → Word) (c : Nat) : Cx2 := (srcConv p ((hw f (2 * c)).setWidth 32), srcConv p ((hw f (2 * c + 1)).setWidth 32))

/-- `rd` in `fftn` at `off`, of a register whose half there is `v`. -/
def srcT (q : Nat) (p : Prec) (off : Nat) (v : Tm) : Tm :=
  if off < 32 then .rd (.fft 0) {} q p off v .nil .nil .nil else .rd (.fft 0) {} q p off .nil v .nil .nil

/-- What it reads for butterfly `m`. -/
def srcE (e : Env) (t : Int) (p : Prec) (off : Nat) (v : Tm) (m : Nat) : Cx2 := if p = .single then eltS (v.val e t) m else eltH p (v.val e t) (8 * (off / 16 % 2) + m)

theorem lane0 (b m : Nat) (hm : m < 8) : fftLane 0 0 b (4 * m) = (2 * (8 * (b / 16) + m), true) ∧ fftLane 0 0 b (4 * m + 1) = (2 * (8 * (b / 16) + m) + 1, false) ∧
    fftLane 0 0 b (4 * m + 2) = (2 * (8 * (b / 16) + m), false) ∧ fftLane 0 0 b (4 * m + 3) = (2 * (8 * (b / 16) + m) + 1, true) ∧
    fftLane 0 0 b (32 + 4 * m) = (2 * (8 * (b / 16) + m) + 1, true) ∧ fftLane 0 0 b (32 + 4 * m + 1) = (2 * (8 * (b / 16) + m), true) ∧
    fftLane 0 0 b (32 + 4 * m + 2) = (2 * (8 * (b / 16) + m) + 1, false) ∧ fftLane 0 0 b (32 + 4 * m + 3) = (2 * (8 * (b / 16) + m), false) := by
  unfold fftLane fftElem
  generalize b / 16 = B
  have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem lane2 (b m : Nat) (hm : m < 8) : fftLane 2 0 b (4 * m) = (2 * (8 * (b / 16) + m), false) ∧ fftLane 2 0 b (4 * m + 2) = (2 * (8 * (b / 16) + m), false) ∧
    fftLane 2 0 b (32 + 4 * m) = (2 * (8 * (b / 16) + m) + 1, false) ∧ fftLane 2 0 b (32 + 4 * m + 2) = (2 * (8 * (b / 16) + m) + 1, false) := by
  unfold fftLane fftElem
  generalize b / 16 = B
  have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- A lane of such an `rd`: part `c` of element `m`, negated or not. -/
theorem srcT_val (e : Env) (t : Int) (q : Nat) (hq : q = 0 ∨ q = 2) (p : Prec) (off : Nat) (ho : off < 64) (v : Tm) (m : Nat) (hm : m < 8) (i : Nat) (hi : i < 64) (c : Nat) (hc : c < 2) (ng : Bool)
    (h : ∀ b, fftLane q 0 b i = (2 * (8 * (b / 16) + m) + c, ng)) :
    (srcT q p off v).val e t i = (let x := if c = 0 then (srcE e t p off v m).1 else (srcE e t p off v m).2; if ng then neg x else x) := by
  have val : ∀ w : Nat → Word, (∀ j, j < 16 → w (16 * (off / 32) + j) = v.val e t j) →
      rdVal (.fft 0) {} q p off w i = (let x := if c = 0 then (srcE e t p off v m).1 else (srcE e t p off v m).2; if ng then neg x else x) := by
    intro w hw
    rw [rd_fft 0 q (by omega) (by omega) p off ho w i hi, h]
    have : (tcOut { vra := ((List.range 256).map w).toArray } p 0).1[2 * (8 * ((if p = .single then off / 2 else off) / 16) + m) + c]! = if c = 0 then (srcE e t p off v m).1 else (srcE e t p off v m).2 := by
      unfold srcE
      by_cases hp : p = .single
      · rw [if_pos hp, if_pos hp]
        subst hp
        rw [tc_single _ _ (by omega), show 2 * (8 * (off / 2 / 16) + m) + c = 16 * (off / 32) + (2 * m + c) by omega, hw _ (by omega)]
        unfold eltS
        have : c = 0 ∨ c = 1 := by omega
        rcases this with rfl | rfl <;> rfl
      · rw [if_neg hp, if_neg hp, tc_half p hp _ _ (by omega)]
        unfold eltH
        have g : ∀ c, c < 2 → Lines.hw w (2 * (8 * (off / 16) + m) + c) = Lines.hw (v.val e t) (2 * (8 * (off / 16 % 2) + m) + c) := fun c hc => by
          unfold Lines.hw
          rw [show (2 * (8 * (off / 16) + m) + c) / 2 = 16 * (off / 32) + (2 * (8 * (off / 16 % 2) + m) + c) / 2 by omega, hw _ (by omega),
            show (2 * (8 * (off / 16) + m) + c) % 2 = (2 * (8 * (off / 16 % 2) + m) + c) % 2 by omega]
        rw [g c hc]
        have : c = 0 ∨ c = 1 := by omega
        rcases this with rfl | rfl <;> rfl
    dsimp only
    rw [this]
    rfl
  unfold srcT
  split
  · refine val _ fun j hj => ?_
    unfold join; rw [if_pos (by omega)]; congr 1; omega
  · refine val _ fun j hj => ?_
    unfold join; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega

/-- `rd` of table line `k` of buffer `b`. -/
def facT (b k : Nat) : Tm := .rd .hlinecplx {} 1 .single 0 (.fix b k 0) (.fix b k 1) .nil .nil

theorem facT_val (e : Env) (t : Int) (b k i : Nat) (hi : i < 64) : (facT b k).val e t i = e b k (2 * (i / 4) + i % 2) :=
  (rd_hline_s 0 (by decide) _ i hi).trans (join_fix e t b k _ _ _ (by omega))

/-- **A `cmad` of these sources is eight butterflies.** -/
theorem bf_val (e : Env) (t : Int) (p : Prec) (off off2 : Nat) (ho : off < 64) (ho2 : off2 < 64) (X Y : Tm) (b k m : Nat) (hm : m < 8) :
    let V := (Tm.au .cmad (srcT 0 p off X) (facT b k) (srcT 2 p off2 Y)).val e t
    (V (4 * m + 2), V (32 + 4 * m + 2)) = up (srcE e t p off2 Y m) (factor (e b k) m) (srcE e t p off X m) ∧
      (V (4 * m), V (32 + 4 * m)) = down (srcE e t p off2 Y m) (factor (e b k) m) (srcE e t p off X m) := by
  have L0 := fun b => lane0 b m hm
  have L2 := fun b => lane2 b m hm
  have cm : ∀ i, i % 2 = 0 → (Tm.au .cmad (srcT 0 p off X) (facT b k) (srcT 2 p off2 Y)).val e t i = cmadLane ((srcT 0 p off X).val e t i) ((facT b k).val e t i) ((srcT 0 p off X).val e t (i + 1))
      ((facT b k).val e t (i + 1)) ((srcT 2 p off2 Y).val e t i) := fun i h => if_pos h
  have s0 := fun i hi c hc ng h => srcT_val e t 0 (.inl rfl) p off ho X m hm i hi c hc ng h
  have s2 := fun i hi c hc ng h => srcT_val e t 2 (.inr rfl) p off2 ho2 Y m hm i hi c hc ng h
  dsimp only
  unfold up down Arith.Dft.up Arith.Dft.down factor
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;> dsimp only
  · rw [cm _ (by omega), s0 (4 * m + 2) (by omega) 0 (by decide) false fun b => (L0 b).2.2.1, s0 (4 * m + 2 + 1) (by omega) 1 (by decide) true fun b => (L0 b).2.2.2.1,
      s2 (4 * m + 2) (by omega) 0 (by decide) false fun b => (L2 b).2.1, facT_val _ _ _ _ _ (by omega), facT_val _ _ _ _ _ (by omega),
      show 2 * ((4 * m + 2) / 4) + (4 * m + 2) % 2 = 2 * m by omega, show 2 * ((4 * m + 2 + 1) / 4) + (4 * m + 2 + 1) % 2 = 2 * m + 1 by omega]
    rfl
  · rw [cm _ (by omega), s0 (32 + 4 * m + 2) (by omega) 1 (by decide) false fun b => (L0 b).2.2.2.2.2.2.1, s0 (32 + 4 * m + 2 + 1) (by omega) 0 (by decide) false fun b => (L0 b).2.2.2.2.2.2.2,
      s2 (32 + 4 * m + 2) (by omega) 1 (by decide) false fun b => (L2 b).2.2.2, facT_val _ _ _ _ _ (by omega), facT_val _ _ _ _ _ (by omega),
      show 2 * ((32 + 4 * m + 2) / 4) + (32 + 4 * m + 2) % 2 = 16 + 2 * m by omega, show 2 * ((32 + 4 * m + 2 + 1) / 4) + (32 + 4 * m + 2 + 1) % 2 = 16 + 2 * m + 1 by omega]
    rfl
  · rw [cm _ (by omega), s0 (4 * m) (by omega) 0 (by decide) true fun b => (L0 b).1, s0 (4 * m + 1) (by omega) 1 (by decide) false fun b => (L0 b).2.1,
      s2 (4 * m) (by omega) 0 (by decide) false fun b => (L2 b).1, facT_val _ _ _ _ _ (by omega), facT_val _ _ _ _ _ (by omega),
      show 2 * ((4 * m) / 4) + (4 * m) % 2 = 2 * m by omega, show 2 * ((4 * m + 1) / 4) + (4 * m + 1) % 2 = 2 * m + 1 by omega]
    rfl
  · rw [cm _ (by omega), s0 (32 + 4 * m) (by omega) 1 (by decide) true fun b => (L0 b).2.2.2.2.1, s0 (32 + 4 * m + 1) (by omega) 0 (by decide) true fun b => (L0 b).2.2.2.2.2.1,
      s2 (32 + 4 * m) (by omega) 1 (by decide) false fun b => (L2 b).2.2.1, facT_val _ _ _ _ _ (by omega), facT_val _ _ _ _ _ (by omega),
      show 2 * ((32 + 4 * m) / 4) + (32 + 4 * m) % 2 = 16 + 2 * m by omega, show 2 * ((32 + 4 * m + 1) / 4) + (32 + 4 * m + 1) % 2 = 16 + 2 * m + 1 by omega]
    rfl

/-- Element `c` of what a `wr.fft<n>` puts into half `h` of the line: one of the two results of butterfly `m`. -/
theorem wr_line (e : Env) (t : Int) (n : Nat) (hn : 1 ≤ n) (h : Nat) (hh : h < 2) (V : Tm) (c m : Nat) (_ : c < 8) (hm : m = (8 * h + c) / (2 * 2 ^ (n - 1)) * 2 ^ (n - 1) + (8 * h + c) % 2 ^ (n - 1)) :
    eltS ((Tm.wr (.fft n) .single h V).val e t) c = if (8 * h + c) / 2 ^ (n - 1) % 2 = 0 then (V.val e t (4 * m + 2), V.val e t (32 + 4 * m + 2)) else (V.val e t (4 * m), V.val e t (32 + 4 * m)) := by
  have hn0 : (n == 0) = false := by rw [beq_eq_false_iff_ne]; omega
  have w : ∀ im, im < 2 → (Tm.wr (.fft n) .single h V).val e t (2 * c + im) = V.val e t (2 * (16 * im + 2 * m + if (8 * h + c) / 2 ^ (n - 1) % 2 = 0 then 1 else 0)) := fun im him => by
    show V.val e t (2 * fftWord (decide (h < 2)) n (16 * (h % 2) + (2 * c + im))) = _
    rw [decide_eq_true hh]
    unfold fftWord
    dsimp only
    rw [hn0, show (16 * (h % 2) + (2 * c + im)) / 2 = 8 * h + c by omega, show (16 * (h % 2) + (2 * c + im)) % 2 = im by omega]
    simp only [if_true, Bool.false_eq_true, if_false, beq_iff_eq]
    rw [← hm]
  have w0 := w 0 (by decide)
  have w1 := w 1 (by decide)
  rw [Nat.add_zero] at w0
  unfold eltS
  rw [w0, w1]
  split <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> congr 1 <;> omega

/-- The same for `wr.fftn` with two registers: `d` is 0 in the register of the sums and 1 in the one of the differences. -/
theorem wr_pair (e : Env) (t : Int) (d : Nat) (hd : d < 2) (V : Tm) (c : Nat) (hc : c < 8) :
    eltS ((Tm.wr (.fft 0) .single (2 + d) V).val e t) c = if d = 0 then (V.val e t (4 * c + 2), V.val e t (32 + 4 * c + 2)) else (V.val e t (4 * c), V.val e t (32 + 4 * c)) := by
  have w : ∀ im, im < 2 → (Tm.wr (.fft 0) .single (2 + d) V).val e t (2 * c + im) = V.val e t (2 * (16 * im + 2 * c + if d = 0 then 1 else 0)) := fun im him => by
    show V.val e t (2 * fftWord (decide (2 + d < 2)) 0 (16 * ((2 + d) % 2) + (2 * c + im))) = _
    rw [decide_eq_false (by omega)]
    unfold fftWord
    dsimp only
    rw [show (16 * ((2 + d) % 2) + (2 * c + im)) / 2 = 8 * d + c by omega, show (16 * ((2 + d) % 2) + (2 * c + im)) % 2 = im by omega]
    simp only [Bool.false_eq_true, if_false]
    rw [show (8 * d + c) % 8 = c by omega]
    have : (8 * d + c < 8) = (d = 0) := propext ⟨fun h => by omega, fun h => by omega⟩
    simp only [this]
  have w0 := w 0 (by decide)
  have w1 := w 1 (by decide)
  rw [Nat.add_zero] at w0
  unfold eltS
  rw [w0, w1]
  split <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> congr 1 <;> omega

/-! ## What a kernel of butterflies has in its registers

`Hr` describes a half register as such a kernel makes it. It gives the term for the check of the text (`tm`) and, element by element, the butterflies it stands for (`el`); `el_val` says that the two are worth the same.
So a kernel's lines can be compared with the network by running a check, whatever the length and the stages. -/

/-- A complex number that comes from input 0 by butterflies: element `i` from the round's first line on, in half_fixed or in single precision, or the sum or the difference of a butterfly with factor `w.2` of line `w.1` of the table (input 1). -/
inductive Ex where
  | inp (half : Bool) (i : Nat)
  | bf (diff : Bool) (u : Ex) (w : Nat × Nat) (v : Ex)
  deriving DecidableEq

/-- Element `a` of an input: 16 in a line in single precision, 32 in half_fixed. -/
def cplx (half : Bool) (x : Nat → Nat → Word) (a : Nat) : Cx2 :=
  if half then (srcConv .halfFixed ((hw (x (a / 32)) (2 * (a % 32))).setWidth 32), srcConv .halfFixed ((hw (x (a / 32)) (2 * (a % 32) + 1)).setWidth 32))
  else (x (a / 16) (2 * (a % 16)), x (a / 16) (2 * (a % 16) + 1))

/-- What it is worth in the round that starts with input line `t`. -/
def Ex.val (x w : Nat → Nat → Word) (t : Nat) : Ex → Cx2
  | .inp half i => cplx half x ((if half then 32 else 16) * t + i)
  | .bf d u f v => (if d then down else up) (u.val x w t) (factor (w f.1) f.2) (v.val x w t)

inductive Hr where
  /-- Half `h` of line `k` of the input, in single precision. -/
  | mem (k h : Nat)
  /-- What `wr.fft<n>` puts into half `h` (0, 1: of the line; 2, 3: sums and differences in two registers) of eight butterflies of quarters `v` and `u` of the input, in half_fixed, with line `f` of the table. -/
  | first (n h v f u : Nat)
  /-- The same of two half registers; `ov` and `ou` say which half of its register each is. -/
  | next (n h ov : Nat) (v : Hr) (f ou : Nat) (u : Hr)
  deriving DecidableEq

def Hr.tm : Hr → Tm
  | .mem k h => .ld 0 (k : Nat) h
  | .first n h v f u => .wr (.fft n) .single h (.au .cmad (srcT 0 .halfFixed (16 * (v % 4)) (.ld 0 (v / 4 : Nat) (v % 4 / 2))) (facT 1 f) (srcT 2 .halfFixed (16 * (u % 4)) (.ld 0 (u / 4 : Nat) (u % 4 / 2))))
  | .next n h ov v f ou u => .wr (.fft n) .single h (.au .cmad (srcT 0 .single (32 * ov) v.tm) (facT 1 f) (srcT 2 .single (32 * ou) u.tm))

/-- The butterfly that element `c` of the half comes from, and whether it is the difference. -/
def spot (n h c : Nat) : Nat × Bool := if n = 0 then (c, h == 3) else ((8 * h + c) / (2 * 2 ^ (n - 1)) * 2 ^ (n - 1) + (8 * h + c) % 2 ^ (n - 1), (8 * h + c) / 2 ^ (n - 1) % 2 != 0)
def Hr.el : Hr → Nat → Ex
  | .mem k h, c => .inp false (16 * k + 8 * h + c)
  | .first n h v f u, c => let s := spot n h c; .bf s.2 (.inp true (8 * u + s.1)) (f, s.1) (.inp true (8 * v + s.1))
  | .next n h _ v f _ u, c => let s := spot n h c; .bf s.2 (u.el s.1) (f, s.1) (v.el s.1)

/-- Is it one that the machine can make? -/
def spotOk (n h : Nat) : Bool := if n = 0 then h == 2 || h == 3 else n ≤ 4 && h < 2
def Hr.ok : Hr → Bool
  | .mem _ h => h < 2
  | .first n h _ _ _ => spotOk n h
  | .next n h ov v _ ou u => spotOk n h && ov < 2 && ou < 2 && v.ok && u.ok

/-- A `wr` of a `cmad`, for all its forms. -/
theorem wr_val (e : Env) (t : Int) (p : Prec) (n h off off2 f : Nat) (ho : off < 64) (ho2 : off2 < 64) (X Y : Tm) (hn : spotOk n h = true) (c : Nat) (hc : c < 8) :
    (spot n h c).1 < 8 ∧ eltS ((Tm.wr (.fft n) .single h (.au .cmad (srcT 0 p off X) (facT 1 f) (srcT 2 p off2 Y))).val e t) c =
      (if (spot n h c).2 then down else up) (srcE e t p off2 Y (spot n h c).1) (factor (e 1 f) (spot n h c).1) (srcE e t p off X (spot n h c).1) := by
  unfold spotOk at hn
  unfold spot
  by_cases h0 : n = 0
  · subst h0
    simp only [if_true, Bool.or_eq_true, beq_iff_eq] at hn ⊢
    refine ⟨hc, ?_⟩
    obtain ⟨a, b⟩ := bf_val e t p off off2 ho ho2 X Y 1 f c hc
    obtain ⟨d, hd, rfl⟩ : ∃ d, d < 2 ∧ h = 2 + d := ⟨h - 2, by omega, by omega⟩
    refine (wr_pair e t d hd _ c hc).trans ?_
    obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
    · exact a
    · exact b
  · simp only [if_neg h0, Bool.and_eq_true, decide_eq_true_eq] at hn ⊢
    have hm : (8 * h + c) / (2 * 2 ^ (n - 1)) * 2 ^ (n - 1) + (8 * h + c) % 2 ^ (n - 1) < 8 := by
      have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceSub, Nat.reducePow, Nat.reduceMul] <;> omega
    refine ⟨hm, ?_⟩
    obtain ⟨a, b⟩ := bf_val e t p off off2 ho ho2 X Y 1 f _ hm
    refine (wr_line e t n (by omega) h hn.2 _ c _ hc rfl).trans ?_
    by_cases g : (8 * h + c) / 2 ^ (n - 1) % 2 = 0
    · rw [if_pos g, g]; exact a
    · have g1 : (8 * h + c) / 2 ^ (n - 1) % 2 = 1 := by omega
      rw [if_neg g, g1]; exact b

/-- What an `rd` in half_fixed takes from quarter `u` of the input. -/
theorem quarter_val (e : Env) (t u n : Nat) (hn : n < 8) : srcE e t .halfFixed (16 * (u % 4)) (.ld 0 (u / 4 : Nat) (u % 4 / 2)) n = cplx true (e 0) (32 * t + (8 * u + n)) := by
  unfold srcE cplx eltH
  rw [if_neg (by decide), if_pos rfl]
  have g : ∀ i, i < 2 → hw ((Tm.ld 0 (u / 4 : Nat) (u % 4 / 2)).val e t) (2 * (8 * (16 * (u % 4) / 16 % 2) + n) + i) = hw (e 0 ((32 * t + (8 * u + n)) / 32)) (2 * ((32 * t + (8 * u + n)) % 32) + i) := fun i hi => by
    unfold hw
    show (if _ then BitVec.setWidth 16 (e 0 ((t : Int) + (u / 4 : Nat)).toNat (16 * (u % 4 / 2) + _)) else BitVec.setWidth 16 (e 0 ((t : Int) + (u / 4 : Nat)).toNat (16 * (u % 4 / 2) + _) >>> 16)) = _
    rw [show ((t : Int) + (u / 4 : Nat)).toNat = (32 * t + (8 * u + n)) / 32 by omega,
      show 16 * (u % 4 / 2) + (2 * (8 * (16 * (u % 4) / 16 % 2) + n) + i) / 2 = (2 * ((32 * t + (8 * u + n)) % 32) + i) / 2 by omega,
      show (2 * (8 * (16 * (u % 4) / 16 % 2) + n) + i) % 2 = (2 * ((32 * t + (8 * u + n)) % 32) + i) % 2 by omega]
  have g0 := g 0 (by decide)
  simp only [Nat.add_zero] at g0
  rw [g0, g 1 (by decide)]

/-- **A half register is worth what its butterflies are.** -/
theorem Hr.el_val (e : Env) (t : Nat) : ∀ (r : Hr), r.ok = true → ∀ c, c < 8 → eltS (r.tm.val e t) c = (r.el c).val (e 0) (e 1) t
  | .mem k h, hr, c, hc => by
    have hr : h < 2 := by simpa [Hr.ok] using hr
    show (e 0 ((t : Int) + (k : Nat)).toNat (16 * h + 2 * c), e 0 ((t : Int) + (k : Nat)).toNat (16 * h + (2 * c + 1))) = cplx false (e 0) (16 * t + (16 * k + 8 * h + c))
    unfold cplx
    rw [if_neg (by decide), show ((t : Int) + (k : Nat)).toNat = (16 * t + (16 * k + 8 * h + c)) / 16 by omega, show 16 * h + 2 * c = 2 * ((16 * t + (16 * k + 8 * h + c)) % 16) by omega,
      show 16 * h + (2 * c + 1) = 2 * ((16 * t + (16 * k + 8 * h + c)) % 16) + 1 by omega]
  | .first n h v f u, hr, c, hc => by
    obtain ⟨a, b⟩ := wr_val e t .halfFixed n h (16 * (v % 4)) (16 * (u % 4)) f (by omega) (by omega) (.ld 0 (v / 4 : Nat) (v % 4 / 2)) (.ld 0 (u / 4 : Nat) (u % 4 / 2)) hr c hc
    rw [quarter_val e t _ _ a, quarter_val e t _ _ a] at b
    exact b
  | .next n h ov v f ou u, hr, c, hc => by
    simp only [Hr.ok, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hr
    obtain ⟨a, b⟩ := wr_val e t .single n h (32 * ov) (32 * ou) f (by omega) (by omega) v.tm u.tm h1 c hc
    unfold srcE at b
    rw [if_pos rfl, if_pos rfl, el_val e t v h4 _ a, el_val e t u h5 _ a] at b
    exact b

end Vspa.Machine.Lines
