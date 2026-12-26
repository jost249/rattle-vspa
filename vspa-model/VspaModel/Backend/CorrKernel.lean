/-
Correlation with a known sequence of `T` complex values, half_fixed: `y[j] = conj(s[0]) x[j] + … + conj(s[T-1]) x[j+T-1]`. One formula, one description for the check of the text, and
one proof that the two agree, for every `T` up to 32; what is left for a length is the text (kernels/corr, as for the filters of FirKernel.lean).
-/
import VspaModel.Backend.FirKernel
import VspaModel.Backend.Formula

namespace Vspa.Backend.Corr
open Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs
open Vspa.Backend.Fir (sample win win_val)
open Vspa.Arith.Lane (Prec SignMod srcConv zero cmadLane)

def A (n : Nat) : Reg := ⟨true, n⟩

/-- `S0conj, S0word` from half words: complex element `k` of the register, conjugated, in all lanes. -/
theorem rd_word_conj (p : Prec) (hp : p ≠ .single) (k : Nat) (hk : k < 32) (w : Nat → Word) (i : Nat) (hi : i < 64) :
    rdVal (.perm .cbcast) { conj := true } 0 p (2 * k) w i = conjLane (rdH p (hw w (2 * k))) (rdH p (hw w (2 * k + 1))) (i % 4) := by
  unfold rdH
  rw [← tc_half p hp w _ (by omega), ← tc_half p hp w _ (by omega)]
  unfold rdVal readPort lineHalves
  rw [show 2 * k / 64 % 8 = 0 by omega, show 2 * k % 64 = 2 * k by omega]
  refine (arr_get 64 i hi _).trans ?_
  refine (congrArg (fun x => SignMod.apply { conj := true } (imagLane (.perm .cbcast) i) x) (arr_get 64 i hi _)).trans ?_
  have twice : ∀ x : BitVec 32, x ^^^ 0x80000000#32 ^^^ 0x80000000#32 = x := fun x => by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have m : 2 * (2 * k / 2) % nLanes = 2 * k ∧ (2 * (2 * k / 2) + 1) % nLanes = 2 * k + 1 := by unfold nLanes; omega
  have : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  cases p with
  | single => exact absurd rfl hp
  | half =>
    dsimp only [imagLane]
    rcases this with e | e | e | e <;> rw [e]
    · exact congrArg (fun x => (tcOut { vra := ((List.range 256).map w).toArray } .half 0).1[x]!) m.1
    · exact (twice _).trans (congrArg (fun x => (tcOut { vra := ((List.range 256).map w).toArray } .half 0).1[x]!) m.2)
    · exact congrArg (fun x => (tcOut { vra := ((List.range 256).map w).toArray } .half 0).1[x]! ^^^ 0x80000000#32) m.2
    · exact congrArg (fun x => (tcOut { vra := ((List.range 256).map w).toArray } .half 0).1[x]!) m.1
  | halfFixed =>
    dsimp only [imagLane]
    rcases this with e | e | e | e <;> rw [e]
    · exact congrArg (fun x => (tcOut { vra := ((List.range 256).map w).toArray } .halfFixed 0).1[x]!) m.1
    · exact (twice _).trans (congrArg (fun x => (tcOut { vra := ((List.range 256).map w).toArray } .halfFixed 0).1[x]!) m.2)
    · exact congrArg (fun x => (tcOut { vra := ((List.range 256).map w).toArray } .halfFixed 0).1[x]! ^^^ 0x80000000#32) m.2
    · exact congrArg (fun x => (tcOut { vra := ((List.range 256).map w).toArray } .halfFixed 0).1[x]!) m.1

/-- Part `p` (0 real, 1 imaginary) of the product conj(a) * b, added to `s`. `cmadLane` rounds each product and each sum to single precision. -/
def addMul (a b : Word) (p : Nat) (s : Word) : Word :=
  let x := conjLane (rdH .halfFixed (a.setWidth 16)) (rdH .halfFixed ((a >>> 16).setWidth 16))
  cmadLane (x (2 * p)) (rdH .halfFixed (b.setWidth 16)) (x (2 * p + 1)) (rdH .halfFixed ((b >>> 16).setWidth 16)) s

/-- Part `p` of the first `k` products for output sample `j`, added up. -/
def corrSum (e : Env) (j p : Nat) : Nat → Word
  | 0 => zero
  | k + 1 => addMul (e 1 0 k) (sample e 0 (j + k)) p (corrSum e j p k)

/-- Output sample `j` of the correlation with `T` values. -/
def corr (T : Nat) (e : Env) (j : Nat) : Word := mergeHalves (conv .halfFixed (corrSum e j 0 T)) (conv .halfFixed (corrSum e j 1 T))

/-- The sum for half `h` of a line, as the arithmetic unit adds it. -/
def sumT (h : Nat) : Nat → Tm
  | 0 => .rd .zeros {} 2 .halfFixed 0 .nil .nil .nil .nil
  | k + 1 => .au .cmad (.rd (.perm .cbcast) { conj := true } 0 .halfFixed (2 * k) (.fix 1 0 0) (.fix 1 0 1) .nil .nil)
      (.rd .hlinecplx {} 1 .halfFixed (32 * h) (win k 0) (win k 1) .nil .nil) (sumT h k)

def shape (T : Nat) : Shape where
  out := A 0
  bufs := [{ ptr := A 1, ahead := 2 }, { ptr := A 2, fixed := true, ahead := 1 }]
  clob := [A 0, A 1, A 2]
  want := (.wr .hlinecplx .halfFixed 0 (sumT 0 T), .wr .hlinecplx .halfFixed 0 (sumT 1 T))

/-- Lanes `4 l` and `4 l + 2` of half `h` have the real and the imaginary part of sample `16 h + l`. -/
theorem sum_val (e : Env) (i h l p : Nat) (hh : h < 2) (hl : l < 16) (hp : p < 2) : ∀ k, k ≤ 32 → (sumT h k).val e i (4 * l + 2 * p) = corrSum e (32 * i + (16 * h + l)) p k
  | 0, _ => rd_zeros 2 (by decide) _ _ _ _ (by omega)
  | k + 1, hk => by
    refine (if_pos (by omega)).trans ?_
    show cmadLane (rdVal (.perm .cbcast) { conj := true } 0 .halfFixed (2 * k) (join ((Tm.fix 1 0 0).val e i) ((Tm.fix 1 0 1).val e i) ((Tm.nil).val e i) ((Tm.nil).val e i)) (4 * l + 2 * p))
      (rdVal .hlinecplx {} 1 .halfFixed (32 * h) (join ((win k 0).val e i) ((win k 1).val e i) ((Tm.nil).val e i) ((Tm.nil).val e i)) (4 * l + 2 * p))
      (rdVal (.perm .cbcast) { conj := true } 0 .halfFixed (2 * k) (join ((Tm.fix 1 0 0).val e i) ((Tm.fix 1 0 1).val e i) ((Tm.nil).val e i) ((Tm.nil).val e i)) (4 * l + 2 * p + 1))
      (rdVal .hlinecplx {} 1 .halfFixed (32 * h) (join ((win k 0).val e i) ((win k 1).val e i) ((Tm.nil).val e i) ((Tm.nil).val e i)) (4 * l + 2 * p + 1)) ((sumT h k).val e i (4 * l + 2 * p)) = _
    rw [rd_word_conj _ (by decide) k (by omega) _ _ (by omega), rd_word_conj _ (by decide) k (by omega) _ _ (by omega), rd_hline1 _ (by decide) h hh _ _ (by omega),
      rd_hline1 _ (by decide) h hh _ _ (by omega), sum_val e i h l p hh hl hp k (by omega),
      show 2 * ((4 * l + 2 * p) / 4 + 16 * h) + (4 * l + 2 * p) % 2 = 2 * (16 * h + l) by omega, show 2 * ((4 * l + 2 * p + 1) / 4 + 16 * h) + (4 * l + 2 * p + 1) % 2 = 2 * (16 * h + l) + 1 by omega,
      show (4 * l + 2 * p) % 4 = 2 * p by omega, show (4 * l + 2 * p + 1) % 4 = 2 * p + 1 by omega,
      hw_congr _ _ (join_fix e i 1 0 _ _) (2 * k) (by omega), hw_congr _ _ (join_fix e i 1 0 _ _) (2 * k + 1) (by omega), hw_even, hw_odd, hw_even, hw_odd,
      win_val e i k (16 * h + l) (by omega) (by omega)]
    rfl

theorem corr_congr {T : Nat} {e e' : Env} (j : Nat) (h0 : ∀ k, k < T → sample e 0 (j + k) = sample e' 0 (j + k)) (h1 : ∀ k, k < T → e 1 0 k = e' 1 0 k) : corr T e j = corr T e' j := by
  have : ∀ p k, k ≤ T → corrSum e j p k = corrSum e' j p k := by
    intro p k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; unfold corrSum; rw [h0 k (by omega), h1 k (by omega), ih (by omega)]
  unfold corr
  rw [this 0 T (Nat.le_refl _), this 1 T (Nat.le_refl _)]

/-- The kernel of a text: `y`, `x`, `s` in `a0`, `a1`, `a2` and the lines of `y` in `g0`. -/
def kernel (T : Nat) (hT : T ≤ 32) (source : String) (prog : MProg) (entry : String) (pc : Nat) (plan splan : Walk.Plan)
    (label : prog.labels.lookup entry = some pc)
    (taken : accepts prog.code prog.loopEnd plan pc (shape T) = true)
    (stored : Walk.okAreas prog.code prog.loopEnd splan pc [⟨⟨true, 0⟩, true, 0, 1⟩] = true)
    (counts : plan.count = some ⟨false, 0⟩ ∧ splan.count = some ⟨false, 0⟩)
    (modes : Modes.keeps prog.code = true)
    (stepped : (Walk.okSteps prog.code prog.loopEnd plan pc (shape T).reaches && (shape T).allUsed) = true) : LineKernel where
  source := source
  prog := prog
  entry := entry
  pc := pc
  plan := plan
  splan := splan
  shape := shape T
  el := fun e i j => corr T e (32 * i + j)
  label := label
  taken := taken
  word := fun e i j hj => (want_hline _ (shape T) .halfFixed (by decide) (fun h => sumT h T) rfl i j hj).trans (by
    rw [show 4 * (j % 16) = 4 * (j % 16) + 2 * 0 from rfl, sum_val _ i (j / 16) (j % 16) 0 (by omega) (by omega) (by decide) T hT,
      show 4 * (j % 16) + 2 * 0 + 2 = 4 * (j % 16) + 2 * 1 from rfl, sum_val _ i (j / 16) (j % 16) 1 (by omega) (by omega) (by decide) T hT, show 16 * (j / 16) + j % 16 = j by omega]
    exact corr_congr _ (fun _ _ => rfl) (fun _ _ => rfl))
  sees := fun n e e' h i j hi hj => by
    have hi : i < 1 * n + 0 := hi
    refine corr_congr _ (fun k hk => ?_) (fun k hk => ?_)
    · exact h 0 _ _ _ rfl (by show (32 * i + j + k) / 32 < 1 * n + 2; omega) (Nat.mod_lt _ (by decide))
    · exact h 1 _ 0 k rfl (by show 0 < 1; decide) (by omega)
  stored := stored
  counts := counts
  ptrs := ⟨rfl, rfl⟩
  small := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨by show 2 ≤ 5; decide, by show ∀ r ∈ [A 0, A 1, A 2], _; decide⟩, by show 1 * 65536 + 0 ≤ 2 ^ 24; decide⟩, fun b hb => ?_⟩
    have hb : b ∈ ([{ ptr := A 1, ahead := 2 }, { ptr := A 2, fixed := true, ahead := 1 }] : List Buf) := hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · show 1 * 65536 + 2 ≤ 2 ^ 24; decide
    · show 1 * 65536 + 1 ≤ 2 ^ 24; decide
  modes := .inl modes
  stepped := stepped

/-! ## The formula, printed for Rattle -/

def formula (name : String) (T : Nat) : Formula where
  name := name
  out :=
    let g : Ix := .var 1; let k : Ix := .var 2
    let sr := .half 1 (2 * k); let si := .half 1 (2 * k + 1)
    let xr := .half 0 (2 * (g + k)); let xi := .half 0 (2 * (g + k) + 1)
    .halves (.fold "k" (.num T) .zero (.cmad sr xr si xi .acc)) (.fold "k" (.num T) .zero (.cmad (.neg si) xr sr xi .acc))

/-- Half-word `i` of buffer `b`, as the arithmetic unit reads it. -/
def flatH (e : Env) (b i : Nat) : Word := rdH .halfFixed (hw (Formula.flat e b) i)

theorem corrSum_flat (e : Env) (g p : Nat) (hp : p < 2) : ∀ k, k ≤ 32 → corrSum e g p k = folded zero (fun k s =>
    if p = 0 then cmadLane (flatH e 1 (2 * k)) (flatH e 0 (2 * (g + k))) (flatH e 1 (2 * k + 1)) (flatH e 0 (2 * (g + k) + 1)) s
    else cmadLane (flatH e 1 (2 * k + 1) ^^^ 0x80000000#32) (flatH e 0 (2 * (g + k))) (flatH e 1 (2 * k)) (flatH e 0 (2 * (g + k) + 1)) s) k
  | 0, _ => rfl
  | k + 1, hk => by
    have hs : Formula.flat e 1 k = e 1 0 k := by unfold Formula.flat; rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    unfold corrSum folded flatH
    rw [corrSum_flat e g p hp k (by omega), hw_even, hw_odd, hw_even, hw_odd, hs]
    obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    · rfl
    · rfl

theorem corr_word (name : String) (T n g : Nat) (hT : T ≤ 32) (e : Env) : corr T e g = (formula name T).word (Formula.flat e) [n] g := by
  unfold corr
  rw [corrSum_flat e g 0 (by decide) T hT, corrSum_flat e g 1 (by decide) T hT]
  rfl

/-- A kernel of this file computes the formula. -/
theorem formula_ok (name : String) {k : LineKernel} {T : Nat} (hT : T ≤ 32) (hs : k.shape.sum = none) (he : k.el = fun e i j => corr T e (32 * i + j)) : (formula name T).Of k := fun e n g _ => by
  have ha : k.shape.at n (g / 32) = g / 32 := by unfold Lines.Shape.at; rw [hs]; rfl
  rw [he, ha]
  show corr T e (32 * (g / 32) + g % 32) = _
  rw [Nat.div_add_mod]
  exact corr_word name T n g hT e

end Vspa.Backend.Corr
