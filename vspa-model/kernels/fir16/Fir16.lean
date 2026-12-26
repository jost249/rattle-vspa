/-
`own_fir16(y, x, h, n)`: 16 real taps for 32n complex samples, half_fixed (fir16.sx). A description, a formula, and why the two agree; the check of the text, with the loop over the taps
inside the loop over the lines, runs in Lean's kernel (docs/PROOFS.md, "Line kernels").
-/
import VspaModel.Backend.Formula

namespace Fir16
open Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs
open Vspa.Arith.Lane (srcConv zero rmad)

def source : String := include_str "fir16.sx"
def text : MProg := text_of% source
def A (n : Nat) : Reg := ⟨true, n⟩

/-- Sample `j` of buffer `b`, a word: the real part in the lower half. -/
def sample (e : Env) (b j : Nat) : Word := e b (j / 32) (j % 32)

/-- Tap `k`, two in each word. -/
def tap (e : Env) (k : Nat) : BitVec 16 := hw (e 1 0) k

/-- Part `p` (0 real, 1 imaginary) of the first `k` products for output sample `j`, added up. `rmad` rounds each step as the arithmetic unit does. -/
def firSum (e : Env) (j p : Nat) : Nat → Word
  | 0 => zero
  | k + 1 => rmad (rdH .halfFixed (tap e k)) (rdH .halfFixed (hw (fun _ => sample e 0 (j + k)) p)) (firSum e j p k)

/-- Output sample `j`. -/
def fir (e : Env) (j : Nat) : Word := mergeHalves (conv .halfFixed (firSum e j 0 16)) (conv .halfFixed (firSum e j 1 16))

/-- Half `q` of R0 after `k` times `ror`. -/
def win : Nat → Nat → Tm
  | 0, q => .ld 0 0 q
  | k + 1, q => .win (k + 1) (.ld 0 0 0) (.ld 0 0 1) (.ld 0 1 0) (.ld 0 1 1) q

def sumT : Nat → Tm
  | 0 => .rd .zeros {} 2 .halfFixed 0 .nil .nil .nil .nil
  | k + 1 => .au .rmad (.rd .hword {} 0 .halfFixed k (.fix 1 0 0) (.fix 1 0 1) .nil .nil) (.rd .straight {} 1 .halfFixed 0 (win k 0) (win k 1) .nil .nil) (sumT k)

def shape : Shape where
  out := A 0
  bufs := [{ ptr := A 1, ahead := 2 }, { ptr := A 2, fixed := true, ahead := 1 }]
  clob := [A 0, A 1, A 2]
  want := (.wr .straight .halfFixed 0 (sumT 16), .wr .straight .halfFixed 1 (sumT 16))

/-- The window: word `w` of R0 is sample `w + k` from the line's first on. -/
theorem win_val (e : Env) (i k w : Nat) (hk : k < 32) (hw : w < 32) : join ((win k 0).val e i) ((win k 1).val e i) ((Tm.nil).val e i) ((Tm.nil).val e i) w = sample e 0 (32 * i + w + k) := by
  have ld : ∀ (l h j : Nat), h < 2 → j < 16 → (Tm.ld 0 l h).val e i j = sample e 0 (32 * i + 32 * l + 16 * h + j) := fun l h j hh hj => by
    show e 0 ((i : Int) + (l : Int)).toNat (16 * h + j) = e 0 _ _
    rw [show ((i : Int) + (l : Int)).toNat = (32 * i + 32 * l + 16 * h + j) / 32 by omega, show 16 * h + j = (32 * i + 32 * l + 16 * h + j) % 32 by omega]
  cases k with
  | zero =>
    unfold join win
    split
    · refine (ld 0 0 w (by decide) (by omega)).trans ?_; congr 1
    · refine (ld 0 1 (w - 16) (by decide) (by omega)).trans ?_; congr 1; omega
  | succ k =>
    have ring : ∀ q j, 16 * q + j = w → (win (k + 1) q).val e i j = sample e 0 (32 * i + w + (k + 1)) := fun q j h => by
      show join ((Tm.ld 0 (0 : Nat) 0).val e i) ((Tm.ld 0 (0 : Nat) 1).val e i) ((Tm.ld 0 (1 : Nat) 0).val e i) ((Tm.ld 0 (1 : Nat) 1).val e i) ((16 * q + j + (k + 1)) % 64) = _
      rw [h, show (w + (k + 1)) % 64 = w + (k + 1) by omega]
      unfold join
      split
      · rw [ld 0 0 _ (by decide) (by omega)]; congr 1; omega
      · split
        · rw [ld 0 1 _ (by decide) (by omega)]; congr 1; omega
        · split
          · rw [ld 1 0 _ (by decide) (by omega)]; congr 1; omega
          · rw [ld 1 1 _ (by decide) (by omega)]; congr 1; omega
    unfold join
    split
    · exact ring 0 w (by omega)
    · exact ring 1 (w - 16) (by omega)

theorem hw_half (x : Nat → Word) (w p : Nat) (hp : p < 2) : hw x (2 * w + p) = hw (fun _ => x w) p := by
  unfold hw; rw [show (2 * w + p) / 2 = w by omega, show (2 * w + p) % 2 = p % 2 by omega]

theorem sum_val (e : Env) (i j p : Nat) (hj : j < 32) (hp : p < 2) : ∀ k, k ≤ 16 → (sumT k).val e i (2 * j + p) = firSum e (32 * i + j) p k
  | 0, _ => rd_zeros 2 (by decide) _ _ _ _ (by omega)
  | k + 1, hk => by
    show rmad (rdVal .hword {} 0 .halfFixed k (join ((Tm.fix 1 0 0).val e i) ((Tm.fix 1 0 1).val e i) ((Tm.nil).val e i) ((Tm.nil).val e i)) (2 * j + p))
      (rdVal .straight {} 1 .halfFixed 0 (join ((win k 0).val e i) ((win k 1).val e i) ((Tm.nil).val e i) ((Tm.nil).val e i)) (2 * j + p)) ((sumT k).val e i (2 * j + p)) = _
    rw [rd_hword _ (by decide) _ (by omega) _ _ (by omega), rd_straight 1 (by decide) _ (by decide) 0 (by decide) _ _ (by omega), sum_val e i j p hj hp k (by omega),
      hw_congr _ _ (join_fix e i 1 0 _ _) k (by omega), hw_half _ _ _ hp, win_val e i k j (by omega) hj]
    rfl

theorem fir_congr {e e' : Env} (j : Nat) (h0 : ∀ k, k < 16 → sample e 0 (j + k) = sample e' 0 (j + k)) (h1 : ∀ k, k < 16 → tap e k = tap e' k) : fir e j = fir e' j := by
  have : ∀ p k, k ≤ 16 → firSum e j p k = firSum e' j p k := by
    intro p k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; unfold firSum; rw [h0 k (by omega), h1 k (by omega), ih (by omega)]
  unfold fir
  rw [this 0 16 (Nat.le_refl _), this 1 16 (Nat.le_refl _)]

def kernel : Backend.LineKernel where
  source := source
  prog := text
  entry := "_own_fir16"
  pc := 0
  plan := line_plan_of% text 0
  splan := plan_of% text 0
  shape := shape
  el := fun e i j => fir e (32 * i + j)
  label := by decide +kernel
  taken := by decide +kernel
  word := fun e i j hj => (want_straight _ shape .halfFixed (by decide) (sumT 16) rfl i j hj).trans (by
    rw [show 2 * j = 2 * j + 0 from rfl, sum_val _ i j 0 hj (by decide) 16 (Nat.le_refl _), show 2 * j + 0 + 1 = 2 * j + 1 from rfl, sum_val _ i j 1 hj (by decide) 16 (Nat.le_refl _)]
    exact fir_congr _ (fun _ _ => rfl) (fun _ _ => rfl))
  sees := fun n e e' h i j hi hj => by
    have hi : i < 1 * n + 0 := hi
    refine fir_congr _ (fun k hk => ?_) (fun k hk => ?_)
    · exact h 0 _ _ _ rfl (by show (32 * i + j + k) / 32 < 1 * n + 2; omega) (Nat.mod_lt _ (by decide))
    · exact hw_congr _ _ (fun w hw => h 1 _ 0 w rfl (by show 0 < 1; decide) hw) k (by omega)
  stored := by decide +kernel
  counts := by decide +kernel
  ptrs := by decide
  small := by decide
  modes := .inl (by decide +kernel)

/-- The same function for the clause in Rattle, which prints it: word `g` of the output. -/
def formula : Backend.Formula where
  name := "fir16"
  out :=
    let g : Backend.Ix := .var 1; let k : Backend.Ix := .var 2
    let part := fun p => .fold "k" 16 .zero (.smad (.half 1 k) (.half 0 (2 * (g + k) + p)) .acc)
    .halves (part 0) (part 1)

theorem firSum_flat (e : Env) (g p : Nat) (hp : p < 2) : ∀ k, k ≤ 16 → firSum e g p k =
    Backend.folded zero (fun k s => rmad (rdH .halfFixed (hw (Backend.Formula.flat e 1) k)) (rdH .halfFixed (hw (Backend.Formula.flat e 0) (2 * (g + k) + p))) s) k
  | 0, _ => rfl
  | k + 1, hk => by
    unfold firSum Backend.folded
    rw [firSum_flat e g p hp k (by omega), hw_half _ _ _ hp]
    rw [show tap e k = hw (Backend.Formula.flat e 1) k from hw_congr _ _ (fun w hw => by
      unfold Backend.Formula.flat; rw [Nat.div_eq_of_lt hw, Nat.mod_eq_of_lt hw]) k (by omega)]
    rfl

theorem formula_ok : formula.Of kernel := fun e n g _ => by
  show fir e (32 * (g / 32) + g % 32) = _
  rw [Nat.div_add_mod]
  unfold fir
  rw [firSum_flat e g 0 (by decide) 16 (Nat.le_refl _), firSum_flat e g 1 (by decide) 16 (Nat.le_refl _)]
  rfl

/-- For `make prog KERNELS=Fir16:Fir16.kernels`. -/
def kernels : List Backend.FullKernel := [kernel.full]
end Fir16
