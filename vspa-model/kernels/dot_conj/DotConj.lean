/-
`own_dot_conj(sum, a, b, n)`: the sum of conj(a[i]) * b[i] over 2n lines of 32 complex numbers, half_fixed, in single precision (dot_conj.sx). A description, a formula, and why the
two agree; the check of the text runs in Lean's kernel (docs/PROOFS.md, "Line kernels").
-/
import VspaModel.Backend.Formula

namespace DotConj
open Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs
open Vspa.Arith.Lane (srcConv zero one cmadLane)

def source : String := include_str "dot_conj.sx"
def text : MProg := text_of% source
def A (n : Nat) : Reg := ⟨true, n⟩

/-- A half word as the arithmetic unit reads it. -/
abbrev rd16 (h : BitVec 16) : BitVec 32 := srcConv .halfFixed (h.setWidth 32)

/-- Part `p` (0 real, 1 imaginary) of the product conj(a) * b, added to `s`. `cmadLane` rounds each product and each sum to single precision. -/
def addMul (a b : Word) (p : Nat) (s : Word) : Word :=
  let x := conjLane (rd16 (a.setWidth 16)) (rd16 ((a >>> 16).setWidth 16))
  cmadLane (x (2 * p)) (rd16 (b.setWidth 16)) (x (2 * p + 1)) (rd16 ((b >>> 16).setWidth 16)) s

/-- 16 sums, as a line of words: after `n` lines, sum `j / 2` has the elements `j / 2` and `j / 2 + 16` of each line. -/
def sums (e : Env) : Nat → Nat → Word
  | 0, _ => zero
  | n + 1, j => addMul (e 0 n (j / 2 + 16)) (e 1 n (j / 2 + 16)) (j % 2) (addMul (e 0 n (j / 2)) (e 1 n (j / 2)) (j % 2) (sums e n j))

/-- The first `k` of 16 complex numbers, added up; part `p`. -/
def total (w : Nat → Word) (p : Nat) : Nat → Word
  | 0 => zero
  | k + 1 => let x := pairLane (w (2 * k)) (w (2 * k + 1)); cmadLane (x (2 * p)) one (x (2 * p + 1)) zero (total w p k)

/-- Half `h` of a line, as the arithmetic unit adds it. -/
def addT (h : Nat) (z : Tm) : Tm := .au .cmad (.rd .hlinecplx { conj := true } 0 .halfFixed (32 * h) (.ld 0 0 0) (.ld 0 0 1) .nil .nil)
  (.rd .hlinecplx {} 1 .halfFixed (32 * h) (.ld 1 0 0) (.ld 1 0 1) .nil .nil) z

/-- Half `h` of R3 with the 16 sums, and what the loop behind the kernel's has after `k` of them. -/
def part (h : Nat) : Tm := .wr .hlinecplx .single h (.acc 0)
def fold : Nat → Tm
  | 0 => .zero
  | k + 1 => .au .cmad (.rd (.perm .cbcast) {} 0 .single (4 * k) (part 0) (part 1) (part 0) (part 1)) (.rd (.perm .cplx1S1) {} 1 .single 0 .nil .nil .nil .nil) (fold k)

def shape : Shape where
  out := A 0
  bufs := [{ ptr := A 1, ahead := 4 }, { ptr := A 2, ahead := 3 }]
  unit := 2
  rest := 1
  clob := [A 0, A 1, A 2]
  sum := some (addT 1 (addT 0 (.acc 0)))
  want := (.wr .hlinecplx .single 0 (fold 16), .wr .hlinecplx .single 1 (fold 16))

theorem add_val (e : Env) (n h : Nat) (hh : h < 2) (z : Tm) (j : Nat) (hj : j < 32) :
    (addT h z).val e n (2 * j) = addMul (e 0 n (j / 2 + 16 * h)) (e 1 n (j / 2 + 16 * h)) (j % 2) (z.val e n (2 * j)) := by
  refine (if_pos (by omega)).trans ?_
  show cmadLane (rdVal .hlinecplx { conj := true } 0 .halfFixed (32 * h) (join ((Tm.ld 0 0 0).val e n) ((Tm.ld 0 0 1).val e n) (Tm.nil.val e n) (Tm.nil.val e n)) (2 * j))
    (rdVal .hlinecplx {} 1 .halfFixed (32 * h) (join ((Tm.ld 1 0 0).val e n) ((Tm.ld 1 0 1).val e n) (Tm.nil.val e n) (Tm.nil.val e n)) (2 * j))
    (rdVal .hlinecplx { conj := true } 0 .halfFixed (32 * h) (join ((Tm.ld 0 0 0).val e n) ((Tm.ld 0 0 1).val e n) (Tm.nil.val e n) (Tm.nil.val e n)) (2 * j + 1))
    (rdVal .hlinecplx {} 1 .halfFixed (32 * h) (join ((Tm.ld 1 0 0).val e n) ((Tm.ld 1 0 1).val e n) (Tm.nil.val e n) (Tm.nil.val e n)) (2 * j + 1)) _ = _
  rw [rd_hline0_conj _ (by decide) _ hh _ _ (by omega), rd_hline0_conj _ (by decide) _ hh _ _ (by omega), rd_hline1 _ (by decide) _ hh _ _ (by omega), rd_hline1 _ (by decide) _ hh _ _ (by omega)]
  rw [show 2 * j / 4 = j / 2 by omega, show (2 * j + 1) / 4 = j / 2 by omega, show 2 * j % 4 = 2 * (j % 2) by omega, show (2 * j + 1) % 4 = 2 * (j % 2) + 1 by omega,
    show 2 * j % 2 = 0 by omega, show (2 * j + 1) % 2 = 1 by omega, show 2 * (j / 2 + 16 * h) + 0 = 2 * (j / 2 + 16 * h) from rfl]
  rw [hw_congr _ _ (join_ld e n 0 0 _ _) (2 * (j / 2 + 16 * h)) (by omega), hw_congr _ _ (join_ld e n 0 0 _ _) (2 * (j / 2 + 16 * h) + 1) (by omega),
    hw_congr _ _ (join_ld e n 1 0 _ _) (2 * (j / 2 + 16 * h)) (by omega), hw_congr _ _ (join_ld e n 1 0 _ _) (2 * (j / 2 + 16 * h) + 1) (by omega), hw_even, hw_odd, hw_even, hw_odd]
  rfl

/-- The sum of the shape is that of the formula, in the lanes that `wr.hlinecplx` takes. -/
theorem acc_val (e : Env) (j : Nat) (hj : j < 32) : ∀ n, e.withSum shape.sum accB n (2 * j) = sums e n j
  | 0 => rfl
  | n + 1 => by
    show (addT 1 (addT 0 (.acc 0))).val (fun b i => if b = accB then sumV (addT 1 (addT 0 (.acc 0))) e n else e b i) n (2 * j) = _
    rw [add_val _ n 1 (by decide) _ j hj, add_val _ n 0 (by decide) _ j hj]
    show addMul (e 0 n (j / 2 + 16)) (e 1 n (j / 2 + 16)) (j % 2) (addMul (e 0 n (j / 2 + 0)) (e 1 n (j / 2 + 0)) (j % 2) (sumV (addT 1 (addT 0 (.acc 0))) e n (2 * j))) = _
    rw [show sumV (addT 1 (addT 0 (.acc 0))) e n (2 * j) = sums e n j from acc_val e j hj n]
    rfl

theorem part_val (e : Env) (n h j : Nat) (hj : 16 * h + j < 32) : (part h).val (e.withSum shape.sum) n j = sums e n (16 * h + j) := by
  show (if Vspa.Arith.Lane.Prec.single = .single then e.withSum shape.sum accB ((n : Int) + 0).toNat (2 * (16 * h + j)) else mergeHalves (conv .single (e.withSum shape.sum accB ((n : Int) + 0).toNat (2 * (2 * j)))) (conv .single (e.withSum shape.sum accB ((n : Int) + 0).toNat (2 * (2 * j + 1))))) = _
  rw [if_pos rfl, Int.add_zero, Int.toNat_natCast, acc_val e _ hj]

theorem fold_val (e : Env) (n j : Nat) (hj : j < 32) : ∀ k, k ≤ 16 → (fold k).val (e.withSum shape.sum) n (2 * j) = total (sums e n) (j % 2) k
  | 0, _ => rfl
  | k + 1, hk => by
    have line : ∀ i, i < 32 → join ((part 0).val (e.withSum shape.sum) n) ((part 1).val (e.withSum shape.sum) n) ((part 0).val (e.withSum shape.sum) n) ((part 1).val (e.withSum shape.sum) n) i = sums e n i := by
      intro i hi
      unfold join
      split
      · rw [part_val e n 0 i (by omega), Nat.mul_zero, Nat.zero_add]
      · rw [part_val e n 1 (i - 16) (by omega), show 16 * 1 + (i - 16) = i by omega]
    refine (if_pos (by omega)).trans ?_
    show cmadLane (rdVal (.perm .cbcast) {} 0 .single (4 * k) _ (2 * j)) (rdVal (.perm .cplx1S1) {} 1 .single 0 _ (2 * j)) (rdVal (.perm .cbcast) {} 0 .single (4 * k) _ (2 * j + 1))
      (rdVal (.perm .cplx1S1) {} 1 .single 0 _ (2 * j + 1)) ((fold k).val (e.withSum shape.sum) n (2 * j)) = _
    rw [rd_word k (by omega) _ _ (by omega), rd_word k (by omega) _ _ (by omega), rd_cplx1 _ _ _ _ (by omega), rd_cplx1 _ _ _ _ (by omega), if_pos (by omega), if_neg (by omega),
      line _ (by omega), line _ (by omega), fold_val e n j hj k (by omega), show 2 * j % 4 = 2 * (j % 2) by omega, show (2 * j + 1) % 4 = 2 * (j % 2) + 1 by omega]
    rfl

theorem sums_congr {e e' : Env} : ∀ n, (∀ b i w, b < 2 → i < n → w < 32 → e b i w = e' b i w) → ∀ j, j < 32 → sums e n j = sums e' n j
  | 0, _, _, _ => rfl
  | n + 1, h, j, hj => by
    unfold sums
    rw [h 0 n _ (by decide) (by omega) (by omega), h 1 n _ (by decide) (by omega) (by omega), h 0 n _ (by decide) (by omega) (by omega), h 1 n _ (by decide) (by omega) (by omega),
      sums_congr n (fun b i w hb hi hw => h b i w hb (by omega) hw) j hj]

theorem total_congr {w w' : Nat → Word} (p : Nat) : ∀ k, (∀ i, i < 2 * k → w i = w' i) → total w p k = total w' p k
  | 0, _ => rfl
  | k + 1, h => by
    unfold total
    rw [h _ (by omega), h _ (by omega), total_congr p k (fun i hi => h i (by omega))]

/-- Word `j` of the output line for `n` lines of input: 16 times the sum, real part first. -/
def sum (e : Env) (n j : Nat) : Word := total (sums e n) (j % 2) 16

def kernel : Backend.LineKernel where
  source := source
  prog := text
  entry := "_own_dot_conj"
  pc := 0
  plan := line_plan_of% text 0
  splan := plan_of% text 0
  shape := shape
  el := sum
  label := by decide +kernel
  taken := by decide +kernel
  word := fun e i j hj => (want_single _ shape (fold 16) rfl i j hj).trans (fold_val e i j hj 16 (Nat.le_refl _))
  sees := fun n e e' h i j _ hj => by
    refine total_congr _ _ fun w hw => sums_congr _ (fun b i w hb hi hw => ?_) w (by omega)
    have hi : i < 2 * n := hi
    match b, hb with
    | 0, _ => exact h 0 _ i w rfl (by show i < 2 * n + 4; omega) hw
    | 1, _ => exact h 1 _ i w rfl (by show i < 2 * n + 3; omega) hw
  stored := by decide +kernel
  counts := by decide +kernel
  ptrs := by decide
  small := by decide
  modes := .inl (by decide +kernel)

/-- The same function for the clause in Rattle, which prints it: word `g` of the output. `sum p k lines` is part `p` of sum `k` of 16 after `lines` lines, with the words `k` and
`k + 16` of each. -/
def formula : Backend.Formula where
  name := "dot_conj"
  fns := [{
    name := "sum"
    params := ["p", "k", "lines"]
    body :=
      let p : Backend.Ix := .var 0; let k : Backend.Ix := .var 1; let l : Backend.Ix := .var 3
      let ar := fun i => .half 0 (2 * i); let ai := fun i => .half 0 (2 * i + 1)
      let br := fun i => .half 1 (2 * i); let bi := fun i => .half 1 (2 * i + 1)
      let i : Backend.Ix := 32 * l + k
      .ifZero p
        (.fold "l" (.var 2) .zero (.cmad (ar (i + 16)) (br (i + 16)) (ai (i + 16)) (bi (i + 16)) (.cmad (ar i) (br i) (ai i) (bi i) .acc)))
        (.fold "l" (.var 2) .zero (.cmad (.neg (ai (i + 16))) (br (i + 16)) (ar (i + 16)) (bi (i + 16)) (.cmad (.neg (ai i)) (br i) (ar i) (bi i) .acc))) }]
  out :=
    let n : Backend.Ix := .var 0; let g : Backend.Ix := .var 1; let k : Backend.Ix := .var 2
    let re := .call 0 [0, k, 2 * n]; let im := .call 0 [1, k, 2 * n]
    .single (.fold "k" 16 .zero (.ifZero (g % 2) (.cmad re .one (.neg im) .zero .acc) (.cmad im .one re .zero .acc)))

/-- `sum p k lines` of the formula. -/
def sumF (e : Env) (p k lines : Nat) : Word := Backend.Formula.fnsOf (Backend.Formula.flat e) (fun _ _ => zero) 0 formula.fns 0 [p, k, lines]

theorem add_flat (e : Env) (l w p : Nat) (hw' : w < 32) (hp : p < 2) (s : Word) :
    (if p = 0 then cmadLane (rd16 (hw (Backend.Formula.flat e 0) (2 * (32 * l + w)))) (rd16 (hw (Backend.Formula.flat e 1) (2 * (32 * l + w))))
        (rd16 (hw (Backend.Formula.flat e 0) (2 * (32 * l + w) + 1))) (rd16 (hw (Backend.Formula.flat e 1) (2 * (32 * l + w) + 1))) s
      else cmadLane (rd16 (hw (Backend.Formula.flat e 0) (2 * (32 * l + w) + 1)) ^^^ 0x80000000#32) (rd16 (hw (Backend.Formula.flat e 1) (2 * (32 * l + w))))
        (rd16 (hw (Backend.Formula.flat e 0) (2 * (32 * l + w)))) (rd16 (hw (Backend.Formula.flat e 1) (2 * (32 * l + w) + 1))) s) = addMul (e 0 l w) (e 1 l w) p s := by
  have h : ∀ b, Backend.Formula.flat e b (32 * l + w) = e b l w := fun b => by
    unfold Backend.Formula.flat; rw [show (32 * l + w) / 32 = l by omega, show (32 * l + w) % 32 = w by omega]
  rw [hw_even, hw_odd, hw_even, hw_odd, h, h]
  obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
  · rfl
  · rfl

theorem sums_flat (e : Env) (p k : Nat) (hp : p < 2) (hk : k < 16) : ∀ n, sums e n (2 * k + p) = sumF e p k n
  | 0 => by obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
            all_goals rfl
  | n + 1 => by
    unfold sums
    rw [sums_flat e p k hp hk n, show (2 * k + p) / 2 = k by omega, show (2 * k + p) % 2 = p by omega, ← add_flat e n (k + 16) p (by omega) hp, ← add_flat e n k p (by omega) hp]
    obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    · rfl
    · rfl

theorem total_flat (e : Env) (p n : Nat) (hp : p < 2) : ∀ k, k ≤ 16 → total (sums e n) p k =
    Backend.folded zero (fun k s => if p = 0 then cmadLane (sumF e 0 k n) one (sumF e 1 k n ^^^ 0x80000000#32) zero s else cmadLane (sumF e 1 k n) one (sumF e 0 k n) zero s) k
  | 0, _ => rfl
  | k + 1, hk => by
    unfold total Backend.folded
    rw [total_flat e p n hp k (by omega), show 2 * k = 2 * k + 0 from rfl, sums_flat e 0 k (by decide) (by omega), show 2 * k + 0 + 1 = 2 * k + 1 from rfl, sums_flat e 1 k (by decide) (by omega)]
    obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    · rfl
    · rfl

theorem formula_ok : formula.Of kernel := fun e n g hg => by
  have hg : g < 32 * (0 * n + 1) := hg
  show total (sums e (2 * n)) (g % 32 % 2) 16 = _
  rw [show g % 32 % 2 = g % 2 by omega, total_flat e (g % 2) (2 * n) (by omega) 16 (Nat.le_refl _)]
  rfl

/-- For `make prog KERNELS=DotConj:DotConj.kernels`. -/
def kernels : List Backend.FullKernel := [kernel.full]
end DotConj
