/-
`own_lag16(c, a, b, n)`: c[i] = conj(a[i]) * b[i + 16] for n lines of 32 complex numbers, half_fixed (lag16.sx). A description, a formula for an element, and why the two agree;
the check of the text runs in Lean's kernel (docs/PROOFS.md, "Line kernels").
-/
import VspaModel.Backend.Formula

namespace Lag16
open Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs
open Vspa.Arith.Lane (srcConv zero cmadLane)

def source : String := include_str "lag16.sx"
def text : MProg := text_of% source
def A (n : Nat) : Reg := ⟨true, n⟩

/-- A half word as the arithmetic unit reads it. -/
abbrev rd16 (h : BitVec 16) : BitVec 32 := srcConv .halfFixed (h.setWidth 32)

/-- One element, real part in the low half word: (ar br + ai bi, ar bi - ai br). `conjLane` puts the sign on ai; `cmadLane` rounds each product and each sum to single precision, and `conv`
makes a half word of it, cut off towards zero and at most the largest value. -/
def cmulWord (a b : Word) : Word :=
  let x := conjLane (rd16 (a.setWidth 16)) (rd16 ((a >>> 16).setWidth 16))
  let br := rd16 (b.setWidth 16); let bi := rd16 ((b >>> 16).setWidth 16)
  mergeHalves (conv .halfFixed (cmadLane (x 0) br (x 1) bi zero)) (conv .halfFixed (cmadLane (x 2) br (x 3) bi zero))

/-- Word `k` of input `b`, over the borders of lines. -/
def at_ (e : Env) (b k : Nat) : Word := e b (k / 32) (k % 32)

/-- The product for the lower (`h = 0`) or the upper half of a line: `b` comes from the other half, for the upper one from the next line. -/
def value (h : Nat) : Tm := .au .cmad (.rd .hlinecplx { conj := true } 0 .halfFixed (32 * h) (.ld 0 0 0) (.ld 0 0 1) .nil .nil)
  (.rd .hlinecplx {} 1 .halfFixed (32 * (1 - h)) (.ld 1 h 0) (.ld 1 h 1) .nil .nil) (.rd .zeros {} 2 .halfFixed 0 .nil .nil .nil .nil)
def shape : Shape := { out := A 0, bufs := [{ ptr := A 1, ahead := 4 }, { ptr := A 2, ahead := 4 }], clob := [A 0, A 1, A 2], want := (.wr .hlinecplx .halfFixed 0 (value 0), .wr .hlinecplx .halfFixed 0 (value 1)) }

theorem word (e : Env) (i j : Nat) (hj : j < 32) : wantW e shape i j = cmulWord (e 0 i j) (at_ e 1 (32 * i + j + 16)) := by
  rw [want_hline e shape .halfFixed (by decide) value rfl i j hj]
  have hh : j / 16 < 2 := by omega
  have hb : ∀ q, q < 2 → hw (join ((Tm.ld 1 (j / 16 : Nat) 0).val e i) ((Tm.ld 1 (j / 16 : Nat) 1).val e i) (Tm.nil.val e i) (Tm.nil.val e i)) (2 * (j % 16 + 16 * (1 - j / 16)) + q) =
      hw (fun _ => at_ e 1 (32 * i + j + 16)) q := by
    intro q hq
    rw [hw_congr _ _ (join_ld e i 1 (j / 16 : Nat) _ _) _ (by omega)]
    unfold hw
    rw [show (2 * (j % 16 + 16 * (1 - j / 16)) + q) / 2 = j % 16 + 16 * (1 - j / 16) by omega, show (2 * (j % 16 + 16 * (1 - j / 16)) + q) % 2 = q % 2 by omega]
    unfold at_
    rw [show ((i : Int) + ((j / 16 : Nat) : Int)).toNat = (32 * i + j + 16) / 32 by omega, show j % 16 + 16 * (1 - j / 16) = (32 * i + j + 16) % 32 by omega]
  have h : ∀ l, l % 2 = 0 → l < 4 → (value (j / 16)).val e i (4 * (j % 16) + l) = cmadLane (conjLane (rd16 (hw (e 0 i) (2 * j))) (rd16 (hw (e 0 i) (2 * j + 1))) l) (rd16 (hw (fun _ => at_ e 1 (32 * i + j + 16)) 0))
      (conjLane (rd16 (hw (e 0 i) (2 * j))) (rd16 (hw (e 0 i) (2 * j + 1))) (l + 1)) (rd16 (hw (fun _ => at_ e 1 (32 * i + j + 16)) 1)) zero := by
    intro l h2 hl
    refine (if_pos (by omega)).trans ?_
    show cmadLane (rdVal .hlinecplx { conj := true } 0 .halfFixed (32 * (j / 16)) (join ((Tm.ld 0 0 0).val e i) ((Tm.ld 0 0 1).val e i) (Tm.nil.val e i) (Tm.nil.val e i)) (4 * (j % 16) + l))
      (rdVal .hlinecplx {} 1 .halfFixed (32 * (1 - j / 16)) (join ((Tm.ld 1 (j / 16 : Nat) 0).val e i) ((Tm.ld 1 (j / 16 : Nat) 1).val e i) (Tm.nil.val e i) (Tm.nil.val e i)) (4 * (j % 16) + l))
      (rdVal .hlinecplx { conj := true } 0 .halfFixed (32 * (j / 16)) (join ((Tm.ld 0 0 0).val e i) ((Tm.ld 0 0 1).val e i) (Tm.nil.val e i) (Tm.nil.val e i)) (4 * (j % 16) + l + 1))
      (rdVal .hlinecplx {} 1 .halfFixed (32 * (1 - j / 16)) (join ((Tm.ld 1 (j / 16 : Nat) 0).val e i) ((Tm.ld 1 (j / 16 : Nat) 1).val e i) (Tm.nil.val e i) (Tm.nil.val e i)) (4 * (j % 16) + l + 1)) (rdVal .zeros {} 2 .halfFixed 0 _ _) = _
    rw [rd_hline0_conj _ (by decide) _ hh _ _ (by omega), rd_hline0_conj _ (by decide) _ hh _ _ (by omega), rd_hline1 _ (by decide) _ (by omega) _ _ (by omega), rd_hline1 _ (by decide) _ (by omega) _ _ (by omega),
      rd_zeros 2 (by decide) _ _ _ _ (by omega)]
    rw [show (4 * (j % 16) + l) / 4 = j % 16 by omega, show (4 * (j % 16) + l + 1) / 4 = j % 16 by omega, show (4 * (j % 16) + l) % 4 = l by omega,
      show (4 * (j % 16) + l + 1) % 4 = l + 1 by omega, show (4 * (j % 16) + l) % 2 = 0 by omega, show (4 * (j % 16) + l + 1) % 2 = 1 by omega, hb 0 (by omega), hb 1 (by omega),
      show j % 16 + 16 * (j / 16) = j by omega]
    rw [hw_congr _ _ (join_ld e i 0 0 _ _) (2 * j) (by omega), hw_congr _ _ (join_ld e i 0 0 _ _) (2 * j + 1) (by omega)]
    rfl
  have h0 := h 0 rfl (by omega)
  rw [Nat.add_zero] at h0
  rw [h0, h 2 rfl (by omega), hw_even, hw_odd]
  rfl

def kernel : Backend.LineKernel where
  source := source
  prog := text
  entry := "_own_lag16"
  pc := 0
  plan := line_plan_of% text 0
  splan := plan_of% text 0
  shape := shape
  el e i j := cmulWord (e 0 i j) (at_ e 1 (32 * i + j + 16))
  label := by decide +kernel
  taken := by decide +kernel
  word := fun e => word (e.withSum none)
  sees := fun n e e' h i j hi hj => by
    have hi : i < 1 * n + 0 := hi
    show cmulWord (e 0 i j) (e 1 _ _) = cmulWord (e' 0 i j) (e' 1 _ _)
    rw [h 0 _ i j rfl (by show i < 1 * n + 4; omega) hj, h 1 _ _ _ rfl (by show (32 * i + j + 16) / 32 < 1 * n + 4; omega) (Nat.mod_lt _ (by decide))]
  stored := by decide +kernel
  counts := by decide +kernel
  ptrs := by decide
  small := by decide
  modes := .inl (by decide +kernel)

/-- The same function for the clause in Rattle, which prints it: word `g` of the output. -/
def formula : Backend.Formula where
  name := "lag16"
  out :=
    let g : Backend.Ix := .var 1
    let ar := .half 0 (2 * g); let ai := .half 0 (2 * g + 1)
    let br := .half 1 (2 * (g + 16)); let bi := .half 1 (2 * (g + 16) + 1)
    .halves (.cmad ar br ai bi .zero) (.cmad (.neg ai) br ar bi .zero)

theorem formula_ok : formula.Of kernel := fun e n g _ => by
  show cmulWord (e 0 (g / 32) (g % 32)) (at_ e 1 (32 * (g / 32) + g % 32 + 16)) = _
  rw [Nat.div_add_mod]
  simp only [Backend.Formula.word, formula, Backend.Formula.fnsOf, Backend.Fx.eval, Backend.Ix.eval_add, Backend.Ix.eval_mul, Backend.Ix.eval_num, Backend.Ix.eval, List.cons_append,
    List.nil_append, List.getD_cons_succ, List.getD_cons_zero, hw_even, hw_odd]
  rfl

/-- For `make prog KERNELS=Lag16:Lag16.kernels`. -/
def kernels : List Backend.FullKernel := [kernel.full]
end Lag16
