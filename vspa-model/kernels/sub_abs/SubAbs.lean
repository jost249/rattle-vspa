/-
`own_sub_abs(c, a, b, n)`: c[i] = b[i] - |a[i]| for the 64 n half_fixed numbers of n lines (sub_abs.sx).
A description, a formula for an element, and why the two agree; the check of the text runs in Lean's kernel (docs/PROOFS.md, "Line kernels").
-/
import VspaModel.Backend.Formula

namespace SubAbs
open Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs
open Vspa.Arith.Lane (zero one rmad)

def source : String := include_str "sub_abs.sx"
def text : MProg := text_of% source
def A (n : Nat) : Reg := ⟨true, n⟩

/-- One number: `-|a| * 1 + b`, in single precision, and `conv` makes a half word of it, cut off towards zero and at most the largest value. -/
def subHalf (a b : BitVec 16) : BitVec 16 := conv .halfFixed (rmad ((rdH .halfFixed a &&& 0x7fffffff#32) ^^^ 0x80000000#32) one (rdH .halfFixed b))
/-- Two of them, as a word has them. -/
def subWord (a b : Word) : Word := mergeHalves (subHalf (a.setWidth 16) (b.setWidth 16)) (subHalf ((a >>> 16).setWidth 16) ((b >>> 16).setWidth 16))

def value : Tm := .au .rmad (.rd .straight { abs := true, chs := true } 0 .halfFixed 0 (.ld 0 0 0) (.ld 0 0 1) .nil .nil) (.rd .real1 {} 1 .halfFixed 0 .nil .nil .nil .nil)
  (.rd .straight {} 2 .halfFixed 0 (.ld 1 0 0) (.ld 1 0 1) .nil .nil)
def shape : Shape := { out := A 0, bufs := [{ ptr := A 1, ahead := 4 }, { ptr := A 2, ahead := 4 }], clob := [A 0, A 1, A 2], want := (.wr .straight .halfFixed 0 value, .wr .straight .halfFixed 1 value) }

/-- `S0abs` with `S0chs`: every number with a minus. -/
theorem rd_minus_abs (w : Nat → Word) (i : Nat) (hi : i < 64) :
    rdVal .straight { abs := true, chs := true } 0 .halfFixed 0 w i = (rdH .halfFixed (hw w i) &&& 0x7fffffff#32) ^^^ 0x80000000#32 := by
  unfold rdH
  rw [← tc_half .halfFixed (by decide) w i hi]
  unfold rdVal readPort lineHalves
  exact arr_get 64 i hi _

theorem word (e : Env) (i j : Nat) (hj : j < 32) : wantW e shape i j = subWord (e 0 i j) (e 1 i j) := by
  rw [want_straight e shape .halfFixed (by decide) value rfl i j hj]
  have h : ∀ n, n < 64 → value.val e i n = rmad ((rdH .halfFixed (hw (e 0 i) n) &&& 0x7fffffff#32) ^^^ 0x80000000#32) one (rdH .halfFixed (hw (e 1 i) n)) := by
    intro n hn
    show rmad (rdVal _ _ _ _ _ _ n) (rdVal _ _ _ _ _ _ n) (rdVal _ _ _ _ _ _ n) = _
    rw [rd_minus_abs _ n hn, rd_real1 1 (by decide) _ _ _ n hn, rd_straight 2 (by decide) _ (by decide) 0 (by decide) _ n hn,
      hw_congr _ _ (join_ld e i 0 0 _ _) n hn, hw_congr _ _ (join_ld e i 1 0 _ _) n hn]
    rfl
  rw [h _ (by omega), h _ (by omega), hw_even, hw_odd, hw_even, hw_odd]
  rfl

def kernel : Backend.LineKernel where
  source := source
  prog := text
  entry := "_own_sub_abs"
  pc := 0
  plan := line_plan_of% text 0
  splan := plan_of% text 0
  shape := shape
  el e i j := subWord (e 0 i j) (e 1 i j)
  label := by decide +kernel
  taken := by decide +kernel
  word := fun e => word (e.withSum none)
  sees := fun n e e' h i j hi hj => by
    show subWord (e 0 i j) (e 1 i j) = subWord (e' 0 i j) (e' 1 i j)
    rw [h 0 _ i j rfl (by show i < 1 * n + 4; have : i < 1 * n + 0 := hi; omega) hj, h 1 _ i j rfl (by show i < 1 * n + 4; have : i < 1 * n + 0 := hi; omega) hj]
  stored := by decide +kernel
  counts := by decide +kernel
  ptrs := by decide
  small := by decide
  modes := .inl (by decide +kernel)

/-- The same function for the clause in Rattle, which prints it: word `g` of the output. -/
def formula : Backend.Formula where
  name := "sub_abs"
  out :=
    let g : Backend.Ix := .var 1
    let part := fun i => .smad (.neg (.abs (.half 0 i))) .one (.half 1 i)
    .halves (part (2 * g)) (part (2 * g + 1))

theorem formula_ok : formula.Of kernel := fun e n g _ => by
  show subWord (e 0 (g / 32) (g % 32)) (e 1 (g / 32) (g % 32)) = _
  simp only [Backend.Formula.word, formula, Backend.Formula.fnsOf, Backend.Fx.eval, Backend.Ix.eval_add, Backend.Ix.eval_mul, Backend.Ix.eval_num, Backend.Ix.eval, List.cons_append,
    List.nil_append, List.getD_cons_succ, List.getD_cons_zero, hw_even, hw_odd]
  rfl

/-- For `make prog KERNELS=SubAbs:SubAbs.kernels`. -/
def kernels : List Backend.FullKernel := [kernel.full]
end SubAbs
