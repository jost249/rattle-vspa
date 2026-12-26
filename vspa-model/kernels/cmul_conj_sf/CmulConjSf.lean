/-
`own_cmul_conj_sf(y, h, f, n)`: y[i] = conj(h[i]) * f[i] for 32 n complex numbers, h and f in single precision, y in half_fixed (cmul_conj_sf.sx). A description, a formula for an element, and why
the two agree; the check of the text runs in Lean's kernel (docs/PROOFS.md, "Line kernels").
-/
import VspaModel.Backend.Formula

namespace CmulConjSf
open Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs
open Vspa.Arith.Lane (zero cmadLane)

def source : String := include_str "cmul_conj_sf.sx"
def text : MProg := text_of% source
def A (n : Nat) : Reg := ⟨true, n⟩

/-- One element, real part in the low half word: (hr fr + hi fi, hr fi - hi fr). `cmadLane` rounds each product and each sum to single precision, and `conv` makes a half word of it, cut off
towards zero and at most the largest value. -/
def sfWord (hr hi fr fi : Word) : Word :=
  mergeHalves (conv .halfFixed (cmadLane hr fr hi fi zero)) (conv .halfFixed (cmadLane (hi ^^^ 0x80000000#32) fr hr fi zero))

/-- The 16 products of line `h` of a round. -/
def value (h : Nat) : Tm := .au .cmad (.rd .hlinecplx { conj := true } 0 .single 0 (.ld 0 h 0) (.ld 0 h 1) .nil .nil)
  (.rd .hlinecplx {} 1 .single 0 (.ld 1 h 0) (.ld 1 h 1) .nil .nil) (.rd .zeros {} 2 .single 0 .nil .nil .nil .nil)
def shape : Shape where
  out := A 0
  bufs := [{ ptr := A 1, ahead := 4 }, { ptr := A 2, ahead := 4 }]
  unit := 2
  clob := [A 0, A 1, A 2]
  want := (.nil, .nil)
  outs := [(.wr .hlinecplx .halfFixed 0 (value 0), .wr .hlinecplx .halfFixed 0 (value 1))]

def plan : Walk.Plan := line_plan_of% text 0
theorem taken : accepts text.code text.loopEnd plan 0 shape = true := by decide +kernel

/-- Word `j` of line `i` of the output. -/
def out (h f : Nat → Nat → Word) (i j : Nat) : Word :=
  sfWord (h (2 * i + j / 16) (2 * (j % 16))) (h (2 * i + j / 16) (2 * (j % 16) + 1)) (f (2 * i + j / 16) (2 * (j % 16))) (f (2 * i + j / 16) (2 * (j % 16) + 1))

theorem word (e : Env) (i j : Nat) (hj : j < 32) : wantW e shape i j = out (e 0) (e 1) i j := by
  have hh : j / 16 < 2 := by omega
  have v : ∀ l, l % 2 = 0 → l < 4 → (value (j / 16)).val e ((2 * i : Nat) : Int) (4 * (j % 16) + l) =
      cmadLane (conjLane (e 0 (2 * i + j / 16) (2 * (j % 16))) (e 0 (2 * i + j / 16) (2 * (j % 16) + 1)) l) (e 1 (2 * i + j / 16) (2 * (j % 16)))
        (conjLane (e 0 (2 * i + j / 16) (2 * (j % 16))) (e 0 (2 * i + j / 16) (2 * (j % 16) + 1)) (l + 1)) (e 1 (2 * i + j / 16) (2 * (j % 16) + 1)) zero := by
    intro l h2 hl
    refine (if_pos (by omega)).trans ?_
    have s0 : ∀ m, m < 4 → (Tm.rd .hlinecplx { conj := true } 0 .single 0 (.ld 0 (j / 16 : Nat) 0) (.ld 0 (j / 16 : Nat) 1) .nil .nil).val e ((2 * i : Nat) : Int) (4 * (j % 16) + m) =
        conjLane (e 0 (2 * i + j / 16) (2 * (j % 16))) (e 0 (2 * i + j / 16) (2 * (j % 16) + 1)) m := fun m hm => by
      refine (rd_hline0_conj1 _ _ (by omega)).trans ?_
      rw [show (4 * (j % 16) + m) / 4 = j % 16 by omega, show (4 * (j % 16) + m) % 4 = m by omega]
      rw [join_ld _ _ _ _ _ _ _ (by omega), join_ld _ _ _ _ _ _ _ (by omega), show (((2 * i : Nat) : Int) + ((j / 16 : Nat) : Int)).toNat = 2 * i + j / 16 by omega]
    have s1 : ∀ m, m < 4 → (Tm.rd .hlinecplx {} 1 .single 0 (.ld 1 (j / 16 : Nat) 0) (.ld 1 (j / 16 : Nat) 1) .nil .nil).val e ((2 * i : Nat) : Int) (4 * (j % 16) + m) =
        e 1 (2 * i + j / 16) (2 * (j % 16) + m % 2) := fun m hm => by
      refine (rd_hline_s 0 (by decide) _ _ (by omega)).trans ?_
      rw [show (4 * (j % 16) + m) / 4 = j % 16 by omega, show (4 * (j % 16) + m) % 2 = m % 2 by omega]
      rw [join_ld _ _ _ _ _ _ _ (by omega), show (((2 * i : Nat) : Int) + ((j / 16 : Nat) : Int)).toNat = 2 * i + j / 16 by omega]
    have s2 : (Tm.rd .zeros {} 2 .single 0 .nil .nil .nil .nil).val e ((2 * i : Nat) : Int) (4 * (j % 16) + l) = zero := rd_zeros 2 (by decide) _ _ _ _ (by omega)
    have a := s0 l hl; have b := s0 (l + 1) (by omega); have c := s1 l hl; have d := s1 (l + 1) (by omega)
    rw [h2, Nat.add_zero] at c
    rw [show (l + 1) % 2 = 1 by omega] at d
    refine Eq.trans ?_ (congr (congr (congr (congr (congrArg cmadLane a) c) b) d) s2)
    rfl
  have L : wantW e shape i j = mergeHalves (conv .halfFixed ((value (j / 16)).val e ((2 * i : Nat) : Int) (4 * (j % 16)))) (conv .halfFixed ((value (j / 16)).val e ((2 * i : Nat) : Int) (4 * (j % 16) + 2))) := by
    unfold wantW
    rw [show shape.many = true from rfl, show shape.outU = 1 from rfl, show shape.unit = 2 from rfl, Nat.mod_one, Nat.div_one]
    simp only [if_true]
    show (if j < 16 then wrVal .hlinecplx .halfFixed 0 ((value 0).val e _) j else wrVal .hlinecplx .halfFixed 0 ((value 1).val e _) (j - 16)) = _
    dsimp only [wrVal]
    have hp : ¬ Vspa.Arith.Lane.Prec.halfFixed = .single := by decide
    rw [if_neg hp, if_neg hp]
    split
    · rw [show j / 16 = 0 by omega, show 2 * (2 * j) = 4 * (j % 16) by omega, show 2 * (2 * j + 1) = 4 * (j % 16) + 2 by omega]
    · rw [show j / 16 = 1 by omega, show 2 * (2 * (j - 16)) = 4 * (j % 16) by omega, show 2 * (2 * (j - 16) + 1) = 4 * (j % 16) + 2 by omega]
  have h0 := v 0 rfl (by omega)
  rw [Nat.add_zero] at h0
  rw [L, h0, v 2 rfl (by omega)]
  rfl

def kernel : Backend.LineKernel where
  source := source
  prog := text
  entry := "_own_cmul_conj_sf"
  pc := 0
  plan := plan
  splan := plan_of% text 0
  shape := shape
  el e := out (e 0) (e 1)
  label := by decide +kernel
  taken := taken
  word := fun e => word (e.withSum none)
  sees := fun n e e' h i j hi hj => by
    have hi : i < 1 * n + 0 := hi
    have g : ∀ b, b < 2 → ∀ w, w < 32 → e b (2 * i + j / 16) w = e' b (2 * i + j / 16) w := fun b hb w hw => by
      match b, hb with
      | 0, _ | 1, _ => exact h _ _ _ w rfl (by show _ < 2 * n + 4; omega) hw
    show out (e 0) (e 1) i j = out (e' 0) (e' 1) i j
    unfold out
    rw [g 0 (by decide) _ (by omega), g 0 (by decide) _ (by omega), g 1 (by decide) _ (by omega), g 1 (by decide) _ (by omega)]
  stored := by decide +kernel
  counts := by decide +kernel
  ptrs := by decide
  small := by decide
  modes := .inl (by decide +kernel)

/-- The same function for the clause in Rattle, which prints it: word `g` of the output. -/
def formula : Backend.Formula where
  name := "cmul_conj_sf"
  inputs := ["h", "f"]
  out :=
    let g : Backend.Ix := .var 1
    let hr := .word 0 (2 * g); let hi := .word 0 (2 * g + 1)
    let fr := .word 1 (2 * g); let fi := .word 1 (2 * g + 1)
    .halves (.cmad hr fr hi fi .zero) (.cmad (.neg hi) fr hr fi .zero)

theorem formula_ok : formula.Of kernel := fun e n g _ => by
  show out (e 0) (e 1) (g / 32) (g % 32) = _
  have a : 2 * g / 32 = 2 * (g / 32) + g % 32 / 16 := by omega
  have b : 2 * g % 32 = 2 * (g % 32 % 16) := by omega
  have c : (2 * g + 1) / 32 = 2 * (g / 32) + g % 32 / 16 := by omega
  have d : (2 * g + 1) % 32 = 2 * (g % 32 % 16) + 1 := by omega
  simp only [Backend.Formula.word, formula, Backend.Fx.eval, Backend.Ix.eval, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Backend.Formula.flat, a, b, c, d]
  rfl

/-- For `make prog KERNELS=CmulConjSf:CmulConjSf.kernels`. -/
def kernels : List Backend.FullKernel := [kernel.full]
end CmulConjSf
