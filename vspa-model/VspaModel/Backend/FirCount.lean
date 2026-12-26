/-
The filter of FirKernel.lean with the number of taps as an argument, `void f(y, x, h, n, t)`: a `CountKernel` from the runs of the checks for each `t`.
-/
import VspaModel.Backend.CountKernel
import VspaModel.Backend.FirKernel
import VspaModel.Backend.Formula

namespace Vspa.Backend.Fir
open Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs
open Vspa.Arith.Lane (zero rmad)

/-- The second count. -/
def G1 : Reg := ⟨false, 1⟩

/-- What Lean runs for the count `t`, on the text with `t` in its first bundle. -/
def checks (prog : MProg) (pc a : Nat) (back : Int) (plan splan : Walk.Plan) (t : Nat) : Bool :=
  let q := withCount prog pc G1 back t
  accepts q.code q.loopEnd plan pc (shape t a [G1]) && Walk.okAreas q.code q.loopEnd splan pc [⟨⟨true, 0⟩, true, 0, 2⟩] && Modes.keeps q.code &&
    (Walk.okSteps q.code q.loopEnd plan pc (shape t a [G1]).reaches && (shape t a [G1]).allUsed)

/-- `checks`, one run at a time: together they take twice the memory. -/
theorem checks_of {prog : MProg} {pc a : Nat} {back : Int} {plan splan : Walk.Plan} {t : Nat}
    (h1 : accepts (withCount prog pc G1 back t).code (withCount prog pc G1 back t).loopEnd plan pc (shape t a [G1]) = true)
    (h2 : Walk.okAreas (withCount prog pc G1 back t).code (withCount prog pc G1 back t).loopEnd splan pc [⟨⟨true, 0⟩, true, 0, 2⟩] = true)
    (h3 : Modes.keeps (withCount prog pc G1 back t).code = true)
    (h4 : (Walk.okSteps (withCount prog pc G1 back t).code (withCount prog pc G1 back t).loopEnd plan pc (shape t a [G1]).reaches && (shape t a [G1]).allUsed) = true) :
    checks prog pc a back plan splan t = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h1, h2⟩, h3⟩, h4⟩

/-- The kernel of a text for `lo` to `hi` taps. `y`, `x`, `h` are in `a0`, `a1`, `a2`, the rounds of two lines in `g0`, the taps in `g1`. -/
def countKernel (lo hi a : Nat) (back : Int) (hT : lo ≤ hi ∧ hi ≤ 33) (ha : 2 ≤ a) (source : String) (prog : MProg) (entry : String) (pc : Nat) (plan splan : Walk.Plan)
    (label : prog.labels.lookup entry = some pc)
    (first : prog.code[pc]? = some (takes ⟨false, 1⟩ back (.reg ⟨false, 1⟩)))
    (counts : plan.count = some ⟨false, 0⟩ ∧ splan.count = some ⟨false, 0⟩)
    (small : 2 * 65536 + a ≤ 2 ^ 24)
    (modes : Modes.keeps prog.code = true)
    (ok : ∀ t, lo ≤ t → t ≤ hi → checks prog pc a back plan splan t = true) : CountKernel where
  source := source
  prog := prog
  entry := entry
  pc := pc
  lo := lo
  hi := hi
  back := back
  frame := shape 0 a [G1]
  el := fun t e i j => fir t e (32 * i + j)
  label := label
  first := first
  modes := modes
  range := ⟨hT.1, Nat.lt_of_le_of_lt hT.2 (by decide)⟩
  line := fun t h h' =>
    have c := Bool.and_eq_true_iff.mp (ok t h h')
    have c1 := Bool.and_eq_true_iff.mp c.1
    have c2 := Bool.and_eq_true_iff.mp c1.1
    kernel t a [G1] (Nat.le_trans h' hT.2) ha source (withCount prog pc G1 back t) entry pc plan splan label c2.1 c2.2 counts small rfl c1.2 c.2
  text := fun _ _ _ => rfl
  place := fun _ _ _ => ⟨rfl, rfl⟩
  shapes := fun t _ _ => ⟨(shape t a [G1]).want, rfl⟩
  means := fun _ _ _ => rfl

/-! ## The formula, printed for Rattle -/

/-- One function for all numbers of taps: `t` is its argument behind `n`. -/
def formula (name : String) : Formula where
  name := name
  params := ["n", "t"]
  out :=
    let t : Ix := .var 1; let g : Ix := .var 2; let k : Ix := .var 3
    let part := fun p => .fold "k" t .zero (.smad (.half 1 k) (.half 0 (2 * (g + k) + p)) .acc)
    .halves (part 0) (part 1)

theorem firSum_flat (e : Env) (g p : Nat) (hp : p < 2) : ∀ k, k ≤ 33 → firSum e g p k =
    folded zero (fun k s => rmad (rdH .halfFixed (hw (Formula.flat e 1) k)) (rdH .halfFixed (hw (Formula.flat e 0) (2 * (g + k) + p))) s) k
  | 0, _ => rfl
  | k + 1, hk => by
    unfold firSum folded
    rw [firSum_flat e g p hp k (by omega), hw_half _ _ _ hp]
    rw [show tap e k = hw (Formula.flat e 1) k from hw_congr _ _ (fun w hw => by unfold Formula.flat; rw [Nat.div_eq_of_lt hw, Nat.mod_eq_of_lt hw]) k (by omega)]
    rfl

theorem fir_word (name : String) (T n g : Nat) (hT : T ≤ 33) (e : Env) : fir T e g = (formula name).word (Formula.flat e) [n, T] g := by
  unfold fir
  rw [firSum_flat e g 0 (by decide) T hT, firSum_flat e g 1 (by decide) T hT]
  rfl

/-- A kernel of this file or of FirKernel.lean computes the formula, with its number of taps. -/
theorem formula_ok (name : String) {k : LineKernel} {T : Nat} (hT : T ≤ 33) (hs : k.shape.sum = none) (he : k.el = fun e i j => fir T e (32 * i + j)) : (formula name).Of k [T] := fun e n g _ => by
  have ha : k.shape.at n (g / 32) = g / 32 := by unfold Lines.Shape.at; rw [hs]; rfl
  rw [he, ha]
  show fir T e (32 * (g / 32) + g % 32) = _
  rw [Nat.div_add_mod]
  exact fir_word name T n g hT e

/-- The formula of a kernel for `T` taps alone (`kernels/fir/gen.py`): `formula` with the number in place of the argument. -/
def fixedFormula (name : String) (T : Nat) : Formula where
  name := name
  out :=
    let g : Ix := .var 1; let k : Ix := .var 2
    let part := fun p => .fold "k" (.num T) .zero (.smad (.half 1 k) (.half 0 (2 * (g + k) + p)) .acc)
    .halves (part 0) (part 1)

theorem fixedFormula_ok (name : String) {k : LineKernel} {T : Nat} (hT : T ≤ 33) (hs : k.shape.sum = none) (he : k.el = fun e i j => fir T e (32 * i + j)) : (fixedFormula name T).Of k :=
  fun e n g hg => (formula_ok name hT hs he e n g hg).trans rfl

end Vspa.Backend.Fir
