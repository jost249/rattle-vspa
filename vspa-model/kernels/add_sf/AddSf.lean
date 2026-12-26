/-
`own_add_sf(c, a, b, n)`: c[i] = a[i] + b[i] for the 32 n numbers in single precision of n lines (add_sf.sx).
A description, a formula for an element, and why the two agree; the check of the text runs in Lean's kernel (docs/PROOFS.md, "Line kernels").
-/
import VspaModel.Backend.Formula

namespace AddSf
open Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs
open Vspa.Arith.Lane (zero one rmad)

def source : String := include_str "add_sf.sx"
def text : MProg := text_of% source
def A (n : Nat) : Reg := ⟨true, n⟩

/-- One number: `a * 1 + b`, cut off towards zero as the arithmetic unit does. -/
def addWord (a b : Word) : Word := rmad a one b

/-- `rd` in single precision takes both registers of a pair; the odd one of a pair is read twice. -/
def twice (b : Nat) (sign : Vspa.Arith.Lane.SignMod) (port : Nat) : Tm := .rd .straight sign port .single 0 (.ld b 0 0) (.ld b 0 1) (.ld b 0 0) (.ld b 0 1)
def value : Tm := .au .rmad (twice 0 {} 0) (.rd .real1 {} 1 .single 0 .nil .nil .nil .nil) (twice 1 {} 2)
def shape : Shape := { out := A 0, bufs := [{ ptr := A 1, ahead := 4 }, { ptr := A 2, ahead := 4 }], clob := [A 0, A 1, A 2], want := (.wr .straight .single 0 value, .wr .straight .single 1 value) }

theorem word (e : Env) (i j : Nat) (hj : j < 32) : wantW e shape i j = addWord (e 0 i j) (e 1 i j) := by
  rw [want_straight1 e shape value rfl i j hj]
  show rmad (rdVal _ _ _ _ _ _ j) (rdVal _ _ _ _ _ _ j) (rdVal _ _ _ _ _ _ j) = _
  rw [rd_straight1 0 (by decide) _ _ (by omega), rd_real1 1 (by decide) _ _ _ _ (by omega), rd_straight1 2 (by decide) _ _ (by omega), join_ld _ _ _ _ _ _ _ hj, join_ld _ _ _ _ _ _ _ hj]
  rfl

def kernel : Backend.LineKernel where
  source := source
  prog := text
  entry := "_own_add_sf"
  pc := 0
  plan := line_plan_of% text 0
  splan := plan_of% text 0
  shape := shape
  el e i j := addWord (e 0 i j) (e 1 i j)
  label := by decide +kernel
  taken := by decide +kernel
  word := fun e => word (e.withSum none)
  sees := fun n e e' h i j hi hj => by
    show addWord (e 0 i j) (e 1 i j) = addWord (e' 0 i j) (e' 1 i j)
    rw [h 0 _ i j rfl (by show i < 1 * n + 4; have : i < 1 * n + 0 := hi; omega) hj, h 1 _ i j rfl (by show i < 1 * n + 4; have : i < 1 * n + 0 := hi; omega) hj]
  stored := by decide +kernel
  counts := by decide +kernel
  ptrs := by decide
  small := by decide
  modes := .inl (by decide +kernel)

/-- The same function for the clause in Rattle, which prints it: word `g` of the output. -/
def formula : Backend.Formula where
  name := "add_sf"
  out :=
    let g : Backend.Ix := .var 1
    .single (.smad (.word 0 g) .one (.word 1 g))

theorem formula_ok : formula.Of kernel := fun e n g _ => rfl

/-- For `make prog KERNELS=AddSf:AddSf.kernels`. -/
def kernels : List Backend.FullKernel := [kernel.full]
end AddSf
