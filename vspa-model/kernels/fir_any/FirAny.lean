/- `own_fir_any`, a filter with 13 to 33 real taps, the number at run time. Formula and proof are in VspaModel/Backend/FirKernel.lean, the second count in VspaModel/Backend/CountKernel.lean. -/
import FirAnyRuns0
import FirAnyRuns1
import FirAnyRuns2
import FirAnyRuns3
import FirAnyRuns4
import FirAnyRuns5

namespace FirAny
open Vspa Vspa.Machine Vspa.Proofs
open Vspa.Backend.Fir (checks countKernel)

theorem runs (t : Nat) (h : 13 ≤ t) (h' : t ≤ 33) : checks text 0 3 (-12) plan splan t = true := by
  have : t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 ∨ t = 29 ∨ t = 30 ∨ t = 31 ∨ t = 32 ∨ t = 33 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact run13
  · exact run14
  · exact run15
  · exact run16
  · exact run17
  · exact run18
  · exact run19
  · exact run20
  · exact run21
  · exact run22
  · exact run23
  · exact run24
  · exact run25
  · exact run26
  · exact run27
  · exact run28
  · exact run29
  · exact run30
  · exact run31
  · exact run32
  · exact run33

def kernel : Backend.CountKernel :=
  countKernel 13 33 3 (-12) (by decide) (by decide) source text "_own_fir_any" 0 plan splan (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) runs

/-- The function for the clause in Rattle, and that every count computes it. -/
def formula : Backend.Formula := Backend.Fir.formula "fir_any"

theorem formula_ok (t : Nat) (h : 13 ≤ t) (h' : t ≤ 33) : formula.Of (kernel.line t h h') [t] := Backend.Fir.formula_ok _ h' rfl rfl

/-- For `make prog KERNELS=FirAny:FirAny.kernels`. -/
def kernels : List Backend.FullKernel := [kernel.full]
end FirAny
