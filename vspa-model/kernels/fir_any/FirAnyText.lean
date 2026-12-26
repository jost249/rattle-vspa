/- `own_fir_any`: the text and what the checks are told (untrusted). FirAnyRuns0 to 5 run the checks, FirAny.lean is the kernel. -/
import VspaModel.Backend.FirCount

namespace FirAny
open Vspa Vspa.Machine Vspa.Proofs
open Vspa.Backend.Fir (G1)

def source : String := include_str "fir_any.sx"
def text : MProg := text_of% source

/-- One plan is right for every count. -/
def plan : Walk.Plan := line_plan_of% (withCount text 0 G1 (-12) 13) 0
def splan : Walk.Plan := plan_of% (withCount text 0 G1 (-12) 13) 0
end FirAny
