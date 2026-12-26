/- With 16 taps the formula of FirKernel.lean is the one of ../fir16, so the two kernels can stand for each other. -/
import Fir16
import VspaModel.Backend.FirKernel

open Vspa.Machine.Lines (Env)

theorem firSum_same (e : Env) (j p : Nat) : ∀ k, Vspa.Backend.Fir.firSum e j p k = Fir16.firSum e j p k
  | 0 => rfl
  | k + 1 => by unfold Vspa.Backend.Fir.firSum Fir16.firSum; rw [firSum_same e j p k]; rfl

theorem fir_same (e : Env) (j : Nat) : Vspa.Backend.Fir.fir 16 e j = Fir16.fir e j := by
  unfold Vspa.Backend.Fir.fir Fir16.fir; rw [firSum_same, firSum_same]
