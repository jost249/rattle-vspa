/- The definite-assignment check on the proved instances: each closes `Indep` by `decide`
(`indep_of_defAssigned`, Backend/TranslationIndep.lean). -/
import VspaModel.Backend.TranslationIndep
import VspaModel.Backend.TranslationCopyWord
import VspaModel.Backend.TranslationSumLo2

namespace Vspa.Backend.Mir

theorem copyHalf_indep' (Gd : Nat → Bool) (P : Program) : Indep Gd P copyHalfFn :=
  indep_of_defAssigned Gd P _ (by decide)
theorem copyWord_indep (Gd : Nat → Bool) (P : Program) : Indep Gd P copyWordFn :=
  indep_of_defAssigned Gd P _ (by decide)
theorem sumLo2_indep (Gd : Nat → Bool) (P : Program) : Indep Gd P sumLo2Fn :=
  indep_of_defAssigned Gd P _ (by decide)

/-- A body that reads local 1 before writing it fails the check. -/
example : defAssigned ⟨"bad", 1, 3, [.assign 2 (.use (.loc 1)), .ret (.loc 2)]⟩ = false := by
  decide

end Vspa.Backend.Mir

#print axioms Vspa.Backend.Mir.indep_of_defAssigned
#print axioms Vspa.Backend.Mir.sumLo2_indep
