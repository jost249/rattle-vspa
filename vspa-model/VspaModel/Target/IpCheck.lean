/-
`vspa2Ip.words` against the generated description: every `mvip` spelling's index operand takes
exactly `0 … words − 1`, and there are the eleven spellings the machine decodes
(Machine/Decode.lean). Evaluated when the module is built.
-/
import VspaModel.Target.Data
import VspaModel.Target.Ip

namespace Vspa.Target.IpCheck

/-- The ranges of the 9-bit (index) operands of the `mvip` spellings. -/
def mvipIndexRanges : List (Int × Int) :=
  (asmForms.toList.filter (·.mnemonic == "mvip")).flatMap fun f =>
    (f.operands.zip f.symWidth).filterMap fun
      | (.num _ _ _ _ lo hi _, 9) => some (lo, hi)
      | _ => none

def mvipSkeletons : List String :=
  ((asmForms.toList.filter (·.mnemonic == "mvip")).map (·.skeleton)).mergeSort (· ≤ ·)

#guard mvipSkeletons = ["#,#", "#,%", "#,%,#", "#,%,%", "%,#", "%,#,#", "%,#,%", "%,[%]", "%,[%],%",
  "[%],%", "[%],%,%"]
#guard mvipIndexRanges.length = 7
#guard mvipIndexRanges.all (· == (0, (vspa2Ip.words : Int) - 1))

end Vspa.Target.IpCheck
