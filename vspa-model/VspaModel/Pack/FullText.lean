/-
Reading a packed text for `textOkP` (`FullPanic.lean`): the decoder is that of `Machine/Full.lean`, so what passes
here is the program that `full_run` and its instances speak of. This is evaluated by a compiled or interpreted
program, not by the Lean kernel: a test for each text (docs/PROOFS.md, "The kernels in the run").
-/
import VspaModel.Pack.FullPanic

variable [Vspa.Backend.Own]

namespace Vspa.Pack.FullRun
open Vspa.Backend Vspa.Pack.BlockRun
open Vspa.Machine (MProg)
open Vspa.Machine.Full (Tgt)

/-- The link-time symbols that the ops name, with the values the theorems take for them. -/
def symsOf (ops : List Op) (l : String) : Option Int :=
  ops.findSome? fun
    | .mvSym _ n v | .mvSymA _ n v | .cmpLim _ n v _ => if l == n || l == "_" ++ n then some v.toNat else none
    | _ => none

/-- The routine `_nm` of the packed text `txt` as the scalar segment of a program with the kernels `ks`. A bundle
has the address it has in `pb`; the scalar routines `syms` are the segments behind the kernels. -/
def segOfText (txt nm : String) (ops : List Op) (pb : PProg) (ks : List Ker) (syms : List String := [Mir.panicSym]) : Except String Vspa.Machine.Full.Seg := do
  let p ← Vspa.Machine.load nm txt (Vspa.Sx.predefined 16)
  let some b0 := p.labels.lookup ("_" ++ nm) | throw s!"no label _{nm}"
  let F := flat pb ops.length
  let n := F.length
  if p.code.size < b0 + n then throw s!"the text has {p.code.size - b0} bundles, the packed program {n}"
  -- without a size the chip takes that of the `set.loop` before (docs/RULES.md), and where the size is no number from 1 to
  -- 1024, what ten bits hold, the reader takes the loop's extent from its markers: both are not in the machine's text
  for b in p.bundles.extract b0 (b0 + n) do
    for i in b.insns do
      if i.mnemonic.toLower != "set.loop" then continue
      let [_, sz] := i.operands | throw s!"line {b.line}: a set.loop without a size"
      if !((Vspa.Sx.evalConst sz).any fun k => 1 ≤ k && k ≤ 1024) then throw s!"line {b.line}: a set.loop with the size {sz}"
  let cut : MProg := { p with
    bundles := p.bundles.extract b0 (b0 + n), code := p.code.extract b0 (b0 + n)
    labels := p.labels.filterMap fun (l, b) => if b0 ≤ b && b < b0 + n then some (l, b - b0) else none
    loopEnd := p.loopEnd.filterMap fun (b, e) => if b0 ≤ b && e < b0 + n then some (b - b0, e - b0) else none }
  let routines := fun l => (syms.zipIdx.findSome? fun (y, i) => if l == "_" ++ y then some (Tgt.loc (ks.length + 1 + i) 0) else none).orElse fun _ =>
    ks.zipIdx.findSome? fun (k, i) => if l == k.spec.entry then (k.spec.labels.lookup l).map (Tgt.loc (i + 1) ·) else none
  return Vspa.Machine.Full.scalarSeg 0 cut routines (symsOf ops) (F.map (·.1)).toArray

/-- The bundles of a text that `textOk` refuses, by address (empty although `textOkP` is false: another condition, such as
the calls of `rattle_panic`, `linkB`). -/
def refused (pb : PProg) (N : Nat) (ks : List Ker) (sg : Vspa.Machine.Full.Seg) : List Nat :=
  let F := flat pb N
  let (lp, cs, xs) := (sg.p.loopEnd, sg.p.code.toList, sg.ext.toList)
  let rec go : Nat → List Row → List (List Vspa.Machine.Instr) → List (List Vspa.Machine.Full.SOp) → List (G × Nat) → List Nat
    | i, r :: l, c :: cs, x :: xs, pd =>
      let ok := inB lp i || if allStraight r.2 then plainB pd r l c x else
        ctlB F (jmpRegs F) ks pd r l c x && !inB lp (i + 1) && !inB lp (i + 2) || cntB lp i r l (c :: cs) x
      (if ok then [] else [r.1]) ++ go (i + 1) l cs xs (aft pd r.2)
    | _, _, _, _, _ => []
  -- a loop: its first bundle
  go 0 F cs xs [] ++ (lp.filter fun p => !loopB F cs xs lp p).filterMap fun p => F[p.1]?.map (·.1)

/-- **The text is the packed program**, or why not. -/
def checkText (txt nm : String) (ops : List Op) (pb : PProg) (ks : List Ker) (syms : List String := [Mir.panicSym]) : Except String Nat := do
  let sg ← segOfText txt nm ops pb ks syms
  if textOkL pb ops.length ks syms sg then return sg.ext.size
  throw s!"{nm}: the decoded text is not the packed program; bundles refused: {refused pb ops.length ks sg}"

/-- The kernels that the ops call. -/
def kersOf (ops : List Op) : List Ker := allKers.filter fun k => ops.any fun | .jsrExt n => n == k.sym | _ => false

end Vspa.Pack.FullRun
