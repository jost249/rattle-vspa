/-
The text link of the dependence model (docs/PACK.md): the packer reads ops as text
(`Deps.effOf`), the proofs read them as `Backend.Scalar.Op` (Pack/ScalarSound.lean, `sem`).
`depsCheck op` compares the two on the spelling `Op.text`: `effOf` must cover the op, name every
read of `rds op` and every write of `wrs op` with the same latency, and name no register write
the op does not make. `vspa-isel-test` runs it on every op it emits.
-/
import VspaModel.Backend.Emit
import VspaModel.Pack.Deps
import VspaModel.Sx.Parse
import VspaModel.Pack.ScalarSound

namespace Vspa.Pack.DepsCheck
open Vspa.Backend Vspa.Pack Vspa.Pack.ScalarSound

def resOf : R → Res
  | .g r => .reg (gN r)
  | .a r => .reg (aN r)
  | .mem => .mem
  | .flags => .cc
  | .sp => .reg "sp"

/-- The text model `e` covers the footprint of `op` (`MeasureSound.Covers`, proved there from
this test): every read is a text read, every write the text's first write of that resource with
the same latency. -/
def coversB (op : Op) (e : Eff) : Bool :=
  (rds op).all (fun r => (e.reads.find? (·.1 == resOf r)).isSome) &&
  (wrs op).all (fun (r, L) => match e.writes.find? (·.1 == resOf r) with
    | some x => x.2 == L
    | none => false)

/-- `none` if the text model agrees with the typed footprint, else what differs. -/
def depsCheck (op : Op) : Option String := Id.run do
  if !straight op then return none
  let txt := op.text (fun t => s!"L{t}")
  let some ins := Vspa.Sx.parseInsn (txt.toList) | return some s!"`{txt}` does not parse"
  let e := effOf ins (fun l => l.startsWith "L")
  if !e.covered then return some s!"`{txt}` is outside the dependence model"
  for r in rds op do
    if !(e.reads.any (·.1 == resOf r)) then return some s!"`{txt}`: read of {repr (resOf r)} missing"
  for (r, L) in wrs op do
    match e.writes.find? (fun (x : Res × Nat) => x.1 == resOf r) with
    | none => return some s!"`{txt}`: write of {repr (resOf r)} missing"
    | some (_, L') =>
      if L' != L then return some s!"`{txt}`: {repr (resOf r)} latency {L'} in the model, {L} on the machine"
  if !coversB op e then return some s!"`{txt}`: coversB fails"
  for ((w : Res), _) in e.writes do
    if let .reg n := w then
      if !(wrs op).any (fun (r, _) => resOf r == Res.reg n) then
        return some s!"`{txt}`: the model writes {n}, the machine does not"
  return none

/-- One op of every form, over a spread of registers and offsets. -/
def sample : List Op := Id.run do
  let gs : List G := [0, 3, 11]
  let as : List A := [0, 7, 19]
  let mut out : List Op := [.nop, .addSp 8, .subSp 8, .rts]
  for d in gs do
    for x in gs do
      out := out ++ [.mv d x, .not d x, .cmp d x]
      for o in [Alu.add, .sub, .and, .or, .xor, .sl, .sr, .srs, .mpy, .div, .mod] do out := out ++ [.alu o d x d, .alui o d x 5]
      for c in Cond.all do out := out ++ [.mvc c d x]
      for c in Cond.all do for o in [COp.add, .sub, .and, .or, .xor] do out := out ++ [.aluc c o d x d, .aluci c o d x 5]
      out := out ++ [.alu .divs d x d, .alu .mods d x d]
    for b in as do
      out := out ++ [.toA b d, .fromA d b, .ld d b 0, .ld d b 12, .ldh d b 2, .st b 4 d, .sth b 6 d,
        .ldhs d b 2, .ldPost d b 2, .ldhPost d b 1, .ldhsPost d b 1, .stPost b 2 d, .sthPost b 1 d,
        .ldx d b d, .ldx2 d b d, .ldhx d b d, .ldhsx d b d, .sthx b d d, .stx2 b d d]
      for i in gs do out := out ++ [.ldx d b i, .ldx2 d b i, .ldhx d b i, .ldhsx d b i, .sthx b i d, .stx2 b i d]
    for c in Cond.all do out := out ++ [.mvci c d 7]
    out := out ++ [.mvi d 0x1234, .fromSp d, .ldSp d 4, .stSp 8 d, .stSpUp 4 d, .mvLabel d 3,
      .cmpLim d "lim" 0x100 4, .toSp d, .cmpi d 5, .btst d 5, .aluT .or d 0x40, .ldhSp d 4, .ldhsSp d 6,
      .sthSp 6 d, .mvSym d "_sym" 0x100, .mvSym d "Lsym" 0x100,
      .mvSym d "L_.str" 0x100]
  for b in as do
    for c in as do out := out ++ [.mvA b c]
    out := out ++ [.stSpA 8 b, .mvSymA b "_sym" 0x100, .mvSymA b "Lsym" 0x100,
      .mvSymA b "L___const.f.a" 0x100]
  return out

/-- The shapes of the sample ops whose text model `depsCheck` accepts. -/
def checkedShapes : List String :=
  sample.filterMap fun op =>
    let txt := op.text (fun t => s!"L{t}")
    match Vspa.Sx.parseInsn txt.toList with
    | some ins => if (depsCheck op).isNone then some (opShape ins (fun l => l.startsWith "L")) else none
    | none => none

/-- `scalarForms` are spellings of checked ops: every form is the shape of a sample op that
`depsCheck` accepts. -/
def formsCheck : List String :=
  scalarForms.filter (!checkedShapes.contains ·)

/-- The allow-list for one op (`Deps.evidence`), checked again from its parts: `none` if the op is
not covered, or if it is covered and its footprint stands checked — the machine footprint inside
the text model, a checked scalar spelling, or a control op that writes nothing. -/
def allowCheck (ins : Vspa.SxInsn) : Option String :=
  let e := effOf ins
  if !e.covered then none else
  let viaMachine := match machineFoot (Vspa.Machine.decode ins) with
    | some f => (footCheck f e).isNone
    | none => false
  let viaScalar := scalarForms.contains (opShape ins) && checkedShapes.contains (opShape ins)
  let viaControl := controlForms ins.mnemonic && e.writes.isEmpty
  if viaMachine || viaScalar || viaControl then none
  else some s!"`{ins.mnemonic} {", ".intercalate ins.operands}` ({opShape ins}) is covered without a footprint check"

end Vspa.Pack.DepsCheck
