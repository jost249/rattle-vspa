/-
`.sx` text of the selected ops, and the check that every spelling is in the target description
(`Target.asmForms`, through the assembler's own candidate lookup). An op the description lacks
is reported, never emitted silently: the description only knows the shapes the corpus uses.
-/
import VspaModel.Backend.Scalar
import VspaModel.Encode.Asm

namespace Vspa.Backend

def hex (v : Word) : String :=
  let n := v.toNat
  if n < 256 then toString n else "0x" ++ String.ofList (Nat.toDigits 16 n)

def gN (r : G) : String := s!"g{r.val}"
def aN (r : A) : String := s!"a{r.val}"

/-- The op's spelling; `label t` names op index `t` of the routine. -/
def Op.text (label : Nat → String) : Op → String
  | .nop => "nop"
  | .mv d s => s!"mv {gN d}, {gN s}"
  | .mvi d v => s!"mv {gN d}, {hex v}"
  | .alu o d x y => s!"{o.mnemonic} {gN d}, {gN x}, {gN y}"
  | .alui o d x v => s!"{o.mnemonic} {gN d}, {gN x}, {hex v}"
  | .not d s => s!"not {gN d}, {gN s}"
  | .cmp x y => s!"cmp {gN x}, {gN y}"
  | .mvc c d s => s!"mv.{c.name} {gN d}, {gN s}"
  | .toA d s => s!"mv {aN d}, {gN s}"
  | .fromA d s => s!"mv {gN d}, {aN s}"
  | .ld d b off => s!"ld {gN d}, [{aN b}+{off}]"
  | .ldh d b off => s!"ldh {gN d}, [{aN b}+{off}]"
  | .st b off s => s!"st [{aN b}+{off}], {gN s}"
  | .sth b off s => s!"sth [{aN b}+{off}], {gN s}"
  | .jmp t => s!"jmp {label t}"
  | .jmpc c t => s!"jmp.{c.name} {label t}"
  | .addSp n => s!"add sp, +{n}"
  | .subSp n => s!"sub sp, +{n}"
  | .fromSp d => s!"mv {gN d}, sp"
  | .ldSp d k => s!"ld {gN d}, [sp-{k}]"
  | .stSp k r => s!"st [sp-{k}], {gN r}"
  | .stSpUp k r => s!"st [sp+{k}], {gN r}"
  | .jsr t => s!"jsr {label t}"
  | .rts => "rts"
  | .mvLabel d t => s!"mv {gN d}, {label t}"
  | .jmpR r => s!"jmp {gN r}"
  | .jsrExt n => s!"jsr _{n}"
  | .cmpLim x sym _ off => s!"cmp {gN x}, _{sym}-{off}"
  | .toSp r => s!"mv sp, {gN r}"
  | .cmpi x v => s!"cmp {gN x}, {hex v}"
  | .mvci c d v => s!"mv.{c.name} {gN d}, {hex v}"
  | .aluc c o d x y => s!"{o.alu.mnemonic}.{c.name} {gN d}, {gN x}, {gN y}"
  | .btst x n => s!"btst {gN x}, {n}"
  | .aluci c o d x v => s!"{o.alu.mnemonic}.{c.name} {gN d}, {gN x}, {hex v}"
  | .aluT o d v => s!"{o.mnemonic} {gN d}, {hex v}"
  | .ldhs d b off => s!"ldh.s {gN d}, [{aN b}+{off}]"
  | .ldhSp d k => s!"ldh {gN d}, [sp-{k}]"
  | .ldhsSp d k => s!"ldh.s {gN d}, [sp-{k}]"
  | .sthSp k r => s!"sth [sp-{k}], {gN r}"
  | .stSpA k r => s!"st [sp-{k}], {aN r}"
  | .mvA d r => s!"mv {aN d}, {aN r}"
  | .mvSym d sym _ => s!"mv {gN d}, {sym}"
  | .mvSymA d sym _ => s!"mv {aN d}, {sym}"
  | .ldPost d b k => s!"ld {gN d}, [{aN b}]+{k}"
  | .ldhPost d b k => s!"ldh {gN d}, [{aN b}]+{k}"
  | .ldhsPost d b k => s!"ldhS.s {gN d}, [{aN b}]+{k}"
  | .stPost b k r => s!"st [{aN b}]+{k}, {gN r}"
  | .sthPost b k r => s!"sth [{aN b}]+{k}, {gN r}"
  | .ldx d b i => s!"ld {gN d}, [{aN b}+{gN i}]"
  | .ldx2 d b i => s!"ld.x2 {gN d}, [{aN b}+{gN i}]"
  | .ldhx d b i => s!"ldh {gN d}, [{aN b}+{gN i}]"
  | .ldhsx d b i => s!"ldh.s {gN d}, [{aN b}+{gN i}]"
  | .sthx b i r => s!"sth [{aN b}+{gN i}], {gN r}"
  | .stx2 b i r => s!"st.x2 [{aN b}+{gN i}], {gN r}"
  | .setLoop r => s!"set.loop {gN r}"
  | .loopEnd _ => "loop_end"

/-- Whether the description has an encoding for the op (a jump is looked up with a numeric
target, which takes the same forms as a label). -/
def Op.encodable (op : Op) : Bool :=
  -- (the text of a `set.loop` gets its size after packing, `PackOps.packLoops`)
  let txt := op.text (fun _ => "0") ++ (match op with | .setLoop _ => ", 1" | _ => "")
  !(Encode.candidates (Encode.formIndex false) false {} txt).isEmpty

/-- One routine `_name` of the NXP C ABI: the ops, then `rts` and its two delay slots. -/
def routine (name : String) (ops : List Op) : List String := Id.run do
  let targets := ops.filterMap fun
    | .jmp t => some t
    | .jmpc _ t => some t
    | .mvLabel _ t => some t
    | .loopEnd t => some t
    | _ => none
  -- (the packer finds a loop's end by the label behind it, `PackOps.packLoops`)
  let targets := targets ++ ops.zipIdx.filterMap fun (op, i) => match op with | .loopEnd _ => some (i + 1) | _ => none
  let label := fun t => s!"L_{name}_{t}"
  let mut out := [s!"    .global _{name}", s!"    .type _{name}, @function", s!"_{name}:"]
  let mut i := 0
  for op in ops do
    if targets.contains i then out := out ++ [s!"{label i}:"]
    out := out ++ [s!"    {op.text label};"]
    i := i + 1
  if targets.contains i then out := out ++ [s!"{label i}:"]
  return out ++ ["    rts;", "    nop;", "    nop;", ""]

end Vspa.Backend
