/-
`VSPAGenSlots.inc` for the LLVM backend (`llvm/lib/Target/VSPA/VSPASlots.cpp`), written from the
target description as Lean holds it (`Target/Data.lean`) and from the bundle rules of
`Pack/Legal.lean`: `vspa-pack slots OUT.inc`.

The V sub-fields are `Legal.vSubfields` and a form's
tied sub-fields are those `Legal.vUse` adds for its record's non-one-hot fields, so the backend's
legality test reads the same resources the packer's proofs use.

The format, as VSPASlots.cpp reads it:
* `Recs`: one per VCPU spelling, sorted by key `mnemonic|skeleton|signature` (stable: equal keys
  keep the description's order);
* `Fields`: the spelling's operand fields, a register-list field first, then by hole. Table
  values and `Zero` are family-local code bits (the field value placed at its positions);
  number fields list one mask per value bit; the last column is a table field's own bits: the
  members of a register group (`g4:g5`) list one field each with the same mask and must encode
  the same value there (`Encode.matchForm`);
* `Tabs`, `Masks`, `ComboHoles`, `ComboCls`, `Combos`, `Keywords`, `VSubOfBit`.
-/
import VspaModel.Pack.Legal

namespace Vspa.Pack.Slots

open Vspa.Target

/-- Place the bits of `v` at `pos` (bit i of v → bit pos[i]). -/
def scatter (pos : List Nat) (v : Nat) : Nat :=
  (pos.zipIdx.foldl fun acc (p, i) => if v.testBit i then acc ||| (1 <<< p) else acc) 0

/-- A C string literal as Python's `json.dumps` writes it (non-ASCII as `\uXXXX`). -/
def cstr (s : String) : String :=
  let hex4 (n : Nat) : String :=
    let h := String.ofList (Nat.toDigits 16 n)
    "".pushn '0' (4 - h.length) ++ h
  "\"" ++ s.foldl (fun acc c =>
    acc ++ match c with
      | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\t' => "\\t"
      | c => if c.toNat < 32 || c.toNat > 126 then "\\u" ++ hex4 c.toNat else c.toString) "" ++ "\""

def isReg (n : String) : Bool := vcpuRegs.any (·.1 == n)

/-- The key the assembler looks a spelling up by. -/
def _root_.Vspa.Target.AsmForm.key (f : AsmForm) : String := f.mnemonic.toLower ++ "|" ++ f.skeleton ++ "|" ++ f.sig

/-- One operand field of a spelling. -/
inductive SField where
  | table (isReg : Bool) (hole : Nat) (entries : List (String × Nat)) (mask : Nat)
  | regset (holes : List Nat) (entries : List (String × Nat))
  | num (hole : Nat) (masks : List Nat) (log2 : Bool) (step : Nat) (lo hi off : Int) (zeroBits : Nat)

/-- The code bits of a field at positions `pos`. -/
def fieldMask (pos : List Nat) : Nat := pos.foldl (fun a q => a ||| (1 <<< q)) 0

/-- The fields of spelling `f` (record `r`). -/
def fieldsOf (f : AsmForm) (r : Record) : List SField := Id.run do
  let posOf (k : Option Nat) : List Nat := match k with
    | some k => (r.fields[k]?.map (·.pos)).getD []
    | none => []
  -- the register list: every hole it covers names the same operand
  let rsHoles := (f.operands.zipIdx.filter fun (o, _) => match o with
    | .regset .. => true | _ => false).map (·.2)
  let mut out : List SField := []
  if let some h0 := rsHoles.head? then
    if let .regset k ent := f.operands[h0]! then
      let p := posOf k
      out := out ++ [.regset rsHoles ((ent.map fun (n, v) => (n, scatter p v)).mergeSort
        (fun a b => decide (a.1 ≤ b.1)))]
  for (o, h) in f.operands.zipIdx do
    match o with
    | .table k ent =>
      let p := posOf k
      -- the field's bits: the register-group check of `Encode.matchForm` compares members by
      -- this field (`k`), so equal masks here are equal fields there
      out := out ++ [.table (ent.all (isReg ·.1)) h ((ent.map fun (n, v) => (n, scatter p v)).mergeSort
        (fun a b => decide (a.1 ≤ b.1))) (fieldMask p)]
    | .num k lg st off lo hi xc =>
      let p := posOf k
      out := out ++ [.num h (if p.isEmpty then [0] else p.map (1 <<< ·)) lg st lo hi off (scatter p xc)]
    | _ => pure ()
  return out

/-- Sub-fields a V record ties beyond its code's 1-bits: those of its non-one-hot fields
(`Legal.vUse`). -/
def tiedSub (r : Record) : Nat :=
  if r.family != .V then 0 else
  ((r.fields.filter (!·.oneHot)).flatMap (·.pos)).filter (· < 22) |>.foldl
    (fun acc b => acc ||| (1 <<< subfieldOf b)) 0

def famChar : Family → Char
  | .A => 'A' | .B => 'B' | .C => 'C' | .D => 'D' | .S => 'S' | .V => 'V' | .Z => 'Z' | .X => 'X'
  | .I => 'I'

def ll (i : Int) : String := toString i ++ "LL"

/-- The whole `.inc` text. -/
def render : String := Id.run do
  let forms := (asmForms.toList.filter fun f => (records[f.record]!).family != .I).mergeSort
    (fun a b => decide (a.key ≤ b.key))
  let mut tabs : Array (String × Nat) := #[]
  let mut masks : Array Nat := #[]
  let mut fields : Array String := #[]
  let mut comboHoles : Array Nat := #[]
  let mut comboCls : Array String := #[]
  let mut combos : Array String := #[]
  let mut recs : Array String := #[]
  for f in forms do
    let r := records[f.record]!
    let first := fields.size
    for fd in fieldsOf f r do
      match fd with
      | .regset hs ent =>
        let t0 := tabs.size
        tabs := tabs ++ ent.toArray
        let h0 := comboHoles.size
        comboHoles := comboHoles ++ hs.toArray
        fields := fields.push s!"\{3, 0, {t0}, {tabs.size - t0}, {hs.length}, 0, 0, 0, 0, 0, {h0}LL, 0, 0}"
      | .table isR h ent msk =>
        let t0 := tabs.size
        tabs := tabs ++ ent.toArray
        fields := fields.push s!"\{{if isR then 0 else 1}, {h}, {t0}, {tabs.size - t0}, 0, 0, 0, 0, 0, 0, 0, 0, {msk}ULL}"
      | .num h ms lg st lo hi off z =>
        let m0 := masks.size
        masks := masks ++ ms.toArray
        fields := fields.push
          s!"\{2, {h}, {m0}, {masks.size - m0}, 1, {if lg then 1 else 0}, {st}, {ms.length}, {ll lo}, {ll hi}, {ll off}, {z}ULL, 0}"
    let mut combo : Int := -1
    if let some (hs, allowed) := f.combos then
      let h0 := comboHoles.size
      comboHoles := comboHoles ++ hs.toArray
      let c0 := comboCls.size
      comboCls := comboCls ++ allowed.flatten.toArray
      combo := combos.size
      combos := combos.push s!"\{{h0}, {hs.length}, {c0}, {allowed.length}}"
    recs := recs.push
      s!"\{{cstr f.key}, '{famChar r.family}', {r.fixed}ULL, {first}, {fields.size - first}, {combo}, {tiedSub r}u}"
  let subs := vSubfields
  let kws := (vcpuKeywords.map (·.toLower)).eraseDups.mergeSort (fun a b => decide (a ≤ b))
  let lines : List String :=
    ["// Generated by vspa-model's `vspa-pack slots` (Pack/Slots.lean) from the target description",
     "// (Target/Data.lean) and Pack/Legal.lean's V sub-fields. Do not edit.",
     s!"// {recs.size} forms, {subs.length} V sub-fields.",
     "",
     s!"static const unsigned NumVSub = {subs.length};",
     "static const uint8_t VSubOfBit[22] = {" ++
       ", ".intercalate ((List.range 22).map fun b => toString (subfieldOf b)) ++ "};",
     "static const SlotTab Tabs[] = {"] ++
    (tabs.toList.map fun (n, v) => s!"  \{{cstr n}, {v}ULL},") ++
    ["};", "static const uint64_t Masks[] = {"] ++
    (masks.toList.map fun m => s!"  {m}ULL,") ++
    ["};", "static const SlotField Fields[] = {"] ++
    (fields.toList.map fun x => s!"  {x},") ++
    ["};",
     "static const uint8_t ComboHoles[] = {" ++ ", ".intercalate (comboHoles.toList.map toString) ++ "};",
     "static const char *const ComboCls[] = {" ++ ", ".intercalate (comboCls.toList.map cstr) ++ "};",
     "static const SlotCombo Combos[] = {"] ++
    (combos.toList.map fun x => s!"  {x},") ++
    ["};",
     "// lower-case keywords: an identifier operand not listed is a symbol",
     "static const char *const Keywords[] = {"] ++
    (kws.map fun w => s!"  {cstr w},") ++
    ["};", "static const SlotRec Recs[] = {"] ++
    (recs.toList.map fun x => s!"  {x},") ++
    ["};", ""]
  return "\n".intercalate lines

end Vspa.Pack.Slots
