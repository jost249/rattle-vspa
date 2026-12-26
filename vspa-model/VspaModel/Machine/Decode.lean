/-
Decoding of parsed `.sx` instructions (`SxInsn`) into the machine's instruction type.

Only what the target kernels use is decoded (docs/MACHINE.md, "Supported instructions");
everything else becomes `Instr.unsupported`, which stops execution with an error when it is
reached — never a silent no-op.
-/
import VspaModel.Basic
import VspaModel.Sx.Expr
import VspaModel.Sx.Text
import VspaModel.Arith.Lane
import VspaModel.Timing.Classify
import VspaModel.Machine.NcoState
import VspaModel.Target.Ip

namespace Vspa.Machine

open Vspa.Sx
open Vspa.Arith.Lane (Prec SignMod)

/-- A scalar register: `a0`–`a19` (`isA`) or `g0`–`g11`. -/
structure Reg where
  isA : Bool
  n   : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def Reg.name (r : Reg) : String := (if r.isA then "a" else "g") ++ toString r.n

inductive Src where
  | reg (r : Reg)
  | imm (v : Int)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Post-modification of a load/store pointer. -/
inductive PostMod where
  /-- `.laddr [aX]+n`: n DMEM lines. -/
  | lines (n : Int)
  /-- `[aX]+n`: n halfwords. -/
  | units (n : Int)
  /-- `[aX]+aY` / `[aX]-aY`. -/
  | reg (r : Reg) (neg : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive WrMode where
  | straight | hlinecplx
  /-- `wr.fft<n>` (0: `wr.fftn`). -/
  | fft (n : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive LdMode where
  | normal | h2l | l2h | l2h_h2l | h2l_l2h
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The modes that write `Rn` and the register behind it. -/
def LdMode.two : LdMode → Bool
  | .l2h_h2l | .h2l_l2h => true
  | _ => false

inductive LogicOp where
  | and | or | xor
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Instr where
  | nop
  | fnop
  | mv (dst : Reg) (src : Src)
  | add (dst : Reg) (x y : Src) (sub : Bool)
  /-- `and` / `or` / `xor` dst, x, y. -/
  | logic (op : LogicOp) (dst : Reg) (x y : Src)
  /-- 32-bit scalar load `ld(S) gZ, [aX]+…`: lands in gZ 3 bundles later (usable from +4). -/
  | ldScalar (dst : Reg) (ptr : Reg) (post : PostMod)
  | setRange (n : Nat) (port : Nat) (start wrap : Nat)
  /-- `set.br aX, c`: bit-reversed addressing for aX, FFT size 32·2^c. -/
  | setBr (r : Reg) (code : Nat)
  /-- `st.w(.br) [aX]±…`: one 32-bit word, element 0 of R[rSt]. -/
  | stW (ptr : Reg) (post : PostMod) (br : Bool)
  | setRot (mode : String)
  | ror
  | clrVRA
  | setPtr (port : Nat) (v : Nat)
  | setIncr (port : Nat) (v : Int)
  | fillW (src : Src)
  | mvWrV (src : Src)
  | setCreg (n v : Nat)
  | setLoop (cnt : Src)
  | loopBegin
  | loopEnd
  | ldV (ptr : Reg) (post : PostMod)
  | ldR (mode : LdMode) (r : Nat)
  | stV (ptr : Reg) (post : PostMod)
  | setPrec (ps : Array Prec)
  | setSmode (items : List String)
  | rd (port : Nat)
  | rmad
  | cmad
  /-- `rmac`, `cmac`: the newest AU result in place of S2; `mads`; `maf`: the AU result
  ≥ 4 bundles old fed back into the multiplier (🧪 ISS, docs/MACHINE.md). -/
  | rmac
  | cmac
  | mads
  | maf
  | clrAU
  | wr (mode : WrMode)
  | rts
  /-- `set.nco mode, k, f` (🧪 ISS: k and f as given, 16 and 32 bits). -/
  | setNco (mode : NcoMode) (k : Nat) (f : Int)
  /-- `mv nco_k, gX`. -/
  | ncoK (r : Reg)
  /-- `mv nco_k, n` (`add` false), `add nco_k, n` (`add` true). -/
  | ncoKImm (v : Int) (add : Bool)
  /-- `mv nco_freq, gX`. -/
  | ncoFreq (r : Reg)
  /-- `mv nco_phase, gX`: swap gX and the phase. -/
  | ncoSwap (r : Reg)
  /-- `mv gX, nco_phase`. -/
  | ncoRead (r : Reg)
  /-- `nco`: the next samples into the SAU result. -/
  | nco
  /-- `wr.fn`: the SAU result into the VRA through rV. -/
  | wrFn
  /-- `mvip` write: IP word `idx` (an immediate index, or `[gZ]`) gets the bits of `val` under
  `mask` (`.imm (-1)` for the forms without a mask). Only logged (`St.ipLog`). -/
  | ipWr (idx : Src) (val : Src) (mask : Src)
  /-- `mvip` read: `dst` ← IP word `idx` & `mask`, answered by `St.ipRead`. -/
  | ipRd (dst : Reg) (idx : Src) (mask : Src)
  /-- `div`/`div.s`/`mod`/`mod.s` dst, x, y (`signed`: the `.s` forms; `isMod`: `mod`). The
  immediate forms are `x = dst`, `y = n` (Machine/Div.lean). The result lands in dst 6 bundles
  later (usable from +7). -/
  | divmod (dst : Reg) (x y : Src) (signed isMod : Bool)
  | unsupported (text : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ## Operand parsing -/

def parseReg? (s : String) : Option Reg :=
  match (lowerS (trimS s)).toList with
  | 'a' :: ds => if !ds.isEmpty && ds.all Char.isDigit then
      let n := (String.ofList ds).toNat!; if n < 20 then some ⟨true, n⟩ else none else none
  | 'g' :: ds => if !ds.isEmpty && ds.all Char.isDigit then
      let n := (String.ofList ds).toNat!; if n < 12 then some ⟨false, n⟩ else none else none
  | _ => none

def parseSrc? (s : String) : Option Src :=
  match parseReg? s with
  | some r => some (.reg r)
  | none => (evalConst (trimS s)).map .imm

/-- `rS0`, `rS1`, `rS2`, `rV`, `rSt` → RAG port number. -/
def parsePort? (s : String) : Option Nat :=
  match lowerS (trimS s) with
  | "rs0" => some 0 | "rs1" => some 1 | "rs2" => some 2 | "rv" => some 3 | "rst" => some 4
  | _ => none

/-- `R0`–`R7`. -/
def parseVreg? (s : String) : Option Nat :=
  match (lowerS (trimS s)).toList with
  | ['r', d] => if d.isDigit && d.toNat - '0'.toNat < 8 then some (d.toNat - '0'.toNat) else none
  | _ => none

def parsePrec? (s : String) : Option Prec :=
  match lowerS (trimS s) with
  | "single" => some .single
  | "half_fixed" => some .halfFixed
  | "half" => some .half
  | _ => none

/-- `[aX]+n`, `[aX]-n`, `[aX]+aY`, `[aX]-aY` with `laddr` deciding the unit of n. -/
def parseMemOp? (s : String) (laddr : Bool) : Option (Reg × PostMod) := do
  let t := (trimS s).toList.filter (!isSpace ·)
  match t with
  | '[' :: rest =>
    let inner := rest.takeWhile (· != ']')
    let after := (rest.dropWhile (· != ']')).drop 1
    let r ← parseReg? (String.ofList inner)
    match after with
    | [] => some (r, if laddr then .lines 0 else .units 0)
    | c :: tl =>
      if c != '+' && c != '-' then none else
      let neg := c == '-'
      match parseReg? (String.ofList tl) with
      | some y => some (r, .reg y neg)
      | none =>
        let v ← evalConst (String.ofList tl)
        let v := if neg then -v else v
        some (r, if laddr then .lines v else .units v)
  | _ => none

/-- A `g` register (the only class `mvip` takes, Target/Data.lean `tab0`). -/
def parseG? (s : String) : Option Reg :=
  match parseReg? s with
  | some r => if r.isA then none else some r
  | none => none

/-- `[gZ]`. -/
def parseIndG? (s : String) : Option Reg :=
  match (trimS s).toList.filter (!isSpace ·) with
  | '[' :: rest =>
    if rest.getLast? == some ']' then parseG? (String.ofList rest.dropLast) else none
  | _ => none

/-- An immediate IP word index, inside the target's index range (`Target.vspa2Ip`). -/
def parseIpIdx? (s : String) : Option Src :=
  match evalConst (trimS s) with
  | some v => if 0 ≤ v && v < (Vspa.Target.vspa2Ip.words : Int) then some (.imm v) else none
  | none => none

/-- The `mvip` spellings of the target description (Target/Data.lean, eleven forms; checked in
Target/IpCheck.lean). The 3-operand indirect spellings `mvip [gZ], gX, gY` / `mvip gX, [gZ], gY`
take their mask from a `g` register only. -/
def decodeMvip (ops : List String) : Option Instr :=
  let all : Src := .imm (-1)
  match ops with
  | [x, y] =>
    match parseIndG? x, parseG? x with
    | some z, _ => (parseG? y).map fun v => .ipWr (.reg z) (.reg v) all      -- [gZ], gX
    | none, some d =>
      match parseIndG? y with
      | some z => some (.ipRd d (.reg z) all)                                  -- gX, [gZ]
      | none => (parseIpIdx? y).map fun i => .ipRd d i all                     -- gX, #i
    | none, none => do
      let i ← parseIpIdx? x
      match parseG? y with
      | some v => some (.ipWr i (.reg v) all)                                  -- #i, gX
      | none => (evalConst (trimS y)).map fun v => .ipWr i (.imm v) all        -- #i, #v
  | [x, y, m] =>
    let mask : Option Src := match parseG? m with
      | some r => some (.reg r)
      | none => (evalConst (trimS m)).map .imm
    match parseIndG? x, parseIndG? y with
    | some z, _ => do                                                          -- [gZ], gX, gY
      let v ← parseG? y
      let mk ← parseG? m
      some (.ipWr (.reg z) (.reg v) (.reg mk))
    | none, some z => do                                                       -- gX, [gZ], gY
      let d ← parseG? x
      let mk ← parseG? m
      some (.ipRd d (.reg z) (.reg mk))
    | none, none =>
    match parseG? x with
    | some d => do                                                             -- gX, #i, mask
      let i ← parseIpIdx? y
      let mk ← mask
      some (.ipRd d i mk)
    | none => do                                                               -- #i, gX, mask
      let i ← parseIpIdx? x
      let v ← parseG? y
      let mk ← mask
      some (.ipWr i (.reg v) mk)
  | _ => none

/-! ## Instructions -/

open Vspa.Timing (splitMnemonic) in
def decode (i : SxInsn) : Instr :=
  let (stem, sfx) := splitMnemonic i.mnemonic
  let ops := i.operands
  let text := i.mnemonic ++ " " ++ ", ".intercalate ops
  let bad := Instr.unsupported text
  let isNamed (o n : String) : Bool := lowerS (trimS o) == n
  match stem, sfx, ops with
  | "set", ["nco"], [m, k, f] =>
    let mode := match lowerS (trimS m) with
      | "normal" => some NcoMode.normal | "radix2" => some .radix2 | "singles" => some .singles
      | _ => none
    match mode, evalConst (trimS k), evalConst (trimS f) with
    | some md, some k, some f => if k ≥ 0 then .setNco md k.toNat f else bad
    | _, _, _ => bad
  | "mv", [], [d, x] =>
    if isNamed d "nco_k" then
      match parseReg? x, evalConst (trimS x) with
      | some r, _ => if r.isA then bad else .ncoK r
      | none, some v => .ncoKImm v false
      | none, none => bad
    else if isNamed d "nco_freq" then
      match parseReg? x with
      | some r => if r.isA then bad else .ncoFreq r
      | none => bad
    else if isNamed d "nco_phase" then
      match parseReg? x with
      | some r => if r.isA then bad else .ncoSwap r
      | none => bad
    else if isNamed x "nco_phase" then
      match parseReg? d with
      | some r => if r.isA then bad else .ncoRead r
      | none => bad
    else
      match parseReg? d, parseSrc? x with
      | some d, some x => .mv d x
      | _, _ => bad
  | "add", [], [d, x] =>
    if isNamed d "nco_k" then
      match evalConst (trimS x) with
      | some v => .ncoKImm v true
      | none => bad
    else
      match parseReg? d, parseSrc? x with
      | some d, some x => .add d (.reg d) x false
      | _, _ => bad
  | "nco", [], [] => .nco
  | "wr", ["fn"], [] => .wrFn
  | "nop", [], [] => .nop
  | "fnop", [], [] => .fnop
  | "sub", [], [d, x] =>
    match parseReg? d, parseSrc? x with
    | some d, some x => .add d (.reg d) x (stem == "sub")
    | _, _ => bad
  | "add", [], [d, x, y] | "sub", [], [d, x, y] =>
    match parseReg? d, parseSrc? x, parseSrc? y with
    | some d, some x, some y => .add d x y (stem == "sub")
    | _, _, _ => bad
  | "and", [], [d, x, y] | "or", [], [d, x, y] | "xor", [], [d, x, y] =>
    match parseReg? d, parseSrc? x, parseSrc? y with
    | some d, some x, some y =>
      .logic (if stem == "and" then .and else if stem == "or" then .or else .xor) d x y
    | _, _, _ => bad
  | "ld", [], [d, m] =>
    match parseReg? d, parseMemOp? m false with
    | some d, some (r, pm) => .ldScalar d r pm
    | _, _ => bad
  | "set", ["vrarange1"], [p, a, b] | "set", ["vrarange2"], [p, a, b] =>
    match parsePort? p, evalConst (trimS a), evalConst (trimS b) with
    | some p, some a, some b =>
      if a ≥ 0 && b ≥ 0 then .setRange (if sfx == ["vrarange1"] then 1 else 2) p a.toNat b.toNat else bad
    | _, _, _ => bad
  | "clr", ["vra"], [] => .clrVRA
  | "clr", ["au"], [] => .clrAU
  | "set", ["vraptr"], [p, v] =>
    match parsePort? p, evalConst (trimS v) with
    | some p, some v => if v ≥ 0 then .setPtr p v.toNat else bad
    | _, _ => bad
  | "set", ["vraincr"], [p, v] =>
    match parsePort? p, evalConst (trimS v) with
    | some p, some v => .setIncr p v
    | _, _ => bad
  | "fill", ["w"], [dst, x] =>
    match parseSrc? x with
    | some x => if lowerS (trimS dst) == "[rv]" then .fillW x else bad
    | none => bad
  | "mv", ["w"], [dst, x] =>
    match parseSrc? x with
    | some x => if lowerS (trimS dst) == "[rv]" then .mvWrV x else bad
    | none => bad
  | "set", ["creg"], [n, v] =>
    match evalConst (trimS n), evalConst (trimS v) with
    -- the others change what ops do on the ISS (1 and 3 seen, `tests/full/diff_vec.py`) and nothing here models it
    | some n, some v => if (n == 4 || n == 15 && v < 16 || n == 22 || n == 24) && v ≥ 0 then .setCreg n.toNat v.toNat else bad
    | _, _ => bad
  | "set", ["loop"], cnt :: _ =>
    match parseSrc? cnt with
    | some c => .setLoop c
    | none => bad
  | "loop_begin", [], _ => .loopBegin
  | "loop_end", [], _ => .loopEnd
  | "ld", sfx, [m] =>
    if sfx == [] || sfx == ["laddr"] then
      match parseMemOp? m (sfx == ["laddr"]) with
      | some (r, pm) => .ldV r pm
      | none => bad
    else
      match parseVreg? m, sfx with
      | some r, [md] =>
        match md with
          | "normal" => .ldR .normal r | "h2l" => .ldR .h2l r | "l2h" => .ldR .l2h r
          -- they write Rn and the register behind it; an odd Rn stops the ISS (🧪 2026-12-25)
          | "l2h_h2l" => if r % 2 == 0 then .ldR .l2h_h2l r else bad
          | "h2l_l2h" => if r % 2 == 0 then .ldR .h2l_l2h r else bad
          | _ => bad
      | _, _ => bad
  | "set", ["br"], [r, c] =>
    match parseReg? r, evalConst (trimS c) with
    | some r, some c => if r.isA && c ≥ 0 && c ≤ 11 then .setBr r c.toNat else bad
    | _, _ => bad
  | "set", ["rot"], [m] =>
    if lowerS (trimS m) == "r0r1r2" then .setRot "r0r1r2" else if lowerS (trimS m) == "r2r3r2" then .setRot "r2r3r2" else bad
  | "ror", [], [] => .ror
  | "st", ["w"], [m] | "st", ["w", "br"], [m] =>
    match parseMemOp? m false with
    | some (r, pm) => .stW r pm (sfx == ["w", "br"])
    | none => bad
  | "st", sfx, [m] =>
    if sfx == [] || sfx == ["laddr"] then
      match parseMemOp? m (sfx == ["laddr"]) with
      | some (r, pm) => .stV r pm
      | none => bad
    else bad
  | "set", ["prec"], ps =>
    let pr := ps.filterMap parsePrec?
    if pr.length == 5 && ps.length == 5 then .setPrec pr.toArray else bad
  | "set", ["smode"], ms =>
    let its := ms.map fun m => (trimS m).toLower
    if Vspa.Timing.smodeOrder its then .setSmode its else bad
  | "rd", [], [p] =>
    match lowerS (trimS p) with
    | "s0" => .rd 0 | "s1" => .rd 1 | "s2" => .rd 2
    | _ => bad
  | "rmad", [], [] => .rmad
  | "cmad", [], [] => .cmad
  | "rmac", [], [] => .rmac
  | "cmac", [], [] => .cmac
  | "mads", [], [] => .mads
  | "maf", [], [] => .maf
  | "wr", [md], [] =>
    if md == "straight" then .wr .straight else if md == "hlinecplx" then .wr .hlinecplx else
    match ["fftn", "fft1", "fft2", "fft3", "fft4"].idxOf? md with
    | some n => .wr (.fft n)
    | none => bad
  | "rts", [], [] => .rts
  | "mvip", [], ops => (decodeMvip ops).getD bad
  | "div", sfx, [d, x, y] | "mod", sfx, [d, x, y] =>
    match parseG? d, parseG? x, parseG? y with
    | some d, some x, some y =>
      if sfx == [] || sfx == ["s"] then .divmod d (.reg x) (.reg y) (sfx == ["s"]) (stem == "mod")
      else bad
    | _, _, _ => bad
  | "div", sfx, [d, n] | "mod", sfx, [d, n] =>
    -- `div`/`mod gD, #n`: signed for −32768..32767, unsigned for 32768..65535; `div.z`: unsigned
    match parseG? d, evalConst (trimS n) with
    | some d, some v =>
      if sfx == [] && -32768 ≤ v && v ≤ 65535 then
        .divmod d (.reg d) (.imm v) (v < 32768) (stem == "mod")
      else if sfx == ["z"] && stem == "div" && 0 ≤ v && v ≤ 65535 then
        .divmod d (.reg d) (.imm v) false false
      else bad
    | _, _ => bad
  | _, _, _ => bad

end Vspa.Machine
