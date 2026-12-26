/-
`vspa-run`: run a `.sx` routine on the Lean machine (docs/MACHINE.md).

Reads JSON Lines on stdin, one run per line:

  {"file": "tests/machine/vspa/timedomain.sx", "entry": "_pf_add_sx",
   "regs": {"a0": "0xb00", "g0": "0x1"},
   "mem":  [{"addr": "0xb00", "words": ["0x…", …]}],      -- halfword address, 32-bit words
   "out":  [{"addr": "0xb00", "n": 1024}]}

and writes one line per run: {"out": [{"addr": …, "words": […]}], "bundles": N, "notes": […]}
or {"error": "…"}. The program text is parsed once per file name.

IP registers (`mvip`, docs/MACHINE.md "IP registers"): an optional `"ip": {"0x1c1": "0x…"}`
gives word indices plain-storage contents (`IpEnv.store`); without it every `mvip` read is an
error. A run with `mvip` accesses adds `"ipLog": [{"k", "line", "idx", "wr" | "rd", "mask"}]`
(`"rd": null`: no answer).
-/
import Lean.Data.Json
import VspaModel.Machine.Run

namespace Vspa.Machine.Main

open Lean (Json)
def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHex (s : String) : Except String Nat := do
  let cs := s.toList
  let body := match cs with
    | '0' :: 'x' :: r | '0' :: 'X' :: r => r
    | r => r
  if body.isEmpty then throw s!"bad hex '{s}'"
  body.foldlM (init := 0) fun a c =>
    match hexDigit? c with
    | some d => pure (a * 16 + d)
    | none => throw s!"bad hex '{s}'"

def toHex (digits : Nat) (n : Nat) : String :=
  let raw := String.ofList (Nat.toDigits 16 n)
  "0x" ++ String.ofList (List.replicate (digits - raw.length) '0') ++ raw

def getStr (j : Json) (k : String) : Except String String := j.getObjValAs? String k

def hexOf (j : Json) : Except String Nat := do
  match j with
  | .str s => parseHex s
  | .num n => if n.exponent == 0 && n.mantissa ≥ 0 then pure n.mantissa.toNat else throw "bad number"
  | _ => throw "expected a hex string"

/-- Render every `pc N` in a message as `line L` of the source. -/
def locate (p : MProg) (m : String) : String := Id.run do
  let parts := m.splitOn "pc "
  let mut out := parts.headD ""
  for q in parts.drop 1 do
    let ds := q.takeWhile Char.isDigit
    match ds.toNat? with
    | some n => out := out ++ s!"line {p.line n}" ++ (q.drop ds.length).toString
    | none => out := out ++ "pc " ++ q
  return out

def runOne (cache : IO.Ref (Std.HashMap String MProg)) (j : Json) : IO Json := do
  let res : ExceptT String IO Json := do
    let file ← getStr j "file"
    let entry ← getStr j "entry"
    let prog ← do
      match (← cache.get)[file]? with
      | some p => pure p
      | none =>
        let src ← IO.FS.readFile file
        let p ← liftExcept (load file src (Vspa.Sx.predefined 16))
        cache.modify (·.insert file p)
        pure p
    let mut s : St := {}
    -- registers
    if let .ok (.obj kvs) := j.getObjVal? "regs" then
      for ⟨k, v⟩ in kvs.toArray do
        let some r := parseReg? k | throw s!"bad register {k}"
        let x ← liftExcept (hexOf v)
        s := s.setReg r (BitVec.ofNat 32 x)
    -- memory
    if let .ok (.arr ms) := j.getObjVal? "mem" then
      for m in ms do
        let addr ← liftExcept (hexOf (← liftExcept (m.getObjVal? "addr")))
        if addr % 2 != 0 then throw "odd memory address"
        let .ok (.arr ws) := m.getObjVal? "words" | throw "mem.words"
        let mut wa := addr / 2
        let mut dm := s.dmem
        for w in ws do
          dm := dm.insert wa (BitVec.ofNat 32 (← liftExcept (hexOf w)))
          wa := wa + 1
        s := { s with dmem := dm }
    -- IP registers: plain storage with these initial words (`IpEnv.store`); without "ip" every
    -- `mvip` read faults
    if let .ok (.obj kvs) := j.getObjVal? "ip" then
      let mut init : Std.HashMap Nat Word := {}
      for ⟨k, v⟩ in kvs.toArray do
        let i ← liftExcept (parseHex k)
        init := init.insert i (BitVec.ofNat 32 (← liftExcept (hexOf v)))
      s := { s with ipRead := IpEnv.store (init[·]?) }
    let some e := prog.labels.lookup entry | throw s!"no label {entry}"
    let t ← liftExcept ((runFuelSw prog 10_000_000 { s with pc := e }).mapError (locate prog))
    let mut outs : Array Json := #[]
    if let .ok (.arr os) := j.getObjVal? "out" then
      for o in os do
        let addr ← liftExcept (hexOf (← liftExcept (o.getObjVal? "addr")))
        let n ← liftExcept (o.getObjValAs? Nat "n")
        let ws := (List.range n).toArray.map fun i => Json.str (toHex 8 (t.memWord (addr / 2 + i)).toNat)
        let us := ((List.range n).filter fun i => t.memWordU (addr / 2 + i)).toArray.map (fun (i : Nat) => Json.num (i : Lean.JsonNumber))
        outs := outs.push (Json.mkObj [("addr", Json.str (toHex 4 addr)), ("words", Json.arr ws),
                                       ("undef", Json.arr us)])
    let mut regs : List (String × Json) := []
    if let .ok (.arr rs) := j.getObjVal? "regsOut" then
      for r in rs do
        let .str nm := r | throw "regsOut"
        let some rg := parseReg? nm | throw s!"bad register {nm}"
        regs := regs ++ [(nm, Json.str (toHex 8 (t.reg rg).toNat))]
    let ipJ : Array Json := t.ipLog.map fun a =>
      let h (w : Word) := Json.str (toHex 8 w.toNat)
      let base := [("k", Json.num a.k), ("line", Json.num (prog.line a.pc)), ("idx", Json.str (toHex 3 a.idx))]
      match a.op with
      | .wr v m => Json.mkObj (base ++ [("wr", h v), ("mask", h m)])
      | .rd m got => Json.mkObj (base ++ [("rd", got.elim Json.null h), ("mask", h m)])
    -- (only when there were accesses: the output of a routine without mvip is as before)
    let ipOut := if ipJ.isEmpty then [] else [("ipLog", Json.arr ipJ)]
    return Json.mkObj [("out", Json.arr outs), ("regs", Json.mkObj regs), ("bundles", Json.num t.k),
                       ("notes", Json.arr (t.notes.toList.eraseDups.toArray.map (Json.str ∘ locate prog)))] |>.mergeObj
             (Json.mkObj ipOut)
  match ← res.run with
  | .ok v => pure v
  | .error e => pure (Json.mkObj [("error", Json.str e)])
where
  liftExcept {α} (e : Except String α) : ExceptT String IO α := ExceptT.mk (pure e)

def main (_args : List String) : IO UInt32 := do
  let cache ← IO.mkRef ({} : Std.HashMap String MProg)
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let ln ← stdin.getLine
    if ln.isEmpty then break
    if ln.trimAscii.isEmpty then continue
    match Json.parse ln with
    | .ok j => stdout.putStrLn (← runOne cache j).compress
    | .error e => stdout.putStrLn (Json.mkObj [("error", Json.str s!"bad json: {e}")]).compress
    stdout.flush
  return 0

end Vspa.Machine.Main

def main (args : List String) : IO UInt32 := Vspa.Machine.Main.main args
