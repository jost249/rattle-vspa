/-
`vspa-full`: run whole programs, scalar code and the kernels it calls, on `Machine.Full`
(docs/MACHINE.md, "The whole program"; tests/full).

JSON Lines on stdin, one run per line, all numbers decimal:

  {"text": "cases.sx", "kernels": ["bitrev.sx"], "syms": {"_g_mem": 2816}, "entry": "_bk_3",
   "regs": {"a0": 2816, "g0": 5}, "sp": 16384, "below": 2, "fuel": 1000000,
   "mem": [[2816, [1, 2, 3]]], "out": [[2816, 32]], "regsOut": ["g0"]}

`scalars`: further scalar texts, which call nothing. `"ip": [[27, 0]]`: IP words that hold what is written to them, with their first
values; other IP words answer no read. `{"forms": true}` alone asks for the spellings that `tests/full/diff_forms.py` and `diff_vec.py` run. `mem` and `out`: a half-word address with 32-bit words, or a word count. Answer: `{"out": [[…]], "undef":
[[…]], "regs": {…}, "bundles": N, "left": "_name" | null}` (`left`: the routine outside the program where
the run stopped), or `{"error": "…"}`. A text is read once per set of texts and symbols.
`{"text": …, "check": true}`: the bundles that break `Full.early`, as lines, and the instructions that no
machine op stands for.
-/
import Lean.Data.Json
import VspaModel.Machine.Full
import VspaModel.Machine.Forms

namespace Vspa.Machine.Full.Main
open Lean (Json)

abbrev E := ExceptT String IO

def lift {α} (e : Except String α) : E α := ExceptT.mk (pure e)

def readProg (file : String) : E MProg := do
  lift (load file (← IO.FS.readFile file) (Vspa.Sx.predefined 16))

def getProg (cache : IO.Ref (Std.HashMap String Prog)) (j : Json) : E Prog := do
  let text ← lift (j.getObjValAs? String "text")
  let ks := (j.getObjValAs? (Array String) "kernels").toOption.getD #[]
  let symJ := (j.getObjVal? "syms").toOption.getD (Json.mkObj [])
  let more := (j.getObjValAs? (Array String) "scalars").toOption.getD #[]
  let key := s!"{text} {ks} {more} {symJ.compress}"
  if let some p := (← cache.get)[key]? then return p
  let mut syms : Std.HashMap String Int := {}
  if let .obj kvs := symJ then
    for ⟨k, v⟩ in kvs.toArray do syms := syms.insert k (← lift v.getInt?)
  let kp ← ks.toList.mapM readProg
  let t ← readProg text
  let p := link t kp (syms[·]?) (more := ← more.toList.mapM readProg)
  cache.modify (·.insert key p)
  return p

def words (a : Array Word) : Json := .arr (a.map fun w => .num w.toNat)

def runOne (cache : IO.Ref (Std.HashMap String Prog)) (j : Json) : IO Json := do
  if (j.getObjValAs? Bool "forms").toOption.getD false then
    return Json.mkObj [("iss", .arr ((Forms.ofKind .iss).toArray.map .str)), ("vec", .arr ((Forms.ofKind .vec).toArray.map .str)), ("width", .arr ((Forms.ofKind .width).toArray.map .str))]
  let res : E Json := do
    let P ← getProg cache j
    if (j.getObjValAs? Bool "check").toOption.getD false then
      let some sg := P.segs.head? | throw "no text"
      let bad := sg.p.code.toList.flatMap (·.filterMap fun | .unsupported u => some u | _ => none)
      return Json.mkObj [("early", .arr ((early sg).toArray.map fun k => .num (sg.p.line k))),
                         ("unsupported", .arr (bad.eraseDups.toArray.map .str))]
    let mut m : Machine.St := {}
    if let .ok (.obj kvs) := j.getObjVal? "regs" then
      for ⟨k, v⟩ in kvs.toArray do
        let some r := parseReg? k | throw s!"bad register {k}"
        m := m.setReg r (BitVec.ofNat 32 (← lift v.getNat?))
    for (a, ws) in (j.getObjValAs? (Array (Nat × Array Nat)) "mem").toOption.getD #[] do
      if a % 2 != 0 then throw "odd memory address"
      let mut w := a / 2
      for x in ws do
        m := { m with dmem := m.dmem.insert w (BitVec.ofNat 32 x) }
        w := w + 1
    let ip := (j.getObjValAs? (Array (Nat × Nat)) "ip").toOption.getD #[]
    unless ip.isEmpty do
      m := { m with ipRead := IpEnv.store fun i => (ip.find? (·.1 == i)).map fun x => BitVec.ofNat 32 x.2 }
    let nat := fun (k : String) (d : Nat) => (j.getObjValAs? Nat k).toOption.getD d
    let s : St := { m, sp := BitVec.ofNat 32 (nat "sp" 0), below := nat "below" 1, gPrev := m.g }
    let t ← lift (run P (← lift (j.getObjValAs? String "entry")) s (nat "fuel" 10_000_000))
    let outs := (j.getObjValAs? (Array (Nat × Nat)) "out").toOption.getD #[]
    let regs := (j.getObjValAs? (Array String) "regsOut").toOption.getD #[]
    let regJ := regs.toList.filterMap fun r => (parseReg? r).map fun x => (r, Json.num (t.m.reg x).toNat)
    return Json.mkObj [
      ("out", .arr (outs.map fun (a, n) => words ((Array.range n).map fun i => t.m.memWord (a / 2 + i)))),
      ("undef", .arr (outs.map fun (a, n) => .arr (((Array.range n).filter fun i => t.m.memWordU (a / 2 + i)).map
        fun (i : Nat) => .num i))),
      ("regs", Json.mkObj regJ), ("sp", .num t.sp.toNat), ("bundles", .num t.m.k),
      ("left", (t.out.map Json.str).getD .null)]
  match ← res.run with
  | .ok v => pure v
  | .error e => pure (Json.mkObj [("error", .str e)])

def main : IO UInt32 := do
  let cache ← IO.mkRef ({} : Std.HashMap String Prog)
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let ln ← stdin.getLine
    if ln.isEmpty then break
    if ln.trimAscii.isEmpty then continue
    let r ← match Json.parse ln with
      | .ok j => runOne cache j
      | .error e => pure (Json.mkObj [("error", .str s!"bad json: {e}")])
    stdout.putStrLn r.compress
    stdout.flush
  return 0

end Vspa.Machine.Full.Main

def main (_ : List String) : IO UInt32 := Vspa.Machine.Full.Main.main
