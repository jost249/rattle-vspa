/-
`vspa-eval`: evaluates single operations (docs/GUIDE.md).

Reads JSON Lines on stdin, one operation per line, and writes each input object back
with `"out"` and `"src": "lean"` added. Values are hex strings of raw bits.

  lake exe vspa-eval [--cfg manual|ieee] < vectors.jsonl > results.jsonl
  lake exe vspa-eval --selftest

`--cfg` selects the corner-case semantics (`Cfg.manual` is the default; `Cfg.ieee` is the
mode for a comparison with a computer's IEEE arithmetic).
-/
import Lean.Data.Json
import VspaModel.Arith.Lane

namespace Vspa.Arith.Eval

open Lean (Json)

/-! ## Hex helpers -/

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHex (s : String) : Except String Nat := do
  let body := if s.startsWith "0x" || s.startsWith "0X" then s.drop 2 else s.toSlice
  if body.isEmpty then throw s!"bad hex '{s}'"
  body.foldl (init := (pure 0 : Except String Nat)) fun acc c => do
    let a ← acc
    match hexDigit? c with
    | some d => pure (a * 16 + d)
    | none => throw s!"bad hex '{s}'"

def toHex (digits : Nat) (n : Nat) : String :=
  let raw := String.ofList (Nat.toDigits 16 n)
  "0x" ++ String.ofList (List.replicate (digits - raw.length) '0') ++ raw

def hexBits (w : Nat) (s : String) : Except String (BitVec w) := do
  let n ← parseHex s
  if n < 2 ^ w then pure (BitVec.ofNat w n) else throw s!"'{s}' does not fit in {w} bits"

def jF32 (x : F32) : Json := Json.str (toHex 8 x.toNat)
def jH16 (x : Half) : Json := Json.str (toHex 4 x.toNat)

def getStr (j : Json) (k : String) : Except String String := do
  (← j.getObjVal? k).getStr?

def getF32 (j : Json) (k : String) : Except String F32 := do hexBits 32 (← getStr j k)
def getH16 (j : Json) (k : String) : Except String Half := do hexBits 16 (← getStr j k)

def getC32 (j : Json) (k : String) : Except String C32 := do
  let arr ← (← j.getObjVal? k).getArr?
  if h : arr.size = 2 then
    let re ← hexBits 32 (← arr[0].getStr?)
    let im ← hexBits 32 (← arr[1].getStr?)
    pure (re, im)
  else throw s!"'{k}' must be a pair [re, im]"

/-! ## One operation -/

def getArr (j : Json) (k : String) : Except String (Array Json) := do
  (← j.getObjVal? k).getArr?

def getF32Arr (j : Json) (k : String) : Except String (Array F32) := do
  (← getArr j k).mapM fun x => do hexBits 32 (← x.getStr?)

def getH16Arr (j : Json) (k : String) : Except String (Array Half) := do
  (← getArr j k).mapM fun x => do hexBits 16 (← x.getStr?)

def getC32Arr (j : Json) (k : String) : Except String (Array C32) := do
  (← getArr j k).mapM fun x => do
    let p ← x.getArr?
    if h : p.size = 2 then pure (← hexBits 32 (← p[0].getStr?), ← hexBits 32 (← p[1].getStr?))
    else throw s!"'{k}' must hold [re, im] pairs"

def needLen {α} (op : String) (n : Nat) (xs : Array α) : Except String Unit :=
  if xs.size = n then pure () else throw s!"{op}: expected {n} elements, got {xs.size}"

def jC32 (z : C32) : Json := Json.arr #[jF32 z.1, jF32 z.2]

/-- The operations, those of round 1 and of round 2. Round-2 ops are always evaluated with
the lane API (`Cfg.manual`, the ISS semantics); `--cfg` only affects round-1 ops. -/
def evalOp (cfg : Cfg) (j : Json) : Except String Json := do
  match ← getStr j "op" with
  -- round 1
  | "smad" => pure (jF32 (smad cfg (← getF32 j "a") (← getF32 j "b") (← getF32 j "c")))
  | "smul" => pure (jF32 (smul cfg (← getF32 j "a") (← getF32 j "b")))
  | "sadd" => pure (jF32 (saddAu cfg (← getF32 j "a") (← getF32 j "b")))
  | "cmad" => pure (jC32 (cmad cfg (← getC32 j "a") (← getC32 j "b") (← getC32 j "c")))
  | "st_hfx" => pure (jH16 (stHfx cfg (← getF32 j "a")).bits)
  | "ld_hfx" => pure (jF32 (ldHfx ⟨← getH16 j "a"⟩))
  -- round 2 (lane API)
  | "smad64" => pure (jF32 (Lane.rmad (← getF32 j "a") (← getF32 j "b") (← getF32 j "c")))
  | "smad_chs" => pure (jF32 (Lane.rmad (Lane.fneg (← getF32 j "a")) (← getF32 j "b") (← getF32 j "c")))
  | "smad_abs" => pure (jF32 (Lane.rmad (Lane.fabs (← getF32 j "a")) (← getF32 j "b") (← getF32 j "c")))
  | "smul_z" => pure (jF32 (Lane.rmad (← getF32 j "a") (← getF32 j "b") Lane.zero))
  | "cmad_conj" =>
      let (ar, ai) ← getC32 j "a"
      pure (jC32 (Lane.cmad (ar, Lane.fneg ai) (← getC32 j "b") (← getC32 j "c")))
  | "smad_bc" =>
      let as ← getF32Arr j "a"
      let bs ← getF32Arr j "b"
      let cs ← getF32Arr j "c"
      needLen "smad_bc a" 32 as; needLen "smad_bc b" 32 bs; needLen "smad_bc c" 32 cs
      let k ← (← j.getObjVal? "k").getNat?
      if h : k < as.size then
        pure (Json.arr ((bs.zip cs).map fun (b, c) => jF32 (Lane.rmad as[k] b c)))
      else throw "smad_bc: k out of range"
  | "rmac3" =>
      let as ← getF32Arr j "a"; let bs ← getF32Arr j "b"
      needLen "rmac3 a" 3 as; needLen "rmac3 b" 3 bs
      pure (jF32 ((as.zip bs).foldl (fun v (a, b) => Lane.rmac v a b) (← getF32 j "c")))
  | "rmac4clr" =>
      let as ← getF32Arr j "a"; let bs ← getF32Arr j "b"
      needLen "rmac4clr a" 4 as; needLen "rmac4clr b" 4 bs
      pure (jF32 ((as.zip bs).foldl (fun v (a, b) => Lane.rmac v a b) Lane.zero))
  | "cmac3" =>
      let as ← getC32Arr j "a"; let bs ← getC32Arr j "b"
      needLen "cmac3 a" 3 as; needLen "cmac3 b" 3 bs
      pure (jC32 ((as.zip bs).foldl (fun v (a, b) => Lane.cmac v a b) (← getC32 j "c")))
  | "mads" => pure (jF32 (Lane.mads (← getF32 j "a") (← getF32 j "b") (← getF32 j "c")))
  | "maf" =>
      let v := Lane.rmad (← getF32 j "a") (← getF32 j "b") (← getF32 j "c")
      pure (jF32 (Lane.maf v (← getF32 j "d") (← getF32 j "e")))
  | "smad_hfx" =>
      let x := Lane.rmad (Lane.rdHfx ⟨← getH16 j "a"⟩) (Lane.rdHfx ⟨← getH16 j "b"⟩) (Lane.rdHfx ⟨← getH16 j "c"⟩)
      pure (jH16 (Lane.wrHfx x).bits)
  | "cmad_hfx" =>
      let hs (k : String) : Except String C32 := do
        let p ← getH16Arr j k
        needLen s!"cmad_hfx {k}" 2 p
        pure (Lane.rdHfx ⟨p[0]!⟩, Lane.rdHfx ⟨p[1]!⟩)
      let z := Lane.cmad (← hs "a") (← hs "b") (← hs "c")
      pure (Json.arr #[jH16 (Lane.wrHfx z.1).bits, jH16 (Lane.wrHfx z.2).bits])
  | "ld_half" => pure (jF32 (Lane.ldHf (← getH16 j "a")))
  | "st_half" =>
      -- the ISS stores `T(a·1 + (−0))`, then converts
      let x := Lane.rmad (← getF32 j "a") Lane.one 0x80000000#32
      pure (jH16 (Lane.stHf x))
  | op => throw s!"op '{op}' not implemented"

def processLine (cfg : Cfg) (line : String) : String :=
  match Json.parse line with
  | .error e =>
      (Json.mkObj [("out", Json.null), ("err", Json.str s!"bad JSON: {e}"), ("src", "lean")]).compress
  | .ok j =>
      let j' := match evalOp cfg j with
        | .ok out => (j.setObjVal! "out" out).setObjVal! "src" "lean"
        | .error e => ((j.setObjVal! "out" Json.null).setObjVal! "err" (Json.str e)).setObjVal! "src" "lean"
      j'.compress

/-! ## Self test: `ldHfx` (BitVec cascade) against the generic exact encoder, all 2^16 inputs -/

def selftest : IO UInt32 := do
  let mut bad := 0
  for i in [0:65536] do
    let got := ldHfx ⟨BitVec.ofNat 16 i⟩
    let spec := fun cfg => roundEnc cfg ⟨decide (i ≥ 0x8000), i % 0x8000, -15⟩
    unless spec Cfg.manual == got && spec Cfg.ieee == got do
      bad := bad + 1
      if bad ≤ 10 then
        IO.println s!"ld_hfx {toHex 4 i}: {toHex 8 got.toNat} ≠ {toHex 8 (spec Cfg.manual).toNat}"
  IO.println s!"selftest ld_hfx vs roundEnc: {65536 - bad}/65536 agree"
  return if bad == 0 then 0 else 1

end Vspa.Arith.Eval

open Vspa.Arith Vspa.Arith.Eval in
def main (args : List String) : IO UInt32 := do
  if args.contains "--selftest" then return (← selftest)
  let cfg ← match args with
    | ["--cfg", "ieee"] => pure Cfg.ieee
    | ["--cfg", "manual"] | [] => pure Cfg.manual
    | _ =>
      IO.eprintln "usage: vspa-eval [--cfg manual|ieee] < in.jsonl > out.jsonl | vspa-eval --selftest"
      return 2
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let line := line.trimAscii.toString
    if line.isEmpty then continue
    stdout.putStrLn (processLine cfg line)
  stdout.flush
  return 0
