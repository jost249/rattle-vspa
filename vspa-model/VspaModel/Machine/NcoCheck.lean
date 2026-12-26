/-
`vspa-nco`: the Lean machine's side of the NCO check (oracle/probe_nco.py).

    vspa-nco PROBE.sx < runs

Each line of `runs` is `NAME K F G2`: run routine `_p_NAME` of the probe program with g0 = K,
g1 = F, g2 = G2 (a0..a2 point at three output lines). For each run one line is printed:
`NAME g0 g1 S1 S2 … rd: T1 T2 …` with the routine's returned g0, g1 (hex), per `wr.fn` the
sample it wrote as `mode:k:f:idx` (`-` if the model does not know it), and per `rd S1` under
`S1nco` the sample it loaded. The ISS driver compares each
sample's words with the ISS words of a fresh run of that (mode, k, f, idx).
-/
import VspaModel.Machine.Run

open Vspa Vspa.Machine

def modeName : NcoMode → String
  | .normal => "normal" | .radix2 => "radix2" | .singles => "singles"

def hex (w : BitVec 32) : String := "0x" ++ String.ofList (Nat.toDigits 16 w.toNat)

def sampleText : Option NcoSample → String
  | some x => s!"{modeName x.mode}:{x.k}:{x.f.toNat}:{x.idx.toNat}"
  | none => "-"

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "usage: vspa-nco PROBE.sx < runs"; return 2
  let src ← IO.FS.readFile file
  let p ← IO.ofExcept (load file src (Sx.predefined 16))
  let stdin ← IO.getStdin
  let mut bad := 0
  repeat
    let ln := (← stdin.getLine).trimAscii.toString
    if ln.isEmpty then break
    match ln.splitOn " " with
    | [name, k, f, g2] =>
      let w (t : String) : BitVec 32 := BitVec.ofNat 32 t.toNat!
      let s0 : St := {}
      let s0 := (((s0.setReg ⟨false, 0⟩ (w k)).setReg ⟨false, 1⟩ (w f)).setReg ⟨false, 2⟩ (w g2))
      let s0 := ((s0.setReg ⟨true, 0⟩ 0x1000#32).setReg ⟨true, 1⟩ 0x1040#32).setReg ⟨true, 2⟩ 0x1080#32
      match run p s!"_p_{name}" s0 with
      | .ok t =>
        let outs := t.nco.out.toList.map sampleText
        let rds := t.nco.rd.toList.map (sampleText ∘ some)
        IO.println s!"{name} {hex (t.reg ⟨false, 0⟩)} {hex (t.reg ⟨false, 1⟩)} {" ".intercalate outs} rd: {" ".intercalate rds}"
      | .error e => IO.println s!"{name} error {e}"; bad := bad + 1
    | _ => IO.eprintln s!"bad line: {ln}"; return 2
  return if bad == 0 then 0 else 1
