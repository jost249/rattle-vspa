/-
`vspa-pack legal`          — stdin: one bundle per line (`op; op; …`); stdout per line:
                             `<1|0> <word hex or ->` (legality, and the word vspa-as encodes)
`vspa-pack corpus FILES`   — every VCPU bundle of the (preprocessed) files must be legal; prints
                             the illegal ones and a count
`vspa-pack coissue FILES`  — bundles of the files with two or more core-family ops (A/B/C/S/D),
                             per family set and per mnemonic pair (PACK.md, scalar throughput)
`vspa-pack ragcheck FILES` — `RagSound.ragCheck` on every op of the files: the ops that change the
                             address generators, per mnemonic, and every disagreement
`vspa-pack covered FILES`  — every op by mnemonic: count, covered, covered before the allow-list,
                             decoded by the machine
`vspa-pack allowcheck JSON [FILES]` — every form of the target description and every op of the
                             files is covered by the dependence model only with a footprint check
`vspa-pack measure [--emit DIR] FILES` — re-packetize every straight-line block (Pack/Measure.lean);
                             per file: blocks, bundles before/after, failures; `--emit` writes the
                             re-packed source as DIR/<file name>
-/
import VspaModel.Pack.Legal
import VspaModel.Pack.Api
import VspaModel.Pack.DepsCheck
import VspaModel.Pack.Slots
import Lean.Data.Json
import Std.Data.HashMap

open Vspa Vspa.Encode Vspa.Pack

def hex16 (w : Nat) : String :=
  let h := String.ofList (Nat.toDigits 16 w)
  String.ofList (List.replicate (16 - h.length) '0') ++ h

def ctx0 : Ctx := asmCtx0

def legalLine (ctx : Ctx) (ln : String) : String :=
  let ops := (ln.splitOn ";").map trimS |>.filter (· != "")
  let ok := legalBundle (ops.map (mkOp ctx {}))
  let w := match encodeBundle ctx { ops, labels := [], line := 0, syms := {} } with
    | .ok w => hex16 w
    | .error _ => "-"
  s!"{if ok then 1 else 0} {w}"

def corpus (ctx : Ctx) (files : List String) : IO UInt32 := do
  let mut n := 0
  let mut bad := 0
  for f in files do
    let text ← IO.FS.readFile f
    let lines := (text.splitOn "\n").toArray.zipIdx.map (fun (t, k) => (k + 1, t))
    match (run lines).run {} with
    | .error e => IO.eprintln s!"{f}: {e}"; return 2
    | .ok ((), st) =>
      for (_, items) in st.secs do
        for it in items do
          if let .bundle b := it then
            n := n + 1
            if !legalBundle (b.ops.map (mkOp ctx b.syms)) then
              bad := bad + 1
              IO.println s!"illegal {f}:{b.line}: {"; ".intercalate b.ops}"
  IO.println s!"bundles {n} illegal {bad}"
  return if bad == 0 then 0 else 1

/-- Bundles with two or more core-family ops (in the encoding vspa2-as picks), by family set and
by (family:mnemonic) list, with one example each. -/
def coissue (ctx : Ctx) (files : List String) : IO UInt32 := do
  let core (f : Target.Family) : Bool := f != .V && f != .Z && f != .X
  let fam (f : Target.Family) : String := (reprStr f).splitOn "." |>.getLastD "?"
  let mut n := 0
  let mut multi := 0
  let mut byFam : Std.HashMap String Nat := {}
  let mut byMn : Std.HashMap String (Nat × String) := {}
  for f in files do
    let text ← IO.FS.readFile f
    let lines := (text.splitOn "\n").toArray.zipIdx.map (fun (t, k) => (k + 1, t))
    match (run lines).run {} with
    | .error e => IO.eprintln s!"{f}: {e}"; return 2
    | .ok ((), st) =>
      for (_, items) in st.secs do
        for it in items do
          if let .bundle b := it then
            n := n + 1
            if let .ok (_, encs) := encodeBundleP ctx b then
              let cs := encs.filter fun (_, c, _) => core c.family
              if cs.length ≥ 2 then
                multi := multi + 1
                let fk := "+".intercalate ((cs.map fun (_, c, _) => fam c.family).mergeSort (· ≤ ·))
                byFam := byFam.insert fk (byFam.getD fk 0 + 1)
                let mk := " | ".intercalate
                  ((cs.map fun (o, c, _) => s!"{fam c.family}:{mnLower o}").mergeSort (· ≤ ·))
                let (k, e) := byMn.getD mk (0, "; ".intercalate (cs.map (·.1)))
                byMn := byMn.insert mk (k + 1, e)
  IO.println s!"bundles {n} with-2+-core-ops {multi}"
  for (k, v) in byFam.toList.mergeSort (fun a b => a.2 ≥ b.2) do IO.println s!"families {v} {k}"
  for (k, (v, e)) in byMn.toList.mergeSort (fun a b => a.2.1 ≥ b.2.1) do
    IO.println s!"pair {v} {k}  e.g. {e}"
  return 0

def ragcheck (files : List String) : IO UInt32 := do
  let mut byMn : Std.HashMap String Nat := {}
  let mut bad := 0
  for f in files do
    let pr := Sx.parseFile f (← IO.FS.readFile f) (Sx.predefined 16)
    for b in pr.prog.bundles do
      for ins in b.insns do
        let i := Machine.decode ins
        if RagSound.phase i != 0 || (List.range 5).any (Machine.touches [i] ·) then
          let m := Sx.lowerS ins.mnemonic
          byMn := byMn.insert m (byMn.getD m 0 + 1)
        -- generator writes the model names for an op the machine does not read
        let e := effOf ins
        if (match i with | .unsupported _ => true | _ => false) && e.covered &&
            e.writes.any (fun (r, _) => match r with | .ptr _ | .incr _ | .rng _ _ => true | _ => false) then
          let m := "(no machine model) " ++ Sx.lowerS ins.mnemonic
          byMn := byMn.insert m (byMn.getD m 0 + 1)
        if let some why := RagSound.ragCheck ins then
          bad := bad + 1
          IO.println s!"{f}:{b.line}: {why}"
  for (k, v) in byMn.toList.mergeSort (fun a b => a.2 ≥ b.2) do IO.println s!"op {v} {k}"
  let total (pre : Bool) := byMn.fold (fun a k v => if k.startsWith "(no machine model)" == pre then a + v else a) 0
  IO.println s!"generator ops checked {total false} disagreements {bad}; without a machine model {total true}"
  return if bad == 0 then 0 else 1

/-- Every op of the files by mnemonic: covered by the dependence model or not, decoded by the
machine or not (`effRaw` is the model before the allow-list). -/
def coveredList (files : List String) : IO UInt32 := do
  let mut byMn : Std.HashMap String (Nat × Nat × Nat × Nat) := {}
  let mut lost : Std.HashMap String String := {}
  for f in files do
    let pr := Sx.parseFile f (← IO.FS.readFile f) (Sx.predefined 16)
    for b in pr.prog.bundles do
      for ins in b.insns do
        let m := Sx.lowerS ins.mnemonic
        let dec := match Machine.decode ins with | .unsupported _ => 0 | _ => 1
        if (effRaw ins).covered && (evidence ins).isNone then
          let why := match machineFoot (Machine.decode ins) with
            | some fo => (footCheck fo (effRaw ins)).getD "?"
            | none => "no machine footprint"
          let key := m ++ " | " ++ opShape ins ++ " | " ++ why
          if !lost.contains key then
            lost := lost.insert key (Sx.lowerS ins.mnemonic ++ " " ++ ", ".intercalate ins.operands)
        let (a, c, r, d) := byMn.getD m (0, 0, 0, 0)
        byMn := byMn.insert m (a + 1, c + (if (effOf ins).covered then 1 else 0),
          r + (if (effRaw ins).covered then 1 else 0), d + dec)
  IO.println "count covered rawCovered machineDecoded mnemonic"
  for (k, (a, c, r, d)) in byMn.toList.mergeSort (fun a b => a.2.1 ≥ b.2.1) do
    IO.println s!"{a} {c} {r} {d} {k}"
  for (k, e) in lost.toList.mergeSort (fun a b => a.1 ≤ b.1) do IO.println s!"lost {k}  e.g. {e}"
  return 0

/-- Every mnemonic of the target description (`encoding/vspa2_insns.json`, one example spelling
`rep` per form) and every op of the files: covered only with a footprint check
(`DepsCheck.allowCheck`); and every `scalarForms` entry is a checked spelling. -/
def allowcheck (json : String) (files : List String) : IO UInt32 := do
  let mut bad := 0
  for f in DepsCheck.formsCheck do
    IO.println s!"scalarForms entry `{f}` is not the spelling of a checked op"; bad := bad + 1
  let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile json))
  let arr ← IO.ofExcept j.getArr?
  let mut forms := 0; let mut cov := 0; let mut noParse := 0
  let mut mns : Std.HashSet String := {}
  for x in arr do
    let rep ← IO.ofExcept (x.getObjValAs? String "rep")
    let mn ← IO.ofExcept (x.getObjValAs? String "mnemonic")
    mns := mns.insert mn
    forms := forms + 1
    match Sx.parseInsn rep.toList with
    | none => noParse := noParse + 1; IO.println s!"{json}: `{rep}` does not parse"; bad := bad + 1
    | some ins =>
      if (effOf ins).covered then cov := cov + 1
      if let some why := DepsCheck.allowCheck ins then IO.println s!"{json}: {why}"; bad := bad + 1
  let mut ops := 0
  for f in files do
    let pr := Sx.parseFile f (← IO.FS.readFile f) (Sx.predefined 16)
    for b in pr.prog.bundles do
      for ins in b.insns do
        ops := ops + 1
        if let some why := DepsCheck.allowCheck ins then
          IO.println s!"{(f.splitOn "/").getLastD f}:{b.line}: {why}"; bad := bad + 1
  IO.println s!"allowcheck: {mns.size} mnemonics, {forms} forms ({cov} covered), {ops} corpus ops, {bad} failures"
  return if bad == 0 then 0 else 1

def measureFile (ctx : Encode.Ctx) (f : String) (emit : Option String) :
    IO (Nat × Nat × Nat × Nat × Nat) := do
  let src ← IO.FS.readFile f
  let name := (f.splitOn "/").getLastD f
  match packSource src f ctx with
  | .error why =>
    IO.eprintln s!"{f}: skipped ({why})"
    return (0, 0, 0, 0, 0)
  | .ok o =>
    for (ln, n, why) in o.kept do IO.eprintln s!"{name}:{ln}: block of {n} kept ({why})"
    if let some dir := emit then IO.FS.writeFile (dir ++ "/" ++ name) o.text
    IO.println s!"{name} blocks {o.blocks} bundles {o.before} -> {o.after} (greedy {o.greedy}) kept {o.kept.length}"
    return (o.blocks, o.before, o.after, o.greedy, o.kept.length)

def main (args : List String) : IO UInt32 := do
  let ctx := ctx0
  match args with
  | ["legal"] =>
    let stdin ← IO.getStdin
    let mut out := #[]
    repeat
      let ln ← stdin.getLine
      if ln.isEmpty then break
      out := out.push (legalLine ctx (rtrimS ln))
    IO.println ("\n".intercalate out.toList)
    return 0
  | ["subfields"] =>
    IO.println (repr vSubfields)
    return 0
  | ["slots", out] =>
    -- the LLVM backend's VSPAGenSlots.inc (Pack/Slots.lean)
    IO.FS.writeFile out Slots.render
    return 0
  | "corpus" :: files => corpus ctx files
  | "coissue" :: files => coissue ctx files
  | "ragcheck" :: files => ragcheck files
  | "covered" :: files => coveredList files
  | "allowcheck" :: json :: files => allowcheck json files
  | "measure" :: rest =>
    let (emit, files) := match rest with
      | "--emit" :: d :: fs => (some d, fs)
      | fs => (none, fs)
    let mut tb := 0; let mut to := 0; let mut tn := 0; let mut tr := 0; let mut tk := 0
    for f in files do
      let (b, o, n, r, k) ← measureFile ctx f emit
      tb := tb + b; to := to + o; tn := tn + n; tr := tr + r; tk := tk + k
    IO.println s!"TOTAL blocks {tb} bundles {to} -> {tn} (greedy {tr}) kept {tk}"
    return 0
  | _ => IO.eprintln "usage: vspa-pack legal | subfields | corpus FILES"; return 2
