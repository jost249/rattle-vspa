/-
The certificate of a packed text (Pack/BlockCheck.lean), read off the bundle of every op. A tool: what
it returns is checked by `checkCert`, so nothing here is trusted.
-/
import VspaModel.Pack.BlockCheck
import VspaModel.Pack.PackedRun
import VspaModel.Backend.Driver

namespace Vspa.Pack.CertOf
open Vspa Vspa.Backend Vspa.Pack Vspa.Pack.BlockEnd Vspa.Pack.BlockCheck

def isC : Op → Bool | .jmp _ | .jmpc _ _ | .jmpR _ | .rts | .jsrExt _ | .setLoop _ | .loopEnd _ => true | _ => false

/-- The certificate of a packed text: `pos` is the bundle of every op, `size` the bundle count. -/
def certOf (ops : Array Op) (pos : Array Nat) (size : Nat) : List Cert := Id.run do
  let mut st : Array Bool := Array.replicate (ops.size + 4) false
  st := (st.set! 0 true).set! ops.size true
  for i in [0:ops.size] do
    match ops[i]! with
    | .jmp t | .jmpc _ t | .mvLabel _ t | .loopEnd t => st := st.set! t true
    | _ => pure ()
    if isC ops[i]! then st := st.set! (i + tailLen [ops[i]!]) true
  let starts := (List.range (ops.size + 1)).filter (st[·]!)
  let mut cert := []
  let mut s0 := 0
  for (a, e) in starts.zip (starts.drop 1) do
    let ci := (List.range (e - a)).find? (fun i => isC ops[a + i]!)
    let tl := match ci with | some i => tailLen [ops[a + i]!] | none => 0
    let s1 := match ci with
      | some i => pos[a + i]! + tl
      | none => if e = ops.size then size else pos[e]!
    let kc := s1 - s0 - tl
    -- a dropped `nop` counts to the last bundle before the jump; ops may share the bundle of a loop's end
    let last := if let some i := ci then (if ops[a + i]! matches .loopEnd _ then kc else kc - 1) else kc - 1
    let pl := (List.range (ci.getD (e - a))).map fun j => min (pos[a + j]! - s0) last
    cert := (pl.length, ci.isSome, kc, pl) :: cert
    s0 := s1
  return cert.reverse

/-- `0x1e00` or decimal. -/
def number (s : String) : Option Nat :=
  if s.startsWith "0x" then
    let ds := (s.drop 2).toString.toList
    if ds.isEmpty || !ds.all Char.isHexDigit then none else
      some (ds.foldl (fun n c => 16 * n + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0)
  else s.toNat?

/-- What differs between the packed program of a certificate and the bundles `bs` of the packed text:
jump targets and label addresses are renumbered from op indices to bundle indices. Also the counts of
ops and bundles. -/
def differs (bl : List Blk) (bs : List (List Op)) : Except String (List String × Nat × Nat) := do
  let mut starts : List (Nat × Nat × Blk) := []
  let mut a := 0
  let mut s := 0
  for b in bl do
    starts := (a, s, b) :: starts
    a := a + b.ops.length
    s := s + b.n
  let lab := fun t => if t = a then some s else (starts.find? (·.1 == t)).map (·.2.1)
  let mut bad := []
  for (o, p, b) in starts do
    for k in [0:b.n] do
      let want ← match (pbOf bl).bundle (o + k) with
        | some l => (l.filter notNop).mapM fun op => PackedRun.retarget lab op
        | none => throw s!"no bundle at {o + k}"
      if !((bs[p + k]?.map (·.filter notNop)) == some want) then
        bad := s!"bundle {p + k}: {repr bs[p + k]?} / {repr want}" :: bad
  if s != bs.length then bad := s!"{s} bundles, the text has {bs.length}" :: bad
  return (bad, a, s)

end Vspa.Pack.CertOf
