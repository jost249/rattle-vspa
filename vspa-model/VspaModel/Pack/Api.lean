/-
The packetizer as a pass over assembly source (toolchain layer T2, docs/PACK.md).

`packSource src` re-packs every straight-line block of a program (Pack/Measure.lean) and returns
the source with the shorter blocks put in. It is the pass the backend runs after its driver
(`vspa-isel-test --pack`); `vspa-pack measure` runs it over the kernel corpus.

Contract, per block that is replaced:

* the new bundles come from `pack` (Pack/Sched.lean), so `pack_sound` holds: every bundle is
  legal (`legalBundle`), the ops keep their order, and every edge of Pack/Deps.lean is kept;
* `toEdge_sound` and `resCons_sees` (Pack/Visibility.lean) turn the kept edges into: every read
  sees the same write as in the input, under the latencies of Pack/Deps.lean. The glue between
  the two (collecting constraints from the traces) is checked per block: the new positions are
  tested against every constraint, and a failure keeps the block.

A block is kept as it is when its window holds an op whose register effects the model does not
know, when a loop around it is shorter than block + window, when its loop has a fixed size in
bundles, or when the greedy breaks an upper bound.
-/
import VspaModel.Pack.Measure
import VspaModel.Pack.RagSound
import VspaModel.Pack.Visibility

namespace Vspa.Pack
open Vspa.Sx Vspa.Timing Vspa.Encode

/-- The assembler's form indices, built once. -/
def asmCtx0 : Encode.Ctx := { vidx := formIndex false, iidx := formIndex true }

structure PackOut where
  /-- The source with every block that got shorter replaced. -/
  text : String
  blocks : Nat := 0
  /-- Bundles of all blocks before and after. -/
  before : Nat := 0
  after : Nat := 0
  /-- Bundles the greedy found, kept blocks counted at their old length. -/
  greedy : Nat := 0
  /-- Blocks kept, with their first line and the reason. -/
  kept : List (Nat × Nat × String) := []
  deriving Inhabited

/-- Re-pack the blocks of `src` (one program; `file` names it in messages). If the program
is outside what the timing checker parses (e.g. GNU-as macros): `.error` with the reason. `land`, `quiet`: see `packBlock`. -/
def packSource (src : String) (file : String := "input.sx") (ctx : Encode.Ctx := asmCtx0)
    (land quiet : Bool := false) : Except String PackOut := do
  let lines := (src.splitOn "\n").toArray.zipIdx.map (fun (t, k) => (k + 1, t))
  let symsLine : Std.HashMap Nat Syms := match (Encode.run lines).run {} with
    | .error _ => {}
    | .ok ((), st) => st.secs.foldl (fun m (_, items) => items.foldl (fun m it =>
        match it with | .bundle b => m.insert b.line b.syms | _ => m) m) {}
  let pr := parseFile file src (predefined 16)
  if let some why := pr.partialWhy then throw why
  -- the address generators' text link (Pack/RagSound.lean): checked on every op of the program
  for b in pr.prog.bundles do
    for ins in b.insns do
      if let some why := RagSound.ragCheck ins then
        throw s!"{file}:{b.line}: {why} (Deps.effOf against Machine.ragUpdate)"
  let res := measureProg pr.prog pr.entries ctx (fun l => (symsLine.get? l).getD {}) land quiet
  let mut out : PackOut := { text := src, blocks := res.blocks.size }
  let mut repl : Std.HashMap Nat String := {}
  for r in res.blocks do
    out := { out with before := out.before + r.orig }
    match r.new with
    | some k =>
      out := { out with greedy := out.greedy + k, after := out.after + Nat.min k r.orig }
      if k < r.orig then
        -- the hard rule, checked again: a replaced block holds only ops the model covers
        for bs in r.bundles do
          for ins in bs do
            if !(effOf ins (fun l => pr.prog.bundles.any (·.labels.contains l))).covered then
              throw s!"{file}: packed block at line {pr.prog.bundles[r.first]!.line} holds \
                {insnText ins}, which the dependence model does not cover (bug in Measure)"
        let ln0 := pr.prog.bundles[r.first]!.line
        let srcLine := (lines[ln0 - 1]?.map (·.2)).getD ""
        let labs := pr.prog.bundles[r.first]!.labels.filter fun l =>
          (srcLine.splitOn (l ++ ":")).length > 1
        let body := r.bundles.map fun bs =>
          "    " ++ (if bs.isEmpty then "nop;" else "; ".intercalate (bs.map insnText) ++ ";")
        repl := repl.insert ln0 ("\n".intercalate ((labs.map (· ++ ":")) ++ body))
        for i in [r.first+1:r.last+1] do repl := repl.insert (pr.prog.bundles[i]!.line) ""
    | none =>
      out := { out with greedy := out.greedy + r.orig, after := out.after + r.orig,
                        kept := out.kept ++ [(pr.prog.bundles[r.first]!.line, r.orig, r.why)] }
  let text := "\n".intercalate (lines.toList.map fun (k, t) => (repl.get? k).getD t)
  return { out with text }

end Vspa.Pack
