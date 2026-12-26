/-
Re-packetize hand-written kernels (measurement for T2).

A kernel's straight-line *blocks* are maximal runs of bundles without labels (except on the first),
branches and their two delay slots, loop markers, `set.loop`, `done` and `fnop`. Each block's ops,
in their written order, go through `pack` with the edges of Pack/Deps.lean. Who reads which write
is taken from the hand schedule (every trace of vspa-check through the block, loops unrolled), so
the hand schedule always satisfies the edges and the packetizer only has to find one at least as
short. Ops before / after the block in a trace are fixed relative to the block's start / end.
-/
import VspaModel.Timing.Check
import VspaModel.Pack.Legal
import VspaModel.Pack.Deps
import Std.Data.HashMap
import Std.Data.HashSet

namespace Vspa.Pack
open Vspa.Sx Vspa.Timing Vspa.Encode

/-- Is bundle `i` pinned (not part of any block)? -/
def pinned (p : Prog) (i : Nat) : Bool :=
  let bi := p.info[i]!
  let afterJump (d : Nat) : Bool := d ≤ i && (p.info[i - d]!).jump.isSome
  bi.jump.isSome || afterJump 1 || afterJump 2 || bi.loopBegin > 0 || bi.loopEnd > 0 ||
  bi.loopStop || bi.done || bi.fnop || bi.setLoop.isSome

/-- Blocks as (first, last) bundle indices. -/
def blocksOf (p : Prog) : List (Nat × Nat) := Id.run do
  let n := p.bundles.size
  let mut out : Array (Nat × Nat) := #[]
  let mut cur : Option Nat := none
  for i in [0:n] do
    let brk := pinned p i
    let lab := !(p.bundles[i]!.labels.isEmpty)
    match cur with
    | some s =>
      if brk || lab then
        out := out.push (s, i - 1)
        cur := if brk then none else some i
      else pure ()
    | none => if !brk then cur := some i
  if let some s := cur then out := out.push (s, n - 1)
  return out.toList

def insnText (ins : SxInsn) : String :=
  if ins.operands.isEmpty then ins.mnemonic else ins.mnemonic ++ " " ++ ", ".intercalate ins.operands

/-- Items the packetizer places: the two anchors and the ops. -/
inductive Item where
  | start | stop | op (m : MOp) (ins : SxInsn)
  deriving Inhabited

def legalItems (l : List Item) : Bool :=
  if l.any (fun x => match x with | .stop => true | _ => false) then l.length == 1
  else legalBundle (l.filterMap fun x => match x with | .op m _ => some m | _ => none) &&
    -- never a bundle whose ops disturb each other (`Deps.bundleInOrder`; it gives the premises of
    -- `RagSound.ragUpdate_field`)
    bundleInOrder (l.filterMap fun x => match x with | .op _ ins => some ins | _ => none)

/-- Context bundles on each side: every latency is ≤ 7 (`div`/`mod`, Pack/Deps.lean), so ops 8 or
more bundles away can neither see an op of the block too early nor become visible too late. -/
def window : Nat := 8

structure BlockRes where
  first : Nat
  last : Nat
  orig : Nat
  new : Option Nat
  why : String := ""
  bundles : List (List SxInsn) := []

/-- The writers of resource `r` among occurrences with their effects (the first write of `r` an
op names, with its latency). -/
def wsE (occs : List (Occ × Eff)) (r : Res) : List (Occ × Nat) :=
  occs.filterMap fun (o, e) => (e.writes.find? (·.1 == r)).map fun x => (o, x.2)

/-- The readers of `r` (with the exact distance, if the read is exactly timed). -/
def rsE (occs : List (Occ × Eff)) (r : Res) : List (Occ × Option Nat) :=
  occs.filterMap fun (o, e) => (e.reads.find? (·.1 == r)).map fun x => (o, x.2)

/-- Program order of an op for the tie between writes of equal visibility: its bundle, then its
phase in the bundle (`Eff.phase`, the order of `Machine.ragUpdate`), then its slot. Slots and
phases stay below 16 and 4 (`packBlock` keeps a block whose window has a wider bundle). -/
def ordAt (pos phase slot : Nat) : Nat := pos * 64 + phase * 16 + slot

/-- The largest latency a write of `r` can have, over all ops of the model (the table in
Pack/Deps.lean): a write issued at bundle `b` is visible by `b + maxLat r`. -/
def maxLat : Res → Nat
  | .reg _ | .vprec => 7
  | .vres | .fb | .ldq => 4
  | .dreg | .loff => 3
  | .snap _ | .sau | .sauAny | .cc | .stq => 2
  | _ => 1

/-- What a scalar load or store leaves behind besides registers and memory. Scalar code reads none of it, and `BlockCheck`, which decides
about the packed text of the backend's programs (`quiet`), does not know it. -/
def noReg : Res → Bool | .ldq | .stq | .loff | .dreg => true | _ => false

def effsOf (p : Prog) : Array Eff := p.bundles.flatMap fun b => (b.insns.map fun ins => effOf ins fun l => p.labels.contains l).toArray

/-- Pack one block. `ctxs`: trace windows around its occurrences. `land`: a write of the block that landed by its end
(or by the end of the delay slots of the jump after it) still does, which `BlockCheck.check` asks of every block.
`quiet`: nothing is in flight where a block starts (`measureProg`). `fileEffs`: what the ops of the file do, the same whatever their order. -/
def packBlock (p : Prog) (asmCtx : Encode.Ctx) (symsAt : Nat → Syms) (traces : Array Trace)
    (first last : Nat) (fixLen : Bool) (land quiet : Bool := false) (fileEffs : Array Eff := effsOf p) : BlockRes := Id.run do
  let len := last + 1 - first
  -- the block's ops (nops dropped)
  let mut ops : Array (Nat × SxInsn) := #[]     -- (bundle, insn)
  let mut slot : Array Nat := #[]                -- position inside its bundle
  for i in [first:last+1] do
    let mut o := 0
    for ins in p.bundles[i]!.insns do
      if Sx.lowerS ins.mnemonic != "nop" then ops := ops.push (i, ins); slot := slot.push o
      o := o + 1
  let n := ops.size
  if n == 0 then
    -- only `nop`s that wait for nothing: one stays, for the label
    if quiet && len > 1 && !fixLen then return { first, last, orig := len, new := some 1, bundles := [[]] }
    return { first, last, orig := len, new := none, why := "empty" }
  let isLabel (l : String) : Bool := p.labels.contains l
  let effs := ops.map fun (_, ins) => effOf ins isLabel
  -- for code entered at a label of this file, every way in is code of this file: the largest
  -- latency with which it writes a resource (`none`: an op outside the model may write anything)
  let fileKnown := fileEffs.all (·.covered)
  let fileLat (r : Res) : Nat :=
    if !fileKnown then maxLat r
    else fileEffs.foldl (fun m e => e.writes.foldl (fun m (r', L) => if r' == r then max m L else m) m) 0
  if let some (_, ins) := (ops.zip effs).find? (!·.2.covered) |>.map (·.1) then
    return { first, last, orig := len, new := none, why := s!"op outside the dependence model: {insnText ins}" }
  if p.bundles.any (·.insns.length ≥ 16) then
    return { first, last, orig := len, new := none, why := "a bundle of 16 or more ops (ordAt)" }
  if let some i := (List.range' first (last + 1 - first)).find? (fun i => !bundleInOrder p.bundles[i]!.insns) then
    return { first, last, orig := len, new := none,
             why := s!"bundle outside the in-order model: {String.intercalate "; " (p.bundles[i]!.insns.map insnText)}" }
  -- contexts: windows of every trace occurrence, deduplicated by content
  let mut seen : Std.HashSet (List Int) := {}
  let mut cons : Array (Occ × Occ × Int) := #[]
  let mut nOcc := 0
  for t in traces do
    let els := t.els
    for k in [0:els.size] do
      if els[k]!.idx? != some first then continue
      if k + len > els.size then continue
      if !((List.range len).all fun d => els[k + d]!.idx? == some (first + d)) then continue
      -- near an end where the way goes on: another trace shows this place with its surroundings
      if (t.openL && k ≤ window) || (t.openR && k + len + window ≥ els.size) then continue
      -- window content (bundle indices, -1 = barrier / outside the trace)
      let lo := if k ≥ window then k - window else 0
      let hiE := Nat.min els.size (k + len + window)
      let mut sig : List Int := [(k : Int) - lo]
      for q in [lo:hiE] do sig := sig ++ [((els[q]!.idx?).map (fun x => (x : Int))).getD (-1)]
      if seen.contains sig then continue
      seen := seen.insert sig
      -- a loop shorter than block + window: the previous iteration of the block itself is in the
      -- window, at an offset that moves with the new schedule — not expressible, keep the block
      if (List.range (hiE - lo)).any (fun d => let q := lo + d
          (q < k || q ≥ k + len) && (match els[q]!.idx? with
            | some j => first ≤ j && j ≤ last | none => false)) then
        return { first, last, orig := len, new := none, why := "loop shorter than block + window" }
      nOcc := nOcc + 1
      -- occurrences of every op in the window
      let mut occs : Array (Occ × Eff) := #[]
      let mut unk : Option String := none     -- an op of the window with unknown register effects
      -- before the block, stopping at a barrier
      let mut q := k
      let mut before : List Nat := []
      -- the barrier before the block (a trace break, or the trace's start), if inside the window
      let mut barB : Option Int := none
      while q > lo do
        q := q - 1
        match els[q]!.idx? with
        | some _ => before := q :: before
        | none => barB := some q; break
      if barB.isNone && lo == 0 && k < window then barB := some (-1)
      -- The traces follow a conditional jump only straight on and end at an unconditional one, so
      -- they do not show the other ways to a label. The nearest label at or before the block's
      -- start is a barrier too: `q - 1` is the last bundle of the unseen way.
      let mut barL : Option Int := none
      for ql in (List.range' lo (k + 1 - lo)).reverse do
        if barL.isSome || (match barB with | some b => (ql : Int) ≤ b | none => false) then break
        if let some j := els[ql]!.idx? then
          if !p.bundles[j]!.labels.isEmpty then
            if p.bundles[j]!.labels.any p.entries.contains then barB := some ((ql : Int) - 1)
            else barL := some ((ql : Int) - 1)
      for qb in before do
        let j := (els[qb]!.idx?).getD 0
        let mut o := 0
        if !bundleInOrder p.bundles[j]!.insns then
          unk := some (String.intercalate "; " (p.bundles[j]!.insns.map insnText))
        for ins in p.bundles[j]!.insns do
          let e := effOf ins isLabel
          if !e.covered then unk := some (insnText ins)
          occs := occs.push (⟨0, (qb : Int) - k, qb, ordAt qb e.phase o, false⟩, e)
          o := o + 1
      -- the block
      let mut idx := 0
      for (i, _) in ops do
        let qi := k + (i - first)
        let o := slot[idx]!
        occs := occs.push (⟨1 + idx, 0, qi, ordAt qi effs[idx]!.phase o, true⟩, effs[idx]!)
        idx := idx + 1
      -- after the block, stopping at a barrier
      let mut q2 := k + len
      while q2 < hiE do
        match els[q2]!.idx? with
        | some j =>
          let mut o := 0
          if !bundleInOrder p.bundles[j]!.insns then
            unk := some (String.intercalate "; " (p.bundles[j]!.insns.map insnText))
          for ins in p.bundles[j]!.insns do
            let e := effOf ins isLabel
            if !e.covered then unk := some (insnText ins)
            occs := occs.push (⟨n + 1, (q2 : Int) - (k + len), q2, ordAt q2 e.phase o, false⟩, e)
            o := o + 1
          q2 := q2 + 1
        | none => break
      -- the barrier after the block (a trace break or end), if inside the window
      let barA : Option Nat := if q2 < hiE || hiE == els.size then some q2 else none
      if let some i := unk then
        return { first, last, orig := len, new := none, why := s!"op outside the dependence model in the window: {i}" }
      -- early reads (`jmp gR`): a reader one op before the op
      let early : Array (Occ × Eff) := occs.filterMap fun (o, e) =>
        if e.early.isEmpty || o.pos == 0 then none
        else some (⟨o.node, o.off - 1, o.pos - 1, o.ord, o.inside⟩,
                   { reads := e.early.map (·, none) })
      occs := occs ++ early
      -- past a barrier after the block, the code that follows is not known (a return, the end of
      -- the trace): readers of every resource the block writes, at each of the next `window`
      -- positions, so every write of the block becomes visible at the same distance from it
      if let some b := barA then
        let wr : List (Res × Option Nat) := occs.toList.flatMap
          (fun (_, e) => e.writes.map fun (r, _) => (r, none)) |>.eraseDups |>.filter (fun (r, _) => !(quiet && noReg r))
        for j in [0:window] do
          occs := occs.push (⟨n + 1, ((b + j : Nat) : Int) - (k + len), b + j, (b + j) * 64 + 63, false⟩,
            { reads := wr })
      -- after a barrier before the block, writes of unseen code may be in flight, issued at `b` at
      -- the latest. An op of the block, or after it, that reads or writes a resource before such a
      -- write has surely landed (`b + lat`) keeps its place; a later one stays at or after that
      -- bundle. (A write that lands before one in flight is overwritten by it.) An exactly timed
      -- read keeps its place in the whole window.
      let start : Occ := ⟨0, 0, k, 0, false⟩
      let stay (b : Int) (lat : Res → Nat) (keepReads : Bool) : Array (Occ × Occ × Int) := Id.run do
        let mut cs := #[]
        for (o, e) in occs do
          if o.node == 0 || (o.pos : Int) - b > window then continue
          let pos : Int := (o.pos : Int) - k
          let safe : List Int := (e.reads.map fun (r, ex) =>
              if ex.isSome || keepReads then b + window + 1 else b + lat r) ++
            (e.writes.map fun (r, L) => b + lat r - L)
          let lo := safe.foldl max (b + 1) - k
          if lo > 0 then
            cs := cs.push (start, o, -(min pos lo))
            if pos < lo then cs := cs.push (o, start, pos)
        return cs
      if !quiet then
        if let some b := barB then cons := cons ++ stay b maxLat true
        if let some b := barL then cons := cons ++ stay b fileLat false
      if land then
        let slots := match els[k + len]?.bind (·.idx?) with
          -- (a jump with a label is a block of its own)
          | some j => if (p.info[j]!).jump.isSome && p.bundles[j]!.labels.isEmpty then 3 else 0
          | none => 0
        let stop : Occ := ⟨n + 1, 0, k + len, 0, false⟩
        for (o, e) in occs do
          if o.inside then
            for (r, L) in e.writes do
              -- (the queues of the memory are no registers: `BlockCheck` does not know them)
              if noReg r then continue
              if o.pos + L ≤ k + len + slots then cons := cons.push (o, stop, (slots : Int) - L)
      -- a conditional jump after the block: its target runs from the third bundle after it. As at
      -- a barrier, that code may read, at any bundle, whatever was written up to there
      for qj in [k + len:q2] do
        let some j := els[qj]!.idx? | continue
        if !((p.info[j]!).jump.any (·.conditional)) then continue
        let b := qj + 3
        let way := occs.toList.filter (·.1.pos < b)
        for r in (way.flatMap fun (_, e) => e.writes.map (·.1)).eraseDups do
          if quiet && noReg r then continue
          let rs := (List.range window).map fun j =>
            ((⟨n + 1, ((b + j : Nat) : Int) - (k + len), b + j, (b + j) * 64 + 63, false⟩ : Occ),
              (none : Option Nat))
          cons := cons ++ (resCons (wsE way r) rs).toArray
      -- per resource
      let mut ress : List Res := []
      for (_, e) in occs do
        for (r, _) in e.reads do if !ress.contains r then ress := ress ++ [r]
        for (r, _) in e.writes do if !ress.contains r then ress := ress ++ [r]
      for r in ress do
        let ws := wsE occs.toList r
        let rs := rsE occs.toList r
        -- (also a resource the block does not touch: a write before it and a read after it must
        -- keep their order when the block between them gets shorter)
        -- the assumption of `resCons_sees`: one write per resource and op
        if !(ws.map (·.1.ord)).Nodup then
          return { first, last, orig := len, new := none, why := "two writes of one resource in one op" }
        cons := cons ++ (resCons ws rs).toArray
        -- ops that use `r` at an unknown time: every other op touching `r` keeps its distance
        for (f, e) in occs do
          if e.fixed.contains r then
            for (o, e2) in occs do
              if o.ord != f.ord && (e2.reads.any (·.1 == r) || e2.writes.any (·.1 == r)) then
                let d : Int := (o.pos : Int) - f.pos
                cons := cons.push (f, o, -d) |>.push (o, f, d)
  -- difference constraints → edges
  let mut edges : Array (List Edge) := Array.replicate (n + 2) []
  for (x, y, c) in cons do
    if !x.inside && !y.inside && x.node == y.node then continue
    match toEdge x.node x.off y.node y.off c with
    | none =>
      let why := s!"infeasible constraint (contexts {nOcc})"
      return { first, last, orig := len, new := none, why }
    | some none => pure ()
    | some (some (d, e)) => if !(edges[d]!.contains e) then edges := edges.modify d (· ++ [e])
  -- inside a loop whose set.loop gives a number of bundles: the block keeps its length
  if fixLen then edges := edges.modify (n + 1) (· ++ [⟨0, len, none⟩])
  let items : List (Item × List Edge) :=
    [(.start, edges[0]!)] ++
    ((List.range n).map fun k =>
      let (i, ins) := ops[k]!
      (Item.op (mkOp asmCtx (symsAt i) (insnText ins)) ins, edges[k + 1]!)) ++
    [(.stop, edges[n + 1]!)]
  match pack legalItems items with
  | none =>
    let why := s!"greedy failed (contexts {nOcc})"
    return { first, last, orig := len, new := none, why }
  | some ps =>
    -- certificate: the new positions meet every constraint (`resCons_sees` then gives that every
    -- reader sees the write it saw in the hand schedule)
    let P (o : Occ) : Int := (ps.getD o.node 0 : Int) + o.off
    for (x, y, c) in cons do
      if !(decide (P x ≤ P y + c)) then
        return { first, last, orig := len, new := none, why := "certificate failed (bug)" }
    let e := ps.getLastD 0
    let bs := (List.range e).map fun b =>
      ((items.zip ps).filter (·.2 == b)).filterMap fun (x, _) =>
        match x.1 with | .op _ ins => some ins | _ => none
    -- the obligation of `ragUpdate_field`, checked on what is emitted
    -- (`rvBundle_of_inOrder`, `rvBundle_premises`)
    if bs.any (!bundleInOrder ·) then
      return { first, last, orig := len, new := none, why := "forbidden bundle formed (bug)" }
    return { first, last, orig := len, new := some e, bundles := bs }

/-- Does a loop with a numeric size (`set.loop c, N` or the count-only form) enclose the block? -/
def lengthFixed (p : Prog) (first last : Nat) : Bool :=
  p.loopEnd.fold (fun acc b e => acc || (b ≤ first && last ≤ e &&
    match p.setLoopFor b with
    | some (_, [_, sz]) => (evalConst sz).isSome
    | some (_, [_]) => true
    | _ => false)) false

structure FileRes where
  blocks : Array BlockRes := #[]
  /-- The program after re-packing (blocks that got shorter replaced); with `quiet` the one before. -/
  prog : SxProgram

/-- A block and, if a jump follows, that with its two slots. -/
def alone (p : Prog) (first last : Nat) : Trace :=
  let e := if (p.info[last + 1]?.bind (·.jump)).isSome then min (last + 4) p.bundles.size else last + 1
  { els := ((List.range' first (e - first)).map El.b).toArray, start := first }

/-- Re-pack the blocks one after the other, in program order, each against the program as it is
after the earlier blocks were re-packed (so every context is the final one). A block is replaced
only when it gets shorter.

`quiet`: the program is the backend's, and in its code nothing is in flight where a block starts or ends. Then the
block, with the jump behind it, is all there is to look at, and its writes land by its end (`land`). The packer does not
check this; the certificate does (`BlockCheck.check` takes the blocks one by one). -/
def measureProg (sp : SxProgram) (entries : List String) (asmCtx : Encode.Ctx)
    (symsLine : Nat → Syms) (land quiet : Bool := false) : FileRes := Id.run do
  let p0 := buildProg sp entries
  let mut sp := sp
  let mut shift : Int := 0
  let mut out : Array BlockRes := #[]
  let effs := effsOf p0
  -- the program as it is now, and the ways through it: they change only where a block did
  let mut now : Prog := p0
  let mut long : Array Trace := #[]
  let mut short : Array Trace := #[]
  let mut missing := false
  let mut fresh := true
  for (a0, b0) in blocksOf p0 do
    let a := (a0 + shift).toNat
    let b := (b0 + shift).toNat
    -- block by block, what the earlier ones became does not matter
    let (a, b) := if quiet then (a0, b0) else (a, b)
    if quiet then long := #[alone p0 a b]
    else if fresh then
      if !out.isEmpty then now := buildProg sp entries
      let (l, cap) := buildTraces now
      let (s, cap') := shortTraces now l
      long := l; short := s; missing := cap || cap'; fresh := false
    let p := now
    -- ways are missing: the block stays
    if missing then
      out := out.push { first := a0, last := b0, orig := b + 1 - a, new := none, why := "too many ways through the code" }
      continue
    let traces := long ++ short
    let r := packBlock p asmCtx (fun i => symsLine (p.bundles[i]!.line)) traces a b
      (lengthFixed p a b) (land || quiet) quiet effs
    out := out.push { r with first := a0, last := b0 }
    if let some k := r.new then
      if k < r.orig && !quiet then
        let ln := sp.bundles[a]!.line
        let labs := sp.bundles[a]!.labels
        let nb : Array Bundle := (r.bundles.zipIdx.map fun (bs, i) =>
          ({ line := ln, labels := if i == 0 then labs else [],
             insns := if bs.isEmpty then [⟨"nop", []⟩] else bs } : Bundle)).toArray
        sp := { sp with bundles := sp.bundles.extract 0 a ++ nb ++ sp.bundles.extract (b + 1) sp.bundles.size }
        shift := shift + (k : Int) - r.orig
        fresh := true
  return { blocks := out, prog := sp }

end Vspa.Pack
