/-
The linked image holds the texts that the theorems on `Machine/Full.lean` speak of (docs/PROOFS.md, "The linked file"): the
packed program, its kernels as their proofs have them (`KernelSpec.code`), and `rattle_panic` as `panicSeg`, or for a program
that gets a message the stub and its two routines. The comparison of the words is `Encode/Image.lean`. A test for each image, run
by `make -C tests/translation prog … ELF=file`; not a proof.
-/
import VspaModel.Encode.Image
import VspaModel.Pack.FullTotal
import VspaModel.Pack.FullText
import VspaModel.Pack.FullWake
import VspaModel.Pack.OwnKernel

variable [Vspa.Backend.Own]

namespace Vspa.Pack.LinkedImage
open Vspa.Backend Vspa.Pack.FullRun Vspa.Pack.ProgPacked
open Vspa.Encode.Image (parse readText Routine)

private def hx (n : Nat) : String := Vspa.Encode.Image.hex n

/-- `rattle_panic` as `panicSeg` has it (tests/full/vspa/panic.sx is the same). -/
def panicSx : String := "    .section .text\n    .global _rattle_panic\n_rattle_panic:\n    rts;\n    st _g_panicked, 1;\n    nop;\n"

/-- The file with the text of a kernel. -/
def kerFile : Ker → String
  | .sumLo2 | .vecAdd | .vecMul => "tests/machine/vspa/timedomain.sx"
  | .bitrev => "tests/machine/vspa/bitrev.sx"
  | .copy => "runtime/pf_copy_sx.sx"
  | .copybits => "runtime/pf_copybits_sx.sx"
  | .own i => Own.list[i].g.sym ++ ".sx"

/-- The text of a kernel: ours are read from the folder of this model, a project's is in its entry. -/
def kerText : Ker → IO String
  | .own i => pure Own.list[i].source
  | k => IO.FS.readFile (kerFile k)

/-- A routine in a decoded text: its bundles, the labels and the loops inside, both from its start. -/
private def slice (code : Array (List Vspa.Machine.Instr)) (labels : List (String × Nat)) (loops : List (Nat × Nat)) (b n : Nat) :=
  (code.extract b (b + n), (labels.filter fun (_, a) => b ≤ a && a < b + n).map (fun (l, a) => (l, a - b)),
    (loops.filter fun (a, _) => b ≤ a && a < b + n).map fun (a, e) => (a - b, e - b))

/-- The kernel's routine in its text `src`, if that is the same routine as in the program of the kernel's theorem. That program may
be a text with more routines (tests/machine/vspa/timedomain.sx); the linker takes this one only. So the routine must not run on into
the next one: a kernel has loops and no jumps (`Instr`), so an `rts` whose two delay bundles are inside is enough. -/
def kerRoutine (k : Ker) (src : String) : Except String Routine := do
  let file := kerFile k
  let nm := k.spec.entry
  let p ← Vspa.Machine.load file src (Vspa.Sx.predefined 16)
  let rs ← readText file src
  let some r := rs.find? (·.name == nm) | throw s!"{file} has no {nm}"
  let some b := p.labels.lookup nm | throw s!"{file} has no label {nm}"
  let some b' := k.spec.labels.lookup nm | throw s!"the theorem's program has no label {nm}"
  -- up to the next routine, in bundles (a word can hold two)
  let n := ((rs.filterMap fun r' => p.labels.lookup r'.name).filter (b < ·)).foldl min p.code.size - b
  let x := slice p.code p.labels p.loopEnd b n
  let y := slice k.spec.code k.spec.labels k.spec.loopEnd b' n
  if x.1.size != n || x.1 != y.1 || x.2.1 != y.2.1 || x.2.2 != y.2.2 then throw s!"{file}: {nm} is not the program of its theorem"
  if !(x.1.extract 0 (n - 2)).any (·.contains .rts) || x.2.2.any (fun (_, e) => n ≤ e) then throw s!"{file}: {nm} runs on into the next routine"
  return r

/-- The text `panicSx` is `panicSeg x`. -/
def panicOk (x : Nat) : Except String Unit := do
  let d := Vspa.Machine.Full.scalarSeg 1 (← Vspa.Machine.load "rattle_panic" panicSx (Vspa.Sx.predefined 16)) (fun _ => none)
    (fun l => if l == "_g_panicked" then some (x : Int) else none) #[]
  if d.p.code != (panicSeg x).p.code || d.ext != (panicSeg x).ext || d.p.labels.lookup "_rattle_panic" != some 0 then
    throw "the text of rattle_panic is not `panicSeg`"

/-- The text `t` beside a program `_nm` that gets a message is the segments of `Prg.wake_full`: `rattle_panic`, `rattle_complete` and the stub,
with the stack at half-word `base`. -/
def messageOk (t nm : String) (q : EntryCalls.Place) (base : Nat) : Except String Unit := do
  -- `load` reads `.text` only; that the stub lies at address 0 is checked in the image
  let p ← Vspa.Machine.load "stub" (t.replace ".section .init, \"ax\", @progbits" ".section .text") (Vspa.Sx.predefined 16)
  let starts := p.labels.map (·.2)
  for (l, want) in [("_" ++ Mir.panicSym, (replyAux q).sg), ("_" ++ completeSym, completeAux.sg), ("_start", stubSeg (BitVec.ofNat 32 base))] do
    let some b := p.labels.lookup l | throw s!"no {l} beside the program"
    let e := (starts.filter (b < ·)).foldl min p.code.size
    let cut := { p with bundles := p.bundles.extract b e, code := p.code.extract b e, labels := [(l, 0)], loopEnd := [] }
    let d := Vspa.Machine.Full.scalarSeg 1 cut (fun l => if l == "_" ++ nm then some (.loc 0 0) else none)
      (fun l => if l == "_rattle_stack" then some (base : Int) else none) #[]
    if d.p.code != want.p.code || d.ext != want.ext then throw s!"the text of {l} is not the segment of `Prg.wake_full`"

/-- What the image itself has in data memory lies inside the chip's: its loaded data, and where its stack starts. (The limit and `stackReserve` behind it are
checked where the limit is given, `prg_stackIn`.) -/
def inMemory (e : Vspa.Encode.Image.Elf) : Except String Unit := do
  let size := 2 * Vspa.Target.dataHalves
  for l in e.loads do
    if l.flags % 2 == 0 && 0 < l.filesz && l.vaddr + l.filesz > size then
      throw s!"loaded data at bytes {hx l.vaddr} to {hx (l.vaddr + l.filesz)} lies beyond the data memory of {hx size} bytes"
  for s in ["__stack", "_rattle_stack"] do
    if let some b := (e.addr s).toOption then
      if b ≥ size then throw s!"the stack starts at byte {hx b} ({s}), beyond the data memory of {hx size} bytes"

/-- **The image holds the program `txt` of the theorem**, entry `_nm`, stack limit `l` half-words, or why not. `stub`: the text beside
a program that gets a message, and where the message is. `kers`: the texts of the kernels. `own`: the project's own kernels; their
places (`Fixed`) have to be where their contracts say, with the words the contracts want when the image is loaded. The answer: what to print, and the routines with their addresses and sizes. -/
def check (image : ByteArray) (txt nm : String) (ops : List Op) (l : Nat) (kers : List (Ker × String)) (stub : Option (String × EntryCalls.Place))
    (own : List Vspa.Backend.OwnKernel := []) :
    Except String (List String × List (String × Nat × Nat)) := do
  let e ← parse image
  inMemory e
  let mut texts ← readText nm txt
  for (k, src) in kers do texts := texts ++ [← kerRoutine k src]
  let fixed := own.flatMap (·.fixed)
  -- those that are proved on their text are among `kers`
  for k in own.filter fun k => !kers.any (·.1.sym == k.g.sym) do
    let nm := "_" ++ k.g.sym
    let some r := (← readText nm k.source).find? (·.name == nm) | throw s!"the source of {k.g.sym} has no routine {nm}"
    texts := texts ++ [r]
  let given := fun s => ((symsOf ops s).map Int.toNat).orElse fun _ => (fixed.find? (·.sym == s)).map (·.addr / 2)
  let mut notes := []
  for f in fixed do
    let a ← e.addr f.sym
    if a != f.addr then throw s!"{f.sym} is at byte {hx a} in the image, the kernel's contract has it at {hx f.addr}"
    for (w, i) in f.words.zipIdx do
      let x ← e.dataWord (a + 4 * i)
      if x != w.toNat then throw s!"{f.sym}: word {i} is {hx x} in the image, not {hx w.toNat}"
    notes := notes ++ [s!"{f.sym} is at byte {hx a}" ++ if f.words.isEmpty then "" else s!", with its {f.words.length} words when the image is loaded (that nothing changes them later is not checked)"]
  let mut mine := fun (_ : String) => (none : Option Nat)
  let calls := ops.any fun | .jsrExt n => n == Mir.panicSym | _ => false
  match stub with
  | some (t, q) =>
    texts := texts ++ (← readText "stub" t)
    if (← e.addr "_start") != 0 then throw "the stub does not lie at address 0, where a reset starts"
    -- the premises on the stack of `Prg.wake_full`
    let b ← e.addr "_rattle_stack"
    if b % 4 != 0 || b / 2 < spMax || l < b / 2 then throw s!"the stack starts at half-word {hx (b / 2)}: not even, below {spMax}, or above the limit"
    messageOk t nm q (b / 2)
    mine := fun s => if s == "_rattle_stack" then some (b / 2) else none
    notes := notes ++ [s!"stack from {hx (b / 2)} to {hx l} (half-words)"]
  | none =>
    if calls then
      texts := texts ++ (← readText "rattle_panic" panicSx)
      let g ← (e.addr "_g_panicked").mapError (· ++ "; the theorem has a `rattle_panic` that does nothing but set the word `g_panicked` to 1 (`volatile unsigned g_panicked;` in C)")
      -- premises of `Prg.full_total`: a word, outside the stack
      if g % 4 != 0 then throw "g_panicked is not at a word"
      let x := g / 2
      if x + 2 > Vspa.Target.dataHalves then throw s!"g_panicked ({hx x}) lies beyond the data memory of {hx Vspa.Target.dataHalves} half-words"
      let s := (← e.addr "__stack") / 2
      if s < x + 2 && x < l + Prg.stackReserve then throw s!"g_panicked ({hx x}) lies in the stack, {hx s} to {hx (l + Prg.stackReserve)} (half-words)"
      panicOk x
      mine := fun s => if s == "_g_panicked" then some x else none
      notes := notes ++ [s!"g_panicked is half-word {hx x}"]
  let rs ← Vspa.Encode.Image.check e texts (if stub.isSome then ["_start", "_" ++ nm] else ["_" ++ nm]) fun s => (mine s).orElse fun _ => given s
  let sum := (rs.map (·.2.2)).sum
  let all := e.codeSize
  return ((s!"linked image: {rs.length} routines, {sum} of the {all} bytes of code, are the texts of the theorem: " ++
    ", ".intercalate (rs.map fun (n, a, _) => s!"{n} at {hx a}")) :: notes, rs)

/-- **Is there room on the image's stack for the program?** `l` is the limit of the theorem, which the image has too (`check`). For a program that gets a message the start of the stack is in the
image, so the premise `Room` of `Prg.message_answered` is decided here. A routine called from C starts where its caller is: how deep that is, the image doesn't say, so it stays an assumption. -/
def stackRoom (image : ByteArray) (p : Prg) (l : Nat) (message : Bool) : Except String String := do
  let e ← parse image
  if message then
    let b := (← e.addr "_rattle_stack") / 2
    let s := (p.spAt (BitVec.ofNat 32 b)).toNat
    if !p.chk.isEmpty then return "stack: a function calls itself, so there is no number for the need; the code checks each frame"
    if l < s + p.needE then throw s!"the stack from {hx b} to {hx l} (half-words) is too short: the program starts at {hx s} and needs {p.needE}"
    return s!"stack: the program needs {p.needE} of the {l - s} half-words from its start at {hx s} to the limit: it cannot run out"
  if p.bare then return "stack: the routine uses none"
  if !p.chk.isEmpty then return "stack: a function calls itself, so there is no number for the need; the code checks each frame"
  let some b := (e.addr "__stack").toOption | return "stack: NOT CHECKED, the image has no symbol __stack for its start"
  let b := b / 2
  -- the stub starts the program at a line, after the words it saves (`homesSp_bounds`)
  let need := if p.direct then p.entry.directSize else 73 + p.needE
  if l < b + need then throw s!"the stack from {hx b} to {hx l} (half-words) is too short: the routine needs up to {need}, before its caller has used any"
  return s!"stack: {l - b} half-words from {hx b} to the limit, the routine needs up to {need}. ASSUMED, not checked: at the call no more than {l - b - need} are in use; " ++
    if p.direct then "NOTHING would notice more" else "with more the stub may end in a panic"

/-- A buffer that the C code passes for a pointer: its symbol, its bytes, and what its address has to be a multiple of. -/
structure Buffer where
  sym : String
  size : Nat
  align : Nat

/-- `SYM:SIZE:ALIGN,...`, one for each pointer, in bytes; `-` for a pointer that is not known. -/
def buffersOf (s : String) (number : String → Option Nat) : Except String (List (Option Buffer)) :=
  (s.splitOn ",").mapM fun t =>
    if t == "-" then .ok none else match t.splitOn ":" with
    | [n, size, al] => match number size, number al with
      | some k, some a => if n.isEmpty || k == 0 || a == 0 || a % 4 != 0 || 4096 % a != 0 then .error s!"{t}: wants a symbol, a size above 0 and an alignment that is a multiple of 4 and divides 4096"
        else .ok (some ⟨n, k, a⟩)
      | _, _ => .error s!"{t}: the size or the alignment is no number"
    | _ => .error s!"{t}: not SYM:SIZE:ALIGN"

/-- **Do the buffers lie as the clauses want?** Each at a multiple of its alignment, as long as said, apart from the others, from the stack up to the limit `l` (half-words) and its
reserve, and from `g_panicked`, and inside the data memory. So one buffer for two pointers is refused. Notes, and the byte address of each.
That C passes these is not in the image. -/
def buffers (image : ByteArray) (l : Nat) (bs : List (Option Buffer)) : Except String (List String × List (Option Nat)) := do
  let e ← parse image
  let mut taken : List (String × Nat × Nat) := []
  if let .ok s := e.addr "__stack" then taken := [("the stack", s, 2 * (l + Prg.stackReserve))]
  else throw "no symbol __stack in the image, so the stack cannot be compared with the buffers"
  if let .ok g := e.addr "_g_panicked" then taken := taken ++ [("g_panicked", g, g + 4)]
  let mut notes := []
  let mut addrs : List (Option Nat) := []
  for (b, i) in bs.zipIdx do
    let some b := b | notes := notes ++ [s!"pointer {i}: NOT CHECKED, no buffer given"]; addrs := addrs ++ [none]; continue
    let a ← e.addr b.sym
    let hi := a + b.size
    if a % b.align != 0 then throw s!"pointer {i}: {b.sym} is at byte {hx a}, not a multiple of {b.align}"
    let sizes := (e.syms.filter (·.1 == b.sym)).map (·.2.2) |>.filter (· != 0)
    for size in sizes do
      if size < b.size then throw s!"pointer {i}: {b.sym} has {size} bytes in the image, not {b.size}"
    if hi > 2 * Vspa.Target.dataHalves then throw s!"pointer {i}: {b.sym}, bytes {hx a} to {hx hi}, reaches beyond the data memory of {hx (2 * Vspa.Target.dataHalves)} bytes"
    for (n, x, y) in taken do
      if a < y && x < hi then throw s!"pointer {i}: {b.sym}, bytes {hx a} to {hx hi}, overlaps with {n}, {hx x} to {hx y}"
    taken := taken ++ [(b.sym, a, hi)]
    addrs := addrs ++ [some a]
    if sizes.isEmpty then notes := notes ++ [s!"pointer {i}: NOT CHECKED that {b.sym} has {b.size} bytes, the image gives no size for it"]
    notes := notes ++ [s!"pointer {i}: {b.sym}, {b.size} bytes at {hx a}, a multiple of {b.align}, apart from the others and the stack"]
  return (notes ++ ["ASSUMED, not checked: that the C code passes these buffers"], addrs)

/-- **Does the image have the program's tables?** The block starts at `room.base`, every word is there when the image is loaded, and the block is apart from the stack up to the
limit `l` (half-words) with its reserve, from the message and the reply, and from every other segment of data. -/
def tables (image : ByteArray) (room : Tables.Room) (ts : List Table) (l : Nat) (place : Option EntryCalls.Place) : Except String String := do
  let e ← parse image
  let lo ← e.addr "_rattle_tables"
  let hi := lo + Tables.used room ts
  if lo != room.base then throw s!"the tables are at byte {hx lo}, the program has them at {hx room.base}"
  if hi > 2 * Vspa.Target.dataHalves then throw s!"the tables, bytes {hx lo} to {hx hi}, reach beyond the data memory of {hx (2 * Vspa.Target.dataHalves)} bytes"
  for t in ts do
    for (w, i) in t.words.zipIdx do
      let x ← e.dataWord (t.addr + 4 * i)
      if x != w.toNat then throw s!"the table at byte {hx t.addr}: word {i} is {hx x} in the image, not {hx w.toNat}"
  let start ← match (e.addr "_rattle_stack").toOption, (e.addr "__stack").toOption with
    | some s, some t => pure (min s t)
    | some s, none | none, some s => pure s
    | none, none => throw "no symbol __stack in the image, so the stack cannot be compared with the tables"
  let areas := [("the stack", start, 2 * (l + Prg.stackReserve))] ++
    ((place.map fun p => [("the message", p.message, p.message + p.size), ("the reply", p.reply, p.reply + 12)]).getD [])
  for (n, x, y) in areas do
    if lo < y && x < hi then throw s!"the tables, bytes {hx lo} to {hx hi}, overlap with {n}, {hx x} to {hx y}"
  -- the linker gives the tables a segment of their own; what is zeroed at the start is in no file, but in a segment too
  let hit := e.loads.filter fun s => s.flags % 2 == 0 && lo < s.vaddr + s.memsz && s.vaddr < hi
  if hit.any fun s => s.vaddr != lo then throw s!"the tables, bytes {hx lo} to {hx hi}, overlap with the data at {hx ((hit.find? (·.vaddr != lo)).map (·.vaddr) |>.getD 0)}"
  return s!"tables: {ts.length} at bytes {hx lo} to {hx hi}, with their words when the image is loaded, apart from the stack. ASSUMED, not checked: that nothing writes there"

/-- The image with one bit of its program memory flipped. -/
def flip (image : ByteArray) (addr bit : Nat) : Except String ByteArray := do
  let e ← parse image
  let some l := e.loads.find? fun l => l.flags % 2 == 1 && l.vaddr ≤ addr && addr < l.vaddr + l.filesz | throw "no code there"
  let o := l.off + (addr - l.vaddr)
  return image.set! o (image.get! o ^^^ (1 <<< bit).toUInt8)

end Vspa.Pack.LinkedImage
