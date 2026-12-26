/-
Dependences of the exposed pipeline as packetizer edges (toolchain layer T2).

Every op reads and writes *resources*. A write becomes visible `lat` bundles after the bundle it
issues in; a read in bundle K sees the newest write visible at K (newest = latest visibility;
between equal visibilities, the later op in program order). The latencies are those the timing
checker (VspaModel/Timing) states:

| resource            | written by                                     | lat | read by |
|---------------------|------------------------------------------------|-----|---------|
| `snap p` (S port p) | `rd Sp`; `nco` (p = 1)                         | 2   | AU / SAU ops (T1) |
| `vres` (V)          | AU op, `clr.au`                                | 4   | `wr` (T2) |
| `acc` (V[n−1])      | AU op, `clr.au`                                | 1   | `rmac/cmac/mafac`, exactly 1 later |
| `fb` (V[n−4])       | AU op, `clr.au`                                | 4   | `maf/mafac`, exactly 4 later |
| `sau`               | SAU op, `nco`                                  | 2   | `wr.fn`, exactly 2 later (T2) |
| `sauAny`            | the same, and `rd S1` (its sample, under S1nco) | 2   | `wr.fn`, `*.sau` |
| `nco`               | `set.nco`, `nco_k`/`nco_freq`/`nco_phase` writes, `nco` | 1 | the same and `mv gX, nco_phase` (all `fixed`); `rd S1` reads and writes it, not fixed (T14) |
| `dreg` (data reg)   | `ld [..]`, scalar loads                        | 3   | `ld.<mode> Rn` commit (T3) |
| `loff` (load offset) | loads, stores                                | 3   | `ld.<mode> Rn` commit, except `ld.normal` |
| `vra`               | commit, `wr`, `fill`, `mv.w [rV]`, `mv Rn, Rm`  | 1   | `rd`, vector store (T7, T8) |
| `ptr k`             | `set.VRAptr/incr`, `mv.VRAptr`, users (post-increment) | 1 | `rd`, `wr`, `st`, `fill` (T6) |
| `prec` / `smode`    | `set.prec` / `set.Smode`                       | 1 / 0 | `rd` (T5) |
| `vprec` (Vprec, `set.prec`'s 5th operand) | `set.prec`               | 7   | `wr` (ISS), `wr.fn` (T16) |
| `cc`                | `cmp`, `btst`, `.ucc`                          | 2   | conditional ops (T11) |
| `reg r` (g/a regs)  | ALU result / scalar load result / post-increment | 1 / 4 / 1 | sources (T12) |
| `ldq` / `stq`       | loads / stores                                 | 4 / 2 | `done` (T13) |
| `mem`               | stores                                         | 1   | loads |
| `misc`              | every op the table does not cover              | 1   | the same ops (keeps them in order) |

Only conservative where it is unsure: one `vra` for the whole register file, one `mem`, and
`misc` for unknown state. All this is the *intent* of the timing rules written as data;
`vspa-check` on the packetizer's output tests it (it is heuristic code, not a spec to prove
against).

Edges. Given who reads which write (`Writer` per read), the schedule must keep, for every resource,
(1) each reader after its writer's visibility (`lo`), and before the next newer write becomes
visible (`hi`), exactly-timed reads also not later than their distance (`hi`); (2) the visibility
order of the writers (WAW). These are difference constraints `P(x) + off ≤ P(y) + c` between ops,
which become `Edge`s on the later op of the pair. Ops outside the scheduled block (before / after)
sit at fixed offsets from a start / end anchor.
-/
import VspaModel.Timing.Classify
import VspaModel.Pack.Sched
import VspaModel.Machine.Decode
import VspaModel.Machine.Run

namespace Vspa.Pack
open Vspa.Sx Vspa.Timing

inductive Res where
  | snap (p : Nat) | vres | acc | fb | sau | sauAny | dreg | loff | vra | prec | vprec | smode | cc
  /-- The address generator of port `k` (S0, S1, S2, V, St), one resource per field of
  `Machine.Rag`: the pointer, the increment, range 1 and range 2 (start and wrap together). -/
  | ptr (k : Nat) | incr (k : Nat) | rng (n k : Nat)
  /-- The NCO (`Machine.Nco`): its updates land after a delay the state itself counts down every
  bundle, so every op that touches it is `fixed` against it (see `effRaw`). -/
  | nco
  | reg (r : String) | ldq | stq | mem | misc
  deriving BEq, Hashable, Repr, Inhabited, DecidableEq

structure Eff where
  /-- Reads, with an exact distance to the writer if the read is exactly timed. -/
  reads : List (Res × Option Nat) := []
  writes : List (Res × Nat) := []
  /-- Reads one op before the op's own position (`jmp gR`, Backend/Scalar.lean). -/
  early : List Res := []
  /-- Registers this op uses at a time the model does not know (`set.loop gN`, `set.range aN, …`):
  every op of the window that reads or writes one of them keeps its exact distance to this op. -/
  fixed : List Res := []
  /-- The model knows this op: its class is one of the above, or it is a set-up op with `fixed`
  registers. An op outside the model keeps its block, and every block whose window it is in, as
  written (a hard rule, checked again by `packSource`). -/
  covered : Bool := true
  /-- Where the op's writes fall among the writes of its bundle (`Machine.ragUpdate`): 0 for
  everything that post-modifies a pointer, 1 for `clr.VRA`, 2 for `set.VRAptr` / `incr` /
  `range`. Measure.lean orders the ops of one bundle by phase, then slot (`ord`), and
  Pack/RagSound.lean proves that `ragUpdate` applies the writes in that order. -/
  phase : Nat := 0
  deriving Inhabited, Repr

/-- Every field of address generator `k`: a pointer post-modify (`Rag.step`) reads them all. -/
def ragFields (k : Nat) : List Res := [.ptr k, .incr k, .rng 1 k, .rng 2 k]

def scalarStems : List String :=
  ["add", "adds", "sub", "subs", "rsub", "and", "ands", "or", "ors", "xor", "xors", "not", "nots",
   "mv", "mvi", "mvip", "sl", "sr", "sra", "asl", "asr", "lsl", "lsr", "abs", "neg", "cmp", "btst",
   "mul", "muls", "mulu", "div", "divs", "divu", "min", "max", "clz", "bset", "bclr", "btgl",
   "ld", "ldh", "ldm", "lds", "ldb", "st", "sth", "stm", "sts", "stb", "swap", "ext", "extu",
   "float2fix", "fix2float", "floatx2n", "lfsr", "rnd", "sat", "jmp", "jsr", "rts", "nop", "push",
   "pop", "rol", "ror", "mvs", "mvb", "fmul", "fadd", "fsub", "fmv", "fcmp", "fabs", "fneg"]

def isGA (s : String) : Bool :=
  match (lowerS (trimS s)).toList with
  | 'g' :: ds | 'a' :: ds => !ds.isEmpty && ds.all Char.isDigit
  | 's' :: 'p' :: [] => true
  | _ => false

/-- Base registers of `[aN]+…` / `[aN]-…` operands (post-increment writes them). -/
def postInc (o : String) : List String :=
  match (trimS o).splitOn "]" with
  | inner :: rest :: _ =>
    let r := (trimS rest).toList
    if r.head? == some '+' || r.head? == some '-' then
      match (regsIn inner) with
      | b :: _ => [b]
      | [] => []
    else []
  | _ => []

/-- Is every operand made of g/a registers, numbers, expressions, memory references and names of
constants (`isConst`: code labels, data symbols)? -/
def plainOperands (ops : List String) (isConst : String → Bool := fun _ => false) : Bool :=
  ops.all fun o =>
    let ids := (o.toList.splitBy (fun a b => isIdChar a == isIdChar b)).filter
      (fun t => t.head?.map isIdStart == some true)
    ids.all fun t => isGA (String.ofList t) || (String.ofList t).toLower == "h" ||
      (String.ofList t).toLower == "l" || isConst (String.ofList t)

/-- g/a registers and `sp` named in an operand (`regsIn` of the timing checker leaves out `sp`). -/
def gaIn (o : String) : List String :=
  ((o.toList.splitBy (fun a b => isIdChar a == isIdChar b)).map String.ofList).filterMap fun t =>
    if isGA t then some (lowerS t) else none

/-- Latency of a scalar ALU result (ISS, Backend/Scalar.lean): `mpy` 4, `div`/`mod` 7, else 1. -/
def aluLatency (stem : String) : Nat :=
  if stem == "mpy" then 4 else if stem == "div" || stem == "mod" then 7 else 1

/-- What one op reads and writes. `isLabel`: names of code labels (`mv gD, L`). -/
def effRaw (ins : SxInsn) (isLabel : String → Bool := fun _ => false) : Eff := Id.run do
  let bi := addInsn {} ins
  let (stem, sfx) := splitMnemonic ins.mnemonic
  let ops := ins.operands
  let m := lowerS ins.mnemonic
  let mut rd : List (Res × Option Nat) := []
  let mut wr : List (Res × Nat) := []
  let mut known := false
  -- S ports and the AU / SAU pipelines
  for p in bi.rdPorts do
    rd := rd ++ (ragFields p).map (·, none) ++ [(.vra, none), (.prec, none), (.smode, none)]
    wr := wr ++ [(.snap p, 2), (.ptr p, 1)]
    known := true
  if bi.auOp || bi.sauOp then
    rd := rd ++ [(.snap 0, none), (.snap 1, none), (.snap 2, none)]
    known := true
  if bi.auOp then
    wr := wr ++ [(.vres, 4), (.acc, 1), (.fb, 4)]
    if bi.accOp then rd := rd ++ [(.acc, some 1)]
    if bi.fbOp then rd := rd ++ [(.fb, some 4)]
    -- `rmad.sau`, `cmad.sau`, `dif.sau`, …: the SAU result (of `rcp`, `padd`, `nco`, …) is the S1
    -- operand; it lands 2 bundles after the SAU op and stays until the next one
    if sfx.any (fun x => lowerS x == "sau") then
      rd := rd ++ [(.sau, none), (.sauAny, none)]
  if bi.clrAu then wr := wr ++ [(.vres, 4), (.acc, 1), (.fb, 4)]; known := true
  if bi.sauOp then wr := wr ++ [(.sau, 2), (.sauAny, 2)]
  if bi.wrAU then
    rd := rd ++ [(.vres, none), (.vprec, none)] ++ (ragFields 3).map (·, none); wr := wr ++ [(.vra, 1), (.ptr 3, 1)]
    known := true
  if bi.wrSAU then
    -- (`prec`: how `wr.fn` formats the SAU result under `set.prec` is not modelled; keep the order)
    rd := rd ++ [(.sau, some 2), (.sauAny, none), (.prec, none), (.vprec, none)] ++ (ragFields 3).map (·, none)
    wr := wr ++ [(.vra, 1), (.ptr 3, 1)]
    known := true
  -- the NCO (Machine/NcoState.lean, 🧪 ISS oracle/probe_nco.py). Its updates reach the generator
  -- 2 (phase) or 3 (set.nco, k, f) bundles later, and the state counts that delay down every
  -- bundle, so a latency per resource does not describe it: every op that touches the NCO is
  -- `fixed` against `nco` and keeps its distance to every other one in the window. `mv gX,
  -- nco_phase` also depends on an `nco` in its own bundle (`Machine.ncoLook`), which the
  -- distances keep too. `rd S1` draws NCO samples under `set.Smode … S1nco` (not in the machine):
  -- it touches `nco`, whatever the mode, so every NCO op keeps its distance to it. `nco`'s result is the SAU result (`sau`, 2).
  let named (o n : String) : Bool := lowerS (trimS o) == n
  let ncoW := m == "set.nco" ||
    ((m == "mv" || m == "add") && ops.length == 2 && named (ops.headD "") "nco_k") ||
    (m == "mv" && ops.length == 2 &&
      (named (ops.headD "") "nco_freq" || named (ops.headD "") "nco_phase"))
  let ncoR := m == "mv" && ops.length == 2 && named (ops.getD 1 "") "nco_phase"
  let ncoStep := m == "nco" && ops.isEmpty
  let mut ncoFix := false
  if ncoW || ncoStep then
    rd := rd ++ [(.nco, none)]; wr := wr ++ [(.nco, 1)]; known := true; ncoFix := true
  if ncoR then rd := rd ++ [(.nco, none)]; known := true; ncoFix := true
  -- (`nco` also takes the place of the AU ops' S1 operand 2 bundles later, until the next `rd S1`
  -- lands, 🧪 ISS 2026-12-22; `rcp` does not)
  if ncoStep then wr := wr ++ [(.sau, 2), (.sauAny, 2), (.snap 1, 2)]; rd := rd ++ [(.prec, none)]
  -- the swap: `mv nco_phase, gX` also writes gX (the look-ahead phase), visible the next bundle
  if m == "mv" && ops.length == 2 && named (ops.headD "") "nco_phase" && isGA (ops.getD 1 "") then
    wr := wr ++ [(.reg (lowerS (trimS (ops.getD 1 ""))), 1)]
  -- (`rd S1` under S1nco advances the index by v like an `nco`, 🧪 ISS probe_nco.py check 4: it
  -- reads and writes `nco`; it is not fixed, so two `rd S1` keep only their order)
  -- Its sample is also a SAU result, as `nco`'s is (`wr.fn` sees it from 2 bundles on, 🧪 ISS
  -- 2026-12-22). Without S1nco it is not, and the mode is not known here. So `sauAny` holds every
  -- possible writer of the SAU result, and `sau` only the sure ones, whose exact distance to
  -- `wr.fn` a plain `rd S1` in between must not hide
  if bi.rdPorts.contains 1 then
    rd := rd ++ [(.nco, none)]; wr := wr ++ [(.nco, 1), (.sauAny, 2)]
  -- loads, commits, stores
  if bi.vload || bi.sload.isSome then
    wr := wr ++ [(.dreg, 3), (.ldq, 4)]; rd := rd ++ [(.mem, none)]; known := true
  if let some r := bi.sload then
    if isGA r then wr := wr ++ [(.reg r, 4)]
  if !bi.commits.isEmpty then rd := rd ++ [(.dreg, none)]; wr := wr ++ [(.vra, 1)]; known := true
  let isStore := stem.startsWith "st" && stem != "stop"
  if bi.vstore then rd := rd ++ [(.vra, none)] ++ (ragFields 4).map (·, none); wr := wr ++ [(.ptr 4, 1)]
  if isStore || bi.vstore then wr := wr ++ [(.mem, 1), (.stq, 2)]; known := true
  -- a store changes part of the memory and keeps the rest: it reads the memory too
  -- (Pack/ScalarSound.lean treats the memory as one resource)
  if isStore then rd := rd ++ [(.mem, none)]
  -- the load offset (`ld.h2l`, …): `sth` to an odd half-word address changes it from 3 bundles
  -- later on, as a load does, and a line store after it changes it again (🧪 ISS 2026-12-22). The
  -- address is not known here, so every load and store counts; `ld.normal` does not use it
  if isStore || bi.vstore || bi.vload || bi.sload.isSome then wr := wr ++ [(.loff, 3)]
  if !bi.commits.isEmpty && sfx.map lowerS != ["normal"] then rd := rd ++ [(.loff, none)]
  -- writes into the VRA through rV
  let rvWrite := stem == "fill" ||
    (["mv.h", "mv.w", "mv.d", "mv.q"].contains m && lowerS (trimS (ops.headD "")) == "[rv]")
  if rvWrite then
    rd := rd ++ (ragFields 3).map (·, none); wr := wr ++ [(.vra, 1), (.ptr 3, 1)]; known := true
  -- modes, pointers
  if bi.setSmode then wr := wr ++ [(.smode, 0)]; known := true
  -- (`vprec`: a `wr` formats its line with the Vprec set at least 7 bundles before the `wr` itself,
  -- wherever the `rd` was, 🧪 ISS)
  if bi.setPrec then wr := wr ++ [(.prec, 1), (.vprec, 7)]; known := true
  -- the address generators, one resource per field, as `Machine.ragUpdate` changes them (its
  -- order inside a bundle is the `phase`): a set writes one field of one generator, `clr.VRA`
  -- every field of all five
  let mut phase := 0
  for (k, _) in bi.ptrSets do wr := wr ++ [(.ptr k, 1)]; known := true; phase := 2
  for (k, _) in bi.incrSets do wr := wr ++ [(.incr k, 1)]; known := true; phase := 2
  if m == "clr.vra" && ops.isEmpty then
    for k in [0, 1, 2, 3, 4] do wr := wr ++ (ragFields k).map (·, 1)
    known := true; phase := 1
  if (m == "set.vrarange1" || m == "set.vrarange2") && ops.length == 3 then
    if let some k := Timing.parsePtr (ops.headD "") then
      if (ops.drop 1).all (fun o => (Sx.evalConst (trimS o)).isSome) then
        wr := wr ++ [(.rng (if m == "set.vrarange1" then 1 else 2) k, 1)]; known := true; phase := 2
  -- condition codes
  if bi.ccSet then wr := wr ++ [(.cc, 2)]
  -- `btst` keeps the carry and the overflow of the last `cmp`
  if bi.ccUse || stem == "btst" then rd := rd ++ [(.cc, none)]
  if bi.done then rd := rd ++ [(.ldq, none), (.stq, none)]; known := true
  -- scalar registers
  -- names of constants: code labels and data symbols (no register name has an underscore); only
  -- in source operands, so `mv nco_phase, g3` (a special register) stays unknown
  let isConst (t : String) : Bool := isLabel t || t.contains '_'
  -- a whole symbol is one constant, dots included (clang's `L___const.f.a`, `L_.str`)
  let symOp (o : String) : Bool :=
    let t := trimS o
    !t.isEmpty && t.all Sx.isSymChar && (t.front.isAlpha || t.front == '_') && isConst t
  let constSrc := isGA (ops.headD "") &&
    (ops.drop 1).all (fun o => plainOperands [o] isConst || symOp o)
  let ccMv := stem == "mv" && !sfx.isEmpty && sfx.all (ccNames.contains ·) && ops.length == 2 &&
    constSrc
  let ccAlu := ["add", "sub", "and", "or", "xor"].contains stem && !sfx.isEmpty && sfx.all (ccNames.contains ·) && ops.length == 3
  -- a scalar op names its registers; without operands only `nop` / `rts` are scalar (`ror` /
  -- `rol` without operands rotate vector registers under `set.rot`: outside the model until the
  -- rotation is modelled and ISS-checked)
  let plain := (scalarStems.contains stem || stem == "mpy" || stem == "mod") &&
    (!ops.isEmpty || stem == "nop" || stem == "rts") &&
    (plainOperands ops || constSrc && plainOperands [ops.headD ""]) &&
    !(stem == "mv" && !sfx.isEmpty) || ccMv
  let destFirst := !(stem == "cmp" || stem == "btst" || stem.startsWith "st" ||
    stem == "jmp" || stem == "jsr" || stem == "set" || stem == "fill" || stem == "rd" ||
    stem == "wr") && isGA (ops.headD "")
  if plain || known then
    for r in bi.regReads do
      if isGA r then rd := rd ++ [(.reg r, none)]
    -- `sp` (not in `regReads`) and the registers of every source operand
    for o in (if destFirst then ops.drop 1 else ops) do
      for r in gaIn o do rd := rd ++ [(.reg r, none)]
    for o in ops do
      for r in postInc o do wr := wr ++ [(.reg r, 1)]; rd := rd ++ [(.reg r, none)]
    if destFirst && bi.sload.isNone then
      let d := lowerS (trimS (ops.headD ""))
      -- a conditional move keeps the old value when the condition fails: it reads its target
      -- and so does an ALU op with a condition
      if ccMv || ccAlu then rd := rd ++ [(.reg d, none)]
      -- the two-operand form `add sp, +8` changes its target: it reads it
      if ops.length == 2 &&
          ["add", "sub", "and", "or", "xor", "sl", "sr", "div", "mod", "mpy"].contains stem then
        rd := rd ++ [(.reg d, none)]
      wr := wr ++ [(.reg d, aluLatency stem)]
  -- `jmp gR` reads `gR` one op earlier than other readers
  let early := if (stem == "jmp" || stem == "jsr") && ops.length == 1 && isGA (ops.headD "") then
    [Res.reg (lowerS (trimS (ops.headD "")))] else []
  -- loop and address-range set-up: they write no g/a register, and use theirs at some time
  let fixedOps := ["set.loop", "setb.loop", "set.range", "set.br"]
  -- `set.loop` without a g/a register (count and extent constants): it writes no data
  let loopSet := (m == "set.loop" || m == "setb.loop") && plainOperands ops (fun _ => true)
  -- (`set.loop`'s other operands are code addresses, whatever their names: `Machine.decode`
  -- reads only the count)
  let fixed := (if fixedOps.contains m && (loopSet || plainOperands ops (fun t => t.startsWith "L" || t.contains '_'))
    then (ops.flatMap gaIn).eraseDups.map Res.reg else []) ++ (if ncoFix then [Res.nco] else [])
  -- `mv Rn, Rm` and the like move inside the VRA
  if stem == "mv" && ops.length == 2 && ops.all (fun o => (trimS o).startsWith "R") then
    rd := rd ++ [(.vra, none)]; wr := wr ++ [(.vra, 1)]; known := true
  -- control: jumps, calls, returns, loop markers, `fnop`, `nop` move the pc and write no data
  -- (they are never inside a block; in a window they only read the flags, or `gR`, above)
  let control := ["jmp", "jsr", "rts", "loop_begin", "loop_end", "fnop", "nop"].contains (lowerS stem)
  if control && !(plain || known) then
    for r in bi.regReads do
      if isGA r && !early.contains (.reg r) then rd := rd ++ [(.reg r, none)]
  if !(plain || known || control) then rd := rd ++ [(.misc, none)]; wr := wr ++ [(.misc, 1)]
  -- a fixed register is also read at the op's own time (so the resource is looked at at all)
  rd := rd ++ fixed.map (·, none)
  return { reads := rd.eraseDups.filter (fun x => !early.contains x.1), writes := wr.eraseDups,
           early, fixed, covered := plain || known || !fixed.isEmpty || control || loopSet, phase }

/-! ## The allow-list: covered only where a check stands behind the footprint

`effRaw` names reads and writes by class. A class is only as good as the op it was written for:
three times an op fell into a class whose footprint it does not have (RAG sets, operand-less
`ror`, `.sau`). So `effOf` covers an op only through one of the entries below, each tied to a
check of the footprint; every other op is outside the model, whatever `effRaw` says.

* `machine` — `Machine.decode` reads the op and `machineFoot` (the state that `Machine.step`
  reads and writes for it, as resources) is inside `effRaw`'s footprint (`footCheck`). Run on
  every op, at pack time. RAG writes are, in addition, proved (`RagSound.ragUpdate_field`) and
  checked by `ragCheck`.
* `scalar` — one of the `Backend.Scalar.Op` spellings (`scalarForms`): `ScalarSound` proves their
  semantics, `DepsCheck.depsCheck` compares `effRaw` with that footprint, and
  `DepsCheck.allowCheck` that every listed form is the spelling of a checked op.
* `control` — jumps, calls, loop markers (`controlForms`): they write no data and are never inside
  a block; a window only sees their reads.

`vspa-isel-test` enumerates every mnemonic of `encoding/vspa2_insns.json` (`DepsCheck.allowCheck`)
and fails if one is covered without one of these. -/

/-- The kind of one operand: `g`, `a`, `sp`, `n` (constant), `label`, `sym` (other names),
`[a+n]` / `[a+g]` / `[sp+n]` / `[a]` / `[a]+n` / `[a]+r` (memory), `?` (anything else). -/
def opKind (isLabel : String → Bool) (o : String) : String :=
  let t := lowerS (trimS o)
  let reg (x : String) : String := if x == "sp" then "sp" else if x.startsWith "g" then "g" else "a"
  if isGA t then reg t
  else if t.startsWith "[" then
    match t.splitOn "]" with
    | [inner, rest] =>
      let i := (inner.drop 1).toString
      match gaIn i, gaIn rest with
      | [b], [] =>
        let off := if lowerS (trimS i) == b then "" else "+n"
        let post := if (trimS rest).isEmpty then "" else "+n"
        "[" ++ reg b ++ off ++ "]" ++ post
      | [b, x], [] => if i.toLower.replace " " "" == b ++ "+" ++ x && reg b == "a" && reg x == "g" && (trimS rest).isEmpty then "[a+g]" else "?"
      | [b], [_] => if lowerS (trimS i) == b then "[" ++ reg b ++ "]+r" else "?"
      | _, _ => "?"
    | _ => "?"
  else if (Sx.evalConst t).isSome then "n"
  else if isLabel (trimS o) then "label"
  else "sym"

/-- `mnemonic k1,k2,…` (lower case, operand kinds). -/
def opShape (ins : SxInsn) (isLabel : String → Bool := fun _ => false) : String :=
  lowerS ins.mnemonic ++ " " ++ ",".intercalate (ins.operands.map (opKind isLabel))

/-- The spellings of `Backend.Scalar.Op` (`Op.text`), as shapes. -/
def scalarForms : List String :=
  (["add", "sub", "and", "or", "xor", "sl", "sr", "sr.s", "mpy", "div", "mod"].flatMap
    fun o => [o ++ " g,g,g", o ++ " g,g,n"]) ++
  (["eq", "ne", "cs", "lo", "hs", "hi", "ls", "mi", "pl", "lt", "le", "gt", "ge", "vs", "vc"].flatMap
    fun c => [s!"mv.{c} g,g", s!"mv.{c} g,n"] ++
      ["add", "sub", "and", "or", "xor"].flatMap fun o => [s!"{o}.{c} g,g,g", s!"{o}.{c} g,g,n"]) ++
  ["div.s g,g,g", "mod.s g,g,g", "cmp g,n", "or g,n", "ldh.s g,[a+n]", "ldh g,[sp+n]",
   "ldh.s g,[sp+n]", "sth [sp+n],g", "st [sp+n],a", "mv a,a", "mv g,sym", "mv a,sym", "mv a,label",
   "ld g,[a]+n", "ldh g,[a]+n", "ldhs.s g,[a]+n", "st [a]+n,g", "sth [a]+n,g",
   "ld g,[a+g]", "ld.x2 g,[a+g]", "ldh g,[a+g]", "ldh.s g,[a+g]", "sth [a+g],g", "st.x2 [a+g],g"] ++
  ["mv g,g", "mv g,n", "mv a,g", "mv g,a", "mv g,sp", "mv sp,g", "mv g,label", "not g,g",
   "cmp g,g", "btst g,n", "cmp g,sym", "ld g,[a+n]", "ldh g,[a+n]", "st [a+n],g", "sth [a+n],g",
   "ld g,[sp+n]", "st [sp+n],g", "add sp,n", "sub sp,n", "nop ", "rts "]

/-- Control ops: they move the pc and write no data. -/
def controlForms (m : String) : Bool :=
  let (stem, _) := splitMnemonic m
  ["jmp", "jsr", "rts", "loop_begin", "loop_end", "fnop", "nop"].contains (lowerS stem)

/-- What `Machine.step` (Machine/Run.lean) reads and writes for one instruction, as resources of
the dependence model, with the bundle distance at which a write is seen; `fixed`: registers whose
machine state (`set.br`'s bit-reversal, `set.loop`'s count) has no resource of its own. `none`:
the instruction changes state that has no resource (`set.creg`, `set.rot`, `ror`, unsupported):
such an op must stay outside the model. -/
structure Foot where
  reads : List Res := []
  writes : List (Res × Nat) := []
  fixed : List Res := []

def regRes (r : Machine.Reg) : Res := .reg r.name

def srcRes : Machine.Src → List Res
  | .reg r => [regRes r]
  | .imm _ => []

def postRes : Machine.PostMod → List Res
  | .reg r _ => [regRes r]
  | _ => []

open Machine in
def machineFoot : Instr → Option Foot
  | .nop | .fnop | .loopBegin | .loopEnd | .rts => some {}
  -- phaseScalar: from the state before the bundle, seen by the next bundle
  | .mv d x => some { reads := srcRes x, writes := [(regRes d, 1)] }
  | .add d x y _ | .logic _ d x y => some { reads := srcRes x ++ srcRes y, writes := [(regRes d, 1)] }
  -- phaseMem: the line lands in the data register (`inflight`, due 3), a scalar word in its
  -- register (`sload`, usable from +4); the pointer is post-modified for the next bundle
  | .ldScalar d r pm =>
    some { reads := [regRes r, .mem] ++ postRes pm, writes := [(regRes d, 4), (regRes r, 1)] }
  | .ldV r pm => some { reads := [regRes r, .mem] ++ postRes pm, writes := [(.dreg, 3), (regRes r, 1)] }
  -- the divider (Machine/Div.lean): operands from before the bundle, the result through `sload`
  -- (usable from +7); `div`/`mod gD, #n` read gD
  | .divmod d x y _ _ => some { reads := srcRes x ++ srcRes y, writes := [(regRes d, 7)] }
  | .stV r pm | .stW r pm _ =>
    some { reads := [regRes r, .vra, .mem] ++ postRes pm ++ ragFields 4,
           writes := [(.mem, 1), (regRes r, 1), (.ptr 4, 1)] }
  -- phaseVra: ld.<mode> commits the data register; wr / fill / mv [rV] write through rV
  | .ldR _ _ => some { reads := [.dreg], writes := [(.vra, 1)] }
  | .wr _ => some { reads := [.vres, .vprec] ++ ragFields 3, writes := [(.vra, 1), (.ptr 3, 1)] }
  | .fillW x | .mvWrV x =>
    some { reads := srcRes x ++ ragFields 3, writes := [(.vra, 1), (.ptr 3, 1)] }
  -- phaseRd: VRA, pointer and precision from before the bundle, the bundle's own S mode
  | .rd p =>
    -- (`rd S1` under S1nco draws NCO samples and advances the index: `nco`, whatever the mode)
    let n : Foot := if p == 1 then { reads := [.nco], writes := [(.nco, 1), (.sauAny, 2)] } else {}
    some { reads := ragFields p ++ [.vra, .prec, .smode] ++ n.reads,
           writes := [(.snap p, 2), (.ptr p, 1)] ++ n.writes }
  -- phaseAU: the sources are the newest snapshots ≥ 2 old, `wr` takes a result ≥ 4 old
  | .rmad | .cmad => some { reads := [.snap 0, .snap 1, .snap 2], writes := [(.vres, 4)] }
  -- the accumulator ops: the newest result (`acc`) or the one ≥ 4 old (`fb`) in place of a source
  | .mads => some { reads := [.snap 0, .snap 1, .snap 2], writes := [(.vres, 4), (.acc, 1)] }
  | .rmac | .cmac => some { reads := [.snap 0, .snap 1, .acc], writes := [(.vres, 4), (.acc, 1)] }
  | .maf => some { reads := [.snap 1, .snap 2, .fb], writes := [(.vres, 4), (.acc, 1)] }
  | .clrAU => some { writes := [(.vres, 4), (.acc, 1), (.fb, 4)] }
  -- phaseMode
  | .setPrec _ => some { writes := [(.prec, 1), (.vprec, 7)] }
  | .setSmode _ => some { writes := [(.smode, 0)] }
  -- ragUpdate (RagSound.lean)
  | .setPtr p _ => some { writes := [(.ptr p, 1)] }
  | .setIncr p _ => some { writes := [(.incr p, 1)] }
  | .setRange n p _ _ => some { writes := [(.rng n p, 1)] }
  | .clrVRA => some { writes := [0, 1, 2, 3, 4].flatMap fun k => (ragFields k).map (·, 1) }
  -- set-up state without a resource of its own, kept in place through its register
  | .setBr r _ => some { fixed := [regRes r] }
  | .setLoop x => some { fixed := srcRes x }
  | .setCreg _ _ | .setRot _ | .ror | .unsupported _ => none
  -- `mvip` (IP-register log and environment reads): no resource in this model, so the op stays
  -- outside it, as it did while the machine did not decode it
  | .ipWr _ _ _ | .ipRd _ _ _ => none
  -- the NCO (phaseNco, Machine/NcoState.lean): `St.nco` changes from the next bundle on (its
  -- `pend` list), and every op on it is fixed against it (the state ages every bundle)
  | .setNco _ _ _ | .ncoKImm _ _ => some { reads := [.nco], writes := [(.nco, 1)], fixed := [.nco] }
  | .ncoK r | .ncoFreq r => some { reads := [.nco, regRes r], writes := [(.nco, 1)], fixed := [.nco] }
  | .ncoSwap r =>
    some { reads := [.nco, regRes r], writes := [(.nco, 1), (regRes r, 1)], fixed := [.nco] }
  | .ncoRead r => some { reads := [.nco], writes := [(regRes r, 1)], fixed := [.nco] }
  | .nco => some { reads := [.nco], writes := [(.nco, 1), (.sau, 2), (.sauAny, 2), (.snap 1, 2)], fixed := [.nco] }
  -- phaseVra: the newest SAU result ≥ 2 bundles old into the VRA line at rV (post-modified)
  | .wrFn => some { reads := [.sau, .sauAny, .vprec] ++ ragFields 3, writes := [(.vra, 1), (.ptr 3, 1)] }

/-- `none` if `effRaw`'s footprint `e` holds the machine footprint `f`: every read, every write
with the same distance (the first write of the resource), every fixed register, and no
register write the machine does not make. -/
def footCheck (f : Foot) (e : Eff) : Option String := Id.run do
  for r in f.reads do
    if !(e.reads.any (·.1 == r)) && !(e.fixed.contains r) then return some s!"read of {repr r} missing"
  for (r, L) in f.writes do
    match e.writes.find? (·.1 == r) with
    | none => return some s!"write of {repr r} missing"
    | some (_, L') => if L' != L then return some s!"{repr r} at {L'} in the model, {L} on the machine"
  for r in f.fixed do
    if !(e.fixed.contains r) then return some s!"fixed {repr r} missing"
  for (w, _) in e.writes do
    if let .reg _ := w then
      if !(f.writes.any (·.1 == w)) then return some s!"the model writes {repr w}, the machine does not"
  return none

inductive Evidence where
  | machine | scalar | control
  deriving BEq, Repr, Inhabited

/-- The entry of the allow-list that covers `ins`, if any (see above). -/
def evidence (ins : SxInsn) (isLabel : String → Bool := fun _ => false) : Option Evidence :=
  let e := effRaw ins isLabel
  match machineFoot (Machine.decode ins) with
  | some f => if (footCheck f e).isNone then some .machine
    else if scalarForms.contains (opShape ins isLabel) then some .scalar else none
  | none =>
    if scalarForms.contains (opShape ins isLabel) then some .scalar
    else if controlForms ins.mnemonic && e.writes.isEmpty then some .control
    else none

/-- The dependence model: `effRaw`, covered only through the allow-list. -/
def effOf (ins : SxInsn) (isLabel : String → Bool := fun _ => false) : Eff :=
  let e := effRaw ins isLabel
  if e.covered && (evidence ins isLabel).isSome then e
  else { e with covered := false,
                reads := e.reads ++ (if e.reads.any (·.1 == .misc) then [] else [(.misc, none)]),
                writes := e.writes ++ (if e.writes.any (·.1 == .misc) then [] else [(.misc, 1)]) }

/-! ## Difference constraints → edges -/

/-- A node of the block's op list: 0 = start anchor, 1..n = ops, n+1 = end anchor. -/
abbrev Node := Nat

/-- `P(nx) + offx ≤ P(ny) + offy + c` as an edge on the later node (`none` = infeasible).
Returns `some none` when it always holds (in-order positions). -/
def toEdge (nx : Node) (offx : Int) (ny : Node) (offy : Int) (c : Int) :
    Option (Option (Node × Edge)) :=
  let k := offy - offx + c   -- P(nx) − P(ny) ≤ k
  if nx == ny then (if 0 ≤ k then some none else none)
  else if nx < ny then
    -- P(ny) ≥ P(nx) − k
    if -k ≤ 0 then some none else some (some (ny, ⟨nx, (-k).toNat, none⟩))
  else
    -- nx after ny: P(nx) ≤ P(ny) + k
    if k < 0 then none else some (some (nx, ⟨ny, 0, some k.toNat⟩))

/-- An op occurrence in a context window: its node and offset (`P = P(node) + off`), its
original position, and its program order within the trace. -/
structure Occ where
  node : Node
  off : Int
  pos : Nat
  ord : Nat
  /-- Inside the block (its position is free) or a fixed outside op. -/
  inside : Bool
  deriving Inhabited, Repr

/-- A bundle the timed model does not cover: a write through rV (`fill.*`, `mv.* [rV]`) beside
* a `set.VRAptr` of another port: rV loses its post-increment (`Machine.vCancel`), or
* a `set.VRAincr` of rV: the write steps by the new increment (`Machine.vIncr`), in either text
  order, so a set pulled up into the bundle of an earlier write changes where the next one goes.
(🧪 ISS 2026-12-22, tests/machine/vspa/vptr.sx, vincr.sx; silicon does neither, and the machine stops; `wr`, `rd` and `st` beside such sets
behave as the timed model says.) `RagSound.ragUpdate_field` assumes `vCancel = false` and
`vIncr = none` of every bundle. This test is the machine's own on the decoded ops, or a textual
superset of it for the forms `Machine.decode` does not read (`fill.h`/`.d`, `mv.h`/`.d`/`.q [rV]`,
`mv.VRAptr`, the five-operand sets): `rvBundle_premises`. -/
def rvBundle (insns : List SxInsn) : Bool :=
  let rvWrite (ins : SxInsn) : Bool :=
    let (stem, sfx) := splitMnemonic ins.mnemonic
    stem == "fill" || (stem == "mv" && !sfx.isEmpty &&
      lowerS ((trimS (ins.operands.headD "")).replace " " "") == "[rv]")
  let sets (ins : SxInsn) : Bool :=
    let bi := addInsn {} ins
    bi.ptrSets.any (·.1 != 3) || bi.incrSets.any (·.1 == 3)
  Machine.vCancel (insns.map Machine.decode) || (Machine.vIncr (insns.map Machine.decode)).isSome ||
    (insns.any rvWrite && insns.any sets)

/-- The packer's obligation for `RagSound.ragUpdate_field`: a bundle that passes `rvBundle` meets
both of its premises. -/
theorem rvBundle_premises (insns : List SxInsn) (h : rvBundle insns = false) :
    Machine.vCancel (insns.map Machine.decode) = false ∧
    Machine.vIncr (insns.map Machine.decode) = none := by
  simp only [rvBundle, Bool.or_eq_false_iff] at h
  exact ⟨h.1.1, by simpa using h.1.2⟩

/-- `mv X, S` with S one of `g6`, `g7`, `a10`, `a11` beside a set of a VRA pointer or increment: when
the value is 256..383 the `mv` is lost and X keeps its old value (🧪 ISS 2026-12-22; the values of
registers are not known here, so any value counts). Measured for `set.VRAptr` / `set.VRAincr` with
one port; `setA`/`setB`, `mv.VRAptr` and the five-operand forms are refused unmeasured. -/
def mvLost (insns : List SxInsn) : Bool :=
  let named (o : String) : String := lowerS ((trimS o).replace " " "")
  let vraSet (ins : SxInsn) : Bool :=
    (splitMnemonic ins.mnemonic).2.any fun s => ["vraptr", "vraincr"].contains (lowerS s)
  let mvHigh (ins : SxInsn) : Bool :=
    lowerS (splitMnemonic ins.mnemonic).1 == "mv" && !vraSet ins &&
      ["g6", "g7", "a10", "a11"].contains (named (ins.operands.getLastD "")) &&
      named (ins.operands.headD "") != "[rv]"
  insns.any mvHigh && insns.any vraSet

/-- `mv.* [rV]` / `fill.*` beside a commit `ld.<mode> Rn` or a `clr Rn`: exactly 3 bundles after a scalar load, rV
loses its post-increment (🧪 ISS 2026-12-22, `mv.w`/`fill.w` with `ld.normal`/`ld.h2l`). Refused
whatever comes before it. -/
def rvCommit (insns : List SxInsn) : Bool :=
  insns.any (fun ins =>
    let (stem, _) := splitMnemonic ins.mnemonic
    stem == "fill" || (stem == "mv" &&
      lowerS ((trimS (ins.operands.headD "")).replace " " "") == "[rv]")) &&
  insns.any fun ins => !(addInsn {} ins).commits.isEmpty ||
    (lowerS ins.mnemonic == "clr" && !ins.operands.isEmpty)

/-- `sth` beside an AU op: `rmad`, `rmac`, `mads` and `maf` deliver a wrong result (🧪 ISS
2026-12-22); `cmad`, `cmac` and `clr.au` do not. AU ops that were not measured are refused too. -/
def sthAu (insns : List SxInsn) : Bool :=
  insns.any (fun ins => (splitMnemonic ins.mnemonic).1.startsWith "sth") &&
  insns.any fun ins => (addInsn {} ins).auOp && !["cmad", "cmac"].contains (lowerS ins.mnemonic)

/-- Whether the timed model may treat the bundle `insns` as written: its ops read the state
before the bundle, `fill.*` / `mv.* [rV]` included (they write through the rV from before the
bundle, beside a `set.VRAptr rV` too: 🧪 ISS 2026-12-22, vptr.sx), and `ragUpdate`'s order inside a
bundle (post-modify, then `clr.VRA`, then the sets) is the order of `Eff.phase`, which Measure.lean
puts into `ord` and Pack/RagSound.lean proves. Two writes of one field with the same visibility in
the original stay at the same distance (`chainCons`), so they share a bundle in the new code too,
in the same order. The exceptions are the `rvBundle`, `mvLost`, `rvCommit` and `sthAu`
bundles: a written one keeps its block, and
every block whose window holds it; the packer never forms one (`Measure.legalItems`, and the check
after packing). -/
def bundleInOrder (insns : List SxInsn) : Bool :=
  !rvBundle insns && !mvLost insns && !rvCommit insns && !sthAu insns

theorem rvBundle_of_inOrder {insns : List SxInsn} (h : bundleInOrder insns = true) :
    rvBundle insns = false := by
  simp only [bundleInOrder, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1.1

/-! Difference constraints for one resource in one context. `ws`: writers (occurrence, latency);
`rs`: readers (occurrence, exact distance). A constraint `(x, y, c)` means `P(x) ≤ P(y) + c`, with
`P(o)` the new position of occurrence `o` (its node's position plus its offset). Theorem
`resCons_sees` (Pack/Visibility.lean): positions that meet them make every reader see the write
it sees in the original. -/

/-- Original visibility of a write: issue position + latency. -/
def visO (w : Occ × Nat) : Int := (w.1.pos : Int) + w.2

/-- Visibility order of writes; between equal visibilities, program order. -/
def wle (a b : Occ × Nat) : Bool :=
  decide (visO a < visO b) || (decide (visO a = visO b) && decide (a.1.ord ≤ b.1.ord))

/-- Consecutive writers keep their order: strictly later visibility, or (a tie in the original)
the same distance, so the tie and its program order stay. -/
def chainCons : List (Occ × Nat) → List (Occ × Occ × Int)
  | a :: b :: rest =>
    (if visO a = visO b then
      [(a.1, b.1, (a.1.pos : Int) - b.1.pos), (b.1, a.1, (b.1.pos : Int) - a.1.pos)]
    else [(a.1, b.1, (b.2 : Int) - a.2 - 1)]) ++ chainCons (b :: rest)
  | _ => []

/-- A reader stays at or after its writer's visibility and before the next writer's; an exactly
timed read also keeps its original distance. `s`: the writers in visibility order. -/
def readCons (s : List (Occ × Nat)) (r : Occ) (ex : Option Nat) : List (Occ × Occ × Int) :=
  (match (s.filter fun w => decide (visO w ≤ r.pos)).getLast? with
   | some w => [(w.1, r, -(w.2 : Int))] ++
       (if ex.isSome then [(r, w.1, (r.pos : Int) - w.1.pos)] else [])
   | none => []) ++
  (match s.find? (fun w => decide ((r.pos : Int) < visO w)) with
   | some n => [(r, n.1, (n.2 : Int) - 1)]
   | none => [])

def resCons (ws : List (Occ × Nat)) (rs : List (Occ × Option Nat)) : List (Occ × Occ × Int) :=
  let s := ws.mergeSort wle
  chainCons s ++ rs.flatMap fun (r, ex) => readCons s r ex

end Vspa.Pack
