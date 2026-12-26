/-
The command layer of the VSPA backend: the counterpart of the bootstrap backend's
`rattle/bootstrap/backend/src/X64.antt` (code for words) and `Commands.antt` (code for commands),
with the frame, entry, exit and call code of `Statements/Calls.antt` and `Frames.antt`
(docs/BACKEND.md). Written as data and total functions so that the AnTT port is a
translation; proofs in `Backend.CommandsProofs`.

What it covers of the bootstrap's language (`Words.antt`): the words `number`, `below` (a frame
address), `load`, `unary`, `binary` (all 14 operators of `Backend.Words`), and the commands
`skip`, `⨾`, `store` (`below` is `Expr.frame`). Not yet: `choose`, `branch` (need jumps inside
composed code), `above`,
`address_of` and `thread_pointer` (need the linker), the 128-bit and byte-stream words, and
`copy`/`move_bytes`/`fill_bytes`/`spread`.

Conventions (own choices, docs/BACKEND.md, §8):
* A word is computed into `g k` with `g (k+1)` … `g 7` as scratch: the operands of a binary word
  go to `g k` and `g (k+1)`, a test uses `g (k+2)`. The registers below `k` and `g8`–`g11` are
  kept. The bootstrap spills to temporaries when it runs out of registers; here `need` says how
  many registers a word takes; the theorems need at most eight (so `g8`–`g11` stay untouched),
  and a word that needs more is not supported yet. Spilling is future work.
* `a10` is the scratch address register of every access.
* Every value lives in the frame (as in the bootstrap): the body keeps nothing in registers across
  a command, so a call may clobber `g0`–`g7` and `a0`–`a11` (caller-saved in the NXP ABI), and
  the callee-saved `g8`–`g11`, `a12`–`a19` are never written at all.
* Frame (stack grows up, `sp` in half-words, docs/BACKEND.md): the prologue moves `sp` up by
  the frame size; the word at half-word `sp − 2` holds the return address (soft linkage, `Link`);
  parameter `i` (≤ 6, in `g i` at entry, NXP's integer argument registers) is stored at half-word
  `sp − 2(i+2)`, Rattle byte address `2·sp − 4(i+2)`; the other homes lie below. The result
  goes back in `g0`.
* Rattle byte addresses become half-word addresses by a logical shift of the *whole* 32-bit
  address at each access (`selAddress`), which is exact for every 32-bit value
  (`selAddress_exact`); no pass converts a partial address.
-/
import VspaModel.Backend.IselProofs

namespace Vspa.Backend

/-! ## Words -/

/-- The words of the bootstrap language that this layer compiles (`Words.antt` `Word`). -/
inductive Expr where
  | number (v : Word)
  /-- The bootstrap's `below off` (renamed: Lean derives its own `Expr.below`): the byte address
  `off` bytes below the frame's top, `2·sp − off`. -/
  | frame (off : Nat)
  | load (w : Width) (addr : Expr)
  | unary (op : Unary) (a : Expr)
  | binary (op : Binary) (a b : Expr)
  deriving Repr, Inhabited

/-- Whether an operator can be applied (`CanApply` as a test). -/
def canApplyB : Binary → Word → Bool
  | .divide, b => b != 0
  | .remainder, b => b != 0
  | _, _ => true

/-- What `load w p` gives, at a Rattle byte address `p` (docs/BACKEND.md). -/
def loadValue (m : Nat → Half) (w : Width) (p : Word) : Word :=
  match w with
  | .bits8 => (byteView m p.toNat).setWidth 32
  | .bits16 => (m (p.toNat / 2)).setWidth 32
  | .bits32 => readWord m (p.toNat / 2)

/-- The meaning of a word with the frame's top at half-word `sp`; `none` when it divides by 0. -/
def Expr.eval (sp : Word) (m : Nat → Half) : Expr → Option Word
  | .number v => some v
  | .frame off => some ((sp <<< 1) - BitVec.ofNat 32 off)
  | .load w a => (a.eval sp m).map (loadValue m w)
  | .unary op a => (a.eval sp m).map (applyUnary op)
  | .binary op a b => do
    let x ← a.eval sp m
    let y ← b.eval sp m
    if canApplyB op y then some (apply op x y) else none

/-- Registers a word takes, counting the one its value ends in. -/
def Expr.need : Expr → Nat
  | .number _ => 1
  | .frame _ => 1
  | .load _ a => max a.need 2
  | .unary _ a => a.need
  | .binary _ a b => max (max a.need (b.need + 1)) 3

/-- `g k` (for `k < 12`). -/
def wr (k : Nat) : G := ⟨k % 12, Nat.mod_lt _ (by decide)⟩

/-- The scratch address register. -/
def ta : A := 10

/-- The largest `k` of `ld gD,[sp-k]` / `st [sp-k],gS` that the code uses: each assembles as one
S op up to there (checked with the assembler). -/
def spMax : Nat := 274

/-- The frame top `sp` (a half-word address) is where `ld/st [sp-k]` reach the same word as the
address `2·sp − 2k`: at least `spMax` (the stack starts above it) and below `2^19` (DMEM is far
below; the address `2·sp` then does not wrap, and `sp` keeps what is written to it). -/
def SpOk (sp : Word) : Prop := spMax ≤ sp.toNat ∧ sp.toNat < 2 ^ 19

/-- A 32-bit frame word that `ld/st [sp-k]` reach directly: its half-word depth `k`. -/
def Expr.spWord : Expr → Option Nat
  | .frame off => if off % 4 == 0 && off / 2 ≤ spMax then some (off / 2) else none
  | _ => none

/-- A 32-bit load or store at `a` that `ld/st [sp-k]` do: its `k`. -/
def Expr.spAccess (w : Width) (a : Expr) : Option Nat :=
  if w == .bits32 then a.spWord else none

/-- Code that puts the word in `g k` (`X64.antt` `into`). A 32-bit frame word near the top is
one `ld gD,[sp-k]`. -/
def into : Expr → Nat → List Op
  | .number v, k => [.mvi (wr k) v]
  | .frame off, k => [.fromSp (wr k), .alui .sl (wr k) (wr k) 1#32,
                      .alui .sub (wr k) (wr k) (BitVec.ofNat 32 off)]
  | .load w a, k => match Expr.spAccess w a with
    | some h => .ldSp (wr k) h :: nops 3
    | none => into a k ++ selLoad w (wr k) (wr k) (wr (k + 1)) ta
  | .unary op a, k => into a k ++ selUnary op (wr k) (wr k)
  | .binary op a b, k =>
    into a k ++ into b (k + 1) ++ selBinary op (wr k) (wr k) (wr (k + 1)) (wr (k + 2))

/-! ## Commands -/

/-- The commands of the bootstrap language that this layer compiles (`Words.antt` `Command`). -/
inductive Cmd where
  | skip
  | seq (a b : Cmd)
  | store (w : Width) (to v : Expr)
  deriving Repr, Inhabited

/-- What `store w p x` does to memory, at a Rattle byte address `p`. -/
def storeEffect (m : Nat → Half) (w : Width) (p x : Word) : Nat → Half :=
  match w with
  | .bits8 => updMem m (p.toNat / 2) (setByte (m (p.toNat / 2)) (p.toNat % 2) x)
  | .bits16 => updMem m (p.toNat / 2) (x.setWidth 16)
  | .bits32 => writeWord m (p.toNat / 2) x

/-- The meaning of a command: the memory after it, or `none` when a word divides by 0. -/
def Cmd.eval (sp : Word) : Cmd → (Nat → Half) → Option (Nat → Half)
  | .skip, m => some m
  | .seq a b, m => (a.eval sp m).bind (b.eval sp)
  | .store w to v, m => do
    let p ← to.eval sp m
    let x ← v.eval sp m
    some (storeEffect m w p x)

/-- Registers a command takes. -/
def Cmd.need : Cmd → Nat
  | .skip => 0
  | .seq a b => max a.need b.need
  | .store _ to v => max (max to.need (v.need + 1)) 5

/-- Code for a command (`Commands.antt` `command_code`). A store to a 32-bit frame word near the
top is one `st [sp-k],gS`. -/
def cmdCode : Cmd → List Op
  | .skip => []
  | .seq a b => cmdCode a ++ cmdCode b
  | .store w to v => match Expr.spAccess w to with
    | some h => into v 1 ++ [.stSp h (wr 1)]
    | none => into to 0 ++ into v 1 ++ selStore w (wr 0) (wr 1) (wr 2) (wr 3) (wr 4) ta

/-! ## Frames, entry, exit, calls -/

/-- A function's frame (`Frames.antt` `Plan`, reduced): its size in half-words and how many
one-word parameters arrive in `g0`… -/
structure Frame where
  size : Nat
  /-- Parameters that arrive in `g0`… (at most 6, NXP's integer argument registers). -/
  params : Nat
  /-- Makes no call: with the soft linkage it keeps the return address in `g7` (its words and
  commands then need at most 7 registers) instead of its frame. -/
  leaf : Bool := false
  deriving Repr

/-- How Rattle functions return (docs/BACKEND.md; the choice is pending, so both exist and
only `prologue`, `epilogue`, `callCode` and `cEntry` depend on it).
* `soft` (provisional default, option B): the caller puts the return address in `g7`
  (`mv g7, L`) and jumps; the callee keeps it in its frame and returns with `jmp g7`. The
  hardware return stack is not used, so recursion is bounded only by the data stack.
* `hw` (option A): `jsr`/`rts`, at most 16 return addresses in use. -/
inductive Link where
  | soft
  | hw
  deriving Repr, DecidableEq

/-- The link register of the soft linkage. -/
def linkReg : G := 7

/-- Half-word depth below the frame's top of the link's home (byte depth 4). -/
def linkHalf : Nat := 2

/-- The byte depth below the frame's top of parameter `i`'s home (after the link's word, which
both linkages reserve so the layout does not depend on the choice). -/
def paramDepth (i : Nat) : Nat := 4 * (i + 2)

/-- The word that reads parameter `i` (`Calls.antt` `incoming`, after `receive`). -/
def param (i : Nat) : Expr := .load .bits32 (.frame (paramDepth i))

/-- Parameter `6 + j`, which the caller left on the stack (NXP C ABI, measured 2026-12-21: the
7th integer argument at the caller's `[sp−2]`, the 8th at `[sp−4]`, …; `jsr` leaves `sp` alone).
The callee reads it in place, below its own frame: byte depth `2·size + 4(j+1)`. -/
def stackParam (f : Frame) (j : Nat) : Expr := .load .bits32 (.frame (2 * f.size + 4 * (j + 1)))

/-- Stores of parameters `0 … n−1` from `g0 … g(n−1)` into their homes. -/
def storeParams : Nat → List Op
  | 0 => []
  | n + 1 => storeParams n ++ [.stSp (2 * (n + 2)) (wr n)]

/-- Whether the function keeps the return address in its frame: soft linkage, not a leaf. -/
def savesLink (l : Link) (f : Frame) : Bool := l == .soft && !f.leaf

/-- The store of the return address into its frame, if kept there. -/
def storeLink (save : Bool) : List Op := if save then [.stSp linkHalf linkReg] else []

/-- Entry: claim the frame, store the parameters in their homes, and with the soft linkage the
return address (`Calls.antt` `prologue`). -/
def prologue (l : Link) (f : Frame) : List Op :=
  .addSp f.size :: storeParams f.params ++ storeLink (savesLink l f)

/-- Memory after the parameters are stored, with the frame's top at `sp`. -/
def paramMem (m : Nat → Half) (sp : Word) (g : G → Word) : Nat → Nat → Half
  | 0 => m
  | n + 1 => writeWord (paramMem m sp g n) (sp.toNat - 2 * (n + 2)) (g (wr n))

/-- Memory at the start of the body. -/
def entryMem (save : Bool) (m : Nat → Half) (sp : Word) (g : G → Word) (n : Nat) : Nat → Half :=
  if save then writeWord (paramMem m sp g n) (sp.toNat - linkHalf) (g linkReg)
  else paramMem m sp g n

/-- The straight end of the exit: the result in `g0`, the frame given back; with the soft
linkage the return address reloaded into `g7`. `jmp g7` reads `g7` one op earlier than other
readers (ISS, 2026-12-21: a load needs 4 ops between it and the `jmp`, an `mv` 1), so the
load is followed by 4 ops. -/
def exitTail : Link → Frame → List Op
  | .soft, f => if f.leaf then [.subSp f.size]
      else [.ldSp linkReg linkHalf, .subSp f.size, .nop, .nop, .nop]
  | .hw, f => [.subSp f.size]

def exitOps (l : Link) (f : Frame) (result : Expr) : List Op := into result 0 ++ exitTail l f

/-- The return and its two delay ops. -/
def returnOps : Link → List Op
  | .soft => [.jmpR linkReg, .nop, .nop]
  | .hw => [.rts, .nop, .nop]

/-- Exit (`Calls.antt` `return_code` and `leave`). -/
def epilogue (l : Link) (f : Frame) (result : Expr) : List Op :=
  exitOps l f result ++ returnOps l

/-- A whole function. -/
def function (l : Link) (f : Frame) (body : Cmd) (result : Expr) : List Op :=
  prologue l f ++ cmdCode body ++ epilogue l f result

/-- The jump into a function at op index `target`, placed at op index `at`; control comes back
at `at + (callOps l at target).length`. -/
def callOps (l : Link) (at_ target : Nat) : List Op :=
  match l with
  | .soft => [.mvLabel linkReg (at_ + 4), .jmp target, .nop, .nop]
  | .hw => [.jsr target, .nop, .nop]

/-- The arguments in `g0`, `g1`, … in order: argument `i` is computed at depth `i`, which keeps
the ones before it. -/
def passArgs : List Expr → Nat → List Op
  | [], _ => []
  | e :: es, k => into e k ++ passArgs es (k + 1)

/-- Stack arguments: argument `6 + j` of `n` is computed into `g0` and stored at `[sp + 2n − 2(j+1)]`,
above the caller's frame, where the callee finds it once `sp` has moved up by `2n` (`stackParam`). -/
def passStack (n : Nat) : List Expr → Nat → List Op
  | [], _ => []
  | e :: es, j => into e 0 ++ [.stSpUp (2 * n - 2 * (j + 1)) (wr 0)] ++ passStack n es (j + 1)

/-- `add sp, +h` / `sub sp, +h` around a call with stack arguments (none without). -/
def pushSp (h : Nat) : List Op := if h = 0 then [] else [.addSp h]
def popSp (h : Nat) : List Op := if h = 0 then [] else [.subSp h]

/-- A call placed at op index `at`, of the function at op index `target`, whose result is stored
(32 bits) at `home` (`Calls.antt` `function_call`): stack arguments first (they use `g0`), then
the register arguments; `sp` moves over the stack arguments for the call. -/
def callCode (l : Link) (at_ target : Nat) (args : List Expr) (home : Expr) : List Op :=
  let n := (args.drop 6).length
  let pass := passStack n (args.drop 6) 0 ++ passArgs (args.take 6) 0 ++ pushSp (2 * n)
  pass ++ callOps l (at_ + pass.length) target ++ popSp (2 * n) ++
    into home 1 ++ selStore .bits32 (wr 1) (wr 0) (wr 2) (wr 3) (wr 4) ta

/-- The C-callable entry of a Rattle function at op index `target`, placed at `at`: NXP's C
calls it with `jsr` (one hardware return address), it calls the function with the linkage `l`
and returns with `rts`. With `hw` it is a tail jump in all but name. -/
def cEntry (l : Link) (at_ target : Nat) : List Op :=
  callOps l at_ target ++ [.rts, .nop, .nop]

/-! ## The stack limit (docs/BACKEND.md) -/

/-- The link-time symbol that bounds the stack (a half-word address in immediates). -/
def limitSym : String := "rattle_stack_limit"

/-- The check at a function's entry, before anything is stored (`Calls.antt` `prologue`, which
compares with `R15`): if the frame would reach past the limit (`sp > limit − size`, unsigned),
jump to `overflowAt`. `g6` is free at entry (parameters in `g0`–`g5`, the link in `g7`). The
model takes the limit to be `lim`. A test may name another symbol (`sym`). `extra`: what the
function's calls store above its frame (their stack arguments, `Fn.maxA`), checked with it. -/
def stackCheck (f : Frame) (lim : Word) (overflowAt : Nat) (sym : String := limitSym)
    (extra : Nat := 0) : List Op :=
  [.fromSp 6, .cmpLim 6 sym lim (f.size + extra), .nop, .jmpc .hi overflowAt, .nop, .nop]

/-- The entry check where the driver emits one (`ck`: the function lies on a cycle of the call
graph, docs/BACKEND.md), nothing elsewhere. -/
def chkCode (ck : Bool) (f : Frame) (lim : Word) (overflowAt : Nat) (extra : Nat := 0) : List Op :=
  if ck then stackCheck f lim overflowAt limitSym extra else []

/-- The length of `chkCode ck`. -/
def chkLen (ck : Bool) : Nat := if ck then 6 else 0

theorem chkCode_length (ck : Bool) (f : Frame) (lim : Word) (o : Nat) (extra : Nat := 0) :
    (chkCode ck f lim o extra).length = chkLen ck := by
  cases ck <;> rfl

/-! ## The C boundary (docs/BACKEND.md) -/

/-- The kind of a C argument: integer (in `g0`–`g5`, then on the stack) or pointer (in
`a0`–`a5` as a half-word address; Rattle passes byte addresses). -/
inductive CArg where
  | int
  | ptr
  deriving Repr, DecidableEq, BEq

/-- Where C argument `i` of `ks` is: `(true, k)` the `k`-th integer, `(false, k)` the `k`-th
pointer. -/
def cSlot (ks : List CArg) (i : Nat) : Bool × Nat :=
  let before := ks.take i
  match ks.getD i .int with
  | .int => (true, (before.filter (· == .int)).length)
  | .ptr => (false, (before.filter (· == .ptr)).length)

/-- The ops that put C argument `i` (as the Rattle value: pointers become byte addresses) into
`gD`, at stub entry. Loads from the C stack wait their three ops. -/
def cArgInto (ks : List CArg) (i : Nat) (d : G) : List Op :=
  match cSlot ks i with
  | (true, k) => if k < 6 then (if wr k = d then [] else [.mv d (wr k)])
      else [.ldSp d (2 * (k - 5)), .nop, .nop, .nop]
  | (false, k) => [.fromA d ⟨k % 20, Nat.mod_lt _ (by decide)⟩, .alui .sl d d 1#32]

/-- **C → Rattle**: the entry stub a C function calls (with `jsr`) to reach the Rattle function at
op index `target` whose parameters are the C arguments `ks` in order. Rattle parameters from the
7th on are stored above `sp` first (from `g6`), then parameters `5 … 0` are moved into `g5 … g0`
(downwards, so that no source is overwritten), then `sp` moves over the stack parameters, the
function is called with linkage `l`, and the stub returns to C. Pointers must be fewer than
seven. -/
def cEntrySig (l : Link) (at_ target : Nat) (ks : List CArg) : List Op :=
  let n := ks.length - 6
  let stack := (List.range n).flatMap fun j =>
    cArgInto ks (6 + j) 6 ++ [.stSpUp (2 * n - 2 * (j + 1)) 6]
  let regs := ((List.range (min ks.length 6)).reverse).flatMap fun i => cArgInto ks i (wr i)
  let pre := stack ++ regs ++ pushSp (2 * n)
  pre ++ callOps l (at_ + pre.length) target ++ popSp (2 * n) ++ [.rts, .nop, .nop]

/-- **Rattle → C**: a call of the C function `name` with the arguments `args` (kind and Rattle
word; pointer words are byte addresses), placed at `at`, its result (in `g0`) stored at `home`.
C integers from the 7th on are stored above `sp` first, then pointers are converted into
`a0`… (`sr`, then `mv a, g`), then the integers computed into `g0`…, `sp` moved, `jsr`. The C
function may change `g0`–`g7` and `a0`–`a11` (NXP ABI); Rattle code keeps nothing there across
a call (and a function that calls is not a leaf, so its link is in its frame). Without a result
(`result = false`, C `void`) nothing is stored. -/
def callC (name : String) (args : List (CArg × Expr)) (home : Expr) (result : Bool := true) :
    List Op :=
  let ints := (args.filter (·.1 == .int)).map (·.2)
  let ptrs := (args.filter (·.1 == .ptr)).map (·.2)
  let n := (ints.drop 6).length
  let ptrOps := (ptrs.zip (List.range ptrs.length)).flatMap fun (e, k) =>
    into e 0 ++ [.alui .sr (wr 0) (wr 0) 1#32, .toA ⟨k % 20, Nat.mod_lt _ (by decide)⟩ (wr 0)]
  passStack n (ints.drop 6) 0 ++ ptrOps ++ passArgs (ints.take 6) 0 ++ pushSp (2 * n) ++
    [.jsrExt name, .nop, .nop] ++ popSp (2 * n) ++
    (if result then into home 1 ++ selStore .bits32 (wr 1) (wr 0) (wr 2) (wr 3) (wr 4) ta else [])

end Vspa.Backend
