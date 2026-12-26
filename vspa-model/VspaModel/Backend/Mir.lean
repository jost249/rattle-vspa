/-
The input of the whole-function driver (docs/BACKEND.md): a scalar subset of Rattle's MIR
(`rattle/compiler/mir/src/body.rt`), with a reference interpreter.

MIR is structured, not a control-flow graph. The subset keeps that shape: `Assign`, `Store`,
`Call`, `Cond`, `Block`, `Loop`, `Exit`, `Return`, over 32-bit locals and operands that are a
local or a constant. As in MIR, `Exit n` goes to the end of the `n`-th enclosing `Block` or back
to the top of the `n`-th enclosing `Loop` (innermost 0); a `Loop` only ends through an `Exit` to
an enclosing block or a `Return`. Addresses are Rattle byte addresses (docs/BACKEND.md).

A call goes to a function of the program or to a routine outside Rattle (`Foreign`): a proved
kernel (its meaning from its contract, `Backend/Kernel.lean`) or a C function. Locals start at 0
in the interpreter; the compiled code does not clear them, so a program must not read a local
before it writes it (Rattle's MIR never does).
-/
import VspaModel.Backend.KernelPre
import VspaModel.Backend.Copybits
import VspaModel.Backend.VecKernels

namespace Vspa.Backend.Mir

open Vspa.Backend

inductive Operand where
  | loc (i : Nat)
  | const (v : Word)
  deriving Repr, Inhabited

inductive Rvalue where
  | use (o : Operand)
  | unary (op : Unary) (o : Operand)
  | binary (op : Binary) (a b : Operand)
  | load (w : Width) (p : Operand)
  /-- Word `i` of the array at byte address `b`. `FromRattle` never makes it, only the passes for speed do (Table.lean): one op loads it. -/
  | elem (b i : Operand)
  /-- Half-word `i` of the array at `b`, with its sign (`x`) or with zeros above it. Only the passes for speed make it, like `elem`. -/
  | elemH (x : Bool) (b i : Operand)
  /-- The byte address of local `l`'s frame word. A local whose address is taken is read and
  written only through memory, never as `loc l` or by `assign l` (`FromRattle` keeps to that):
  the compiled code keeps every local in the frame, the interpreters keep locals apart from
  memory and give the frame words their own addresses (`frameAddr`). Arrays on the stack are
  runs of such locals, element `e` of `n` at local `k + n − 1 − e` (addresses grow as locals
  go down the frame). -/
  | addrOf (l : Nat)
  deriving Repr

/-- A routine outside Rattle, called with `jsr` and the NXP C ABI: its symbol (without `_`), the
kinds of its arguments, and what the interpreter takes as its meaning: the result, and the
half-words it writes, in order. `pre` is the precondition its contract has on the (byte)
arguments and the memory at the call, `reads` the half-words that `pre` and the meaning read (`SemReads`: nothing
else matters). A routine without a result (`result = false`, C `void`) leaves the call's destination
alone: the compiled code stores nothing, the interpreters keep the local. -/
structure Foreign where
  sym : String
  kinds : List CArg
  sem : List Word → (Nat → Half) → Word × List (Nat × Half)
  pre : List Word → (Nat → Half) → Prop := fun _ _ => True
  reads : List Word → Nat → Prop := fun _ _ => True
  result : Bool := true

/-- Precondition and meaning read only `reads`, the meaning where `pre` holds. -/
structure Foreign.SemReads (g : Foreign) : Prop where
  pre : ∀ args, ∀ m m' : Nat → Half, (∀ h, g.reads args h → m h = m' h) → g.pre args m → g.pre args m'
  sem : ∀ args, ∀ m m' : Nat → Half, g.pre args m → (∀ h, g.reads args h → m h = m' h) → g.sem args m = g.sem args m'

/-- The memory after writes, in order. -/
def applyWrites (m : Nat → Half) (ws : List (Nat × Half)) : Nat → Half :=
  ws.foldl (fun m (a, v) => updMem m a v) m

/-- The writes of `writeWord m h v`. -/
def wordWrites (h : Nat) (v : Word) : List (Nat × Half) :=
  [(h - h % 2, v.extractLsb' 0 16), (h - h % 2 + 1, v.extractLsb' 16 16)]

inductive Callee where
  | fn (name : String)
  | foreign (f : Foreign)

inductive Stmt where
  | assign (l : Nat) (rv : Rvalue)
  | store (w : Width) (p v : Operand)
  | call (l : Nat) (f : Callee) (args : List Operand)
  | cond (o : Operand) (a b : List Stmt)
  | block (b : List Stmt)
  | loop (b : List Stmt)
  | exit (n : Nat)
  | ret (o : Operand)
  /-- A fault (MIR's `abort`, or a failed check of a `strict` operator): the program panics, and
  no code of it runs after this. -/
  | abort

/-- A function: parameters are locals `0 … params−1`; `locals` counts all of them. Every path
through `body` ends in `ret`. -/
structure Fn where
  name : String
  params : Nat
  locals : Nat
  body : List Stmt

abbrev Program := List Fn

/-- The functions that statements call by name. -/
partial def Stmt.callees : Stmt → List String
  | .call _ (.fn g) _ => [g]
  | .cond _ a b => (a ++ b).flatMap Stmt.callees
  | .block b | .loop b => b.flatMap Stmt.callees
  | _ => []

/-- The functions of `prog` that `entry` reaches by calls (itself included), in `prog`'s order:
the rest is dead code, and a compiled program need not carry it. -/
def live (prog : Program) (entry : String) : Program := Id.run do
  let mut seen : List String := []
  let mut todo := [entry]
  for _ in [0:prog.length + 1] do
    match todo with
    | [] => break
    | g :: rest =>
      todo := rest
      seen := g :: seen
      if let some f := prog.find? (·.name == g) then
        -- each function gets on the list once, so the rounds suffice
        for c in f.body.flatMap Stmt.callees do
          if !seen.contains c && !todo.contains c && prog.any (·.name == c) then todo := todo ++ [c]
  return prog.filter fun f => seen.contains f.name

/-! ## The interpreter -/

def Operand.val (e : Nat → Word) : Operand → Word
  | .loc i => e i
  | .const v => v

/-- The interpreters' frames: a call's frame top (a byte address) and where its local `l`'s
word is, as in the compiled code (`Driver.slot`). Frames start at `stackTop0` and a callee's
lies above its caller's, so a caller's frame words stay apart from its callees'. Only the
memory of a program's own buffers is compared with the compiled code, never these addresses. -/
def stackTop0 : Nat := 0x40000000

def frameAddr (top l : Nat) : Word := BitVec.ofNat 32 (top - 4 * (l + 2))

/-- The frame top of a callee with `locals` locals and `k` arguments on the stack (the call's
arguments from the 7th on: `args.length - 6`), called from a frame whose top is `top`: as in
the compiled code, those lie between the caller's frame and the callee's, one word each
(`passStack`, docs/BACKEND.md). -/
def calleeTop (top locals k : Nat) : Nat := top + 4 * (locals + 3) + 4 * k

/-- The byte address of word `i` of the array at `b`. -/
def elemAddr (b i : Word) : Word := (i <<< 2) + b

/-- The byte address of half-word `i` of the array at `b`. -/
def halfAddr (b i : Word) : Word := (i <<< 1) + b

/-- A half-word that was loaded with zeros above it, with its sign if `x`. -/
def withSign (x : Bool) (v : Word) : Word := if x then applyUnary (.signExtendFrom .bits16) v else v

def Rvalue.eval (e : Nat → Word) (m : Nat → Half) (top : Nat) : Rvalue → Option Word
  | .addrOf l => some (frameAddr top l)
  | .use o => some (o.val e)
  | .unary op o => some (applyUnary op (o.val e))
  | .binary op a b =>
    let y := b.val e
    if canApplyB op y then some (apply op (a.val e) y) else none
  | .load w p => some (loadValue m w (p.val e))
  | .elem b i => some (loadValue m .bits32 (elemAddr (b.val e) (i.val e)))
  | .elemH x b i => some (withSign x (loadValue m .bits16 (halfAddr (b.val e) (i.val e))))

/-- How a statement list ends. -/
inductive Res where
  | done
  | exit (d : Nat)
  | ret (v : Word)
  | abort

def setL (e : Nat → Word) (l : Nat) (v : Word) : Nat → Word := fun i => if i = l then v else e i

/-- The locals after a call of `g` into local `l` with result `v`. -/
def Foreign.put (g : Foreign) (e : Nat → Word) (l : Nat) (v : Word) : Nat → Word :=
  if g.result then setL e l v else e

/-- Runs a statement list with locals `e` and memory `m`; `none` when the fuel runs out, a word
has no value, or a callee is missing. -/
def exec (prog : Program) : Nat → Nat → List Stmt → (Nat → Word) → (Nat → Half) →
    Option (Res × (Nat → Word) × (Nat → Half))
  | 0, _, _, _, _ => none
  | _ + 1, _, [], e, m => some (.done, e, m)
  | f + 1, top, s :: rest, e, m =>
    match s with
    | .assign l rv => match rv.eval e m top with
      | some v => exec prog f top rest (setL e l v) m
      | none => none
    | .store w p v => exec prog f top rest e (storeEffect m w (p.val e) (v.val e))
    | .call l (.fn name) args => match prog.find? (·.name == name) with
      | none => none
      | some fn =>
        let e0 : Nat → Word := fun i => if h : i < args.length then args[i].val e else 0#32
        match exec prog f (calleeTop top fn.locals (args.length - 6)) fn.body e0 m with
        | some (.ret v, _, m') => exec prog f top rest (setL e l v) m'
        | some (.abort, _, m') => some (.abort, e, m')
        | _ => none
    | .call l (.foreign g) args =>
      let (v, ws) := g.sem (args.map (·.val e)) m
      exec prog f top rest (g.put e l v) (applyWrites m ws)
    | .cond o a b => match exec prog f top (if o.val e ≠ 0#32 then a else b) e m with
      | some (.done, e', m') => exec prog f top rest e' m'
      | r => r
    | .block b => match exec prog f top b e m with
      | some (.done, e', m') | some (.exit 0, e', m') => exec prog f top rest e' m'
      | some (.exit (d + 1), e', m') => some (.exit d, e', m')
      | r => r
    | .loop b => match exec prog f top b e m with
      | some (.done, e', m') | some (.exit 0, e', m') => exec prog f top (.loop b :: rest) e' m'
      | some (.exit (d + 1), e', m') => some (.exit d, e', m')
      | r => r
    | .exit d => some (.exit d, e, m)
    | .ret o => some (.ret (o.val e), e, m)
    | .abort => some (.abort, e, m)

/-- Calls `name` with `args`: its result and the memory after it. -/
def run (prog : Program) (fuel : Nat) (name : String) (args : List Word) (m : Nat → Half) :
    Option (Word × (Nat → Half)) :=
  match exec prog fuel stackTop0 [.call 0 (.fn name) (args.map .const)] (fun _ => 0#32) m with
  | some (.done, e, m') => some (e 0, m')
  | _ => none

/-- Whether calling `name` with `args` panics (`none` when the run has no result). -/
def panics (prog : Program) (fuel : Nat) (name : String) (args : List Word) (m : Nat → Half) :
    Option Bool :=
  match exec prog fuel stackTop0 [.call 0 (.fn name) (args.map .const)] (fun _ => 0#32) m with
  | some (.done, _, _) => some false
  | some (.abort, _, _) => some true
  | _ => none

/-! ## The same interpreter, fast

`exec` keeps locals and memory as chains of closures, so a read costs as many steps as there
were writes: too slow for runs over thousands of words (the bit reversal, Test.lean's big cases).
`execF` is `exec` step for step, with locals in an array and the memory as the starting memory
under a hash map of the half-words written. A store's writes are read off `storeEffect` itself
at the half-words it can change. The ISS test checks `runF`/`panicsF` against `run`/`panics` on
every driver case. -/

/-- Memory: the starting memory, under the half-words written since. -/
structure FMem where
  base : Nat → Half
  over : Std.HashMap Nat Half

def FMem.get (m : FMem) (h : Nat) : Half := (m.over.get? h).getD (m.base h)
def FMem.view (m : FMem) : Nat → Half := m.get
def FMem.write (m : FMem) (ws : List (Nat × Half)) : FMem :=
  { m with over := ws.foldl (fun o (a, v) => o.insert a v) m.over }

/-- The half-words `storeEffect m w p x` can change, with their new values. -/
def storeWrites (m : Nat → Half) (w : Width) (p x : Word) : List (Nat × Half) :=
  let h := p.toNat / 2
  let hs := match w with
    | .bits32 => [h - h % 2, h - h % 2 + 1]
    | _ => [h]
  let m' := storeEffect m w p x
  hs.map fun a => (a, m' a)

/-- Locals: unset ones are 0, as `fun _ => 0#32`. -/
abbrev FLoc := Array Word

def FLoc.get (e : FLoc) (i : Nat) : Word := e.getD i 0#32
def FLoc.set (e : FLoc) (i : Nat) (v : Word) : FLoc :=
  let e : Array Word := if i < e.size then e else e ++ Array.replicate (i + 1 - e.size) 0#32
  e.set! i v

def Operand.valF (e : FLoc) : Operand → Word
  | .loc i => e.get i
  | .const v => v

def Rvalue.evalF (e : FLoc) (m : FMem) (top : Nat) : Rvalue → Option Word
  | .addrOf l => some (frameAddr top l)
  | .use o => some (o.valF e)
  | .unary op o => some (applyUnary op (o.valF e))
  | .binary op a b =>
    let y := b.valF e
    if canApplyB op y then some (apply op (a.valF e) y) else none
  | .load w p => some (loadValue m.view w (p.valF e))
  | .elem b i => some (loadValue m.view .bits32 (elemAddr (b.valF e) (i.valF e)))
  | .elemH x b i => some (withSign x (loadValue m.view .bits16 (halfAddr (b.valF e) (i.valF e))))

def execF (prog : Program) : Nat → Nat → List Stmt → FLoc → FMem → Option (Res × FLoc × FMem)
  | 0, _, _, _, _ => none
  | _ + 1, _, [], e, m => some (.done, e, m)
  | f + 1, top, s :: rest, e, m =>
    match s with
    | .assign l rv => match rv.evalF e m top with
      | some v => execF prog f top rest (e.set l v) m
      | none => none
    | .store w p v => execF prog f top rest e (m.write (storeWrites m.view w (p.valF e) (v.valF e)))
    | .call l (.fn name) args => match prog.find? (·.name == name) with
      | none => none
      | some fn =>
        let e0 : FLoc := (args.map (·.valF e)).toArray
        match execF prog f (calleeTop top fn.locals (args.length - 6)) fn.body e0 m with
        | some (.ret v, _, m') => execF prog f top rest (e.set l v) m'
        | some (.abort, _, m') => some (.abort, e, m')
        | _ => none
    | .call l (.foreign g) args =>
      let (v, ws) := g.sem (args.map (·.valF e)) m.view
      execF prog f top rest (if g.result then e.set l v else e) (m.write ws)
    | .cond o a b => match execF prog f top (if o.valF e ≠ 0#32 then a else b) e m with
      | some (.done, e', m') => execF prog f top rest e' m'
      | r => r
    | .block b => match execF prog f top b e m with
      | some (.done, e', m') | some (.exit 0, e', m') => execF prog f top rest e' m'
      | some (.exit (d + 1), e', m') => some (.exit d, e', m')
      | r => r
    | .loop b => match execF prog f top b e m with
      | some (.done, e', m') | some (.exit 0, e', m') => execF prog f top (.loop b :: rest) e' m'
      | some (.exit (d + 1), e', m') => some (.exit d, e', m')
      | r => r
    | .exit d => some (.exit d, e, m)
    | .ret o => some (.ret (o.valF e), e, m)
    | .abort => some (.abort, e, m)

/-- `run`, fast. -/
def runF (prog : Program) (fuel : Nat) (name : String) (args : List Word) (m : Nat → Half) :
    Option (Word × (Nat → Half)) :=
  match execF prog fuel stackTop0 [.call 0 (.fn name) (args.map .const)] #[] ⟨m, {}⟩ with
  | some (.done, e, m') => some (e.get 0, m'.view)
  | _ => none

/-- `panics`, fast. -/
def panicsF (prog : Program) (fuel : Nat) (name : String) (args : List Word) (m : Nat → Half) :
    Option Bool :=
  match execF prog fuel stackTop0 [.call 0 (.fn name) (args.map .const)] #[] ⟨m, {}⟩ with
  | some (.done, _, _) => some false
  | some (.abort, _, _) => some true
  | _ => none

/-! ## Kernels as callees -/

/-- `pf_sum_lo2_sx(line)` (a byte address): the meaning `callSumLo2_ok` proves for the call. -/
def sumLo2 : Foreign where
  sym := kernelSym Vspa.Proofs.sumLo2Kernel
  kinds := [.ptr]
  pre := fun a _ => sumLo2PreB a
  reads := sumLo2Reads
  sem args m :=
    (Vspa.Proofs.sumLo2Spec (fun i => readWord m ((args.headD 0#32).toNat / 2 + 2 * i)), [])

/-- `pf_bitrev_sx(dst, src)` (byte addresses): `dst[rev10 g] = src[g]` for `g < 1024`, the
mapping `bitrevKernel`'s contract proves where its precondition holds (`dst` aligned to 2048
half-words, the buffers disjoint). For the interpreter, `Mir.run`; the ISS runs the real code. -/
def bitrev : Foreign where
  sym := kernelSym Vspa.Proofs.bitrevKernel
  kinds := [.ptr, .ptr]
  pre := fun a _ => bitrevPreB a
  reads := bitrevReads
  result := false
  sem args m :=
    let d := (args.headD 0#32).toNat / 2
    let x := (args.getD 1 0#32).toNat / 2
    (0#32, (List.range 1024).flatMap
      fun g => wordWrites (d + 2 * Vspa.Proofs.rev10 g) (readWord m (x + 2 * g)))

/-- `pf_copy_sx(y, x, n)` (byte addresses, `n` lines of 32 words): `y[g] = copyWord x[g]` for
`g < 32 n`, the mapping `copyKernel`'s contract proves where its precondition holds. -/
def copy : Foreign where
  sym := kernelSym Vspa.Proofs.copyKernel
  kinds := [.ptr, .ptr, .int]
  pre := fun a _ => copyPreB a
  reads := copyReads
  result := false
  sem args m :=
    let y := (args.headD 0#32).toNat / 2
    let x := (args.getD 1 0#32).toNat / 2
    let n := (args.getD 2 0#32).toNat
    (0#32, (List.range (32 * n)).flatMap
      fun g => wordWrites (y + 2 * g) (Vspa.Proofs.copyWord (readWord m (x + 2 * g))))

/-- `pf_copybits_sx(y, x, n)` (byte addresses, `n` lines of 32 words): `y[g] = x[g]` for `g < 32 n`. -/
def copybits : Foreign where
  sym := kernelSym Vspa.Proofs.copybitsKernel
  kinds := [.ptr, .ptr, .int]
  pre := fun a _ => copybitsPreB a
  reads := copyReads
  result := false
  sem args m :=
    let y := (args.headD 0#32).toNat / 2
    let x := (args.getD 1 0#32).toNat / 2
    let n := (args.getD 2 0#32).toNat
    (0#32, (List.range (32 * n)).flatMap fun g => wordWrites (y + 2 * g) (readWord m (x + 2 * g)))

/-- `pf_add_sx(y, x, b, n)` (byte addresses, `n` lines of 32 words): `y[g] = addWord x[g] b[g]` for `g < 32 n`, the
mapping `addKernel`'s contract proves where its precondition holds. -/
def vecAdd : Foreign where
  sym := kernelSym Vspa.Proofs.addKernel
  kinds := [.ptr, .ptr, .ptr, .int]
  pre := fun a _ => vecAddPreB a
  reads := twoReads
  result := false
  sem args m :=
    let y := (args.headD 0#32).toNat / 2
    let x := (args.getD 1 0#32).toNat / 2
    let b := (args.getD 2 0#32).toNat / 2
    let n := (args.getD 3 0#32).toNat
    (0#32, (List.range (32 * n)).flatMap fun g => wordWrites (y + 2 * g)
      (Vspa.Proofs.addWord (readWord m (x + 2 * g)) (readWord m (b + 2 * g))))

/-- `pf_mul_sx(y, x, b, n)` (byte addresses, `n` lines of 32 words): `y[g] = mulWord x[g] b[g]` for `g < 32 n`, the
mapping `mulKernel`'s contract proves where its precondition holds. -/
def vecMul : Foreign where
  sym := kernelSym Vspa.Proofs.mulKernel
  kinds := [.ptr, .ptr, .ptr, .int]
  pre := fun a _ => vecMulPreB a
  reads := twoReads
  result := false
  sem args m :=
    let y := (args.headD 0#32).toNat / 2
    let x := (args.getD 1 0#32).toNat / 2
    let b := (args.getD 2 0#32).toNat / 2
    let n := (args.getD 3 0#32).toNat
    (0#32, (List.range (32 * n)).flatMap fun g => wordWrites (y + 2 * g)
      (Vspa.Proofs.mulWord (readWord m (x + 2 * g)) (readWord m (b + 2 * g))))

end Vspa.Backend.Mir
