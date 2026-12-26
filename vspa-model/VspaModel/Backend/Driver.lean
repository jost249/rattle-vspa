/-
The whole-function driver (docs/BACKEND.md): a MIR program (`Backend/Mir.lean`) to VSPA ops,
and the ops to `.sx` text.

Every local lives in the frame, as in Rattle's baseline generator: local `i` is the word at byte
offset `4(i+2)` below the frame's top, so parameter `i < 6` is where `storeParams` puts it
(`paramDepth`); parameters from the 7th on are copied there from the caller's stack at entry
(`stackParam`). One more slot after the locals holds the result. Statements become the command
layer's code: `Assign` and `Store` are `cmdCode`, `Cond` is `testCode` and a jump, `Block`,
`Loop`, `Exit` are jumps as in `ctlCode` (a MIR loop is `loop (block …)`: an `Exit` to it goes
to the end of its body, where the jump back to the top is), `Return`
stores the result slot and jumps to the epilogue, a call of a Rattle function is `callCode`
(soft linkage by default), a call of a kernel or C function is `callC` (`callKernel`). A
function without calls is a leaf (its link stays in `g7`).

Jump targets are op indices; the length of a piece of code does not depend on where it is
placed, so each construct is laid out from the lengths of its parts.
-/
import VspaModel.Backend.Mir
import VspaModel.Backend.Emit
import VspaModel.Backend.Control

namespace Vspa.Backend.Mir

open Vspa.Backend

/-- Byte offset of local `i` below the frame's top (`paramDepth i`). -/
def slot (i : Nat) : Nat := 4 * (i + 2)

def Operand.expr : Operand → Expr
  | .loc i => .load .bits32 (.frame (slot i))
  | .const v => .number v

def Rvalue.expr : Rvalue → Expr
  | .use o => o.expr
  | .unary op o => .unary op o.expr
  | .binary op a b => .binary op a.expr b.expr
  | .load w p => .load w p.expr
  | .elem b i => .load .bits32 (.binary .add (.binary .shiftLeft i.expr (.number 2#32)) b.expr)
  | .elemH x b i =>
    let v := .load .bits16 (.binary .add (.binary .shiftLeft i.expr (.number 1#32)) b.expr)
    if x then .unary (.signExtendFrom .bits16) v else v
  -- the frame word of local `l` itself (a stack array's first element: `Mir.Rvalue.addrOf`)
  | .addrOf l => .frame (slot l)

def setLocal (l : Nat) (e : Expr) : Cmd := .store .bits32 (.frame (slot l)) e

mutual
def Stmt.calls : Stmt → Bool
  | .call .. => true
  | .cond _ a b => Stmt.callsL a || Stmt.callsL b
  | .block b => Stmt.callsL b
  | .loop b => Stmt.callsL b
  | _ => false
def Stmt.callsL : List Stmt → Bool
  | [] => false
  | s :: r => s.calls || Stmt.callsL r
end

mutual
def Stmt.aborts : Stmt → Bool
  | .abort => true
  | .cond _ a b => Stmt.abortsL a || Stmt.abortsL b
  | .block b => Stmt.abortsL b
  | .loop b => Stmt.abortsL b
  | _ => false
def Stmt.abortsL : List Stmt → Bool
  | [] => false
  | s :: r => s.aborts || Stmt.abortsL r
end

/-- The C routine a panic calls (without `_`). It may record the panic, and returns; the code
then leaves through the entry stub's panic exit. In the Lean machine a `jsrExt` traps, so a
panic is where the Lean run stops. -/
def panicSym : String := "rattle_panic"

def g8 : G := ⟨8, by decide⟩

/-- `sp` rounded up to a line (64 half-words) through `g6`: `g6 := (g8 + 63) >> 6 << 6`,
`sp := g6` (docs/BACKEND.md). -/
def alignSp : List Op :=
  [.alui .add 6 g8 63#32, .alui .sr 6 6 6#32, .alui .sl 6 6 6#32, .toSp 6, .nop]

/-- A line-aligned word: `alignSp`'s value is a multiple of 64 (so `sp` is even at the Rattle
entry, as the translation's `top % 4 = 0` needs). -/
theorem alignUp_mod (x : Word) : (((x + 63#32) >>> 6) <<< 6).toNat % 64 = 0 := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h : ∀ q : Nat, (q * 2 ^ 6) % 2 ^ 32 % 64 = 0 := by
    intro q; rw [Nat.mod_mod_of_dvd _ (by decide)]; simp [Nat.mul_mod_left]
  exact h _

/-- C argument `i` of `ks` into `gD` inside the entry stub, after its push: as `cArgInto`, but
an integer from C's stack (the 7th integer on, at the caller's `[sp − 2(k−5)]`) is addressed from
`g8`, the caller's `sp + 2`, since the stub has moved `sp`: `gD := g8 − 2(k−4)`, `mv a10, gD`,
`ld gD, [a10]` and its three ops. -/
def cArgIntoE (ks : List CArg) (i : Nat) (d : G) : List Op :=
  match cSlot ks i with
  | (true, k) => if k < 6 then (if wr k = d then [] else [.mv d (wr k)])
      else [.alui .sub d g8 (BitVec.ofNat 32 (2 * (k - 4))), .toA ta d, .ld d ta 0, .nop, .nop, .nop]
  | (false, k) => [.fromA d ⟨k % 20, Nat.mod_lt _ (by decide)⟩, .alui .sl d d 1#32]

/-- The entry stub's stack arguments: Rattle parameter `6 + j` (of `n = |ks| − 6`) is fetched
into `g6` and stored at `[sp + 2n − 2(j+1)]`, where the Rattle function, entered with `sp`
moved up by `2n`, finds it (`stackParam`; the same layout as `passStack`). -/
def entryStackArgs (ks : List CArg) : List Op :=
  let n := ks.length - 6
  (List.range n).flatMap fun j => cArgIntoE ks (6 + j) 6 ++ [.stSpUp (2 * n - 2 * (j + 1)) 6]

/-- A C entry stub (any number of arguments, at most six of them pointers). It saves the caller's `g8` above `sp`, keeps that
`sp` in `g8` (callee-saved in the NXP ABI, and no Rattle code writes `g8`–`g11`), rounds `sp` up
to a line (`alignSp`), checks that the program's static stack need `need` fits below the limit
(`g6 := sp + need; cmp g6, lim`: past it, to `ovf`, the panic; `compile` passes the entry
function's need plus the stack arguments' `2n`), stores the Rattle parameters from the 7th on
above `sp` (`entryStackArgs`), moves the first six into `g0`…`g5`, moves `sp` over the stack
arguments, calls `target`, then sets `sp` back from `g8` and returns. The panic exit, at `at + panicExit`, is the same exit: Rattle's soft calls push nothing
on the return stack, so it is balanced. The check adds `need` to `sp` rather than subtracting it
from the limit: `lim − need` wraps below zero when the need exceeds the limit's address, and
then no `sp` is above it (docs/BACKEND.md); `sp + need` cannot wrap, as `sp` is a DMEM
address and the need a frame's size. The check is proved (`entry_check`, Backend/EntryProofs.lean:
`Room lim sp need` or the panic, for any need), and so is the whole stub with the soft linkage
(`entry_ok`: the check, the argument moves, the call through `fn_soft_ok`, the return to C). -/
def cEntryPanic (l : Link) (at_ target : Nat) (ks : List CArg) (lim : Word := 0#32)
    (need : Nat := 0) (ovf : Nat := 0) : List Op :=
  let regs := ((List.range (min ks.length 6)).reverse).flatMap fun i => cArgInto ks i (wr i)
  let chk := [Op.alui .add 6 6 (BitVec.ofNat 32 need), .cmpLim 6 limitSym lim 0, .nop,
    .jmpc .hi ovf, .nop, .nop]
  let pre := [Op.addSp 2, .stSp 2 g8, .fromSp g8] ++ alignSp ++ chk ++ entryStackArgs ks ++ regs ++
    pushSp (2 * (ks.length - 6))
  let back := [Op.toSp g8, .nop, .ldSp g8 2, .nop, .nop, .nop, .subSp 2, .rts, .nop, .nop]
  pre ++ callOps l (at_ + pre.length) target ++ back ++ back

/-- Where the panic exit of `cEntryPanic` starts. -/
def panicExit (l : Link) (ks : List CArg) : Nat := (cEntryPanic l 0 0 ks).length - 10

/-- What the code of a statement needs to know: linkage, where each function starts, where
`Return` jumps and the result's slot. -/
structure Ctx where
  link : Link
  fnAt : String → Nat
  retAt : Nat
  retSlot : Nat
  /-- The C entry stub's panic exit (`cEntryPanic`). -/
  panicAt : Nat := 0

mutual
/-- Code of one statement placed at `at_`; `exits` are the targets of `Exit 0`, `Exit 1`, … -/
def Stmt.code (c : Ctx) (at_ : Nat) (exits : List Nat) : Stmt → List Op
  | .assign l rv => cmdCode (setLocal l rv.expr)
  | .store w p v => cmdCode (.store w p.expr v.expr)
  | .call l (.fn name) args =>
    callCode c.link at_ (c.fnAt name) (args.map Operand.expr) (.frame (slot l))
  | .call l (.foreign g) args =>
    callC g.sym (g.kinds.zip (args.map Operand.expr)) (.frame (slot l)) g.result
  | .cond o a b =>
    let thenAt := at_ + (into o.expr 0).length + 6
    let ca := Stmt.codeL c thenAt exits a
    let elseAt := thenAt + ca.length + 3
    let cb := Stmt.codeL c elseAt exits b
    testCode o.expr elseAt ++ ca ++ [.jmp (elseAt + cb.length), .nop, .nop] ++ cb
  | .block b =>
    let n := (Stmt.codeL c at_ (0 :: exits) b).length
    Stmt.codeL c at_ ((at_ + n) :: exits) b
  | .loop b =>
    -- as `ctlCode` of `loop (block b)`: `Exit 0` (continue) goes to the body's end, where the
    -- jump back is
    let n := (Stmt.codeL c at_ (0 :: exits) b).length
    Stmt.codeL c at_ ((at_ + n) :: exits) b ++ [.jmp at_, .nop, .nop]
  | .exit d => [.jmp (exits.getD d 0), .nop, .nop]
  | .ret o => cmdCode (setLocal c.retSlot o.expr) ++ [.jmp c.retAt, .nop, .nop]
  | .abort => [.jsrExt panicSym, .nop, .nop, .jmp c.panicAt, .nop, .nop]
def Stmt.codeL (c : Ctx) (at_ : Nat) (exits : List Nat) : List Stmt → List Op
  | [] => []
  | s :: r =>
    let cs := s.code c at_ exits
    cs ++ Stmt.codeL c (at_ + cs.length) exits r
end

/-! ## The translation into `Ctl` (call-free code)

A MIR loop is `loop (block b)` in `Ctl`, so `Exit` indices are remapped: `env` gives, for each
MIR `Exit n`, the `Ctl` exit depth; `rd` is the depth of the function's outer block, where
`Return` goes. -/

mutual
def Stmt.toCtl (ret : Nat) (env : List Nat) (rd : Nat) : Stmt → Option Ctl
  | .assign l rv => some (.cmd (setLocal l rv.expr))
  | .store w p v => some (.cmd (.store w p.expr v.expr))
  | .call .. => none
  | .cond o a b => do
    let ca ← Stmt.toCtlL ret env rd a
    let cb ← Stmt.toCtlL ret env rd b
    some (.branch o.expr ca cb)
  | .block b => do some (.block (← Stmt.toCtlL ret (0 :: env.map (· + 1)) (rd + 1) b))
  | .loop b => do some (.loop (.block (← Stmt.toCtlL ret (0 :: env.map (· + 2)) (rd + 2) b)))
  | .exit n => some (.exit (env.getD n 0))
  | .ret o => some (.seq (.cmd (setLocal ret o.expr)) (.exit rd))
  | .abort => none
def Stmt.toCtlL (ret : Nat) (env : List Nat) (rd : Nat) : List Stmt → Option Ctl
  | [] => some (.cmd .skip)
  | s :: r => do
    let cs ← s.toCtl ret env rd
    let cr ← Stmt.toCtlL ret env rd r
    some (.seq cs cr)
end

/-- A call-free function body as `Ctl`: the body in a block that `Return` leaves. -/
def Fn.toCtl (f : Fn) : Option Ctl := do some (.block (← Stmt.toCtlL f.locals [] 0 f.body))

/-- The function's frame: the locals, the result slot, the link's word. -/
def Fn.frame (f : Fn) : Frame :=
  { size := 2 * (f.locals + 3), params := min f.params 6, leaf := !Stmt.callsL f.body }

/-- The stack limit the Lean runs take for `_rattle_stack_limit` (a half-word address; docs/BACKEND.md): `spBase` (0x4000, the entry stub's `sp`) plus the room the test harness has above the
stub's `sp` on the ISS, 0x26C0 half-words (`tests/backend/check_limit.py` compares the two). -/
def stackLim : Word := 0x66C0#32

mutual
/-- A statement's calls: the Rattle callee (or `none` for a C function or kernel) and the
half-words its arguments take above `sp` (the 7th on, one word each). -/
def Stmt.callsOf : Stmt → List (Option String × Nat)
  | .call _ (.fn g) args => [(some g, 2 * (args.length - 6))]
  | .call _ (.foreign g) _ => [(none, 2 * ((g.kinds.filter (· == .int)).length - 6))]
  | .cond _ a b => Stmt.callsOfL a ++ Stmt.callsOfL b
  | .block b => Stmt.callsOfL b
  | .loop b => Stmt.callsOfL b
  | _ => []
def Stmt.callsOfL : List Stmt → List (Option String × Nat)
  | [] => []
  | s :: r => s.callsOf ++ Stmt.callsOfL r
end

/-- The most any call of `f` stores above `f`'s frame: its stack arguments (`Stmt.callsOf`). A
function that checks its frame checks this too (`stackCheck`'s `extra`). -/
def Fn.maxA (f : Fn) : Nat := ((Stmt.callsOfL f.body).map (·.2)).foldr max 0

theorem foldr_max_le_aux (l : List Nat) (a : Nat) (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with e | e
    · subst e; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

theorem Fn.le_maxA {f : Fn} {c : Option String} {a : Nat}
    (h : (c, a) ∈ Stmt.callsOfL f.body) : a ≤ f.maxA :=
  foldr_max_le_aux _ a (List.mem_map.mpr ⟨(c, a), h, rfl⟩)

/-- The function's code placed at `at_`: the stack check where `ck` (`chkCode`: `stackCheck`, to
`ovfAt` when the frame and its calls' stack arguments, `Fn.maxA`, would reach past `lim`), the
prologue, the body, the epilogue. -/
def Fn.code (l : Link) (fnAt : String → Nat) (f : Fn) (at_ : Nat) (panicAt : Nat := 0)
    (lim : Word := stackLim) (ovfAt : Nat := 0) (ck : Bool := true) : List Op :=
  let fr := f.frame
  let copies := (List.range (f.params - 6)).flatMap fun j =>
    cmdCode (setLocal (6 + j) (stackParam fr j))
  let pro := prologue l fr ++ copies
  let bodyAt := at_ + chkLen ck + pro.length
  let c0 : Ctx := { link := l, fnAt, retAt := 0, retSlot := f.locals, panicAt }
  let n := (Stmt.codeL c0 bodyAt [] f.body).length
  chkCode ck fr lim ovfAt f.maxA ++ pro ++ Stmt.codeL { c0 with retAt := bodyAt + n } bodyAt [] f.body ++
    epilogue l fr (Operand.loc f.locals).expr

/-- A compiled program: the ops, and where each function starts. -/
structure Compiled where
  ops : List Op
  fnAt : List (String × Nat)
  /-- `needOkB` of the program with its `checkedSet` and `needOf` numbers (`compile` panics if
  not; the test counts it). -/
  needOk : Bool := true

/-! ### The call graph and the static stack need (docs/BACKEND.md) -/


/-- The functions that calls from `n` reach (not `n` itself unless on a cycle). -/
def reachFrom (prog : Program) (n : String) : List String := Id.run do
  let succ := fun (n : String) => ((prog.find? (·.name == n)).map fun f =>
    (Stmt.callsOfL f.body).filterMap (·.1)).getD []
  let mut seen : List String := []
  let mut todo := succ n
  for _ in [0:prog.length * prog.length + 1] do
    match todo with
    | [] => break
    | g :: rest =>
      todo := rest
      if seen.contains g then continue
      seen := g :: seen
      todo := todo ++ succ g
  return seen

/-- The functions that check the stack at their entry: those on a cycle of the call graph
(recursion), and every function they reach. A static need cannot bound recursion; and a
function called from within it may run at any depth, so it checks its own frame too. All other
functions are covered by the program's static need (`stackNeed`), which the entry stub checks
once. -/
def checkedSet (prog : Program) : List String :=
  let rec_ := prog.filter (fun f => (reachFrom prog f.name).contains f.name) |>.map (·.name)
  prog.filter (fun f => rec_.contains f.name || rec_.any fun r => (reachFrom prog r).contains f.name)
    |>.map (·.name)

/-- The static stack need of a function, in half-words above the `sp` it is called with: its
frame, plus the most any call in it needs (its stack arguments and its callee's need). A
checked callee (`checkedSet`) adds nothing beyond its stack arguments: it and all it calls
check their own frames. A C function or kernel needs no Rattle stack (the proved kernels
are leaves that do not move `sp`). Fuel: the call depth, more than enough for an acyclic graph. -/
def needOf (prog : Program) (rec : List String) : Nat → String → Nat
  | 0, _ => 0
  | fuel + 1, n => match prog.find? (·.name == n) with
    | none => 0
    | some f => f.frame.size + ((Stmt.callsOfL f.body).map fun (c, a) => a + match c with
        | none => 0
        | some g => if rec.contains g then 0 else needOf prog rec fuel g).foldl max 0

/-! #### The need, as the proofs take it (docs/BACKEND.md)

`NeedAt chk need g`: the numbers `need` (half-words above the `sp` a function is entered with,
its stack arguments already pushed) cover `g`. A function that checks its own frame
(`chk`) calls only such functions; one that does not has its frame within its need, and so has
its frame plus what each call takes: the call's stack arguments `a`, and for a callee that
does not check, the callee's need. `needCheck` computes it and `needAt_of_check` proves it;
`compile` runs `needOkB` on every program, with the `needOf` numbers. (The AnTT side,
`Frames.antt` `NeedAt`/`need_check`, counts in bytes from the caller's `sp` before the stack
arguments and without `chk`; the shape is the same.) -/

/-- What a call takes above the caller's frame, besides that frame: the call's stack arguments
`a` and, for a Rattle callee that does not check, its need. -/
def calleeNeed (chk : String → Bool) (need : String → Nat) : Option String → Nat → Nat
  | none, a => a
  | some n, a => if chk n then a else a + need n

structure NeedAt (chk : String → Bool) (need : String → Nat) (g : Fn) : Prop where
  closed : chk g.name = true → ∀ n a, (some n, a) ∈ Stmt.callsOfL g.body → chk n = true
  frame : chk g.name = false → g.frame.size ≤ need g.name
  calls : chk g.name = false → ∀ c a, (c, a) ∈ Stmt.callsOfL g.body →
    g.frame.size + calleeNeed chk need c a ≤ need g.name

def needCheck (chk : String → Bool) (need : String → Nat) (g : Fn) : Bool :=
  if chk g.name then (Stmt.callsOfL g.body).all fun (c, _) => match c with
      | none => true
      | some n => chk n
  else decide (g.frame.size ≤ need g.name) && (Stmt.callsOfL g.body).all fun (c, a) =>
      decide (g.frame.size + calleeNeed chk need c a ≤ need g.name)

/-- `NeedAt` of every function of a program. -/
def needOkB (prog : Program) (chk : String → Bool) (need : String → Nat) : Bool :=
  prog.all (needCheck chk need)

theorem needAt_of_check {chk : String → Bool} {need : String → Nat} {g : Fn}
    (h : needCheck chk need g = true) : NeedAt chk need g := by
  unfold needCheck at h
  constructor
  · intro hc n a hm
    rw [hc] at h
    simp only [if_true, List.all_eq_true] at h
    exact h _ hm
  · intro hc
    rw [hc] at h
    simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  · intro hc c a hm
    rw [hc] at h
    simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at h
    exact h.2 _ hm

theorem needOk_of {prog : Program} {chk : String → Bool} {need : String → Nat}
    (h : needOkB prog chk need = true) : ∀ g ∈ prog, NeedAt chk need g := by
  intro g hg
  unfold needOkB at h
  rw [List.all_eq_true] at h
  exact needAt_of_check (h g hg)

/-- The static stack need of a program from its entry, in half-words above the `sp` that the C
entry stub starts with: the stub's push and the rounding to a line (together at most 64, for
the C caller's `sp` is even: it moves in words), the stack arguments the stub stores for the
entry function (`kinds` from the 7th on, two half-words each), and the entry function's need. -/
def stackNeed (prog : Program) (entry : String) (kinds : List CArg := []) : Nat :=
  64 + 2 * (kinds.length - 6) + needOf prog (checkedSet prog) (prog.length + 1) entry

/-- The largest amount a function's own check (`stackCheck`) subtracts from the limit: its frame
plus `Fn.maxA`, over the functions that check. The proofs take it to be at most the limit
(`Layout.fits`); the link asserts it (docs/BACKEND.md). -/
def checkSize (prog : Program) : Nat :=
  let ck := checkedSet prog
  (prog.filter (ck.contains ·.name)).foldr (fun f m => max m (f.frame.size + f.maxA)) 0

/-- Where a stack overflow goes: the panic, as `abort` does it, placed after the entry stub. -/
def ovfCode (panicAt : Nat) : List Op := [.jsrExt panicSym, .nop, .nop, .jmp panicAt, .nop, .nop]

/-- The program, after a C entry stub (at 0) that takes C arguments of kinds `kinds` and calls
`entry` (`cEntryPanic`: every function checks the stack, so every program may panic), and the
overflow panic (`ovfCode`). `lim` is the stack limit the Lean runs take. -/
def compile (l : Link) (prog : Program) (entry : String) (kinds : List CArg)
    (lim : Word := stackLim) : Compiled := Id.run do
  let rec_ := checkedSet prog
  let need := needOf prog rec_ (prog.length + 1)
  let needE := need entry
  let needOk := needOkB prog (rec_.contains ·) need
  if !needOk then
    panic! s!"stack need: the numbers do not cover the program of {entry} (needOkB)"
  if (kinds.filter (· == .ptr)).length > 6 then
    panic! s!"C entry {entry}: more than six pointer arguments (they all go in a0–a5)"
  let ovfAt := (cEntryPanic l 0 0 kinds).length
  let stub := fun (t : Nat) => cEntryPanic l 0 t kinds lim (needE + 2 * (kinds.length - 6)) ovfAt
  let panicAt := panicExit l kinds
  let stubLen := ovfAt + (ovfCode panicAt).length
  -- lengths do not depend on placement
  let ck := fun (f : Fn) => rec_.contains f.name
  let lens := prog.map fun f => (f.code l (fun _ => 0) 0 0 lim 0 (ck f)).length
  let mut at_ := stubLen
  let mut table : List (String × Nat) := []
  for (f, n) in prog.zip lens do
    table := table ++ [(f.name, at_)]
    at_ := at_ + n
  let fnAt := fun name => (table.lookup name).getD 0
  let mut ops := stub (fnAt entry) ++ ovfCode panicAt
  for f in prog do
    ops := ops ++ f.code l fnAt (fnAt f.name) panicAt lim ovfAt (ck f)
  return { ops, fnAt := table, needOk }

/-- `.sx` text of placed code: `_name` at op 0, a label at every jump target. A whole program
returns through its own `rts`. -/
def programText (name : String) (ops : List Op) : List String := Id.run do
  let targets := ops.filterMap fun
    | .jmp t => some t
    | .jmpc _ t => some t
    | .jsr t => some t
    | .mvLabel _ t => some t
    | .loopEnd t => some t
    | _ => none
  -- (the packer finds a loop's end by the label behind it, `PackOps.packLoops`)
  let targets := targets ++ ops.zipIdx.filterMap fun (op, i) => match op with | .loopEnd _ => some (i + 1) | _ => none
  let label := fun t => s!"L_{name}_{t}"
  let mut out := [s!"    .global _{name}", s!"    .type _{name}, @function", s!"_{name}:"]
  let mut i := 0
  for op in ops do
    if targets.contains i then out := out ++ [s!"{label i}:"]
    out := out ++ [s!"    {op.text label};"]
    i := i + 1
  return out ++ [""]

/-- The `.sx` file of a program whose C entry is `_name`. `tr`: a pass over its ops. -/
def sx (l : Link) (prog : Program) (entry : String) (kinds : List CArg) (name : String)
    (tr : List Op → List Op := id) : String :=
  "\n".intercalate (["// Generated by the VSPA backend driver (VspaModel/Backend/Driver.lean).",
    s!"// rattle stack need: {stackNeed prog entry kinds} half-words above the C caller's sp " ++
      "(docs/BACKEND.md)",
    "    .section .text", ""] ++ programText name (tr (compile l prog entry kinds).ops)) ++ "\n"

end Vspa.Backend.Mir
