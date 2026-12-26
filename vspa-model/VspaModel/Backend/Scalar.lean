/-
The scalar VCPU at the level instruction selection needs: `g0`–`g11`, `a0`–`a19`, the compare
flags, half-word DMEM, branches with delay slots, and the exposed latencies. One step is one
*operation* (micro-op), not one bundle: the backend's code is unscheduled (one op per bundle);
packing it into bundles is layer T2.

Every rule below was measured on the ccssim2 ISS with `tests/backend` (cases generated from this
file's operations, assembled by `vspa-as`, linked with NXP's startup), 2026-12-20:

* `sl`/`sr`/`sr.s` by a register take the amount modulo 32 (amounts 32, 33, 64, 2^31+31 …).
* `cmp x, y` sets the flags; the conditions are those of `x − y` (`Cond.holds`). An op that reads
  them (`mv.<c>`, `jmp.<c>`) sees the flags of a `cmp` only from the **second** op after it; the
  op right after still sees the old flags. `add`, `sub`, `and`, `xor`, `mv` leave the flags alone.
* `ld`/`ldh`/`ldh.s` and `mpy` results are seen from the 4th op after the op (the three ops in
  between read the old value); `div`/`mod` from the 7th. `mv aX, gY` is seen by the next op.
* `mpy` gives the low 32 bits of the product; `div`/`mod` are unsigned (`x / 0` gives all ones,
  with an ISS warning — excluded by `CanApply`).
* `div.s`/`mod.s` (2026-12-21, `formCases`): signed, rounding toward zero (`BitVec.sdiv`/`srem`,
  `0x80000000 / −1 = 0x80000000`, remainder 0); `x / 0` gives all ones for `x ≥ 0` and 1 for
  `x < 0`, `x mod 0 = x` (ISS warning); latency as `div`/`mod`. `ldh.s` sign-extends, latency as
  `ldh`. `cmp gX, v` / `mv.<c> gD, v` / `or gD, v` behave as their register forms.
  `ldh`/`ldh.s`/`sth`/`st aS` at `[sp-k]` as at `[aB+off]`. `mv aD, aS` and `mv aD, sym` are
  seen by the next op (as a value and as an address); a data symbol's value is its half-word
  address. Post-modify `ld`/`ldh gD, [aB]+k` and `st`/`sth [aB]+k, gS` access `aB`, and the
  next op sees `aB + k`.
* DMEM counts half-words; word `k` of a 32-bit access is half-words `2k` (low) and `2k+1` (high).
  `ld`/`st` at an odd half-word address use the even address below it. `sth` stores the low half
  of the register. A load right after a store to the same place reads the new value.
* `jmp`/`jmp.<c>` execute the next two ops (delay slots) whether taken or not.
* `sp` counts half-words. `add sp, +n` / `sub sp, +n` / `mv sp, gS` are seen by the next op
  (`mv gD, sp`, `[sp-k]`). `st [sp+k], gS` writes half-words `sp + k` (low) and `sp + k + 1`
  (2026-12-21). `ld`/`ldh gD, [sp-k]` read half-word `sp − k` (word: rounded down to
  even, as through an address register) with the same latency 3; `st`/`sth [sp-k], gS` write it.
* `jsr L` executes its two delay ops, then continues at `L`; `rts` executes its two delay ops,
  then continues at the op after the `jsr`'s delay ops. Neither touches `sp` or memory: return
  addresses go to a hardware return stack of 16 entries; the 17th nested `jsr` stops the ISS
  ("TOO MANY NESTED JSRS"), modelled as `trap`.

* `mv gD, L` puts a code address in `gD`; `jmp gR` executes its two delay ops and continues at
  that address (2026-12-21). The model counts code addresses in ops; the ISS's unit (PC in
  32-bit words) only the assembler sees.
* `jmp gR` reads `gR` one op earlier than other readers (ISS, 2026-12-21): after `mv gR, …` it
  needs one op in between, after `ld gR, …` four (other readers: none and three). With fewer it
  jumps to the old value. The model's `jmpR` reads `gR` like any other op; the backend keeps
  the wider distance (`Commands.exitTail`), and the ISS test (`cmd_chain_*`) checks it.

Not modelled: bundles; `jsr`/`rts` in the delay ops of another jump; address-register loads;
the extra op of `jmp gR` above.
-/
import VspaModel.Target
import VspaModel.Basic

namespace Vspa.Backend

/-- A general register `g0`–`g11`. -/
abbrev G := Fin 12
/-- An address register `a0`–`a19`. -/
abbrev A := Fin 20

/-- Conditions on the flags of the last `cmp x, y`; `vs` and `vc`: the signed difference does not fit, or does. The assembler has a
second spelling `cc` of `hs`; `al` (always) and `nv` (never) have no constructor. -/
inductive Cond where
  | eq | ne | lt | le | gt | ge | lo | ls | hi | hs | cs | mi | pl | vs | vc
  deriving Repr, BEq, DecidableEq, Inhabited

def Cond.name : Cond → String
  | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge"
  | .lo => "lo" | .ls => "ls" | .hi => "hi" | .hs => "hs" | .cs => "cs" | .mi => "mi" | .pl => "pl" | .vs => "vs" | .vc => "vc"

def Cond.all : List Cond := [.eq, .ne, .lt, .le, .gt, .ge, .lo, .ls, .hi, .hs, .cs, .mi, .pl, .vs, .vc]

/-- Whether condition `c` holds after `cmp x, y` (ISS 2026-12-20: the `mv.<c>` forms on 64 edge
and random pairs each; `ls` only has a `jmp.ls` form and is measured through it). -/
def Cond.holds : Cond → Word → Word → Bool
  | .eq, x, y => x == y
  | .ne, x, y => x != y
  | .lt, x, y => x.slt y
  | .le, x, y => x.sle y
  | .gt, x, y => y.slt x
  | .ge, x, y => y.sle x
  | .lo, x, y => x.ult y
  | .ls, x, y => x.ule y
  | .hi, x, y => y.ult x
  | .hs, x, y => y.ule x
  | .cs, x, y => x.ult y
  | .mi, x, y => (x - y).msb
  | .pl, x, y => !(x - y).msb
  | .vs, x, y => (x.msb != y.msb) && ((x - y).msb != x.msb)
  | .vc, x, y => !((x.msb != y.msb) && ((x - y).msb != x.msb))

/-- What the flags hold besides the left operand of the last `cmp x, y`: its right operand, and the word a `btst` behind it has left. -/
structure FlagY where
  y : Word
  bit : Option Word := none
deriving DecidableEq, Repr, Inhabited

instance : Coe Word FlagY := ⟨fun y => ⟨y, none⟩⟩

/-- Whether the condition holds for the flags: after a `cmp` that of its operands; after a `btst` Z and N are those of the word with the one bit, C and V still those
of the last `cmp`. -/
def Cond.on (c : Cond) (x : Word) (f : FlagY) : Bool :=
  match f.bit with
  | none => c.holds x f.y
  | some w =>
    let z := w == 0
    let n := w.msb
    let v := (x.msb != f.y.msb) && ((x - f.y).msb != x.msb)
    match c with
    | .eq => z
    | .ne => !z
    | .lt => n != v
    | .ge => n == v
    | .le => z || n != v
    | .gt => !z && n == v
    | .lo | .cs => x.ult f.y
    | .hs => !x.ult f.y
    | .ls => x.ult f.y || z
    | .hi => !(x.ult f.y || z)
    | .mi => n
    | .pl => !n
    | .vs => v
    | .vc => !v

@[simp] theorem Cond.on_cmp (c : Cond) (x y : Word) : c.on x (y : FlagY) = c.holds x y := rfl

/-- Three-register ALU operations (`op gD, gX, gY`) and their latency: the number of following ops
that still read the old value of `gD`. -/
inductive Alu where
  | add | sub | and | or | xor | sl | sr | srs | mpy | div | mod | divs | mods
  deriving Repr, BEq, DecidableEq, Inhabited

def Alu.mnemonic : Alu → String
  | .add => "add" | .sub => "sub" | .and => "and" | .or => "or" | .xor => "xor"
  | .sl => "sl" | .sr => "sr" | .srs => "sr.s" | .mpy => "mpy" | .div => "div" | .mod => "mod"
  | .divs => "div.s" | .mods => "mod.s"

/-- The ALU ops that also come with a condition, `xor.ne`, as far as they are measured with a result for the next op. -/
inductive COp where
  | add | sub | and | or | xor
  deriving Repr, BEq, DecidableEq, Inhabited

def COp.alu : COp → Alu
  | .add => .add | .sub => .sub | .and => .and | .or => .or | .xor => .xor

def Alu.latency : Alu → Nat
  | .mpy => 3 | .div => 6 | .mod => 6 | .divs => 6 | .mods => 6 | _ => 0

def Alu.eval : Alu → Word → Word → Word
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y
  | .sl, x, y => x <<< (y.toNat % 32)
  | .sr, x, y => x >>> (y.toNat % 32)
  | .srs, x, y => x.sshiftRight (y.toNat % 32)
  | .mpy, x, y => x * y
  | .div, x, y => if y = 0 then BitVec.allOnes 32 else x / y
  | .mod, x, y => x % y
  | .divs, x, y => if y = 0 then (if x.msb then 1 else BitVec.allOnes 32) else x.sdiv y
  | .mods, x, y => x.srem y

/-- One operation. Each has exactly one spelling (`Op.text`), and every spelling the selector
emits is checked against the target description (`Backend.Test`). -/
inductive Op where
  | nop
  | mv (d s : G)
  | mvi (d : G) (v : Word)
  | alu (o : Alu) (d x y : G)
  /-- `op gD, gX, v` with an immediate (only the forms the description has: add sub and xor sl
  sr sr.s mpy). -/
  | alui (o : Alu) (d x : G) (v : Word)
  | not (d s : G)
  | cmp (x y : G)
  | mvc (c : Cond) (d s : G)
  /-- `mv aD, gS` -/
  | toA (d : A) (s : G)
  /-- `mv gD, aS` -/
  | fromA (d : G) (s : A)
  /-- `ld gD, [aB+off]`, 32 bits at a half-word offset. -/
  | ld (d : G) (b : A) (off : Nat)
  /-- `ldh gD, [aB+off]`, zero-extended half-word. -/
  | ldh (d : G) (b : A) (off : Nat)
  | st (b : A) (off : Nat) (s : G)
  | sth (b : A) (off : Nat) (s : G)
  /-- `jmp L` to op index `t`. -/
  | jmp (t : Nat)
  | jmpc (c : Cond) (t : Nat)
  /-- `add sp, +n` -/
  | addSp (n : Nat)
  /-- `sub sp, +n` -/
  | subSp (n : Nat)
  /-- `mv gD, sp` -/
  | fromSp (d : G)
  /-- `ld gD, [sp-k]` -/
  | ldSp (d : G) (k : Nat)
  /-- `st [sp-k], gS` -/
  | stSp (k : Nat) (s : G)
  /-- `st [sp+k], gS`: above the stack top (outgoing stack arguments, docs/BACKEND.md). -/
  | stSpUp (k : Nat) (s : G)
  /-- `jsr L` to op index `t`. -/
  | jsr (t : Nat)
  | rts
  /-- `mv gD, L`: the code address of op index `t` (the soft link, docs/BACKEND.md). -/
  | mvLabel (d : G) (t : Nat)
  /-- `jmp gR`: to the op index held in `gR`, with two delay ops. -/
  | jmpR (r : G)
  /-- `cmp gX, sym-off`: against a link-time symbol (its value in half-words, as the linker puts
  a data address into an immediate) whose value the model takes to be `val`. -/
  | cmpLim (x : G) (sym : String) (val : Word) (off : Nat)
  /-- `mv sp, gS` -/
  | toSp (r : G)
  /-- `jsr _name`: a routine outside the program (C, or a hand-written kernel). Not modelled: the
  run stops (`trap`); its effect comes from the callee's contract (docs/BACKEND.md). -/
  | jsrExt (name : String)
  /-- `cmp gX, v` -/
  | cmpi (x : G) (v : Word)
  /-- `mv.<c> gD, v` -/
  | mvci (c : Cond) (d : G) (v : Word)
  /-- `op.<c> gD, gX, gY` -/
  | aluc (c : Cond) (o : COp) (d x y : G)
  /-- `op.<c> gD, gX, v` -/
  | aluci (c : Cond) (o : COp) (d x : G) (v : Word)
  /-- `btst gX, n`: Z and N of `x & (1 << n)`, visible as those of a `cmp`; C and V stay those of the last `cmp`, also of one directly before. -/
  | btst (x : G) (n : Nat)
  /-- `op gD, v`: the tied two-operand form, `gD := gD op v` (the description has it for `or`). -/
  | aluT (o : Alu) (d : G) (v : Word)
  /-- `ldh.s gD, [aB+off]`, sign-extended half-word. -/
  | ldhs (d : G) (b : A) (off : Nat)
  /-- `ldh gD, [sp-k]` -/
  | ldhSp (d : G) (k : Nat)
  /-- `ldh.s gD, [sp-k]` -/
  | ldhsSp (d : G) (k : Nat)
  /-- `sth [sp-k], gS` -/
  | sthSp (k : Nat) (s : G)
  /-- `st [sp-k], aS` (all 32 bits) -/
  | stSpA (k : Nat) (s : A)
  /-- `mv aD, aS` -/
  | mvA (d s : A)
  /-- `mv gD, sym`: a link-time data address (half-words, spelled as given: `_name` or a
  private `L…` label) whose value the model takes to be `val` (as `cmpLim`). -/
  | mvSym (d : G) (sym : String) (val : Word)
  /-- `mv aD, sym` -/
  | mvSymA (d : A) (sym : String) (val : Word)
  /-- `ld gD, [aB]+k`: load at `aB`, then `aB += k` (post-modify). -/
  | ldPost (d : G) (b : A) (k : Nat)
  /-- `ldh gD, [aB]+k` -/
  | ldhPost (d : G) (b : A) (k : Nat)
  /-- `ldhS.s gD, [aB]+k`: `ldh.s` with a step. The assembler has it in slot S only, and wants the letter. -/
  | ldhsPost (d : G) (b : A) (k : Nat)
  /-- `st [aB]+k, gS`: store at `aB`, then `aB += k`. -/
  | stPost (b : A) (k : Nat) (s : G)
  /-- `sth [aB]+k, gS` -/
  | sthPost (b : A) (k : Nat) (s : G)
  /-- `ld gD, [aB+gI]`: `gI` counts half-words. -/
  | ldx (d : G) (b : A) (i : G)
  /-- `ld.x2 gD, [aB+gI]`: `gI` counts words. -/
  | ldx2 (d : G) (b : A) (i : G)
  /-- `ldh gD, [aB+gI]` -/
  | ldhx (d : G) (b : A) (i : G)
  /-- `ldh.s gD, [aB+gI]` -/
  | ldhsx (d : G) (b : A) (i : G)
  /-- `sth [aB+gI], gS` (`st` has no such form) -/
  | sthx (b : A) (i : G) (s : G)
  /-- `st.x2 [aB+gI], gS`: the word at twice the index. ISS 2026-12-24 (`tests/machine/addr/forms.py`). -/
  | stx2 (b : A) (i : G) (s : G)
  /-- `set.loop gS`: the next counted hardware loop runs `gS` times (1 to 65536, or the run stops). -/
  | setLoop (r : G)
  /-- `loop_end` of the counted loop that starts at op index `t`: back to it unless this was the last pass.
  No delay ops. -/
  | loopEnd (t : Nat)
  deriving Repr, BEq, Inhabited

structure St where
  g : G → Word
  a : A → Word
  /-- Half-word DMEM. -/
  mem : Nat → Half
  /-- The operands of the last `cmp` whose flags are visible. -/
  flags : Word × FlagY := (0, (0 : Word))
  /-- A `cmp` whose flags are not visible yet, with the number of ops that still see the old ones. -/
  flagsP : Option (Word × FlagY × Nat) := none
  /-- Register writes in flight: register, value, ops that still read the old value. -/
  pending : List (G × Word × Nat) := []
  pc : Nat := 0
  /-- A taken jump: how many ops, the current one included, still run before control goes to the
  target (3 at the jump: itself and its two delay ops), and the target. -/
  jump : Option (Nat × Nat) := none
  /-- The stack pointer, in half-words. -/
  sp : Word := 0
  /-- The hardware return stack, top first. -/
  rs : List Nat := []
  /-- The ISS stopped (return-stack overflow). -/
  trap : Bool := false
  /-- The passes left of the counted hardware loop, this one included; 0 outside one. -/
  lc : Nat := 0

def upd {n : Nat} (f : Fin n → Word) (i : Fin n) (v : Word) : Fin n → Word :=
  fun j => if j = i then v else f j

def updMem (m : Nat → Half) (i : Nat) (v : Half) : Nat → Half :=
  fun j => if j = i then v else m j

/-- The 32-bit word at half-word address `h` (rounded down to even). -/
def readWord (m : Nat → Half) (h : Nat) : Word :=
  let e := h - h % 2
  (m (e + 1)) ++ (m e)

def writeWord (m : Nat → Half) (h : Nat) (v : Word) : Nat → Half :=
  let e := h - h % 2
  updMem (updMem m e (v.extractLsb' 0 16)) (e + 1) (v.extractLsb' 16 16)

/-- **What a step by `k` leaves in an address register: the low `Target.addrBits` bits of the sum**, the others 0. That is what one board does. The ISS keeps
a bit more, which shows where the sum is below 0 or from 2^19 on (`tests/machine/addr/forms.py`, docs/MACHINE.md). -/
def stepA (a : Word) (k : Nat) : Word := BitVec.ofNat 32 ((a + BitVec.ofNat 32 k).toNat % 2 ^ Target.addrBits)

example : stepA 0x7FFFE#32 2 = 0#32 := by decide
example : stepA 0x80810#32 2 = 0x812#32 := by decide

/-- What a write leaves in `sp`: the low `Target.addrBits` bits, the others 0. -/
def cutSp (v : Word) : Word := BitVec.ofNat 32 (v.toNat % 2 ^ Target.addrBits)

/-- In its range `sp` loses nothing. -/
theorem cutSp_of {v : Word} (h : v.toNat < 2 ^ 19) : cutSp v = v := by
  have h' : v.toNat < 2 ^ Target.addrBits := h
  rw [cutSp, Nat.mod_eq_of_lt h', BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The half-word that `[aB+off]` names. The register keeps 32 bits, but bit 31 does not count: on the ISS only bits 0 to 19 do
(docs/MACHINE.md, `tests/machine/addr`), and the model says no more than it needs. -/
def St.addr (s : St) (b : A) (off : Nat) : Nat := ((s.a b).toNat + off) % 2 ^ 31

/-- The half-word that `[aB+gI]` names (`k` = 1), or `.x2` of it (`k` = 2). The sum wraps at 2^32, which is no matter modulo 2^31. -/
def St.idx (s : St) (b : A) (i : G) (k : Nat) : Nat := ((s.a b).toNat + k * (s.g i).toNat) % 2 ^ 31

/-- **`a` holds the byte address `p` halved**, up to bit 31, which no access sees. -/
def Halves (a p : Word) : Prop := a.toNat % 2 ^ 31 = p.toNat / 2

theorem Halves.shift (p : Word) : Halves (p >>> 1) p := by
  have := p.isLt
  simp only [Halves, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

theorem Halves.addr {s : St} {x : A} {p : Word} (h : Halves (s.a x) p) : s.addr x 0 = p.toNat / 2 := h

/-- Half of a byte address is its own address. -/
theorem half_mod (p : Word) : p.toNat / 2 % 2147483648 = p.toNat / 2 := Nat.mod_eq_of_lt (by have := p.isLt; omega)

/-- The ops after this one age the writes in flight; a write whose count reaches 0 lands. -/
def age (s : St) : St :=
  let landed := s.pending.filter (fun (_, _, w) => w ≤ 1)
  let g := landed.foldl (fun g (r, v, _) => upd g r v) s.g
  let pending := (s.pending.filter (fun (_, _, w) => 1 < w)).map (fun (r, v, w) => (r, v, w - 1))
  let (flags, flagsP) := match s.flagsP with
    | some (x, y, w) => if w ≤ 1 then ((x, y), none) else (s.flags, some (x, y, w - 1))
    | none => (s.flags, none)
  { s with g, pending, flags, flagsP }

/-- A register write with `lat` ops of latency, onto `t`. -/
def St.write (t : St) (d : G) (v : Word) (lat : Nat) : St :=
  if lat = 0 then { t with g := upd t.g d v } else { t with pending := t.pending ++ [(d, v, lat)] }

theorem St.write_a (t : St) (d : G) (v : Word) (l : Nat) : (t.write d v l).a = t.a := by
  unfold St.write; split <;> rfl

/-- The effect of one op: it reads `s` (the state the ops before it left) and writes onto `t`
(that state after the writes in flight have aged, `age s`). -/
def exec (s t : St) : Op → St
  | .nop => t
  | .mv d r => t.write d (s.g r) 0
  | .mvi d v => t.write d v 0
  | .alu o d x y => t.write d (o.eval (s.g x) (s.g y)) o.latency
  | .alui o d x v => t.write d (o.eval (s.g x) v) o.latency
  | .not d r => t.write d (~~~ (s.g r)) 0
  | .cmp x y => { t with flagsP := some (s.g x, s.g y, 1) }
  | .mvc c d r => if c.on s.flags.1 s.flags.2 then t.write d (s.g r) 0 else t
  | .toA d r => { t with a := upd t.a d (s.g r) }
  | .fromA d r => t.write d (s.a r) 0
  | .ld d b off => t.write d (readWord s.mem (s.addr b off)) 3
  | .ldh d b off => t.write d ((s.mem (s.addr b off)).setWidth 32) 3
  | .st b off r => { t with mem := writeWord t.mem (s.addr b off) (s.g r) }
  | .sth b off r => { t with mem := updMem t.mem (s.addr b off) ((s.g r).setWidth 16) }
  | .jmp tgt => { t with jump := some (3, tgt) }
  | .jmpc c tgt => if c.on s.flags.1 s.flags.2 then { t with jump := some (3, tgt) } else t
  | .addSp n => { t with sp := cutSp (t.sp + BitVec.ofNat 32 n) }
  | .subSp n => { t with sp := cutSp (t.sp - BitVec.ofNat 32 n) }
  | .fromSp d => t.write d s.sp 0
  | .ldSp d k => t.write d (readWord s.mem (s.sp.toNat - k)) 3
  | .stSp k r => { t with mem := writeWord t.mem (s.sp.toNat - k) (s.g r) }
  | .stSpUp k r => { t with mem := writeWord t.mem (s.sp.toNat + k) (s.g r) }
  | .jsr tgt =>
    if s.rs.length < 16 then { t with jump := some (3, tgt), rs := (s.pc + 3) :: s.rs }
    else { t with trap := true }
  | .mvLabel d tgt => t.write d (BitVec.ofNat 32 tgt) 0
  | .jmpR r => { t with jump := some (3, (s.g r).toNat) }
  | .jsrExt _ => { t with trap := true }
  | .cmpLim x _ v off => { t with flagsP := some (s.g x, v - BitVec.ofNat 32 off, 1) }
  | .toSp r => { t with sp := cutSp (s.g r) }
  | .cmpi x v => { t with flagsP := some (s.g x, v, 1) }
  | .mvci c d v => if c.on s.flags.1 s.flags.2 then t.write d v 0 else t
  | .aluc c o d x y => if c.on s.flags.1 s.flags.2 then t.write d (o.alu.eval (s.g x) (s.g y)) 0 else t
  | .aluci c o d x v => if c.on s.flags.1 s.flags.2 then t.write d (o.alu.eval (s.g x) v) 0 else t
  -- from `t`: the flags of a `cmp` directly before have landed there
  | .btst x n => { t with flagsP := some (t.flags.1, ⟨t.flags.2.y, some (s.g x &&& (1#32 <<< n))⟩, 1) }
  | .aluT o d v => t.write d (o.eval (s.g d) v) o.latency
  | .ldhs d b off => t.write d ((s.mem (s.addr b off)).signExtend 32) 3
  | .ldhSp d k => t.write d ((s.mem (s.sp.toNat - k)).setWidth 32) 3
  | .ldhsSp d k => t.write d ((s.mem (s.sp.toNat - k)).signExtend 32) 3
  | .sthSp k r => { t with mem := updMem t.mem (s.sp.toNat - k) ((s.g r).setWidth 16) }
  | .stSpA k r => { t with mem := writeWord t.mem (s.sp.toNat - k) (s.a r) }
  | .mvA d r => { t with a := upd t.a d (s.a r) }
  | .mvSym d _ v => t.write d v 0
  | .mvSymA d _ v => { t with a := upd t.a d v }
  | .ldPost d b k =>
    { t.write d (readWord s.mem (s.addr b 0)) 3 with a := upd t.a b (stepA (s.a b) k) }
  | .ldhPost d b k =>
    { t.write d ((s.mem (s.addr b 0)).setWidth 32) 3 with a := upd t.a b (stepA (s.a b) k) }
  | .ldhsPost d b k =>
    { t.write d ((s.mem (s.addr b 0)).signExtend 32) 3 with a := upd t.a b (stepA (s.a b) k) }
  | .stPost b k r =>
    { t with mem := writeWord t.mem (s.addr b 0) (s.g r), a := upd t.a b (stepA (s.a b) k) }
  | .sthPost b k r =>
    { t with mem := updMem t.mem (s.addr b 0) ((s.g r).setWidth 16),
             a := upd t.a b (stepA (s.a b) k) }
  | .ldx d b i => t.write d (readWord s.mem (s.idx b i 1)) 3
  | .ldx2 d b i => t.write d (readWord s.mem (s.idx b i 2)) 3
  | .ldhx d b i => t.write d ((s.mem (s.idx b i 1)).setWidth 32) 3
  | .ldhsx d b i => t.write d ((s.mem (s.idx b i 1)).signExtend 32) 3
  | .sthx b i r => { t with mem := updMem t.mem (s.idx b i 1) ((s.g r).setWidth 16) }
  | .stx2 b i r => { t with mem := writeWord t.mem (s.idx b i 2) (s.g r) }
  | .rts => match s.rs with
    | r :: rest => { t with jump := some (3, r), rs := rest }
    | [] => { t with trap := true }
  -- the hardware runs a count of 0 as 65536 and the ISS stops above 65536 (docs/MACHINE.md): both stop here.
  -- A loop inside a loop would be a second frame there; the backend makes none, and `Pack` checks it.
  | .setLoop r => if 0 < (s.g r).toNat ∧ (s.g r).toNat ≤ 65536 then { t with lc := (s.g r).toNat }
      else { t with trap := true }
  | .loopEnd tgt =>
    if s.lc = 0 then { t with trap := true }
    else if s.lc = 1 then { t with lc := 0 }
    else { t with lc := s.lc - 1, jump := some (1, tgt) }

/-- One op. -/
def step (s : St) (op : Op) : St := exec s (age s) op

/-- Straight-line code (no jumps). -/
def runOps : List Op → St → St
  | [], s => s
  | op :: ops, s => runOps ops (step s op)

/-- Where control goes after the op at `s.pc`: a pending jump counts down its delay ops. -/
def advance (s : St) : St :=
  match s.jump with
  | some (1, tgt) => { s with pc := tgt, jump := none }
  | some (k + 1, tgt) => { s with pc := s.pc + 1, jump := some (k, tgt) }
  | _ => { s with pc := s.pc + 1, jump := none }

/-- Whether `jmp gR` may go to `x`: outside the program, or a return address, which the call
right before it loads (`callOps`: `mv g7, L`, `jmp`, two delay ops, `L`). -/
def retOk (prog : Array Op) (x : Nat) : Bool :=
  decide (prog.size ≤ x) || (decide (4 ≤ x) && match prog[x - 4]? with
    | some (.mvLabel _ t) => t == x
    | _ => false)

/-- A register jump into the program to no return address. -/
@[simp] def badJump (prog : Array Op) (s : St) : Op → Bool
  | .jmpR r => !retOk prog (s.g r).toNat
  | _ => false

/-- The stop at a `badJump`: trapped, at an index that is no op's (so not at a kernel call). -/
def stopped (prog : Array Op) (s : St) : St := { s with trap := true, pc := prog.size + 1 }

/-- Code with jumps: runs until control leaves the program (or the fuel runs out). A jump in
the delay ops of another is not supported (the selector never emits one). A register jump into the
program has to go to a return address, or the run traps (`badJump`); `run0` is the machine
without this check, and the two agree on every run that does not stop there (`run_eq_run0`). -/
def run (prog : Array Op) : Nat → St → St
  | 0, s => s
  | fuel + 1, s =>
    if s.trap then s else
    match prog[s.pc]? with
    | none => s
    | some op =>
      if badJump prog s op then stopped prog s else
      let pend := s.jump
      let t := step { s with jump := none } op
      let t := match pend with
        | some j => { t with jump := some j }
        | none => t
      run prog fuel (advance t)

/-- `run` without the check of register jumps. -/
def run0 (prog : Array Op) : Nat → St → St
  | 0, s => s
  | fuel + 1, s =>
    if s.trap then s else
    match prog[s.pc]? with
    | none => s
    | some op =>
      let pend := s.jump
      let t := step { s with jump := none } op
      let t := match pend with
        | some j => { t with jump := some j }
        | none => t
      run0 prog fuel (advance t)

/-- A run of `run` that does not end at a `badJump` is the run of `run0`. -/
theorem run_eq_run0 (prog : Array Op) : ∀ (n : Nat) (s : St),
    ¬ ((run prog n s).trap = true ∧ (run prog n s).pc = prog.size + 1) → run prog n s = run0 prog n s
  | 0, _, _ => rfl
  | n + 1, s, h => by
    rw [run] at h ⊢
    rw [run0]
    split
    · rfl
    · rename_i ht
      rw [if_neg ht] at h
      split
      · rfl
      · rename_i op ho
        rw [ho] at h
        by_cases hb : badJump prog s op = true
        · simp only [hb, if_true] at h
          exact absurd ⟨rfl, rfl⟩ h
        · simp only [hb, Bool.false_eq_true, if_false] at h ⊢
          exact run_eq_run0 prog n _ h

/-- No write or flags in flight. -/
def St.Quiet (s : St) : Prop := s.pending = [] ∧ s.flagsP = none

end Vspa.Backend
