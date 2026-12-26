/-
Controls for the check of a new order of a block's ops (`BlockCheck.ordOk`, docs/PACK.md) and of the distance to `jmp gR`
(`gapOk`): good and broken orders and packings of small blocks. An order says, one place after the other, which of the ops that are left comes next
(`none`: a `nop`); with a jump, the last two places are its slots.

    lake env lean --run tests/translation/Orders.lean      (from vspa-model, after `lake build`)
-/
import VspaModel.Pack.Schedule
import VspaModel.Pack.Api
open Vspa Vspa.Backend Vspa.Pack Vspa.Pack.BlockRun Vspa.Pack.BlockCheck

def g (n : Nat) (h : n < 12 := by decide) : G := ⟨n, h⟩
def a (n : Nat) (h : n < 20 := by decide) : A := ⟨n, h⟩
def inc (d x : G) : Op := .alui .add d x 1#32
def mul (d x : G) : Op := .alui .mpy d x 3#32
def loop : Tail := .ctl (.jmpc .lo 0) .nop .nop
def back : Tail := .ctl (.jmp 0) .nop .nop
def ret : Tail := .ctl (.jmpR (g 7)) .nop .nop
-- ld ; 3 waits ; use ; an op that has nothing to do with it
def B1 : List Op := [.ld (g 0) (a 1) 0, .nop, .nop, .nop, inc (g 1) (g 0), inc (g 2) (g 2)]
-- counter, compare, wait
def B2 : List Op := [.mv (g 1) (g 0), .cmpi (g 2) 5#32, .nop]
def s (n : Nat) : Option Nat := some n
def tests : List (String × Bool × Bool) := [
  ("as it is", true, ordOk B1 .fall []),
  ("an op into a load's wait", true, ordOk B1 .fall [s 0, s 4, none, none, s 3, none]),
  ("the use one op early", false, ordOk B1 .fall [s 0, s 4, none, s 3, none, none]),
  ("the use before the load", false, ordOk B1 .fall [s 4, s 0, none, none, none, none]),
  ("an op left out", false, ordOk B1 .fall [s 0, none, none, none, s 3, none]),
  ("a load that lands behind the block", false, ordOk [.ld (g 0) (a 1) 0, .nop, .nop, .nop] .fall [none, s 0, none, none]),
  ("an op more than the block has", false, ordOk B1 .fall [s 0, s 4, none, none, s 3, none, none]),
  ("an op less", false, ordOk B1 .fall [s 0, s 4, none, none, s 3]),
  ("a slot filled", true, ordOk B2 loop [s 1, none, none, s 0, none]),
  ("the second slot filled", true, ordOk B2 loop [s 1, none, none, none, s 0]),
  ("the jump's compare in a slot", false, ordOk B2 loop [s 0, none, none, s 0, none]),
  ("the compare right before the jump", false, ordOk B2 loop [s 0, none, s 0, none, none]),
  ("the counter behind its compare", false, ordOk [inc (g 2) (g 2), .cmpi (g 2) 5#32, .nop] loop [s 1, none, none, s 0, none]),
  ("a load in a slot", false, ordOk [.ld (g 0) (a 1) 0, .nop, .nop] back [none, none, none, s 0, none]),
  ("a load over the slots", true, ordOk [.ld (g 0) (a 1) 0, .nop, .nop] back [none, s 0, none, none, none]),
  ("a load that lands with the last slot", true, ordOk [.ld (g 0) (a 1) 0, .nop, .nop] back [none, none, s 0, none, none]),
  ("a quotient that lands behind the slots", false, ordOk (.alui .div (g 0) (g 1) 3#32 :: List.replicate 7 .nop) back [none, none, none, none, none, none, none, s 0, none, none]),
  ("a product in the last slot", false, ordOk [mul (g 0) (g 1), .nop, .nop, .nop] back [none, none, none, none, none, s 0]),
  ("a store over a load", false, ordOk [.ld (g 0) (a 1) 0, .st (a 2) 0 (g 3), .nop, .nop] back [s 1, s 0, none, none, none, none]),
  ("two loads in the other order", true, ordOk [.ld (g 0) (a 1) 0, .ld (g 1) (a 2) 0, .nop, .nop] back [s 1, s 0, none, none, none, none]),
  ("two stores in the other order", false, ordOk [.st (a 1) 0 (g 0), .st (a 2) 0 (g 3)] back [s 1, s 0, none, none]),
  ("a store in a slot", true, ordOk [.st (a 1) 0 (g 0), inc (g 0) (g 2)] back [none, none, s 0, s 0]),
  ("two writes of one register in the other order", false, ordOk [.mvi (g 0) 1#32, .mvi (g 0) 2#32] .fall [s 1, s 0]),
  ("a write over a read of the register", false, ordOk [.mv (g 1) (g 0), .mvi (g 0) 2#32] .fall [s 1, s 0]),
  ("a conditional move over a write of its target", false, ordOk [.mvi (g 0) 2#32, .mvci .lo (g 0) 1#32] .fall [s 1, s 0]),
  ("a jump to a register, in time", true, ordOk [.mv (g 7) (g 3), inc (g 1) (g 1)] (.ctl (.jmpR (g 7)) .nop .nop) [s 0, none, s 0, none]),
  ("a jump to a register that is written right before", false, ordOk [.mv (g 7) (g 3), inc (g 1) (g 1)] (.ctl (.jmpR (g 7)) .nop .nop) [none, s 0, s 0, none]),
  ("a jump to a register that its slot writes", false, ordOk [.mv (g 1) (g 7), .mv (g 7) (g 3)] (.ctl (.jmpR (g 7)) .nop .nop) [s 0, none, s 0, none]),
  ("a jump in a slot", false, ordOk [.jmp 3, .nop] back [none, none, s 0, none]),
  ("before a call, inside the block", true, ordOk [.mv (g 0) (g 3), .mv (g 1) (g 4)] (.call "k") [s 1, s 0]),
  ("into a call's slots", false, ordOk [.mv (g 0) (g 3), .mv (g 1) (g 4)] (.call "k") [s 1, none, s 0, none]),
  -- the packed distance to a jump through a register, one bundle more than to other readers
  ("a register jump one bundle behind the write's", true, Blk.check ⟨[.mv (g 7) (g 3), .nop], ret, [0, 1], 2, []⟩),
  ("a register jump right behind the write", false, Blk.check ⟨[.mv (g 7) (g 3), .nop], ret, [0, 0], 1, []⟩),
  ("a register jump four bundles behind a load", true, Blk.check ⟨.ld (g 7) (a 1) 0 :: List.replicate 4 .nop, ret, [0, 1, 2, 3, 4], 5, []⟩),
  ("a register jump three bundles behind a load", false, Blk.check ⟨.ld (g 7) (a 1) 0 :: List.replicate 4 .nop, ret, [0, 1, 2, 3, 3], 4, []⟩),
  ("a register jump as a block's first bundle", false, Blk.check ⟨[.nop], ret, [], 0, []⟩),
  ("another register's write right before it", true, Blk.check ⟨[.nop, .mv (g 1) (g 3)], ret, [0, 1], 2, []⟩)]
def main : IO UInt32 := do
  let bad := tests.filter fun (_, w, g) => w != g
  for (n, w, _) in bad do IO.println s!"BAD {n}: expected {w}"
  IO.println s!"orders: {tests.length} controls, {(tests.filter fun (_, w, _) => !w).length} to be refused, {bad.length} bad"
  -- the packer: a load before a label with a jump behind it. The jump is a block of its own, so the load does not get its slots to land in
  let src := "    .section .text\n    .global _f\n_f:\n    cmp g0, 1;\n    nop;\n    jmp.eq L_f_9;\n    nop;\n    nop;\n    ld g2, [a1+0];\n    nop;\n    nop;\n    nop;\nL_f_9:\n    jmp L_f_12;\n    nop;\n    nop;\nL_f_12:\n    rts;\n    nop;\n    nop;\n"
  let waits ← match packSource src "f.sx" (land := true) with
    | .error e => IO.println s!"BAD packer: {e}"; return 1
    | .ok o =>
      let ls := ((o.text.splitOn "\n").map (·.trimAscii.toString)).filter (!·.isEmpty)
      pure (((ls.dropWhile (!·.startsWith "ld ")).drop 1).takeWhile (· == "nop;")).length
  if waits != 3 then IO.println s!"BAD packer: {waits} waits between a load and a label, not 3"; return 1
  return if bad.isEmpty then 0 else 1
