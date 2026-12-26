/-
What the check of a kernel's stores (`Walk.okAreas`, docs/OWN_KERNELS.md) takes and what it refuses, on versions of own_fill.sx and on small texts. A text that is
refused has no `stores_checked`, so no `FullKernel` unless the project proves the field `stores` by hand.
-/
import OwnFill

namespace Refused
open Vspa.Machine Vspa.Machine.Walk Vspa.Proofs

/-- The answer and the reasons for a text with these bundles. -/
def look (body : String) (areas : List Area) : Except String (Bool × List String) := do
  let p ← OwnText.textOf (".section .text\n.global _k\n_k:\n" ++ body)
  let q := guess p.code p.loopEnd 0
  return (okAreas p.code p.loopEnd q 0 areas, complaints p.code p.loopEnd q 0 areas)

/-- 8 words from `a0` on. -/
def out : List Area := OwnFill.areas

/-- own_fill.sx with one thing changed. -/
def changed (a b : String) : Except String (Bool × List String) := do
  let s := OwnFill.source.replace a b
  if s == OwnFill.source then throw "nothing changed"
  let p ← OwnText.textOf s
  let q := guess p.code p.loopEnd 0
  return (okAreas p.code p.loopEnd q 0 out, complaints p.code p.loopEnd q 0 out)

def yes (r : Except String (Bool × List String)) : Bool := match r with | .ok (true, []) => true | _ => false
def no (why : String) (r : Except String (Bool × List String)) : Bool := match r with | .ok (false, l) => l == [why] | _ => false

-- one round less is still inside
#guard yes (changed "set.loop 8, 2" "set.loop 7, 2")
-- one round too long; a step that is too wide; a first word before the output; a word behind the loop
#guard no "bundle 5: a store that can lie outside the output" (changed "set.loop 8, 2" "set.loop 9, 2")
#guard no "bundle 5: a store that can lie outside the output" (changed "[a0]+2" "[a0]+4")
#guard no "bundle 5: a store that can lie outside the output" (changed "    clr.VRA;" "    clr.VRA; sub a0, 2;")
#guard no "bundle 7: a store that can lie outside the output" (changed "    rts;" "    rts; st.w [a0]+0;")

/-- The same is refused where the proof is made, by the kernel's own evaluation. -/
def long : MProg := { OwnFill.prog with code := OwnFill.prog.code.set! 2 [.setLoop (.imm 9)] }
example : okAreas long.code long.loopEnd OwnFill.plan 0 out = false := by decide +kernel
example : True := by
  fail_if_success (have : okAreas long.code long.loopEnd OwnFill.plan 0 out = true := by decide +kernel)
  trivial

-- a count in a register: as many lines as `g0` says, and not one more
#guard yes (look "set.loop g0, 1;\nnop;\nnop;\nloop_begin; st.laddr [a0]+1; loop_end;\nrts;\nnop;\nnop;\n" [⟨rA 0, true, 0, 1⟩])
#guard no "bundle 4: a store that can lie outside the output"
  (look "set.loop g0, 1;\nnop;\nnop;\nloop_begin; st.laddr [a0]+1; loop_end;\nrts; st.laddr [a0]+0;\nnop;\nnop;\n" [⟨rA 0, true, 0, 1⟩])
-- a loop inside the loop, two lines in each round: followed bundle by bundle, so a round too many in it, or a step too wide, is seen where the output ends
def inner (count step : String) : Except String (Bool × List String) :=
  look ("set.loop g0, 8;\nnop;\nnop;\nloop_begin; nop;\nset.loop " ++ count ++ ", 1;\nnop;\nnop;\nloop_begin; loop_end; st.laddr [a0]+" ++ step ++ ";\nnop;\nnop;\nloop_end; nop;\nrts;\nnop;\nnop;\n")
    [⟨rA 0, true, 0, 2⟩]
#guard yes (inner "2" "1")
#guard yes (inner "1" "1")
#guard no "bundle 7: a store that can lie outside the output" (inner "3" "1")
#guard no "bundle 7: a store that can lie outside the output" (inner "2" "2")
-- and with a count that is no number it is not followed
#guard no "bundle 7: a hardware loop inside another whose count is not a number in the text" (inner "g0" "1")
-- a line store into an output that is known by words only
#guard no "bundle 0: a store that can lie outside the output" (look "st.laddr [a0]+0; rts;\nnop;\nnop;\n" [⟨rA 0, false, 64, 0⟩])
-- a scalar load is no matter as long as no address comes from it
#guard yes (look "ld g1, [a1]+2;\nnop;\nnop;\nnop;\nst.w [a0]+2; add g0, g1, 1;\nrts;\nnop;\nnop;\n" out)
#guard no "bundle 5: a store whose address is not a pointer of the entry plus a number"
  (look "ld g1, [a1]+2;\nnop;\nnop;\nnop;\nadd a0, g1;\nst.w [a0]+2; rts;\nnop;\nnop;\n" out)
-- a table index
#guard no "bundle 2: a store whose address is not a pointer of the entry plus a number" (look "and g1, g1, 6;\nmv a2, g1;\nst.w [a2]+0; rts;\nnop;\nnop;\n" out)
-- what is not followed at all
#guard no "bundle 1: it has a division, an IP register, or reads the NCO's phase; the check does not follow these"
  (look "nop;\ndiv g1, g2, g3;\nst.w [a0]+2; rts;\nnop;\nnop;\n" out)

/-- A kernel without any store passes whatever it does. -/
example : okNone OwnFill.prog.code 7 = true ∧ okNone OwnFill.prog.code 0 = false := by decide +kernel

/-! Lists that `make prog` has to refuse (neg.py). -/
open Vspa.Backend

/-- The source is not the text of the proof: it has one round more. -/
def other : List FullKernel := OwnFill.kernels.map fun k => { k with source := k.source.replace "set.loop 8, 2" "set.loop 9, 2" }

/-- Two kernels of one name. -/
def twice : List FullKernel := OwnFill.kernels ++ OwnFill.kernels

end Refused
