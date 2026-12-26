/-
The check of LineCheck.lean on lines that are put together from two (`ld.h2l`, `ld.l2h`): what it accepts and what it refuses. A build fails when one of them changes.
-/
import VspaModel.Proofs.LineSound
import VspaModel.Proofs.LineText

namespace Vspa.Machine.Lines.UnalignedTests
open Vspa.Proofs

/-- The input from half-word 48 on, by loads that begin in the middle of a line. -/
def text : MProg := text_of% "    .text
    .global _from48
    .type _from48, @function
_from48:
    clr.VRA;
    set.prec single, single, single, single, single;
    set.Smode S0hlinecplx, S1hlinecplx, S2hlinecplx;
    add a1, 48;
    set.loop g0, 6;
    nop;
    ld.laddr [a1]+1; loop_begin;
    ld.laddr [a1]+0;
    nop;
    ld.h2l R0;
    ld.l2h R0;
    st.laddr [a0]+1; loop_end;
    rd S0; rd S1; rd S2;
    rts;
    rmad;
    nop;
"
def A (n : Nat) : Reg := ⟨true, n⟩
def cut (w q : Nat) : Tm := .win w (.ld 0 0 0) (.ld 0 0 1) (.ld 0 1 0) (.ld 0 1 1) q
def shape : Shape where
  out := A 0
  bufs := [{ ptr := A 1, ahead := 1 }]
  clob := [A 0, A 1]
  want := (cut 24 0, cut 24 1)

def ok (s : Shape) (c : Array (List Instr) := text.code) : Bool := (why c text.loopEnd 0 s).isEmpty
def says (s : Shape) (m : String) (c : Array (List Instr) := text.code) : Bool := (why c text.loopEnd 0 s).any fun l => (l.splitOn m).length > 1
/-- The text with another op in its place. -/
def with' (f : Instr → Instr) : Array (List Instr) := text.code.map (·.map f)

theorem taken : accepts text.code text.loopEnd (line_plan_of% text 0) 0 shape = true := by decide +kernel
#guard ok shape
-- other words of the two lines
#guard !ok { shape with want := (cut 23 0, cut 23 1) }
#guard !ok { shape with want := (.ld 0 0 0, .ld 0 0 1) }
-- the second line lies behind the last one of the round
#guard says { shape with bufs := [{ ptr := A 1 }] } "more than 0 line(s) behind"
-- one of the two loads alone, or the other one first
#guard says shape "only the first 8 words" (with' fun | .ldR .l2h _ => .nop | i => i)
#guard says shape "ld.l2h needs an ld.h2l into the same register before it" (with' fun | .ldR .h2l _ => .nop | i => i)
#guard !ok shape (with' fun | .ldR .l2h r => .ldR .h2l r | .ldR .h2l r => .ldR .l2h r | i => i)
-- into two registers
#guard !ok shape (with' fun | .ldR .l2h _ => .ldR .l2h 1 | i => i)
-- `ld.normal` takes the line from its beginning, whatever the address says
#guard !ok shape (with' fun | .ldR .l2h r => .ldR .normal r | i => i)

/-- An odd half-word: the machine would take words from two halves. -/
def odd : MProg := text_of% "    .text
    .global _from47
    .type _from47, @function
_from47:
    clr.VRA;
    add a1, 47;
    set.loop g0, 6;
    nop;
    ld.laddr [a1]+1; loop_begin;
    ld.laddr [a1]+0;
    nop;
    ld.h2l R0;
    ld.l2h R0;
    st.laddr [a0]+1; loop_end;
    rts;
    nop;
    nop;
"
#guard (why odd.code odd.loopEnd 0 shape) == ["bundle 4: ld through a1: an odd half-word address"]

end Vspa.Machine.Lines.UnalignedTests
