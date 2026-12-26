/-
The check of LineCheck.lean on a kernel that does not write the lines of a round in their order (`Shape.order`): what it accepts and what it refuses. A build fails when one of them changes.
-/
import VspaModel.Proofs.LineSound
import VspaModel.Proofs.LineText

namespace Vspa.Machine.Lines.OrderTests
open Vspa.Proofs

/-- Three lines from `a1` to `a0`, the third one before the second. -/
def text : MProg := text_of% "    .text
    .global _copy3
    .type _copy3, @function
_copy3:
    clr.VRA;
    set.prec single, single, single, single, single;
    set.Smode S0hlinecplx, S1hlinecplx, S2hlinecplx;
    set.loop g0, 10;
    nop;
    ld.laddr [a1]+1; loop_begin;
    ld.laddr [a1]+1;
    ld.laddr [a1]+1;
    ld.normal R0;
    ld.normal R1; set.VRAptr rSt, 0;
    ld.normal R2; st.laddr [a0]+2; set.VRAptr rSt, 2;
    st.laddr [a0]-1; set.VRAptr rSt, 1;
    st.laddr [a0]+2;
    nop;
    nop; loop_end;
    rd S0; rd S1; rd S2;
    rts;
    rmad;
    nop;
"
def A (n : Nat) : Reg := ⟨true, n⟩
def shape : Shape where
  out := A 0
  bufs := [{ ptr := A 1 }]
  unit := 3
  clob := [A 0, A 1]
  want := (.nil, .nil)
  outs := [(.ld 0 0 0, .ld 0 0 1), (.ld 0 1 0, .ld 0 1 1), (.ld 0 2 0, .ld 0 2 1)]
  order := [0, 2, 1]

def ok (s : Shape) (c : Array (List Instr) := text.code) : Bool := (why c text.loopEnd 0 s).isEmpty
def says (s : Shape) (m : String) (c : Array (List Instr) := text.code) : Bool := (why c text.loopEnd 0 s).any fun l => (l.splitOn m).length > 1

theorem taken : accepts text.code text.loopEnd (line_plan_of% text 0) 0 shape = true := by decide +kernel
#guard ok shape
-- the lines in their order, or in another one, are not what the text writes
#guard says { shape with order := [] } "is next"
#guard says { shape with order := [0, 1, 2] } "is next"
#guard says { shape with order := [1, 0, 2] } "is next"
-- a line twice, one too few, one that is not of the round
#guard says { shape with order := [0, 2, 2] } "has to name every line"
#guard says { shape with order := [0, 2] } "has to name every line"
#guard says { shape with order := [0, 2, 3] } "has to name every line"
#guard says { shape with order := [0, 2, 1, 1] } "has to name every line"
-- an order needs the list of a round's lines
#guard says { shape with outs := [], order := [0] } "has to name every line"
-- the right line gets the wrong result
#guard !ok { shape with outs := [(.ld 0 0 0, .ld 0 0 1), (.ld 0 2 0, .ld 0 2 1), (.ld 0 1 0, .ld 0 1 1)] }
end Vspa.Machine.Lines.OrderTests
