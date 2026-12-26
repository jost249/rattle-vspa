/-
The check of LineCheck.lean on the FFT modes (`S0fftn`, `S2fftn`, `wr.fft<n>`, control register 15): what it accepts and what it refuses. A build fails when one of them changes.
-/
import VspaModel.Proofs.LineLanes
import VspaModel.Proofs.LineText
import VspaModel.Proofs.FftModes

namespace Vspa.Machine.Lines.FftTests
open Vspa.Proofs

/-- One stage of eight butterflies for each half line: a line of `u` and a line of `v` in single precision give a line of results. -/
def text : MProg := text_of% "    .text
    .global _stage
    .type _stage, @function
_stage:
    clr.VRA;
    set.creg 15, 0xF;
    set.prec single, single, single, single, single;
    set.Smode S0fftn, S1hlinecplx, S2fftn;
    set.VRAptr rS0, 64; set.VRAptr rS1, 128;
    set.VRAptr rV, 192; set.loop g0, 15;
    set.VRAptr rSt, 3;
    ld.laddr [a1]+1; loop_begin;
    ld.laddr [a1]+1;
    ld.laddr [a2];
    ld.normal R0;
    ld.normal R1;
    ld.normal R2;
    rd S0; rd S1; rd S2;
    nop;
    cmad;
    nop;
    nop;
    nop;
    wr.fft1;
    st.laddr [a0]+1;
    nop; loop_end;
    set.creg 15, 0xA;
    rmad; rts;
    nop;
    nop;
"

def A (n : Nat) : Reg := ⟨true, n⟩
/-- The eight butterflies of the first halves of `u` (line 0 of a round) and `v` (line 1). -/
def V : Tm := .au .cmad (.rd (.fft 0) {} 0 .single 0 (.ld 0 1 0) .nil .nil .nil) (.rd .hlinecplx {} 1 .single 0 (.fix 1 0 0) (.fix 1 0 1) .nil .nil) (.rd (.fft 0) {} 2 .single 0 (.ld 0 0 0) .nil .nil .nil)
def shape : Shape where
  out := A 0
  bufs := [{ ptr := A 1 }, { ptr := A 2, fixed := true, ahead := 1 }]
  unit := 2
  clob := [A 0, A 1, A 2]
  want := (.nil, .nil)
  outs := [(.wr (.fft 1) .single 0 V, .wr (.fft 1) .single 1 V)]

def code : Array (List Instr) := text.code
def ok (c : Array (List Instr)) (s : Shape := shape) : Bool := (why c text.loopEnd 0 s).isEmpty
def says (c : Array (List Instr)) (m : String) (s : Shape := shape) : Bool := (why c text.loopEnd 0 s).any fun l => (l.splitOn m).length > 1
/-- Every instruction changed by `f`. -/
def all (f : Instr → Instr) : Array (List Instr) := code.map (·.map f)

theorem taken : accepts text.code text.loopEnd (line_plan_of% text 0) 0 shape = true := by decide +kernel
#guard ok code
def creg (a b : Nat) : Instr → Instr | .setCreg 15 v => .setCreg 15 (if v == 15 then a else b) | i => i
def smode (l : List String) : Instr → Instr | .setSmode _ => .setSmode l | i => i
def wr (m : WrMode) : Instr → Instr | .wr _ => .wr m | i => i

-- the switch for the sources is not on, or was never set
#guard says (all (creg 0xE 0xA)) "in an fft mode"
#guard says (code.map (·.filter fun | .setCreg .. => false | _ => true)) "in an fft mode"
-- the switch for the results is off: two registers with sums and differences, not one line
#guard !ok (all (creg 0xB 0xA))
#guard says ((all (creg 0xB 0xA)).map (·.map (wr (.fft 2)))) "in two registers"
-- a switch is on at the return
#guard says (all (creg 0xF 0xF)) "at the return"
#guard says (all (creg 0xF 0x8)) "at the return"
-- a sign, and the mode on S1
#guard says (all (smode ["s0fftn", "s0conj", "s1hlinecplx", "s2fftn"])) "without a sign"
#guard !ok (all (smode ["s0fftn", "s1fftn", "s2fftn"]))
-- another mode while the switch is on
#guard says (all (smode ["s0fftn", "s1hlinecplx", "s2zeros"])) "takes the fft modes and hlinecplx only"
-- results of `rmad`, another order, and half words
#guard says (all fun | .cmad => .rmad | i => i) "is no cmad"
#guard !ok (all (wr (.fft 2)))
#guard !ok (all (wr .straight))
#guard says (all fun | .setPrec _ => .setPrec #[.single, .single, .single, .single, .halfFixed] | i => i) "another Vprec than single"
-- `u` and `v` in each other's place
#guard !ok (all (fun | .setPtr 0 _ => .nop | i => i))
-- `set.creg 15` right behind which an `rd` or a `wr` stands, also over the end of a loop, and one in a delay slot; one bundle earlier it is taken
def put (b : Nat) (i : Instr) (c : Array (List Instr) := code) : Array (List Instr) := c.modify b (· ++ [i])
def on : Instr := .setCreg 15 15
#guard says (put 12 on) "set.creg 15 in a delay slot, or an rd or a wr"
#guard ok (put 11 on)
#guard says (put 18 on) "set.creg 15 in a delay slot, or an rd or a wr"
#guard ok (put 17 on)
#guard says (put 21 on (put 7 (.rd 0))) "set.creg 15 in a delay slot, or an rd or a wr"
-- (a `wr` in the first bundle of the loop is refused in the first round already, so here the condition itself)
#guard fftSoon (put 7 (.wr (.fft 1))) ⟨21, some (7, 21, .m), false, none, none, [], none⟩ [on]
#guard !fftSoon code ⟨21, some (7, 21, .m), false, none, none, [], none⟩ [on]
#guard ok (put 21 on)
#guard says (put 24 (.setCreg 15 10)) "set.creg 15 in a delay slot, or an rd or a wr"
-- another formula: the halves of the line swapped, and a line more in a round
#guard !ok code { shape with outs := shape.outs.map fun p => (p.2, p.1) }
#guard !ok code { shape with outs := shape.outs ++ shape.outs }
#guard !ok code { shape with outs := [] }

/-! The other check (FftModes.lean): the whole machine knows every op that runs with a switch on, and both are off at the return. -/

def modes (c : Array (List Instr)) : Bool := Walk.okModes c text.loopEnd (line_plan_of% text 0) 0
theorem modes_taken : Walk.okModes text.code text.loopEnd (line_plan_of% text 0) 0 = true := by decide +kernel
#guard modes code
-- a multiplication that is no `cmad`, whether its result is used or not, and `wr.straight`
#guard !modes (all fun | .cmad => .rmad | i => i)
#guard !modes (put 21 .rmad)
#guard !modes (all (wr .straight))
-- another mode, or a `set.Smode` beside an `rd`
#guard !modes (all (smode ["s0fftn", "s1hlinecplx", "s2zeros"]))
#guard !modes (put 13 (.setSmode ["s0fftn", "s1hlinecplx", "s2fftn"]))
-- a switch on at the return, and `wr.fft<n>` without the first one
#guard !modes (all (creg 0xF 0xF))
#guard !modes (all (creg 0xF 0x8))
#guard !modes (all (creg 0xE 0xA))
-- the two other control registers of the scalar code
#guard !modes (put 14 (.setCreg 4 0))
#guard !modes (put 14 (.setCreg 22 1))

end Vspa.Machine.Lines.FftTests
