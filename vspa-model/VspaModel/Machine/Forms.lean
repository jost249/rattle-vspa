/-
The spellings that the whole-program machine gives a meaning to, and where each was compared with the ISS (docs/MACHINE.md, "Every
spelling"). `FormsCheck.lean` derives the spellings from the decoder and compares: a form that `decodeS` or `Machine.decode` learns
has to get a row here, or the build fails. `tests/full/diff_forms.py` runs the rows marked `iss`,
`tests/full/diff_vec.py` those marked `vec`.
-/
namespace Vspa.Machine.Full.Forms

/-- The operand classes: the name in a row, and an example. -/
def classes : List (String × String) := [("g", "g1"), ("a", "a4"), ("sp", "sp"), ("n", "5"), ("s", "_data"), ("L", "_code"),
  ("[a]", "[a4]"), ("[a]+n", "[a4]+5"), ("[a]-n", "[a4]-5"), ("[a]+a", "[a4]+a5"), ("[a]-a", "[a4]-a5"), ("[a]+g", "[a4]+g1"),
  ("[a+n]", "[a4+5]"), ("[a-n]", "[a4-5]"), ("[a+s]", "[a4+_data]"), ("[a+g]", "[a4+g1]"), ("[a+a]", "[a4+a5]"),
  ("[sp]", "[sp]"), ("[sp]+n", "[sp]+5"), ("[sp+n]", "[sp+5]"), ("[sp-n]", "[sp-5]"), ("[g]", "[g1]"), ("[n]", "[5]"), ("[s]", "[_data]"),
  ("rS0", "rS0"), ("R1", "R1"), ("S0", "S0"), ("[rV]", "[rV]"), ("nco_k", "nco_k"), ("nco_freq", "nco_freq"), ("nco_phase", "nco_phase"),
  ("normal", "normal"), ("r0r1r2", "r0r1r2"), ("as", "as1"), ("H0", "H0"), ("vcpu_go", "vcpu_go")]

inductive How where
  /-- `tests/full/diff_forms.py`: every operand class, edge values, every condition. -/
  | iss
  /-- Run like `iss`, and the machine is known to differ in the high bits of the target or of the pointer (a step below 0): scalar steps and `sp` keep 19 like the chip, vector steps keep 32, the ISS keeps 20
  (docs/MACHINE.md, "A step cuts the register"). The low 19 bits have to agree, and a difference has to be there. -/
  | width
  /-- `tests/full/diff_vec.py`: pointers, increments, ranges, modes and masks at their borders. -/
  | vec
  /-- Compared in the programs of these tests only, and why not at borders too. -/
  | examples (tests why : String)
  /-- Never compared; why not. -/
  | no (why : String)
  deriving Repr, BEq

def conds : List String := ["eq", "ne", "gt", "ge", "lt", "le", "hi", "hs", "lo", "ls", "mi", "pl", "cs", "cc", "vs", "vc"]

/-- All ways to take one entry of each list, as a row's operands. -/
def prod : List (List String) → List String
  | [] => [""]
  | [x] => x
  | x :: xs => x.flatMap fun a => (prod xs).map fun b => s!"{a}, {b}"

private def R := ["g", "a"]
private def N := ["g", "a", "n"]
private def S := ["g", "a", "n", "s"]
private def post := ["[a]", "[a]+n", "[a]-n", "[a]+a", "[a]-a", "[a]+g"]
private def off := post ++ ["[a+n]", "[a-n]", "[a+s]", "[sp+n]", "[sp-n]"]

private def nco : How := .examples "tests/pack" "the machine has no words for the generated values (they come from the caller), so there is nothing to compare"

private def noForm : How := .no "the assembler has no such form; the decoder would read it"

/-- An op (the mnemonic without the letter of a slot, in lower case, `.CC` for any condition) and its operands. -/
def table : List (List String × List (List String) × How) := [
  (["add", "sub"], [["g"], N], .iss),
  (["add", "sub"], [["a"], N], .width),
  (["add", "sub"], [["sp"], ["n", "s"]], .width),
  (["and"], [R, N], .iss),
  (["or", "xor", "not"], [R, S], .iss),
  (["mv"], [R, S ++ ["sp"]], .iss),
  (["mv"], [["sp"], ["n", "s"]], .iss),
  (["mv"], [["sp"], R], .width),
  (["mv.al"], [R, S], .iss),
  (["mv.CC", "add.CC", "sub.CC", "and.CC", "or.CC", "xor.CC"], [R, S], .iss),
  (["add.CC", "sub.CC", "and.CC", "or.CC", "xor.CC", "sl", "sr", "sr.s", "mpy"], [R, S, S], .iss),
  (["and", "or", "xor"], [R, N, N], .iss),
  (["add", "sub"], [["g"], N, N], .iss),
  (["add", "sub"], [["a"], N, N], .width),
  (["div", "mod", "div.s", "mod.s"], [["g"], ["g"], ["g"]], .iss),
  (["div", "mod", "div.z"], [["g"], ["n"]], .iss),
  (["cmp"], [["g", "n", "s"], ["g", "n", "s"]], .iss),
  (["btst"], [S, ["n"]], .iss),
  (["ld", "ldh", "ldh.s"], [R, off.erase "[a]-n" ++ ["[a+g]"]], .iss),
  (["ld", "ldh"], [["g"], ["[a]-n"]], .width),
  (["ld", "ldh"], [["a"], ["[a]-n"]], .iss),
  (["ldh.s"], [R, ["[a]-n"]], .iss),
  (["ld.x2"], [R, ["[a+g]"]], .iss),
  (["ld"], [R, ["[g]"]], .iss),
  (["st", "sth"], [off.erase "[a]-n", R], .iss),
  (["st", "sth"], [["[a]-n"], ["g"]], .width),
  (["st", "sth"], [["[a]-n"], ["a"]], .iss),
  (["sth", "st.x2"], [["[a+g]"], R], .iss),
  (["st"], [["n", "s"], S], .iss),
  (["jmp", "jmp.al", "jmp.CC"], [["L"]], .iss),
  (["jmp"], [["g"]], .examples "tests/full/vspa/hand.sx" "the target is an address of the program, not a constant"),
  (["jsr"], [["L"]], .examples "tests/full/diff_mix.py" "the target is a label"),
  (["done"], [], .examples "tests/wake" "it has no operand"),
  (["rts"], [], .examples "tests/full/diff_mix.py" "it has no operand"),
  -- vector ops
  (["ld", "ld.laddr", "st", "st.laddr"], [["[a]", "[a]+n", "[a]+a", "[a]-a", "[a]+g", "[g]"]], .iss),
  (["ld", "ld.laddr", "st", "st.laddr"], [["[a]-n"]], .width),
  (["rmad", "cmad", "rmac", "cmac", "mads", "maf"], [], .examples "tests of the arithmetic" "they take no operands; the values have their own vectors"),
  (["fnop"], [], .examples "tests/full/diff_backend.py" "it does nothing, but for its bundle"),
  (["nop", "clr.vra", "clr.au", "wr.straight", "wr.hlinecplx", "wr.fftn", "wr.fft1", "wr.fft2", "wr.fft3", "wr.fft4", "ror"], [], .vec),
  (["ld.normal", "ld.h2l", "ld.l2h", "ld.l2h_h2l", "ld.h2l_l2h"], [["R1"]], .vec),
  (["rd"], [["S0"]], .vec),
  (["fill.w"], [["[rV]"], ["g"]], .vec),
  (["fill.w"], [["[rV]"], ["a", "n"]], noForm),
  (["mv.w"], [["[rV]"], ["g", "n"]], .vec),
  (["mv.w"], [["[rV]"], ["a"]], noForm),
  (["set.vraptr", "set.vraincr"], [["rS0"], ["n"]], .vec),
  (["set.vrarange1", "set.vrarange2"], [["rS0"], ["n"], ["n"]], .vec),
  (["set.creg"], [["n"], ["n"]], .vec),
  (["set.br"], [["a"], ["n"]], .vec),
  (["set.rot"], [["r0r1r2"]], .vec),
  (["st.w"], [["[a]+n", "[a]-n", "[a]+a", "[a]+g"]], .vec),
  (["st.w"], [["[a]", "[a]-a", "[g]"]], noForm),
  (["st.w.br"], [["[a]+a", "[a]-a", "[a]+g"]], .vec),
  (["st.w.br"], [["[a]", "[a]+n", "[a]-n", "[g]"]], noForm),
  (["nco", "wr.fn"], [], nco),
  (["set.nco"], [["normal"], ["n"], ["n"]], nco),
  (["mv"], [["nco_k"], ["g", "n"]], nco),
  (["add"], [["nco_k"], ["n"]], nco),
  (["mv"], [["nco_freq", "nco_phase"], ["g"]], nco),
  (["mv"], [["g"], ["nco_phase"]], nco),
  (["mvip"], [["g"], ["n", "[g]"]], .vec),
  (["mvip"], [["n", "[g]"], ["g"]], .vec),
  (["mvip"], [["n"], ["n"]], .vec),
  (["mvip"], [["g"], ["n"], ["g", "n"]], .vec),
  (["mvip"], [["g"], ["[g]"], ["g"]], .vec),
  (["mvip"], [["n"], ["g"], ["g", "n"]], .vec),
  (["mvip"], [["[g]"], ["g"], ["g"]], .vec)]

/-- Marks and modes, whose decoder looks at the operands later or not at all: any operands. -/
def anyOperands : List String := ["loop_begin", "loop_end", "set.loop", "set.smode", "set.prec"]

def expand (op : String) : List String :=
  if op.endsWith ".CC" then conds.map fun c => (op.dropEnd 2).toString ++ c else [op]

/-- `(op, operands, how)`, one per spelling. -/
def rows : List (String × String × How) :=
  table.flatMap fun (ops, args, how) => (ops.flatMap expand).flatMap fun o => (prod args).map fun a => (o, a, how)

/-- The spellings of a kind, for `tests/full/diff_forms.py`. -/
def ofKind (k : How) : List String := (rows.filter (·.2.2 == k)).map fun (o, a, _) => s!"{o} | {a}"

end Vspa.Machine.Full.Forms
