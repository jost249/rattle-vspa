/-
Every spelling that the machine gives a meaning to has a row in `Forms.lean`, and every row has a meaning.
-/
import VspaModel.Machine.Full
import VspaModel.Machine.Forms
import VspaModel.Target.Data

namespace Vspa.Machine.Full.Forms

open Vspa.Timing (splitMnemonic)

/-- Does the machine give `op args` a meaning? -/
def known (op : String) (args : List String) : Bool :=
  let env : Env := fun s => if s == "_data" then some 0x1000 else none
  let code : String → Option Tgt := fun s => if s == "_code" then some (.loc 0 0) else none
  -- of the control registers the machine takes 4, 15, 22 and 24 only
  let args := if op == "set.creg" && args.head? == some "5" then "24" :: args.tail else args
  -- the modes that write two registers take an even one
  let args := if ["ld.l2h_h2l", "ld.h2l_l2h"].contains op && args == ["R1"] then ["R2"] else args
  match decodeS env code { mnemonic := op, operands := args } with
  | .base (.unsupported _) => false
  | _ => true

/-- `set.Smode` with up to three of six items, in every order and with repetitions (258 lines): these are the ones that the assembler takes (2026-12-25). -/
def smodeLines : List (List String) :=
  let i := ["s0conj", "s0chs", "s0abs", "s0straight", "s1real1", "s2straight"]
  let more (l : List (List String)) := i.flatMap fun x => l.map (x :: ·)
  let one := i.map ([·])
  one ++ more one ++ more (more one)

theorem smode_order : smodeLines.filter Timing.smodeOrder =
    [["s0abs"], ["s0straight"], ["s1real1"], ["s2straight"], ["s0conj", "s0abs"], ["s0conj", "s0straight"], ["s0chs", "s0abs"], ["s0chs", "s0straight"],
     ["s0abs", "s1real1"], ["s0abs", "s2straight"], ["s0straight", "s1real1"], ["s0straight", "s2straight"], ["s1real1", "s2straight"],
     ["s0conj", "s0chs", "s0abs"], ["s0conj", "s0chs", "s0straight"], ["s0conj", "s0abs", "s1real1"], ["s0conj", "s0abs", "s2straight"],
     ["s0conj", "s0straight", "s1real1"], ["s0conj", "s0straight", "s2straight"], ["s0chs", "s0abs", "s1real1"], ["s0chs", "s0abs", "s2straight"],
     ["s0chs", "s0straight", "s1real1"], ["s0chs", "s0straight", "s2straight"], ["s0abs", "s1real1", "s2straight"], ["s0straight", "s1real1", "s2straight"]] := by
  decide +kernel

/-- The operand classes that a spelling with three operands is tried with. -/
def classes3 : List (String × String) :=
  classes.filter fun c => ["g", "a", "sp", "n", "s", "[a]+n", "[a+n]", "[g]", "rS0", "normal", "[rV]"].contains c.1

/-- Every op of the assembler with up to three operands of every class, as far as the machine knows it. -/
def accepted : List String := Id.run do
  let mut ops : Std.HashSet String := {}
  for f in Target.asmForms do
    let (stem, sfx) := splitMnemonic f.mnemonic
    ops := ops.insert (".".intercalate (stem :: sfx))
  let mut out := []
  for op in ops.toList do
    unless anyOperands.contains op do
      if known op [] then out := s!"{op} | " :: out
      for (a, x) in classes do
        if known op [x] then out := s!"{op} | {a}" :: out
        for (b, y) in classes do
          if known op [x, y] then out := s!"{op} | {a}, {b}" :: out
      for (a, x) in classes3 do
        for (b, y) in classes3 do
          for (c, z) in classes3 do
            if known op [x, y, z] then out := s!"{op} | {a}, {b}, {c}" :: out
  return out

/-- Spellings without a row, and rows that mean nothing to the machine or to the assembler (then the row is wrong or superfluous). -/
def missing : List String × List String :=
  let acc := accepted
  let tab := rows.map fun (o, a, _) => s!"{o} | {a}"
  let accS : Std.HashSet String := .ofList acc
  let tabS : Std.HashSet String := .ofList tab
  (acc.filter (!tabS.contains ·), tab.filter (!accS.contains ·))

/-- info: ([], []) -/
#guard_msgs in #eval missing

end Vspa.Machine.Full.Forms
