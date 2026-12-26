/-
From the ops of a driver program to its packed text and certificate (docs/PACK.md): the scheduler
(Pack/Schedule.lean), the packer (Pack/Api.lean) and the certificate of both. A tool: `checkCert` decides.
-/
import VspaModel.Pack.Api
import VspaModel.Pack.Schedule

namespace Vspa.Pack.PackOps
open Vspa Vspa.Backend Vspa.Pack Vspa.Pack.BlockCheck Vspa.Pack.Schedule

/-- Nothing is in flight where a block starts or ends. Then the packer may take the blocks one by one. -/
def quiet (ops : List Op) : Bool := (cut ops.toArray).all fun (B, tl) => Reorder.calm [] B tl.data

structure Packed where
  /-- What the text is made from: the ops in their new order. -/
  ops : List Op
  text : String
  /-- The certificate, for the ops in their old order. -/
  cert : Packing
  /-- Bundles. -/
  size : Nat

/-- The text before packing. Code that jumps to its end is a routine, and gets the `rts` there. -/
def text (name : String) (ops : List Op) : String :=
  let toEnd := ops.any fun | .jmp t | .jmpc _ t | .mvLabel _ t => t == ops.length | _ => false
  "\n".intercalate (["    .section .text", ""] ++ (if toEnd then routine name ops else Mir.programText name ops)) ++ "\n"

/-- The labels of the hardware loops of a text of `ops`: that of the loop's first op and that of the op behind it. -/
def loopLabels (name : String) (ops : List Op) : List (String × String) :=
  ops.zipIdx.filterMap fun (op, i) => match op with | .loopEnd t => some (s!"L_{name}_{t}:", s!"L_{name}_{i + 1}:") | _ => none

/-- `src`, a text with the hardware loops `ends` (`loopLabels`), packed. The packer gets the body of a hardware loop between two labels, that of its first op and
that of the op behind it (a jump past the loop goes there); the marks `loop_begin` and `loop_end` come into its first and its last
bundle afterwards. A `nop` before a `set.loop` has to stay, as the count has to land a bundle early (`BlockCheck.gapOk`): the
packer, which does not know that, gets an `fnop` for it, which it leaves alone. -/
def packLoops (ends : List (String × String)) (src file : String) (land quiet : Bool := false) : Except String String := do
  if ends.isEmpty then return (← packSource src file (land := land) (quiet := quiet)).text
  let has := fun (l m : String) => (l.splitOn m).length > 1
  let ls := (src.splitOn "\n").foldl (fun (o : List String) l =>
    if l.trimAscii.toString == "loop_end;" then o
    else if l.trimAscii.toString.startsWith "set.loop " then match o with
      | b :: r => l :: (if b.trimAscii.toString == "nop;" then "    fnop;" else b) :: r
      | [] => [l]
    else l :: o) []
  for (b, e) in ends do
    if !(ls.any (·.trimAscii.toString == b) && ls.any (·.trimAscii.toString == e)) then throw s!"{file}: no label {b} or {e} for a loop"
  -- every write of a block lands in it: the packer does not see the way back
  let o ← packSource ("\n".intercalate ls.reverse) file (land := true) (quiet := quiet)
  let (begins, marks) := (ends.map (·.1), ends.map (·.2))
  let isBundle := fun (l : String) => let l := l.trimAscii.toString; !l.isEmpty && !l.endsWith ":" && !l.startsWith "." && !l.startsWith "//"
  let (out, _) := (o.text.splitOn "\n").foldl (fun (acc : List String × Bool) l =>
    let t := l.trimAscii.toString
    if t == "fnop;" then ("    nop;" :: acc.1, false)
    else if marks.contains t then
      (l :: (acc.1.takeWhile (!isBundle ·)) ++ (match acc.1.dropWhile (!isBundle ·) with | b :: r => (b ++ " loop_end;") :: r | [] => []), begins.contains t)
    else if begins.contains t then (l :: acc.1, true)
    else if acc.2 && isBundle l then ((l ++ " loop_begin;") :: acc.1, false) else (l :: acc.1, acc.2)) ([], false)
  -- the number of bundles: without it `set.loop` takes that of the loop before (docs/RULES.md, "A loop's extent")
  -- from the last line on: the bundles counted, whether the loop's first is still to come
  let (out, _) := out.foldl (fun (acc : List String × Nat × Bool) l =>
    let (o, k, inside) := acc
    if l.trimAscii.toString.startsWith "set.loop " then (((l.dropEnd 1).toString ++ s!", {k};") :: o, 0, false) else
    let (k, inside) := if has l "loop_end;" then (0, true) else (k, inside)
    (l :: o, if inside && isBundle l then k + 1 else k, inside && !has l "loop_begin;")) ([], 0, false)
  return "\n".intercalate out

/-- `src`, the text of `ops`, packed. -/
def packText (name : String) (ops : List Op) (src file : String) (land quiet : Bool := false) : Except String String :=
  packLoops (loopLabels name ops) src file land quiet

/-- The packed text of the program with the orders `os`. -/
def packAs (name : String) (ops : List Op) (os : Orders) : Except String Packed := do
  let ops' := if os.isEmpty then ops else apply ops os
  let o ← packText name ops' (text name ops') s!"{name}.sx" (quiet := quiet ops')
  let pos ← PackedRun.packedPositions o name ops'
  let bs ← PackedRun.packedBundles o name ops'
  return { ops := ops', text := o, cert := (CertOf.certOf ops'.toArray pos.toArray bs.size, os), size := bs.size }

/-- The orders to use: for each block the one that packs best, its own if none is better. A program in which something is in
flight between blocks keeps its order. -/
def choose (name : String) (ops : List Op) : Except String Orders := do
  if !quiet ops then return []
  let none ← packAs name ops []
  let cands ← [1, 2].mapM fun w => packAs name ops (orders w ops)
  let n := fun (p : Packed) (i : Nat) => ((p.cert.1[i]?).map (·.2.2.1)).getD 0
  let os := (List.range none.cert.1.length).map fun i =>
    (cands.foldl (fun (best : Nat × List (Option Nat)) p => if n p i < best.1 then (n p i, p.cert.2.getD i []) else best)
      (n none i, [])).2
  return if os.all (·.isEmpty) then [] else os

/-- The program scheduled and packed. -/
def packOps (name : String) (ops : List Op) : Except String Packed := do packAs name ops (← choose name ops)

end Vspa.Pack.PackOps
