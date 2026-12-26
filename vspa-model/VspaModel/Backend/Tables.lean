/-
Tables: the statics that a Rattle program reads, as words of the image's data (docs/BACKEND.md). They lie in one block of data memory whose place is
chosen before the program is compiled, so the address of a table is a constant of the code.

UNPROVED: no theorem says that the block holds these words when the program runs, nor that nothing writes there. `Prg.ok` and `Prg.directOn` refuse a program with
tables (Pack/ProgPacked.lean), so every theorem about a whole program has none.
-/
import VspaModel.Backend.Scalar

namespace Vspa.Backend

/-- The words of one table, and their byte address. -/
structure Table where
  addr : Nat
  words : List Word
  deriving Repr, Inhabited, DecidableEq

def Table.end (t : Table) : Nat := t.addr + 4 * t.words.length

namespace Tables

/-- The block, in bytes. This default is the only place that says it; the linker file is made from the first line of `text`. -/
structure Room where
  base : Nat := 0x80
  size : Nat := 0x1000
  deriving Repr, Inhabited

/-- A line of data memory, in bytes. Each table starts at one. -/
def line : Nat := 128

def up (a n : Nat) : Nat := (n + a - 1) / a * a

/-- Little-endian. The last word is filled up. -/
def wordsOf : List Nat → List Word
  | [] => []
  | bs => match bs with
    | a :: b :: c :: d :: r => BitVec.ofNat 32 (a + 256 * b + 65536 * c + 16777216 * d) :: wordsOf r
    | r => [BitVec.ofNat 32 (r.foldr (fun b n => b + 256 * n) 0)]

/-- Each table behind the one before, at a multiple of its alignment. Refused if they need more than the block, which then says how much. -/
def lay (room : Room) (ts : List (Nat × Nat × List Nat)) : Except String (List (Nat × Table)) := do
  if ts.isEmpty then return []
  if room.base % line != 0 || room.base == 0 then throw s!"the block of the tables starts at byte {room.base}: it has to start at a line of {line} bytes, and not at 0"
  let mut at_ := room.base
  let mut out := []
  for (id, align, bytes) in ts do
    let a := up (max line align) at_
    out := out ++ [(id, { addr := a, words := wordsOf bytes })]
    at_ := a + up 4 bytes.length
  if at_ > room.base + room.size then
    throw s!"the tables need {up line (at_ - room.base)} bytes, and their block has {room.size}: give it more room (TABLES=base,size)"
  return out

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- The bytes from `room.base` to the end of the last table's line. -/
def used (room : Room) (ts : List Table) : Nat := up line (ts.foldl (fun n t => max n t.end) room.base - room.base)

/-- The data of the tables, to assemble: one section, which the linker has to put at `room.base` (tests/translation/tables_lcf.py). -/
def text (room : Room) (ts : List Table) : String := Id.run do
  if ts.isEmpty then return ""
  -- the first line is for tables_lcf.py; `.align` counts half-words
  let mut out := s!"// tables: {hex room.base},{hex (used room ts)}\n" ++
    "    .section .rattle_tables, \"a\", @progbits\n    .align 64\n    .global _rattle_tables\n_rattle_tables:\n"
  let mut at_ := room.base
  for t in ts do
    for w in List.replicate ((t.addr - at_) / 4) 0#32 ++ t.words do out := out ++ s!"    .word {hex w.toNat}\n"
    at_ := t.end
  return out

end Tables
end Vspa.Backend
