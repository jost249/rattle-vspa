/-
Is what the linker wrote the text we mean? (docs/ENCODING.md §7b)

`check` takes a linked ELF file and assembly texts. It encodes each routine with our own assembler, puts the addresses of this image
into the relocated fields, and compares the result with the program memory of the image, word by word. So neither the vendor's
assembler nor the linker has to be right for the routines it accepts.

The file's symbol table is only a hint where a routine lies. A wrong address shows as a wrong word, there or at a call: every routine
that a compared one names has to be compared itself. A data symbol has to have the value that the caller gives for it (`vals`).

What is left to trust: the encoding table (tests against vspa2-as, `check_corpus.py`), that this assembler and `Machine.load` read
a text the same way, and that the loader puts the segments of the file where the file says.
-/
import VspaModel.Encode.Asm
import VspaModel.Sx.Preprocess

namespace Vspa.Encode.Image

/-! ## The linked file -/

/-- A loaded segment: address, place in the file, bytes in the file, flags (1: executable), bytes in memory. -/
structure Load where
  vaddr : Nat
  off : Nat
  filesz : Nat
  flags : Nat
  memsz : Nat

structure Elf where
  bytes : ByteArray
  loads : List Load
  /-- The defined global symbols: name, value, size. -/
  syms : Array (String × Nat × Nat)

def rd (b : ByteArray) (o n : Nat) : Except String Nat :=
  if o + n ≤ b.size then .ok ((List.range n).foldl (fun a k => a ||| ((b.get! (o + k)).toNat <<< (8 * k))) 0)
  else .error s!"the file ends before byte {o + n}"

def cstr (b : ByteArray) (o : Nat) : String := Id.run do
  let mut s := ""
  for i in [o : b.size] do
    if b.get! i == 0 then break
    s := s.push (Char.ofNat (b.get! i).toNat)
  return s

def parse (b : ByteArray) : Except String Elf := do
  if (← rd b 0 4) != 0x464c457f || (← rd b 4 2) != 0x0101 then throw "not a little-endian ELF32 file"
  if (← rd b 16 2) != 2 then throw "not a linked file (ET_EXEC)"
  let phoff ← rd b 28 4
  let shoff ← rd b 32 4
  let mut loads := []
  for i in [0 : ← rd b 44 2] do
    let p := phoff + i * (← rd b 42 2)
    if (← rd b p 4) == 1 then
      let l : Load := ⟨← rd b (p + 8) 4, ← rd b (p + 4) 4, ← rd b (p + 16) 4, ← rd b (p + 24) 4, ← rd b (p + 20) 4⟩
      if (← rd b (p + 12) 4) != l.vaddr then throw s!"the segment at {l.vaddr} is loaded to another address than it runs at"
      loads := loads ++ [l]
  let shnum ← rd b 48 2
  let shsize ← rd b 46 2
  let mut syms := #[]
  for i in [0 : shnum] do
    let h := shoff + i * shsize
    if (← rd b (h + 4) 4) != 2 then continue
    let off ← rd b (h + 16) 4
    let strs ← rd b (shoff + (← rd b (h + 24) 4) * shsize + 16) 4
    for k in [0 : (← rd b (h + 20) 4) / 16] do
      let s := off + 16 * k
      -- defined, and global or weak
      if (← rd b (s + 14) 2) != 0 && (← rd b (s + 12) 1) / 16 != 0 then
        syms := syms.push (cstr b (strs + (← rd b s 4)), ← rd b (s + 4) 4, ← rd b (s + 8) 4)
  return { bytes := b, loads, syms }

/-- The address of a symbol. Two symbols of one name: an error. -/
def Elf.addr (e : Elf) (n : String) : Except String Nat :=
  match e.syms.filter (·.1 == n) with
  | #[(_, v, _)] => .ok v
  | #[] => .error s!"no symbol {n} in the image"
  | _ => .error s!"more than one symbol {n} in the image"

/-- The word of the program memory at a byte address, as the loader puts it there. -/
def Elf.word (e : Elf) (a : Nat) : Except String Nat :=
  match e.loads.filter fun l => l.flags % 2 == 1 && l.vaddr < a + 8 && a < l.vaddr + l.filesz with
  | [l] => if l.vaddr ≤ a && a + 8 ≤ l.vaddr + l.filesz then rd e.bytes (l.off + (a - l.vaddr)) 8
      else .error s!"the word at {a} is only partly in a segment"
  | [] => .error s!"no code is loaded at {a}"
  | _ => .error s!"two segments are loaded at {a}"

/-- The data word that is loaded at a byte address. -/
def Elf.dataWord (e : Elf) (a : Nat) : Except String Nat :=
  match e.loads.filter fun l => l.flags % 2 == 0 && l.vaddr ≤ a && a + 4 ≤ l.vaddr + l.filesz with
  | [l] => rd e.bytes (l.off + (a - l.vaddr)) 4
  | [] => .error s!"no data is loaded at {a}"
  | _ => .error s!"two segments are loaded at {a}"

/-- The bytes of code in the image. -/
def Elf.codeSize (e : Elf) : Nat := ((e.loads.filter (·.flags % 2 == 1)).map (·.filesz)).sum

/-! ## The texts -/

/-- A routine of a text: from its label to the next global one, or the end of its section. -/
structure Routine where
  name : String
  file : String
  lo : Nat
  hi : Nat
  sec : SecOut

def readText (file src : String) (defs : Sx.Defines := Sx.predefined 16) : Except String (List Routine) := do
  let r := Sx.preprocess file src defs
  let text := "\n".intercalate (r.lines.toList.map fun (l : Sx.PPLine) => String.ofList l.text)
  let (st, secs) ← assembleFull text
  if let some (ln, s) := st.unsupported[0]? then throw s!"{file}:{ln}: unsupported directive: {s}"
  let mut out := []
  for (n, o) in secs do
    if o.bytes.size == 0 then continue
    let f := (st.attrs.getD n {}).flags
    if f &&& flagX == 0 || f &&& flagIppu != 0 then throw s!"{file}: the section {n} has contents, which are not compared"
    if o.bytes.size % 8 != 0 then throw s!"{file}: {n} is not made of 64-bit words"
    let ls := ((o.marks.labels.toList.filter fun (l, _) => st.globals.contains l).mergeSort fun x y => x.2 ≤ y.2)
    for ((l, a), i) in ls.zipIdx do
      out := out ++ [{ name := l, file, lo := a, hi := ((ls[i + 1]?).map (·.2)).getD o.bytes.size, sec := o }]
  return out

/-! ## The comparison -/

/-- The width of the field that a relocation of this type fills. -/
def field? : Nat → Option Nat
  | 4 | 5 | 9 | 13 => some 19
  | 11 => some 32
  | 8 => some 25
  | _ => none

/-- The words of a routine at the address `base`. `sym`: the byte address of each symbol, and whether it is code. The unit of a
code address is four bytes, in a jump and in `mv g, label` (what `jmp g` takes); that of a data address is two. -/
def place (r : Routine) (base : Nat) (sym : String → Except String (Nat × Bool)) : Except String (List Nat) := do
  let mut ws : Array Nat := #[]
  for i in [0 : (r.hi - r.lo) / 8] do ws := ws.push (← rd r.sec.bytes (r.lo + 8 * i) 8)
  for x in r.sec.relocs do
    if x.offset < r.lo || r.hi ≤ x.offset then continue
    let some w := field? x.type | throw s!"{r.name}: relocation type {x.type}"
    let (s, code) ← match r.sec.marks.labels[x.sym]? with
      | some a => if r.lo ≤ a && a < r.hi then pure (base + (a - r.lo), true) else sym x.sym
      | none => sym x.sym
    if x.type == 8 && !code then throw s!"{r.name}: a jump to {x.sym}, which is no code of the texts"
    -- the assembler's addend is in the unit of a data address there
    if x.type != 8 && code && x.addend != 0 then throw s!"{r.name}: an offset to the code label {x.sym}"
    let d := if code then 4 else 2
    let v := (s : Int) + x.addend
    if v < 0 || v % d != 0 || 2 ^ w ≤ v / d then throw s!"{r.name}: {x.sym} at {s} does not fit its field"
    let i := (x.offset - r.lo) / 8
    let old := ws[i]!
    if (old >>> x.bit) % 2 ^ w != 0 then throw s!"{r.name}: the field for {x.sym} is not empty"
    ws := ws.set! i (old ||| ((v / d).toNat <<< x.bit))
  return ws.toList

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- **The routines `roots`, and all they call, lie in the image as `texts` has them.** `vals`: the half-word addresses that the
data symbols have to have. The answer: each routine with its byte address and size. -/
def check (e : Elf) (texts : List Routine) (roots : List String) (vals : String → Option Nat) :
    Except String (List (String × Nat × Nat)) := do
  let mut todo := roots
  let mut done : List (String × Nat × Nat) := []
  for _ in [0 : texts.length + roots.length + 1] do
    let n :: rest := todo | break
    todo := rest
    let r ← match texts.filter (·.name == n) with
      | [r] => pure r
      | [] => throw s!"{n} is called, and none of the texts has it"
      | _ => throw s!"two texts have {n}"
    let base ← e.addr n
    let sym := fun s => do
      let a ← e.addr s
      if texts.any (·.name == s) then return (a, true)
      match vals s with
      | some v => if a == 2 * v then return (a, false) else throw s!"{s} is {hex (a / 2)} in the image, not {hex v} (half-words)"
      | none => throw s!"{n} uses {s}: no text has it, and it has no value to compare"
    let ws ← place r base sym
    for (w, i) in ws.zipIdx do
      let a := base + 8 * i
      let x ← e.word a
      if x != w then throw s!"{n}: the word at {hex a} is {hex x} in the image, not {hex w}"
    done := done ++ [(n, base, 8 * ws.length)]
    for x in r.sec.relocs do
      if r.lo ≤ x.offset && x.offset < r.hi && texts.any (·.name == x.sym) && !todo.contains x.sym && !done.any (·.1 == x.sym) then
        todo := x.sym :: todo
  if !todo.isEmpty then throw "more routines than texts"
  return done

end Vspa.Encode.Image
