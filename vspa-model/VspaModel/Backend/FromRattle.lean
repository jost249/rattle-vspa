/-
Rattle MIR, as the front end (stage0) gives it, to the driver's MIR (`Backend/Mir.lean`): the
milestone route of docs/BACKEND.md. UNPROVED: this translation has no theorem. The MIR is the
reference front end's, for the target its folder names (`Target`): `vspa2` (32-bit pointers), or
`x86_64` for MIR made before the front end had `vspa2`.

Only a checked subset is taken. Anything else is refused with the function's name and the
reason, never stubbed:
- no generic parameter named in a body (a generic function, such as `drop` of a `&mut` slice, is
  compiled once for all instances); every parameter, mentioned local and result is `u32`, `i32`,
  `bool`, `()`, or a narrow integer (`u16`, `i16`, `u8`, `i8`: `Ty32`);
- operands are locals or constants;
- rvalues:
  - copies, and `bit_and`, `bit_or`, `bit_xor`, `not`;
  - `add`, `sub`, `mul` in `wrapping` mode;
  - `shl` and `shr` in `wrapping` mode (the VSPA takes the amount modulo 32, as MIR's `wrapping`
    does at 32 bits);
  - `eq`, `ne`, `lt`, `le`, `gt`, `ge`;
  - `truncating_cast` and `bit_cast` among the 32-bit types;
- checked operators, which get MIR's check and panic (`Stmt.abort`) when it fails:
  - `add`, `sub` and `mul` in `strict` mode, for `u32` and `i32`;
  - `neg` (it has no mode, and is exact);
  - `div` and `rem` of `u32`, which fault on a zero divisor;
  - `shl` and `shr` in `strict` mode, which fault for an amount of 32 or more;
  - `cast` between `u32` and `i32`, which faults when the top bit is set (`cast` never changes
    the number);
  - `i32` `div` and `rem` are refused, as is any other mode (`saturating`);
- statements:
  - `assign`, and calls of non-generic functions of the program;
  - `cond`, `switch`, `block`, `loop`, `exit`, `return`, `label`;
  - `abort`, which panics;
  - `unreachable`, which gives no code (undefined behaviour if reached);
- pointers (`&T`, `NonNull`, raw pointers) as 32-bit Rattle byte addresses: loads and stores of
  a word type through `*p`, `(*p)[i]` of an array of words (address `p + 4 i`, after a check
  `i < N` that panics: MIR leaves an index out of range undefined), and `address_of` of such
  places; no arithmetic on them;
- `usize` has 32 bits. For `vspa2` MIR that is the MIR's own width, and `usize` is taken
  exactly as `u32`. For `x86_64` MIR, whose `usize` has 64 bits, it is a DELIBERATE DEVIATION:
  the result may differ from that MIR only by panicking, so `usize` `add`/`sub`/`mul` are
  checked in every mode, `shl`, `not` and `bit_cast` are refused, and so is `shr` unless it is
  `strict` or by a constant below 32; `i32 → usize` panics on a negative value;
- arrays of words, and arrays of such arrays, on the stack: `with_storage p τ body` is a run
  of frame words and `p` its address (`Mir.Rvalue.addrOf`; from 32 words on, aligned to a line
  of 128 bytes, as the kernels want), which may go anywhere (to a kernel, say). `(*p)[i]` of an
  array of arrays is an address only (stride: the element's words), `(*p)[i][j]` a word;
- a struct whose only field is an array of words is that array, at the struct's alignment (`unwrapArrays`):
  `#[repr(C, align(128))] struct Line { words: [u32; 32] }`, 4096 for a page, and arrays of such structs.
  A struct that would need padding behind the array is refused. An array value in a local
  is never in registers: a pair `a := [x; n]` / `a := *q` right before its one use is a fill
  or copy loop into the target (`arrayValue`), any other array local has a block of frame
  words, and its assignments, stores and returns are fill, tile or copy loops, or a store for each
  element of `[x, y, …]` (`arrayStmt`). With
  `fuse` (on by default), a filled temporary moved into a variable is filled into the variable
  directly (`fuseTemps`). A
  function whose result is an array writes it to the address in a hidden last parameter;
- structs and enums as values (docs/BACKEND.md): one local per word, nested ones counted
  flat (`Shape`). An enum is its variant's number, then as many words as its largest variant
  has. They are built, copied, read by field (`extract`), matched (`variant_at`, `switch`) and passed as words; a result of more than one word
  goes to the address in a hidden last parameter;
- structs and enums, nested ones too, behind references and pointers (docs/BACKEND.md,
  §11.13): fields and tags where Rattle's own layout puts them (`arrangementOf`). `with_storage`
  memory of such a type, or of a word, whose address is used is a run of frame words. Such a
  value may not reach a foreign function or C (`structEscapes`);
- calls of foreign functions (`extern "C"`, `<id>.foreign`): `callC` of the proved kernel of
  that symbol (`knownForeign`), the declaration's pointer and integer parameters checked
  against it (`foreignOf`); any other symbol is refused;
- `with_storage p τ body` with loads and stores through `*p` only. The reference front end gives
  every variable such storage. As `p` never escapes (any other use of it is refused), its memory
  becomes a fresh local.

At 32 bits these operators are exact: MIR's value of a `u32`/`i32` is its 32-bit pattern, and a
`bool` is 0 or 1.
-/
import VspaModel.Backend.AnttTerm
import VspaModel.Backend.Mir

namespace Vspa.Backend.FromRattle

open Vspa.Backend Vspa.Backend.Mir Vspa.Backend.Antt

/-- The target the front end made the MIR for (`target` in the MIR folder, from stage0's
`WORK/target`). -/
inductive Target where
  /-- 64-bit `usize`: taken at 32 bits only where the result can differ just by panicking. -/
  | x86_64
  /-- 32-bit `usize` (`pointer_size = bits32`): taken exactly. -/
  | vspa2
  deriving BEq, Repr, Inhabited

def Target.parse (s : String) : Except String Target :=
  match s.trimAscii.toString with
  | "x86_64" => pure .x86_64
  | "vspa2" => pure .vspa2
  | other => throw s!"no target {other} (x86_64 or vspa2)"

/-! ### Foreign functions (`extern "C"`) -/

/-- The C functions a foreign call may go to: the kernels with a proved `KernelSpec` whose
meaning the interpreter knows. A symbol outside this list, and outside the project's own one (`foreignOf`), is refused. -/
def knownForeign : List Foreign := [Mir.sumLo2, Mir.bitrev, Mir.copy, Mir.vecAdd, Mir.vecMul]

/-- `<id>.foreign`, `some record {symbol = …; parameters = …; result = R}` as `antt nf` prints
it, checked against the kernel of that symbol: each `c_pointer` must be a pointer argument of the
kernel and each 32-bit `c_value` an integer one, in order (so the pointer and integer counts are
its `KernelSpec`'s `nA` and `nG`), and the result `c_unit` (exactly for a kernel without a result,
`Foreign.result`) or a 32-bit value. `own`: routines with a proof in another project (`OwnKernel`). -/
def foreignOf (t : Antt.T) (own : List Foreign := []) : Except String Foreign := do
  let r ← match t.name, t.args with
    | "some", [r] => pure r
    | _, _ => throw s!"no foreign function: {t}"
  let sym ← match r.field "symbol" with
    | some (.list cs) => cs.mapM fun c => match c with
      | .num n => if 0 < n && n < 128 then pure (Char.ofNat n) else throw s!"symbol character {n}"
      | _ => throw "symbol"
    | _ => throw "the record has no symbol"
  let sym := String.ofList sym
  let word (τ : Antt.T) : Except String Unit :=
    match τ.name, τ.args with
    -- no narrow integer: whether the caller or the callee extends one is not settled
    | "int", [i] => if ["u32", "i32"].contains i.name then pure ()
        else throw s!"{sym}: a C value of type {i} is outside the subset"
    | "bool", [] => pure ()
    | _, _ => throw s!"{sym}: a C value of type {τ} is outside the subset"
  let kind (p : Antt.T) : Except String CArg :=
    match p.name, p.args with
    | "c_pointer", [_] => pure .ptr
    | "c_value", [τ] => do word τ; pure .int
    | _, _ => throw s!"{sym}: the parameter {p} is outside the subset"
  let kinds ← match r.field "parameters" with
    | some (.list ps) => ps.mapM kind
    | _ => throw s!"{sym}: no parameters"
  let result ← match r.field "result" with
  | some res => match res.name, res.args with
    | "c_unit", [] => pure false
    | "c_value", [τ] => do word τ; pure true
    | "c_pointer", [_] => pure true
    | _, _ => throw s!"{sym}: the result {res} is outside the subset"
  | none => throw s!"{sym}: no result"
  let some g := (knownForeign ++ own).find? (·.sym == sym)
    | throw s!"the C function {sym} has no proved KernelSpec here (refused)"
  if g.kinds != kinds then
    throw s!"{sym}: the declaration's pointer and integer parameters ({repr kinds}) are not the kernel's ({repr g.kinds})"
  if g.result != result then
    throw s!"{sym}: the declaration {if result then "has" else "has no"} result, the kernel {if g.result then "has one" else "has none"}"
  return g

/-- The types of the subset, each a 32-bit word in a local. -/
inductive Ty32 where
  | u32 | i32 | bool | unit
  /-- Narrow integers: a local holds the 32-bit word of the same number (`u16` with zeros above it, `i16` with
  its sign), memory a half-word, and for `u8` and `i8` a byte. A store of a byte reads the half-word, changes the byte and
  writes the half-word back: no M4 and no DMA may write the other byte meanwhile. -/
  | u16 | i16 | u8 | i8
  /-- A reference or `NonNull`: a Rattle byte address in a word. -/
  | ptr
  /-- `usize`, at 32 bits: the MIR's own width for `vspa2`, a deviation for `x86_64` (see `ty`). -/
  | usize
  deriving BEq, Repr, Inhabited

abbrev M := Except String

def ty (t : T) : M Ty32 :=
  match t.name, t.args with
  | "int", [i] => match i.name with
    | "u32" => pure .u32
    | "i32" => pure .i32
    | "u16" => pure .u16
    | "i16" => pure .i16
    | "u8" => pure .u8
    | "i8" => pure .i8
    | other => throw s!"the type {other} is outside the subset (u32, i32, u16, i16, u8, i8, bool, ())"
  | "bool", [] => pure .bool
  | "unit", [] => pure .unit
  | "non_null", [] | "raw_pointer", [] => pure .ptr
  -- 32 bits. For x86_64 MIR, whose `usize` has 64, the rules for that deviation are in `rvalue`
  -- (`Cx.narrow`). Constants of 2³² or more are refused (`operand`).
  | "usize", [] => pure .usize
  | _, _ => throw s!"the type {t} is outside the subset (u32, i32, bool, ())"

/-- The width of a word of the type in memory. -/
def Ty32.width : Ty32 → Width
  | .bool | .u8 | .i8 => .bits8
  | .u16 | .i16 => .bits16
  | _ => .bits32

def Ty32.isNarrow : Ty32 → Bool
  | .u16 | .i16 | .u8 | .i8 => true
  | _ => false

/-- The bits of a narrow integer. -/
def Ty32.bits : Ty32 → Nat
  | .u8 | .i8 => 8
  | _ => 16

def Ty32.isSigned : Ty32 → Bool
  | .i16 | .i8 | .i32 => true
  | _ => false

/-- The word 2^n. -/
def pow2 (n : Nat) : Word := BitVec.ofNat 32 (2 ^ n)

def num (t : T) : M Nat := match t with
  | .num n => pure n
  | _ => throw s!"expected a number, found {t}"

/-- The program's functions by id: the name each is compiled under. -/
abbrev Names := List (Nat × String)

/-- The names of the functions `fns` (id, name), each its own: calls find a function by its name, so two of the same name would both run the first
one's code. Those that share a name (`wrapping_add` of `u8` and of `u32`: one path in Rattle) get a number after it, in the order of the list. None
keeps the plain name, so that nobody who asks for it (`make prog ENTRY=`) gets one of them by chance. -/
def uniqueNames (fns : List (Nat × String)) : Names :=
  let all := fns.map (·.2)
  fns.zipIdx.map fun ((id, name), i) =>
    if all.count name ≤ 1 then (id, name) else
    let free := (List.range (2 * all.length)).map (fun k => s!"{name}_{k + 1}") |>.filter (!all.contains ·)
    (id, free.getD ((all.take i).count name) name)

/-- `uniqueNames` for the functions of a MIR folder: the ids of the foreign ones, which are not compiled, keep their names. -/
def namesOf (foreigns : List Nat) (fns : List (Nat × String)) : Names :=
  let (own, other) := fns.partition fun (id, _) => !foreigns.contains id
  uniqueNames own ++ other

/-- For each impl the program's MIR names (`impl_term id _`): its methods' function ids, in
order (`Impl.methods`, from `Whole.declarations.impls id`). -/
abbrev Impls := List (Nat × List Nat)

/-- An impl, `some record { … methods = (fid, terms) ∷ … }` as `antt nf` prints it: its methods'
function ids. -/
def implMethods (t : T) : M (List Nat) := do
  let r ← match t.name, t.args with
    | "some", [r] => pure r
    | _, _ => throw s!"no impl: {t}"
  match r.field "methods" with
  | some (.list ms) => ms.mapM fun m => match m.name, m.args with
    | "tuple", [.num f, _] => pure f
    | _, _ => throw s!"a method that is not (function, terms): {m}"
  | _ => throw "the impl has no methods list"

/-- A generic function's index space: Rattle numbers its generic parameters first, then the
terms, so `generic k`, `known k`, `const_value k` and the indices in `array_term` name the
parameter `k` for `k < parameter_count` and the term `k − parameter_count` after. The lookups go
through this list: the parameters as placeholders that match no term shape, then the terms. -/
def genericIndex (pc : Nat) (terms : List T) : List T :=
  List.replicate pc (.app "generic_parameter" []) ++ terms

/-- The generic parameters (indices below `pc`) a function's MIR mentions: none in a body the
backend can compile, as it compiles one body for all instances. -/
partial def paramUses (pc : Nat) : T → List Nat
  | .app h as =>
    let here := match (T.app h as).name, as with
      | "generic", [.num k] | "known", [.num k] | "const_value", [.num k] =>
        if k < pc then [k] else []
      | "array_term", [.num e, .num n] => [e, n].filter (· < pc)
      | _, _ => []
    here ++ as.flatMap (paramUses pc)
  | .record fs => fs.flatMap fun (k, v) => if k == "generics" then [] else paramUses pc v
  | .list xs => xs.flatMap (paramUses pc)
  | _ => []

/-- The function a method call through a known impl goes to: `method (known k) trait index []`,
where the caller's term `k` is `impl_term id _`, calls method `index` of impl `id` (as the
bootstrap's `known_callee` does). Its own generic arguments must be none. -/
def methodCallee (impls : Impls) (terms : List T) (f : T) : Option Nat :=
  match f.name, f.args with
  | "method", [w, _, .num index, .list []] => match w.name, w.args with
    | "known", [.num k] => match terms[k]? with
      | some tm => match tm.name, tm.args with
        | "impl_term", [.num id, _] => (impls.lookup id).bind (·[index]?)
        | _, _ => none
      | none => none
    | _, _ => none
  | _, _ => none

/-- What the translation of a body knows: the callees' names, the locals' types, and for each
pointer that `with_storage` made, the local that stands for its memory. -/
structure Cx where
  /-- The foreign functions the program calls, by id: the kernel each call goes to. -/
  foreigns : List (Nat × Foreign) := []
  /-- The MIR's target: `x86_64` narrows `usize` from 64 bits (`Cx.narrow`). -/
  target : Target := .x86_64
  names : Names
  impls : Impls := []
  /-- The struct types the MIR names (`named_term id _`): their definitions. -/
  types : List (Nat × T) := []
  tys : List T
  storage : List (Nat × Nat)
  /-- How many words each `with_storage` memory holds (more than one for a struct). -/
  slotWidth : List (Nat × Nat) := []
  /-- The locals of a struct type: the locals of their words (the first is the local itself). -/
  wide : List (Nat × List Nat) := []
  /-- The `with_storage` memories (a struct of words, or one word) whose address is used: they
  are runs of frame words, as arrays are, and their pointer an ordinary one (`function`). -/
  framed : List Nat := []
  /-- The function's terms (`Generics.terms`), which `generic k` types name. -/
  terms : List T := []
  /-- `slotAddrs` passed: an address of `with_storage` memory reaches only calls that never read
  it. -/
  deadAddr : Bool := false
  /-- Array values in locals that live in the frame (`arrayBlocks`): local → (the local whose
  frame word is the array's first word, its words). -/
  blocks : List (Nat × (Nat × Nat)) := []
  /-- The array locals that `arrayValue` takes as pairs (`fusedLocals`): they need no block. -/
  fused : List Nat := []
  /-- A function whose result is an array of words: the local of the hidden last parameter, the
  address the result goes to, and the result's words. -/
  outPtr : Option (Nat × Nat) := none
  /-- The pointers of the body's `with_storage` arrays that are never assigned (`copyEnds`). -/
  stArrays : List Nat := []
  /-- The locals that hold a pointer parameter and nothing else (`copyEnds`). -/
  inputs : List Nat := []
  /-- The caller answers for a proof of the program (docs/BACKEND.md): no check of `strict` operators,
  casts and array indices, which are faults in Rattle's semantics that a proved program never has. -/
  specialized : Bool := false
  /-- The `with_storage` memories whose type asks for more than 4 bytes of alignment (`unwrapArrays`). -/
  aligns : List (Nat × Nat) := []
  /-- The byte address of each static that can be read as a table (Statics.lean), or why it cannot. -/
  statics : List (Nat × Except String Nat) := []

/-- Whether `usize` is narrowed from the MIR's 64 bits (x86_64 MIR), so that its operators may
differ from MIR only by panicking. -/
def Cx.narrow (c : Cx) : Bool := c.target == .x86_64

/-- A type with its `generic k` parts looked up in the terms: `type_term τ` is `τ`, and
`array_term e n` with `const_term n` is `array e n`. Fuel bounds the depth. -/
def Cx.resolve (c : Cx) : Nat → T → T
  | 0, t => t
  | f + 1, t =>
    match t.name, t.args with
    | "generic", [.num k] =>
      match c.terms[k]? with
      | some tm => match tm.name, tm.args with
        | "type_term", [τ] => c.resolve f τ
        | "array_term", [.num e, .num n] =>
          match c.terms[n]? with
          | some (.app h [.num len]) =>
            if (h.splitOn ".").getLast! == "const_term" then
              .app "array" [c.resolve f (.app "generic" [.num e]), .num len]
            else t
          | _ => t
        | _, _ => t
      | none => t
    | _, _ => t

/-! ### Structs and enums as words -/

/-- What a type's term numbers mean: its own terms (`genericIndex`) and, for a named type, its
arguments, each a term number where the type is named. -/
inductive Env where
  | mk (terms : List T) (args : List (Env × Nat))

instance : Inhabited Env := ⟨.mk [] []⟩

/-- What a named type says of its layout (`Repr`, `RattleLanguage/Syntax.antt`). -/
structure TypeRepr where
  /-- For each variant, its field numbers in their order in memory (`[]`: by number). -/
  orders : List (List Nat) := []
  align : Nat := 1
  /-- No tag type and no `valid` range. -/
  plain : Bool := true
  /-- The type's niche is not for others' tags (`hides_niche`). -/
  hides : Bool := false

/-- A type as the backend sees it: a word, or a struct or an enum of such types. -/
inductive Shape where
  /-- `nonNull`: a reference, which is never 0. -/
  | word (k : Ty32) (nonNull : Bool := false)
  /-- A named type of one variant. -/
  | struct (id : Nat) (repr : TypeRepr) (fields : List Shape)
  /-- A named type of two variants or more; or of none, such as the result `!` of a function that
  never returns (one word that nothing ever reads). -/
  | enum (id : Nat) (repr : TypeRepr) (variants : List (List Shape))

instance : Inhabited Shape := ⟨.word .u32⟩

/-- The shape of type `τ`. -/
partial def shapeOf (types : List (Nat × T)) (env : Env) (fuel : Nat) (τ : T) : M Shape := do
  if fuel == 0 then throw s!"the type {τ} nests too deeply"
  let ("generic", [.num k]) := (τ.name, τ.args) | return .word (← ty τ) (τ.name == "non_null")
  let .mk terms args := env
  if let some (e, k') := args[k]? then return ← shapeOf types e (fuel - 1) (.app "generic" [.num k'])
  let some tm := terms[k]? | return .word (← ty τ) (τ.name == "non_null")
  match tm.name, tm.args with
  | "type_term", [τ'] => shapeOf types env (fuel - 1) τ'
  | "named_term", [.num id, .list as] =>
    let some d := types.lookup id | throw s!"the type {id} has no definition here"
    let ("some", [d]) := (d.name, d.args) | throw s!"the type {id} has no definition"
    let some g := d.field "generics" | throw "generics"
    let some (.num pc) := g.field "parameter_count" | throw "generics"
    if pc != as.length then throw s!"the type {id} has {pc} parameters, not {as.length}"
    let own ← match g.field "terms" with
      | some (.list xs) => pure (genericIndex pc xs)
      | _ => throw "terms"
    let inner := Env.mk own (← as.mapM fun a => do pure (env, ← num a))
    let fieldsOf := fun (v : T) => match v with
      | .list fs => fs.mapM (shapeOf types inner (fuel - 1))
      | _ => throw s!"a variant of the type {id} is no list of fields"
    let some repr := d.field "repr" | throw s!"the type {id} has no repr"
    let orders ← match repr.field "orders" with
      | some (.list os) => os.mapM fun o => match o with
        | .list ns => ns.mapM num
        | _ => throw s!"the field orders of {id}"
      | _ => throw s!"the field orders of {id}"
    let some (.num align) := repr.field "align" | throw s!"the repr of {id}"
    let isNone := fun (k : String) => (repr.field k).map (·.name) == some "none"
    let some hides := d.field "hides_niche" | throw s!"the type {id} has no hides_niche"
    let r : TypeRepr := { orders, align, plain := isNone "tag" && isNone "valid",
                          hides := hides.name != "false" }
    match d.field "variants" with
    | some (.list [v]) => return .struct id r (← fieldsOf v)
    -- an enum (docs/BACKEND.md)
    | some (.list vs) =>
      match repr.field "discriminants" with
      | some (.list []) => pure ()
      | _ => throw s!"the enum {id} has explicit discriminants, outside the subset"
      return .enum id r (← vs.mapM fieldsOf)
    | _ => throw s!"the type {id} is not a struct or an enum"
  | _, _ => return .word (← ty τ) (τ.name == "non_null")

/-- The words of a value, in the backend's own order for locals: a struct's fields by number, each
with its words; an enum's variant number, then as many words as its largest variant has. An
enum's payload word counts as a pointer if some variant has one there. -/
partial def Shape.words : Shape → List Ty32
  | .word k _ => [k]
  | .struct _ _ fs => fs.flatMap Shape.words
  | .enum _ _ vs =>
    let wss := vs.map (·.flatMap Shape.words)
    .u32 :: (List.range ((wss.map List.length).foldl max 0)).map fun i =>
      if wss.any fun ws => ws[i]? == some .ptr then .ptr else .u32

/-- Field `f` of variant `v`: its first word, and its shape. -/
def Shape.part (s : Shape) (v f : Nat) : M (Nat × Shape) := do
  let (first, fs) ← match s with
    | .struct id _ fs => if v == 0 then pure (0, fs) else throw s!"variant {v} of the struct {id}"
    | .enum id _ vs => match vs[v]? with
      | some fs => pure (1, fs)
      | none => throw s!"variant {v} of the enum {id}"
    | .word .. => throw s!"a field of a word"
  match fs[f]? with
  | some t => pure (first + ((fs.take f).map (·.words.length)).sum, t)
  | none => throw s!"field {f} of {fs.length}"

/-! ### Layout in memory

Rattle's rule, `arrangement_of` (`rattle/logic/semantics/language/src/Layout/Rules.antt`), for
`vspa2` and types without uninhabited parts, explicit discriminants or tag types: a part's names
here are the rule's. `tests/backend/layout` compares the two. -/

/-- Numbers that `size` bytes from byte `at_` on never hold: `count` of them from `first` on. -/
structure Niche where
  at_ : Nat := 0
  size : Nat := 0
  first : Nat := 0
  count : Nat := 0
  deriving BEq

structure Extent where
  size : Nat
  align : Nat
  niche : Niche := {}
  deriving BEq

/-- Where a named type's parts lie: the fields' byte offsets, by variant and field number; the
tag's bytes; each variant's tag; the variant that any other tag value means. -/
structure Arrangement where
  extent : Extent
  offsets : List (List Nat)
  tagAt : Nat := 0
  tagSize : Nat := 0
  tags : List (Option Nat) := []
  untagged : Option Nat := none

def roundUp (n align : Nat) : Nat := n + (align - n % align) % align

/-- `place_in_order`: the offsets by field number, from `start` on, and the end of the last. -/
def placeFields (order : List Nat) (start : Nat) (es : List Extent) : List Nat × Nat :=
  let order := if order.isEmpty then List.range es.length else order
  let (at_, stop) := order.foldl (fun (at_, stop) f =>
    let e := es.getD f { size := 0, align := 1 }
    let o := roundUp stop e.align
    (at_ ++ [(f, o)], o + e.size)) (([] : List (Nat × Nat)), start)
  ((List.range es.length).map fun f => (at_.lookup f).getD 0, stop)

/-- `last_best`: the last item with the highest score. -/
def lastBest {α : Type} (score : α → Nat) (xs : List α) : Option α :=
  xs.foldl (fun best x => match best with
    | some b => if score x < score b then some b else some x
    | none => some x) none

def bestNiche (size : Nat) (ns : List Niche) : Niche :=
  let most := (ns.map (·.count)).foldl max 0
  let equals := ns.filter fun g => !(g.count < max 1 most)
  match lastBest (fun g : Niche => size - g.at_) equals, lastBest (fun g : Niche => g.at_) equals with
  | some first, some last =>
    if 0 < first.at_ && size - (first.at_ + first.size) < last.at_ then last else first
  | first, _ => first.getD {}

/-- `takes_the_end`: whether tags come from a niche's end. -/
def takesTheEnd (g : Niche) (wanted : Nat) : Bool :=
  let count := 256 ^ g.size
  let firstValid := (g.first + g.count) % count
  let lastValid := (g.first + count - 1) % count
  let fromZero := fun (n : Nat) => min (n % count) (count - n % count)
  if wanted == 1 && !(firstValid == 0 && lastValid == 1) then
    fromZero (g.first + g.count - 1) ≤ fromZero g.first
  else firstValid ≤ lastValid &&
    (if firstValid + lastValid < count then wanted ≤ firstValid else count < lastValid + wanted)

/-- `arrangement_of vspa2`, where every type has values and discriminants are the variants'
numbers. -/
def arrangementOf (orders : List (List Nat)) (align : Nat) (variants : List (List Extent)) :
    Arrangement :=
  let orderOf := fun (v : Nat) => orders.getD v []
  -- each variant as a struct: its size, alignment and niche
  let cases : List (Nat × List Extent × Extent) := variants.zipIdx.map fun ((es, v) : List Extent × Nat) =>
    let (os, stop) := placeFields (orderOf v) 0 es
    let al := (es.map (·.align)).foldl max (max 1 align)
    let size := roundUp stop al
    (v, es, ({ size, align := al, niche := bestNiche size ((os.zip es).map fun (o, e) =>
      { e.niche with at_ := o + e.niche.at_ }) } : Extent))
  let al := (cases.map (·.2.2.align)).foldl max 1
  let offsets := fun (start : Nat → Nat) =>
    cases.map fun ((v, es, _) : Nat × List Extent × Extent) => (placeFields (orderOf v) (start v) es).1
  if variants.length ≤ 1 then
    { extent := { size := roundUp ((cases.map (·.2.2.size)).foldl max 0) al, align := al
                  niche := ((cases.head?).map (·.2.2.niche)).getD {} }
      offsets := offsets fun _ => 0, tags := cases.map fun _ => none
      untagged := (cases.head?).map (·.1) }
  else
    let n := variants.length
    -- the tag in front, widened over padding that would follow
    let firstAlign := cases.map fun (v, es, _) =>
      let es := if (orderOf v).isEmpty then es else (orderOf v).filterMap (es[·]?)
      ((es.find? fun e => !(e.size == 0 && e.align == 1)).map (·.align)).getD 32
    let room := firstAlign.foldl min 32
    let narrow := if n ≤ 256 then 1 else if n ≤ 65536 then 2 else 4
    let ts := if room ≤ 8 then max narrow room else narrow
    let tagAl := max ts al
    let plain : Arrangement :=
      let stop := (cases.map fun (v, es, _) => (placeFields (orderOf v) ts es).2).foldl max ts
      { extent := { size := roundUp stop tagAl, align := tagAl
                    niche := { at_ := 0, size := ts, first := n % 256 ^ ts, count := 256 ^ ts - n } }
        offsets := offsets fun _ => ts, tagAt := 0, tagSize := ts
        tags := cases.map fun (v, _) => some v }
    -- or in a niche of the largest variant
    let other : Option Arrangement := (lastBest (fun c => c.2.2.size) cases).bind fun (host, _, he) =>
      let g := he.niche
      let guests := (cases.map (·.1)).filter (· != host)
      let lowest := guests.foldl min n
      let wanted := guests.foldl max 0 + 1 - lowest
      let left := g.count - wanted
      let atEnd := takesTheEnd g wanted
      let firstTag := g.first + (if atEnd then left else 0)
      let size := roundUp he.size al
      let start := fun (v : Nat) (e : Extent) =>
        if v == host || e.size ≤ g.at_ then 0 else roundUp (g.at_ + g.size) e.align
      if !(wanted ≤ g.count && cases.all fun (v, _, e) => start v e + e.size ≤ size) then none
      else some
        { extent := { size, align := al, niche :=
            { g with first := g.first + (if atEnd then 0 else wanted), count := left } }
          offsets := offsets fun v => (cases.lookup v).elim 0 fun (_, e) => start v e
          tagAt := g.at_, tagSize := g.size
          tags := cases.map fun (v, _) =>
            if v == host then none else some ((firstTag + v - lowest) % 256 ^ g.size)
          untagged := some host }
    match other with
    | some o =>
      if o.extent.size < plain.extent.size || (o.extent.size == plain.extent.size &&
          plain.extent.niche.count < o.extent.niche.count) then o else plain
    | none => plain

mutual
/-- The size, alignment and niche of a type in memory (`vspa2`). -/
partial def Shape.extent : Shape → M Extent
  | .word .unit _ => pure { size := 0, align := 1 }
  | .word .bool _ => pure { size := 1, align := 1, niche := { size := 1, first := 2, count := 254 } }
  | .word .u16 _ | .word .i16 _ => pure { size := 2, align := 2 }
  | .word .u8 _ | .word .i8 _ => pure { size := 1, align := 1 }
  | .word _ nonNull => pure { size := 4, align := 4
                              niche := { size := 4, count := if nonNull then 1 else 0 } }
  | .struct id r fs => do
    let e := (← (Shape.struct id r fs).arrangement).extent
    pure (if r.hides then { e with niche := {} } else e)
  | .enum id r vs => do
    let e := (← (Shape.enum id r vs).arrangement).extent
    pure (if r.hides then { e with niche := {} } else e)

/-- Where the parts of a struct or an enum lie in memory. -/
partial def Shape.arrangement (s : Shape) : M Arrangement := do
  let (id, r, vs) ← match s with
    | .word .. => throw "a word has no parts"
    | .struct id r fs => pure (id, r, [fs])
    | .enum id r vs => pure (id, r, vs)
  if vs.isEmpty then throw s!"the type {id} in memory: it has no values"
  if !r.plain then throw s!"the type {id} in memory: a tag type or a valid range is outside the subset"
  if r.align > 4 then throw s!"the type {id} in memory: alignment {r.align} is outside the subset"
  for (o, fs) in r.orders.zip vs do
    if !o.isEmpty && (o.length != fs.length || !(List.range fs.length).all o.contains) then
      throw s!"the type {id}: {o} is no order of its {fs.length} fields"
  return arrangementOf r.orders r.align (← vs.mapM (·.mapM Shape.extent))
end

def widthOf (bytes : Nat) : M Width := match bytes with
  | 1 => pure .bits8
  | 2 => pure .bits16
  | 4 => pure .bits32
  | n => throw s!"{n} bytes at once in memory"

/-- The address `q + off`, with the code that puts it in `t` where `off` is not 0. -/
def addrAt (q off t : Nat) : List Stmt × Operand :=
  if off == 0 then ([], .loc q)
  else ([.assign t (.binary .add (.loc q) (.const (BitVec.ofNat 32 off)))], .loc t)

/-- The words of `s` at byte `off`, each with its offset, where no variant decides which there
are; else `none`. -/
partial def Shape.leaves (off : Nat) : Shape → M (Option (List (Nat × Ty32)))
  | .word k _ => pure (some [(off, k)])
  | .enum .. => pure none
  | .struct id r fs => do
    let a ← (Shape.struct id r fs).arrangement
    let ls ← (fs.zip (a.offsets.headD [])).mapM fun (f, o) => f.leaves (off + o)
    return (ls.mapM fun x => x).map List.flatten

/-- One list of words that serves every variant: the longest, where each other one is its start.
A load or store of it all needs no test of the variant (what an unused word holds is of no
matter). -/
def commonLeaves (off : Nat) (a : Arrangement) (vs : List (List Shape)) :
    M (Option (List (Nat × Ty32))) := do
  let ls ← (vs.zip a.offsets).mapM fun (fs, os) => do
    let xs ← (fs.zip os).mapM fun (f, o) => f.leaves (off + o)
    pure ((xs.mapM fun x => x).map List.flatten)
  let some ls := ls.mapM fun x => x | return none
  let long := ls.foldl (fun b l => if b.length < l.length then l else b) []
  return if ls.all (·.isPrefixOf long) then some long else none

/-- The code of the variant whose number `v` is, of those listed; test locals from `f` on. -/
def byVariant (v : Operand) (f : Nat) : List (Nat × List Stmt) → List Stmt
  | [] => []
  | [(_, b)] => b
  | (k, b) :: rest =>
    if b.isEmpty && rest.all (·.2.isEmpty) then []
    else [.assign f (.binary .isEqual v (.const (BitVec.ofNat 32 k))),
          .cond (.loc f) b (byVariant v f rest)]

/-- `d :=` the variant's number of the enum at `q + off`. Temporaries `t`, `t + 1`, `t + 2`: an
address, a value read, a test. -/
def Arrangement.loadVariant (a : Arrangement) (q off d t : Nat) : M (List Stmt) := do
  let (pre, p) := addrAt q (off + a.tagAt) t
  let w ← widthOf a.tagSize
  match a.untagged with
  | none => return pre ++ [.assign d (.load w p)]
  | some host =>
    return pre ++ [.assign (t + 1) (.load w p), .assign d (.use (.const (BitVec.ofNat 32 host)))] ++
      (a.tags.zipIdx.flatMap fun (tag, v) => match tag with
        | some k => [.assign (t + 2) (.binary .isEqual (.loc (t + 1)) (.const (BitVec.ofNat 32 k))),
                     .cond (.loc (t + 2)) [.assign d (.use (.const (BitVec.ofNat 32 v)))] []]
        | none => [])

/-- The temporaries that `Shape.load` and `Shape.store` use. -/
def memTemps : Nat := 3

/-- `d :=` the word of type `k` at the address `p`: an `i16` or `i8` with its sign. -/
def loadAt (d : Nat) (p : Operand) (k : Ty32) : List Stmt :=
  .assign d (.load k.width p) :: (if k.isNarrow && k.isSigned then [.assign d (.unary (.signExtendFrom k.width) (.loc d))] else [])

def loadWord (q off d t : Nat) : Ty32 → List Stmt
  | .unit => [.assign d (.use (.const 0#32))]
  | k => let (pre, p) := addrAt q off t
    pre ++ loadAt d p k

def storeWord (q off t : Nat) (x : Operand) : Ty32 → List Stmt
  | .unit => []
  | k => let (pre, p) := addrAt q off t
    pre ++ [.store k.width p x]

/-- The words `ds` of the locals `:=` the value of shape `s` at `q + off`. -/
partial def Shape.load (s : Shape) (q off : Nat) (ds : List Nat) (t : Nat) : M (List Stmt) := do
  let fields := fun (fs : List Shape) (os ds : List Nat) => do
    let (code, _) ← (fs.zip os).foldlM (fun (code, ds) (f, o) => do
      let n := f.words.length
      pure (code ++ (← f.load q (off + o) (ds.take n) t), ds.drop n)) (([] : List Stmt), ds)
    pure code
  match s, ds with
  | .word k _, [d] => return loadWord q off d t k
  | .struct _ _ fs, _ => fields fs ((← s.arrangement).offsets.headD []) ds
  | .enum _ _ vs, d :: ds => do
    let a ← s.arrangement
    let head ← a.loadVariant q off d t
    if let some ls ← commonLeaves off a vs then
      return head ++ (ls.zip ds).flatMap fun ((o, k), d) => loadWord q o d t k
    let codes ← (vs.zip a.offsets).mapM fun (fs, os) => fields fs os ds
    return head ++ byVariant (.loc d) (t + 2) (codes.zipIdx.map fun (b, v) => (v, b))
  | _, _ => throw "a value and its words differ"

/-- The value of shape `s` at `q + off` `:=` the words `xs`. A tag that lies in a niche is
written after the fields. -/
partial def Shape.store (s : Shape) (q off : Nat) (xs : List Operand) (t : Nat) :
    M (List Stmt) := do
  let fields := fun (fs : List Shape) (os : List Nat) (xs : List Operand) => do
    let (code, _) ← (fs.zip os).foldlM (fun (code, xs) (f, o) => do
      let n := f.words.length
      pure (code ++ (← f.store q (off + o) (xs.take n) t), xs.drop n)) (([] : List Stmt), xs)
    pure code
  match s, xs with
  | .word k _, [x] => return storeWord q off t x k
  | .struct _ _ fs, _ => fields fs ((← s.arrangement).offsets.headD []) xs
  | .enum _ _ vs, x :: xs => do
    let a ← s.arrangement
    let (pre, p) := addrAt q (off + a.tagAt) t
    let w ← widthOf a.tagSize
    let codes ← (vs.zip a.offsets).mapM fun (fs, os) => fields fs os xs
    if a.untagged.isSome then
      return byVariant x (t + 2) ((codes.zip a.tags).zipIdx.map fun ((b, tag), v) =>
        (v, b ++ match tag with
          | some k => pre ++ [.store w p (.const (BitVec.ofNat 32 k))]
          | none => []))
    let body ← match ← commonLeaves off a vs with
      | some ls => pure ((ls.zip xs).flatMap fun ((o, k), x) => storeWord q o t x k)
      | none => pure (byVariant x (t + 2) (codes.zipIdx.map fun (b, v) => (v, b)))
    return body ++ pre ++ [.store w p x]
  | _, _ => throw "a value and its words differ"

def Cx.shape (c : Cx) (τ : T) : M Shape := shapeOf c.types (.mk c.terms []) 32 (c.resolve 8 τ)

/-- The words of a value of type `τ` (`Shape.words`). -/
def Cx.words (c : Cx) (τ : T) : M (List Ty32) := do return (← c.shape τ).words

/-- Whether `τ` is an enum (a named type of two variants or more). -/
def Cx.enumOf (c : Cx) (τ : T) : Bool := match c.shape τ with
  | .ok (.enum ..) => true
  | _ => false

/-- Whether `τ` is a struct (a named type of one variant). -/
def Cx.structOf (c : Cx) (τ : T) : Bool := match c.shape τ with
  | .ok (.struct ..) => true
  | _ => false

/-- Where a place is: locals (`with_storage` memory that became locals), or memory `off` bytes
after the pointer in local `l`. -/
inductive WordsAt where
  | slots (ks : List Nat)
  | mem (l off : Nat)

/-- The words of `*l`, or of a field in it at any depth, where `*l` is a struct or an enum; and
the shape there; also a `bool` behind a pointer. `none` for any other place. -/
def Cx.wordsAt (c : Cx) (p : T) : M (Option (WordsAt × Shape)) := do
  let rec chain : Nat → T → List (Nat × Nat) → Option (Nat × T × List (Nat × Nat))
    | 0, _, _ => none
    | n + 1, p, path => match p.name, p.args with
      | "deref", [q, τ] => match q.name, q.args with
        | "copy", [.num l] => some (l, τ, path)
        | _, _ => none
      | "field_of", [inner, .num v, .num f] => chain n inner ((v, f) :: path)
      | _, _ => none
  let some (l, τ, path) := chain 32 p [] | return none
  let whole ← match c.shape τ with
    -- `*p` for a `bool` in memory: one byte
    | .ok (.word .bool _) =>
      if !path.isEmpty then throw s!"a field of the word {p}"
      if (c.storage.lookup l).isSome then return none
      if c.tys[l]?.map (fun τ => (ty τ).toOption == some .ptr) != some true then
        throw s!"a load or store through local {l}, which is no pointer"
      return some (.mem l 0, .word .bool)
    | .ok (.word ..) => if path.isEmpty then return none else throw s!"a field of the word {p}"
    | .ok s => pure s
    | .error e => if path.isEmpty then return none else throw e
  let (first, s) ← path.foldlM (fun (first, s) (v, f) => do
    let (i, t) ← s.part v f
    pure (first + i, t)) (0, whole)
  let n := s.words.length
  match c.storage.lookup l with
  | some k =>
    if c.slotWidth.lookup l != some whole.words.length then
      throw s!"{p}: another type than its with_storage memory"
    return some (.slots ((List.range n).map (k + first + ·)), s)
  | none =>
    if whole.words.isEmpty then throw s!"{p}: a type without fields in memory"
    let (off, _) ← path.foldlM (fun (off, s) (v, f) => do
      let some o := (← s.arrangement).offsets[v]? >>= (·[f]?) | throw s!"field {f} of variant {v}"
      pure (off + o, (← s.part v f).2)) (0, whole)
    return some (.mem l off, s)

/-- A type that is one word: a word type, or an enum whose variants carry nothing (its value is
the variant's number). -/
def Cx.wordTy (c : Cx) (τ : T) : M Ty32 :=
  match ty τ with
  | .ok k => pure k
  | .error e => match c.words τ with
    | .ok [_] => if c.enumOf τ then pure .u32 else throw e
    | _ => throw e

/-- The words of an array of words, or of arrays of them (`array el n`, after `resolve`), below
2²⁰ words in all. Such an array can live on the stack (`with_storage`) and be filled or copied
whole. -/
def Cx.arrayOf (c : Cx) (τ : T) : Option Nat :=
  let rec go : Nat → T → Option Nat
    | 0, _ => none
    | f + 1, τ =>
      let τ := c.resolve 8 τ
      match τ.name, τ.args with
      | "array", [el, .num n] =>
        let el := c.resolve 8 el
        let w := match ty el with
          | .ok .u32 | .ok .i32 | .ok .usize | .ok .ptr => some 1
          | _ => go f el
        w.bind fun w => if n * w < 2 ^ 20 then some (n * w) else none
      | _, _ => none
  go 4 τ

/-- An array of narrow integers (`array el n`, after `resolve`), of fewer than 2²⁰ elements: the element and
the count. Such an array can live on the stack and be filled whole. -/
def Cx.smallArrayOf (c : Cx) (τ : T) : Option (Ty32 × Nat) :=
  let τ := c.resolve 8 τ
  match τ.name, τ.args with
  | "array", [el, .num n] => match ty (c.resolve 8 el) with
    | .ok k => if k.isNarrow && 0 < n && n < 2 ^ 20 then some (k, n) else none
    | _ => none
  | _, _ => none

/-- The frame words of an array on the stack: of words (`arrayOf`), or of narrow integers, the last word
filled up. -/
def Cx.stackWords (c : Cx) (τ : T) : Option Nat :=
  c.arrayOf τ <|> (c.smallArrayOf τ).map fun (k, n) => (n * (k.bits / 8) + 3) / 4

/-- The words of a value of type `τ` in memory: 1 for a word, else `arrayOf`. -/
def Cx.memWords (c : Cx) (τ : T) : Option Nat :=
  if (match ty (c.resolve 8 τ) with
      | .ok .u32 | .ok .i32 | .ok .usize | .ok .ptr => true | _ => false) then some 1
  else c.arrayOf τ

def Cx.local (c : Cx) (l : Nat) : M Nat := do
  if (c.storage.lookup l).isSome then
    throw s!"the address in local {l} escapes (only loads and stores through it are taken)"
  if (c.wide.lookup l).isSome then
    throw s!"local {l} is a struct, where a word is wanted"
  match c.tys[l]? with
  | some τ => let _ ← c.wordTy τ; pure l
  | none => throw s!"there is no local {l}"

/-- The words of struct local `l` (`Cx.wide`). -/
def Cx.wideLocal (c : Cx) (l : Nat) : M (List Nat) :=
  match c.wide.lookup l with
  | some ws => pure ws
  | none => throw s!"local {l} is no struct"

/-- The words of field `f` of variant `v` of the struct or enum local that operand `x` names. -/
def Cx.extract (c : Cx) (x : T) (v f : Nat) : M (List Nat) := do
  let ("copy", [.num m]) := (x.name, x.args) | throw s!"a field of {x} is outside the subset"
  let ws ← c.wideLocal m
  let some τ := c.tys[m]? | throw s!"there is no local {m}"
  let (first, s) ← (← c.shape τ).part v f
  return (ws.drop first).take s.words.length

def operand (c : Cx) (t : T) : M Operand :=
  match t.name, t.args with
  | "copy", [l] => do return .loc (← c.local (← num l))
  | "constant", [τ, b] => do
    let k ← ty τ
    let n ← num b
    if n ≥ 2 ^ 32 then throw s!"the constant {n} does not fit 32 bits"
    if k.isNarrow && n ≥ 2 ^ k.bits then throw s!"the constant {n} does not fit {k.bits} bits"
    if k.isNarrow && k.isSigned then return .const ((BitVec.ofNat k.bits n).signExtend 32)
    return .const (BitVec.ofNat 32 n)
  | _, _ => throw s!"the operand {t} is outside the subset"

/-- An operand's words: a struct or enum local's, else the one word. -/
def operandWords (c : Cx) (t : T) : M (List Operand) := do
  if let ("copy", [.num m]) := (t.name, t.args) then
    if let some ws := c.wide.lookup m then return ws.map .loc
  return [← operand c t]

/-- Why a copy loop may copy forward (docs/BACKEND.md): Rattle's `a := *p; *q := a` loads
all words, then stores all, so where `*p` and `*q` overlap in part a word-by-word copy differs.
The fused copy is taken only between places that cannot overlap in part:
- two distinct `with_storage` arrays of the function (`Cx.stArrays`: their pointers are never
  assigned; both are in scope at the copy, so their runs of frame words are disjoint), or
- such an array and a pointer parameter's memory (`Cx.inputs`), in either direction: that lies
  outside the function's frame.
A block (an array local with frame words of its own, `Cx.blocks`) has no address that could
reach any pointer, so a copy to or from one is always taken. -/
def Cx.copyOk (c : Cx) (dst src : T) : M Unit := do
  let ptrOf := fun (p : T) => match p.name, p.args with
    | "deref", [q, _] => match q.name, q.args with
      | "copy", [.num l] => some l
      | _, _ => none
    | _, _ => none
  match ptrOf dst, ptrOf src with
  | some d, some e =>
    let st := fun l => c.stArrays.contains l
    let inp := fun l => c.inputs.contains l
    if (st d && st e && d != e) || (st d && inp e) || (inp d && st e) then pure ()
    else throw s!"whole-array copy between possibly overlapping places not supported \
      (from *{e} to *{d}: only between two distinct with_storage arrays, or such an array and a \
      pointer parameter's memory)"
  | _, _ => pure ()

/-- The local that stands for a place: only `*p` for a pointer `p` of `with_storage`. -/
def Cx.operandOf (c : Cx) (t : T) : M Operand := operand c t

/-- A place: a `with_storage` memory that became a local, or a word of memory at an address
(the statements compute the address). -/
inductive Place where
  | slot (k : Nat)
  /-- `k`: the type of the word there (of no use where only the address is taken). -/
  | mem (pre : List Stmt) (addr : Operand) (k : Ty32)

/-- A word type that can be read from memory as 32 bits. -/
def isWord (t : T) : Bool :=
  match ty t with
  | .ok .u32 | .ok .i32 | .ok .ptr | .ok .usize => true
  | _ => false

/-- The type of a word that a load or a store through a pointer takes: one of 32 bits, or a narrow integer. -/
def elemTy (t : T) : Option Ty32 :=
  match ty t with
  | .ok k => if k.isNarrow || isWord t then some k else none
  | _ => none

/-- `a := i` in bytes, for elements of type `k` (one word; a shift by 0 for bytes) or of `w` words. -/
def scaled (a : Nat) (i : Operand) (k : Option Ty32) (w : Nat) : Stmt :=
  match k with
  | some k => .assign a (.binary .shiftLeft i (.const (if k.isNarrow then BitVec.ofNat 32 (k.bits / 16) else 2#32)))
  | none => if w == 1 then .assign a (.binary .shiftLeft i (.const 2#32))
    else .assign a (.binary .multiply i (.const (BitVec.ofNat 32 (4 * w))))

/-- The array type (resolved) of the place `t`, `*p` or an element of an array of arrays. -/
def Cx.elemsOf (c : Cx) : Nat → T → Option T
  | 0, _ => none
  | f + 1, t => match t.name, t.args with
    | "deref", [_, τ] => some (c.resolve 8 τ)
    | "element_of", [inner, _] => do
      let arr ← c.elemsOf f inner
      let ("array", [el, _]) := (arr.name, arr.args) | none
      return c.resolve 8 el
    | _, _ => none

/-- The place `t`, with temporaries from `next` on:
- `*p` for a `with_storage` pointer `p`: its local;
- `*p` for a reference or `NonNull` local `p`, at a word type: memory at `p`;
- `(*p)[i]` for such a `p` to an array of words: memory at `p + 4 i`, and `(*p)[i][j]` for an array of arrays. -/
partial def place (c : Cx) (next : Nat) (t : T) (addr : Bool := false) : M (Place × Nat) :=
  match t.name, t.args with
  | "deref", [p, τ] => do
    match p.name, p.args with
    | "copy", [l] => do
      let l ← num l
      match c.storage.lookup l with
      | some k => let _ ← c.words τ; pure (.slot k, next)
      | none =>
        let _ ← ty τ
        let _ ← c.local l
        if c.tys[l]?.map (fun τ => (ty τ).toOption == some .ptr) != some true then
          throw s!"a load or store through local {l}, which is no pointer"
        let some k := elemTy τ | throw s!"a load or store of {τ} through a pointer is outside the subset"
        pure (.mem [] (.loc l) k, next)
    | _, _ => throw s!"the place {t} is outside the subset"
  -- a field of a struct or an enum, at any depth: its word's local, or memory at its offset
  | "field_of", _ => do
    let some (w, s) ← c.wordsAt t | throw s!"the place {t} is outside the subset"
    if s.words.length != 1 && !addr then throw s!"{t} is a struct, where a word is wanted"
    match w with
    | .slots (k :: _) => pure (.slot k, next)
    | .mem l off =>
      let (pre, p) := addrAt (← c.local l) off next
      pure (.mem pre p (s.words.headD .u32), if off == 0 then next else next + 1)
    | _ => throw s!"the place {t} has no words"
  -- `*p` moved on by `i` elements, as the front end lowers slice indexing: after its own check
  -- `len - i - 1` (strict `usize` subtractions, which panic here too), so `i < len` and `4 i`
  -- does not wrap; memory at `p + 4 i`
  | "further", [inner, i] => do
    match inner.name, inner.args with
    | "deref", [p, el] => match p.name, p.args with
      | "copy", [l] => do
        let l ← num l
        if (c.storage.lookup l).isSome then
          throw s!"a pointer step in with_storage memory is outside the subset"
        let l ← c.local l
        if c.tys[l]?.map (fun τ => (ty τ).toOption == some .ptr) != some true then
          throw s!"a pointer step from local {l}, which is no pointer"
        let el := c.resolve 8 el
        let some k := elemTy el |
          -- over an array or a struct (`first_chunk`): only the address is taken, as in `element_of`
          let some w := c.memWords el | throw s!"a pointer step over {el} is outside the subset"
          if !addr then throw s!"a load or store of a whole {el} is outside the subset"
          let i ← c.operandOf i
          if let .const 0#32 := i then return (.mem [] (.loc l) .u32, next)
          let a := next
          return (.mem [scaled a i none w, .assign a (.binary .add (.loc l) (.loc a))] (.loc a) .u32, next + 1)
        let i ← c.operandOf i
        let a := next
        pure (.mem [scaled a i k 1, .assign a (.binary .add (.loc l) (.loc a))] (.loc a) k, next + 1)
      | _, _ => throw s!"the place {t} is outside the subset"
    | _, _ => throw s!"the place {t} is outside the subset"
  | "element_of", [inner, i] => do
    let some arr := c.elemsOf 8 inner | throw s!"the place {t} is outside the subset"
    match inner.name, inner.args with
    | "deref", [p, _] => do
      match arr.name, arr.args with
      | "array", [el, len] =>
        let len ← num len
        if len ≥ 2 ^ 32 then throw s!"an array of {len} elements is outside the subset"
        let el := c.resolve 8 el
        -- an element that is an array itself (a line of a frame) has `w` words; only its
        -- address is taken (`rvalue`, `address_of`), a load or store needs a word
        let k := elemTy el
        let some w := if k.isSome then some 1 else c.memWords el | throw s!"an element of {arr} is outside the subset"
        if w != 1 && !addr then throw s!"a load or store of a whole {el} is outside the subset"
        let l ← match p.name, p.args with
          | "copy", [l] => num l
          | _, _ => throw s!"the place {t} is outside the subset"
        if (c.storage.lookup l).isSome then
          throw s!"an array in with_storage memory is outside the subset"
        let l ← c.local l
        let i ← c.operandOf i
        -- an index out of range is undefined in MIR (`with_field` has no field), and the front
        -- end emits no check: here it panics, so nothing outside the array is read or written,
        -- and `4 i` cannot wrap (no check with `Cx.specialized`)
        let f := next
        let a := next + 1
        let check : List Stmt := if c.specialized then [] else
          [.assign f (.binary .isBelow i (.const (BitVec.ofNat 32 len))), .cond (.loc f) [] [.abort]]
        pure (.mem (check ++ [scaled a i k w, .assign a (.binary .add (.loc l) (.loc a))]) (.loc a) (k.getD .u32), next + 2)
      | _, _ => throw s!"the place {t} is outside the subset"
    -- an element of an element (`lines[i].words[j]`): the inner one's address first
    | "element_of", _ => do
      let ("array", [el, len]) := (arr.name, arr.args) | throw s!"the place {t} is outside the subset"
      let len ← num len
      if len ≥ 2 ^ 32 then throw s!"an array of {len} elements is outside the subset"
      let k := elemTy (c.resolve 8 el)
      let some w := if k.isSome then some 1 else c.memWords (c.resolve 8 el) | throw s!"an element of {arr} is outside the subset"
      if w != 1 && !addr then throw s!"a load or store of a whole {el} is outside the subset"
      let (.mem pre q _, next) ← place c next inner (addr := true) | throw s!"the place {t} has no address"
      let i ← c.operandOf i
      let f := next
      let a := next + 1
      let check : List Stmt := if c.specialized then [] else
        [.assign f (.binary .isBelow i (.const (BitVec.ofNat 32 len))), .cond (.loc f) [] [.abort]]
      pure (.mem (pre ++ check ++ [scaled a i k w, .assign a (.binary .add q (.loc a))]) (.loc a) (k.getD .u32), next + 2)
    | _, _ => throw s!"the place {t} is outside the subset"
  | _, _ => throw s!"the place {t} is outside the subset"

/-- Code that computes into a local, and the next free local for temporaries. -/
structure Out where
  stmts : List Stmt
  next : Nat

/-- `d := op a b`, then, if `flip`, `d := d xor 1`. -/
def test (d : Nat) (op : Binary) (a b : Operand) (flip : Bool) : List Stmt :=
  [.assign d (.binary op a b)] ++ (if flip then [.assign d (.binary .xor (.loc d) (.const 1#32))] else [])

/-- The type an operator computes in: `usize` as `u32` (32 bits, see `ty`); no arithmetic on
pointers or `()`. -/
def numeric : Ty32 → M Ty32
  | .usize => pure .u32
  | .ptr => throw "arithmetic on a pointer is outside the subset"
  | .unit => throw "arithmetic on () is outside the subset"
  | k => pure k

def mode (t : T) : String := (t.args.headD default).name

/-- `cond f [abort] []`: panics when the test local `f` is nonzero. -/
def panicIf (f : Nat) : Stmt := .cond (.loc f) [.abort] []

/-- `cond f [] [abort]`: panics when `f` is zero. -/
def panicUnless (f : Nat) : Stmt := .cond (.loc f) [] [.abort]

def bin (d : Nat) (op : Binary) (a b : Operand) : Stmt := .assign d (.binary op a b)

/-- `d := op a b` for a narrow integer: the numbers computed in 32 bits, where no two of them overflow (`a - b` below 0
of unsigned ones is a word beyond the range); then `strict` checks the range and `wrapping` cuts the word. `none`: the
operator is outside the subset. -/
def narrowBinary (d next : Nat) (op m : String) (k : Ty32) (a b : Operand) : Option (List Stmt × Nat) :=
  let (r, f) := (next, next + 1)
  let up : Operand := .const (BitVec.ofNat 32 (32 - k.bits))
  let cut : List Stmt := if !k.isSigned then [bin d .and (.loc r) (.const (pow2 k.bits - 1#32))] else
    [bin r .shiftLeft (.loc r) up, bin d .shiftRightSigned (.loc r) up]
  let checked : List Stmt := (if !k.isSigned then [bin f .isBelow (.loc r) (.const (pow2 k.bits))] else
    [bin f .add (.loc r) (.const (pow2 (k.bits - 1))), bin f .isBelow (.loc f) (.const (pow2 k.bits))]) ++
    [panicUnless f, .assign d (.use (.loc r))]
  let arith (o : Binary) := match m with
    | "strict" => some (bin r o a b :: checked, next + 4)
    | "wrapping" => some (bin r o a b :: cut, next + 4)
    | _ => none
  let shift (rest : List Stmt) := if m == "strict" then
      some ([bin f .isBelow b (.const (BitVec.ofNat 32 k.bits)), panicUnless f] ++ rest, next + 4) else none
  let below := if k.isSigned then Binary.isLess else Binary.isBelow
  match op with
  | "add" => arith .add
  | "sub" => arith .subtract
  | "mul" => arith .multiply
  | "shl" => shift (bin r .shiftLeft a b :: cut)
  | "shr" => shift [bin d (if k.isSigned then .shiftRightSigned else .shiftRight) a b]
  | "bit_and" => some ([bin d .and a b], next)
  | "bit_or" => some ([bin d .or a b], next)
  | "bit_xor" => some ([bin d .xor a b], next)
  | "eq" => some (test d .isEqual a b false, next)
  | "ne" => some (test d .isEqual a b true, next)
  | "lt" => some (test d below a b false, next)
  | "gt" => some (test d below b a false, next)
  | "le" => some (test d below b a true, next)
  | "ge" => some (test d below a b true, next)
  | _ => none

/-- Whether every number of the first type is one of the second, where one of them is a narrow integer: a cast is the word itself. -/
def narrowFits (from_ to : Ty32) : Bool :=
  from_ == to || from_.isNarrow &&
    (match to with
      | .u32 => !from_.isSigned
      | .i32 => true
      | _ => to.isNarrow && from_.bits < to.bits && (to.isSigned || !from_.isSigned))

/-- The check of a cast to a narrow integer from another type, with the local `f`; `none` where the cast keeps every
number, or is none that is taken. A negative number's word is beyond every limit. -/
def narrowCheck (f : Nat) (a : Operand) (from_ to : Ty32) : Option (List Stmt) :=
  if !to.isNarrow || narrowFits from_ to || !(from_.isNarrow || from_ == .u32 || from_ == .i32) then none
  else if !to.isSigned then some [bin f .isBelow a (.const (pow2 to.bits)), panicUnless f]
  else if !from_.isSigned then some [bin f .isBelow a (.const (pow2 (to.bits - 1))), panicUnless f]
  else some [bin f .add a (.const (pow2 (to.bits - 1))), bin f .isBelow (.loc f) (.const (pow2 to.bits)), panicUnless f]

/-- The code of `d := rvalue`, with temporaries from `next` on. A `strict` operator gets the
check that MIR's meaning has: when it fails, the program panics (`Stmt.abort`). -/
def rvalue (c : Cx) (d next : Nat) (t : T) : M Out := do
  let done (ss : List Stmt) : M Out := pure ⟨ss, next⟩
  match t.name, t.args with
  | "operand", [o] => done [.assign d (.use (← operand c o))]
  -- a constant generic argument (`const_term n`), such as an array's length when `&[T; n]`
  -- becomes a slice
  | "const_value", [.num k] => do
    match c.terms[k]? with
    | some tm => match tm.name, tm.args with
      | "const_term", [.num n] =>
        if n ≥ 2 ^ 32 then throw s!"the constant {n} does not fit 32 bits"
        done [.assign d (.use (.const (BitVec.ofNat 32 n)))]
      | _, _ => throw s!"the const_value {tm} is outside the subset"
    | none => throw s!"there is no term {k}"
  -- a table: its place is known (Tables.lean)
  | "static_pointer", [.num id] => match c.statics.lookup id with
    | some (.ok a) => done [.assign d (.use (.const (BitVec.ofNat 32 a)))]
    | some (.error e) => throw s!"the static {id}: {e}"
    | none => throw s!"the rvalue static_pointer {id} is outside the subset here: the static has no place"
  -- the address of a memory place (a `with_storage` memory has none: its address would escape)
  | "address_of", [p] => do
    -- `&*q` for a pointer local `q` (not `with_storage` memory): `q` itself, whatever it
    -- points to (a stack array, say)
    if let ("deref", [q, _]) := (p.name, p.args) then
      if let ("copy", [.num l]) := (q.name, q.args) then
        if (c.storage.lookup l).isNone then
          return ⟨[.assign d (.use (.loc (← c.local l)))], next⟩
    match ← place c next p (addr := true) with
    -- only where `slotAddrs` showed that the address goes nowhere but into a call that never
    -- reads it (the drop of a `&mut`): a placeholder
    | (.slot _, n) =>
      if c.deadAddr then pure ⟨[.assign d (.use (.const 0#32))], n⟩
      else throw "the address of with_storage memory escapes"
    | (.mem pre a _, n) => pure ⟨pre ++ [.assign d (.use a)], n⟩
  | "load", [p] => do
    if let some (.mem q off, s) ← c.wordsAt p then
      return ⟨← s.load (← c.local q) off [d] next, next + memTemps⟩
    match ← place c next p with
    | (.slot k, n) => pure ⟨[.assign d (.use (.loc k))], n⟩
    | (.mem pre a k, n) => pure ⟨pre ++ loadAt d a k, n⟩
  -- an enum's variant: its first word, or its tag in memory
  | "variant_at", [p] => do
    match ← c.wordsAt p with
    | some (.slots (k :: _), .enum ..) => done [.assign d (.use (.loc k))]
    | some (.mem q off, .enum id r vs) =>
      let a ← (Shape.enum id r vs).arrangement
      return ⟨← a.loadVariant (← c.local q) off d next, next + memTemps⟩
    | _ => throw s!"the variant of {p}, which is no enum"
  -- the same of an enum that is a value: its first word
  | "variant_of", [x] => do
    let ("copy", [.num m]) := (x.name, x.args) | throw s!"the variant of {x}, which is no local"
    if !(c.tys[m]?.any c.enumOf) then throw s!"the variant of {x}, which is no enum"
    match ← operandWords c x with
    | k :: _ => done [.assign d (.use k)]
    | [] => throw s!"the variant of {x}, which has no word"
  -- a one-word field of a struct or enum local
  | "extract", [x, .num v, .num f] => do
    match ← c.extract x v f with
    | [w] => done [.assign d (.use (.loc w))]
    | _ => throw s!"{t} is a struct, where a word is wanted"
  -- a value of an enum whose variants carry nothing: the variant's number
  | "construct", [τ, .num k, .list []] =>
    if c.enumOf τ then done [.assign d (.use (.const (BitVec.ofNat 32 k)))]
    else throw s!"the rvalue {t} is outside the subset"
  | "binary", [op, τ, a, b] => do
    let k0 ← ty τ
    let k ← numeric k0
    let a ← operand c a
    let b ← operand c b
    -- x86_64 MIR: `usize` (32 bits here, 64 there) may differ from MIR only by panicking: its
    -- wrapping `add`/`sub`/`mul` get the 32-bit overflow check, and shifts are refused but for a
    -- right shift by a constant below 32. vspa2 MIR: `usize` is `u32`.
    if k.isNarrow then
      -- with `Cx.specialized` a `strict` operator is in its range: no check, and the word needs no cut but after `shl`
      if c.specialized && mode op == "strict" then
        if op.name == "add" then return ← done [bin d .add a b]
        if op.name == "sub" then return ← done [bin d .subtract a b]
        if op.name == "mul" then return ← done [bin d .multiply a b]
        if op.name == "shr" then return ← done [bin d (if k.isSigned then .shiftRightSigned else .shiftRight) a b]
      let some (ss, n) := narrowBinary d next op.name (mode op) k a b
        | throw s!"{op.name} in mode {mode op} on {repr k} is outside the subset"
      return ⟨ss, n⟩
    let nu := c.narrow && k0 == .usize
    let m := if nu && mode op == "wrapping" &&
        (op.name == "add" || op.name == "sub" || op.name == "mul") then "strict" else mode op
    if nu && op.name == "shl" then throw "a left shift of usize (x86_64 MIR) is outside the subset"
    if nu && op.name == "shr" && m == "wrapping" then
      match b with
      | .const v => if v.toNat ≥ 32 then throw "a usize shift by 32 or more (x86_64 MIR) is outside the subset"
      | _ => throw "a wrapping usize shift by a variable amount (x86_64 MIR) is outside the subset"
    -- with `Cx.specialized` a `strict` operator is in its range, where it is the wrapping one. The check of
    -- a narrowed `usize` stays: that one is this translation's, not MIR's
    let sure := c.specialized && !nu && mode op == "strict"
    if sure && k == .u32 then
      if op.name == "div" then return ← done [bin d .divide a b]
      if op.name == "rem" then return ← done [bin d .remainder a b]
    let m := if sure && ["add", "sub", "mul", "shl", "shr"].contains op.name then "wrapping" else m
    let (r, f, x, y) := (next, next + 1, next + 2, next + 3)
    let out (ss : List Stmt) : M Out := pure ⟨ss, next + 4⟩
    let below := if k == .i32 then Binary.isLess else Binary.isBelow
    -- a strict shift faults for an amount of 32 or more
    let shift (o : Binary) : M Out :=
      match m with
      | "wrapping" => done [bin d o a b]
      | "strict" => out [bin f .isBelow b (.const 32#32), panicUnless f, bin d o a b]
      | _ => throw s!"{op.name} in mode {m} is outside the subset"
    match op.name, m, k with
    | "add", "wrapping", _ => done [bin d .add a b]
    | "sub", "wrapping", _ => done [bin d .subtract a b]
    | "mul", "wrapping", _ => done [bin d .multiply a b]
    -- unsigned: the sum wrapped iff it is below an operand; the difference iff a < b
    | "add", "strict", .u32 => out [bin r .add a b, bin f .isBelow (.loc r) a, panicIf f,
        .assign d (.use (.loc r))]
    | "sub", "strict", .u32 => out [bin f .isBelow a b, panicIf f, bin d .subtract a b]
    -- signed: overflow iff the result's sign differs from both operands' (add), or from a's
    -- while a's and b's differ (sub)
    | "add", "strict", .i32 => out [bin r .add a b, bin x .xor (.loc r) a, bin y .xor (.loc r) b,
        bin x .and (.loc x) (.loc y), bin f .isLess (.loc x) (.const 0#32), panicIf f,
        .assign d (.use (.loc r))]
    | "sub", "strict", .i32 => out [bin r .subtract a b, bin x .xor a b, bin y .xor a (.loc r),
        bin x .and (.loc x) (.loc y), bin f .isLess (.loc x) (.const 0#32), panicIf f,
        .assign d (.use (.loc r))]
    -- unsigned: a·b wrapped iff a ≠ 0 and (a·b mod 2³²) / a ≠ b
    | "mul", "strict", .u32 => out [bin r .multiply a b, bin f .isEqual a (.const 0#32),
        .cond (.loc f) [] [bin x .divide (.loc r) a, bin f .isEqual (.loc x) b, panicUnless f],
        .assign d (.use (.loc r))]
    -- signed: with the magnitudes x and y of a and b and l = 2³¹ if their signs differ, 2³¹ − 1 if not, a·b fits
    -- iff y ≤ l / x. r and f get the signs, then x (1 for 0) and y; x gets l
    | "mul", "strict", .i32 => out [bin r .shiftRight a (.const 31#32), bin f .shiftRight b (.const 31#32),
        bin x .isEqual (.loc r) (.loc f), bin x .subtract (.const 0x80000000#32) (.loc x),
        bin r .add (.loc r) (.loc r), bin r .subtract (.const 1#32) (.loc r), bin r .multiply a (.loc r),
        bin f .add (.loc f) (.loc f), bin f .subtract (.const 1#32) (.loc f), bin f .multiply b (.loc f),
        bin y .isEqual (.loc r) (.const 0#32), bin r .add (.loc r) (.loc y),
        bin x .divide (.loc x) (.loc r), bin f .isBelow (.loc x) (.loc f), panicIf f, bin d .multiply a b]
    -- unsigned division: only a zero divisor faults
    | "div", "strict", .u32 | "div", "wrapping", .u32 =>
      out [bin f .isEqual b (.const 0#32), panicIf f, bin d .divide a b]
    | "rem", "strict", .u32 | "rem", "wrapping", .u32 =>
      out [bin f .isEqual b (.const 0#32), panicIf f, bin d .remainder a b]
    | "shl", _, _ => shift .shiftLeft
    | "shr", _, _ => shift (if k == .i32 then .shiftRightSigned else .shiftRight)
    | "bit_and", _, _ => done [bin d .and a b]
    | "bit_or", _, _ => done [bin d .or a b]
    | "bit_xor", _, _ => done [bin d .xor a b]
    | "eq", _, _ => done (test d .isEqual a b false)
    | "ne", _, _ => done (test d .isEqual a b true)
    | "lt", _, _ => done (test d below a b false)
    | "gt", _, _ => done (test d below b a false)
    | "le", _, _ => done (test d below b a true)
    | "ge", _, _ => done (test d below a b true)
    | o, m, k => throw s!"{o} in mode {m} on {repr k} is outside the subset"
  | "unary", [op, τ, a] => do
    let k0 ← ty τ
    if c.narrow && k0 == .usize && op.name == "not" then
      throw "not of usize (x86_64 MIR) is outside the subset"
    let k ← numeric k0
    let a ← operand c a
    let f := next
    match op.name, mode op, k with
    | "not", _, _ =>
      done [bin d .xor a (.const (if k == .bool then 1#32 else if k.isNarrow && !k.isSigned then pow2 k.bits - 1#32 else 0xFFFFFFFF#32))]
    -- `neg` has no mode and is exact (`Operators.antt`, `unary_value neg`): −a fits iff a = 0
    -- (u32, u16, u8), or a is not the least number (i32, i16, i8)
    | "neg", _, .u32 | "neg", _, .i32 | "neg", _, .u16 | "neg", _, .i16 | "neg", _, .u8 | "neg", _, .i8 => if c.specialized then done [bin d .subtract (.const 0#32) a] else
      if !k.isSigned then pure ⟨[bin f .isEqual a (.const 0#32), panicUnless f,
        bin d .subtract (.const 0#32) a], next + 1⟩
      else pure ⟨[bin f .isEqual a (.const (if k.isNarrow then 0#32 - pow2 (k.bits - 1) else 0x80000000#32)), panicIf f,
        bin d .subtract (.const 0#32) a], next + 1⟩
    | o, m, k => throw s!"the unary {o} in mode {m} on {repr k} is outside the subset"
  | "cast", [f, τ, a] => do
    -- `cast` never changes the number: between u32 and i32 it faults when the top bit is set, to a
    -- narrow integer when the number is not one of its type (`narrowCheck`)
    let from_ ← numeric (← ty f)
    let to ← numeric (← ty τ)
    let a ← operand c a
    -- with `Cx.specialized` the number is one of the type, as for a `strict` operator: no check, and the word is the same
    let number := fun (k : Ty32) => k == .u32 || k == .i32 || k.isNarrow
    if (c.specialized && number from_ && number to) || from_ == to || (from_ == .bool && to != .bool) || narrowFits from_ to then done [.assign d (.use a)]
    else if let some check := narrowCheck (next + 1) a from_ to then
      return ⟨check ++ [.assign d (.use a)], next + 2⟩
    else if (from_ == .u32 && to == .i32) || (from_ == .i32 && to == .u32) || (from_.isNarrow && to == .u32) then
      pure ⟨[bin next .isLess a (.const 0#32), panicIf next, .assign d (.use a)], next + 1⟩
    else throw s!"a cast from {f} to {τ} is outside the subset"
  | "truncating_cast", [f, τ, a] | "bit_cast", [f, τ, a] => do
    -- the same 32 bits
    let f0 ← ty f
    let t0 ← ty τ
    let from_ ← numeric f0
    let to ← numeric t0
    if c.narrow && t.name == "bit_cast" && (f0 == .usize || t0 == .usize) then
      throw "a bit_cast of usize (x86_64 MIR) is outside the subset"
    -- x86_64 MIR: i32 to usize keeps the sign in MIR's 64 bits: a negative value would differ, so
    -- it panics
    if c.narrow && f0 == .i32 && t0 == .usize then
      return ⟨[bin next .isLess (← operand c a) (.const 0#32), panicIf next,
        .assign d (.use (← operand c a))], next + 1⟩
    if to == .bool || to == .unit || from_ == .unit || from_.isNarrow || to.isNarrow then
      throw s!"a {t.name} from {f} to {τ} is outside the subset"
    done [.assign d (.use (← operand c a))]
  | other, _ => throw s!"the rvalue {other} is outside the subset"

/-- Whether term `t` mentions local `a` as an operand or a place's base (`copy a`, `move a`). -/
partial def mentions (a : Nat) (t : T) : Bool :=
  match t with
  | .app _ as => match t.name, as with
    | "copy", [.num l] | "move", [.num l] => l == a
    | _, _ => as.any (mentions a)
  | .record fs => fs.any fun (_, v) => mentions a v
  | .list xs => xs.any (mentions a)
  | _ => false

/-- `for i < n { body }`, with `i` in local `i` and the test in local `f`. -/
def forBelow (i f n : Nat) (body : List Stmt) : List Stmt :=
  [.assign i (.use (.const 0#32)),
   .block [.loop ([.assign f (.binary .isBelow (.loc i) (.const (BitVec.ofNat 32 n))),
     .cond (.loc f) [] [.exit 1]] ++ body ++
     [.assign i (.binary .add (.loc i) (.const 1#32))])]]

/-- How many times term `t` mentions local `a` (`copy a`, `move a`, `assign a`, a call's
result `a`). -/
partial def mentionCount (a : Nat) (t : T) : Nat :=
  match t with
  | .app _ as =>
    let here := match t.name, as with
      | "copy", [.num l] | "move", [.num l] => if l == a then 1 else 0
      | "assign", [.num l, _] | "call", [.num l, _, _] => if l == a then 1 else 0
      | _, _ => 0
    here + (as.map (mentionCount a)).sum
  | .record fs => (fs.map fun (_, v) => mentionCount a v).sum
  | .list xs => (xs.map (mentionCount a)).sum
  | _ => 0

/-! ### Arrays as values

An array value in a local `a` is never a value in registers. Either it is *fused*: `a := rv`
right before the one use of `a`, `*q := a` or `a' := [a; m]` (a longer array made of copies of
`a`), and `a` is mentioned nowhere else (`fusedLocals`); then the pair is a fill or a copy loop
into the place that gets it (`arrayValue`). Or it has a *block*, a run of frame words of its own
(`Cx.blocks`), and each assignment of it is a fill or copy loop (`arrayStmt`). -/

/-- The fill or copy loops' temporaries: index, test, two addresses, the word. -/
def loopLocals (next : Nat) : Nat × Nat × Nat × Nat × Nat := (next, next + 1, next + 2, next + 3, next + 4)

/-- `n` words from the address in `src` to the one in `dst`. -/
def copyLoop (next dst src n : Nat) : List Stmt :=
  let (i, f, t, u, w) := loopLocals next
  forBelow i f n [.assign t (.binary .shiftLeft (.loc i) (.const 2#32)),
    .assign u (.binary .add (.loc src) (.loc t)), .assign w (.load .bits32 (.loc u)),
    .assign u (.binary .add (.loc dst) (.loc t)), .store .bits32 (.loc u) (.loc w)]

/-- `n` words at the address in `dst`, each the word `x` (read once, before the loop). -/
def fillLoop (next dst : Nat) (x : Operand) (n : Nat) : List Stmt :=
  let (i, f, t, u, w) := loopLocals next
  [.assign w (.use x)] ++ forBelow i f n [.assign t (.binary .shiftLeft (.loc i) (.const 2#32)),
    .assign u (.binary .add (.loc dst) (.loc t)), .store .bits32 (.loc u) (.loc w)]

/-- The same for `n` narrow integers `k`, one store each. -/
def fillSmall (next dst : Nat) (x : Operand) (k : Ty32) (n : Nat) : List Stmt :=
  let (i, f, t, u, w) := loopLocals next
  [.assign w (.use x)] ++ forBelow i f n [.assign t (.binary .shiftLeft (.loc i) (.const (BitVec.ofNat 32 (k.bits / 16)))),
    .assign u (.binary .add (.loc dst) (.loc t)), .store k.width (.loc u) (.loc w)]

/-- The words `xs` at the address in `dst`, one after the other. -/
def storeEach (next dst : Nat) (xs : List Operand) : List Stmt :=
  let t := next + 2
  (xs.zipIdx.map fun (x, i) => [.assign t (.binary .add (.loc dst) (.const (BitVec.ofNat 32 (4 * i)))),
    .store .bits32 (.loc t) x]).flatten

/-- `n` words at `dst`, word `e` being word `e % m` of the `m` at `src`. -/
def tileLoop (next dst src m n : Nat) : List Stmt :=
  let (i, f, t, u, w) := loopLocals next
  forBelow i f n [.assign t (.binary .remainder (.loc i) (.const (BitVec.ofNat 32 m))),
    .assign t (.binary .shiftLeft (.loc t) (.const 2#32)),
    .assign u (.binary .add (.loc src) (.loc t)), .assign w (.load .bits32 (.loc u)),
    .assign t (.binary .shiftLeft (.loc i) (.const 2#32)),
    .assign u (.binary .add (.loc dst) (.loc t)), .store .bits32 (.loc u) (.loc w)]

/-- Where an array is, as an address in local `d` (code first) and its words:
- `*q` for a pointer local `q` (not `with_storage` memory), at an array type;
- `copy a` (or `a`) for an array local with a block. -/
def Cx.arrayAt (c : Cx) (d : Nat) (p : T) : M (Option (List Stmt × Nat)) := do
  match p.name, p.args with
  | "deref", [q, τ] => match q.name, q.args, c.arrayOf τ with
    | "copy", [.num l], some n =>
      if (c.storage.lookup l).isSome then return none
      return some ([.assign d (.use (.loc (← c.local l)))], n)
    | _, _, _ => return none
  | "copy", [.num a] | "move", [.num a] => match c.blocks.lookup a with
    | some (base, n) => return some ([.assign d (.addrOf base)], n)
    | none => return none
  | _, _ => return none

def Cx.arrayAt! (c : Cx) (d : Nat) (p : T) : M (List Stmt × Nat) := do
  match ← c.arrayAt d p with
  | some r => pure r
  | none => throw s!"the array {p} is outside the subset"

/-- The statements of a `seq` chain that ends in `skip`. -/
partial def seqList (t : T) : Option (List T) := match t.name, t.args with
  | "seq", [s, rest] => (seqList rest).map (s :: ·)
  | "skip", [] => some []
  | _, _ => none

/-! An array local that is assigned more than once is one local per assignment where that can be seen
(`splitArray`): inlined code reuses the locals of its callers, and a pair needs a local of its own. In a
statement list with the assignments `a := …` at `i₁ < i₂ < …`, what stands from one to the next speaks
about the first of them only, so it gets a new local. The last keeps the name `a`, which code outside the
list may read; for that, no `exit` before it may leave the list. -/

/-- Whether an `exit` in `t` leaves `k` blocks and loops around it. `return` leaves the function, where
nothing is read any more. -/
partial def exitsPast (k : Nat) (t : T) : Bool :=
  match t with
  | .app _ as => match t.name, as with
    | "exit", [.num d] => k ≤ d
    | "block", _ | "loop", _ => as.any (exitsPast (k + 1))
    | _, _ => as.any (exitsPast k)
  | .record fs => fs.any fun (_, v) => exitsPast k v
  | .list xs => xs.any (exitsPast k)
  | _ => false

/-- Local `a` renamed to `b` in `t`, in the places that `mentionCount` counts. -/
partial def renameLocal (a b : Nat) (t : T) : T :=
  match t with
  | .app h as =>
    let as := as.map (renameLocal a b)
    match t.name, as with
    | "copy", .num l :: r | "move", .num l :: r | "assign", .num l :: r | "call", .num l :: r =>
      .app h (.num (if l == a then b else l) :: r)
    | _, _ => .app h as
  | .record fs => .record (fs.map fun (k, v) => (k, renameLocal a b v))
  | .list xs => .list (xs.map (renameLocal a b))
  | t => t

/-- The assignments of array local `a` in the statement lists of `t`, each but the last of a list with a new
local (see above); `next` is the next free one. -/
partial def splitArray (a : Nat) (t : T) : StateM Nat T := do
  let sets := fun (s : T) => match s.name, s.args with
    | "assign", .num l :: _ => l == a
    | _, _ => false
  -- the statements from the first assignment on; `b` is the name now
  let rec go (h : String) (b left : Nat) (t : T) : StateM Nat T := do
    match t.name, t.args with
    | "seq", [s, rest] =>
      if !sets s then return .app h [renameLocal a b s, ← go h b left rest]
      let b' ← if left ≤ 1 then pure a else modifyGet fun n => (n, n + 1)
      let s' := match s with
        | .app hs (d :: vs) => .app hs ((if d matches .num _ then .num b' else d) :: vs.map (renameLocal a b))
        | s => s
      return .app h [s', ← go h b' (left - 1) rest]
    | _, _ => return renameLocal a b t
  match t with
  | .app h as =>
    if let ("seq", some ss) := (t.name, seqList t) then
      let k := (ss.filter sets).length
      let upTo := (ss.reverse.dropWhile (!sets ·)).drop 1
      if 2 ≤ k then
        return ← if upTo.any (exitsPast 0) then pure t else go h a k t
    return .app h (← as.mapM (splitArray a))
  | .record fs => return .record (← fs.mapM fun (k, v) => do return (k, ← splitArray a v))
  | .list xs => return .list (← xs.mapM (splitArray a))
  | t => return t

/-- The array locals that are taken as pairs (see above): defined by `[x; n]`, `[b; m]` or a
load, used once, by the very next statement, as `*q := a` or `a' := [a; m]`. -/
partial def fusedLocals (isArray : Nat → Bool) (whole : T) : List Nat :=
  let rec go : T → List Nat
    | .app h as =>
      let t := T.app h as
      let here := match t.name, as with
        | "seq", [s, rest] => match s.name, s.args, rest.name, rest.args with
          | "assign", [.num a, rv], "seq", [s2, _] =>
            let defOk := match rv.name with
              | "intrinsic" | "load" => true
              | _ => false
            let usesA := fun (o : T) => o.name == "copy" && o.args.length == 1 &&
              (match o.args with | [.num x] => x == a | _ => false)
            let useOk := match s2.name, s2.args with
              | "store", [_, v] => usesA v
              | "assign", [_, rv2] => match rv2.name, rv2.args with
                | "intrinsic", [r, .list [x]] => r.name == "repeat" && usesA x
                | _, _ => false
              | _, _ => false
            if isArray a && defOk && useOk && mentionCount a whole == 2 then [a] else []
          | _, _, _, _ => []
        | _, _ => []
      here ++ as.flatMap go
    | .record fs => fs.flatMap fun (_, v) => go v
    | .list xs => xs.flatMap go
    | _ => []
  go whole

/-- `*q := [x; n]` of narrow integers, `q` a pointer local (not `with_storage` memory that is locals). -/
def Cx.smallFill (c : Cx) (next : Nat) (dst x : T) : M (Option Out) := do
  let ("deref", [q, τ]) := (dst.name, dst.args) | return none
  let ("copy", [.num l]) := (q.name, q.args) | return none
  let some (k, n) := c.smallArrayOf τ | return none
  if (c.storage.lookup l).isSome then return none
  let d := next + 5
  return some ⟨.assign d (.use (.loc (← c.local l))) :: fillSmall next d (← operand c x) k n, next + 7⟩

/-- `copy l` or `move l`: `l`. -/
def localOf (t : T) : Option Nat := match t.name, t.args with
  | "copy", [.num l] | "move", [.num l] => some l
  | _, _ => none

/-- A fused definition `s` (of local `a`) and what follows: the code, and the statements after
the use. A chain `a₁ := [x; n₁]; a₂ := [a₁; m₂]; …; *q := aₖ` is one fill of `*q` with `x`. -/
partial def arrayValue (c : Cx) (next : Nat) (s rest : T) : M (Option (Out × T)) := do
  let ("assign", [.num a, rv]) := (s.name, s.args) | return none
  if !c.fused.contains a then return none
  let d := next + 5
  let e := next + 6
  -- the consumer of `a`, following a chain of repeats; `fill` the word it is made of
  let rec consumer : Nat → Nat → T → M (T × T)
    | 0, _, _ => throw "an array chain too long"
    | f + 1, a, rest => do
      let ("seq", [s2, rest']) := (rest.name, rest.args) | throw s!"local {a}: no use"
      match s2.name, s2.args with
      | "assign", [.num a2, _] =>
        if c.fused.contains a2 then consumer f a2 rest' else pure (s2, rest')
      | _, _ => pure (s2, rest')
  let (use, rest') ← consumer 8 a rest
  -- narrow integers: `a := [x; n]; *q := a`, no chain
  if let ("intrinsic", [r, .list [x]], "store", [dst, v]) := (rv.name, rv.args, use.name, use.args) then
    if r.name == "repeat" && localOf v == some a then
      if let some out ← c.smallFill next dst x then return some (out, rest')
  -- where the array goes: `*q := aₖ`, or a block local `a' := [aₖ; m]`
  let (dstCode, n) ← match use.name, use.args with
    | "store", [dst, _] => c.arrayAt! d dst
    | "assign", [.num a2, _] => c.arrayAt! d (.app "copy" [.num a2])
    | _, _ => throw s!"the use of array local {a} is outside the subset"
  match rv.name, rv.args with
  | "intrinsic", [r, .list [x]] =>
    if r.name != "repeat" then throw s!"the intrinsic {r} is outside the subset"
    -- an array with a block, repeated
    if let some (srcCode, m) ← if (localOf x).any (c.blocks.lookup · |>.isSome) then c.arrayAt e x else pure none then
      return some (⟨dstCode ++ srcCode ++ tileLoop next d e m n, next + 7⟩, rest')
    let x ← operand c x
    return some (⟨dstCode ++ fillLoop next d x n, next + 7⟩, rest')
  | "load", [src] => do
    let (srcCode, m) ← c.arrayAt! e src
    if m != n then throw s!"an array of {m} words into one of {n}"
    match use.name, use.args with
    | "store", [dst, _] => c.copyOk dst src
    | _, _ => pure ()
    return some (⟨dstCode ++ srcCode ++ copyLoop next d e n, next + 7⟩, rest')
  | _, _ => throw s!"the array value {rv} in local {a} is outside the subset"

/-- A statement on an array local with a block (`Cx.blocks`), or a store or return of one; `none`
if `t` is none of these. -/
def arrayStmt (c : Cx) (next : Nat) (t : T) : M (Option Out) := do
  let d := next + 5
  let e := next + 6
  let isBlock := fun (o : T) => match o.name, o.args with
    | "copy", [.num a] | "move", [.num a] => (c.blocks.lookup a).isSome
    | _, _ => false
  match t.name, t.args with
  | "assign", [.num a, rv] =>
    let some (_, n) := c.blocks.lookup a | return none
    let (dstCode, _) ← c.arrayAt! d (.app "copy" [.num a])
    match rv.name, rv.args with
    | "intrinsic", [r, .list [x]] =>
      if r.name != "repeat" then throw s!"the intrinsic {r} is outside the subset"
      if isBlock x then
        let (srcCode, m) ← c.arrayAt! e x
        return some ⟨dstCode ++ srcCode ++ tileLoop next d e m n, next + 7⟩
      return some ⟨dstCode ++ fillLoop next d (← operand c x) n, next + 7⟩
    | "load", [src] | "operand", [src] =>
      let (srcCode, m) ← c.arrayAt! e src
      if m != n then throw s!"an array of {m} words into one of {n}"
      return some ⟨dstCode ++ srcCode ++ copyLoop next d e n, next + 7⟩
    -- `[x, y, …]`: its elements, one by one
    | "construct", [_, .num 0, .list xs] =>
      if xs.any isBlock then throw s!"the array of arrays {rv} in local {a} is outside the subset"
      if xs.length != n then throw s!"an array of {xs.length} elements into one of {n} words"
      return some ⟨dstCode ++ storeEach next d (← xs.mapM (operand c)), next + 7⟩
    | _, _ => throw s!"the array value {rv} in local {a} is outside the subset"
  | "store", [dst, v] =>
    if !isBlock v then return none
    let (dstCode, n) ← c.arrayAt! d dst
    let (srcCode, m) ← c.arrayAt! e v
    if m != n then throw s!"an array of {m} words into one of {n}"
    return some ⟨dstCode ++ srcCode ++ copyLoop next d e n, next + 7⟩
  | "return", [v] =>
    if !isBlock v then return none
    let some (out, n) := c.outPtr | throw "an array returned by a function whose result is no array"
    let (srcCode, m) ← c.arrayAt! e v
    if m != n then throw s!"an array of {m} words returned as one of {n}"
    return some ⟨srcCode ++ copyLoop next out e n ++ [.ret (.const 0#32)], next + 7⟩
  | _, _ => return none

mutual
partial def stmt (c : Cx) (next : Nat) (t : T) : M Out := do
  if let some o ← arrayStmt c next t then return o
  match t.name, t.args with
  | "assign", [l, rv] => do
    let l ← num l
    if let some ws := c.wide.lookup l then
      -- a struct: a copy of a struct local, or a load of struct `with_storage` memory
      let src ← match rv.name, rv.args with
        | "operand", [o] => match o.name, o.args with
          | "copy", [m] => do c.wideLocal (← num m)
          | _, _ => throw s!"a struct from {o} is outside the subset"
        | "load", [p] => do
          match ← c.wordsAt p with
          | some (.slots ks, _) => pure ks
          | some (.mem q off, s) =>
            if s.words.length != ws.length then throw "structs of different sizes"
            return ⟨← s.load (← c.local q) off ws next, next + memTemps⟩
          | none => throw s!"a struct load from {p} is outside the subset"
        | "extract", [x, .num v, .num f] => c.extract x v f
        -- a struct built from its fields' words (a slice from a pointer and a length, say). A
        -- field is of a smaller type, so no word of the target is read
        | "construct", [τ, .num k, .list xs] => do
          let os := (← xs.mapM (operandWords c)).flatten
          -- an enum: the variant's number, then its fields; the words after them are left
          if c.enumOf τ then
            if 1 + os.length > ws.length then throw s!"an enum of {ws.length} words from {os.length}"
            return ⟨(ws.zip (.const (BitVec.ofNat 32 k) :: os)).map fun (d, o) => .assign d (.use o), next⟩
          if k != 0 then throw s!"variant {k} of a struct"
          if os.length != ws.length then throw s!"a struct of {ws.length} words from {os.length}"
          return ⟨(ws.zip os).map fun (d, o) => .assign d (.use o), next⟩
        | _, _ => throw s!"a struct from {rv} is outside the subset"
      if src.length != ws.length then throw "structs of different sizes"
      return ⟨(ws.zip src).map fun (d, x) => .assign d (.use (.loc x)), next⟩
    rvalue c (← c.local l) next rv
  | "store", [p, v] => do
    -- a struct or an enum, or a field of one
    match ← c.wordsAt p with
    | some (.mem q off, s) =>
      let xs ← operandWords c v
      if s.words.length != xs.length then throw "structs of different sizes"
      return ⟨← s.store (← c.local q) off xs next, next + memTemps⟩
    | some (.slots ks, _) =>
      let xs ← operandWords c v
      if ks.length != xs.length then throw "structs of different sizes"
      return ⟨(ks.zip xs).map fun (k, x) => .assign k (.use x), next⟩
    | none => pure ()
    let v ← operand c v
    match ← place c next p with
    | (.slot k, n) => return ⟨[.assign k (.use v)], n⟩
    | (.mem pre a k, n) => return ⟨pre ++ [.store k.width a v], n⟩
  | "with_storage", [p, τ, b] => do
    -- an array, of words or of narrow integers: a run of `n` frame words, `p` its address (`Mir.Rvalue.addrOf`;
    -- element `e` is local `next + n − 1 − e`). `p` is then an ordinary pointer: its address
    -- may go anywhere, and the locals of the run are never read or written as locals.
    -- One of 32 words or more starts at a line (128 bytes), as the kernels want their buffers, and one
    -- whose type asks for `al` bytes (`Cx.aligns`) at a multiple of them: the run is `al / 4 - 1` words
    -- longer, and `p` the first such address in it.
    if let some n := c.stackWords τ then
      let p ← num p
      let pl ← c.local p
      let al := max (if n < 32 then 4 else 128) ((c.aligns.lookup p).getD 4)
      let gap := al / 4 - 1
      let r ← body c (next + n + gap) b
      if gap == 0 then return ⟨.assign pl (.addrOf (next + n - 1)) :: r.stmts, r.next⟩
      return ⟨[.assign pl (.addrOf (next + n + gap - 1)),
               .assign pl (.binary .add (.loc pl) (.const (BitVec.ofNat 32 (al - 4)))),
               .assign pl (.binary .and (.loc pl) (.const (BitVec.ofNat 32 (2 ^ 32 - al))))] ++ r.stmts, r.next⟩
    let w := (← c.words τ).length
    let p ← num p
    -- its address is used (`Cx.framed`): a run of frame words, as for an array, its parts
    -- where Rattle's layout puts them (`Shape.arrangement`)
    if c.framed.contains p then
      let w := (max 1 (← (← c.shape τ).extent).size + 3) / 4
      let r ← body c (next + w) b
      return ⟨.assign (← c.local p) (.addrOf (next + w - 1)) :: r.stmts, r.next⟩
    -- the memory becomes fresh locals (one per word), as no address of it escapes (`Cx.local`
    -- refuses that, and `slotAddrs` checks the one exception)
    body { c with storage := (p, next) :: c.storage, slotWidth := (p, w) :: c.slotWidth }
      (next + w) b
  | "call", [l, f, args] => do
    -- a foreign function (`extern "C"`): `callC` of its proved kernel (`foreignOf`)
    if let ("function", [.num id, .list []]) := (f.name, f.args) then
      if let some g := c.foreigns.lookup id then
        let os ← match args with
          | .list xs => xs.mapM (operand c)
          | _ => throw "the arguments are not a list"
        if os.length != g.kinds.length then
          throw s!"{g.sym} takes {g.kinds.length} arguments, the call gives {os.length}"
        return ⟨[.call (← c.local (← num l)) (.foreign g) os], next⟩
    let callee ← match f.name, f.args with
      | "function", [id, .list []] => do
        let id ← num id
        match c.names.lookup id with
        | some n => pure n
        | none => throw s!"the callee {id} is not compiled"
      | _, _ => match methodCallee c.impls c.terms f with
        | some id => match c.names.lookup id with
          | some n => pure n
          | none => throw s!"the method callee {id} is not compiled"
        | none => throw s!"the call of {f} is outside the subset (only non-generic functions and methods of known impls)"
    -- a struct argument goes as its words
    let args ← match args with
      | .list xs => xs.flatMapM fun a => match a.name, a.args with
        -- an argument the callee does not use (`cutAbortingCalls`): zeros, one per word
        | "unread", [m] => do
          let some τ := c.tys[← num m]? | throw s!"there is no local {m}"
          pure (List.replicate (← c.words τ).length (.const 0#32))
        | "copy", [m] => do
          let m ← num m
          match c.wide.lookup m with
          | some ws => pure (ws.map Operand.loc)
          | none => pure [← operand c a]
        | _, _ => do pure [← operand c a]
      | _ => throw "the arguments are not a list"
    -- a struct or enum result of more than one word: written by the callee to a run of frame
    -- words whose address is its hidden last parameter, then loaded word by word (as an array
    -- result, docs/BACKEND.md)
    if let some ws := c.wide.lookup (← num l) then
      if let [x] := ws then return ⟨[.call x (.fn callee) args], next⟩
      let w := ws.length
      let a := next + w
      let r := next + w + 1
      let t := next + w + 2
      let loads := ws.zipIdx.flatMap fun (x, e) =>
        [.assign t (.binary .add (.loc a) (.const (BitVec.ofNat 32 (4 * e)))),
         .assign x (.load .bits32 (.loc t))]
      return ⟨[.assign a (.addrOf (next + w - 1)), .call r (.fn callee) (args ++ [.loc a])] ++ loads,
        next + w + 3⟩
    return ⟨[.call (← c.local (← num l)) (.fn callee) args], next⟩
  | "cond", [o, a, b] => do
    let o ← operand c o
    let ra ← body c next a
    let rb ← body c ra.next b
    return ⟨[.cond o ra.stmts rb.stmts], rb.next⟩
  | "switch", [o, arms] => do
    let o ← operand c o
    switch c next o arms
  | "block", [b] => do let r ← body c next b; return ⟨[.block r.stmts], r.next⟩
  | "loop", [b] => do let r ← body c next b; return ⟨[.loop r.stmts], r.next⟩
  | "exit", [d] => return ⟨[.exit (← num d)], next⟩
  | "return", [o] => do
    -- a struct or enum of more than one word: its words to the hidden result address
    if let ("copy", [.num m]) := (o.name, o.args) then
      if let some ws := c.wide.lookup m then
        if let [x] := ws then return ⟨[.ret (.loc x)], next⟩
        let some (out, n) := c.outPtr | throw "a struct returned by a function whose result is no struct"
        if n != ws.length then throw s!"a struct of {ws.length} words returned as one of {n}"
        let t := next
        let stores := ws.zipIdx.flatMap fun (x, e) =>
          [.assign t (.binary .add (.loc out) (.const (BitVec.ofNat 32 (4 * e)))),
           .store .bits32 (.loc t) (.loc x)]
        return ⟨stores ++ [.ret (.const 0#32)], next + 1⟩
    return ⟨[.ret (← operand c o)], next⟩
  | "label", [_] => return ⟨[], next⟩
  -- undefined behaviour if reached, so any code is right; the front end puts it after exits
  | "unreachable", [] => return ⟨[], next⟩
  | "abort", [_] => return ⟨[.abort], next⟩
  | other, _ => throw s!"the statement {other} is outside the subset"

/-- A switch as tests: `t := o == k₁ | o == k₂ …`, then `cond t arm rest`. -/
partial def switch (c : Cx) (next : Nat) (o : Operand) (arms : T) : M Out := do
  match arms.name, arms.args with
  | "otherwise", [b] => body c next b
  | "arm", [.list keys, b, rest] => do
    let t := next
    let u := next + 1
    let keys ← keys.mapM num
    let tests := match keys with
      | [] => [Stmt.assign t (.use (.const 0#32))]
      | k :: ks => test t .isEqual o (.const (BitVec.ofNat 32 k)) false ++
          ks.flatMap fun k => test u .isEqual o (.const (BitVec.ofNat 32 k)) false ++
            [.assign t (.binary .or (.loc t) (.loc u))]
    let ra ← body c (next + 2) b
    let rr ← switch c ra.next o rest
    return ⟨tests ++ [.cond (.loc t) ra.stmts rr.stmts], rr.next⟩
  | _, _ => throw s!"the arms {arms} are not understood"

partial def body (c : Cx) (next : Nat) (t : T) : M Out := do
  match t.name, t.args with
  | "skip", [] => return ⟨[], next⟩
  | "seq", [s, rest] => do
    if let some (out, rest') ← arrayValue c next s rest then
      let b ← body c out.next rest'
      return ⟨out.stmts ++ b.stmts, b.next⟩
    let a ← stmt c next s
    let b ← body c a.next rest
    return ⟨a.stmts ++ b.stmts, b.next⟩
  | other, _ => throw s!"the body {other} is not understood"
end

/-! ### The one escaping address: the drop of a `&mut`

The front end drops a `&mut` slice argument by calling `Drop::drop` with the address of its
`with_storage` memory, a function whose body ignores it (`core::slice::_::drop`). That address
is the one use of such memory besides loads and stores. `slotAddrs` checks, for every local `a`
that is ever assigned the address of `with_storage` memory, that the value read from `a` is
that address only as the sole argument of the very next statement, a call whose callee never
reads its parameter; every other read of `a` must come after an ordinary assignment to `a` in
the same statement list, with no other write of `a` in between. Then the address can be a
placeholder (0): nothing reads it. -/

/-- Whether statement `t` writes local `a` (`assign a _`, or a call's result). -/
partial def writes (a : Nat) (t : T) : Bool :=
  match t with
  | .app _ as => match t.name, as with
    | "assign", [.num l, _] => l == a
    | "call", [.num l, _, _] => l == a
    | _, _ => as.any (writes a)
  | .record fs => fs.any fun (_, v) => writes a v
  | .list xs => xs.any (writes a)
  | _ => false

/-- The parameters a function's MIR never mentions. -/
def unreadParams (t : T) : List Nat :=
  let r := match t.name, t.args with
    | "some", [r] => r
    | _, _ => t
  match r.field "parameters", r.field "body" with
  | some (.list ps), some b => (List.range ps.length).filter fun i => !mentions i b
  | _, _ => []

/-- How often local `a` is assigned (`assign a _` or the result of `call a _ _`). -/
partial def assignCount (a : Nat) (t : T) : Nat :=
  match t with
  | .app _ as =>
    let here := match t.name, as with
      | "assign", [.num l, _] | "call", [.num l, _, _] => if l == a then 1 else 0
      | _, _ => 0
    here + (as.map (assignCount a)).sum
  | .record fs => (fs.map fun (_, v) => assignCount a v).sum
  | .list xs => (xs.map (assignCount a)).sum
  | _ => 0

/-! ### A filled temporary moved into a variable

The reference front end builds `let mut a = [x; n]` in a temporary `T` and then moves it into
`a`'s storage `*D`:

    seq (with_storage T τ (… ; v := [x; n]; *T := v;
                           { { w := *T; *D := w; exit 1 }; unreachable })) R

`fuseTemps` writes the value into `*D` directly, `… ; v := [x; n]; *D := v; R`, without `T`'s
storage, so that a frame holds the array once (`bitrev_at`: two arrays of 1024 words, not four).
On by default (`function`'s `fuse`; the test driver's `RATTLE_FUSE=0` turns it off). The proved
AnTT `translate` fuses the same site (docs/TRANSLATION.md, the fused temporary).
It is the same at every step: `T` is fresh, stored once and read back at once, `w` is read only
by the store to `*D`, and `exit 1` from the inner block lands after the outer one, which ends
the temporary's scope. -/

/-- `deref (copy q) τ`: `(q, τ)`. -/
def derefOf (t : T) : Option (Nat × T) := match t.name, t.args with
  | "deref", [q, τ] => (localOf q).map (·, τ)
  | _, _ => none

/-- The move `{ { w := *T; *D := w; exit 1 }; unreachable }`: `(T, w, *D, τ of the load)`. -/
def moveBlock (b : T) : Option (Nat × Nat × T × T) := do
  let ("block", [b1]) := (b.name, b.args) | none
  let [inner, unr] ← seqList b1 | none
  if unr.name != "unreachable" then none
  let ("block", [b2]) := (inner.name, inner.args) | none
  let [ld, st, ex] ← seqList b2 | none
  let ("assign", [.num w, rv]) := (ld.name, ld.args) | none
  let ("load", [src]) := (rv.name, rv.args) | none
  let (t, τ) ← derefOf src
  let ("store", [dst, v]) := (st.name, st.args) | none
  if localOf v != some w then none
  let ("exit", [.num 1]) := (ex.name, ex.args) | none
  some (t, w, dst, τ)

/-- The temporary `with_storage tp τ b` fused into its target (see above): the statements that
replace it, or `none` if it is not of that shape. -/
def fuseTemp (whole : T) (tp : Nat) (τ b : T) : Option (List T) := do
  let ss ← seqList b
  let k := ss.length
  if k < 3 then none
  let pre := ss.take (k - 2)
  let [stT, mv] := ss.drop (k - 2) | none
  let .app sh [dT, v] := stT | none
  if stT.name != "store" then none
  let (t1, τ1) ← derefOf dT
  let vl ← localOf v
  let (t2, w, dD, τ2) ← moveBlock mv
  let (d, τ3) ← derefOf dD
  if t1 != tp || t2 != tp || d == tp || w == vl then none
  if [τ1, τ2, τ3].any (·.toString != τ.toString) then none
  -- the value is a fill: `v := [x; n]` right before its store
  let last ← pre.getLast?
  let ("assign", [.num vl', rv]) := (last.name, last.args) | none
  let ("intrinsic", [r, _]) := (rv.name, rv.args) | none
  if vl' != vl || r.name != "repeat" then none
  if !(pre.all fun s => s.name == "assign" && !mentions tp s) then none
  if mentionCount tp whole != 2 || mentionCount w whole != 2 || mentionCount vl whole != 2 then none
  some (pre ++ [.app sh [dD, v]])

/-- Every filled temporary of a body fused into its target (`fuseTemp`). -/
partial def fuseTemps (whole : T) : T → T
  | .app h as =>
    let as := as.map (fuseTemps whole)
    let t := T.app h as
    match t.name, as with
    | "seq", [s, rest] => match s.name, s.args with
      | "with_storage", [.num tp, τ, b] => match fuseTemp whole tp τ b with
        | some ss => ss.foldr (fun x r => .app h [x, r]) rest
        | none => t
      | _, _ => t
    | _, _ => t
  | .record fs => .record (fs.map fun (k, v) => (k, fuseTemps whole v))
  | .list xs => .list (xs.map (fuseTemps whole))
  | t => t

/-- The pointers of the `with_storage` arrays of a body (`isArray` of the type). -/
partial def storageArrays (isArray : T → Bool) (t : T) : List Nat :=
  match t with
  | .app _ as =>
    (match t.name, as with
      | "with_storage", [.num p, τ, _] => if isArray τ then [p] else []
      | _, _ => []) ++ as.flatMap (storageArrays isArray)
  | .record fs => fs.flatMap fun (_, v) => storageArrays isArray v
  | .list xs => xs.flatMap (storageArrays isArray)
  | _ => []

/-- The statements of a body, flattened (for the simple scans below). -/
partial def allNodes (t : T) : List T :=
  match t with
  | .app _ as => t :: as.flatMap allNodes
  | .record fs => fs.flatMap fun (_, v) => allNodes v
  | .list xs => xs.flatMap allNodes
  | _ => []

/-- The locals that hold the value of a pointer parameter and nothing else (`Cx.copyOk`): a
parameter `i` (of `isPtr` type) that is never assigned, and a local `q` assigned once, by
`q := *s`, where `s` is `with_storage` memory whose one store is `*s := i`. The reference front
end passes every parameter that way. -/
def inputLocals (params : List T) (isPtr : T → Bool) (b : T) : List Nat :=
  let ps := (params.zipIdx.filter fun (τ, i) => isPtr τ && assignCount i b == 0).map (·.2)
  let ns := allNodes b
  let ptrOf := fun (p : T) => match p.name, p.args with
    | "deref", [q, _] => match q.name, q.args with
      | "copy", [.num l] => some l
      | _, _ => none
    | _, _ => none
  -- `s` with exactly one store, of a parameter in `ps`
  let stores := fun (s : Nat) => ns.filter fun n => n.name == "store" &&
    (match n.args with | [dst, _] => ptrOf dst == some s | _ => false)
  let slotOf := fun (s : Nat) => match stores s with
    | [n] => match n.args with
      | [_, v] => match v.name, v.args with
        | "copy", [.num i] | "move", [.num i] => ps.contains i
        | _, _ => false
      | _ => false
    | _ => false
  let qs := ns.filterMap fun n => match n.name, n.args with
    | "assign", [.num q, rv] => match rv.name, rv.args with
      | "load", [src] => match ptrOf src with
        | some s => if slotOf s && assignCount q b == 1 then some q else none
        | none => none
      | _, _ => none
    | _, _ => none
  ps ++ qs

/-- The `with_storage` pointers of a body. -/
partial def storages (isArray : T → Bool) (t : T) : List Nat :=
  match t with
  | .app _ as => match t.name, as with
    -- a stack array's address may escape (`stmt`, `with_storage`): it is no slot
    | "with_storage", [.num p, τ, b] =>
      (if isArray τ then [] else [p]) ++ storages isArray b
    | _, _ => as.flatMap (storages isArray)
  | .record fs => fs.flatMap fun (_, v) => storages isArray v
  | .list xs => xs.flatMap (storages isArray)
  | _ => []

/-- `address_of` of (a field of) `with_storage` memory. -/
def isSlotAddr (slots : List Nat) (rv : T) : Bool :=
  match rv.name, rv.args with
  | "address_of", [p] =>
    let rec base : Nat → T → Bool
      | 0, _ => false
      | f + 1, p => match p.name, p.args with
        | "deref", [q, _] => match q.name, q.args with
          | "copy", [.num l] => slots.contains l
          | _, _ => false
        | "field_of", [inner, _, _] => base f inner
        | _, _ => false
    base 8 p
  | _, _ => false

/-- What local `a` holds at a point: an ordinary value assigned in this statement list (`fresh`),
the address of `with_storage` memory (`addr`), or not known (`stale`). -/
inductive AState where
  | fresh | addr | stale
  deriving BEq

/-- Walks statement `t` from state `st` (see above); `ok` decides the callee of a drop call:
whether it never reads parameter 0. -/
partial def scan (slots : List Nat) (ok : T → Bool) (a : Nat) (st : AState) (t : T) :
    M AState := do
  let need (x : T) : M Unit :=
    if mentions a x && st != .fresh then throw s!"local {a} may hold the address of with_storage memory where it is read"
    else pure ()
  let after (b : T) : AState := if writes a b then .stale else st
  match t.name, t.args with
  | "seq", [x, rest] =>
    -- the drop: `a := &slot` and right after it a call with `a` as its only argument
    match x.name, x.args, rest.name, rest.args with
    | "assign", [.num l, rv], "seq", [y, rest'] =>
      if l == a && isSlotAddr slots rv then
        match y.name, y.args with
        | "call", [.num r, f, .list [arg]] =>
          if arg.name == "copy" && (match arg.args with | [.num x] => x == a | _ => false) &&
              r != a && ok f then
            scan slots ok a .addr rest'
          else
            if mentions a y then throw s!"local {a} holds the address of with_storage memory where it is read"
            scan slots ok a .addr rest
        | _, _ =>
          if mentions a y then throw s!"local {a} holds the address of with_storage memory where it is read"
          scan slots ok a .addr rest
      else
        let st ← scan slots ok a st x
        scan slots ok a st rest
    | _, _, _, _ =>
      let st ← scan slots ok a st x
      scan slots ok a st rest
  | "skip", [] | "label", [_] | "unreachable", [] | "abort", [_] => pure st
  | "assign", [.num l, rv] => do
    need rv
    pure (if l == a then (if isSlotAddr slots rv then .addr else .fresh) else st)
  | "call", [.num l, _, args] => do need args; pure (if l == a then .fresh else st)
  | "store", [p, v] => do need p; need v; pure st
  | "exit", [_] => pure st
  | "return", [o] => do need o; pure st
  | "with_storage", [_, _, b] => scan slots ok a st b
  | "cond", [o, x, y] => do
    need o
    let s1 ← scan slots ok a st x
    let s2 ← scan slots ok a st y
    pure (if s1 == s2 then s1 else .stale)
  | "switch", [o, arms] => do
    need o
    let rec armsOf : Nat → T → List T
      | 0, _ => []
      | f + 1, t => match t.name, t.args with
        | "otherwise", [b] => [b]
        | "arm", [_, b, rest] => b :: armsOf f rest
        | _, _ => [t]
    for b in armsOf 10000 arms do let _ ← scan slots ok a st b
    pure (after arms)
  | "block", [b] => do let _ ← scan slots ok a st b; pure (after b)
  | "loop", [b] => do
    let _ ← scan slots ok a (if writes a b then .stale else st) b
    pure (after b)
  | other, _ => throw s!"the statement {other} is not understood (slotAddrs)"

/-- The check above, for every local that is assigned the address of `with_storage` memory;
`true` if there is one. -/
partial def slotAddrs (params : Nat) (ok : T → Bool) (isArray : T → Bool) (b : T)
    (framed : List Nat := []) : M Bool := do
  let slots := (storages isArray b).filter (!framed.contains ·)
  let rec targets : T → List Nat
    | .app h as => match (T.app h as).name, as with
      | "assign", [.num l, rv] => if isSlotAddr slots rv then [l] else as.flatMap targets
      | _, _ => as.flatMap targets
    | .record fs => fs.flatMap fun (_, v) => targets v
    | .list xs => xs.flatMap targets
    | _ => []
  let ts := (targets b).eraseDups
  for a in ts do
    let _ ← scan slots ok a (if a < params then .fresh else .stale) b
  return !ts.isEmpty

/-! ### A struct around an array

`#[repr(C, align(128))] struct Line { words: [u32; 32] }` is how a program gives a kernel's buffer its
alignment. Such a struct, with one field, an array of words, that fills it without padding, has the bytes of
its array. `unwrapArrays` takes it away before anything else looks at the body: the type is the array's,
its field the place itself, building one and taking its field are copies. What is left of it is the
alignment of `with_storage` memory (`Cx.aligns`). An array local has no address that the program sees, so its block needs no
alignment. Every other struct with an array in it is refused, as before. -/

/-- `τ` with all its parts looked up, arrays of arrays too. -/
def Cx.closed (c : Cx) : Nat → T → T
  | 0, τ => τ
  | f + 1, τ => match c.resolve 8 τ with
    | .app h [el, n] => if (T.app h [el, n]).name == "array" then .app "array" [c.closed f el, n] else .app h [el, n]
    | τ => τ

/-- For a struct around an array (see above): the array and the struct's alignment. -/
def arrayStruct (types : List (Nat × T)) (id : Nat) : M (Option (T × Nat)) := do
  let some d := types.lookup id | return none
  let ("some", [d]) := (d.name, d.args) | return none
  let some (.list [.list [field]]) := d.field "variants" | return none
  let some (.num 0) := (d.field "generics").bind (·.field "parameter_count") | return none
  let some (.list terms) := (d.field "generics").bind (·.field "terms") | return none
  let c : Cx := { names := [], tys := [], storage := [], terms }
  let τ := c.closed 8 field
  let some n := c.arrayOf τ | return none
  let some repr := d.field "repr" | return none
  let some (.num al) := repr.field "align" | return none
  let isNone := fun (k : String) => (repr.field k).map (·.name) == some "none"
  if !(isNone "tag" && isNone "valid") then return none
  let al := max 4 al
  if !(al.isPowerOfTwo && al ≤ 2 ^ 16) then throw s!"the struct {id}: alignment {al} is outside the subset"
  if 4 * n % al != 0 then throw s!"the struct {id}: its array of {4 * n} bytes leaves padding at alignment {al}, outside the subset"
  return some (τ, al)

/-- A body without the structs around arrays: its record's terms, its body, and the alignment of its
`with_storage` memories. `tys` are the types of all locals. The terms are the old ones where there is no such struct. -/
partial def unwrapArrays (c : Cx) (b : T) : M (Option (List T × T × List (Nat × Nat))) := do
  let wraps ← c.terms.mapM fun tm => match tm.name, tm.args with
    | "named_term", [.num id, .list []] => arrayStruct c.types id
    | _, _ => pure none
  if wraps.all (·.isNone) then return none
  let wrapOf := fun (τ : T) => match (c.resolve 8 τ).name, (c.resolve 8 τ).args with
    | "generic", [.num k] => (wraps[k]?).join
    | _, _ => none
  -- the alignment of a type: that of the struct, or of an array's elements
  let rec alignOf : Nat → T → Nat
    | 0, _ => 4
    | f + 1, τ => match wrapOf τ with
      | some (_, al) => al
      | none => match (c.resolve 8 τ).name, (c.resolve 8 τ).args with
        | "array", [el, _] => alignOf f el
        | _, _ => 4
  -- whether a place is such a struct
  let rec placeTy : Nat → T → Option T
    | 0, _ => none
    | f + 1, p => match p.name, p.args with
      | "deref", [_, τ] => some τ
      | "further", [q, _] => placeTy f q
      | "element_of", [q, _] => match (placeTy f q).map (c.resolve 8 ·) with
        | some arr => match arr.name, arr.args with
          | "array", [el, _] => some el
          | _, _ => none
        | none => none
      | "field_of", [q, .num 0, .num 0] => ((placeTy f q).bind wrapOf).map (·.1)
      | _, _ => none
  let rec go (t : T) : T := match t with
    | .app h as =>
      let as' := as.map go
      match t.name, as with
      | "field_of", [q, .num 0, .num 0] => if ((placeTy 32 q).bind wrapOf).isSome then as'.headD t else .app h as'
      | "construct", [τ, .num 0, .list [_]] => match wrapOf τ, as' with
        | some _, [_, _, .list [x]] => .app "operand" [x]
        | _, _ => .app h as'
      | "extract", [x, .num 0, .num 0] =>
        let of := match x.name, x.args with
          | "copy", [.num l] | "move", [.num l] => c.tys[l]?.bind wrapOf
          | _, _ => none
        if of.isSome then .app "operand" [x] else .app h as'
      | _, _ => .app h as'
    | .record fs => .record (fs.map fun (k, v) => (k, go v))
    | .list xs => .list (xs.map go)
    | t => t
  let rec aligns (t : T) : List (Nat × Nat) := match t with
    | .app _ as => (match t.name, as with
        | "with_storage", [.num p, τ, _] => if 4 < alignOf 8 τ then [(p, alignOf 8 τ)] else []
        | _, _ => []) ++ as.flatMap aligns
    | .record fs => fs.flatMap fun (_, v) => aligns v
    | .list xs => xs.flatMap aligns
    | _ => []
  let terms := (c.terms.zip wraps).map fun (tm, w) => match w with
    | some (τ, _) => .app "type_term" [τ]
    | none => tm
  return some (terms, go b, aligns b)

/-- `a := v; b := a` for array locals, where nothing else reads `a`: `b := v`. A struct built from an array leaves such copies. -/
partial def joinCopies (isArray : Nat → Bool) (whole t : T) : T := match t with
  | .app h as => match t.name, as with
    | "seq", [.app hs [.num a, v], .app h2 [s2, rest]] =>
      let next := (match s2.name, s2.args with
        | "assign", [.num b, o] => match o.name, o.args with
          | "operand", [x] => if localOf x == some a then some b else none
          | _, _ => none
        | _, _ => none)
      match next with
      | some b =>
        if (T.app hs [.num a, v]).name == "assign" && (T.app h2 [s2, rest]).name == "seq" && a != b && isArray a && isArray b
            && mentionCount a whole == 2 then
          joinCopies isArray whole (.app h [.app hs [.num b, v], rest])
        else .app h (as.map (joinCopies isArray whole))
      | none => .app h (as.map (joinCopies isArray whole))
    | _, _ => .app h (as.map (joinCopies isArray whole))
  | .record fs => .record (fs.map fun (k, v) => (k, joinCopies isArray whole v))
  | .list xs => .list (xs.map (joinCopies isArray whole))
  | t => t

/-- A translated function and what `structEscapes` has to know of its MIR. -/
structure FnInfo where
  fn : Fn
  /-- The locals that the MIR uses as pointers to a struct, an enum or a `bool`. -/
  structPtrs : List Nat
  /-- Locals whose MIR type is an integer, `bool` or `()`: they never hold a pointer, as the
  casts between pointers and integers are refused (`numeric`). -/
  ints : List Nat
  /-- Whether the result is such a word. -/
  intResult : Bool
  /-- Whether the result is a struct or enum of more than one word (through the hidden address). -/
  structResult : Bool
  /-- The parameters that are narrow integers, and whether the result is one: neither may cross to C (`structEscapes`). -/
  narrowParams : List Nat := []
  narrowResult : Bool := false

/-- The `with_storage` memories whose address the body takes, with their types. -/
def addressTaken (b : T) : List (Nat × T) :=
  let ns := allNodes b
  (ns.filterMap fun n => match n.name, n.args with
    | "with_storage", [.num p, τ, _] => some (p, τ)
    | _, _ => none).filter fun (p, _) => ns.any (isSlotAddr [p] ·)

/-- One function, `some record { … }` as `antt nf` prints `Whole.functions id`. `unread` gives
the parameters each function never reads (`unreadParams`); `types` the struct definitions. -/
def functionWith (names : Names) (impls : Impls) (name : String) (t : T)
    (types : List (Nat × T) := []) (unread : List (Nat × List Nat) := [])
    (target : Target := .x86_64) (foreigns : List (Nat × Foreign) := []) (fuse : Bool := true)
    (specialized : Bool := false) (statics : List (Nat × Except String Nat) := []) : M FnInfo := do
  let r ← match t.name, t.args with
    | "some", [r] => pure r
    | "none", [] => throw "the front end has no MIR for it"
    | _, _ => pure t
  let field (k : String) : M T := match r.field k with
    | some v => pure v
    | none => throw s!"the record has no field {k}"
  let g ← field "generics"
  -- a generic function (the methods of known impls, such as `Drop` for a `&mut` slice, are
  -- such functions) is compiled once, for all instances: only when its body never names a
  -- generic parameter; calls with generic arguments are refused where they are met
  let pc ← match g.field "parameter_count" with
    | some (.num pc) => pure pc
    | _ => throw "generics"
  if pc > 0 then
    let uses := (paramUses pc r).eraseDups
    if !uses.isEmpty then
      throw s!"generic bodies not supported: the body names generic parameter(s) {uses} of {pc}"
  let params ← match ← field "parameters" with
    | .list xs => pure xs
    | _ => throw "parameters"
  let vars ← match ← field "variables" with
    | .list xs => pure xs
    | _ => throw "variables"
  let terms ← match g.field "terms" with
    | some (.list xs) => pure (genericIndex pc xs)
    | _ => throw "terms"
  -- array locals with more than one assignment (`splitArray`)
  let mut vars := vars
  let mut b ← field "body"
  -- structs around arrays (`unwrapArrays`)
  let unwrapped ← unwrapArrays { names, types, tys := params ++ vars, storage := [], terms } b
  let (terms, aligns) := match unwrapped with
    | some (terms, _, aligns) => (terms, aligns)
    | none => (terms, [])
  if let some (_, b', _) := unwrapped then b := b'
  for (τ, l) in vars.zipIdx do
    if (({ names, tys := [], storage := [], terms } : Cx).arrayOf τ).isSome && 1 < mentionCount (params.length + l) b then
      let first := params.length + vars.length
      let (b', last) := (splitArray (params.length + l) b).run first
      b := b'
      vars := vars ++ List.replicate (last - first) τ
  let n := params.length + vars.length
  let c0 : Cx := { foreigns, target, names, impls, types, tys := params ++ vars, storage := [], terms, specialized, aligns, statics }
  if unwrapped.isSome then b := joinCopies (fun l => ((params ++ vars)[l]?.bind c0.arrayOf).isSome) b b
  for τ in params do let _ ← c0.words τ
  -- an array result goes to memory whose address is a hidden last parameter
  let resT ← field "result"
  let resultWords := match c0.arrayOf resT with
    | some w => some w
    -- a struct or enum result of more than one word goes there too
    | none => match c0.words resT with
      | .ok ws => if ws.length > 1 then some ws.length else none
      | .error _ => none
  if resultWords.isNone then
    if (← c0.words resT).length != 1 then throw s!"the result type {resT} has no words"
  -- struct locals: their first word is the local itself, the others go after all locals
  let mut wide : List (Nat × List Nat) := []
  let mut extra := n
  for (τ, l) in (params ++ vars).zipIdx do
    let ws ← (c0.words τ).toOption.getD [.unit] |> pure
    if ws.length > 1 || (ws.length == 1 && c0.structOf τ) then
      wide := wide ++ [(l, l :: (List.range (ws.length - 1)).map (extra + ·))]
      extra := extra + ws.length - 1
  -- with a struct parameter, the arguments come as words, one after the other: copied first to
  -- temporaries, then to the parameters' locals
  let flat := params.length.fold (fun i _ acc => acc ++ ((wide.lookup i).getD [i])) []
  let entry : List Stmt := if flat.length == params.length then [] else
    (flat.zipIdx.map fun (_, j) => Stmt.assign (extra + j) (.use (.loc j))) ++
    (flat.zipIdx.map fun (d, j) => Stmt.assign d (.use (.loc (extra + j))))
  let next := if entry.isEmpty then extra else extra + flat.length
  -- the hidden parameter (the result's address): copied first, before anything writes its
  -- local, which is one of the function's own
  let (outPtr, entry, next) := match resultWords with
    | some w => (some (next, w), Stmt.assign next (.use (.loc flat.length)) :: entry, next + 1)
    | none => (none, entry, next)
  -- with `fuse` (the default): filled temporaries straight into their variables (`fuseTemps`)
  b := if fuse then fuseTemps b b else b
  -- array locals: taken as pairs (`fusedLocals`), or a block of frame words each, the array's
  -- first word at the run's lowest address (its last local)
  let isArray := fun (l : Nat) => l ≥ params.length && ((params ++ vars)[l]?.bind c0.stackWords).isSome
  let fused := fusedLocals isArray b
  let mut blocks : List (Nat × (Nat × Nat)) := []
  let mut next := next
  for (τ, l) in vars.zipIdx do
    let l := l + params.length
    if let some w := c0.arrayOf τ then
      if !fused.contains l && mentionCount l b > 0 then
        blocks := blocks ++ [(l, (next + w - 1, w))]
        next := next + w
  -- the callee of a drop call: one that never reads its parameter 0
  let ok := fun (f : T) =>
    let id := match f.name, f.args with
      | "function", [.num id, .list []] => some id
      | _, _ => methodCallee impls terms f
    match id with
    | some id => ((unread.lookup id).getD []).contains 0
    | none => false
  let isArr := fun (τ : T) => (c0.stackWords τ).isSome
  -- `with_storage` memory whose address goes further than `slotAddrs` allows: a struct, an enum
  -- or one word gets frame words of its own, and its address is an ordinary pointer
  let (dead, framed) ← match slotAddrs params.length ok isArr b with
    | .ok d => pure (d, [])
    | .error e => do
      let framed ← (addressTaken b).filterMapM fun (p, τ) => do
        if isWord (c0.resolve 8 τ) then pure (some p)
        else match c0.shape τ with
          | .ok (.word .bool _) => pure (some p)
          | .ok (.word ..) | .error _ => pure none
          | .ok s => do let _ ← s.arrangement; pure (some p)
      if framed.isEmpty then throw e
      pure (← slotAddrs params.length ok isArr b framed, framed)
  let stArrays := (storageArrays isArr b).filter (assignCount · b == 0)
  let inputs := inputLocals params (fun τ => match (c0.resolve 8 τ).name with
    | "non_null" | "raw_pointer" => true
    | _ => false) b
  let out ← body { c0 with wide, deadAddr := dead, framed, blocks, fused, outPtr, stArrays, inputs } next b
  let slots := (storages isArr b).filter (!framed.contains ·)
  -- a `bool` counts too: its one byte in memory is no word either
  let isNamed := fun (τ : T) => match (c0.resolve 8 τ).name, (c0.resolve 8 τ).args with
    | "bool", _ => true
    | "generic", [.num k] => (terms[k]?.map (·.name == "named_term")).getD true
    | _, _ => false
  let structPtrs := ((allNodes b).filterMap fun n => match derefOf n with
    | some (l, τ) => if isNamed τ && !slots.contains l then some l else none
    | none => none) ++ ((addressTaken b).filterMap fun (p, τ) =>
      if isNamed τ && framed.contains p then some p else none)
  let isInt := fun (k : Ty32) => k matches .u32 | .i32 | .u16 | .i16 | .u8 | .i8 | .usize | .bool | .unit
  let ints := (params ++ vars).zipIdx.flatMap fun (τ, l) =>
    match c0.words τ with
      | .ok ks => (((wide.lookup l).getD [l]).zip ks).filterMap fun (x, k) => if isInt k then some x else none
      | .error _ => []
  -- the locals that the arguments arrive in: another word than their own at the entry, where the
  -- arguments are more than the parameters
  let arrive := if entry.isEmpty then 0 else flat.length + 1
  return { ints := ints.filter (· ≥ arrive)
           intResult := match ty (c0.resolve 8 resT) with
             | .ok k => isInt k
             | .error _ => false
           fn := { name, params := flat.length + (if outPtr.isSome then 1 else 0),
                   locals := out.next, body := entry ++ out.stmts }
           structPtrs := structPtrs.eraseDups
           structResult := outPtr.isSome && (c0.arrayOf resT).isNone
           narrowParams := (params.flatMap fun τ => ((c0.words τ).toOption.getD [])).zipIdx.filterMap fun (k, j) =>
             if k.isNarrow then some j else none
           narrowResult := (ty (c0.resolve 8 resT)).toOption.any (·.isNarrow) }

/-- `functionWith`, the function alone. -/
def function (names : Names) (impls : Impls) (name : String) (t : T)
    (types : List (Nat × T) := []) (unread : List (Nat × List Nat) := [])
    (target : Target := .x86_64) (foreigns : List (Nat × Foreign) := []) (fuse : Bool := true)
    (specialized : Bool := false) (statics : List (Nat × Except String Nat) := []) : M Fn :=
  (·.fn) <$> functionWith names impls name t types unread target foreigns fuse specialized statics

/-! ## Structs stay inside Rattle

Until C's struct layout is checked against Rattle's, no struct
behind a pointer may reach a foreign function or cross the C boundary at a root. MIR's pointers
have no type, so this is a flow analysis over the whole translated program: words that may be
equal, or lie in the same memory, share a class (unification, without regard to order), a class
has at most one class of what its addresses hold, and the classes of the MIR's struct pointers are
marked. A word that the MIR types as an integer is no pointer and joins no class. It may refuse too
much, never too little. -/

/-- The classes: a union-find forest, what each root's memory holds, and the marked nodes. -/
structure Classes where
  parent : Array Nat := #[]
  held : Array (Option Nat) := #[]

abbrev ClassM := StateM Classes

def newClass : ClassM Nat := modifyGet fun s =>
  (s.parent.size, { parent := s.parent.push s.parent.size, held := s.held.push none })

partial def rootOf (a : Nat) : ClassM Nat := do
  let q := (← get).parent[a]!
  if q == a then return a
  let r ← rootOf q
  modify fun s => { s with parent := s.parent.set! a r }
  return r

partial def unify (a b : Nat) : ClassM Unit := do
  let a ← rootOf a
  let b ← rootOf b
  if a == b then return
  let (ha, hb) := ((← get).held[a]!, (← get).held[b]!)
  modify fun s => { parent := s.parent.set! a b, held := s.held.set! b (hb.or ha) }
  if let (some x, some y) := (ha, hb) then unify x y

def heldBy (a : Nat) : ClassM Nat := do
  let a ← rootOf a
  if let some h := (← get).held[a]! then return h
  let h ← newClass
  modify fun s => { s with held := s.held.set! a (some h) }
  return h

/-- The refusals of a program (see above); `roots` are the functions that C calls. -/
def structEscapes (fns : List FnInfo) (roots : List String) : List String := Id.run do
  let go : ClassM (List String) := do
    -- a class per local, and one per result
    let mut base : List (String × Nat × Nat) := []
    for i in fns do
      let b := (← get).parent.size
      for _ in List.range (i.fn.locals + i.fn.params + 1) do let _ ← newClass
      base := base ++ [(i.fn.name, b, i.fn.locals + i.fn.params)]
    let at? := fun (f : String) => base.lookup f
    let mut externs : List (String × String × Nat × Nat) := []
    let mut errs : List String := []
    for i in fns do
      let some (b, res) := at? i.fn.name | continue
      let word := fun (o : Operand) => match o with
        | .loc l => if i.ints.contains l then none else some (b + l)
        | .const _ => none
      -- a local that is assigned; for one that holds no pointer, a class of its own
      let into := fun (d : Nat) => if i.ints.contains d then newClass else pure (b + d)
      let mut todo := i.fn.body
      while !todo.isEmpty do
        let s :: rest := todo | break
        todo := rest
        match s with
        | .assign d rv => match rv with
          | .use o => if let some x := word o then unify (← into d) x
          | .binary op x y =>
            -- a pointer step, or a pointer rounded up to a line
            if op matches .add | .subtract | .and then
              for o in [x, y] do if let some x := word o then unify (← into d) x
          | .load _ q => if let some x := word q then unify (← into d) (← heldBy x)
          | .elem q _ | .elemH _ q _ => if let some x := word q then unify (← into d) (← heldBy x)
          | .unary _ _ | .addrOf _ => pure ()
        | .store _ q v =>
          if let (some x, some y) := (word q, word v) then unify (← heldBy x) y
        | .call d (.fn g) args =>
          match at? g with
          | some (bg, rg) =>
            let gInts := ((fns.find? (·.fn.name == g)).map (·.ints)).getD []
            for (o, j) in args.zipIdx do
              if let some x := word o then if !gInts.contains j then unify x (bg + j)
            unify (← into d) (bg + rg)
          | none => errs := errs ++ [s!"{i.fn.name}: the callee {g} is not in the program"]
        | .call _ (.foreign g) args =>
          for (o, j) in args.zipIdx do
            if let some x := word o then
              if g.kinds[j]? != some .int then externs := externs ++ [(i.fn.name, g.sym, j, x)]
        | .cond _ x y => todo := x ++ y ++ todo
        | .block x | .loop x => todo := x ++ todo
        | .ret o => if let some x := word o then if !i.intResult then unify (b + res) x
        | .exit _ | .abort => pure ()
    let mut marked : List Nat := []
    for i in fns do
      if let some (b, _) := at? i.fn.name then
        for l in i.structPtrs do marked := (← rootOf (b + l)) :: marked
    -- whether a struct can be reached from a class, through any number of loads
    let reaches := fun (a : Nat) => do
      let mut seen : List Nat := []
      let mut at_ := some a
      let mut found := false
      while at_.isSome do
        let r ← rootOf at_.get!
        if seen.contains r then break
        seen := r :: seen
        if marked.contains r then found := true
        at_ := (← get).held[r]!
      return found
    for (f, sym, j, x) in externs do
      if ← reaches x then errs := errs ++
        [s!"{f}: argument {j} of the foreign function {sym} may point to a struct: refused until C's struct layout is checked"]
    for i in fns do
      if roots.contains i.fn.name then
        for j in i.narrowParams do errs := errs ++
          [s!"{i.fn.name}: parameter {j} of a root that C calls is a narrow integer: refused, as nothing says that C's caller extends it"]
        if i.narrowResult then errs := errs ++
          [s!"{i.fn.name}: the result of a root that C calls is a narrow integer: refused, as nothing says which side extends it"]
        let some (b, res) := at? i.fn.name | continue
        if i.structResult then errs := errs ++
          [s!"{i.fn.name}: a root that C calls returns a struct or enum through memory: refused until C's struct layout is checked"]
        for (x, what) in (((List.range i.fn.params).filter (!i.ints.contains ·)).map fun j => (b + j, s!"parameter {j}")) ++
            [(b + res, "the result")] do
          if ← reaches x then errs := errs ++
            [s!"{i.fn.name}: {what} of a root that C calls may point to a struct: refused until C's struct layout is checked"]
    return errs
  return (go.run {}).1

/-- The callees that a function's MIR names (`call _ (function id _) _`, and methods of known
impls), for the walk. -/
partial def callees (impls : Impls) (t : T) : List Nat :=
  let r := match t.name, t.args with
    | "some", [r] => r
    | _, _ => t
  let terms := match r.field "generics" with
    | some g => match g.field "terms", g.field "parameter_count" with
      | some (.list xs), some (.num pc) => genericIndex pc xs
      | some (.list xs), _ => xs
      | _, _ => []
    | none => []
  let rec go : T → List Nat
    | .app h as =>
      match (T.app h as).name, as with
      | "call", [_, f, _] => match f.name, f.args with
        | "function", [.num id, _] => [id]
        | _, _ => (methodCallee impls terms f).toList
      | _, _ => as.flatMap go
    | .record fs => fs.flatMap fun (_, v) => go v
    | .list xs => xs.flatMap go
    | _ => []
  go r

end Vspa.Backend.FromRattle
