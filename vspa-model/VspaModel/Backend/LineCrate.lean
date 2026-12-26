/-
A line kernel as a crate for Rattle, `rattle/kernel_NAME`: `make -C kernels crate` writes src/lib.rt (`LineCrate.lib`, the clause) and specs/Formula.antt (`LineCrate.specs`, the kernel's
function); `tests/clauses` compares both.
-/
import VspaModel.Backend.CountClause

namespace Vspa.Backend

/-- A line kernel, or one with a second count, which is a parameter of the kernel's type in Rattle: `pub struct FirAny<const T: u32>`. -/
inductive CrateKernel where
  | one (k : LineKernel)
  | count (k : CountKernel)

instance : Coe LineKernel CrateKernel := ⟨.one⟩
instance : Coe CountKernel CrateKernel := ⟨.count⟩

namespace CrateKernel
/-- The kernel computes the formula. With a second count: for each number that it takes, which is the formula's argument behind `n`. -/
def Computes (f : Formula) : CrateKernel → Prop
  | .one k => f.Of k
  | .count k => ∀ t h h', f.Of (k.line t h h') [t]

/-- With its lines of input and output, which depend on `n` only. -/
def lines : CrateKernel → LineKernel
  | .one k => k
  | .count k => k.least

def clause (name : String) : CrateKernel → ClauseText
  | .one k => k.clause name
  | .count k => k.clause name

/-- The numbers that the second count may be. -/
def range : CrateKernel → Option (Nat × Nat)
  | .one _ => none
  | .count k => some (k.lo, k.hi)
end CrateKernel

/-- A line kernel with one input, two or three as a crate for `line_kernels::apply1`, `apply2` or `apply3`. -/
structure LineCrate where
  kernel : CrateKernel
  /-- `rattle/kernel_NAME`; the kernel's function in AnTT is `specs.NAME` too. -/
  name : String
  /-- What it does, for the declaration: lines of a comment. -/
  doc : List String
  /-- The same in short, for the type. -/
  short : String
  /-- The kernel's function, printed as `specs/Formula.antt`. -/
  formula : Formula
  same : kernel.Computes formula
  named : formula.name = name := by rfl
  /-- That the function gives as many words as it should, a term of `Kernel2.long`. Only for a crate whose author writes `specs.NAME` in another way than the printed one. -/
  long : String := ""

namespace LineCrate
variable (c : LineCrate)

def clause : ClauseText := c.kernel.clause c.name
/-- `cmul_conj` is `CmulConj`. -/
def type : String := String.join ((c.name.splitOn "_").map (·.capitalize))

/-- How many inputs it has, their names, and the kernel's arguments as they are written. -/
def nb : Nat := c.kernel.lines.nb
def ins : List String := ["a", "b", "c", "d", "e"].take c.nb
def args : List String := "y" :: c.ins ++ ["n"]

/-- specs/Formula.antt -/
def specs : String := c.formula.antt (Num.text.factor c.args c.kernel.lines.outNum)

def lib : String :=
  let count := fun (n : Num) => s!"λ {match n with | .num _ => "_" | _ => "n"}. {n.text c.args}"
  -- With a second count: the parameter `T` of the type, and what it may be.
  let (params, args) := if c.kernel.range.isSome then ("<const T: u32>", "<T>") else ("", "")
  let made := if c.kernel.range.isSome then s!"λ n. specs.{c.name} n T" else s!"specs.{c.name}"
  let count_ := if c.kernel.range.isSome then "n T" else "n"
  let pointers := ", ".intercalate (c.ins.map (· ++ ": *const u32"))
  let blanks := " ".intercalate (c.ins.map fun _ => "_")
  let ghosts := (c.kernel.range.toList.map fun (lo, hi) => s!"    ghost allowed = \{ λ _. {lo} ≤ T × T ≤ {hi} };") ++ (["lines", "first", "second", "third"].zip c.clause.given).map fun (g, n) => s!"    ghost {g} = \{ {count n} };"
  String.intercalate "\n" ([
    "// Written by `make -C kernels crate` from the kernel's description in Lean; `tests/clauses` compares the declaration.",
    s!"//! `{c.clause.link}` (kernels/{c.name}), a line kernel that its author proved in Lean, for `line_kernels::apply{c.nb}`.",
    "",
    "#![targets(\"x86_64-linux\", \"vspa2\")]",
    "",
    s!"use line_kernels::Kernel{c.nb};",
    "",
    "unsafe extern \"C\" {"] ++ c.doc.map ("    /// " ++ ·) ++ (c.clause.rattle.splitOn "\n").map ("    " ++ ·) ++ [
    "}",
    "",
    s!"/// {c.short}",
    s!"pub struct {c.type}{params};",
    "",
    s!"impl{params} Kernel{c.nb} for {c.type}{args} \{"] ++ ghosts ++ [
    s!"    ghost made = \{ {made} };",
    s!"    ghost long = \{ {if c.long.isEmpty then s!"λ n {" ".intercalate c.ins} {blanks}. specs.{c.name}_long {count_} {" ".intercalate c.ins}" else c.long} };",
    "",
    "    #[total]",
    s!"    unsafe fn run(y: *mut u32, {pointers}, n: u32) \{",
    s!"        unsafe \{ {c.name}_kernel(y, {", ".intercalate c.ins}, n{if c.kernel.range.isSome then ", T" else ""}) }",
    "    }",
    "}",
    ""])

/-- For `tests/clauses`: `specs.NAME` of the crate is the printed function, for words as many as the clause lends. clauses.py writes `refl` for the proof where the crate has no `NAME_is`. -/
def isPrinted : String :=
  let count := fun (i : Nat) => Num.text.factor c.args (c.clause.given.getD i (.num 0))
  let ns := if c.kernel.range.isSome then "n t" else "n"
  let ins := " ".intercalate c.ins
  let long := c.ins.zipIdx.map fun (x, i) => s!"length {x} ≡ 32 * {count (i + 1)} → "
  let ls := " ".intercalate (c.ins.map ("l" ++ ·))
  "\n".intercalate ["use VspaClauses.Specs as Crate", "use VspaClauses.Formula as Printed", "",
    s!"pub is_printed : ({ns} : ℕ) ({ins} : List ℕ) → {String.join long}Crate.{c.name} {ns} {ins} ≡ Printed.{c.name} {ns} {ins}",
    s!"is_printed {ns} {ins} {ls} = Crate.{c.name}_is {ns} {ins} {ls}", ""]

/-- For `tests/clauses/records.py`: the kernel as the translation has it (translation/src/LineKernels.antt), an AnTT record and `NAME_k`, says the same as the description here. The script
puts the module with the kernel's function in the place of `FUNCTION`. -/
def record : String :=
  let r := s!"T.{c.clause.link}"
  let count := fun (n : Num) => n.text c.args
  let ins := c.ins
  "\n".intercalate ["from Prim.Native.Nat use ℕ, ◌*◌, ◌+◌", "from std.List use List, [], ◌∷◌", "from std.Path use refl, ◌≡◌",
    "use FUNCTION as Function", "use VspaTranslation.Kernels as Kernels", "use VspaTranslation.LineKernels as T", "",
    s!"pub symbol : T.{c.name}_k ≡ Kernels.line_k \"{c.clause.link}\" {r}", "symbol = refl", "",
    s!"pub lines : (n : ℕ) → {r}.lines n ≡ {count c.kernel.lines.outNum}", "lines n = refl", "",
    s!"pub inputs : {r}.inputs ≡ {" ∷ ".intercalate (c.kernel.lines.shape.bufs.map fun b => s!"(λ n. {count (c.kernel.lines.bufNum b)})")} ∷ []", "inputs = refl", "",
    s!"pub made : (n : ℕ) ({" ".intercalate ins} : List ℕ) → {r}.made n ({" ∷ ".intercalate ins} ∷ []) ≡ Function.{c.name} n {" ".intercalate ins}", s!"made n {" ".intercalate ins} = refl", ""]

end LineCrate

end Vspa.Backend
