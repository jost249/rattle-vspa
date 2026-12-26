/-
`Mir.Fn` as Lean source, in the form the translation proofs state their literals
(`Backend/TranslationLiterals.lean`), so that a translation and a literal compare as text.
Kernel calls print by their `Foreign`'s name (`sumLo2`, `copy`, `bitrev`).
-/
import VspaModel.Backend.CompleteRoutine

namespace Vspa.Backend.MirShow

open Vspa.Backend Vspa.Backend.Mir

def opnd : Operand → String
  | .loc i => s!"(.loc {i})"
  | .const v => s!"(.const {v.toNat}#32)"

def bin (b : Binary) : String := "." ++ ((toString (repr b)).replace "Vspa.Backend.Binary." "")

def rv : Rvalue → String
  | .use o => s!"(.use {opnd o})"
  | .unary op o => s!"(.unary ({(toString (repr op)).replace "Vspa.Backend.Unary." "."}) {opnd o})"
  | .binary op a b => s!"(.binary {bin op} {opnd a} {opnd b})"
  | .elem b i => s!"(.elem {opnd b} {opnd i})"
  | .elemH x b i => s!"(.elemH {x} {opnd b} {opnd i})"
  | .load w p => s!"(.load .{(toString (repr w)).replace "Vspa.Backend.Width." ""} {opnd p})"
  | .addrOf l => s!"(.addrOf {l})"

mutual
partial def stmt (ind : String) : Stmt → String
  | .assign l r => s!"{ind}.assign {l} {rv r}"
  | .store w p v => s!"{ind}.store .{(toString (repr w)).replace "Vspa.Backend.Width." ""} {opnd p} {opnd v}"
  | .call l (.fn n) as => s!"{ind}.call {l} (.fn \"{n}\") [{", ".intercalate (as.map opnd)}]"
  | .call l (.foreign g) as =>
    let n := (if g.sym == sumLo2.sym then "sumLo2" else if g.sym == copy.sym then "copy" else if g.sym == copybits.sym then "copybits"
      else if g.sym == bitrev.sym then "bitrev"
      else if g.sym == vecAdd.sym then "vecAdd" else if g.sym == vecMul.sym then "vecMul"
      else if g.sym == completeSym then "complete"
      else s!"?{g.sym}")
    s!"{ind}.call {l} (.foreign {n}) [{", ".intercalate (as.map opnd)}]"
  | .cond o a b => s!"{ind}.cond {opnd o}\n{stmts (ind ++ "  ") a}\n{stmts (ind ++ "  ") b}"
  | .block b => s!"{ind}.block\n{stmts (ind ++ "  ") b}"
  | .loop b => s!"{ind}.loop\n{stmts (ind ++ "  ") b}"
  | .exit d => s!"{ind}.exit {d}"
  | .ret o => s!"{ind}.ret {opnd o}"
  | .abort => s!"{ind}.abort"
partial def stmts (ind : String) (ss : List Stmt) : String :=
  if ss.isEmpty then ind ++ "[]" else
  ind ++ "[\n" ++ ",\n".intercalate (ss.map (stmt (ind ++ "  "))) ++ "]"
end

def showFn (f : Fn) : String :=
  s!"name := \"{f.name}\", params := {f.params}, locals := {f.locals}, body :=\n" ++ stmts "  " f.body

/-- The function with every function name `r`-renamed: its own and those it calls. -/
def renameFn (r : String → String) (f : Fn) : Fn :=
  let rec go : Stmt → Stmt
    | .call l (.fn n) as => .call l (.fn (r n)) as
    | .cond o a b => .cond o (a.map go) (b.map go)
    | .block b => .block (b.map go)
    | .loop b => .loop (b.map go)
    | s => s
  { f with name := r f.name, body := f.body.map go }

end Vspa.Backend.MirShow
