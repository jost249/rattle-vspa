/-
The function of a line kernel as an expression (docs/PROOFS.md, "Line kernels"): Lean says what it is worth (`Formula.word`), and the same expression is printed as AnTT
(`Formula.antt`). A kernel's file proves that its `el` is this value (`Formula.Of`), so that the function does not have to be written a second time by hand.

An expression gives one word of the output, for its place `g` and the count `n`; more arguments of the kernel can stand behind `n`, and a fold may run as often as any of them says.
-/
import VspaModel.Backend.LineClause

namespace Vspa.Backend
open Vspa.Arith.Lane (srcConv zero one cmadLane rmad)
open Vspa.Machine.Lines (Env conv hw)
open Vspa.Proofs (mergeHalves)

/-- Where to load: numbers from the variables, which are counted from the outside. -/
inductive Ix where
  | var (i : Nat)
  | num (n : Nat)
  | add (a b : Ix)
  | mul (a b : Ix)
  | div (a : Ix) (n : Nat)
  | mod (a : Ix) (n : Nat)
  deriving Inhabited

namespace Ix
instance : Add Ix := ⟨.add⟩
instance : Mul Ix := ⟨.mul⟩
instance (n : Nat) : OfNat Ix n := ⟨.num n⟩
instance : HDiv Ix Nat Ix := ⟨.div⟩
instance : HMod Ix Nat Ix := ⟨.mod⟩

@[simp] def eval (vs : List Nat) : Ix → Nat
  | .var i => vs.getD i 0
  | .num n => n
  | .add a b => a.eval vs + b.eval vs
  | .mul a b => a.eval vs * b.eval vs
  | .div a n => a.eval vs / n
  | .mod a n => a.eval vs % n

@[simp] theorem eval_add (vs : List Nat) (a b : Ix) : (a + b).eval vs = a.eval vs + b.eval vs := rfl
@[simp] theorem eval_mul (vs : List Nat) (a b : Ix) : (a * b).eval vs = a.eval vs * b.eval vs := rfl
@[simp] theorem eval_div (vs : List Nat) (a : Ix) (n : Nat) : (a / n).eval vs = a.eval vs / n := rfl
@[simp] theorem eval_mod (vs : List Nat) (a : Ix) (n : Nat) : (a % n).eval vs = a.eval vs % n := rfl
@[simp] theorem eval_num (vs : List Nat) (n : Nat) : (OfNat.ofNat n : Ix).eval vs = n := rfl
end Ix

/-- `f (k - 1) (… (f 0 s))`. -/
def folded (s : Word) (f : Nat → Word → Word) : Nat → Word
  | 0 => s
  | k + 1 => f k (folded s f k)

/-- A value in single precision, by the operations of the arithmetic unit. -/
inductive Fx where
  | zero
  | one
  /-- Half-word `i` of input `b`, as the unit reads it. -/
  | half (b : Nat) (i : Ix)
  /-- Word `i` of input `b`. -/
  | word (b : Nat) (i : Ix)
  | neg (x : Fx)
  /-- Without its sign. -/
  | abs (x : Fx)
  /-- `z + x · y` -/
  | smad (x y z : Fx)
  /-- `z + (x · y + x' · y')` -/
  | cmad (x y x' y' z : Fx)
  | ifZero (i : Ix) (x y : Fx)
  /-- `step` for `var` = 0, 1, … below `count`, from `start` on; `acc` is what is there before. -/
  | fold (var : String) (count : Ix) (start step : Fx)
  | acc
  /-- Function `f` of the formula, one of those before. -/
  | call (f : Nat) (args : List Ix)
  deriving Inhabited

/-- `W b i`: word `i` of input `b`. `F`: the functions before. -/
def Fx.eval (W : Nat → Nat → Word) (F : Nat → List Nat → Word) (vs : List Nat) (acc : Word) : Fx → Word
  | .zero => Arith.Lane.zero
  | .one => Arith.Lane.one
  | .half b i => srcConv .halfFixed ((hw (W b) (i.eval vs)).setWidth 32)
  | .word b i => W b (i.eval vs)
  | .neg x => x.eval W F vs acc ^^^ 0x80000000#32
  | .abs x => x.eval W F vs acc &&& 0x7fffffff#32
  | .smad x y z => rmad (x.eval W F vs acc) (y.eval W F vs acc) (z.eval W F vs acc)
  | .cmad x y x' y' z => cmadLane (x.eval W F vs acc) (y.eval W F vs acc) (x'.eval W F vs acc) (y'.eval W F vs acc) (z.eval W F vs acc)
  | .ifZero i x y => if i.eval vs = 0 then x.eval W F vs acc else y.eval W F vs acc
  | .fold _ count start step => folded (start.eval W F vs acc) (fun k s => step.eval W F (vs ++ [k]) s) (count.eval vs)
  | .acc => acc
  | .call f args => F f (args.map (·.eval vs))

structure Fx.Fn where
  name : String
  params : List String
  body : Fx

inductive Fx.Out where
  /-- Two half-words, the first in the lower half. -/
  | halves (re im : Fx)
  | single (x : Fx)

structure Formula where
  name : String
  /-- The kernel's arguments that are numbers: `n`, and what else it has. -/
  params : List String := ["n"]
  inputs : List String := ["a", "b"]
  fns : List Fx.Fn := []
  /-- The variables are `params` and then `g`, the place of the word. -/
  out : Fx.Out

namespace Formula
variable (f : Formula)

/-- The functions, each with those before it. -/
def fnsOf (W : Nat → Nat → Word) (F : Nat → List Nat → Word) (i : Nat) : List Fx.Fn → Nat → List Nat → Word
  | [] => F
  | h :: r => fnsOf W (fun j vs => if j = i then h.body.eval W F vs zero else F j vs) (i + 1) r

/-- Word `g` of the output. -/
def word (W : Nat → Nat → Word) (args : List Nat) (g : Nat) : Word :=
  let F := fnsOf W (fun _ _ => zero) 0 f.fns
  match f.out with
  | .halves re im => mergeHalves (conv .halfFixed (re.eval W F (args ++ [g]) zero)) (conv .halfFixed (im.eval W F (args ++ [g]) zero))
  | .single x => x.eval W F (args ++ [g]) zero

/-- The words of the inputs, one line behind the other. -/
def flat (e : Env) : Nat → Nat → Word := fun b i => e b (i / 32) (i % 32)

/-- **The kernel computes the formula.** `more`: the arguments of the formula behind `n`, for one of a family of kernels, such as a filter's number of taps. So one function is printed for the
whole family. -/
def Of (k : LineKernel) (more : List Nat := []) : Prop :=
  ∀ (e : Env) (n g : Nat), g < 32 * k.shape.lines n → k.el e (k.shape.at n (g / 32)) (g % 32) = f.word (flat e) (n :: more) g

/-- So what the clause says of the output's words is the formula, of the words that the kernel loads. -/
theorem made_eq {k : LineKernel} {more : List Nat} (h : f.Of k more) (v : List Word) (bs : List (List Word)) :
    k.made v bs = (List.range (32 * k.shape.lines (v.getD 0 0#32).toNat)).map (f.word (fun b i => (bs.getD b []).getD i 0#32) ((v.getD 0 0#32).toNat :: more)) := by
  unfold LineKernel.made
  refine List.map_congr_left fun g hg => ?_
  rw [h _ _ _ (List.mem_range.mp hg)]
  congr 1
  funext b i
  unfold flat LineKernel.blockEnv
  rw [Nat.div_add_mod]

/-! ## As AnTT -/

/-- `level`: 0 for a sum, 1 for a factor, 2 for an argument. Everything but a name and a number is put in parentheses where it stands deeper than its own operation. -/
def ixText (names : List String) (level : Nat := 2) : Ix → String
  | .var i => names.getD i "?"
  | .num n => toString n
  | .add a b => par 0 s!"{ixText names 0 a} + {ixText names 1 b}"
  | .mul a b => par 1 s!"{ixText names 1 a} * {ixText names 2 b}"
  | .div a n => par 1 s!"{ixText names 1 a} / {n}"
  | .mod a n => par 1 s!"{ixText names 1 a} % {n}"
where par (own : Nat) (s : String) : String := if own < level then s!"({s})" else s

/-- `acc`: the name of what a fold has so far. `arg`: as an argument, in parentheses if it needs them. -/
def fxText (names : List String) (acc : String) (arg : Bool) : Fx → String
  | .zero => "0"
  | .one => "O.f32_one"
  | .acc => acc
  | .half b i => par s!"K.unh (K.half {f.inputs.getD b "?"} {ixText names 2 i})"
  | .word b i => par s!"get_or {f.inputs.getD b "?"} {ixText names 2 i} 0"
  | .neg x => par s!"O.fneg {fxText names acc true x}"
  | .abs x => par s!"O.fabs {fxText names acc true x}"
  | .smad x y z => par s!"O.smad {fxText names acc true x} {fxText names acc true y} {fxText names acc true z}"
  | .cmad x y x' y' z => par s!"K.cmad_lane {fxText names acc true x} {fxText names acc true y} {fxText names acc true x'} {fxText names acc true y'} {fxText names acc true z}"
  | .ifZero i x y => par s!"cond (eqb {ixText names 2 i} 0) {fxText names acc true x} {fxText names acc true y}"
  | .fold var count start step => par s!"F.folded {fxText names acc true start} (λ {var} {var}_sum. {fxText (names ++ [var]) (var ++ "_sum") false step}) {ixText names 2 count}"
  | .call g args => par s!"{f.name}_{((f.fns[g]?).map (·.name)).getD "?"} {" ".intercalate (args.map (ixText names 2) ++ f.inputs)}"
where par (s : String) : String := if arg then s!"({s})" else s

/-- The module: `NAME n a b` is the list of the output's words, `lines` lines of them (a number of the clause, in the names of `params`). -/
def antt (lines : String) : String :=
  let lists := s!"({" ".intercalate f.inputs} : List ℕ)"
  let ins := " ".intercalate f.inputs
  let ps := " ".intercalate f.params
  let names := f.params ++ ["g"]
  let body := "\n".intercalate (f.fns.flatMap (fun h =>
      [s!"unfoldable pub {f.name}_{h.name} : ({" ".intercalate h.params} : ℕ) {lists} → ℕ",
        s!"{f.name}_{h.name} {" ".intercalate h.params} {ins} =", s!"    {f.fxText h.params "0" false h.body}", ""]) ++
    ["-- Word `g` of the output.", s!"unfoldable pub {f.name}_word : ({ps} : ℕ) {lists} (g : ℕ) → ℕ", s!"{f.name}_word {ps} {ins} g ="] ++
    (match f.out with
      | .halves re im => [s!"    K.hfx {f.fxText names "0" true re}", s!"    + K.hfx {f.fxText names "0" true im} * 2 ^ 16"]
      | .single x => [s!"    {f.fxText names "0" false x}"]) ++
    ["", s!"abbrev pub {f.name} : ({ps} : ℕ) {lists} → List ℕ", s!"{f.name} {ps} {ins} = F.words ({f.name}_word {ps} {ins}) (32 * {lines})", "",
      s!"pub {f.name}_long : ({ps} : ℕ) {lists} → length ({f.name} {ps} {ins}) ≡ 32 * {lines}", s!"{f.name}_long {ps} {ins} = F.words_long _ _", ""])
  let uses := fun (m : String) (names : List (String × String)) =>
    match (names.filter fun (_, mark) => (body.splitOn mark).length > 1).map (·.1) with
    | [] => []
    | l => [s!"from {m} use {", ".intercalate l}"]
  "\n".intercalate (["-- Written by `make -C kernels crate` from the kernel's formula in Lean, which the kernel is proved to compute; `tests/clauses` compares this file."] ++
    uses "Prim.Native.Nat" [("ℕ", "ℕ"), ("◌%◌", " % "), ("◌*◌", " * "), ("◌+◌", " + "), ("◌/◌", " / "), ("◌^◌", " ^ ")] ++
    uses "native.Bool" [("eqb", "eqb ")] ++ uses "native.List" [("get_or", "get_or "), ("length", "length ")] ++ uses "std.Bool" [("cond", "cond ")] ++
    ["from std.List use List", "from std.Path use ◌≡◌", "use vspa.Vspa.Formula as F"] ++
    (if (body.splitOn "K.").length > 1 then ["use vspa.Vspa.Kernels as K"] else []) ++ (if (body.splitOn "O.").length > 1 then ["use vspa.Vspa.Ops as O"] else []) ++ ["", body])

end Formula
end Vspa.Backend
