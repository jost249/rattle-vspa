"""`Kernels.line_k` against Lean's `LineKernel.g` (VspaModel/Backend/LineKernel.lean), and `Kernels.with_k` against `CountKernel.g` (CountKernel.lean): precondition, reads and writes of each kernel in KERNELS, on calls
that keep the conditions, that break one of them, and at their edges.
  lines.py gen SEED DIR    writes DIR/Lines.lean and DIR/src/Lines.antt
  lines.py compare ANTT_OUT LEAN_OUT"""
import random, re, sys

# Lean module and name, the symbol, AnTT's kernel, for each input the lines that it has for a count, those of the output, and the numbers that `with_k` takes, if it is one.
KERNELS = [("CmulConj", "CmulConj.kernel", "own_cmul_conj", "L.own_cmul_conj", [lambda n: n + 4, lambda n: n + 4], lambda n: n, None),
           ("Fir16", "Fir16.kernel", "own_fir16", "L.own_fir16", [lambda n: n + 2, lambda n: 1], lambda n: n, None),
           ("DotConj", "DotConj.kernel", "own_dot_conj", "L.own_dot_conj", [lambda n: 2 * n + 4, lambda n: 2 * n + 3], lambda n: 1, None),
           ("Corr32", "Corr32.kernel", "own_corr32", "L.own_corr32", [lambda n: n + 2, lambda n: 1], lambda n: n, None),
           ("FirAny", "FirAny.kernel", "own_fir_any", "L.own_fir_any", [lambda n: 2 * n + 3, lambda n: 1], lambda n: 2 * n, (13, 33)),
           ("CmulConjSf", "CmulConjSf.kernel", "own_cmul_conj_sf", "L.own_cmul_conj_sf", [lambda n: 2 * n + 4, lambda n: 2 * n + 4], lambda n: n, None),
           ("Fft64", "Fft64.kernel", "own_fft64", "N.own_fft64", [lambda n: 2 * n, lambda n: 10], lambda n: 4 * n, None),
           ("Fft128_1", "Fft128_1.kernel", "own_fft128_1", "N.own_fft128_1", [lambda n: 4 * n, lambda n: 3], lambda n: 8 * n, None),
           ("Fft128_2", "Fft128_2.kernel", "own_fft128_2", "N.own_fft128_2", [lambda n: 8 * n, lambda n: 6], lambda n: 8 * n, None),
           ("Fft128_3", "Fft128_3.kernel", "own_fft128_3", "N.own_fft128_3", [lambda n: 8 * n, lambda n: 18], lambda n: 8 * n, None)]
MARK = 99999999999

LEAN = """
open Vspa Vspa.Backend Vspa.Backend.Mir

/-- Whether a condition holds, with its proof; `none` for one that Lean cannot decide. -/
def dec : (f : CallForm) → (a : List Word) → (m : Nat → Half) → Option (Decidable (f.holds a m))
  | .argIs _ _, _, _ => some (by unfold CallForm.holds; infer_instance)
  | .argIn _ _ _, _, _ => some (by unfold CallForm.holds; infer_instance)
  | .argMul _ _, _, _ => some (by unfold CallForm.holds; infer_instance)
  | .apart _ _ _ _, _, _ => some (by unfold CallForm.holds; infer_instance)
  | .apartAt _ _ _ _, _, _ => some (by unfold CallForm.holds; infer_instance)
  | .apartBy .., _, _ => some (by unfold CallForm.holds; infer_instance)
  | .other _ _, _, _ => none

/-- What the two kinds of kernels have in common. -/
structure Kernel where
  conds : List CallForm
  shape : Machine.Lines.Shape
  rounds : List Word → Nat
  g : Foreign
  is_read : ∀ a h, g.reads a h ↔ ∃ b bf, shape.bufs[b]? = some bf ∧ argN a (b + 1) / 2 ≤ h ∧ h < argN a (b + 1) / 2 + 64 * bf.lines shape (rounds a)

def ofLine (k : LineKernel) : Kernel := ⟨k.conds.map (·.form), k.shape, k.rounds, k.g, fun _ _ => Iff.rfl⟩
def ofCount (k : CountKernel) : Kernel := ⟨k.conds.map (·.form), k.frame, k.rounds, k.g, fun _ _ => Iff.rfl⟩

def pre (k : Kernel) (a : List Word) (m : Nat → Half) : Nat :=
  let each := k.conds.map fun c => match dec c a m with | some (.isTrue _) => 1 | some (.isFalse _) => 0 | none => 2
  if each.contains 2 then 2 else if each.contains 0 then 0 else 1

def reads (k : Kernel) (a : List Word) (h : Nat) : Bool := (List.range k.shape.bufs.length).any fun b => match k.shape.bufs[b]? with
  | some bf => decide (argN a (b + 1) / 2 ≤ h ∧ h < argN a (b + 1) / 2 + 64 * bf.lines k.shape (k.rounds a))
  | none => false

theorem reads_iff (k : Kernel) (a : List Word) (h : Nat) : reads k a h = true ↔ k.g.reads a h := by
  rw [k.is_read]
  unfold reads
  rw [List.any_eq_true]
  constructor
  · rintro ⟨b, _, hb⟩
    split at hb
    · rename_i bf hbf; exact ⟨b, bf, hbf, by simpa using hb⟩
    · cases hb
  · rintro ⟨b, bf, hbf, hh⟩
    have : b < k.shape.bufs.length := by have := List.getElem?_eq_some_iff.mp hbf; exact this.1
    exact ⟨b, List.mem_range.mpr this, by rw [hbf]; simpa using hh⟩

def obs (k : Kernel) (a : List Word) (hs : List Nat) (whole : Bool) (m : Nat → Half) : List Nat :=
  let r := k.g.sem a m
  [MARK, pre k a m, (k.g.kinds.map fun c => match c with | .ptr => 1 | .int => 2).foldl (fun x y => 4 * x + y) 0, if k.g.result then 1 else 0]
    ++ (hs.map fun h => if reads k a h then 1 else 0) ++ if whole then [r.1.toNat, r.2.length] ++ r.2.flatMap fun (h, v) => [h, v.toNat] else []

"""

ANTT = """from Prim.Native.Nat use ℕ, ◌%◌, ◌*◌, ◌+◌
use VspaTranslation.FftKernels as N
use VspaTranslation.LineKernels as L
use VspaTranslation.KernelTable as T
use VspaTranslation.Kernels as K
use VspaTranslation.Mir as V
from native.Bool use eqb
from std.Bool use Bool, false, true, ◌||◌
from std.Bool use cond as pick
from std.List use List, [], map, ◌++◌, ◌∷◌

abbrev any_is : ℕ → List ℕ → Bool
any_is h [] = false
any_is h (x ∷ xs) = eqb h x || any_is h xs

abbrev kinds_as : ℕ → List V.CArg → ℕ
kinds_as x [] = x
kinds_as x (V.ptr ∷ rest) = kinds_as (4 * x + 1) rest
kinds_as x (V.int ∷ rest) = kinds_as (4 * x + 2) rest

abbrev pairs : List (ℕ × ℕ) → List ℕ
pairs [] = []
pairs (p ∷ ps) = p.0 ∷ p.1 ∷ pairs ps

abbrev count : List (ℕ × ℕ) → ℕ
count [] = 0
count (_ ∷ ps) = count ps + 1

abbrev obs : V.Foreign → (reads : List ℕ → List ℕ) (args hs : List ℕ) (whole : Bool) → V.Mem → List ℕ
obs g reads args hs whole m =
    MARK ∷ pick (g.pre args) 1 0 ∷ kinds_as 0 g.kinds ∷ pick g.result 1 0 ∷ map (λ h. pick (any_is h (reads args)) 1 0) hs
      ++ pick whole ((g.sem args m).0 ∷ count (g.sem args m).1 ∷ pairs (g.sem args m).1) []

"""

def cases(rng, inputs, out):
    """(arguments, half words to ask for, whether to run it)"""
    result = []
    def add(y, xs, n, whole):
        hs = [h for x, f in zip(xs, inputs) for h in (x // 2 - 1, x // 2, x // 2 + 64 * f(n) - 1, x // 2 + 64 * f(n)) if h >= 0]
        result.append(([y] + xs + [n], hs, whole))
    def places(n):
        """The output and each input, one behind the other, in any order, with no line or some between them."""
        at, order = 128 * rng.randint(1, 1000), list(range(len(inputs) + 1))
        rng.shuffle(order)
        place = {}
        for i in order:
            place[i] = at
            at += 128 * (out(n) if i == 0 else inputs[i - 1](n)) + 128 * rng.choice([0, 0, 1, 7])
        return place[0], [place[i + 1] for i in range(len(inputs))]
    for n in (1, 2) if out(1) >= 8 else (1, 1, 2, 3):  # the words of a kernel with a long output cost the most here
        y, xs = places(n)
        add(y, xs, n, True)
    for _ in range(10):
        n = rng.randint(1, 3)
        y, xs = places(n)
        add(y, xs, n, False)
        add(y + rng.choice([4, 64, 127]), xs, n, False)
        i = rng.randrange(len(xs))
        add(y, xs[:i] + [xs[i] + rng.choice([4, 64, 127])] + xs[i + 1:], n, False)
        # One line in common, at one end or the other, and none.
        f = inputs[i](n)
        for x in (y - 128 * (f - 1), y - 128 * f, y + 128 * (out(n) - 1), y + 128 * out(n), y):
            if x >= 0:
                add(y, xs[:i] + [x] + xs[i + 1:], n, False)
        add(y, [xs[0]] * len(xs), n, False)
        add(y, xs, 0, False)
    return result

def antt_list(xs):
    return "(" + " ∷ ".join([str(x) for x in xs] + ["[]"]) + ")"

def gen(seed, folder):
    rng = random.Random(seed)
    lean, antt = [], []
    for _, lean_name, sym, antt_name, inputs, out, numbers in KERNELS:
        of, twin = ("ofCount", "with") if numbers else ("ofLine", "line")
        for args, hs, whole in cases(rng, inputs, out):
            if numbers:
                least, most = numbers
                args = args + [rng.choice([least, most]) if whole else rng.choice([least - 1, least, rng.randint(least, most), most, most + 1])]
            mul, plus = rng.choice([1, 40503, 25173]), rng.randrange(65536)
            words = ", ".join(f"BitVec.ofNat 32 {a}" for a in args)
            lean.append(f"obs ({of} {lean_name}) [{words}] {hs} {str(whole).lower()} (fun i => BitVec.ofNat 16 ((i * {mul} + {plus}) % 65536))")
            antt.append(f"obs (K.{twin}_k \"k\" {antt_name}) (T.{twin}_reads {antt_name}) {antt_list(args)} {antt_list(hs)} {str(whole).lower()} (λ i. (i * {mul} + {plus}) % 65536)")
    with open(f"{folder}/Lines.lean", "w") as f:
        f.write("".join(f"import {k[0]}\n" for k in KERNELS) + LEAN.replace("MARK", str(MARK)))
        parts = [lean[i:i + 50] for i in range(0, len(lean), 50)]      # one `do` of them all is too deep for Lean
        for i, part in enumerate(parts):
            f.write(f"def part{i} : IO Unit := do\n" + "".join(f"  IO.println ({c})\n" for c in part) + "\n")
        f.write("def main : IO Unit := do\n" + "".join(f"  part{i}\n" for i in range(len(parts))))
    with open(f"{folder}/src/Lines.antt", "w") as f:
        f.write(ANTT.replace("MARK", str(MARK)))
        f.write("".join(f"abbrev case{i} : List ℕ\ncase{i} = {c}\n\n" for i, c in enumerate(antt)))
        f.write("abbrev pub all : List ℕ\nall = " + " ++ ".join(f"case{i}" for i in range(len(antt))) + "\n")

def read(path):
    out = []
    for n in map(int, re.findall(r"\d+", open(path).read())):
        if n == MARK:
            out.append([])
        elif out:
            out[-1].append(n)
    return out

def compare(antt, lean):
    a, l = read(antt), read(lean)
    wrong = [i for i, (x, y) in enumerate(zip(a, l)) if x != y]
    if len(a) != len(l) or not a or wrong:
        sys.exit(f"different: {len(a)} and {len(l)} cases, the first at {wrong[:5]}: "
                 + "".join(f"\n  antt {a[i][:12]}\n  lean {l[i][:12]}" for i in wrong[:3]))
    met, ran = sum(c[0] == 1 for c in l), sum(len(c) > 40 for c in l)
    if any(c[0] == 2 for c in l) or not met or met == len(l) or not ran:
        sys.exit(f"the cases say too little: {met} of {len(l)} keep the precondition, {ran} ran")
    print(f"ok: {len(l)} calls of {len(KERNELS)} kernels agree, {met} keep the precondition, {ran} compared with all that they write")

if sys.argv[1] == "gen":
    gen(int(sys.argv[2]), sys.argv[3])
else:
    compare(sys.argv[2], sys.argv[3])
