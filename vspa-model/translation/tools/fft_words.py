#!/usr/bin/env python3
"""Writes src/FftWords.antt and src/FftKernels.antt, the FFT kernels as the theorems about programs have them, from the kernels' crates (rattle/kernel_fft*): the formulas word for word from
`specs/Formula.antt`, which Lean printed from the formula that each kernel is proved to compute, and the numbers of lines from `src/lib.rt`.
    fft_words.py           writes the two files
    fft_words.py --check   fails if they are not what it would write
The proofs in them are checked like all others. That these words and the crates' are equal is also shown by tests/lines/formulas.sh."""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
KERNELS = ["fft16", "fft32", "fft64", "fft128_1", "fft128_2", "fft128_3"]


def crate(name):
    """The definitions of the formula, the last of them with stages, and the lines of the output and of the two inputs for a count."""
    folder = os.path.join(HERE, "../../rattle/kernel_" + name)
    text, code = open(folder + "/specs/Formula.antt").read(), open(folder + "/src/lib.rt").read()
    defs = [(it[1], it[0]) for it in re.finditer(r"^unfoldable pub (\w+) :.*\n\1 .*\n(?:[ \t].*\n)+", text, re.M)]
    if [it for it, _ in defs][-1:] != [name + "_word"] or not re.fullmatch(name + r"_stage\d", defs[-2][0]):
        sys.exit(f"error: {folder}/specs/Formula.antt has another form")
    lines = {it: re.search(rf"ghost {it} = \{{ (.*) \}};", code)[1] for it in ("lines", "first", "second")}
    return defs, defs[-2][0], lines


crates = {name: crate(name) for name in KERNELS}
words = """-- What the FFT kernels (kernels/fft*) write, word by word: the definitions are those of `specs/Formula.antt` in the kernels' crates, which Lean printed from the formula that a kernel is proved to
-- compute. Made by tools/fft_words.py, not by hand; tools/recheck.sh compares.
from Prim.Native.Nat use ℕ, ◌%◌, ◌*◌, ◌+◌, ◌/◌, ◌<◌
from RattleLists.Cases use by_test
from native.Bool use eqb
from native.List use get_or
from std.Bool use Bool, cond, false, true
from std.List use List
from vspa.Vspa.Bounds use sadd_lt
use vspa.Vspa.Kernels as K
use vspa.Vspa.Ops as O

"""
records = """-- The FFT kernels as records (`LineKernel`), with the proof that each makes as many words as it says. `n` is the number of transforms, the second input has the factors, and the output is in single
-- precision. Made by tools/fft_words.py, not by hand; tools/recheck.sh compares.
from Prim.Native.Nat use ℕ, ◌*◌, ◌<◌
from VspaCode.Kernels use LineKernel
from VspaTranslation.FftWords use """ + ", ".join(f"{name}_small, {name}_word" for name in KERNELS) + """
from VspaTranslation.LineKernelRuns use Proper
from VspaTranslation.LineKernels use by_word, by_word_proper
from std.List use List, [], ◌∷◌
"""
words += """-- The last stage of each gives results of the adder, so words.
lane : (a b c d e : ℕ) → K.cmad_lane a b c d e < 4294967296
unfolding K.cmad_lane
lane a b c d e = sadd_lt _ _

either : (test : Bool) (a b : ℕ) → a < 4294967296 → b < 4294967296 → cond test a b < 4294967296
either true _ _ small _ = small
either false _ _ _ small = small
"""
for name, (defs, last, lines) in crates.items():
    words += f"\n-- ## `own_{name}`\n\n" + "\n".join(text for _, text in defs) + f"""
pub {name}_small : (n : ℕ) (a b : List ℕ) (g : ℕ) → {name}_word n a b g < 4294967296
unfolding {name}_word {last}
{name}_small n a b g =
    either _ _ _ (either _ _ _ (lane _ _ _ _ _) (lane _ _ _ _ _)) (either _ _ _ (lane _ _ _ _ _) (lane _ _ _ _ _))
"""
    records += f"""
-- ## `own_{name}(y, x, w, n)` (kernels/{name})

abbrev {name}_at : (n : ℕ) → List (List ℕ) → ℕ → ℕ
{name}_at n (x ∷ w ∷ []) = {name}_word n x w
{name}_at _ [] = λ _. 0
{name}_at _ (_ ∷ []) = λ _. 0
{name}_at _ (_ ∷ _ ∷ _ ∷ _) = λ _. 0

abbrev pub own_{name} : LineKernel
own_{name} = by_word ({lines['lines']}) (({lines['first']}) ∷ ({lines['second']}) ∷ []) {name}_at

pub {name}_proper : Proper own_{name}
{name}_proper = by_word_proper _ _ {name}_at small
  where
    small : (n : ℕ) (from : List (List ℕ)) (g : ℕ) → {name}_at n from g < 4294967296
    small n (x ∷ w ∷ []) g = {name}_small n x w g
    small n [] g = omega
    small n (_ ∷ []) g = omega
    small n (_ ∷ _ ∷ _ ∷ _) g = omega
"""
check = sys.argv[1:] == ["--check"]
if sys.argv[1:] and not check:
    sys.exit("usage: fft_words.py [--check]")
for name, text in (("FftWords", words), ("FftKernels", records)):
    path = os.path.join(HERE, "../src", name + ".antt")
    if not check:
        open(path, "w").write(text)
    elif not os.path.exists(path) or open(path).read() != text:
        sys.exit(f"error: src/{name}.antt is not what tools/fft_words.py makes of the kernels' crates (rattle/kernel_fft*/specs/Formula.antt, src/lib.rt): run it")
if check:
    print(f"src/FftWords.antt and src/FftKernels.antt are those of the crates of {len(KERNELS)} kernels")
