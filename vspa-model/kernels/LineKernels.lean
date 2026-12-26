/- The kernels of this folder for Rattle: as crates (`make crate`), their clauses, and the list for `make prog … KERNELS=LineKernels:LineKernels.kernels`. -/
import VspaModel.Backend.LineCrate
import AddSf
import Cmul
import CmulConj
import CmulConjSf
import Corr32
import DotConj
import Fft128_1
import Fft128_2
import Fft128_3
import Fft16
import Fft32
import Fft64
import Fir16
import Lag16
import MulSf
import Shuf96
import Shuf192
import Shuf192t
import Rows3
import Mix3
import SubAbs

namespace LineKernels
open Vspa.Backend

def cmulConj : LineCrate where
  kernel := CmulConj.kernel
  formula := CmulConj.formula
  same := CmulConj.formula_ok
  name := "cmul_conj"
  doc := ["`conj(a) * b` for `n` lines of 32 complex numbers, each two signed fixed-point halves of a word.",
    "It also loads the four lines after those of `a` and `b`, but uses none."]
  short := "`conj(a) * b`, element by element."
  long := "λ n a b la lb. specs.zipped_long specs.cmul_word (32 * n) a b (specs.enough n la) (specs.enough n lb)"

def fir16 : LineCrate where
  kernel := Fir16.kernel
  formula := Fir16.formula
  same := Fir16.formula_ok
  name := "fir16"
  doc := ["16 real taps `b` for the `32 n` complex samples from `a` on, each two signed fixed-point halves of a word: sample `j` of `y` is the sum of `b[k] * a[j + k]`.",
    "The taps are two in a word and reach into the line after the last sample's. The kernel loads one line more and uses none of it."]
  short := "The 16 real taps of `b`, two in a word, over the samples of `a`."
  long := "λ n a b _ _. specs.fir16_long (32 * n) a b"

def dotConj : LineCrate where
  kernel := DotConj.kernel
  formula := DotConj.formula
  same := DotConj.formula_ok
  name := "dot_conj"
  doc := ["The sum of `conj(a[i]) * b[i]` over `2 n` lines of 32 complex numbers, each two signed fixed-point halves of a word. `y` gets one line: 16 copies of the sum, its",
    "real and its imaginary part in single precision. The kernel loads four lines of `a` and three of `b` past the ones that it uses."]
  short := "The sum of `conj(a[i]) * b[i]`, 16 copies in one line."
  long := "λ n a b _ _. specs.dot_conj_long n a b"

def corr32 : LineCrate where
  kernel := Corr32.kernel
  formula := Corr32.formula
  same := Corr32.formula_ok
  name := "corr32"
  doc := ["The correlation of the samples from `a` on with a sequence `b` of 32 complex values, each two signed fixed-point halves of a word: sample `j` of `y` is the sum of",
    "`conj(b[k]) * a[j + k]`, for `32 n` samples. The kernel loads two lines of samples after the `n` that have an output."]
  short := "How well the 32 complex values of `b` fit at each place of `a`."

def cmulConjSf : LineCrate where
  kernel := CmulConjSf.kernel
  formula := CmulConjSf.formula
  same := CmulConjSf.formula_ok
  name := "cmul_conj_sf"
  doc := ["`conj(a) * b` for `32 n` complex numbers in single precision, 16 in a line. The result has two signed fixed-point halves in a word, so 32 numbers in a line.",
    "It also loads the four lines after the `2 n` of `a` and of `b`, but uses none."]
  short := "`conj(a) * b`, element by element, from single precision to half words."

def fft64 : LineCrate where
  kernel := Fft64.kernel
  formula := Fft64.formula
  same := Fft64.formula_ok
  name := "fft64"
  doc := ["`n` Fourier transforms of 64 complex samples from `a` on, each sample two signed fixed-point halves of a word. The results are in single precision, in natural order and not scaled.",
    "`b` has the factors, ten lines, as kernels/fft64/fft64_table.h has them. The function is the network of butterflies with the chip's rounding, for any words in the table."]
  short := "Fourier transforms of 64 samples of `a`, with the factors in `b`."

def cmul : LineCrate where
  kernel := Cmul.kernel
  formula := Cmul.formula
  same := Cmul.formula_ok
  name := "cmul"
  doc := ["`a * b` for `32 n` complex numbers, each two signed fixed-point halves of a word. With the turns of an oscillator in `b` it corrects a carrier's frequency.",
    "It also loads the four lines after those of `a` and `b`, but uses none."]
  short := "`a * b`, element by element."

def lag16 : LineCrate where
  kernel := Lag16.kernel
  formula := Lag16.formula
  same := Lag16.formula_ok
  name := "lag16"
  doc := ["`conj(a[j]) * b[j + 16]` for the `32 n` complex numbers of `n` lines, each two signed fixed-point halves of a word. With the same samples as `a` and `b`, and `own_fir16`",
    "behind it for a moving sum, it shows where a signal repeats after 16 samples. It uses line `n + 1` of `b`. It loads `n + 4` lines of `a` and of `b`."]
  short := "`conj(a[j]) * b[j + 16]`, sample by sample."

def addSf : LineCrate where
  kernel := AddSf.kernel
  formula := AddSf.formula
  same := AddSf.formula_ok
  name := "add_sf"
  doc := ["`a + b` for the `32 n` numbers in single precision of `n` lines.",
    "It also loads the four lines after those of `a` and `b`, but uses none."]
  short := "`a + b` in single precision, word by word."

def mulSf : LineCrate where
  kernel := MulSf.kernel
  formula := MulSf.formula
  same := MulSf.formula_ok
  name := "mul_sf"
  doc := ["`a * b` for the `32 n` real numbers in single precision of `n` lines.",
    "It also loads the four lines after those of `a` and `b`, but uses none."]
  short := "`a * b` in single precision, word by word."

def subAbs : LineCrate where
  kernel := SubAbs.kernel
  formula := SubAbs.formula
  same := SubAbs.formula_ok
  name := "sub_abs"
  doc := ["`b - |a|` for the `64 n` signed fixed-point halves of `n` lines: the soft value of an inner bit, from an equalized value `a` and the threshold `b`.",
    "It also loads the four lines after those of `a` and `b`, but uses none."]
  short := "`b - |a|`, half word by half word."

def fft32 : LineCrate where
  kernel := Fft32.kernel
  formula := Fft32.formula
  same := Fft32.formula_ok
  name := "fft32"
  doc := ["`2 n` Fourier transforms of 32 complex samples from `a` on, `2` for each 64 samples, each sample two signed fixed-point halves of a word. The results are in single precision, in natural",
    "order and not scaled. `b` has the factors, the first 6 lines of the table in kernels/fft64/fft64_table.h. The function is the network of butterflies with the chip's rounding, for any words in the table."]
  short := "Fourier transforms of 32 samples of `a`, with the factors in `b`."

def fft16 : LineCrate where
  kernel := Fft16.kernel
  formula := Fft16.formula
  same := Fft16.formula_ok
  name := "fft16"
  doc := ["`4 n` Fourier transforms of 16 complex samples from `a` on, `4` for each 64 samples, each sample two signed fixed-point halves of a word. The results are in single precision, in natural",
    "order and not scaled. `b` has the factors, the first 4 lines of the table in kernels/fft64/fft64_table.h. The function is the network of butterflies with the chip's rounding, for any words in the table."]
  short := "Fourier transforms of 16 samples of `a`, with the factors in `b`."

def fft128Pass1 : LineCrate where
  kernel := Fft128_1.kernel
  formula := Fft128_1.formula
  same := Fft128_1.formula_ok
  name := "fft128_1"
  doc := ["Pass 1 of 3 of `n` Fourier transforms of 128 complex samples: stages 1 to 3. Its samples are two signed fixed-point halves of a word, and it writes single precision.",
    "`b` has the factors, the first 3 lines of the table in kernels/fft128_1/fft128_table.h. An author calls `fft128` of rattle/fft128, which does all passes."]
  short := "Pass 1 of 3 of the Fourier transforms of 128 samples."

def fft128Pass2 : LineCrate where
  kernel := Fft128_2.kernel
  formula := Fft128_2.formula
  same := Fft128_2.formula_ok
  name := "fft128_2"
  doc := ["Pass 2 of 3 of `n` Fourier transforms of 128 complex samples: stages 4 and 5. It takes what pass 1 has written, and it writes single precision.",
    "`b` has the factors, the first 6 lines of the table in kernels/fft128_1/fft128_table.h. An author calls `fft128` of rattle/fft128, which does all passes."]
  short := "Pass 2 of 3 of the Fourier transforms of 128 samples."

def fft128Pass3 : LineCrate where
  kernel := Fft128_3.kernel
  formula := Fft128_3.formula
  same := Fft128_3.formula_ok
  name := "fft128_3"
  doc := ["Pass 3 of 3 of `n` Fourier transforms of 128 complex samples: stages 6 and 7. It takes what pass 2 has written, and it writes single precision.",
    "`b` has the factors, the first 18 lines of the table in kernels/fft128_1/fft128_table.h. An author calls `fft128` of rattle/fft128, which does all passes."]
  short := "Pass 3 of 3 of the Fourier transforms of 128 samples."

def shuf96 : LineCrate where
  kernel := Shuf96.kernel
  formula := Shuf96.formula
  same := Shuf96.formula_ok
  name := "shuf96"
  doc := ["Of each 96 half-words the first 48 go to the even places and the others to the odd ones, for `n` rounds of three lines, two such blocks each.",
    "Four times one behind the other it turns 16 rows of 6 into columns: with that it undoes the interleaver of 802.11 for QPSK. A minus zero (0x8000) becomes 0x0000; every other half-word stays as it is."]
  short := "The first half of each 96 half-words to the even places, the second to the odd ones."

def shuf192 : LineCrate where
  kernel := Shuf192.kernel
  formula := Shuf192.formula
  same := Shuf192.formula_ok
  name := "shuf192"
  doc := ["Of each 192 half-words the first 96 go to the even places and the others to the odd ones, for `n` rounds of three lines, one such block each. A minus zero (0x8000) becomes 0x0000; every other half-word stays as it is."]
  short := "The first half of each 192 half-words to the even places, the second to the odd ones."

def shuf192t : LineCrate where
  kernel := Shuf192t.kernel
  formula := Shuf192t.formula
  same := Shuf192t.formula_ok
  name := "shuf192t"
  doc := ["`shuf192`, where in the odd places 8 half-words change places with the next 8: behind four times `shuf192` it undoes the interleaver of 802.11 for 16-QAM. A minus zero (0x8000) becomes 0x0000; every other half-word stays as it is."]
  short := "`shuf192`, with groups of 8 exchanged in the odd places."

def rows3 : LineCrate where
  kernel := Rows3.kernel
  formula := Rows3.formula
  same := Rows3.formula_ok
  name := "rows3"
  doc := ["Rows of 16 half-words, by turns from the first, the second and the third of three lines, for `n` rounds. The first three lines of `a` are read and make no difference:",
    "the lines that count begin behind them. The last step for 64-QAM, behind `mix3`. A minus zero (0x8000) becomes 0x0000; every other half-word stays as it is."]
  short := "Rows of 16 half-words from three lines by turns."

def mix3 : LineCrate where
  kernel := Mix3.kernel
  formula := Mix3.formula
  same := Mix3.formula_ok
  name := "mix3"
  doc := ["Three lines of output for each line of `a`, `b` and `c`: place `g` in a row of 16 half-words comes from another input for each `g % 3`, for `n` lines of each input.",
    "The second permutation of the interleaver of 802.11 for 64-QAM, on the three levels of soft bits. A minus zero (0x8000) becomes 0x0000; every other half-word stays as it is."]
  short := "Half-words from three inputs by turns."

def crates : List LineCrate := [cmulConj, dotConj, fir16, corr32, cmulConjSf, fft64, fft32, fft16, fft128Pass1, fft128Pass2, fft128Pass3, cmul, lag16, addSf, mulSf, subAbs, shuf96, shuf192, shuf192t, rows3, mix3]
def kernels : List FullKernel := CmulConj.kernels ++ DotConj.kernels ++ Fir16.kernels ++ Corr32.kernels ++ CmulConjSf.kernels ++ Fft64.kernels ++ Fft32.kernels ++ Fft16.kernels ++ Fft128_1.kernels ++ Fft128_2.kernels ++ Fft128_3.kernels ++ Cmul.kernels ++ Lag16.kernels ++ AddSf.kernels ++ MulSf.kernels ++ SubAbs.kernels ++ Shuf96.kernels ++ Shuf192.kernels ++ Shuf192t.kernels ++ Rows3.kernels ++ Mix3.kernels
end LineKernels
