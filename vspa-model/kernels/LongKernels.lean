/- The kernels of LineKernels.lean and those whose check takes minutes: `make -C kernels long`, and `make prog … KERNELS=LongKernels:LongKernels.kernels`. tests/program takes this list only for
a program that calls one of them. -/
import LineKernels
import Fft256_1
import Fft256_2
import Fft256_3
import Fft256_4
import FirAny

namespace LongKernels
open Vspa.Backend

def firAny : LineCrate where
  kernel := FirAny.kernel
  formula := FirAny.formula
  same := FirAny.formula_ok
  name := "fir_any"
  doc := ["The first `t` real taps of `b` for the `64 n` complex samples from `a` on, each two signed fixed-point halves of a word: sample `j` of `y` is the sum of `b[k] * a[j + k]`.",
    "The taps are two in a word, 13 to 33 of them. The kernel always loads three lines of samples after the `2 n` that have an output."]
  short := "The first `T` real taps of `b`, two in a word, over the samples of `a`."

def fft256Pass1 : LineCrate where
  kernel := Fft256_1.kernel
  formula := Fft256_1.formula
  same := Fft256_1.formula_ok
  name := "fft256_1"
  doc := ["Pass 1 of 4 of `n` Fourier transforms of 256 complex samples: stages 1 and 2. Its samples are two signed fixed-point halves of a word, and it writes single precision.",
    "`b` has the factors, the first 2 lines of the table in kernels/fft256_1/fft256_table.h. An author calls `fft256` of rattle/fft256, which does all passes."]
  short := "Pass 1 of 4 of the Fourier transforms of 256 samples."

def fft256Pass2 : LineCrate where
  kernel := Fft256_2.kernel
  formula := Fft256_2.formula
  same := Fft256_2.formula_ok
  name := "fft256_2"
  doc := ["Pass 2 of 4 of `n` Fourier transforms of 256 complex samples: stages 3 and 4. It takes what pass 1 has written, and it writes single precision.",
    "`b` has the factors, the first 4 lines of the table in kernels/fft256_1/fft256_table.h. An author calls `fft256` of rattle/fft256, which does all passes."]
  short := "Pass 2 of 4 of the Fourier transforms of 256 samples."

def fft256Pass3 : LineCrate where
  kernel := Fft256_3.kernel
  formula := Fft256_3.formula
  same := Fft256_3.formula_ok
  name := "fft256_3"
  doc := ["Pass 3 of 4 of `n` Fourier transforms of 256 complex samples: stages 5 and 6. It takes what pass 2 has written, and it writes single precision.",
    "`b` has the factors, the first 10 lines of the table in kernels/fft256_1/fft256_table.h. An author calls `fft256` of rattle/fft256, which does all passes."]
  short := "Pass 3 of 4 of the Fourier transforms of 256 samples."

def fft256Pass4 : LineCrate where
  kernel := Fft256_4.kernel
  formula := Fft256_4.formula
  same := Fft256_4.formula_ok
  name := "fft256_4"
  doc := ["Pass 4 of 4 of `n` Fourier transforms of 256 complex samples: stages 7 and 8. It takes what pass 3 has written, and it writes single precision.",
    "`b` has the factors, the first 34 lines of the table in kernels/fft256_1/fft256_table.h. An author calls `fft256` of rattle/fft256, which does all passes."]
  short := "Pass 4 of 4 of the Fourier transforms of 256 samples."

def crates : List LineCrate := LineKernels.crates ++ [firAny, fft256Pass1, fft256Pass2, fft256Pass3, fft256Pass4]
def kernels : List FullKernel := LineKernels.kernels ++ FirAny.kernels ++ Fft256_1.kernels ++ Fft256_2.kernels ++ Fft256_3.kernels ++ Fft256_4.kernels
end LongKernels
