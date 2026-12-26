# Which filter a Rattle program calls

A filter with real taps for complex samples is `y[j] = h[0] x[j] + h[1] x[j+1] + … + h[T-1] x[j+T-1]`, all in half_fixed. A Rattle program calls it by `line_kernels::apply2`
([KERNEL_TO_PROGRAM.md](KERNEL_TO_PROGRAM.md), "The program").

| Taps | Take | Bundles for `64 n` samples |
|---|---|---|
| 13 to 33 | `FirAny<T>` of `rattle/kernel_fir_any` | `2T n + 18` |
| 1 to 12 | `FirAny<13>`, with zeros behind the last tap | `26 n + 18` |
| 1 to 12, and the cycles matter | a kernel for `T` = 8 to 12 taps, written by `kernels/fir` ("A kernel for one length") | `2T n + 19` |
| 16, for an odd number of lines of 32 samples | `Fir16` of `rattle/kernel_fir16` | `17` for each line, `+ 24` |
| more than 33 | there is no kernel | |

A kernel for one length is no faster than `FirAny` with as many taps. It pays below 13 taps only: with 8 taps it takes 16 bundles for 64 samples instead of 26.

## Calling it

`rattle/taps_message` is a whole program, with 25 taps. For a filter with 5 taps:

```rust
use kernel_fir_any::FirAny;

// 5 taps and 8 zeros: the kernel takes 13 taps or more.
apply2::<FirAny<13>>(y, x, h, n);
```

- **`y`** has `2 n` lines, that is `64 n` samples. `n` is from 1 to 65536.
- **`x`** has `2 n + 3` lines. The kernel always loads the last three. The sum for the last samples of `y` reads the first `T - 1` samples behind line `2 n`, so they have to be real ones; what comes
  after them doesn't matter.
- **`h`** is one line with two taps in a word, `h[0]` in the lower half of the first word. What is behind tap `T - 1` doesn't matter.
- **Order.** Many write a filter as `h[k] x[j-k]`. For that, give the taps in reverse order, and `x` from `T - 1` samples earlier on.
- **Size.** The sum is in single precision, and the result is rounded to half_fixed at the end. A real or imaginary part of magnitude 1 or more stops at the largest value, with its sign. If the
  magnitudes of the taps add up to less than 1, this can't happen.

## Zeros behind the taps

- **Write them.** With `FirAny<13>` the kernel uses 13 taps, so the 8 half-words behind a filter of 5 have to be 0. If a message brings the taps, whoever sends it has to send the zeros too, or the
  program sets them.
- **The zeros go behind the last tap**, never in front, where they would move the output. In the reversed order of a `h[k] x[j-k]` filter that is behind `h[0]`.
- **The words stay the same.** The formula with 1 to 12 taps, and with zeros up to 8 or 13, gives the same words in 2,340 comparisons in Lean, with zeros of both signs, the largest and the
  smallest values. This is a test, not a theorem.
- **What the contract says.** It names the function that the kernel computes, `fir_any n 13 a b`, with the words of the taps as they are. If your contract shall speak of 5 taps, you have to prove that the zeros
  add nothing. There is no lemma for this.

## A kernel for one length

For 8 to 12 taps. A length below 8 takes the kernel for 8, with zeros. Each length is a kernel and a crate of its own, and the program's verdict names it as its axiom.

1. Write text and Lean file into a folder of their own:

   ```sh
   mkdir kernels/fir_taps8 && python3 kernels/fir/gen.py 8 kernels/fir_taps8
   ```

2. In `kernels/LineKernels.lean`, `import FirTaps8` and `import VspaModel.Backend.FirCount`, and

   ```lean
   def firTaps8 : LineCrate where
     kernel := FirTaps8.kernel
     formula := Fir.fixedFormula "fir_taps8" 8
     same := Fir.fixedFormula_ok _ (by decide) rfl rfl
     name := "fir_taps8"
     doc := ["The first 8 real taps of `b` for the `64 n` complex samples from `a` on: sample `j` of `y` is the sum of `b[k] * a[j + k]`."]
     short := "The first 8 real taps of `b`, two in a word, over the samples of `a`."
   ```

   Add `firTaps8` to `crates` and `FirTaps8.kernels` to `kernels`, and in `kernels/Makefile` `fir_taps8/FirTaps8` to `MODULES`.
3. `make -C kernels crate NAME=fir_taps8` writes `rattle/kernel_fir_taps8`, with the type `FirTaps8`. Then go on at "Is it the same kernel?" in [KERNEL_TO_PROGRAM.md](KERNEL_TO_PROGRAM.md).

`x` has `2 n + 3` lines for 8 to 10 taps and `2 n + 2` for more. The crate has the right number.

These steps were run with 8 taps. Lean accepts the kernel, and Rattle the crate; with a line of `x` less it refuses the crate. No program with this crate has been built.

## Complex taps

`kernels/corr` writes kernels for 8 to 32 complex values, with the conjugate of each: a correlation with a known sequence. For a filter with complex taps give their conjugates. It takes `2T n + 20` bundles for `32 n` samples, twice as
many as real taps. There is no crate for Rattle.
