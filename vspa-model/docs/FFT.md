# The 64-point FFT in a Rattle program

`rattle/ofdm_message` is a whole program: it takes four OFDM symbols to the frequency domain and corrects the channel. Its middle is two calls of `line_kernels::apply2`. How to write such a program: [RECEIVER_STEP.md](RECEIVER_STEP.md).

```rust
apply2::<Fft64>(&mut spectrum[..SPECTRUM], x, factors, SYMBOLS as u32);
apply2::<CmulConjSf>(y, h, spectrum, RESULT as u32);
```

## What the proof says, and what it doesn't

- **It says**: for each message the result is, bit for bit, `cmul_conj_sf` of the reference and `fft64` of the samples and the factors. `fft64` is a network of butterflies in six stages, with the rounding of the chip.
- **It doesn't say that this is a Fourier transform.** Lean does, beside the verdict: `Fft.error_parts` ([FftError.lean](../VspaModel/Backend/FftError.lean)). For every input the real and the imaginary part of each value
  of the spectrum are within **1.63e-4** of the exact transform, not scaled; a tone at full scale gives 64 there. That is for one table of factors, `fft64_w` in `kernels/fft64/fft64_table.h`, or another that Lean's `okTable` accepts.
- **Two things are open between that theorem and this program.** The factors come with the message, and the contract holds for any words: with a wrong table the spectrum is wrong, and the verdict is the same. And no theorem
  joins the bound to the Rattle contract: Lean's function is printed for Rattle, and the printer is tested, not proved.
- **There is no bound for the result behind the product.** `CmulConjSf` rounds too, and the error of the spectrum is multiplied with the reference.
- **From the source to the image there are proofs in two systems**, and what one hands to the other is compared by programs, not proved: build with `ANTT=`, see step 7 of [KERNEL_TO_PROGRAM.md](KERNEL_TO_PROGRAM.md).

## `Fft64`: `y`, `x`, factors, `n`

| | Lines | Holds |
|---|---|---|
| `y` | `4 n` | the spectra, single precision, real part first; not scaled |
| `x` | `2 n` | `n` times 64 samples, half_fixed; the real part in the lower half of the word |
| factors | 10 | the table `fft64_w` of `kernels/fft64/fft64_table.h`; `fft64_w_inverse` for the inverse transform, without the factor 1/64 |

- **Order.** Samples and spectrum are in natural order: carrier 0 first, and the negative ones in the upper half, -32 to -1 at places 32 to 63. The reference has to have the same order.
- **Size.** Values of the spectrum can be up to 64 times as large as the samples' largest magnitude. Nothing overflows in single precision, but half_fixed holds less than 1. So scale before you go there.
- **No cyclic prefix.** Each symbol starts at a line and has 64 samples. Whoever sends the samples takes the prefix off: with it a symbol has 80 samples, two and a half lines.
- **The table comes with the message, not from the image.** The backend takes a `static FACTORS: [Line; 10]`, but a program that reads one has no theorem about its image yet. A `const` array
  would be written to the stack anew at each call.
- **Time**: `68 n + 10` bundles.
- **Other lengths**: `Fft32` and `Fft16` take the same lines, and the first 6 and 4 lines of the same table. `rattle/fft128` and `rattle/fft256` are functions over several kernels, with tables of their own and a second buffer;
  `rattle/spectrum_message` calls one. The proved bounds of the error are 6.76e-5 for 32 points, 2.71e-5 for 16, 3.79e-4 for 128 and 8.65e-4 for 256.

## `CmulConjSf`: `y`, `h`, `f`, `n`

`y = conj(h) * f`, for `32 n` values. `h` and `f` are single precision, `2 n + 4` lines each; `y` is half_fixed, `n` lines. The last four lines of `h` and `f` are loaded and not used: leave room for them,
also behind the spectrum, as `ROOM` does in the program. `cmul_conj_sf_first` says that they make no difference. `5 n + 14` bundles. It is made for what `Fft64` gives. `CmulConj` takes half_fixed inputs, and so do the filters.

- **The scale is in `h`.** For the usual result below 1 put the factor, 1/64 for instance, into the reference. It is single precision, so no bits are lost.
- A real or imaginary part of magnitude 1 or more stops at the largest value, with its sign.

## The test

`make -C tests/ofdm_message` builds the image from MIR in the repository and runs 60 messages on the simulator: all 15,360 words are what the formula gives, a message takes 434 cycles from the
wake-up to the answer, and the spectra differ from numpy's by 6.2e-6 at most, for samples below 1. With two lines of the spectrum exchanged in the kernel, the image is refused and its results are wrong.
The program needs 102 half-words of stack. On one LA9310 board 60 messages gave the same words as the simulator.
