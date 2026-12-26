# own_fft64, own_fft32, own_fft16

```c
void own_fft64(cfloat32 *y, const cfixed16 *x, const cfloat32 *w, unsigned n);   /*   n FFTs of 64 points */
void own_fft32(cfloat32 *y, const cfixed16 *x, const cfloat32 *w, unsigned n);   /* 2 n FFTs of 32 points */
void own_fft16(cfloat32 *y, const cfixed16 *x, const cfloat32 *w, unsigned n);   /* 4 n FFTs of 16 points */
```

For 128 and 256 points see [fft128_1](../fft128_1/README.md).

**How exact**: for any samples in half_fixed (each part below 1 in magnitude), every result is within 1.63e-4 (64 points), 6.76e-5 (32) or 2.71e-5 (16) of the exact, unscaled DFT. That is proved.

In short: FFTs of `L` = 64, 32 or 16 points, input half_fixed, output single precision, both in natural order, the result not scaled. With another table the inverse one, without its factor `1/L`.

| | transforms in a round | bundles for `n` rounds | for each transform | lines of the table |
|---|---|---|---|---|
| `own_fft64` | 1 | `68 n + 10` | 68 | 10 |
| `own_fft32` | 2 | `59 n + 10` | 29.5 | 6 |
| `own_fft16` | 4 | `45 n + 10` | 11.25 | 4 |

- **Computes** `64 n / L` FFTs, one behind the other: `y[L i + k]` is the sum of `x[L i + j] * exp(-2πi j k / L)`, not scaled. `x` is half_fixed, `y` single precision, both in natural order.
- **The contract, bit for bit** (`wordOut` in [FftKernel.lean](../../VspaModel/Backend/FftKernel.lean)), is the network of radix-2 butterflies `u ± w v` over six, five or four stages, each rounded as `cmad` rounds it. `x` is taken as it is, nothing is
  lost there. `Vspa.Arith.Dft.exact_dft` says that the same network without rounding is the DFT, if the table holds the powers of the root of unity. With rounding,
  every result is near the DFT ("Error", below).
- **The table `w`** comes from the caller, 10 lines; the shorter transforms use the first 6 or 4 of the same table. A line has 8 factors in its first half and the same 8 again in its second. With `e(a, b) = exp(-2πi a / b)`, factor `m` is
  - line `s` = 0 to 3: `e(m mod 2^s, 2^(s+1))`
  - lines 4 and 5: `e(m, 32)` and `e(8 + m, 32)`
  - lines 6 to 9: `e(m, 64)`, `e(8 + m, 64)`, `e(16 + m, 64)` and `e(24 + m, 64)`

  fft64_table.h has the words, `fft64_w` for this and `fft64_w_inverse` with `exp(+2πi …)`; table.py writes them. `make table` compares each
  of the 640 words with the number computed to 60 digits: it has to be the nearest one in single precision. That is a test; `table_ok` in
  [FftError.lean](../../VspaModel/Backend/FftError.lean) proves, for the same words (`make words` in fft128_1 compares them), that each factor is within `3/8 * 2^-23` of the exact one. The bit-exact contract holds for any words in the table.
- **The inverse transform** is the same kernel with `fft64_w_inverse`, for all three lengths and at the same speed. **It does not divide by `L`**: from the transform `X` of `x` it makes `L x`, so the caller
  divides by `L`, before or after. The input is half_fixed, so a result of the transform has to be scaled below 1 and rounded before it can go back in; `make run` does so with `1/L`
  ("There and back", below).
- **Asks for**: `x`, `w` and `y` at the start of a line (multiples of 128 bytes), `n` from 1 to 65536 (rounds of 64 samples), and `y` (`4 n` lines) apart from `x` (`2 n` lines) and from the table. No line is read ahead.
- **Speed**: the table above. The rounds do not overlap.
- **Control register 15**: the kernel turns the FFT switches on and leaves them off.
- **Proved** (`make prove`, in fft64, fft32 and fft16, under half a minute each): the text returns, writes these words and nothing else, and leaves the machine ready for the next kernel. There is one proof of the
  formula for all lengths (FftKernel.lean); for a kernel Lean only runs the check on the text. So gen.py, which writes the texts, need not be trusted. `Fft64.kernels`, `Fft32.kernels` and
  `Fft16.kernels` are the lists for `make prog KERNELS=` ([OWN_KERNELS.md](../../docs/OWN_KERNELS.md)). In Rattle own_fft64 is `rattle/kernel_fft64`.
- **Compared** (`make run`): 52 calls on the simulator and on the Lean machine for each `SEED`, with both tables, all words equal; and three changed texts, which give wrong words. On one chip (2026-12-25) the words and cycles were those of the simulator.
- **Error**: proved, `Fft.error` in FftError.lean. For every input and every place, `|y[k] - Y[k]| <= log2(L) * L * 85/24 * 2^-23`, where `Y` is the DFT of the samples without any rounding: **1.63e-4, 6.76e-5 and 2.71e-5** for
  64, 32 and 16 points, for the complex number and so for each part (`error_parts`). The largest result is about `L`, so this is a relative error of about 21, 18 and 14 steps of `2^-23` at full scale, and more for a small
  result. The numbers are those of any ordered field, so of the real ones too; the root of unity is given by `Principal`, "-1 with its angle halved seven times", the root for 256 points, of which the shorter transforms take a power, which exists wherever square roots do (`principal_exists`).
  The table is no open premise: Lean compares its words with the powers of the root in integers of 80 bits behind the point (`table_ok`), and a table of your own needs the same check, `okTable`. The same holds for the inverse transform.
  Measured against numpy's FFT with `SEED` 1:

  | | `L` = 64 | 32 | 16 |
  |---|---|---|---|
  | random samples (largest result) | 5.8e-6 (17) | 3.4e-6 (15) | 1.6e-6 (9) |
  | one tone at full scale | 1.9e-5 (64) | 7.8e-6 (32) | 2.0e-6 (16) |
  | full scale with signs in turn | 1.5e-5 (90) | 5.1e-6 (45) | 1.8e-6 (23) |
  | equal samples | 0 | 0 | 0 |
- **There and back**: random samples through the transform, the result divided by `L` and rounded to half_fixed, then through the inverse one. What comes out is within 2.4e-4 of the samples for 64 points,
  1.6e-4 for 32 and 1.0e-4 for 16. Nearly all of this is the rounding to half_fixed in between.

gen.py writes the three texts (`gen.py 32`), table.py fft64_table.h; `make text` in each folder calls them. fft32 and fft16 use run.c and run.py of this folder.
