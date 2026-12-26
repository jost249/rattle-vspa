# FFTs of 128 and 256 points: own_fft128_1 to _3, own_fft256_1 to _4

```c
void own_fft128_1(cfloat32 *y, const cfixed16 *x, const cfloat32 *w, unsigned n);   /* then _2 and _3, whose x is a cfloat32 too */
void own_fft256_1(cfloat32 *y, const cfixed16 *x, const cfloat32 *w, unsigned n);   /* then _2, _3 and _4 */
```

A transform of this length does not fit into the registers. So it is done in passes from memory to memory, each a kernel of its own, two or three stages at a time. The first pass takes samples in half_fixed; everything behind it is
single precision. One after the other, with the same table, they give `n` FFTs in natural order, not scaled:

```c
own_fft128_1(a, x, w, n); own_fft128_2(b, a, w, n); own_fft128_3(y, b, w, n);
own_fft256_1(a, x, w, n); own_fft256_2(b, a, w, n); own_fft256_3(a, b, w, n); own_fft256_4(y, a, w, n);
```

Two buffers are enough, since `a` and `y` may be the same. No pass works in place: its `y` has to be apart from its `x` and from the table.

| | stages | bundles for `n` rounds | lines of the table |
|---|---|---|---|
| `own_fft128_1` | 1 to 3 | `69 n + 10` | 3 |
| `own_fft128_2` | 4, 5 | `50 n + 10` | 6 |
| `own_fft128_3` | 6, 7 | `53 n + 10` | 18 |
| **128 points** | | **`172 n + 30`** | 18 |
| `own_fft256_1` | 1, 2 | `99 n + 10` | 2 |
| `own_fft256_2` | 3, 4 | `98 n + 10` | 4 |
| `own_fft256_3` | 5, 6 | `104 n + 10` | 10 |
| `own_fft256_4` | 7, 8 | `104 n + 10` | 34 |
| **256 points** | | **`405 n + 40`** | 34 |

- **The contract, bit for bit** (`wordOut` in [FftKernel.lean](../../VspaModel/Backend/FftKernel.lean)): a pass is stages `s0` to `s0 + d - 1` of the network of butterflies that own_fft64 has too ([its README](../fft64/README.md)).
  `fft128` and `fft256` in [FftPasses.lean](../../VspaModel/Backend/FftPasses.lean) prove that the passes one behind the other are the whole network, rounding included.
- **Error**: `Fft.error` is about the whole network, so it holds here: every result is within 3.79e-4 (128 points) or 8.65e-4 (256) of the DFT of the samples, for any samples in half_fixed (each part below 1 in magnitude). The largest result is about the number of points.
- **The table `w`** begins with the 10 lines of own_fft64, and continues in the same way with 8 lines for stage 7 and 16 for stage 8: factor `8 i + m` of stage `s`, counted from 1, is `exp(-2πi (8 i + m) / 2^s)`, in line `2^(s-4) + 2 + i`.
  fft128_table.h and ../fft256_1/fft256_table.h have the words, and those for **the inverse transform**. That one does not contain the factor `1/128` or `1/256`; the caller divides. A table for more points is good for fewer. `table_ok` in FftError.lean proves
  that each factor is within `3/8 * 2^-23` of the exact one; `make table` also tests that it is the nearest number, and `make words` that the words in C are those of the proof.
- **Asks for**: `x`, `w` and `y` at the start of a line (multiples of 128 bytes), and `n` at least 1: `y` has `8 n` lines (128 points) or `16 n` (256), and so has `x`, but half as many in the first pass. No line is read ahead.
- **Proved** (`make prove` in each folder): the text returns, writes these words and nothing else, and leaves the machine ready for the next kernel. gen.py, which writes the texts, need not be trusted.
- **Compared**: `make run` in each folder, on the simulator and on the Lean machine, 36 to 44 calls for each `SEED` with both tables, and three changed texts that give wrong words. A later pass gets what the formula gives for the ones
  before it, and random numbers. `make chain` here and in fft256_1 calls all passes in one program on the simulator: every word is right, and random samples come back from the transform and the inverse one within 4.2e-4 (128) and 4.9e-4 (256) with `SEED` 1,
  nearly all of it from the rounding to half_fixed in between. Measured against numpy's FFT, the largest error is 4.4e-5 and 1.1e-4. The last pass of 256 points runs with one round only, since two do not fit into the memory of the simulator's linker file.
  On one LA9310 board the whole transforms of 128 and 256 points gave the same values as the simulator, in as many cycles.
- **From Rattle**: `fft128(y, x, table, room, n)` of `rattle/fft128` and `fft256` of `rattle/fft256` make all the calls. `rattle/spectrum_message` is a program with `fft128`, compared on the simulator with `make -C tests/spectrum_message`;
  `fft256` has been proved, but no program with it has run.

gen.py writes the texts (`make text`), table.py the tables (`make table`). The other six folders use run.c and run.py of this one.
