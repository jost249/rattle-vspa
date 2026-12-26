# Correlation with T complex values

```c
void own_corrT(cfixed16 *y, const cfixed16 *x, const cfixed16 *s, unsigned n);    /* T = 8 to 32, a number in the name */
```

`make T=16 prove check run` writes the kernel for a sequence of 16 values into `build/16`, has Lean prove it, and compares it. A kernel per length; for fewer than 8 values add zeros.

- **Computes** `y[j] = conj(s[0]) x[j] + conj(s[1]) x[j+1] + … + conj(s[T-1]) x[j+T-1]` for the `32 n` complex samples of `y`, all in half_fixed: how well the known sequence `s`, a preamble for example, fits
  at each place of `x`. The sum runs in single precision, rounded as the arithmetic unit does at each step, and is rounded to half_fixed at the end (`Vspa.Backend.Corr.corr`, bit for bit).
  A result above the largest value stops there, so scale `s` such that its magnitudes add up to less than 1.
- **Asks for**: `x`, `s` and `y` at the start of a line (multiples of 128 bytes), `n` from 1 to 65536, and `y` apart from the lines that are read: `n + 2` of `x` and one of `s`.
- **Speed**: `2T n + 20` bundles, that is two for each value and 32 samples, as a complex product takes half a line. The lower half of a line of `y` comes from a window in R0 and R1, the upper one from
  R2 and R3; one is loaded while `ror` moves the other.
- **Proved** (`make prove`): the text returns, writes these words and nothing else, and leaves the machine ready for the next kernel. There is one proof of the formula for all lengths
  ([CorrKernel.lean](../../VspaModel/Backend/CorrKernel.lean)); for a length Lean only runs the check on the text, so `gen.py`, which writes the texts, need not be trusted. `make refuse` shows that the
  check refuses changed texts. The list for `make prog` is `KERNELS=CorrT:CorrT.kernels KERNELS_PATH=…/build/T` ([OWN_KERNELS.md](../../docs/OWN_KERNELS.md)).
- **From Rattle**: `rattle/kernel_corr32`, and the program `rattle/corr_message`. For another length, `mkdir ../corr24 && python3 gen.py 24 ../corr24` writes its kernel with the formula for
  Rattle. Then go on with step 2 of [KERNEL_TO_PROGRAM.md](../../docs/KERNEL_TO_PROGRAM.md).
  If the samples come from another kernel, the program's proof needs `corr32_first` (`rattle/kernel_corr32/specs/Lib.antt`): the second line read ahead makes no difference. For another
  length copy it and write that length for 32 in the names and in `C.corr_first 32`.
- **Compared** (`make run`): 84 calls on the simulator and on the Lean machine for each `SEED`. `make lengths` does all of this for several lengths.
  On the chip: T = 8, 16 and 32, n = 1 to 7 on one board, values and cycles as on the simulator.
