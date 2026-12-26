# Filters with T real taps

```c
void own_fir_tapsT(cfixed16 *y, const cfixed16 *x, const fixed16 *h, unsigned n);    /* T = 8 to 33, a number in the name */
```

`make T=24 prove check run` writes the kernel for 24 taps into `build/24`, has Lean prove it, and compares it. A kernel per length; for fewer than 8 taps add zeros.

- **Computes** `y[j] = h[0] x[j] + h[1] x[j+1] + … + h[T-1] x[j+T-1]` for the `64 n` complex samples of `y`, all in half_fixed. The sum runs in single precision, rounded as the arithmetic unit does after
  each tap, and is rounded to half_fixed at the end (`Vspa.Backend.Fir.fir`, bit for bit). With 16 taps this is the formula of [fir16](../fir16/README.md) (`make same`).
- **Asks for**: `x`, `h` and `y` at the start of a line (multiples of 128 bytes), `n` from 1 to 65536 (pairs of lines), and `y` apart from the lines that are read: one of `h` and `2n + 2` of `x`,
  or `2n + 3` with 8 to 10 taps.
- **Speed**: `2T n + 19` bundles, that is one for each tap and 32 samples. While `ror` moves the window of one line in R0 and R1, the next one is loaded into R2 and R3, and the other way round.
- **Proved** (`make prove`): the text returns, writes these words and nothing else, and leaves the machine ready for the next kernel. There is one proof of the formula for all lengths
  ([FirKernel.lean](../../VspaModel/Backend/FirKernel.lean)); for a length Lean only runs the check on the text. So `gen.py`, which writes the texts, need not be trusted. `make refuse` shows that the
  check refuses changed texts. The list for `make prog` is `KERNELS=FirTapsT:FirTapsT.kernels KERNELS_PATH=…/build/T` ([OWN_KERNELS.md](../../docs/OWN_KERNELS.md)).
- **Compared** (`make run`): 36 calls on the simulator and on the Lean machine for each `SEED`. `make lengths` does all of this for several lengths.
  On the chip: T = 8, 16 and 33, n = 1 to 7 on one board, values and cycles as on the simulator.
