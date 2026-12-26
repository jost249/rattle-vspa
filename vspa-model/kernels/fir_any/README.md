# A filter with t real taps, t at run time

```c
void own_fir_any(cfixed16 *y, const cfixed16 *x, const fixed16 *h, unsigned n, unsigned t);    /* t = 13 to 33 */
```

- **Computes** `y[j] = h[0] x[j] + h[1] x[j+1] + … + h[t-1] x[j+t-1]` for the `64 n` complex samples of `y`, the formula of [fir](../fir/README.md) (`Vspa.Backend.Fir.fir t`), all in half_fixed.
- **Asks for**: `x`, `h` and `y` at the start of a line (multiples of 128 bytes), `n` from 1 to 65536 (pairs of lines), `t` from 13 to 33, and `y` apart from the lines that are read: one of `h` and `2n + 3`
  of `x`. These do not depend on `t`. What is in `h` behind tap `t - 1` does not matter.
- **Speed**: `2t n + 18` bundles, that is one for each tap and 32 samples, as with a fixed number of taps. Each line has a loop of one bundle for `t - 12` of its taps.
- **Proved** (`make prove`): for every such `t` the text returns, writes these words and nothing else, and leaves the machine ready for the next kernel. Lean runs the checks for each of the 21 values of `t`, on
  the text with `t` in place of the register in its first bundle; that the real text does the same is a theorem ([CountKernel.lean](../../VspaModel/Backend/CountKernel.lean), "Line kernels" in
  [PROOFS.md](../../docs/PROOFS.md)). This takes some minutes and 3.5 GB for each of the `JOBS` (2) that run at a time. `make refuse` shows that changed texts, and a tap less or more in the formula, are refused.
  The list for `make prog` is `KERNELS=FirAny:FirAny.kernels KERNELS_PATH=…/build` ([OWN_KERNELS.md](../../docs/OWN_KERNELS.md)).
- **Compared** (`make run`): 63 calls on the simulator and on the Lean machine for each `SEED`, all `t` with `n` = 1 to 3. Not measured on the chip.
