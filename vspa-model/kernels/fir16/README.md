# own_fir16

```c
void own_fir16(cfixed16 *y, const cfixed16 *x, const fixed16 *h, unsigned n);
```

- **Computes** `y[j] = h[0] x[j] + h[1] x[j+1] + … + h[15] x[j+15]` for the `32 n` complex samples of `y`, all in half_fixed. The sum runs in single precision, rounded as the arithmetic unit
  does after each tap, and is rounded to half_fixed at the end (`fir` in Fir16.lean, bit for bit). For the usual `h[k] x[j-k]` give the taps in reverse order and `x` 15 samples earlier.
- **Asks for**: `x`, `h` and `y` at the start of a line (multiples of 128 bytes), `n` from 1 to 65536, and `y` apart from the `n + 2` lines that are read of `x` and the one of `h`.
  The taps reach into line `n + 1` of `x`; the line behind it is loaded and not used.
- **Speed**: `17 n + 24` bundles, that is 17 for 32 samples: one for each tap, and one for the window.
- **Proved** (`make prove`): the text returns, writes these words and nothing else, and leaves the machine ready for the next kernel. `Fir16.kernels` is the list for `make prog KERNELS=`
  ([OWN_KERNELS.md](../../docs/OWN_KERNELS.md)). The loop over the taps lies inside the loop over the lines.
- **Compared** (`make run`): 84 calls on the simulator and on the Lean machine for each `SEED`. On the chip: n = 1 to 7 on one board, also right behind the other kernels of this folder, values and cycles as on the simulator.
