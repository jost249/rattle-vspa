# own_cmul_conj_sf

```c
void own_cmul_conj_sf(cfixed16 *y, const cfloat32 *h, const cfloat32 *f, unsigned n);
```

In short: `conj(h) * f` with single precision in and half_fixed out, for instance behind [own_fft64](../fft64/README.md), whose results are not scaled: a factor such as 1/64 goes into `h`.

**It reads 4 lines (512 bytes) beyond the end of `h` and of `f`** and does not use them. They have to be in the memory of the caller, and `y` must not lie there.

- **Computes** `y[i] = conj(h[i]) * f[i]` for `32 n` complex numbers, real part first (`sfWord` in CmulConjSf.lean, bit for bit). Results are cut off towards zero and stop at the largest value.
- **Asks for**: `h`, `f` and `y` at the start of a line (multiples of 128 bytes), `n` from 1 to 65536, and `y` (`n` lines) apart from the `2 n + 4` lines that are read of `h` and of `f`. `h` and `f` may
  be the same.
- **Speed**: `5 n + 14` bundles, that is 5 for 32 products (four loads and a store for each line of `y`, one memory access in a bundle).
- **Proved** (`make prove`): the text returns, writes these words and nothing else, and leaves the machine ready for the next kernel. `CmulConjSf.kernels` is the list for `make prog KERNELS=`
  ([OWN_KERNELS.md](../../docs/OWN_KERNELS.md)).
- **Compared** (`make run`): 84 calls on the simulator and on the Lean machine for each `SEED`. On one chip (2026-12-25) the words were those of the simulator.
