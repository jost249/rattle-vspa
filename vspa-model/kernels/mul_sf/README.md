# own_mul_sf

```c
void own_mul_sf(float *c, const float *a, const float *b, unsigned n);
```

- **Computes** `c[i] = a[i] * b[i]` for the `32 n` real numbers of `n` lines in single precision (`mulWord` in MulSf.lean, bit for bit). Results are cut off towards zero. Numbers below the normal ones count as 0, and exponent 255 is a number like the others, as everywhere in the arithmetic unit.
- **Asks for**: `a`, `b` and `c` at the start of a line (multiples of 128 bytes), `n` from 1 to 65536, and `c` apart from the `n + 4` lines that are read of `a` and of `b`. `a` and `b` may be the same.
- **Speed**: `3 n + 16` bundles, that is 3 for a line (two loads and a store, one memory access in a bundle).
- **Proved** (`make prove`): the text returns, writes these words and nothing else, and leaves the machine ready for the next kernel. `MulSf.kernels` is the list for `make prog KERNELS=`
  ([OWN_KERNELS.md](../../docs/OWN_KERNELS.md)).
- **Compared** (`make run`): 84 calls on the simulator and on the Lean machine for each `SEED`. Not run on the chip.
