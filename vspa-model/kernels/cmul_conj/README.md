# own_cmul_conj

```c
void own_cmul_conj(cfixed16 *c, const cfixed16 *a, const cfixed16 *b, unsigned n);
```

- **Computes** `c[i] = conj(a[i]) * b[i]` for `n` lines of 32 complex numbers in half_fixed (`cmulWord` in CmulConj.lean, bit for bit). Results are cut off towards zero and stop at the largest value.
- **Asks for**: `a`, `b` and `c` at the start of a line (multiples of 128 bytes), `n` from 1 to 65536, and `c` apart from the `n + 4` lines that are read of `a` and of `b`. `a` and `b` may be the same.
- **Speed**: `3 n + 18` bundles, that is 3 for 32 products (two loads and a store for each line, one memory access in a bundle).
- **Proved** (`make prove`): the text returns, writes these words and nothing else, and leaves the machine ready for the next kernel. `CmulConj.kernels` is the list for `make prog KERNELS=`
  ([OWN_KERNELS.md](../../docs/OWN_KERNELS.md)).
- **Compared** (`make run`): 84 calls on the simulator and on the Lean machine for each `SEED`. On the chip: 210 calls with n = 1 to 7 on one board, values and cycles as on the simulator.
