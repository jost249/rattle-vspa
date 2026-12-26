# own_lag16

```c
void own_lag16(cfixed16 *c, const cfixed16 *a, const cfixed16 *b, unsigned n);
```

- **Computes** `c[i] = conj(a[i]) * b[i + 16]` for the `32 n` complex numbers of `c`, in half_fixed (`cmulWord` in Lag16.lean, bit for bit). Results are cut off towards zero and stop at the largest value.
- **Asks for**: `a`, `b` and `c` at the start of a line (multiples of 128 bytes), `n` from 1 to 65536, and `c` apart from the `n + 4` lines that are read of `a` and of `b`. `a` and `b` may be the same.
  Line `n + 1` of `b` counts for the last 16 results; the other lines read ahead are loaded and not used.
- **Speed**: `3 n + 19` bundles, that is 3 for a line (two loads and a store, one memory access in a bundle).
- **Proved** (`make prove`): the text returns, writes these words and nothing else, and leaves the machine ready for the next kernel. `Lag16.kernels` is the list for `make prog KERNELS=`
  ([OWN_KERNELS.md](../../docs/OWN_KERNELS.md)).
- **Compared** (`make run`): 84 calls on the simulator and on the Lean machine for each `SEED`. Not run on the chip.
- **For what**: where a signal repeats after 16 samples, with the same samples as `a` and `b`. [own_fir16](../fir16/README.md) with 16 equal taps then makes the moving sum. For a distance of 32 samples or a
  multiple of it take [own_cmul_conj](../cmul_conj/README.md) and give it `b` some lines later.
