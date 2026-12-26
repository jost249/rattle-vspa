# own_cmul

```c
void own_cmul(cfixed16 *c, const cfixed16 *a, const cfixed16 *b, unsigned n);
```

- **Computes** `c[i] = a[i] * b[i]` for `n` lines of 32 complex numbers in half_fixed (`cmulWord` in Cmul.lean, bit for bit). Results are cut off towards zero and stop at the largest value.
- **Asks for**: `a`, `b` and `c` at the start of a line (multiples of 128 bytes), `n` from 1 to 65536, and `c` apart from the `n + 4` lines that are read of `a` and of `b`. `a` and `b` may be the same.
- **Speed**: `3 n + 18` bundles, that is 3 for a line (two loads and a store, one memory access in a bundle).
- **Proved** (`make prove`): the text returns, writes these words and nothing else, and leaves the machine ready for the next kernel. `Cmul.kernels` is the list for `make prog KERNELS=`
  ([OWN_KERNELS.md](../../docs/OWN_KERNELS.md)).
- **Compared** (`make run`): 84 calls on the simulator and on the Lean machine for each `SEED`. Not run on the chip.
- **For what**: a carrier's frequency error, with the turns of an oscillator in `b`. The table has to come from the program; the checker doesn't accept the chip's own oscillator (NCO) yet.
