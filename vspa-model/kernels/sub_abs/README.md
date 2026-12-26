# own_sub_abs

```c
void own_sub_abs(cfixed16 *c, const cfixed16 *a, const cfixed16 *b, unsigned n);
```

- **Computes** `c[i] = b[i] - |a[i]|` for each of the 64 half_fixed numbers of a line, over `n` lines (`subWord` in SubAbs.lean, bit for bit). Results stop at the largest value.
- **Asks for**: `a`, `b` and `c` at the start of a line (multiples of 128 bytes), `n` from 1 to 65536, and `c` apart from the `n + 4` lines that are read of `a` and of `b`. `a` and `b` may be the same.
- **Speed**: `3 n + 16` bundles, that is 3 for a line (two loads and a store, one memory access in a bundle).
- **Proved** (`make prove`): the text returns, writes these words and nothing else, and leaves the machine ready for the next kernel. `SubAbs.kernels` is the list for `make prog KERNELS=`
  ([OWN_KERNELS.md](../../docs/OWN_KERNELS.md)).
- **Compared** (`make run`): 84 calls on the simulator and on the Lean machine for each `SEED`. Not run on the chip.
- **For what**: the soft value of an inner bit of 16-QAM, from an equalized value `a` and the threshold `b`; twice in a row for 64-QAM.
- The assembler takes the two sign modes only in the order `S0chs, S0abs`.
