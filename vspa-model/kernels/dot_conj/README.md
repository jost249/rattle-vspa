# own_dot_conj

```c
void own_dot_conj(cfloat32 *sum, const cfixed16 *a, const cfixed16 *b, unsigned n);
```

- **Computes** the sum of `conj(a[i]) * b[i]` over `2 n` lines of 32 complex numbers in half_fixed, in single precision (`sum` in DotConj.lean, bit for bit: 16 sums over the lines, then these
  added up in order). `sum` gets a whole line, 16 copies of the result.
- **Asks for**: `a`, `b` and `sum` at the start of a line (multiples of 128 bytes), `n` from 1 to 65536, and the line of `sum` apart from the `2 n + 4` lines that are read of `a` and the `2 n + 3`
  of `b`. `a` and `b` may be the same (then it is the energy).
- **Speed**: `4 n + 38` bundles, that is 2 for 32 products (two loads, one memory access in a bundle).
- **Proved** (`make prove`): the text returns, writes these words and nothing else, and leaves the machine ready for the next kernel. `DotConj.kernels` is the list for `make prog KERNELS=`
  ([OWN_KERNELS.md](../../docs/OWN_KERNELS.md)).
- **Compared** (`make run`): 72 calls on the simulator and on the Lean machine for each `SEED`. On the chip: n = 1 to 6 on one board, also right behind the other kernels of this folder, values and cycles as on the simulator.
