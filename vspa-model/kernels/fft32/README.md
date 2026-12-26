# own_fft32

```c
void own_fft32(cfloat32 *y, const cfixed16 *x, const cfloat32 *w, unsigned n);
```

`2 n` FFTs of 32 points, one behind the other, half_fixed to single precision, in natural order, not scaled; `59 n + 10` bundles. The table is the one of own_fft64, of which it reads the first 6 lines.
Everything else, the inverse transform too, is in [fft64](../fft64/README.md).
