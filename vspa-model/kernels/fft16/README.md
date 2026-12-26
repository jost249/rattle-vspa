# own_fft16

```c
void own_fft16(cfloat32 *y, const cfixed16 *x, const cfloat32 *w, unsigned n);
```

`4 n` FFTs of 16 points, one behind the other, half_fixed to single precision, in natural order, not scaled; `45 n + 10` bundles. The table is the one of own_fft64, of which it reads the first 4 lines.
Everything else, the inverse transform too, is in [fft64](../fft64/README.md).
