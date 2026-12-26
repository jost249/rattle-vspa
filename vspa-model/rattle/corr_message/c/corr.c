/* own_corr32 for a host without a vector unit, by the formula in VspaModel/Backend/CorrKernel.lean. A half word is a sign and 15 bits of fraction. The vector unit computes in
   single precision and cuts off every product and every sum, so integers do: a product has 30 bits of fraction,
   and the sum of the two products is cut off before it is added. */
#include <stdint.h>

static int64_t part(const uint32_t *w, uint32_t i) {
    uint32_t h = w[i / 2] >> 16 * (i % 2) & 0xffff;
    return h >> 15 ? -(int64_t)(h & 0x7fff) : (int64_t)(h & 0x7fff);
}

/* The first 24 bits of a number. */
static int64_t cut(int64_t x) {
    int64_t m = x < 0 ? -x : x, bit = 1;
    while (m / bit >= 1 << 24) bit *= 2;
    m -= m % bit;
    return x < 0 ? -m : m;
}

static uint32_t half(int64_t x) {
    int64_t m = (x < 0 ? -x : x) >> 15;
    return (uint32_t)(m > 32767 ? 32767 : m) | (x < 0 ? 0x8000u : 0);
}

void own_corr32(uint32_t *y, const uint32_t *x, const uint32_t *s, uint32_t n) {
    for (uint32_t j = 0; j < 32 * n; j++) {
        int64_t re = 0, im = 0;
        for (uint32_t k = 0; k < 32; k++) {
            int64_t sr = part(s, 2 * k), si = part(s, 2 * k + 1), xr = part(x + j, 2 * k), xi = part(x + j, 2 * k + 1);
            re = cut(re + cut(cut(sr * xr) + cut(si * xi)));
            im = cut(im + cut(cut(sr * xi) + cut(-si * xr)));
        }
        y[j] = half(re) | half(im) << 16;
    }
}
