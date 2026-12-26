/* own_lag16 for a host without a vector unit, by the formula in kernels/lag16/Lag16.lean. A half word is a sign and 15 bits of fraction. The vector unit computes in
   single precision and cuts off every product and every sum, so integers do: a product has 30 bits of fraction. */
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

void own_lag16(uint32_t *c, const uint32_t *a, const uint32_t *b, uint32_t n) {
    for (uint32_t j = 0; j < 32 * n; j++) {
        int64_t ar = part(a, 2 * j), ai = part(a, 2 * j + 1), br = part(b + 16, 2 * j), bi = part(b + 16, 2 * j + 1);
        c[j] = half(cut(cut(ar * br) + cut(ai * bi))) | half(cut(cut(ar * bi) + cut(-ai * br))) << 16;
    }
}
