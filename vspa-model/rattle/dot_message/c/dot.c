/* own_dot_conj for a host without a vector unit, by the formula in kernels/dot_conj/DotConj.lean. A half word is a sign and 15 bits of fraction. The vector unit computes in
   single precision and cuts off every product and every sum, so integers do: a product has 30 bits of fraction. */
#include <stdint.h>
#include <string.h>

static int64_t part(uint32_t w, int high) {
    uint32_t h = high ? w >> 16 : w & 0xffff;
    return h >> 15 ? -(int64_t)(h & 0x7fff) : (int64_t)(h & 0x7fff);
}

/* The first 24 bits of a number. */
static int64_t cut(int64_t x) {
    int64_t m = x < 0 ? -x : x, bit = 1;
    while (m / bit >= 1 << 24) bit *= 2;
    m -= m % bit;
    return x < 0 ? -m : m;
}

/* The bits of x / 2^30, which has at most 24 bits here. */
static uint32_t single(int64_t x) {
    float f = (float)x / (1 << 30);
    uint32_t w;
    memcpy(&w, &f, sizeof w);
    return w;
}

void own_dot_conj(uint32_t *y, const uint32_t *a, const uint32_t *b, uint32_t n) {
    int64_t re[16] = {0}, im[16] = {0}, r = 0, i = 0;
    for (uint32_t k = 0; k < 64 * n; k++) {
        int64_t ar = part(a[k], 0), ai = part(a[k], 1), br = part(b[k], 0), bi = part(b[k], 1);
        re[k % 16] = cut(re[k % 16] + cut(cut(ar * br) + cut(ai * bi)));
        im[k % 16] = cut(im[k % 16] + cut(cut(ar * bi) - cut(ai * br)));
    }
    for (uint32_t k = 0; k < 16; k++) {
        r = cut(r + re[k]);
        i = cut(i + im[k]);
    }
    for (uint32_t k = 0; k < 16; k++) {
        y[2 * k] = single(r);
        y[2 * k + 1] = single(i);
    }
}
