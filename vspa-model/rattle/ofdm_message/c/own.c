/* own_fft64 and own_cmul_conj_sf for a host. Bazel wants a C function for each kernel; the program itself runs on the vector unit only, so nobody calls these. They compute in the
   host's floating point: the sums are the kernels' up to the rounding, not bit for bit. */
#include <stdint.h>
#include <string.h>

static float single(uint32_t w) {
    float f;
    memcpy(&f, &w, 4);
    return f;
}

static uint32_t word(float f) {
    uint32_t w;
    memcpy(&w, &f, 4);
    return w;
}

static float half(uint32_t h) {
    float m = (float)(h & 0x7fff) / 32768;
    return h & 0x8000 ? -m : m;
}

static uint32_t to_half(float f) {
    float m = (f < 0 ? -f : f) * 32768;
    return (m >= 32767 ? 32767u : (uint32_t)m) | (f < 0 ? 0x8000u : 0);
}

/* n transforms of 64 points: six stages of butterflies, each with a factor from the ten lines of w. */
void own_fft64(uint32_t *y, const uint32_t *x, const uint32_t *w, uint32_t n) {
    for (; n; n--, x += 64, y += 128) {
        float v[64][2], u[64][2];
        for (int p = 0; p < 64; p++) v[p][0] = half(x[p] & 0xffff), v[p][1] = half(x[p] >> 16);
        for (int s = 0; s < 6; s++) {
            for (int p = 0; p < 32; p++) {
                int line = s < 4 ? s : s == 4 ? 4 + p / 8 % 2 : 6 + p / 8, low = p % (1 << s), to = 2 * (p - low) + low;
                float re = single(w[32 * line + 2 * (p % 8)]), im = single(w[32 * line + 2 * (p % 8) + 1]);
                float a = re * v[p + 32][0] - im * v[p + 32][1], b = re * v[p + 32][1] + im * v[p + 32][0];
                u[to][0] = v[p][0] + a, u[to][1] = v[p][1] + b;
                u[to + (1 << s)][0] = v[p][0] - a, u[to + (1 << s)][1] = v[p][1] - b;
            }
            memcpy(v, u, sizeof v);
        }
        for (int p = 0; p < 64; p++) y[2 * p] = word(v[p][0]), y[2 * p + 1] = word(v[p][1]);
    }
}

/* conj(h) * f for 32 n values. */
void own_cmul_conj_sf(uint32_t *y, const uint32_t *h, const uint32_t *f, uint32_t n) {
    for (uint32_t i = 0; i < 32 * n; i++) {
        float a = single(h[2 * i]), b = single(h[2 * i + 1]), c = single(f[2 * i]), d = single(f[2 * i + 1]);
        y[i] = to_half(a * c + b * d) | to_half(a * d - b * c) << 16;
    }
}
