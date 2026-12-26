/* The three passes of a transform of 128 points for a host. Bazel wants a C function for each kernel; the program itself runs on the vector unit only, so nobody calls these. They compute in
   the host's floating point: the sums are the kernels' up to the rounding, not bit for bit. */
#include <stdint.h>
#include <string.h>

static float half(uint32_t h) {
    float m = (float)(h & 0x7fff) / 32768;
    return h & 0x8000 ? -m : m;
}

/* Stages `from` to `to` - 1 of `n` transforms, in place. */
static void stages(float v[128][2], const float *w, int from, int to) {
    float u[128][2];
    for (int s = from; s < to; s++) {
        for (int p = 0; p < 64; p++) {
            int line = s < 4 ? s : (1 << (s - 3)) + 2 + p / 8 % (1 << (s - 3)), low = p % (1 << s), at = 2 * (p - low) + low;
            float re = w[32 * line + 2 * (p % 8)], im = w[32 * line + 2 * (p % 8) + 1];
            float a = re * v[p + 64][0] - im * v[p + 64][1], b = re * v[p + 64][1] + im * v[p + 64][0];
            u[at][0] = v[p][0] + a, u[at][1] = v[p][1] + b;
            u[at + (1 << s)][0] = v[p][0] - a, u[at + (1 << s)][1] = v[p][1] - b;
        }
        memcpy(v, u, sizeof u);
    }
}

static void later(uint32_t *y, const uint32_t *x, const uint32_t *w, uint32_t n, int from, int to) {
    float v[128][2], t[32 * 18];
    memcpy(t, w, 128 * (from == 3 ? 6 : 18));
    for (; n; n--, x += 256, y += 256) {
        memcpy(v, x, sizeof v);
        stages(v, t, from, to);
        memcpy(y, v, sizeof v);
    }
}

void own_fft128_1(uint32_t *y, const uint32_t *x, const uint32_t *w, uint32_t n) {
    float v[128][2], t[32 * 3];
    memcpy(t, w, sizeof t);
    for (; n; n--, x += 128, y += 256) {
        for (int p = 0; p < 128; p++) v[p][0] = half(x[p] & 0xffff), v[p][1] = half(x[p] >> 16);
        stages(v, t, 0, 3);
        memcpy(y, v, sizeof v);
    }
}

void own_fft128_2(uint32_t *y, const uint32_t *x, const uint32_t *w, uint32_t n) { later(y, x, w, n, 3, 5); }
void own_fft128_3(uint32_t *y, const uint32_t *x, const uint32_t *w, uint32_t n) { later(y, x, w, n, 5, 7); }
