/* The passes of a transform of N points one behind the other, called each time `g_go` changes: from g_x to g_a, to g_b, to g_a and, with 256 points, to g_b. The result has a line on each side. */
typedef unsigned int u32;
u32 g_x[N] __attribute__((aligned(128))) = {1u};
u32 g_w[32 * TABLE] __attribute__((aligned(128))) = {1u};
u32 g_a[2 * N + 64] __attribute__((aligned(128))) = {1u};
u32 g_b[2 * N + 64] __attribute__((aligned(128))) = {1u};
volatile u32 g_go = 0u, g_done = 0u;
#define PASS(name) extern void name(u32 *y, const u32 *x, const u32 *w, u32 n)
#if N == 128
PASS(own_fft128_1); PASS(own_fft128_2); PASS(own_fft128_3);
#else
PASS(own_fft256_1); PASS(own_fft256_2); PASS(own_fft256_3); PASS(own_fft256_4);
#endif
void main(void) {
  u32 seen = 0u; u32 *a = &g_a[32], *b = &g_b[32];
  for (;;) {
    while (g_go == seen) {}
    seen = g_go;
#if N == 128
    own_fft128_1(a, g_x, g_w, 1u); own_fft128_2(b, a, g_w, 1u); own_fft128_3(a, b, g_w, 1u);
#else
    own_fft256_1(a, g_x, g_w, 1u); own_fft256_2(b, a, g_w, 1u); own_fft256_3(a, b, g_w, 1u); own_fft256_4(b, a, g_w, 1u);
#endif
    g_done = seen;
  }
}
