/* KERNEL, for transforms of N points, up to ROUNDS of them, with TABLE lines of factors, on the lines that run.py writes, called each time `g_go` changes. */
typedef unsigned int u32;
u32 g_x[2 * N * ROUNDS] __attribute__((aligned(128))) = {1u};
u32 g_w[32 * TABLE] __attribute__((aligned(128))) = {1u};
u32 g_y[2 * N * ROUNDS + 64] __attribute__((aligned(128))) = {1u};
volatile u32 g_n = 1u, g_go = 0u, g_done = 0u;
extern void KERNEL(u32 *y, const u32 *x, const u32 *w, u32 n);
void main(void) {
  u32 seen = 0u;
  for (;;) {
    while (g_go == seen) {}
    seen = g_go;
    KERNEL(&g_y[32], g_x, g_w, g_n);
    g_done = seen;
  }
}
