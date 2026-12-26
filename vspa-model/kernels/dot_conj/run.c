/* own_dot_conj on the lines that run.py writes, called each time `g_go` changes. */
typedef unsigned int u32;
u32 g_a[512] __attribute__((aligned(128))) = {1u};
u32 g_b[512] __attribute__((aligned(128))) = {1u};
u32 g_c[96] __attribute__((aligned(128))) = {1u};
volatile u32 g_n = 1u, g_go = 0u, g_done = 0u;
extern void own_dot_conj(u32 *sum, const u32 *a, const u32 *b, u32 n);
void main(void) {
  u32 seen = 0u;
  for (;;) {
    while (g_go == seen) {}
    seen = g_go;
    own_dot_conj(&g_c[32], g_a, g_b, g_n);
    g_done = seen;
  }
}
