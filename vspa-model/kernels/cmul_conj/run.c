/* own_cmul_conj on the lines that run.py writes, called each time `g_go` changes. */
typedef unsigned int u32;
u32 g_a[384] __attribute__((aligned(128))) = {1u};
u32 g_b[384] __attribute__((aligned(128))) = {1u};
u32 g_c[384] __attribute__((aligned(128))) = {1u};
volatile u32 g_n = 1u, g_go = 0u, g_done = 0u;
extern void own_cmul_conj(u32 *c, const u32 *a, const u32 *b, u32 n);
void main(void) {
  u32 seen = 0u;
  for (;;) {
    while (g_go == seen) {}
    seen = g_go;
    own_cmul_conj(&g_c[32], g_a, g_b, g_n);
    g_done = seen;
  }
}
