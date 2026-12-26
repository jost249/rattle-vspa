/* own_cmul_conj_sf on the lines that run.py writes, called each time `g_go` changes. */
typedef unsigned int u32;
u32 g_h[640] __attribute__((aligned(128))) = {1u};
u32 g_f[640] __attribute__((aligned(128))) = {1u};
u32 g_y[384] __attribute__((aligned(128))) = {1u};
volatile u32 g_n = 1u, g_go = 0u, g_done = 0u;
extern void own_cmul_conj_sf(u32 *y, const u32 *h, const u32 *f, u32 n);
void main(void) {
  u32 seen = 0u;
  for (;;) {
    while (g_go == seen) {}
    seen = g_go;
    own_cmul_conj_sf(&g_y[32], g_h, g_f, g_n);
    g_done = seen;
  }
}
