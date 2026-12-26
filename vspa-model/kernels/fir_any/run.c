/* The kernel on the lines that run.py writes, called each time `g_go` changes. */
typedef unsigned int u32;
u32 g_x[320] __attribute__((aligned(128))) = {1u};
u32 g_h[32] __attribute__((aligned(128))) = {1u};
u32 g_y[320] __attribute__((aligned(128))) = {1u};
volatile u32 g_n = 1u, g_t = 13u, g_go = 0u, g_done = 0u;
extern void own_fir_any(u32 *y, const u32 *x, const u32 *h, u32 n, u32 t);
void main(void) {
  u32 seen = 0u;
  for (;;) {
    while (g_go == seen) {}
    seen = g_go;
    own_fir_any(&g_y[32], g_x, g_h, g_n, g_t);
    g_done = seen;
  }
}
