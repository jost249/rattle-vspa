/* C calls the leaf through keep.sx each time `g_go` changes (tests/leaf/Makefile). run.py writes the inputs and reads the rest. */
typedef unsigned int u32;
volatile u32 g_panicked;
void rattle_panic(void) { g_panicked = 1u; }
u32 g_x[64] __attribute__((aligned(128))) = {1u};
u32 g_y[64] __attribute__((aligned(128))) = {1u};
u32 g_give[12] = {1u}, g_got[14] = {1u};
volatile u32 g_go = 0u, g_done = 0u, g_result = 0u, g_n = 0u, g_nx = 0u, g_ny = 0u;
extern u32 keep(u32 *, u32, u32 *, u32, u32);
void main(void) {
  u32 seen = 0u;
  for (;;) {
    while (g_go == seen) {}
    seen = g_go;
    g_result = keep(g_y, g_ny, g_x, g_nx, g_n);
    g_done = seen;
  }
}
