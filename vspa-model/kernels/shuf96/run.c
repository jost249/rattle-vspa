/* KERNEL, own_shuf96 if the Makefile does not say otherwise, on the lines that run.py writes, called each time `g_go` changes. */
#ifndef KERNEL
#define KERNEL own_shuf96
#endif
/* The words of g_x for each input, where a kernel has three */
#define PART 256
typedef unsigned int u32;
u32 g_x[1024] __attribute__((aligned(128))) = {1u};
u32 g_y[1024] __attribute__((aligned(128))) = {1u};
volatile u32 g_n = 1u, g_go = 0u, g_done = 0u;
#ifdef THREE
extern void KERNEL(u32 *y, const u32 *a, const u32 *b, const u32 *c, u32 n);
#define CALL KERNEL(&g_y[32], g_x, &g_x[PART], &g_x[2 * PART], g_n)
#else
extern void KERNEL(u32 *y, const u32 *x, u32 n);
#define CALL KERNEL(&g_y[32], g_x, g_n)
#endif
void main(void) {
  u32 seen = 0u;
  for (;;) {
    while (g_go == seen) {}
    seen = g_go;
    CALL;
    g_done = seen;
  }
}
