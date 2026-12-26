/* C calls the two example kernels each time `g_go` changes (tests/own_kernel/Makefile, `run`): own_fill on the 8 words from g_buf[g_at] on, own_look with
   the index g_index. run.py writes the inputs and reads the results. */
typedef unsigned int u32;
u32 g_buf[32] __attribute__((aligned(128))) = {1u};
u32 g_index = 0u;
volatile u32 g_at = 0u, g_go = 0u, g_done = 0u, g_filled = 0u, g_looked = 0u;
extern u32 own_fill(u32 *);
extern u32 own_look(const u32 *);
void main(void) {
  u32 seen = 0u;
  for (;;) {
    while (g_go == seen) {}
    seen = g_go;
    g_filled = own_fill(&g_buf[g_at]);
    g_looked = own_look(&g_index);
    g_done = seen;
  }
}
