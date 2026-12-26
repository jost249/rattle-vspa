/* C calls the Rattle function `twice`, which calls a proved kernel (tests/direct/Makefile), each time `g_go` changes. run.py writes the line and
   `g_go`, and reads the result. */
typedef unsigned int u32;
volatile u32 g_panicked;
void rattle_panic(void) { g_panicked = 1u; }
u32 g_line[32] __attribute__((aligned(128))) = {1u};
volatile u32 g_go = 0u, g_done = 0u, g_result = 0u;
extern u32 twice(const u32 *);
void main(void) {
  u32 seen = 0u;
  for (;;) {
    while (g_go == seen) {}
    seen = g_go;
    g_result = twice(g_line);
    g_done = seen;
  }
}
