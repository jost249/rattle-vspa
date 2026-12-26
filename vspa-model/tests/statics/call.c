// Calls one function of rattle/milestone_statics with the arguments that run.py writes (tests/statics/Makefile).
volatile unsigned g_a, g_b, g_go, g_done, g_result, g_panicked;
void rattle_panic(void) { g_panicked = 1u; }

unsigned ENTRY(unsigned a, unsigned b);

int main(void) {
  unsigned n = 0;
  for (;;) {
    while (g_go == n) ;
    n = g_go;
    g_result = ENTRY(g_a, g_b);
    g_done = n;
  }
}
