/* The three chains of README.md on the soft bits that chain.py writes, called each time `g_go` changes; `g_bits` is the number of bits of a carrier and `g_n` that of symbols, an even one. */
typedef unsigned int u32;
extern void own_shuf96(u32 *y, const u32 *x, u32 n), own_shuf192(u32 *y, const u32 *x, u32 n), own_shuf192t(u32 *y, const u32 *x, u32 n), own_rows3(u32 *y, const u32 *x, u32 n);
extern void own_mix3(u32 *y, const u32 *a, const u32 *b, const u32 *c, u32 n);
#define LEVEL 320
u32 g_x[3 * LEVEL] __attribute__((aligned(128))) = {1u};
u32 g_t[576] __attribute__((aligned(128))) = {1u};
u32 g_m[832] __attribute__((aligned(128))) = {1u};
volatile u32 g_bits = 2u, g_n = 2u, g_go = 0u, g_done = 0u;
#ifdef ONE_LESS
#define LAST(x, t, n) own_shuf96(t, x, n); { u32 i; for (i = 0; i < 48u * 2u * (n); i++) (x)[i] = (t)[i]; }
#else
#define LAST(x, t, n) own_shuf96(t, x, n); own_shuf96(x, t, n);
#endif
/* The result is in x again; those of the other two chains are in g_t. */
static void four(u32 *x, u32 n) { own_shuf96(g_t, x, n); own_shuf96(x, g_t, n); LAST(x, g_t, n) }
void main(void) {
  u32 seen = 0u;
  for (;;) {
    while (g_go == seen) {}
    seen = g_go;
    u32 n = g_n, two = n >> 1;
    if (g_bits == 2u) four(g_x, two);
    else if (g_bits == 4u) {
      own_shuf192(g_t, g_x, n); own_shuf192(g_x, g_t, n); own_shuf192(g_t, g_x, n); own_shuf192(g_x, g_t, n);
      own_shuf192t(g_t, g_x, n);
    } else {
      four(g_x, two); four(&g_x[LEVEL], two); four(&g_x[2 * LEVEL], two);
      own_mix3(&g_m[96], g_x, &g_x[LEVEL], &g_x[2 * LEVEL], 3u * two);
      own_rows3(g_t, g_m, 3u * two);
    }
    g_done = seen;
  }
}
