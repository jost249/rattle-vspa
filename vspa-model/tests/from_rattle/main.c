/* The firmware around the example of docs/FROM_RATTLE.md: it calls the Rattle function `xor_key` on edge
 * values and on random input, and compares every result with the same function in plain C. sim.py reads
 * the counters. A case is wrong if the array, the result or a word beside the array is not as the C
 * function leaves it. */
#include <stdint.h>

uint32_t xor_key(uint32_t *line, uint32_t key); /* the code of step 3 */

#define N 16
#define RANDOM 400
#define MARK 0xA5A5A5A5u

volatile uint32_t t_done, t_cases, t_wrong, t_first, t_sum;

/* The theorem names this routine: `ELF=` compares it too. */
volatile uint32_t g_panicked;
void rattle_panic(void) { g_panicked = 1u; }

static uint32_t c_xor_key(uint32_t *line, uint32_t key) {
  uint32_t ones = 0;
  int i;
  for (i = 0; i < N; i++) {
    line[i] ^= key;
    ones += line[i] & 1;
  }
#ifdef WRONG /* a reference with an error in one case, to see that the comparison finds it */
  if (t_cases == WRONG) line[N - 1] ^= 0x80000000u;
#endif
  return ones;
}

static uint32_t got[N + 2], want[N + 2], seed = 1;

static uint32_t next(void) {
  seed ^= seed << 13;
  seed ^= seed >> 17;
  seed ^= seed << 5;
  return seed;
}

static void check(uint32_t key) {
  uint32_t r, w, bad;
  int i;
  got[0] = got[N + 1] = MARK;
  for (i = 0; i < N + 2; i++) want[i] = got[i];
  r = xor_key(got + 1, key);
  w = c_xor_key(want + 1, key);
  bad = r != w;
  for (i = 0; i < N + 2; i++) {
    bad |= got[i] != want[i];
    t_sum = (t_sum << 1 | t_sum >> 31) ^ got[i];
  }
  t_sum = (t_sum << 1 | t_sum >> 31) ^ r;
  if (bad && !t_wrong++) t_first = t_cases;
  t_cases++;
}

int main(void) {
  static const uint32_t edge[5] = {0, 1, 0x7FFFFFFFu, 0x80000000u, 0xFFFFFFFFu};
  int a, b, i;
  for (a = 0; a < 5; a++)
    for (b = 0; b < 5; b++) {
      for (i = 0; i < N; i++) got[i + 1] = edge[a];
      check(edge[b]);
    }
  for (a = 0; a < RANDOM; a++) {
    for (i = 0; i < N; i++) got[i + 1] = next();
    check(next());
  }
  t_done = 1;
  for (;;) ;
}
