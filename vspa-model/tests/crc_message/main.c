/* The firmware around `crc32` of rattle/crc_message: every length from 0 to 64 of four random messages. sim.py makes the
 * same messages and compares with zlib. The image also has the cycles of Rattle's and of C's version (crc.c), for `make cycles`. */
#include <stdint.h>
#include <vspa/intrinsics.h>

uint32_t crc32(const uint32_t *message, uint32_t n);   /* the Rattle function */
uint32_t c_crc32(const uint32_t *message, uint32_t n); /* crc.c */

#define WORDS 64
#define MESSAGES 4

/* volatile: nothing here reads the results, only the simulator's host does. */
volatile uint32_t t_done, t_changed;
volatile uint32_t t_crc[MESSAGES * (WORDS + 1)], t_cycles[3][WORDS + 1];
/* The theorem names this routine: `ELF=` compares it too. */
volatile uint32_t g_panicked;
void rattle_panic(void) { g_panicked = 1u; }

uint32_t message[WORDS]; /* not static: `BUFFERS=` looks for it */
static uint32_t copy[WORDS], seed = 1;

static uint32_t next(void) {
  seed ^= seed << 13;
  seed ^= seed >> 17;
  seed ^= seed << 5;
  return seed;
}

/* The chip's cycle counter, high word first: that read latches the low one. */
static inline uint32_t now(void) {
  (void)__ip_read(0x98u >> 2, 0xFFFFFFFFu);
  return __ip_read(0x9Cu >> 2, 0xFFFFFFFFu);
}

int main(void) {
  uint32_t m, n, i, t0, t1, t2, t3, c;
  __ip_write(0x98u >> 2, 0xFFFFFFFFu, 0x80000000u);
  for (m = 0; m < MESSAGES; m++) {
    for (i = 0; i < WORDS; i++) copy[i] = message[i] = next();
    for (n = 0; n <= WORDS; n++) {
      t0 = now();
      t1 = now();
      t_crc[m * (WORDS + 1) + n] = crc32(message, n);
      t2 = now();
      c = c_crc32(message, n);
      t3 = now();
      t_cycles[0][n] = t1 - t0;
      t_cycles[1][n] = t2 - t1;
      t_cycles[2][n] = t3 - t2;
      t_changed |= c ^ t_crc[m * (WORDS + 1) + n];
    }
    for (i = 0; i < WORDS; i++) t_changed |= copy[i] ^ message[i];
  }
#ifdef WRONG /* one result with an error, to see that sim.py finds it */
  t_crc[WRONG] ^= 0x80000000u;
#endif
  t_done = 1;
  for (;;) ;
}
