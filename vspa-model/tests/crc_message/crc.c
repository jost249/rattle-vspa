/* The same algorithm as rattle/crc_message, in C. */
#include <stdint.h>

static inline uint32_t step(uint32_t reg) { return (reg & 1) == 1 ? (reg >> 1) ^ 0xEDB88320u : reg >> 1; }

uint32_t c_crc32(const uint32_t *restrict message, uint32_t n) {
  uint32_t crc = 0xFFFFFFFFu, i, bit;
  for (i = 0; i < n; i++) {
    uint32_t reg = crc ^ message[i];
    for (bit = 0; bit < 32; bit++) reg = step(reg);
    crc = reg;
  }
  return crc ^ 0xFFFFFFFFu;
}
