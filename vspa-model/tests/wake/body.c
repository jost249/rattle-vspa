/* The program behind the wake-up stub: takes the message, uses some stack, answers. */
typedef unsigned int u32;
volatile u32 g_b[16];   /* 0 request, 1 x, 4 result, 5 status, 6 answer, 8 wakes, 9 runs, 10 sp at the entry */
static u32 deep(u32 x, u32 n) { volatile u32 a[16]; u32 i, s = 0; for (i = 0; i < 16; i++) a[i] = x + i; if (n) s = deep(x + 1, n - 1); for (i = 0; i < 16; i++) s += a[i]; return s; }
void body(void)
{
    u32 r = g_b[0];
    g_b[8]++;
    if (r == g_b[6]) return;
    g_b[4] = deep(g_b[1], 5); g_b[5] = 1; g_b[9]++; g_b[6] = r;
}
