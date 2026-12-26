"""chain.py ELF SEED: the chains of chain.c on the simulator against the interleaver of IEEE 802.11 for 20 MHz. That the orders of the kernels give that of the standard is a theorem, ../Interleaver.lean; this is the run of the texts,
one behind the other as a program calls them."""
import os, random, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../tests/program"))
import simulator

def arrives(bpsc, k):
    """Coded bit k of a symbol is bit j % bpsc of carrier j / bpsc."""
    cbps = 48 * bpsc; s = max(bpsc // 2, 1); i = cbps // 16 * (k % 16) + k // 16
    return s * (i // s) + (i + cbps - 16 * i // cbps) % s

LEVEL = 320                                                                 # words, as in chain.c
def layout(bpsc, s, j):
    """The half-word of g_x for soft bit j of symbol s: the level, then the carrier with its real and its imaginary part."""
    c, p = divmod(j, bpsc); q, b = divmod(p, bpsc // 2)
    return {2: 96 * s, 4: 192 * s + 96 * b, 6: 2 * LEVEL * b + 96 * s}[bpsc] + 2 * c + q

rnd = random.Random(int(sys.argv[2])); m = simulator.Model(); entry, sym = m.load_elf(sys.argv[1])
read = lambda s, n=1: [int(w) for w in m.read_words(sym[s], n)]
m.boot(entry); m.run(3000)
EDGE = [0x8000, 0x7fff, 0x8001, 0, 1, 0xffff]; case = 0; wrong = 0
for bpsc in (2, 4, 6):
    good = total = 0; cyc = {}
    for edge in (0, .3, 1, None):
        for n in (2, 4):
            case += 1
            half = lambda i: 1 + i if edge is None else rnd.choice(EDGE) if rnd.random() < edge else rnd.getrandbits(16)
            x = [half(i) for i in range(6 * LEVEL)]
            for s, v in (("_g_x", [a | b << 16 for a, b in zip(x[0::2], x[1::2])]), ("_g_bits", [bpsc]), ("_g_n", [n]), ("_g_go", [case])): m.write_words(sym[s], v)
            t0 = m.cycles()
            while read("_g_done") != [case]:
                if m.run(1) or m.cycles() - t0 > 100000: sys.exit(f"no answer {m.terminal[-1:]}")
            cyc[n] = m.cycles() - t0
            y = [h for w in read("_g_x" if bpsc == 2 else "_g_t", 24 * bpsc * n) for h in (w & 0xffff, w >> 16)]
            want = [x[layout(bpsc, s, arrives(bpsc, k))] for s in range(n) for k in range(48 * bpsc)]
            good += sum(a == (0 if b == 0x8000 else b) for a, b in zip(y, want)); total += len(want)
    wrong += good != total
    print(f"{ {2: 'QPSK', 4: '16-QAM', 6: '64-QAM'}[bpsc]}: {good} of {total} soft bits in their places, cycles with the calls and polling for 2 and 4 symbols {cyc}")
sys.exit("WRONG" if wrong else 0)
