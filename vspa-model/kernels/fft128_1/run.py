"""run.py ELF VSPA_RUN KERNEL.sx SEED good|bad N P: pass P of a transform of N points on the simulator, called from C, and on the Lean machine, against the formula of the contract, bit for bit.
P = 0: all passes in one program (chain.c), one behind the other in memory, on the simulator only, there and back.
The input of a later pass is what the formula gives for the passes before it, or random numbers. What the last pass gives is compared with numpy's FFT.
Counted are the words of the result, and calls that leave the lines beside it as they were. With `bad` the simulator has to find wrong words."""
import json, os, random, subprocess, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../tests/program"))
import simulator, arith as P
from table import table

N, PASS = int(sys.argv[6]), int(sys.argv[7]); M = N.bit_length() - 1
FROM = {128: (0, 3, 5, 7), 256: (0, 2, 4, 6, 8)}[N]                 # the stage that each pass starts at
LINES = lambda s: s if s <= 4 else 2 ** (s - 3) + 2                 # lines of the table for the first s stages
s0, s1 = (FROM[PASS - 1], FROM[PASS]) if PASS else (0, M); ROUNDS = 1 if s1 == 8 else 2   # two rounds of the last pass of 256 points and its table do not fit into the memory of the simulator's linker file
Y, W = 2 * N * ROUNDS + 64, 32 * LINES(s1)
rnd = random.Random(int(sys.argv[4]))
EDGE, SIGN = [0x8000, 0x7fff, 0x8001, 0, 1, 0xffff, 0x4000, 0xc000], np.uint32(0x80000000)
TABLES = [np.array(table(N, inv), dtype=np.uint32) for inv in (False, True)]

def sadd(a, b):
    """P.sadd, also where the exponents are so far apart that binary64 rounds the sum: then a step back towards zero."""
    r = P.sadd(a, b); x, y = (np.asarray(v, dtype=np.uint32).view(np.float32).astype(np.float64) for v in (a, b))
    t = x + y; z = t - x; e = (x - (t - z)) + (y - z)
    return np.where((e * t < 0) & (r.view(np.float32) == t), r - np.uint32(1), r).astype(np.uint32)

def stages(z, w, s0, s1):
    """`stages` of DftPass.lean: stages s0 to s1 - 1 on the 2 N words z of a transform."""
    w = w.reshape(-1, 32); re, im = z[0::2], z[1::2]; k = np.arange(N)
    cmad = lambda a, b, c, d, acc: sadd(acc, sadd(P.smul(a, b), P.smul(c, d)))
    for t in range(s0, s1):
        l = 2 ** t; p = l * (k // l // 2) + k % l; up = k // l % 2 == 0
        f = w[np.full(N, t) if t < 4 else 2 ** (t - 3) + 2 + p // 8 % 2 ** (t - 3)]; m = p % 8; at = lambda j: f[k, j]
        ur, ui, vr, vi = re[p], im[p], re[p + N // 2], im[p + N // 2]; pos, neg = np.where(up, np.uint32(0), SIGN), np.where(up, SIGN, np.uint32(0))
        re, im = cmad(vr ^ pos, at(2 * m), vi ^ neg, at(2 * m + 1), ur), cmad(vi ^ pos, at(16 + 2 * m), vr ^ pos, at(17 + 2 * m), ui)
    return np.stack([re, im], -1).reshape(-1)
def convert(x): x = np.array(x, dtype=np.uint32); s = lambda v: P.ld_hfx((v & 0xffff).astype(np.uint16)).astype(np.uint32); return np.stack([s(x), s(x >> 16)], -1).reshape(-1)

m = simulator.Model(); entry, sym = m.load_elf(sys.argv[1])
read = lambda s, n=1: [int(w) for w in m.read_words(sym[s], n)]
m.boot(entry); m.run(3000)
lean = PASS and subprocess.Popen([sys.argv[2]], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
half = lambda edge: rnd.choice(EDGE) if rnd.random() < edge else rnd.getrandbits(16)
def fixed(v): v = np.asarray(v, dtype=float); q = np.minimum(np.round(np.abs(v) * 32768), 0x7fff).astype(np.uint32); return np.where(v < 0, q | 0x8000, q).astype(np.uint32)
def cplx(z): z = np.asarray(z, dtype=complex); return [int(w) for w in fixed(z.real) | fixed(z.imag) << 16]
tone = lambda b, amp=1: cplx(amp * np.exp(2j * np.pi * b * np.arange(N) / N))
def impulse(p, z): x = np.zeros(N, dtype=complex); x[p] = z; return cplx(x)
noise = lambda edge: [half(edge) | half(edge) << 16 for _ in range(N)]
singles = [[noise(e)] for e in (0, 0, .3, 1)] + [[tone(b)] for b in (1, 5, N // 4, N // 2 - 1, N // 2, N - 1)] + [[impulse(0, 1)], [impulse(N // 2 + 1, 1 - 1j)], [cplx([1 + 1j] * N)], [cplx([(1 + 1j) * (-1) ** j for j in range(N)])], [[0] * N], [[0x80008000] * N]]
cases = [(xs, inv, False) for inv in (0, 1) for xs in singles + [[noise(0), noise(.3)], [tone(3), noise(1)]]]
if PASS > 1: cases += [([None] * n, inv, True) for inv in (0, 1) for n in (1, 2, 1, 2)]       # any numbers from 2^-60 to 2^60, and zeros
cases = [c for c in cases if len(c[0]) <= ROUNDS]
number = lambda h: np.where(h >> 15, -1., 1.) * (h & 0x7fff) / 32768
value = lambda w: (lambda z: z[0::2] + 1j * z[1::2])(np.array(w, dtype=np.uint32).view(np.float32).astype(float))
if not PASS:
    right = held = 0; worst = back = 0.; took = set(); out = "_g_a" if N == 128 else "_g_b"; todo = [(xs[0], inv) for inv in (0, 1) for xs in singles]
    small = [[cplx([complex(rnd.uniform(-.7, .7), rnd.uniform(-.7, .7)) for _ in range(N)]), inv] for inv in (0, 1, 0, 1)]
    todo += [t for x, inv in small for t in ((x, inv), (None, 1 - inv))]        # None: what came out, divided by N and rounded, through the other transform
    for case, (x, inv) in enumerate(todo, 1):
        first, x = (before, cplx(value(got) / N)) if x is None else (None, x); before = x
        c = [rnd.getrandbits(32) for _ in range(2 * N + 64)]; want = stages(convert(x), TABLES[inv], 0, M)
        for s, v in (("_g_x", x), ("_g_w", [int(v) for v in TABLES[inv]]), (out, c), ("_g_go", [case])): m.write_words(sym[s], v)
        t0 = m.cycles()
        while read("_g_done") != [case]:
            if m.run(1) or m.cycles() - t0 > 20000: sys.exit(f"no answer {m.terminal[-1:]}")
        took.add(m.cycles() - t0); got = read(out, 2 * N + 64); held += got[:32] == c[:32] and got[-32:] == c[-32:]; got = got[32:-32]
        right += sum(a == int(b) for a, b in zip(got, want)); v = np.array(x, dtype=np.uint32); t = number(v & 0xffff) + 1j * number(v >> 16)
        worst = max(worst, np.abs(value(got) - (np.fft.ifft(t) * N if inv else np.fft.fft(t))).max())
        if first is not None: v = np.array(first, dtype=np.uint32); back = max(back, np.abs(value(got) - number(v & 0xffff) - 1j * number(v >> 16)).max())
    total = 2 * N * len(todo); limit = M * N * 85 / 24 * 2 ** -23
    print(f"all passes, sim: {right} of {total} words as in the contract, the lines beside them unchanged in {held} of {len(todo)} calls, cycles with the calls and polling {min(took)}")
    print(f"against numpy's FFT: largest error {worst:.2g} (`Fft.error`: at most {limit:.3g}); there and back, divided by {N} in between: at most {back:.2g} from the samples ({N * 2 ** -16 * 2 ** .5:.2g} is what the rounding to half_fixed in between can do)")
    sys.exit(0 if right == total and held == len(todo) and worst <= limit and back < N * 2 ** -16 * 2 ** .5 + 2 ** -13 else "WRONG")
tot = {k: [0, 0] for k in ("sim", "lean")}; frame = {"sim": 0, "lean": 0}; cyc = {}; bundles = {}; notes = set(); worst = [0, 0]
for case, (xs, inv, raw) in enumerate(cases, 1):
    n = len(xs); w = TABLES[inv][:W]; c = [rnd.getrandbits(32) for _ in range(Y)]
    if raw: z = [np.array([rnd.getrandbits(1) << 31 | (rnd.randrange(67, 187) << 23 | rnd.getrandbits(23) if rnd.random() < .95 else 0) for _ in range(2 * N)], dtype=np.uint32) for _ in xs]
    else: z = [stages(convert(x), TABLES[inv], 0, s0) for x in xs]
    x = sum(xs, []) if PASS == 1 else [int(v) for v in np.concatenate(z)]; want = np.concatenate([stages(v, w, s0, s1) for v in z])
    for s, v in (("_g_x", x), ("_g_w", [int(v) for v in w]), ("_g_y", c), ("_g_n", [n]), ("_g_go", [case])): m.write_words(sym[s], v)
    t0 = m.cycles()
    while read("_g_done") != [case]:
        if m.run(1) or m.cycles() - t0 > 20000: sys.exit(f"no answer {m.terminal[-1:]}")
    cyc.setdefault(n, set()).add(m.cycles() - t0)
    out = {"sim": read("_g_y", Y)}
    j = {"file": sys.argv[3], "entry": f"_own_fft{N}_{PASS}", "regs": {"a0": "1040", "a1": "3000", "a2": "5000", "g0": f"{n:x}"},
         "mem": [{"addr": a, "words": [f"{int(v):x}" for v in l]} for a, l in (("1000", c), ("3000", x), ("5000", w))], "out": [{"addr": "1000", "n": Y}]}
    lean.stdin.write(json.dumps(j) + "\n"); lean.stdin.flush(); o = json.loads(lean.stdout.readline())
    if "error" in o: sys.exit(o["error"])
    notes |= set(o["notes"]); bundles[n] = o["bundles"]; out["lean"] = [int(v, 16) for v in o["out"][0]["words"]]
    if s1 == M and not raw:
        for i, q in enumerate(xs):
            v = np.array(q, dtype=np.uint32); t = number(v & 0xffff) + 1j * number(v >> 16); f = np.fft.ifft(t) * N if inv else np.fft.fft(t)
            worst[0] = max(worst[0], np.abs(value(want[2 * N * i:2 * N * (i + 1)]) - f).max()); worst[1] = max(worst[1], np.abs(f).max())
    k = 2 * N * n
    for who, v in out.items():
        tot[who][0] += sum(p == int(q) for p, q in zip(v[32:32 + k], want)); tot[who][1] += k
        frame[who] += v[:32] == c[:32] and v[32 + k:] == c[32 + k:]
for who in tot: print(f"{who}: {tot[who][0]} of {tot[who][1]} words as in the contract, the lines beside them unchanged in {frame[who]} of {len(cases)} calls")
good = lambda who: tot[who][0] == tot[who][1] and frame[who] == len(cases)
if sys.argv[5] == "bad": sys.exit(0 if not good("sim") else "the simulator finds nothing wrong with the changed text")
print("bundles", bundles, "cycles with the call and polling", {n: min(c) for n, c in cyc.items()}, *sorted(notes))
limit = M * N * 85 / 24 * 2 ** -23             # `Fft.error`
if s1 == M: print(f"after all passes, against numpy's FFT: largest error {worst[0]:.2g} (proved: at most {limit:.3g}), largest value {worst[1]:.3g}")
sys.exit(0 if good("sim") and good("lean") and worst[0] <= limit else "WRONG")
