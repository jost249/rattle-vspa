"""run.py ELF VSPA_RUN KERNEL.sx SEED good|bad L: the kernel on the simulator, called from C, and on the Lean machine, against the formula of the contract, bit for bit.
Counted are the words of the result, and calls that leave the lines beside it as they were. With `bad` the simulator has to find wrong words. The formula is also compared with numpy's FFT, and what comes back from the transform and the inverse one
with the samples (`there and back`)."""
import json, os, random, subprocess, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../tests/program"))
import simulator, arith as P
from table import table

L = int(sys.argv[6]); LINES = {16: 4, 32: 6, 64: 10}[L]   # points, and lines of the table that the kernel reads

rnd = random.Random(int(sys.argv[4]))
EDGE, SIGN = [0x8000, 0x7fff, 0x8001, 0, 1, 0xffff, 0x4000, 0xc000], np.uint32(0x80000000)

TABLES = [np.array(table(inv), dtype=np.uint32) for inv in (False, True)]

def sadd(a, b):
    """P.sadd, also where the exponents are so far apart that binary64 rounds the sum: then a step back towards zero."""
    r = P.sadd(a, b); x, y = (np.asarray(v, dtype=np.uint32).view(np.float32).astype(np.float64) for v in (a, b))
    t = x + y; z = t - x; e = (x - (t - z)) + (y - z)
    return np.where((e * t < 0) & (r.view(np.float32) == t), r - np.uint32(1), r).astype(np.uint32)

def ref(x, w):
    """`Fft.wordOut` of FftKernel.lean: x are the L words of a transform."""
    x = np.array(x, dtype=np.uint32); w = w.reshape(10, 32)
    s = lambda v: P.ld_hfx((v & 0xffff).astype(np.uint16)).astype(np.uint32)
    cmad = lambda a, b, c, d, acc: sadd(acc, sadd(P.smul(a, b), P.smul(c, d)))
    re, im = s(x), s(x >> 16); k = np.arange(L)
    for t in range(L.bit_length() - 1):
        l = 2 ** t; p = l * (k // l // 2) + k % l; up = k // l % 2 == 0
        f = w[np.where(t < 4, t, np.where(t == 4, 4 + p // 8 % 2, 6 + p // 8))]; m = p % 8; at = lambda j: f[k, j]
        ur, ui, vr, vi = re[p], im[p], re[p + L // 2], im[p + L // 2]; pos, neg = np.where(up, np.uint32(0), SIGN), np.where(up, SIGN, np.uint32(0))
        re, im = cmad(vr ^ pos, at(2 * m), vi ^ neg, at(2 * m + 1), ur), cmad(vi ^ pos, at(16 + 2 * m), vr ^ pos, at(17 + 2 * m), ui)
    return np.stack([re, im], -1).reshape(-1)

m = simulator.Model(); entry, sym = m.load_elf(sys.argv[1])
read = lambda s, n=1: [int(w) for w in m.read_words(sym[s], n)]
m.boot(entry); m.run(3000)
tot = {k: [0, 0] for k in ("sim", "lean")}; frame = {"sim": 0, "lean": 0}; cyc = {}; bundles = {}; case = 0; notes = set(); worst = {}
lean = subprocess.Popen([sys.argv[2]], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
half = lambda edge: rnd.choice(EDGE) if rnd.random() < edge else rnd.getrandbits(16)
def fixed(v):
    """Real numbers as half_fixed, sign and magnitude, the largest at most 0x7fff."""
    q = np.minimum(np.round(np.abs(v) * 32768), 0x7fff).astype(np.uint32); return np.where(v < 0, q | 0x8000, q).astype(np.uint32)
def cplx(z): z = np.asarray(z, dtype=complex); return [int(w) for w in fixed(z.real) | fixed(z.imag) << 16]
def tone(b, amp=1): return cplx(amp * np.exp(2j * np.pi * b * np.arange(L) / L))
def impulse(p, z): x = np.zeros(L, dtype=complex); x[p] = z; return cplx(x)
noise = lambda edge, n: [half(edge) | half(edge) << 16 for _ in range(64 * n)]
def fill(*parts): """64 n words from transforms, the first again at the end as often as needed"""; w = sum(parts, []); return w + parts[0] * (-len(w) % 64 // L)
# name, input of 64 n words, inverse
cases = [(name, noise(e, n), n % 2 == 0) for _ in range(2) for name, e in (("random, some at the border", .3), ("only border values", 1), ("random", 0)) for n in range(1, 5)]
for inv in (False, True):
    for name, z in (("full scale, all equal", 1 + 1j), ("full scale, all equal", -1 - 1j), ("full scale, all equal", 1), ("smallest step, all equal", 2 ** -15)): cases.append((name, fill(cplx([z] * L)), inv))
    cases.append(("full scale, signs in turn", fill(cplx([(1 + 1j) * (-1) ** j for j in range(L)]), cplx([(1 + 1j) * (-1) ** (2 * j // L) for j in range(L)])), inv))
    cases.append(("one impulse", fill(impulse(0, 1), impulse(1, 1j), impulse(L - 1, -1 - 1j)), inv))
    cases.append(("one impulse", fill(impulse(L // 2, 1), impulse(L // 4 + 1, 1 - 1j)), inv))
    cases.append(("one tone, full scale", fill(tone(1), tone(5), tone(L // 4)), inv)); cases.append(("one tone, full scale", fill(tone(L // 2 - 1), tone(L // 2), tone(L - 1)), inv))
    cases.append(("one tone, small", fill(tone(7, 2 ** -12), tone(L // 2 + 3, 2 ** -12)), inv)); cases.append(("all zero", [0] * 64, inv)); cases.append(("all -0", [0x80008000] * 64, inv))
number = lambda h: np.where(h >> 15, -1., 1.) * (h & 0x7fff) / 32768                       # half_fixed
value = lambda w: (lambda z: z[0::2] + 1j * z[1::2])(np.array(w, dtype=np.uint32).view(np.float32).astype(float))
rand = lambda n: list(cplx([complex(rnd.uniform(-.7, .7), rnd.uniform(-.7, .7)) for _ in range(64 * n)]))
# "there" is a call whose result, divided by L and rounded to half_fixed, is the input of the next one, "back", with the other table: that must give the samples
for n in (1, 2): cases += [("there", rand(n), n == 2), ("back", None, n != 2)]
back = {"sim": 0., "lean": 0.}
for name, x, inv in cases:
    if name == "back": first = x0; x = cplx(value(want) / L)
    x0 = x; case += 1; n = len(x) // 64; W = TABLES[inv].copy(); W[32 * LINES:] = [rnd.getrandbits(32) for _ in range(320 - 32 * LINES)]; c = [rnd.getrandbits(32) for _ in range(576)]
    for s, v in (("_g_x", x), ("_g_w", [int(v) for v in W]), ("_g_y", c), ("_g_n", [n]), ("_g_go", [case])): m.write_words(sym[s], v)
    t0 = m.cycles()
    while read("_g_done") != [case]:
        if m.run(1) or m.cycles() - t0 > 20000: sys.exit(f"no answer {m.terminal[-1:]}")
    cyc.setdefault(n, set()).add(m.cycles() - t0)
    out = {"sim": read("_g_y", 576)}
    j = {"file": sys.argv[3], "entry": f"_own_fft{L}", "regs": {"a0": "1040", "a1": "2000", "a2": "3000", "g0": f"{n:x}"},
         "mem": [{"addr": a, "words": [f"{int(w):x}" for w in v]} for a, v in (("1000", c), ("2000", x), ("3000", W))], "out": [{"addr": "1000", "n": 576}]}
    lean.stdin.write(json.dumps(j) + "\n"); lean.stdin.flush(); o = json.loads(lean.stdout.readline())
    if "error" in o: sys.exit(o["error"])
    notes |= set(o["notes"]); bundles[n] = o["bundles"]; out["lean"] = [int(w, 16) for w in o["out"][0]["words"]]
    want = np.concatenate([ref(x[i:i + L], W) for i in range(0, 64 * n, L)])
    for i in range(0, 64 * n, L):
        v = np.array(x[i:i + L], dtype=np.uint32); z = value(want[2 * i:2 * i + 2 * L]); t = number(v & 0xffff) + 1j * number(v >> 16); f = np.fft.ifft(t) * L if inv else np.fft.fft(t)
        e = worst.setdefault("random" if name in ("there", "back") else name, [0, 0]); e[0] = max(e[0], np.abs(z - f).max()); e[1] = max(e[1], np.abs(f).max())
    if name == "back":
        v = np.array(first, dtype=np.uint32)
        for who, w in out.items(): back[who] = max(back[who], np.abs(value(w[32:32 + 128 * n]) - number(v & 0xffff) - 1j * number(v >> 16)).max())
    for who, w in out.items():
        tot[who][0] += sum(p == int(q) for p, q in zip(w[32:32 + 128 * n], want)); tot[who][1] += 128 * n
        frame[who] += w[:32] == c[:32] and w[32 + 128 * n:] == c[32 + 128 * n:]
for who in tot: print(f"{who}: {tot[who][0]} of {tot[who][1]} words as in the contract, the lines beside them unchanged in {frame[who]} of {case} calls")
good = lambda who: tot[who][0] == tot[who][1] and frame[who] == case
if sys.argv[5] == "bad": sys.exit(0 if not good("sim") else "the simulator finds nothing wrong with the changed text")
print("bundles", bundles, "cycles with the call and polling", {n: min(c) for n, c in cyc.items()}, *sorted(notes))
limit = np.log2(L) * L * 85 / 24 * 2 ** -23   # `Fft.error` of FftError.lean
print(f"measured against numpy's FFT, largest error (proved: at most {limit:.3g}) and largest value:"); [print(f"  {k}: {e:.2g} of {t:.3g}") for k, (e, t) in worst.items()]
print(f"there and back, divided by {L} in between: at most {back['sim']:.2g} from the samples ({L * 2 ** -16 * 2 ** .5:.2g} is what the rounding to half_fixed in between can do)")
sys.exit(0 if good("sim") and good("lean") and max(e for e, _ in worst.values()) <= limit and back["sim"] < L * 2 ** -16 * 2 ** .5 + 2 ** -14 else "WRONG")
