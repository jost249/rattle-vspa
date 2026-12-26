"""run.py ELF VSPA_RUN KERNEL.sx SEED good|bad: the kernel on the simulator, called from C, and on the Lean machine, against the formula of the contract.
Counted are the words of y that are conj(h)*f, and calls that leave all other words as they were. With `bad` the simulator has to find wrong words."""
import json, os, random, subprocess, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../tests/program"))
import simulator, arith as P

rnd = random.Random(int(sys.argv[4]))
# zeros, the smallest and the largest results, powers of two, and numbers below the normal ones, which count as 0
EDGE = [0, 0x80000000, 0x3f800000, 0xbf800000, 0x3f7fffff, 0xbf7fffff, 0x38000000, 0xb8000000, 0x3f000000, 0x5d000000, 0xdd000000, 0x00800000, 0x007fffff, 0x80000001, 0x1f800000]
def single(edge, lo, hi): return rnd.choice(EDGE) if rnd.random() < edge else rnd.getrandbits(1) << 31 | rnd.randint(127 + lo, 127 + hi) << 23 | rnd.getrandbits(23)

def sadd(a, b):
    """P.sadd, also where the exponents are so far apart that binary64 rounds the sum: then a step back towards zero."""
    r = P.sadd(a, b); x, y = (np.asarray(v, dtype=np.uint32).view(np.float32).astype(np.float64) for v in (a, b))
    t = x + y; z = t - x; e = (x - (t - z)) + (y - z)
    return np.where((e * t < 0) & (r.view(np.float32) == t), r - np.uint32(1), r).astype(np.uint32)

def flush(x):
    """A number below the normal ones counts as 0 with its sign, as a factor and as a product."""
    x = np.asarray(x, dtype=np.uint32); return np.where(x & 0x7f800000 == 0, x & np.uint32(0x80000000), x).astype(np.uint32)

def ref(h, f):
    h, f = flush(h), flush(f); hr, hi, fr, fi = h[0::2], h[1::2], f[0::2], f[1::2]
    v = lambda a, b, c, d: P.st_hfx(sadd(np.zeros_like(a), flush(sadd(flush(P.smul(a, b)), flush(P.smul(c, d)))))).astype(np.uint32) & 0xffff
    return (v(hr, fr, hi, fi) | v(hi ^ np.uint32(0x80000000), fr, hr, fi) << np.uint32(16)).tolist()

m = simulator.Model(); entry, sym = m.load_elf(sys.argv[1])
read = lambda s, n=1: [int(w) for w in m.read_words(sym[s], n)]
m.boot(entry); m.run(3000)
tot = {k: [0, 0] for k in ("sim", "lean")}; frame = {"sim": 0, "lean": 0}; cyc = {}; case = 0; notes = set(); bundles = {}; cut = 0
lean = subprocess.Popen([sys.argv[2]], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
# h with the 1/64 in it and f as an FFT of 64 points gives it; results of about 1, some cut off at the largest value; only the numbers above; all exponents from 2^-20 to 2^20
KINDS = [(.02, (-8, -6), (-2, 6)), (.1, (-2, 0), (-2, 0)), (1, (0, 0), (0, 0)), (.1, (-20, 20), (-20, 20))]
for r in range(12):
    edge, eh, ef = KINDS[r % 4]
    for n in range(1, 8):
        case += 1
        h, f = [single(edge, *eh) for _ in range(640)], [single(edge, *ef) for _ in range(640)]; y = [rnd.getrandbits(32) for _ in range(384)]
        for s, v in (("_g_h", h), ("_g_f", f), ("_g_y", y), ("_g_n", [n]), ("_g_go", [case])): m.write_words(sym[s], v)
        t0 = m.cycles()
        while read("_g_done") != [case]:
            if m.run(1) or m.cycles() - t0 > 20000: sys.exit(f"no answer {m.terminal[-1:]}")
        cyc.setdefault(n, set()).add(m.cycles() - t0)
        out = {"sim": read("_g_y", 384)}
        j = {"file": sys.argv[3], "entry": "_own_cmul_conj_sf", "regs": {"a0": "1040", "a1": "2000", "a2": "3000", "g0": f"{n:x}"},
             "mem": [{"addr": x, "words": [f"{w:x}" for w in v]} for x, v in (("1000", y), ("2000", h), ("3000", f))], "out": [{"addr": "1000", "n": 384}]}
        lean.stdin.write(json.dumps(j) + "\n"); lean.stdin.flush(); o = json.loads(lean.stdout.readline())
        if "error" in o: sys.exit(o["error"])
        notes |= set(o["notes"]); bundles[n] = o["bundles"]; out["lean"] = [int(w, 16) for w in o["out"][0]["words"]]
        k = 32 * n; want = ref(h[:2 * k], f[:2 * k]); cut += sum((w & 0x7fff) == 0x7fff for w in want)
        for who, w in out.items():
            tot[who][0] += sum(p == q for p, q in zip(w[32:32 + k], want)); tot[who][1] += k
            frame[who] += w[:32] == y[:32] and w[32 + k:] == y[32 + k:]
for who in tot: print(f"{who}: {tot[who][0]} of {tot[who][1]} words are conj(h)*f, the rest of y unchanged in {frame[who]} of {case} calls")
good = lambda who: tot[who][0] == tot[who][1] and frame[who] == case
if sys.argv[5] == "bad": sys.exit(0 if not good("sim") else "the simulator finds nothing wrong with the changed text")
print("bundles", bundles, "cycles with the call and polling", {n: min(c) for n, c in cyc.items()}, f"{cut} real parts at the largest value", *sorted(notes))
sys.exit(0 if good("sim") and good("lean") else "WRONG")
