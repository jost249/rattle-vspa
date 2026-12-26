"""run.py ELF VSPA_RUN KERNEL.sx SEED good|bad: the kernel on the simulator, called from C, and on the Lean machine, against the formula of the contract.
Counted are the words of c that are conj(a[i]) * b[i + 16], and calls that leave all other words as they were. With `bad` the simulator has to find wrong words."""
import json, os, random, subprocess, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../tests/program"))
import simulator, arith as P

EDGE = [0x8000, 0x7fff, 0x8001, 0, 1, 0xffff, 0x4000, 0xc000]
rnd = random.Random(int(sys.argv[4]))
# every third round has values at the borders only, every sixth the two largest ones, so that results stop at the largest value
END, mix = EDGE, .3
half = lambda: rnd.choice(END) if rnd.random() < mix else rnd.getrandbits(16)
word = lambda: half() | half() << 16
def ref(a, b):
    a, b = np.array(a, dtype=np.uint32), np.array(b, dtype=np.uint32)
    s = lambda x: P.ld_hfx((x & 0xffff).astype(np.uint16)).astype(np.uint32)
    ar, ai, br, bi = s(a), s(a >> 16), s(b), s(b >> 16)
    f = lambda t: P.st_hfx(P.sadd(np.zeros_like(ar), P.sadd(P.smul(t[0], t[1]), P.smul(t[2], t[3])))).astype(np.uint32) & 0xffff
    return (f((ar, br, ai, bi)) | f((ai ^ np.uint32(0x80000000), br, ar, bi)) << np.uint32(16)).tolist()

m = simulator.Model(); entry, sym = m.load_elf(sys.argv[1])
read = lambda s, n=1: [int(w) for w in m.read_words(sym[s], n)]
m.boot(entry); m.run(3000)
tot = {k: [0, 0] for k in ("sim", "lean")}; frame = {"sim": 0, "lean": 0}; cyc = {}; case = 0; notes = set(); bundles = {}
lean = subprocess.Popen([sys.argv[2]], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
for r in range(12):
    END, mix = ([0x7fff, 0xffff], 1) if r % 6 == 5 else (EDGE, 1) if r % 3 == 2 else (EDGE, .3)
    for n in range(1, 8):
        case += 1
        a, b, c = ([word() for _ in range(384)] for _ in range(3))
        for s, v in (("_g_a", a), ("_g_b", b), ("_g_c", c), ("_g_n", [n]), ("_g_go", [case])): m.write_words(sym[s], v)
        t0 = m.cycles()
        while read("_g_done") != [case]:
            if m.run(1) or m.cycles() - t0 > 20000: sys.exit(f"no answer {m.terminal[-1:]}")
        cyc.setdefault(n, set()).add(m.cycles() - t0)
        out = {"sim": read("_g_c", 384)}
        j = {"file": sys.argv[3], "entry": "_own_lag16", "regs": {"a0": "1040", "a1": "2000", "a2": "3000", "g0": f"{n:x}"},
             "mem": [{"addr": x, "words": [f"{w:x}" for w in v]} for x, v in (("1000", c), ("2000", a), ("3000", b))], "out": [{"addr": "1000", "n": 384}]}
        lean.stdin.write(json.dumps(j) + "\n"); lean.stdin.flush(); o = json.loads(lean.stdout.readline())
        if "error" in o: sys.exit(o["error"])
        notes |= set(o["notes"]); bundles[n] = o["bundles"]; out["lean"] = [int(w, 16) for w in o["out"][0]["words"]]
        k = 32 * n
        for who, w in out.items():
            tot[who][0] += sum(p == q for p, q in zip(w[32:32 + k], ref(a[:k], b[16:16 + k]))); tot[who][1] += k
            frame[who] += w[:32] == c[:32] and w[32 + k:] == c[32 + k:]
for who in tot: print(f"{who}: {tot[who][0]} of {tot[who][1]} words are conj(a[i]) * b[i + 16], the rest of c unchanged in {frame[who]} of {case} calls")
good = lambda who: tot[who][0] == tot[who][1] and frame[who] == case
if sys.argv[5] == "bad": sys.exit(0 if not good("sim") else "the simulator finds nothing wrong with the changed text")
print("bundles", bundles, "cycles with the call and polling", {n: min(c) for n, c in cyc.items()}, *sorted(notes))
sys.exit(0 if good("sim") and good("lean") else "WRONG")
