"""run.py ELF VSPA_RUN KERNEL.sx SEED good|bad: the kernel on the simulator, called from C, and on the Lean machine, against the formula of the contract.
Counted are the words of y that are the filter's, and calls that leave all other words as they were. With `bad` the simulator has to find wrong words."""
import json, os, random, subprocess, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../tests/program"))
import simulator, arith as P

EDGE = [0x8000, 0x7fff, 0x8001, 0, 1, 0xffff, 0x4000, 0xc000]
LO, HI = 13, 33
rnd = random.Random(int(sys.argv[4]))
# every third round has values at the borders only, every sixth the two largest ones, so that results stop at the largest value
END, mix = EDGE, .3
half = lambda: rnd.choice(END) if rnd.random() < mix else rnd.getrandbits(16)
word = lambda: half() | half() << 16
def ref(x, h, T):
    x, h = np.array(x, dtype=np.uint32), np.array(h, dtype=np.uint32)
    s = lambda v: P.ld_hfx((v & 0xffff).astype(np.uint16)).astype(np.uint32)
    taps = [s(h[k // 2:k // 2 + 1] >> np.uint32(16 * (k % 2))) for k in range(T)]
    n = len(x) - T + 1; out = 0
    for p in (0, 16):
        acc = np.zeros(n, dtype=np.uint32)
        for k in range(T): acc = P.smad(np.broadcast_to(taps[k], (n,)), s(x[k:k + n] >> np.uint32(p)), acc)
        out = out | (P.st_hfx(acc).astype(np.uint32) & 0xffff) << np.uint32(p)
    return out.tolist()

m = simulator.Model(); entry, sym = m.load_elf(sys.argv[1])
read = lambda s, n=1: [int(w) for w in m.read_words(sym[s], n)]
m.boot(entry); m.run(3000)
tot = {k: [0, 0] for k in ("sim", "lean")}; frame = {"sim": 0, "lean": 0}; cyc = {}; case = 0; notes = set(); bundles = {}
lean = subprocess.Popen([sys.argv[2]], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
for r in range(HI - LO + 1):
    T = LO + r
    END, mix = ([0x7fff, 0xffff], 1) if r % 6 == 5 else (EDGE, 1) if r % 3 == 2 else (EDGE, .3)
    for n in range(1, 4):
        case += 1
        x, h, y = ([word() for _ in range(k)] for k in (320, 32, 320))
        for s, v in (("_g_x", x), ("_g_h", h), ("_g_y", y), ("_g_n", [n]), ("_g_t", [T]), ("_g_go", [case])): m.write_words(sym[s], v)
        t0 = m.cycles()
        while read("_g_done") != [case]:
            if m.run(1) or m.cycles() - t0 > 20000: sys.exit(f"no answer {m.terminal[-1:]}")
        cyc.setdefault((T, n), set()).add(m.cycles() - t0)
        out = {"sim": read("_g_y", 320)}
        j = {"file": sys.argv[3], "entry": "_own_fir_any", "regs": {"a0": "1040", "a1": "2000", "a2": "3000", "g0": f"{n:x}", "g1": f"{T:x}"},
             "mem": [{"addr": x, "words": [f"{w:x}" for w in v]} for x, v in (("1000", y), ("2000", x), ("3000", h))], "out": [{"addr": "1000", "n": 320}]}
        lean.stdin.write(json.dumps(j) + "\n"); lean.stdin.flush(); o = json.loads(lean.stdout.readline())
        if "error" in o: sys.exit(o["error"])
        notes |= set(o["notes"]); bundles[T, n] = o["bundles"]; out["lean"] = [int(w, 16) for w in o["out"][0]["words"]]
        k = 64 * n
        for who, w in out.items():
            tot[who][0] += sum(p == q for p, q in zip(w[32:32 + k], ref(x[:k + T - 1], h, T))); tot[who][1] += k
            frame[who] += w[:32] == y[:32] and w[32 + k:] == y[32 + k:]
for who in tot: print(f"{who}: {tot[who][0]} of {tot[who][1]} words are the filter's, the rest of y unchanged in {frame[who]} of {case} calls")
good = lambda who: tot[who][0] == tot[who][1] and frame[who] == case
if sys.argv[5] == "bad": sys.exit(0 if not good("sim") else "the simulator finds nothing wrong with the changed text")
for t in (13, 16, 24, 33): print(t, "taps: bundles", [bundles[t, n] for n in (1, 2, 3)], "cycles with the call and polling", [min(cyc[t, n]) for n in (1, 2, 3)])
print(*sorted(notes))
if any(b != 2 * t * n + 18 for (t, n), b in bundles.items()): sys.exit("not 2tn + 18 bundles")
sys.exit(0 if good("sim") and good("lean") else "WRONG")
