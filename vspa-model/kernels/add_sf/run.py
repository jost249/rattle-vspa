"""run.py ELF VSPA_RUN KERNEL.sx SEED good|bad: the kernel on the simulator, called from C, and on the Lean machine, against the formula of the contract.
Counted are the words of c that are a + b, and calls that leave all other words as they were. With `bad` the simulator has to find wrong words."""
import json, os, random, subprocess, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../tests/program"))
import simulator, arith as X

rnd = random.Random(int(sys.argv[4]))
# zeros, numbers below the normal ones, which count as 0, the largest exponents, and pairs of like size, whose sums cancel
EDGE = [0, 0x80000000, 0x3f800000, 0xbf800000, 0x3f7fffff, 0xbf7fffff, 0x00800000, 0x80800001, 0x007fffff, 0x80000001, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xffffffff]
def word():
    x = rnd.random()
    if x < mix: return rnd.choice(END)
    return rnd.getrandbits(32) if x > .9 else rnd.getrandbits(1) << 31 | rnd.randint(120, 130) << 23 | rnd.getrandbits(23)
def ref(a, b): return X.smad(a, [X.ONE] * len(a), b).tolist()

m = simulator.Model(); entry, sym = m.load_elf(sys.argv[1])
read = lambda s, n=1: [int(w) for w in m.read_words(sym[s], n)]
m.boot(entry); m.run(3000)
tot = {k: [0, 0] for k in ("sim", "lean")}; frame = {"sim": 0, "lean": 0}; cyc = {}; case = 0; notes = set(); bundles = {}
lean = subprocess.Popen([sys.argv[2]], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
for r in range(12):
    END, mix = EDGE, 1 if r % 3 == 2 else .2
    for n in range(1, 8):
        case += 1
        a, b, c = ([word() for _ in range(384)] for _ in range(3))
        for s, v in (("_g_a", a), ("_g_b", b), ("_g_c", c), ("_g_n", [n]), ("_g_go", [case])): m.write_words(sym[s], v)
        t0 = m.cycles()
        while read("_g_done") != [case]:
            if m.run(1) or m.cycles() - t0 > 20000: sys.exit(f"no answer {m.terminal[-1:]}")
        cyc.setdefault(n, set()).add(m.cycles() - t0)
        out = {"sim": read("_g_c", 384)}
        j = {"file": sys.argv[3], "entry": "_own_add_sf", "regs": {"a0": "1040", "a1": "2000", "a2": "3000", "g0": f"{n:x}"},
             "mem": [{"addr": x, "words": [f"{w:x}" for w in v]} for x, v in (("1000", c), ("2000", a), ("3000", b))], "out": [{"addr": "1000", "n": 384}]}
        lean.stdin.write(json.dumps(j) + "\n"); lean.stdin.flush(); o = json.loads(lean.stdout.readline())
        if "error" in o: sys.exit(o["error"])
        notes |= set(o["notes"]); bundles[n] = o["bundles"]; out["lean"] = [int(w, 16) for w in o["out"][0]["words"]]
        k = 32 * n
        for who, w in out.items():
            tot[who][0] += sum(p == q for p, q in zip(w[32:32 + k], ref(a[:k], b[:k]))); tot[who][1] += k
            frame[who] += w[:32] == c[:32] and w[32 + k:] == c[32 + k:]
for who in tot: print(f"{who}: {tot[who][0]} of {tot[who][1]} words are a + b, the rest of c unchanged in {frame[who]} of {case} calls")
good = lambda who: tot[who][0] == tot[who][1] and frame[who] == case
if sys.argv[5] == "bad": sys.exit(0 if not good("sim") else "the simulator finds nothing wrong with the changed text")
print("bundles", bundles, "cycles with the call and polling", {n: min(c) for n, c in cyc.items()}, *sorted(notes))
sys.exit(0 if good("sim") and good("lean") else "WRONG")
