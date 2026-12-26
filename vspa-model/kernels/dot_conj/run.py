"""run.py ELF VSPA_RUN KERNEL.sx SEED good|bad: the kernel on the simulator, called from C, and on the Lean machine, against the formula of the contract.
Counted are the words of the 16 copies that are the sum, and calls that leave the lines beside them as they were. With `bad` the simulator has to find wrong words."""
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
SIGN, ONE = np.uint32(0x80000000), np.uint32(0x3f800000)
def ref(a, b):
    a, b = (np.array(x, dtype=np.uint32).reshape(-1, 16) for x in (a, b))
    s = lambda x: P.ld_hfx((x & 0xffff).astype(np.uint16)).astype(np.uint32)
    add = lambda acc, w, x, y, z: P.sadd(acc, P.sadd(P.smul(w, x), P.smul(y, z)))
    re = im = np.zeros(16, dtype=np.uint32)
    for x, y in zip(a, b):
        ar, ai, br, bi = s(x), s(x >> 16), s(y), s(y >> 16)
        re, im = add(re, ar, br, ai, bi), add(im, ai ^ SIGN, br, ar, bi)
    r = i = np.zeros(1, dtype=np.uint32); one = np.array([ONE]); zero = np.zeros(1, dtype=np.uint32)
    for k in range(16):
        x, y = re[k:k + 1], im[k:k + 1]
        r, i = add(r, x, one, y ^ SIGN, zero), add(i, y, one, x, zero)
    return [int(r[0]), int(i[0])] * 16

m = simulator.Model(); entry, sym = m.load_elf(sys.argv[1])
read = lambda s, n=1: [int(w) for w in m.read_words(sym[s], n)]
m.boot(entry); m.run(3000)
tot = {k: [0, 0] for k in ("sim", "lean")}; frame = {"sim": 0, "lean": 0}; cyc = {}; case = 0; notes = set(); bundles = {}
lean = subprocess.Popen([sys.argv[2]], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
for r in range(12):
    END, mix = ([0x7fff, 0xffff], 1) if r % 6 == 5 else (EDGE, 1) if r % 3 == 2 else (EDGE, .3)
    for n in range(1, 7):
        case += 1
        a, b, c = ([word() for _ in range(k)] for k in (512, 512, 96))
        for s, v in (("_g_a", a), ("_g_b", b), ("_g_c", c), ("_g_n", [n]), ("_g_go", [case])): m.write_words(sym[s], v)
        t0 = m.cycles()
        while read("_g_done") != [case]:
            if m.run(1) or m.cycles() - t0 > 20000: sys.exit(f"no answer {m.terminal[-1:]}")
        cyc.setdefault(n, set()).add(m.cycles() - t0)
        out = {"sim": read("_g_c", 96)}
        j = {"file": sys.argv[3], "entry": "_own_dot_conj", "regs": {"a0": "1040", "a1": "2000", "a2": "3000", "g0": f"{n:x}"},
             "mem": [{"addr": x, "words": [f"{w:x}" for w in v]} for x, v in (("1000", c), ("2000", a), ("3000", b))], "out": [{"addr": "1000", "n": 96}]}
        lean.stdin.write(json.dumps(j) + "\n"); lean.stdin.flush(); o = json.loads(lean.stdout.readline())
        if "error" in o: sys.exit(o["error"])
        notes |= set(o["notes"]); bundles[n] = o["bundles"]; out["lean"] = [int(w, 16) for w in o["out"][0]["words"]]
        want = ref(a[:64 * n], b[:64 * n])
        for who, w in out.items():
            tot[who][0] += sum(p == q for p, q in zip(w[32:64], want)); tot[who][1] += 32
            frame[who] += w[:32] == c[:32] and w[64:] == c[64:]
for who in tot: print(f"{who}: {tot[who][0]} of {tot[who][1]} words are the sum, the lines beside it unchanged in {frame[who]} of {case} calls")
good = lambda who: tot[who][0] == tot[who][1] and frame[who] == case
if sys.argv[5] == "bad": sys.exit(0 if not good("sim") else "the simulator finds nothing wrong with the changed text")
print("bundles", bundles, "cycles with the call and polling", {n: min(c) for n, c in cyc.items()}, *sorted(notes))
sys.exit(0 if good("sim") and good("lean") else "WRONG")
