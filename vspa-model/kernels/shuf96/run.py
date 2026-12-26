"""run.py ELF VSPA_RUN KERNEL.sx SEED good|bad NAME: a kernel that puts half-words into another order on the simulator, called from C, and on the Lean machine, against the order that the contract says.
Counted are the half-words of the result, and calls that leave the lines beside it as they were. With `bad` the simulator has to find wrong ones."""
import json, os, random, subprocess, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../tests/program"))
import simulator

def shuffle(n):
    """The places of each `n` half-words by turns from their first and their second half."""
    return lambda h: h // n * n + (h % n % 2) * (n // 2) + h % n // 2
def last16(h):
    """The last shuffle of 192, and in what goes to the odd places 8 change places with the next 8."""
    return h // 2 if h % 2 == 0 else 96 + (h // 2 ^ 8)
def rows(h):
    """Row r of 16 is row r / 3 of line r % 3, one round further on."""
    r, g = divmod(h, 16); return 192 + 64 * (r % 3) + 16 * (r // 3) + g
def levels(h):
    """Line p takes place g of its rows from input (p - g % 3) % 3."""
    p, i = divmod(h, 64); return 512 * ((p - i % 16 % 3) % 3) + i
# name: lines of the input and of the output in a round, and the half-word of a round's input that half-word h of its output is; with three inputs they are 512 half-words apart
KERNELS = {"shuf96": (3, 3, shuffle(96)), "shuf192": (3, 3, shuffle(192)), "shuf192t": (3, 3, last16), "rows3": (3, 3, rows), "mix3": (1, 3, levels)}

name = sys.argv[6]; IN, OUT, idx = KERNELS[name]; THREE = name == "mix3"
rnd = random.Random(int(sys.argv[4]))
m = simulator.Model(); entry, sym = m.load_elf(sys.argv[1])
read = lambda s, n=1: [int(w) for w in m.read_words(sym[s], n)]
m.boot(entry); m.run(3000)
EDGE = [0x8000, 0x7fff, 0x8001, 0, 1, 0xffff]
half = lambda edge: rnd.choice(EDGE) if rnd.random() < edge else rnd.getrandbits(16)
words = lambda hs: [a | b << 16 for a, b in zip(hs[0::2], hs[1::2])]
halves = lambda ws: [h for w in ws for h in (w & 0xffff, w >> 16)]
tot = {k: [0, 0] for k in ("sim", "lean")}; frame = {"sim": 0, "lean": 0}; cyc = {}; bundles = {}; case = 0; notes = set()
lean = subprocess.Popen([sys.argv[2]], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
SPACE = 1024
for edge in (0, 0, .3, 1, None):
    for n in (1, 2, 3, 5):
        case += 1
        # with None every half-word is another number, so that a wrong place cannot look right
        xh = [half(edge) if edge is not None else 1 + i for i in range(2 * SPACE)]
        x = words(xh); c = [rnd.getrandbits(32) for _ in range(SPACE)]
        for s, v in (("_g_x", x), ("_g_y", c), ("_g_n", [n]), ("_g_go", [case])): m.write_words(sym[s], v)
        t0 = m.cycles()
        while read("_g_done") != [case]:
            if m.run(1) or m.cycles() - t0 > 20000: sys.exit(f"no answer {m.terminal[-1:]}")
        cyc.setdefault(n, set()).add(m.cycles() - t0)
        out = {"sim": read("_g_y", SPACE)}
        j = {"file": sys.argv[3], "entry": f"_own_{name}", "regs": {"a0": "1040", "a1": "2000", **({"a2": "2200", "a3": "2400"} if THREE else {}), "g0": f"{n:x}"},
             "mem": [{"addr": a, "words": [f"{w:x}" for w in v]} for a, v in (("1000", c), ("2000", x))], "out": [{"addr": "1000", "n": SPACE}]}
        lean.stdin.write(json.dumps(j) + "\n"); lean.stdin.flush(); o = json.loads(lean.stdout.readline())
        if "error" in o: sys.exit(o["error"])
        notes |= set(o["notes"]); bundles[n] = o["bundles"]; out["lean"] = [int(w, 16) for w in o["out"][0]["words"]]
        want = [xh[64 * IN * k + idx(h)] for k in range(n) for h in range(64 * OUT)]; want = [0 if h == 0x8000 else h for h in want]
        end = 32 + 32 * OUT * n
        for who, w in out.items():
            tot[who][0] += sum(p == q for p, q in zip(halves(w[32:end]), want)); tot[who][1] += len(want)
            frame[who] += w[:32] == c[:32] and w[end:] == c[end:]
for who in tot: print(f"{who}: {tot[who][0]} of {tot[who][1]} half-words as in the contract, the lines beside them unchanged in {frame[who]} of {case} calls")
good = lambda who: tot[who][0] == tot[who][1] and frame[who] == case
if sys.argv[5] == "bad": sys.exit(0 if not good("sim") else "the simulator finds nothing wrong with the changed text")
print("bundles", bundles, "cycles with the call and polling", {n: min(c) for n, c in cyc.items()}, *sorted(notes))
sys.exit(0 if good("sim") and good("lean") else "WRONG")
