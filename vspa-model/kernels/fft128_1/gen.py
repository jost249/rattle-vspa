"""gen.py N P > fftN_P.sx: the text of own_fftN_P, pass P of a transform of N = 128 or 256 points (README.md).
A round is one transform. It goes in groups of 64 samples: four lines into R0 to R3, two or three stages in the registers, four lines out. The factors are in R4 to R7.
Every group has the same times, K bundles after the group before; here each op gets its bundle, and the pointers are set where the steps of the ones before do not lead to the right place.
Nothing here has to be trusted: Lean checks the text."""
import random, sys
N, P = int(sys.argv[1]), int(sys.argv[2]); M = N.bit_length() - 1
S0, D = {128: ((0, 3), (3, 2), (5, 2)), 256: ((0, 2), (2, 2), (4, 2), (6, 2))}[N][P - 1]   # first stage, stages
HEAD, G = S0 == 0, N // 64                      # the first pass reads half_fixed; groups in a round
TRIES = 200
CMAD, WR, NEXT = 2, 6, 9                        # rd -> cmad, rd -> wr, one stage to the next
rowof = lambda s, h: s if s < 4 else 2 ** (s - 3) + 2 + h % 2 ** (s - 3)     # line of the table for the half line h of first operands

def group(r):
    """Lines to load into R0 to R3, for each stage what `rd` i takes (S0, S2) and its line of factors, and the lines that R0 to R3 hold at the end."""
    if HEAD:
        q = [2 * i + r if D == 3 else 2 * r + i % 2 + 8 * (i // 2) for i in range(4)]; v = [x + N // 16 for x in q]
        load = sorted({x // 4 for x in q + v}); at = lambda x: 64 * load.index(x // 4) + 16 * (x % 4)
        src, half = [([at(x) for x in v], [at(x) for x in q])], [q]
    else: load = [r + N // 64 * j for j in range(4)]; half = [[2 * load[i // 2] + i % 2 for i in range(4)]]; src = [([128 + 32 * i for i in range(4)], [32 * i for i in range(4)])]
    for s in range(S0, S0 + D):
        h = half[-1]; l = 2 ** max(s - 4, 0)
        hold = h if s < 4 else [2 * l * (h[r // 2 * 2] // 2 // l) + h[r // 2 * 2] // 2 % l + r % 2 * l for r in range(4)]
        half.append([2 * hold[i // 2] + i % 2 for i in range(4)]); src.append(([128 + 32 * i for i in range(4)], [32 * i for i in range(4)]))
    return load, [(src[j], [rowof(S0 + j, h) for h in half[j]]) for j in range(D)], hold

def build(K, T0, seed):
    """The loop as a list of bundles, or None if it does not fit."""
    rnd = random.Random(seed)
    R = 5 + NEXT * (D - 1)              # first rd of the last stage, from the group's start on
    n = T0 + (G - 1) * K + R + WR + 12; A = [[] for _ in range(n)]
    isset = lambda o: o.startswith("set."); ismem = lambda o: o.startswith(("ld.laddr", "st"))
    def room(b, op):
        a = A[b] + [op]; sets = sum(map(isset, a)); special = sum("prec" in o or "creg" in o for o in a)
        return sum(map(ismem, a)) <= 1 and sum(o.startswith("ld.normal") for o in a) <= 1 and (sets <= 1 or not special and sets == 2 and not any(map(ismem, a)) and len(a) <= 4)
    late, taken, free, wrs = [], set(), {j: 0 for j in range(4)}, set()     # bundles that go to memory; from when on a register may get the next group's line; pairs of registers that get results
    seq = {q: [] for q in ("rS0", "rS1", "rS2", "rV", "rSt")}; xs, ys, facs, prec, creg = [], [], [], [], []
    for r in range(G):
        T = T0 + r * K; load, stages, hold = group(r)
        want = []                               # R0 and R2 are needed first; `ld.normal` comes 3 behind, the `rd` 1 behind that
        for j in (0, 2, 1, 3):
            c = [c for c in range(max(free[j] - 3, T - 8, 0), T + (4 if j % 2 else 2)) if c not in taken and all(c != b for b, *_ in want) and (c + 3, j // 2) not in wrs]
            if not c: return None
            want.append((c[-1] if rnd.random() < .7 else rnd.choice(c), load[j], j))
        xs += want; taken |= {b for b, *_ in want}
        for j, (src, fac) in enumerate(stages):
            t = T + 5 + NEXT * j
            for i in range(4):
                A[t + i].append("rd S0; rd S1; rd S2"); A[t + CMAD + i].append("cmad"); s = S0 + j
                A[t + WR + i].append(f"wr.fft{s + 1}" if s < 4 else "wr.fftn")
                wrs.add((t + WR + i, i // 2)); seq["rS0"].append((t + i, src[0][i])); seq["rS2"].append((t + i, src[1][i])); facs.append((t + i, fac[i]))
                seq["rV"].append((t + WR + i, 64 * i if s < 4 else 128 * (i // 2) + 32 * (i % 2)))
            prec.append((t, HEAD and j == 0)); creg.append((t + WR, "0xF" if s < 4 else "0xB"))
        # a register is complete behind its `wr`, in pairs behind the second one
        b = T + R + WR
        for j in sorted(range(4), key=lambda j: hold[j]):
            b = max(b + 1, T + R + WR + (j + 1 if S0 + D <= 4 else 2 * (j // 2) + 2))
            while b in taken: b += 1
            taken.add(b); free[j] = b
            seq["rSt"].append((b, j)); ys.append((b, hold[j]))
    def lines(name, acc, k):
        """Loads or stores with the steps between them; a round ends at the first line of the next one, k lines on."""
        for (b, l, *reg), (_, l2, *_) in zip(acc, acc[1:] + [(0, acc[0][1] + k)]):
            if A[b] and any(map(ismem, A[b])): return False
            A[b].append(f"{'st' if name == 'a0' else 'ld'}.laddr [{name}]" + (f"{l2 - l:+d}" if l2 != l else ""))
        return True
    xs.sort()
    if not lines("a0", ys, N // 16) or not lines("a1", xs, N // 32 if HEAD else N // 16): return None
    for b, _, j in xs: A[b + 3].append(f"ld.normal R{j}")
    # factors: a register for each line, from the load to the last rd that takes it
    uses = []
    for b, l in facs: uses.append((b, l))
    have, last, fl = {}, {q: -9 for q in range(4, 8)}, []       # register -> line, last use, loads
    for b, l in uses:
        q = next((q for q in have if have[q] == l), None)
        if q is None:
            nxt = lambda q: min([c for c, x in uses if x == have.get(q) and c >= b] or [10 ** 6])
            done = False
            for q in sorted(range(4, 8), key=lambda q: -nxt(q)):
                c = next((c for c in range(b - 4, -1, -1) if c + 3 >= max(last[q], 0) and not any(map(ismem, A[c])) and not any("ld.normal" in o for o in A[c + 3])), None)
                if c is not None and nxt(q) > b: have[q] = l; fl.append((c, l, q)); A[c].append("ld.laddr"); A[c + 3].append(f"ld.normal R{q}"); done = True; break
            if not done: return None
        last[q] = b; seq["rS1"].append((b, 64 * q))
    fl.sort()
    for (c, l, _), (_, l2, _) in zip(fl, fl[1:] + fl[:1]): A[c][A[c].index("ld.laddr")] = "ld.laddr [a2]" + (f"{l2 - l:+d}" if l2 != l else "")
    # precision and results in one line or two; what the round's end leaves is what its beginning needs
    def switch(changes, op, lo, hi):
        for (b, x), (b2, x2) in zip(changes, changes[1:]):
            if x != x2: late.append((lo(b), hi(b2), op(x2)))
    if HEAD:
        name = lambda h: "set.prec " + ("half_fixed, single, half_fixed" if h else "single, single, single") + ", single, single"
        late.append((0, prec[0][0] - 1, name(True))); switch(prec, name, lambda b: b + 4, lambda b: b - 2)
    busy = {b for q in ("rS0", "rV", "rSt") for b, _ in seq[q]}
    while not A[-1]: A.pop(); n -= 1            # the last store is the end
    def put_creg(lo, hi, v):
        b = next((b for b in range(lo, hi + 1) if b + 1 not in busy and room(b, "set.creg")), None)
        if b is None: return False
        A[b].append(f"set.creg 15, {v}"); return True
    for (b, x), (b2, x2) in zip(creg, creg[1:]):
        if x != x2 and not put_creg(b + 3, b2 - 2, x2): return None
    if creg[0][1] != creg[-1][1] and not put_creg(creg[-1][0] + 3, n - 1, creg[0][1]): return None
    # pointers
    for q, acc in seq.items():
        inc, ptr, before = None, None, 0
        for k, (b, v) in enumerate(acc):
            if ptr != v: late.append((before, b - 1, f"set.VRAptr {q}, {v}"))
            ptr, before = v, b
            if q != "rSt" and k % 4 == 0:       # a step for the four accesses of a stage: the one that saves most
                d = [acc[k + i + 1][1] - acc[k + i][1] for i in range(3)]; want = max(sorted(set(d)), key=d.count)
                if want != inc: late.append(((acc[k - 1][0] + 1) if k else 0, b - 1, f"set.VRAincr {q}, {want}")); inc = want
            if q != "rSt": ptr += inc
    for lo, hi, op in sorted(late, key=lambda x: (x[1] - x[0], x)):
        b = next((b for b in range(max(lo, 0), hi + 1) if room(b, op)), None)
        if b is None: return None
        A[b].append(op)
    return A, creg[0][1], xs[0][1], fl[0][1]

found = None
for n in range(40, 200):                        # the shortest loop that fits: T0 up to the first `rd`'s group, then K for each group
    for K in range(16, 40):
        T0 = n - (G - 1) * K - (5 + NEXT * (D - 1) + WR + (5 if S0 + D <= 4 else 7))
        if found or not 0 <= T0 < 14: continue
        found = next((f for seed in range(TRIES) if (f := build(K, T0, seed)) and len(f[0]) <= n), None)
    if found: break
if not found: sys.exit("no schedule")
A, creg, x0, w0 = found; name = f"own_fft{N}_{P}"
order = lambda o: (not o.startswith("wr"), o != "cmad", not o.startswith("rd"), o.startswith("set."))
body = [sorted(a, key=order) or ["nop"] for a in A]; body[0].append("loop_begin"); body[-1].append("loop_end")
head = [["clr.VRA"], [f"set.creg 15, {creg}"], ["set.Smode S0fftn, S1hlinecplx, S2fftn"], [f"set.loop g0, {len(A)}"], ["set.prec single, single, single, single, single"]]
if x0: head[0].append(f"ld.laddr [a1]+{x0}")     # to the first line that the loop reads
if w0: head[4].append(f"ld.laddr [a2]+{w0}")
# the `rmad` is for the next kernel: its first `wr.straight` must not find a `cmad`. It gets an `rd` of its own, two bundles before
tail = [["nop"], ["rd S0", "rd S1", "rd S2"], ["set.creg 15, 0xA", "rts"], ["rmad"], ["nop"]]
print(f"    .section .text\n    .global _{name}\n    .type _{name}, @function\n_{name}:")
for i, b in enumerate(head + body + tail): print("    " + "; ".join(b) + ";" + f"    // {i - len(head)}")
print(f"    .size _{name}, . - _{name}")
print("loop", len(A), file=sys.stderr)
