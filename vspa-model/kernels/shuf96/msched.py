"""Modulo scheduler for kernels that put half-words into another order: rounds overlap, and every op of a round comes K bundles after the one of the round before. Not trusted: the texts are checked."""
import random
RD, WR, LD = 2, 4, 3       # rd before its AU op, wr behind the last op, ld before ld.<mode>
ismem = lambda o: o.startswith(("ld.laddr", "st.")); isset = lambda o: o.startswith("set."); isld = lambda o: o.startswith(("ld.n", "ld.h2", "ld.l2"))

class Spec:
    """s0: name -> (mode, VRA address or None). lines: per store a list of groups (ops, wr, rV address), an op is (s0 name, S1 mode, value, offset in it).
    vals: value -> register. loads: (pointer, line, op, values that it writes), in the order in which the parts of a value come. steps: pointer -> lines per round."""
    def __init__(s, **k): s.__dict__.update(k)

def pointer(vals, ts, K, rnd, unit=512):
    """increment, range and the least set.VRAptr for a cyclic sequence of addresses (None: any): (sets [(first, last bundle, value)], incr, range, start)"""
    known = [i for i, v in enumerate(vals) if v is not None]
    if not known: return [], 0, None, 0
    k0 = known[0]; vv = vals[k0:] + vals[:k0] + [vals[k0]]; tt = ts[k0:] + [t + K for t in ts[:k0]] + [ts[k0] + K]
    vs = [v for v in vv if v is not None]; best = None
    for inc in sorted({0} | {b - a for a, b in zip(vs, vs[1:])}, key=lambda _: rnd.random()):
        for rg in [None] + [(a, b) for b, a in set(zip(vs, vs[1:])) if a < b]:
            nx = lambda p: rg[0] if rg and p == rg[1] else (p + inc) % unit
            s = []; p = vv[0]; start = p
            for i in range(len(vv) - 1):
                p = nx(p)
                if vv[i + 1] is not None and p != vv[i + 1]: p = vv[i + 1]; s.append((tt[i], tt[i + 1] - 1, p))
                if i + 1 == len(vals) - k0: start = p     # where it stands before the round's first op
            if best is None or len(s) < len(best[0]): best = (s, inc, rg, start)
    return best

def build(K, sp, rnd):
    if hasattr(sp, 'free'): sp = sp.free(rnd)                  # another choice of registers
    slot = [[] for _ in range(K)]; out = []
    def room(c, op):
        a = slot[c % K] + [op]; s = sum(map(isset, a)); m = sum(map(ismem, a))
        return m <= 1 and sum(map(isld, a)) <= 1 and (s <= 1 or s == 2 and not m and len(a) <= 4)
    def put(c, op): slot[c % K].append(op); out.append((c, op))
    pick = lambda x: (rnd.choice(x[0]),) + tuple(x[1:]) if isinstance(x[0], tuple) else x       # any of these for S0
    order = lambda os: rnd.sample(os, len(os)) if getattr(sp, "perm", False) else os             # the ops of a sum in any order
    groups = [(([pick(x) for x in order(g[0])],) + tuple(g[1:]), i) for i, l in enumerate(sp.lines) for g in l]; n = sum(len(g[0]) for g, _ in groups); slack = K - n
    if slack < 0: return None
    gaps = [rnd.randrange(len(groups)) for _ in range(rnd.randint(0, slack))]; t = 24; ops = []; wr = []; ends = {}
    for i, ((os, w, v), line) in enumerate(groups):
        t += gaps.count(i)
        for j, x in enumerate(os):
            put(t, "rmac" if j else "rmad"); put(t - RD, "rd S0; rd S1"); ops.append((t - RD, x)); t += 1
        put(t - 1 + WR, w); wr.append((t - 1 + WR, v, line)); ends[line] = t - 1 + WR
    if len({c % K for c, _, _ in wr}) < len(wr): return None
    # a register is stored before anything of the next line is written into it
    st = []
    for l in range(len(sp.lines)):
        after = [c for c, _, k in wr + [(c + K, v, k + len(sp.lines)) for c, v, k in wr] if k > l and c > ends[l]]
        c = [b for b in range(ends[l] + 1, min(after)) if room(b, "st.") and b > (st[-1] if st else 0)]
        if not c: return None
        b = c[0] if rnd.random() < .7 else rnd.choice(c); st.append(b); put(b, "st.laddr [a0]+1")
    if st[-1] - st[0] >= K: return None
    uses = {}
    for c, x in ops: uses.setdefault(x[2], []).append(c - K * (x[4] if len(x) > 4 else 0))
    inreg = {}
    for v, r in sp.vals.items(): inreg.setdefault(r, []).append(v)
    window = {}
    for r, vs in inreg.items():
        vs.sort(key=lambda v: min(uses[v]))
        for i, v in enumerate(vs):
            before = max(uses[vs[i - 1]]) - (K if i == 0 else 0)
            if before > min(uses[v]) - 1: return None
            window[v] = [before, min(uses[v]) - 1]
    order = list(range(len(sp.loads))); rnd.shuffle(order); when = {}
    parts = {v: [q for q, l in enumerate(sp.loads) if v in l[3]] for v in sp.vals}
    for q in order:
        p, line, op, vs = sp.loads[q]; lo = max(window[v][0] for v in vs); hi = min(window[v][1] for v in vs)
        for v in vs:
            k = parts[v].index(q)
            lo = max([lo] + [when[z] + 1 for z in parts[v][:k] if z in when]); hi = min([hi] + [when[z] - 1 for z in parts[v][k + 1:] if z in when])
        c = [b for b in range(lo, hi + 1) if room(b - LD, "ld.laddr") and room(b, op)]
        if not c: return None
        b = rnd.choice(c) if rnd.random() < .5 else c[-1]; when[q] = b; put(b, op); slot[(b - LD) % K].append("ld.laddr")
    first = {}
    for p, per in sp.steps.items():
        a = sorted((when[q] - LD, sp.loads[q][1]) for q in range(len(sp.loads)) if sp.loads[q][0] == p)
        if a[-1][0] - a[0][0] >= K: return None
        for (b, l), (_, l2) in zip(a, a[1:] + [(0, a[0][1] + per)]): out.append((b, f"ld.laddr [{p}]" + f"{l2 - l:+d}"))
        first[p] = a[0][1]
    sets = []; prev = ops[-1][1]
    for c, x in ops:
        ch = [sp.s0[x[0]][0]] * (sp.s0[x[0]][0] != sp.s0[prev[0]][0]) + [x[1]] * (x[1] != prev[1])
        if ch: sets.append((c, c, "set.Smode " + ", ".join(ch)))
        prev = x
    ptr = {}
    for port, val, ts in (("rS1", [64 * sp.vals[x[2]] + x[3] for _, x in ops], [c for c, _ in ops]), ("rS0", [sp.s0[x[0]][1] for _, x in ops], [c for c, _ in ops]), ("rV", [v for _, v, _ in wr], [c for c, _, _ in wr])):
        b = pointer(val, ts, K, rnd)
        if b is None: return None
        ptr[port] = b[1:]; sets += [(lo, hi, f"set.VRAptr {port}, {v}") for lo, hi, v in b[0]]
    for lo, hi, op in sorted(sets, key=lambda x: (x[1] - x[0], rnd.random())):
        b = next((b for b in range(hi, lo - 1, -1) if room(b, op)), None)
        if b is None: return None
        put(b, op)
    return out, ptr, first, st[-1], ops[0][1], [g[0] for g, _ in groups] + [f'out in R{wr[0][1] // 64}']

def flat(K, r):
    """prologue and loop"""
    out, _, _, last, _, _ = r; lo = min(c for c, _ in out); out = [(c - lo, o) for c, o in out]; last -= lo; P = last + 1 - K
    B = [[] for _ in range(P + K)]
    for i in range((P + K) // K + 1):
        for c, o in out:
            if c + i * K < P + K: B[c + i * K].append(o)
    want = [[] for _ in range(K)]
    for c, o in out: want[(c - P) % K].append(o)
    assert all(sorted(B[P + j]) == sorted(want[j]) for j in range(K)), "loop"
    return B, P

def text(name, sp, head, tries=60000, kmax=40):
    """`head(first)`: the bundles before the pointers of the loop are set, where the kernel makes its masks; `first`: the line of each input pointer that comes first"""
    import copy, sys
    sp0, sp = sp, sp.free(random.Random(0)) if hasattr(sp, 'free') else sp
    n = sum(len(g[0]) for l in sp.lines for g in l); m = len(sp.loads) + len(sp.lines)
    for K in range(max(n, m), kmax):
        best = None
        for seed in range(tries):
            r = build(K, sp0, random.Random(seed))
            if r:
                f = flat(K, r)
                if best is None or f[1] < best[1][1]: best = (r, f)
        if best: break
    (out, ptr, first, _, x0, gs), (B, P) = best
    sets = []; ranges = []
    for p, (inc, rg, start) in ptr.items():
        if p == "rS0" and all(v[1] is None for v in sp.s0.values()): continue
        sets += [f"set.VRAptr {p}, {start}", f"set.VRAincr {p}, {inc}"]
        if rg: ranges.append([f"set.VRArange1 {p}, {rg[0]}, {rg[1]}"])
    sets += [f"set.VRAptr rSt, {ptr['rV'][2] // 64}"]
    tail = [["set.Smode " + ", ".join((sp.s0[x0[0]][0], x0[1], "S2zeros")), "rd S2"]] + [sets[i:i + 2] for i in range(0, len(sets), 2)] + ranges + [[f"set.loop g0, {K}"], ["nop"]]
    order = lambda o: (not o.startswith("wr"), not o.startswith("rm"), not o.startswith("rd"), isset(o))
    body = [sorted(b, key=order) or ["nop"] for b in B]; body[P].append("loop_begin"); body[-1].append("loop_end")
    H = head(first)
    print(f"{name}: K {K} ({n} ops, {m} on the memory), head {len(H) + len(tail)}, prologue {P}, first {first}", *gs, sep="\n  ", file=sys.stderr)
    return f"    .section .text\n    .global _{name}\n    .type _{name}, @function\n_{name}:\n" + "".join("    " + "; ".join(b) + ";\n" for b in H + tail + body + [["rts"], ["nop"], ["nop"]]) + f"    .size _{name}, . - _{name}\n"
