"""gen.py NAME > NAME.sx: the texts of the kernels that put half-words into another order (msched.py)"""
import sys
from msched import Spec, text
im, re, both = "S1r2c_im0", "S1r2c_re0", "S1r2c"; W = "wr.straight"; H = "wr.hlinecplx"; ST = "S0straight"
REAL, FP = "set.prec half, half_fixed, half_fixed, single, half_fixed", "set.prec half, half_fixed, half_fixed, single, half"
rd = "rd S0; rd S1; rd S2"

def ptrs(first, more):
    """bundles that set the input pointers"""
    r = []
    for p, (base, off) in more.items():
        d = 64 * first[p] + off
        if p != base: r.append([f"mv {p}, {base}"])
    for p, (base, off) in more.items():
        d = 64 * first[p] + off
        if d: r.append([f"add {p}, {d}"])
    return r

const = {"1": "set.Smode S0real1, S1real1, S2zeros", "0": "set.Smode S0zeros, S1real1, S2zeros"}
def stage(sets, wr0, prec=None):
    """a chain rd, op, wr without gaps: `sets` are (set.Smode or None, other op or None) per op, `wr0` the sets that place rV"""
    n = len(sets); B = [[] for _ in range(n + 6)]
    for i, (m, o) in enumerate(sets):
        B[i] += ([m] if m else []) + ([o] if o else []) + [rd]; B[i + 2].insert(0, "rmad"); B[i + 6].insert(0, wr0[1])
    B[wr0[2] if len(wr0) > 2 else 3] += wr0[0]
    if prec: B[n + 5].append(prec)
    return [b or ["nop"] for b in B]

def rows3():
    # R0: ones for half-words 0 to 31, R1: for the others; A, C: lines 0 and 2 of the round, B: line 1 from one row before on, which is also in the lines of the round before
    s0 = {"L": (ST, 0), "H": (ST, 64)}
    g = lambda a, b, h: ([("L", both) + a, ("H", both) + b], H, 64 * 7 + 32 * h)
    A, C, B = (lambda h: ("A", 32 * h)), (lambda h: ("C", 32 * h)), (lambda h, s=0: ("B", 32 * h, s))
    sp = Spec(s0=s0, vals={"A": 2, "C": 3, "B": 4}, steps={"a1": 3, "a2": 3},
      lines=[[g(A(0), B(0), 0), g(C(0), A(0), 1)], [g(B(1), C(0), 0), g(A(1), B(1), 1)], [g(C(1), A(1), 0), g(B(0, 1), C(1), 1)]],
      loads=[("a1", 3, "ld.normal R2", ["A"]), ("a1", 5, "ld.normal R3", ["C"]), ("a2", 1, "ld.h2l R4", ["B"]), ("a2", 4, "ld.l2h R4", ["B"])])
    head = lambda f: [["clr.VRA", "set.VRAptr rV, 0"], [FP], ["set.VRAincr rV, 32"]] + ptrs(f, {"a2": ("a1", 48), "a1": ("a1", 0)}) + \
        stage([(const["1"], None), (const["0"], None), (None, None), (const["1"], None)], ([], H), REAL)
    return sp, head

def pair(p, lines, r, up, v):
    """v0 and v1, 64 half-words each from p on: in R(r) and R(r + 1), or the other way round; r is even"""
    a, b = (r, r + 1) if up else (r + 1, r)
    return {v + "0": a, v + "1": b}, [(p, lines[0], f"ld.h2l R{a}", [v + "0"]), (p, lines[1], f"ld.{'l2h_h2l' if up else 'h2l_l2h'} R{r}", [v + "0", v + "1"]), (p, lines[2], f"ld.l2h R{b}", [v + "1"])]

def shuf192t():
    # R0: ones where bit 4 of the lane is 0, R1: where it is 1, and both in the even lanes
    s0 = {"M": (ST, 0), "N": (ST, 64)}
    l = lambda e, a, b: [([(("M", "N"), im) + e, ("M", re) + a, ("N", re) + b], W, 64 * 7)]
    def free(rnd):
        a, b = rnd.sample([2, 4], 2); A, la = pair("a2", (1, 2, 3), a, rnd.random() < .5, "A"); B, lb = pair("a3", (1, 2, 3), b, rnd.random() < .5, "B")
        return Spec(s0=s0, vals={"L0": 6, "L1": 6, **A, **B}, steps={"a1": 3, "a2": 3, "a3": 3},
          lines=[l(("L0", 0), ("A0", 0), ("B0", 0)), l(("L0", 32), ("A0", 32), ("B0", 32)), l(("L1", 0), ("A1", 0), ("B1", 0))],
          loads=[("a1", 0, "ld.normal R6", ["L0"]), ("a1", 1, "ld.normal R6", ["L1"])] + la + lb, perm=True)
    head = lambda f: [["clr.VRA", "set.VRAptr rV, 128"], [FP], ["set.VRAincr rV, 32"]] + ptrs(f, {"a2": ("a1", 40), "a3": ("a1", 24), "a1": ("a1", 0)}) + \
        stage([(const["1"], None), (const["0"], None)], (["set.VRAptr rS0, 128", "set.VRAincr rS0, 0"], H, 4)) + \
        stage([("set.Smode S0straight, S1real1, S2zeros", None), (None, None), ("set.Smode S0chs, S0straight, S2real1", None), (None, None)], (["set.VRAptr rV, 0"], H), "set.prec half, half_fixed, half, single, half") + \
        [["set.VRAptr rS0, 64", "set.VRAptr rS2, 0"], ["set.VRAincr rS0, -64", "set.VRAincr rS2, 64"], ["set.VRAptr rV, 0", "set.VRAincr rV, 64"], ["nop"], ["nop"], ["nop"]] + \
        stage([("set.Smode S0straight, S1cplx1, S2straight", None), (None, None)], ([], W), REAL)
    return Spec(free=free), head

def mix3():
    # R0, R1, R2: ones in the lanes i with i % 16 % 3 = 0, 1, 2
    s0 = {k: (ST, 64 * k) for k in range(3)}; st = "S1straight"
    tab = [[0, 2, 1], [1, 0, 2], [2, 1, 0]]
    sp = Spec(s0=s0, vals={"Z0": 3, "Z1": 4, "Z2": 5}, steps={"a1": 1, "a2": 1, "a3": 1},
      lines=[[([(k, st, f"Z{tab[p][k]}", 0) for k in range(3)], W, 64 * 7)] for p in range(3)],
      loads=[(f"a{z + 1}", 0, f"ld.normal R{3 + z}", [f"Z{z}"]) for z in range(3)])
    # R3: ones in the lanes i with i % 4 = 0 or 3, R4: 1 or 2; then R3, R4, R5: i % 4 % 3 = 0, 1, 2; and twice more the lanes 2 j and 2 j + 1 from half-word j of two of the three, for i % 8 and i % 16
    B = [[] for _ in range(46)]
    def ops(t, sums):
        """sums of ops, each with its sets, from bundle t on; one bundle behind the last wr"""
        c = t
        for l in sums:
            for k, x in enumerate(l): B[c] += list(x) + [rd]; B[c + 2].insert(0, "rmac" if k else "rmad"); c += 1
            B[c + 5].insert(0, W)
        return c + 6
    zips = [[(f"set.Smode {im}",), (f"set.Smode {re}",)]] * 3
    B[0] += ["clr.VRA", "set.VRAptr rV, 192"]; B[1] += ["set.prec half, half, half, single, half"]; B[2] += ["set.VRAincr rV, 64"]; B[3] += ["set.VRArange1 rV, 192, 320"]
    t = ops(4, [[("set.Smode S0cplx1, S1real1, S2zeros",)], [("set.Smode S0chs, S0cplx1, S1real1, S2real1",)]])
    B[t - 6] += ["set.VRAptr rS0, 256", "set.VRAptr rS2, 256"]; B[t - 5] += ["set.VRAptr rS1, 192", "set.VRAincr rS1, 64"]; B[t - 4] += ["set.VRArange1 rS1, 192, 320"]; B[t - 3] += ["set.VRAincr rS0, 0"]
    u = ops(t, [[("set.Smode S0chs, S0straight, S1cplx1, S2straight", )], [("set.Smode S0straight, S2zeros",)]])
    B[t + 2] += ["set.VRAptr rV, 256"]
    B[u - 1] += ["set.VRAptr rS1, 192"]
    v = ops(u, zips); B[u] = [o.replace("set.Smode ", "set.Smode S0real1, ") for o in B[u]]
    B[v - 1] += ["set.VRAptr rS1, 192"]
    w = ops(v, zips); B[v + 4] += ["set.VRAptr rV, 0"]
    B[w - 1] += [REAL]
    return sp, lambda f: [b or ["nop"] for b in B[:w]] + ptrs(f, {a: (a, 0) for a in ("a1", "a2", "a3")})

def shuf96():
    # R0: ones in the odd lanes below 32 and in the even ones from there on, R1: in the others, R2: in all, minus ones too (S0abs)
    s0 = {"M": ("S0abs", 0), "N": ("S0abs", 64), "1": ("S0abs", 128)}
    def free(rnd):
        b = rnd.choice([4, 4, 6]); up = rnd.random() < .5; a, c = rnd.sample([3, 6] if b == 4 else [3, 4], 2); B, lb = pair("a2", (0, 1, 2), b, up, "B"); o = 7 if b == 4 else 5
        return Spec(s0=s0, out=o, vals={"L0": a, "L2": c, **B}, steps={"a1": 3, "a2": 3}, perm=True,
          lines=[[([("1", im, "L0", 0), ("1", re, "B0", 0)], W, 64 * o)], [([("M", both, "B0", 32), ("N", im, "L0", 32), ("N", re, "L2", 0)], W, 64 * o)], [([("1", im, "B1", 0), ("1", re, "L2", 32)], W, 64 * o)]],
          loads=[("a1", 0, f"ld.normal R{a}", ["L0"]), ("a1", 2, f"ld.normal R{c}", ["L2"])] + lb)
    E, O = "set.Smode S0cplx1, S1cplx1, S2zeros", "set.Smode S0chs, S0real1, S1cplx1, S2cplx1"
    head = lambda f: [["clr.VRA", "set.VRAptr rV, 0"], [FP], ["set.VRAincr rV, 32"]] + ptrs(f, {"a2": ("a1", 48), "a1": ("a1", 0)}) + \
        stage([(O, None), (E, None), (None, None), (O, None), (const["1"], None), (None, None)], ([], H), REAL)
    return Spec(free=free), head

def shuf192():
    def free(rnd):
        a, b, c = rnd.sample([0, 1, 2], 3)
        return Spec(s0={"1": ("S0real1", None)}, vals={"L0": a, "L1": b, "L2": c}, steps={"a1": 3}, perm=True,
          lines=[[([("1", im) + x, ("1", re) + y], W, 448)] for x, y in ((("L0", 0), ("L1", 32)), (("L0", 32), ("L2", 0)), (("L1", 0), ("L2", 32)))],
          loads=[("a1", i, f"ld.normal R{r}", [f"L{i}"]) for i, r in enumerate((a, b, c))])
    return Spec(free=free), lambda f: [["clr.VRA"], [REAL]] + ptrs(f, {"a1": ("a1", 0)})

if __name__ == "__main__":
    n = sys.argv[1]; sp, head = globals()[n](); sys.stdout.write(text("own_" + n, sp, head, tries=int(sys.argv[2]) if len(sys.argv) > 2 else 60000))
