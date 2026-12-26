"""table.py: the factors that own_fft64 wants, for the transform and for the inverse one.
  table.py > fft64_table.h     writes both tables, 10 lines each
  table.py check FILE          compares every word of FILE with the exact number, computed with 60 digits: it has to be the nearest number in single precision. This is a test, not a proof."""
import math, re, struct, sys
from decimal import Decimal as D, getcontext

def places():
    """(a, b) for each factor exp(-+2 pi i a / b), in the order of the table; every line has its eight twice."""
    rows = [[(m % 2 ** s, 2 ** (s + 1)) for m in range(8)] for s in range(4)] + [[(8 * i + m, 32) for m in range(8)] for i in range(2)] + [[(8 * i + m, 64) for m in range(8)] for i in range(4)]
    return [p for row in rows for p in row * 2]

def table(inverse=False):
    bits = lambda v: struct.unpack("<I", struct.pack("<f", v))[0]
    out = []
    for a, b in places():
        # a quarter turn has the cosine 0, not the 6e-17 of math.cos
        c = 0.0 if 4 * a == b else math.cos(2 * math.pi * a / b); s = 0.0 if a == 0 else math.sin(2 * math.pi * a / b)
        out += [bits(c), bits(s if inverse or a == 0 else -s)]
    return out

def turn(a, b):
    """cos and sin of 2 pi a / b, by the series, with 60 digits."""
    getcontext().prec = 70
    atan = lambda q: sum((D(-1) ** k / (2 * k + 1) / D(q) ** (2 * k + 1) for k in range(60)), D(0))
    x = 2 * (16 * atan(5) - 4 * atan(239)) * a / b
    term, c, s = D(1), D(0), D(0)
    for k in range(80):
        if k % 2: s += term if k % 4 == 1 else -term
        else: c += term if k % 4 == 0 else -term
        term = term * x / (k + 1)
    return c, s

def value(w):
    """The exact value of a word in single precision."""
    e, f = w >> 23 & 255, w & 0x7fffff
    if e == 255: sys.exit(f"{w:08x} is no number")
    v = D(f + (0x800000 if e else 0)) * D(2) ** (max(e, 1) - 150)
    return -v if w >> 31 else v

def nearest(w, x):
    if abs(x) < D(10) ** -50: return w == 0
    v = abs(value(w)); d = abs(value(w) - x)
    return all(d < abs((value(n) if value(w) >= 0 else -abs(value(n))) - x) for n in (w - 1, w + 1)) and v > 0

if __name__ == "__main__":
    if sys.argv[1:2] == ["check"]:
        text = open(sys.argv[2]).read(); bad = n = 0
        for name, sign in (("fft64_w", -1), ("fft64_w_inverse", 1)):
            words = [int(w, 16) for w in re.findall(r"0x([0-9a-f]{8})", re.search(name + r"\[320\][^{]*\{(.*?)\}", text, re.S).group(1))]
            if len(words) != 320: sys.exit(f"{name} has {len(words)} words")
            for i, (a, b) in enumerate(places()):
                c, s = turn(a, b)
                for w, x in ((words[2 * i], c), (words[2 * i + 1], sign * s)):
                    n += 1
                    if not nearest(w, x): bad += 1; print(f"{name}: factor {i} ({a}/{b}) has {w:08x} for {x:.12f}")
        print(f"{n - bad} of {n} words are the nearest number"); sys.exit(1 if bad else 0)
    print("/* The factors w of own_fft64 (README.md), in single precision, real part first; from table.py. */")
    for name, inv, what in (("fft64_w", False, "exp(-2 pi i a / b), for the transform"), ("fft64_w_inverse", True, "exp(+2 pi i a / b), for the inverse transform without the factor 1/64")):
        t = table(inv); print(f"/* {what} */\nstatic const unsigned int {name}[320] __attribute__((aligned(128))) = {{")
        for i in range(0, 320, 8): print("  " + ", ".join(f"0x{w:08x}" for w in t[i:i + 8]) + ",")
        print("};")
