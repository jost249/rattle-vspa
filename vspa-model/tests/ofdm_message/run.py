"""run.py ELF PLACE [bad]: messages to rattle/ofdm_message on the simulator (tests/program/messages.py), with the table of kernels/fft64. The answer has to be conj(h) * fft(x) in the
arithmetic of the unit (tests/program/arith.py), and all lines before those for the spectrum have to be as they were. The spectrum is compared with numpy's transform too."""
import os
import re
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "../program"))
from messages import EDGE, P, check, half_word, single  # noqa: E402

SYMBOLS = 4
W, X, H = 1, 11, 11 + 2 * SYMBOLS
SPECTRUM = H + 4 * SYMBOLS + 4
Y = SPECTRUM + 4 * SYMBOLS + 4
LINES = Y + 2 * SYMBOLS
NEG = np.uint32(0x80000000)

with open(os.path.join(HERE, "../../kernels/fft64/fft64_table.h")) as f:
    TABLE = [int(w, 16) for w in re.findall(r"0x[0-9a-f]{8}", f.read().split("fft64_w[320]")[1].split("}")[0])]
assert len(TABLE) == 320


def fft64(x, w):
    """Six stages of butterflies, by the formula of kernels/fft64: `x` are 64 words, `w` the table; real and imaginary parts."""
    re_, im = single(x), single(x >> np.uint32(16))
    p = np.arange(32)
    for s in range(6):
        at = 32 * (np.full(32, s) if s < 4 else 4 + p // 8 % 2 if s == 4 else 6 + p // 8) + 2 * (p % 8)
        wr, wi = w[at], w[at + 1]
        up = P.cmad(re_[32:], im[32:], wr, wi, re_[:32], im[:32])
        down = P.cmad(re_[32:], im[32:], wr ^ NEG, wi ^ NEG, re_[:32], im[:32])
        low = p % 2 ** s
        to = 2 * (p - low) + low
        re_, im = np.zeros(64, np.uint32), np.zeros(64, np.uint32)
        re_[to], im[to] = up
        re_[to + 2 ** s], im[to + 2 ** s] = down
    return re_, im


worst = 0.0


def wanted(msg):
    global worst
    m = np.array(msg, dtype=np.uint32)
    out = []
    for i in range(SYMBOLS):
        x = m[32 * X + 64 * i:32 * X + 64 * (i + 1)]
        fr, fi = fft64(x, m[32 * W:32 * X])
        f = lambda v: np.ascontiguousarray(v).view(np.float32).astype(np.float64)
        ideal = np.fft.fft(f(single(x)) + 1j * f(single(x >> np.uint32(16))))
        worst = max(worst, np.abs(f(fr) + 1j * f(fi) - ideal).max())
        h = m[32 * H + 128 * i:32 * H + 128 * (i + 1)]
        yr, yi = P.cmad(h[::2], h[1::2] ^ NEG, fr, fi, np.zeros(64, np.uint32), np.zeros(64, np.uint32))
        out += (half_word(yr) | half_word(yi) << np.uint32(16)).tolist()
    return out


def inputs():
    """The words of a message behind the request, one after the other: the table, samples, and references of size 1/64 and more."""
    at = 0

    def word(rnd, _):
        nonlocal at
        at = at + 1 if at < 32 * LINES - 1 else 1
        line = at // 32
        if W <= line < X:
            return TABLE[at - 32 * W]
        if line < H:
            half = lambda: rnd.choice(EDGE) if rnd.random() < 0.2 else rnd.getrandbits(16)
            return half() | half() << 16
        # of the reference and of the room: a number of single precision with an exponent from -10 to -3
        return rnd.getrandbits(1) << 31 | rnd.randrange(117, 125) << 23 | rnd.getrandbits(23)

    return word


try:
    check(32 * LINES, slice(32 * Y, None), slice(0, 32 * SPECTRUM), wanted, "conj(h) * fft(x)", inputs=inputs())
finally:
    print(f"the spectra differ from numpy's by {worst:.2g} at most")
    if worst > 1e-4:
        sys.exit("that is no Fourier transform")
