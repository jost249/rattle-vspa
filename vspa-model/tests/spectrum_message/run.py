"""run.py ELF PLACE [bad]: messages to rattle/spectrum_message on the simulator (tests/program/messages.py), with the tables of kernels/fft128_1, forward and inverse in turn. The answer has to be
the seven stages of butterflies on the 128 samples in the arithmetic of the unit (tests/program/arith.py), and no result may be further from numpy's FFT than `Fft.error` allows, 3.79e-4. The request, the
samples and the table have to be as they were."""
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, "../program"), os.path.join(HERE, "../../kernels/fft128_1")]
from messages import EDGE, check  # noqa: E402
import arith as X  # noqa: E402
from table import table  # noqa: E402

SIGN = np.uint32(0x80000000)
TABLES = [[int(w) for w in table(128, inverse)] for inverse in (False, True)]


def wanted(msg):
    msg = np.array(msg, dtype=np.uint32)
    x, w = msg[32:160], msg[160:736].reshape(-1, 32)
    re, im = X.ld_hfx(x & np.uint32(0xFFFF)), X.ld_hfx(x >> np.uint32(16))
    k = np.arange(128)
    lane = lambda a, b, c, d, acc: X.cmad(a, c ^ SIGN, b, d, acc, acc)[0]        # acc + (a b + c d)
    samples = re.view(np.float32).astype(np.float64) + 1j * im.view(np.float32)
    for s in range(7):
        size = 2 ** s
        p, up = size * (k // size // 2) + k % size, k // size % 2 == 0
        line = np.full(128, s) if s < 4 else 2 ** (s - 3) + 2 + p // 8 % 2 ** (s - 3)
        at = lambda j: w[line, j]
        minus, plus = np.where(up, np.uint32(0), SIGN), np.where(up, SIGN, np.uint32(0))
        ur, ui, vr, vi, c = re[p], im[p], re[p + 64], im[p + 64], 2 * (p % 8)
        re, im = lane(vr ^ minus, at(c), vi ^ plus, at(c + 1), ur), lane(vi ^ minus, at(16 + c), vr ^ minus, at(17 + c), ui)
    out = np.stack([re, im], -1).reshape(-1).astype(np.uint32)
    got = out.view(np.float32)[0::2].astype(np.float64) + 1j * out.view(np.float32)[1::2]
    exact = np.fft.ifft(samples) * 128 if msg[0] % 2 == 0 else np.fft.fft(samples)
    assert np.abs(got - exact).max() < 3.79e-4, f"message {msg[0]}: {np.abs(got - exact).max()} from the exact transform"
    return out.tolist()


def inputs():
    """The words of a message behind the request, one after the other."""
    left = []

    def word(rnd, r):
        if not left:
            half = lambda: rnd.choice(EDGE) if rnd.random() < (1 if r % 3 == 0 else 0.2) else rnd.getrandbits(16)
            some = lambda n: [half() | half() << 16 for _ in range(n)]
            left.extend(some(31) + some(128) + TABLES[(r + 1) % 2] + some(512))
        return left.pop(0)
    return word


check(32 * 39, slice(736, 992), slice(0, 736), wanted, "the seven stages of the transform", inputs=inputs())
