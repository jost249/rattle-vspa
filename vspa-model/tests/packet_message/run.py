"""run.py ELF PLACE [bad]: messages to rattle/packet_message on the simulator (tests/program/messages.py). Sample j of the first answer has to be the sum of w[k] * conj(x[j + k]) * x[j + k + 16],
k < 16, and of the second the sum of w[k] * conj(x[j + k]) * x[j + k], both in the arithmetic of the unit (tests/program/arith.py). The request, the samples and the weights have to be as they were.
Every other message is a signal: noise, and from some place on a preamble that repeats after 16 samples. There the two answers have to show the place."""
import math
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../program"))
from messages import EDGE, check  # noqa: E402
import arith as X  # noqa: E402

SAMPLES, WEIGHTS = 18, 19
REPEATS, ENERGIES = slice(32 * 34, 32 * 46), slice(32 * 61, 32 * 74)
MINUS = np.uint32(0x80000000)
places = {}                 # where the preamble begins, by the message's number
signal = []


def part(w, p):
    return X.ld_hfx(w >> np.uint32(16 * p) & np.uint32(0xFFFF))


def product(a, b):
    """conj(a) * b"""
    ar, ai, br, bi = part(a, 0), part(a, 1), part(b, 0), part(b, 1)
    zero = np.zeros(len(a), dtype=np.uint32)
    re, im = X.cmad(ar, ai ^ MINUS, br, bi, zero, zero)
    return X.st_hfx(re).astype(np.uint32) | X.st_hfx(im).astype(np.uint32) << np.uint32(16)


def summed(x, w, n):
    out = 0
    for p in (0, 1):
        acc = np.zeros(n, dtype=np.uint32)
        for k in range(16):
            acc = X.smad(np.broadcast_to(part(w[k // 2:k // 2 + 1], k % 2), (n,)), part(x[k:k + n], p), acc)
        out = out | X.st_hfx(acc).astype(np.uint32) << np.uint32(16 * p)
    return out


def number(w):
    half = lambda h: np.where(h >> 15, -1.0, 1.0) * (h & 0x7FFF) / 32768
    return half(w & 0xFFFF) + 1j * half(w >> 16)


def wanted(msg):
    msg = np.array(msg, dtype=np.uint32)
    x, w = msg[32:32 * (1 + SAMPLES)], msg[32 * WEIGHTS:32 * (WEIGHTS + 1)]
    repeats = summed(product(x[:13 * 32], x[16:16 + 13 * 32]), w, 12 * 32)
    energies = summed(product(x[:14 * 32], x[:14 * 32]), w, 13 * 32)
    if int(msg[0]) in places:
        # 0.6 of the mean energy, at 32 places in a row: noise doesn't get there, and the preamble does as soon as most of a window lies in it
        size, energy = np.abs(number(repeats)), number(energies).real
        above = size > 0.6 * np.sqrt(energy[:384] * energy[16:400])
        found = next(j for j in range(352) if above[j:j + 32].all())
        begins = places[int(msg[0])]
        assert abs(found - begins) <= 16, f"message {msg[0]}: found at {found}, the preamble begins at {begins}"
    return repeats.tolist() + energies.tolist()


def word(re, im):
    half = lambda v: (0x8000 if v < 0 else 0) | min(int(abs(v) * 32768), 0x7FFF)
    return half(re) | half(im) << 16


def a_signal(rnd, r):
    """The words after the first of a message whose samples are noise, and from `places[r]` on also 16 values again and again, five times as large. The weights are 1/16."""
    values = [(0.35 * math.cos(a), 0.35 * math.sin(a)) for a in (rnd.uniform(0, 2 * math.pi) for _ in range(16))]
    places[r] = at = rnd.randrange(60, 300)
    x = [[rnd.uniform(-0.09, 0.09), rnd.uniform(-0.09, 0.09)] for _ in range(32 * SAMPLES)]
    for j in range(at, len(x)):
        x[j][0] += values[j % 16][0]
        x[j][1] += values[j % 16][1]
    some = lambda n: [rnd.getrandbits(32) for _ in range(n)]
    return some(31) + [word(*v) for v in x] + [0x08000800] * 8 + some(24 + 32 * 54)


def inputs(rnd, r):
    if r % 2 == 0:
        if not signal:
            signal.extend(a_signal(rnd, r))
        return signal.pop(0)
    half = lambda: rnd.choice(EDGE) if rnd.random() < (1 if r % 3 == 0 else 0.2) else rnd.getrandbits(16)
    return half() | half() << 16


check(32 * 74, [REPEATS, ENERGIES], slice(0, 32 * 20), wanted, "the sums of the products and the energies", inputs=inputs)
