"""run.py ELF PLACE [bad]: messages to rattle/detect_message on the simulator (tests/program/messages.py). The samples go through the filter, f[j] = the sum of tap[k] * x[j + k], k < 16,
and sample j of the answer has to be the sum of conj(s[k]) * f[j + k], k < 32, both in the arithmetic of the unit (tests/program/arith.py). All lines before those for the filtered samples have to be as
they were. Every other message is a signal: noise, with the sequence in it at a place that the answer has to show as its largest value."""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../program"))
from messages import EDGE, P, check, half_word, single  # noqa: E402

RESULT = 16
FILTERED = RESULT + 1
SAMPLES = FILTERED + 2
TAPS, SEQUENCE, ROOM = 1 + SAMPLES, 2 + SAMPLES, 3 + SAMPLES
Y = ROOM + FILTERED + 1
places = {}                 # of the sequence, by the message's number
signal = []


def part(w, p):
    return single(w >> np.uint32(16 * p))


def filtered(x, h):
    n, out = 32 * FILTERED, 0
    for p in (0, 1):
        acc = np.zeros(n, dtype=np.uint32)
        for k in range(16):
            acc = P.smad(np.broadcast_to(part(h[k // 2:k // 2 + 1], k % 2), (n,)), part(x[k:k + n], p), acc)
        out = out | half_word(acc) << np.uint32(16 * p)
    return out


def correlated(x, s):
    n, minus = 32 * RESULT, np.uint32(0x80000000)
    re = im = np.zeros(n, dtype=np.uint32)
    for k in range(32):
        sr, si = (np.broadcast_to(part(s[k:k + 1], p), (n,)) for p in (0, 1))
        xr, xi = (part(x[k:k + n], p) for p in (0, 1))
        re = P.sadd(re, P.sadd(P.smul(sr, xr), P.smul(si, xi)))
        im = P.sadd(im, P.sadd(P.smul(si ^ minus, xr), P.smul(sr, xi)))
    return half_word(re) | half_word(im) << np.uint32(16)


def wanted(msg):
    line = lambda at, n=1: np.array(msg[32 * at:32 * (at + n)], dtype=np.uint32)
    out = correlated(filtered(line(1, SAMPLES), line(TAPS)), line(SEQUENCE))
    if msg[0] in places:
        value = lambda p: np.where((h := out >> np.uint32(16 * p) & 0xFFFF) >> 15, -1.0, 1.0) * (h & 0x7FFF)
        found = int(np.argmax(value(0) ** 2 + value(1) ** 2))
        assert found == places[msg[0]], f"message {msg[0]}: the largest value is at {found}, the sequence at {places[msg[0]]}"
    return out.tolist()


def word(re, im):
    half = lambda v: (0x8000 if v < 0 else 0) | min(int(abs(v) * 32768), 0x7FFF)
    return half(re) | half(im) << 16


def a_signal(rnd, r):
    """The words after the first of a message with the sequence at `places[r]`: taps that pass most of it, and noise of a third of its size."""
    signs = [(rnd.choice((-1, 1)), rnd.choice((-1, 1))) for _ in range(32)]
    places[r] = at = rnd.randrange(32 * RESULT)
    x = [[rnd.uniform(-0.15, 0.15), rnd.uniform(-0.15, 0.15)] for _ in range(32 * SAMPLES)]
    for k, (a, b) in enumerate(signs):
        x[at + k][0] += 0.45 * a
        x[at + k][1] += 0.45 * b
    taps = [0.8, 0.1] + [0.0] * 62
    lines = [word(*v) for v in x] + [word(*taps[2 * i:2 * i + 2]) for i in range(32)] + [word(a / 72, b / 72) for a, b in signs]
    some = lambda n: [rnd.getrandbits(32) for _ in range(n)]
    return some(31) + lines + some(32 * (Y + RESULT - ROOM))


def inputs(rnd, r):
    if r % 2 == 0:
        if not signal:
            signal.extend(a_signal(rnd, r))
        return signal.pop(0)
    half = lambda: rnd.choice(EDGE) if rnd.random() < (1 if r % 3 == 0 else 0.2) else rnd.getrandbits(16)
    return half() | half() << 16


check(32 * (Y + RESULT), slice(32 * Y, None), slice(0, 32 * ROOM), wanted, "the filtered samples' correlation", inputs=inputs)
