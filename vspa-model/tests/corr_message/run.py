"""run.py ELF PLACE [bad]: messages to rattle/corr_message on the simulator (tests/program/messages.py). Sample j of the answer has to be the sum of conj(s[k]) * x[j + k], k < 32,
in the arithmetic of the unit (tests/program/arith.py), and all other lines have to be as they were."""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../program"))
from messages import P, check, half_word, single  # noqa: E402

RESULT = 16
SAMPLES = RESULT + 2
INPUTS = 1 + SAMPLES + 1


def wanted(msg):
    x, s = (np.array(msg[32 * a:32 * b], dtype=np.uint32) for a, b in ((1, 1 + SAMPLES), (1 + SAMPLES, INPUTS)))
    n, minus = 32 * RESULT, np.uint32(0x80000000)
    part = lambda w, p: single(w >> np.uint32(16 * p))
    re = im = np.zeros(n, dtype=np.uint32)
    for k in range(32):
        sr, si = (np.broadcast_to(part(s[k:k + 1], p), (n,)) for p in (0, 1))
        xr, xi = (part(x[k:k + n], p) for p in (0, 1))
        re = P.sadd(re, P.sadd(P.smul(sr, xr), P.smul(si, xi)))
        im = P.sadd(im, P.sadd(P.smul(si ^ minus, xr), P.smul(sr, xi)))
    return (half_word(re) | half_word(im) << np.uint32(16)).tolist()


check(32 * (INPUTS + RESULT), slice(32 * INPUTS, None), slice(0, 32 * INPUTS), wanted, "the correlation's")
