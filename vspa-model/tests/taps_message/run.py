"""run.py ELF PLACE [bad]: messages to rattle/taps_message on the simulator (tests/program/messages.py). Sample j of the answer has to be the sum of tap[k] * x[j + k], k < 25,
in the arithmetic of the unit (tests/program/arith.py), and all other lines have to be as they were."""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../program"))
from messages import P, check, half_word, single  # noqa: E402

RESULT = 16
SAMPLES = RESULT + 3
INPUTS = 1 + SAMPLES + 1


def wanted(msg):
    x, h = (np.array(msg[32 * a:32 * b], dtype=np.uint32) for a, b in ((1, 1 + SAMPLES), (1 + SAMPLES, INPUTS)))
    n, out = 32 * RESULT, 0
    for part in (0, 16):
        acc = np.zeros(n, dtype=np.uint32)
        for k in range(25):
            tap = single(h[k // 2:k // 2 + 1] >> np.uint32(16 * (k % 2)))
            acc = P.smad(np.broadcast_to(tap, (n,)), single(x[k:k + n] >> np.uint32(part)), acc)
        out = out | half_word(acc) << np.uint32(part)
    return out.tolist()


check(32 * (INPUTS + RESULT), slice(32 * INPUTS, None), slice(0, 32 * INPUTS), wanted, "the filter's")
