"""run.py ELF PLACE [bad]: messages to rattle/symbol_message on the simulator (tests/program/messages.py). The answer has to be y = conj(h) * (conj(s) * x) in the arithmetic of
the unit (tests/program/arith.py), and all lines before those for the values in between have to be as they were."""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../program"))
from messages import P, check, half_word, single  # noqa: E402

SYMBOL, ROOM = 8, 12
X, S, H, CLEAR, Y = 1, 1 + ROOM, 1 + 2 * ROOM, 1 + 3 * ROOM, 1 + 4 * ROOM


def conj_mul(a, b):
    a, b = np.array(a, dtype=np.uint32), np.array(b, dtype=np.uint32)
    ar, ai, br, bi = single(a), single(a >> 16), single(b), single(b >> 16)
    half = lambda p, q, r, s: half_word(P.sadd(np.zeros_like(ar), P.sadd(P.smul(p, q), P.smul(r, s))))
    return (half(ar, br, ai, bi) | half(ai ^ np.uint32(0x80000000), br, ar, bi) << np.uint32(16)).tolist()


def wanted(msg):
    part = lambda at: msg[32 * at:32 * (at + SYMBOL)]
    return conj_mul(part(H), conj_mul(part(S), part(X)))


check(32 * (Y + SYMBOL), slice(32 * Y, None), slice(0, 32 * CLEAR), wanted, "conj(h) * (conj(s) * x)")
