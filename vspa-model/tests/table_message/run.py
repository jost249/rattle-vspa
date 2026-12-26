"""run.py ELF PLACE: messages to rattle/table_message on the simulator (tests/program/messages.py). The last line of the answer has to be 16 copies of the sum of
conj(COEFFICIENTS[i]) * b[i] over 512 values, in the arithmetic of the unit (tests/program/arith.py), its first word mixed with a word of MARKS."""
import os
import re
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../program"))
from messages import P, check, single  # noqa: E402

USED = 16
INPUTS = 1 + USED + 3
SOURCE = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../rattle/table_message/src/main.rt")).read()
COEFFICIENTS = [int(w, 16) for w in re.findall(r"Line \{ words: \[(0x[0-9a-f]+); 32\] \}", SOURCE)]
MARKS = [int(w, 16) for w in re.search(r"MARKS: \[u32; 8\] = \[(.*)\]", SOURCE)[1].split(", ")]


def wanted(msg):
    # 16 sums, each over every 16th value; then those are added up one after the other
    a = np.repeat(np.array(COEFFICIENTS[:USED], dtype=np.uint32), 2)[:, None] * np.ones(16, dtype=np.uint32)
    b = np.array(msg[32:32 * (1 + USED)], dtype=np.uint32).reshape(-1, 16)
    minus, one, zero = np.uint32(0x80000000), np.array([0x3F800000], dtype=np.uint32), np.zeros(1, dtype=np.uint32)
    add = lambda acc, w, x, y, z: P.sadd(acc, P.sadd(P.smul(w, x), P.smul(y, z)))
    re = im = np.zeros(16, dtype=np.uint32)
    for x, y in zip(a, b):
        ar, ai, br, bi = (single(w >> np.uint32(s)) for w in (x, y) for s in (0, 16))
        re, im = add(re, ar, br, ai, bi), add(im, ai ^ minus, br, ar, bi)
    r = i = zero
    for k in range(16):
        x, y = re[k:k + 1], im[k:k + 1]
        r, i = add(r, x, one, y ^ minus, zero), add(i, y, one, x, zero)
    out = [int(r[0]), int(i[0])] * 16
    out[0] ^= MARKS[msg[0] & 7]
    return out


if __name__ == "__main__":
    check(32 * (INPUTS + 1), slice(32 * INPUTS, None), slice(0, 32 * INPUTS), wanted, "the sum's")
