"""The arithmetic of the VSPA2's units on bit patterns, for the tests: a second way to the result, beside Lean's (VspaModel/Arith).

Numbers are Python integers, so every step is exact until it is rounded. Rules:
- a binary32 input with exponent 0 is a signed zero; one with exponent 255 is a finite number, there is no infinity and no NaN;
- a result is cut toward zero to 24 bits; below 2^-126 it is a zero with its sign, from 2^128 on it is 0x7f800000 with its sign;
- a sum that is zero is +0, unless both terms are -0;
- `smad` cuts the product before the sum; `sadd(a, b)` is `smad(a, 1, b)`; `cmad` cuts each product and each sum;
- half_fixed is a sign and 15 bits of fraction; storing cuts toward zero, stops at 0x7fff and keeps the sign of a zero.
"""
import numpy as np

ONE, NEG0 = 0x3F800000, 0x80000000
# A number is (sign, magnitude) with the magnitude in units of 2^-298, the smallest product of two inputs.
UNIT = 298


def number(bits):
    e = bits >> 23 & 0xFF
    return bits >> 31, ((bits & 0x7FFFFF | 0x800000) << (e - 150 + UNIT) if e else 0)


def bits(x):
    s, m = x
    e = m.bit_length() - 1 - UNIT
    if e < -126:
        return s << 31
    if e >= 128:
        return s << 31 | 0x7F800000
    return s << 31 | (e + 127) << 23 | m >> (m.bit_length() - 24) & 0x7FFFFF


def cut(x):
    return number(bits(x))


def times(x, y):
    """Exact: both are multiples of 2^-149."""
    return x[0] ^ y[0], (x[1] >> (UNIT - 149)) * (y[1] >> (UNIT - 149))


def plus(x, y):
    v = (-x[1] if x[0] else x[1]) + (-y[1] if y[0] else y[1])
    if v == 0:
        return int(x == y == (1, 0)), 0
    return int(v < 0), abs(v)


def smad1(a, b, c):
    return bits(plus(number(c), cut(times(number(a), number(b)))))


def cmad1(ar, ai, br, bi, cr, ci):
    ar, ai, br, bi, cr, ci = map(number, (ar, ai, br, bi, cr, ci))
    two = lambda p, q, r, s: cut(plus(cut(times(p, q)), cut(times(r, s))))
    return bits(plus(cr, two(ar, br, (ai[0] ^ 1, ai[1]), bi))), bits(plus(ci, two(ar, bi, ai, br)))


def store1(a):
    s, m = number(a)
    return s << 15 | min(m >> (UNIT - 15), 0x7FFF)


def each(f, *arrays):
    return [f(*(int(v) for v in t)) for t in zip(*np.broadcast_arrays(*arrays), strict=True)]


def smul(a, b):
    return np.array(each(lambda x, y: bits(times(number(x), number(y))), a, b), np.uint32)


def smad(a, b, c):
    return np.array(each(smad1, a, b, c), np.uint32)


def sadd(a, b):
    return smad(a, ONE, b)


def cmad(ar, ai, br, bi, cr, ci):
    both = each(cmad1, ar, ai, br, bi, cr, ci)
    return tuple(np.array([z[i] for z in both], np.uint32) for i in (0, 1))


def st_hfx(a):
    return np.array(each(store1, a), np.uint16)


def ld_hfx(h):
    return np.array(each(lambda x: bits((x >> 15, (x & 0x7FFF) << (UNIT - 15))), h), np.uint32)
