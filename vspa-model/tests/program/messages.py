"""Messages to the image of a program with one `receive` and one `complete`, on the simulator, as an M4 would send them (docs/STARTUP.md)."""
import os
import random
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import simulator  # noqa: E402
import arith as P  # noqa: E402

EDGE = [0x8000, 0x7FFF, 0x8001, 0, 1, 0xFFFF, 0x4000, 0xC000]


def single(x):
    """The half-words `x` as the unit reads them."""
    return P.ld_hfx((x & 0xFFFF).astype(np.uint16)).astype(np.uint32)


def half_word(x):
    return P.st_hfx(x).astype(np.uint32) & 0xFFFF


def check(words, result, kept, wanted, formula, messages=60, inputs=None):
    """`run.py ELF PLACE [bad]`: messages of `words` words, the first of which is the request's number. The words `result` (a slice, or a list of them) have to be `wanted(message)`,
    the words `kept` as they were, and the reply 0, 1 and the request's number. With `bad` the simulator has to find wrong words. `inputs(random, message's number)` gives a word."""
    place, size, reply = (int(x, 0) for x in sys.argv[2].split(","))
    if size != 4 * words:
        sys.exit(f"the message has {4 * words} bytes, not {size}")
    rnd = random.Random(1)
    parts = result if isinstance(result, list) else [result]
    results = lambda all_words: [w for part in parts for w in all_words[part]]

    def some(r):
        half = lambda: rnd.choice(EDGE) if rnd.random() < (1 if r % 3 == 0 else 0.2) else rnd.getrandbits(16)
        return half() | half() << 16

    m = simulator.Model()
    entry, sym = m.load_elf(sys.argv[1])
    if entry != 0 or (sym["_rattle_message"], sym["_rattle_reply"]) != (place, reply) or reply + 12 > min(sym["_rattle_stack"], 0x4000):
        sys.exit("the image has the message or the reply at another place")
    read = lambda at, n: [int(w) for w in m.read_words(at, n)]
    m.write_words(place, [0] * words)
    m.write_words(reply, [0] * 3)
    m.boot(entry)
    m.run(20000)
    right = same = early = 0
    cycles = set()
    for r in range(1, messages + 1):
        msg = [r] + [(inputs(rnd, r) if inputs else some(r)) for _ in range(words - 1)]
        want = wanted(msg)
        assert len(want) == len(results(msg))
        m.write_words(place, msg)
        m.write_reg(2, 1)
        start = m.cycles()
        while read(reply + 8, 1) != [r]:
            if m.run(1) or m.cycles() - start > 40000:
                sys.exit(f"no answer: {m.terminal[-1:]}")
        cycles.add(m.cycles() - start)
        early += m.steps_exactly and results(read(place, words)) != want
        m.run(200)
        after = read(place, words)
        right += sum(p == q for p, q in zip(results(after), want))
        same += after[kept] == msg[kept] and read(reply, 3) == [0, 1, r]
    total = len(want) * messages
    good = right == total and same == messages and early == 0
    print(f"{right} of {total} words of the results are {formula}; besides the results: inputs unchanged and the reply `done` for {same} of {messages} messages; "
          f"results not right when the reply came: {early if m.steps_exactly else 'not looked at'}; {min(cycles)} to {max(cycles)} cycles")
    if sys.argv[3:] == ["bad"]:
        sys.exit("the simulator finds nothing wrong with the changed kernel" if right == total else 0)
    sys.exit(0 if good else "WRONG")
