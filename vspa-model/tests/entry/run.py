"""Sends messages to the program of tests/entry on the simulator, as an M4 would (docs/STARTUP.md).

    python3 run.py BUILD

entry: random messages, good and bad. The reply has to be the one of the specification, the message has to hold what the program's contract says,
and in the first cycle in which `answer` is the request all of that has to be in memory.
order (`complete` stores `answer` first): the last test has to fail. panic (`rattle_panic` in the place of `main`): status 3, message untouched.
"""
import pathlib
import random
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "program"))
import simulator  # noqa: E402

LINES, MESSAGES = 65, 300
WINDOW = 0x4000  # the M4 sees no data memory beyond
WORDS = 32 * LINES
place = re.search(r"message is at byte address (\d+), the reply at (\d+)", (HERE / "stub.sx").read_text())
MESSAGE, REPLY = int(place[1]), int(place[2])


def spec(m):
    """`run` of the Rattle program: status and message after it."""
    _, y, x, n = m[:4]
    if n > LINES or y == 0 or x == 0 or y > LINES - n or x > LINES - n or not (x + n <= y or y + n <= x):
        return 2, m
    m = list(m)
    m[32 * y:32 * (y + n)] = m[32 * x:32 * (x + n)]
    return 1, m


def request(rnd, r):
    """Mostly small numbers around the borders, and now and then any word."""
    f = lambda: rnd.choice([rnd.randrange(0, LINES + 2), rnd.randrange(0, LINES + 2), rnd.randrange(1, 9), rnd.getrandbits(32)])
    n = rnd.choice([0, 1, 2, rnd.randrange(0, 34), f()])
    return [r, f(), f(), n] + [rnd.getrandbits(32) for _ in range(WORDS - 4)]


def drive(elf, panic=False):
    rnd = random.Random(1)
    m = simulator.Model()
    entry, sym = m.load_elf(str(elf))
    if entry != 0:
        sys.exit(f"{elf.name}: the entry is {entry:#x}, not 0")
    if not (sym["__end"] <= MESSAGE and max(MESSAGE + 4 * WORDS, REPLY + 12) <= min(sym["_rattle_stack"], WINDOW)):
        sys.exit(f"{elf.name}: message and reply are not between the data and the stack, below {WINDOW:#x}")
    read = lambda at, n: [int(w) for w in m.read_words(at, n)]
    m.write_words(MESSAGE, [0] * WORDS)
    m.write_words(REPLY, [0] * 3)
    m.boot(entry)
    m.run(20000)
    good, early, copies, most = 0, 0, 0, 0
    for r in range(1, MESSAGES + 1):
        msg = request(rnd, r)
        m.write_words(MESSAGE, msg)
        result = read(REPLY, 1)[0] if panic else 0
        m.write_reg(2, 1)
        start = m.cycles()
        while read(REPLY + 8, 1) != [r]:
            if m.run(1) or m.cycles() - start > 40000:
                sys.exit(f"{elf.name}: no answer to {msg[:4]}: {m.terminal[-1:]}")
        cycles = m.cycles() - start
        status, after = (3, msg) if panic else spec(msg)
        want = [result, status, r]
        early += m.steps_exactly and (read(REPLY, 3) != want or read(MESSAGE, WORDS) != after)
        m.run(200)
        good += read(REPLY, 3) == want and read(MESSAGE, WORDS) == after
        copies += status == 1
        most = max(most, cycles)
    print(f"{elf.name}: {MESSAGES} messages, {copies} of them copies, {good} right; reply not whole when `answer` came: {early}; "
          f"at most {most} cycles")
    global exactly
    exactly = m.steps_exactly
    return good == MESSAGES and (panic or 50 < copies < MESSAGES - 50), early == 0


build = pathlib.Path(sys.argv[1])
exactly = True
bad = []
for n, want, panic in [("entry", (True, True), False), ("order", (True, False), False), ("panic", (True, True), True)]:
    found = drive(build / f"{n}.elf", panic)
    if n == "order" and not exactly:  # nobody can see the moment of the answer
        found = want if found[0] else found
    if found != want:
        bad.append(n)
control = "the negative control fails as it should" if exactly else "the moment of the answer was not looked at, so the negative control says nothing"
print("entry: " + (f"ok, and {control}" if not bad else "FAILED: " + ", ".join(bad)))
sys.exit(bool(bad))
