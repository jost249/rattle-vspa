"""Wakes the images of the wake-up stub on the simulator, as an M4 would (docs/STARTUP.md).

    python3 run.py BUILD

wake: every request is answered once, `sp` is the start of the stack at each wake-up although the program leaves another one, a go
without a request changes nothing, and no request is lost that comes with its go at any time during the run.
nosp (the stub without setting `sp`): `sp` has to creep. nogo (without clearing `host_go`): the core has to start again and again.
"""
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "program"))
import simulator  # noqa: E402

REQUESTS, OFFSETS = 300, 400
REQUEST, X, RESULT, STATUS, ANSWER, WAKES, RUNS, SP = 0, 1, 4, 5, 6, 8, 9, 10


def spec(x):
    return sum(16 * (x + k) + 120 for k in range(6)) & 0xFFFFFFFF


def drive(elf):
    m = simulator.Model()
    entry, symbols = m.load_elf(str(elf))
    block = symbols["_g_b"]
    stack = symbols["_rattle_stack"] // 2

    def rd(i):
        return int(m.read_words(block + 4 * i, 1)[0])

    def wr(i, v):
        m.write_words(block + 4 * i, [v])

    def run(steps):
        for _ in range(steps):
            if m.run(256):
                sys.exit(f"{elf.name}: the simulator stopped: {m.terminal[-1:]}")

    def ask(r):
        wr(X, 77 * r)
        wr(REQUEST, r)
        m.write_reg(2, 1)

    if entry != 0:
        sys.exit(f"{elf.name}: the entry is {entry:#x}, not 0")
    m.write_words(block, [0] * 16)
    m.boot(entry)
    run(40)
    first, sps = rd(WAKES), {rd(SP)}
    for r in range(1, REQUESTS + 1):
        ask(r)
        run(8)
        if (rd(ANSWER), rd(STATUS), rd(RESULT)) != (r, 1, spec(77 * r)):
            sys.exit(f"{elf.name}: request {r}: answer {rd(ANSWER)}, status {rd(STATUS)}, result {rd(RESULT):#x}")
        sps.add(rd(SP))
    wakes, runs = rd(WAKES) - first, rd(RUNS)
    for _ in range(20):
        m.write_reg(2, 1)
        run(8)
    empty = rd(RUNS) == runs and rd(ANSWER) == REQUESTS
    lost = 0
    for k in range(OFFSETS):
        r = REQUESTS + 1 + 2 * k
        ask(r)
        m.run(2 * k)
        ask(r + 1)
        run(12)
        lost += (rd(ANSWER), rd(RESULT)) != (r + 1, spec(77 * (r + 1)))
    print(f"{elf.name}: {REQUESTS} requests, {wakes} wake-ups, {runs} runs, {len(sps)} values of sp; "
          f"empty go harmless: {empty}; lost of {OFFSETS}: {lost}")
    return first == 1 and wakes == REQUESTS, runs == REQUESTS and empty and lost == 0, sps == {stack}


build = pathlib.Path(sys.argv[1])
want = {"wake": (True, True, True), "nosp": (True, True, False), "nogo": (False, True, True)}
bad = [name for name, w in want.items() if drive(build / (name + ".elf")) != w]
print("wake: " + ("ok, and both negative controls fail as they should" if not bad else "FAILED: " + ", ".join(bad)))
sys.exit(bool(bad))
