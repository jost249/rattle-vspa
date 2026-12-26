"""Runs the image of docs/FROM_RATTLE.md on the simulator and reads what main.c counted.

    python3 -I tests/from_rattle/sim.py work/firmware.elf [--wrong CASE]

The simulator is the one of tests/program/simulator.py. `t_sum` is a checksum of all
results; it is computed here once more in Python, so an image that calls nothing does not pass.
--wrong: the image was built with -DWRONG=CASE, and exactly this case has to be reported.
"""
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "program"))
import simulator  # noqa: E402

M32 = 0xFFFFFFFF
EDGE = [0, 1, 0x7FFFFFFF, 0x80000000, M32]
MARK, RANDOM = 0xA5A5A5A5, 400


def inputs():
    for a in EDGE:
        for key in EDGE:
            yield [a] * 16, key
    x = 1
    for _ in range(RANDOM):
        words = []
        for _ in range(17):
            x ^= x << 13 & M32
            x ^= x >> 17
            x ^= x << 5 & M32
            words.append(x)
        yield words[:16], words[16]


def checksum():
    s = 0
    for line, key in inputs():
        out = [w ^ key for w in line]
        for w in [MARK, *out, MARK, sum(w & 1 for w in out)]:
            s = (s << 1 & M32 | s >> 31) ^ w
    return s


def main():
    elf = sys.argv[1]
    wrong = int(sys.argv[3]) if sys.argv[2:3] == ["--wrong"] else None
    m = simulator.Model()
    entry, symbols = m.load_elf(elf)
    at = {n: symbols["_t_" + n] for n in ("done", "cases", "wrong", "first", "sum")}
    at["panicked"] = symbols["_g_panicked"]
    m.write_words(at["done"], [0])
    m.boot(entry)

    def read(n):
        return int(m.read_words(at[n], 1)[0])

    for _ in range(4000):
        if m.run(256):
            sys.exit(f"{elf}: the simulator stopped: {m.terminal[-1:]}")
        if read("done") == 1:
            break
    else:
        sys.exit(f"{elf}: no end, {read('cases')} cases done")
    r = {n: read(n) for n in at}
    print(f"{r['cases']} cases, {r['wrong']} wrong, {'a panic' if r['panicked'] else 'no panic'}, checksum {r['sum']:#010x}")
    ok = r["cases"] == len(EDGE) ** 2 + RANDOM and r["panicked"] == 0 and r["sum"] == checksum()
    if wrong is None:
        ok = ok and r["wrong"] == 0
    else:
        ok = ok and (r["wrong"], r["first"]) == (1, wrong)
    print("ok" if ok else f"FAILED: {r}, checksum expected {checksum():#010x}")
    sys.exit(not ok)


main()
