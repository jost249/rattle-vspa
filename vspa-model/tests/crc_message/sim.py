"""Runs an image of main.c on the simulator and compares every checksum with Python's zlib.

    python3 -I sim.py IMAGE [--wrong CASE | --cycles]

A program whose code cannot panic has no `rattle_panic` linked, so there is no `g_panicked`; the output says so. If the image has `rattle_panic`, the symbol has to be there.
--wrong: the image was built with -DWRONG=CASE, and exactly this case has to be reported. --cycles: also prints what a call takes.
The simulator is the one of tests/program/simulator.py.
"""
import pathlib
import struct
import sys
import zlib

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "program"))
import simulator  # noqa: E402

M32, WORDS, MESSAGES = 0xFFFFFFFF, 64, 4


def expected():
    x, out = 1, []
    for _ in range(MESSAGES):
        message = []
        for _ in range(WORDS):
            x ^= x << 13 & M32
            x ^= x >> 17
            x ^= x << 5 & M32
            message.append(x)
        out += [zlib.crc32(struct.pack(f"<{n}I", *message[:n])) for n in range(WORDS + 1)]
    return out


def main():
    elf, mode = sys.argv[1], sys.argv[2:]
    m = simulator.Model()
    entry, symbols = m.load_elf(elf)
    m.write_words(symbols["_t_done"], [0])
    m.boot(entry)

    def read(name, count=1):
        return [int(w) for w in m.read_words(symbols["_" + name], count)]

    for _ in range(20000):
        if m.run(256):
            sys.exit(f"{elf}: the simulator stopped: {m.terminal[-1:]}")
        if read("t_done") == [1]:
            break
    else:
        sys.exit(f"{elf}: no end")
    want = expected()
    wrong = [i for i, (a, b) in enumerate(zip(read("t_crc", len(want)), want)) if a != b]
    can_panic = "_rattle_panic" in symbols
    if can_panic and "_g_panicked" not in symbols:
        sys.exit(f"{elf}: it has rattle_panic, but no g_panicked, so nobody would see a panic")
    panicked, changed = can_panic and read("g_panicked")[0], read("t_changed")[0]
    print(f"{len(want)} cases, {len(wrong)} wrong {wrong[:5]}, {'a panic' if panicked else 'no panic' if can_panic else 'no panic possible (no rattle_panic in the image)'}, "
          f"{'C differs or the message changed' if changed else 'C agrees and the message is as before'}")
    if mode == ["--cycles"]:
        empty, rattle, c = (read("t_cycles", 3 * (WORDS + 1))[k * (WORDS + 1):][:WORDS + 1] for k in range(3))
        for n in (0, 1, 16, 64):
            print(f"{n:3} words: Rattle {rattle[n] - empty[n]:7}, C {c[n] - empty[n]:7}")
    ok = wrong == ([int(mode[1])] if mode[:1] == ["--wrong"] else []) and not panicked and not changed
    print("ok" if ok else "FAILED")
    sys.exit(not ok)


main()
