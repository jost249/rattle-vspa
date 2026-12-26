"""run.py BUILD: leaves called from C on the simulator, with words of C in every register that a function has to give back (tests/leaf/Makefile)."""
import pathlib
import random
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "program"))
import simulator  # noqa: E402

ROUNDS = 24
KEPT = [f"g{i}" for i in range(8, 12)] + [f"a{i}" for i in range(12, 20)]
BIG = 2**32


def copy_lines(x, words):
    """Two samples a word; a sample -0, 0x8000, becomes 0."""
    def flushed(h):
        return 0 if h == 0x8000 else h
    return [flushed(w >> 16) << 16 | flushed(w & 0xFFFF) for w in x[:words]] + [0] * (64 - words)


def calls(elf, panics):
    """One line for each kind of fault, none if all is right."""
    rnd, faults = random.Random(7), set()
    m = simulator.Model()
    entry, sym = m.load_elf(str(elf))

    def read(name, n=1):
        return [int(w) for w in m.read_words(sym["_" + name], n)]

    m.boot(entry)
    m.run(3000)
    hit = 0
    for n in range(1, ROUNDS + 1):
        x = [rnd.choice([rnd.getrandbits(16), 0x8000]) << 16 | rnd.choice([rnd.getrandbits(16), 0x8000]) for _ in range(64)]
        too_many = panics and n % 2 == 0  # 32 * lines beyond 32 bits: a panic before the first word
        lines = rnd.randrange(2**27, 2**32) if too_many else n % 3
        words = 0 if too_many else 32 * lines
        give = [rnd.getrandbits(32) for _ in KEPT]
        for name, value in (("g_x", x), ("g_y", [0] * 64), ("g_give", give), ("g_got", [0] * 14), ("g_panicked", [0]), ("g_n", [lines]), ("g_nx", [words]), ("g_ny", [words]), ("g_go", [n])):
            if "_" + name in sym:  # the linker leaves out g_panicked if nothing calls rattle_panic
                m.write_words(sym["_" + name], value)
        start = m.cycles()
        while read("g_done") != [n]:
            if m.run(16) or m.cycles() - start > 40000:
                return {f"no answer: {m.terminal[-1:]}"}
        got = read("g_got", 14)
        faults |= {f"{r} does not come back" for r, a, b in zip(KEPT, give, got) if a != b}
        if got[12] != got[13]:
            faults.add("sp does not come back")
        if (read("g_panicked") if "_g_panicked" in sym else [0]) != [int(too_many)]:
            faults.add("g_panicked is wrong")
        hit += too_many
        if read("g_x", 64) != x or read("g_y", 64) != copy_lines(x, words):
            faults.add("the memory is wrong")
    if panics and not hit:
        faults.add("no panic was tried")
    return faults


LEAVES = ["park", "stub", "panic", "lost"]
at = pathlib.Path(sys.argv[1])
if at.suffix == ".elf":  # one model for each process
    print("; ".join(sorted(calls(at, at.stem == "panic"))))
    sys.exit(0)
bad = 0
for name in LEAVES:
    r = subprocess.run([sys.executable, "-I", __file__, str(at / f"{name}.elf")], capture_output=True, text=True)
    simulator.pass_on(r)
    said = (r.stdout + r.stderr).replace(simulator.on(), "").strip()
    # `lost` is `park` without the op that brings g9 back
    good = r.returncode == 0 and said == ("g9 does not come back" if name == "lost" else "")
    bad += not good
    print(f"{name}: {said or 'all right'}{'' if good else '  <-- NOT EXPECTED'}")
print(f"leaf: {len(LEAVES)} programs, {ROUNDS} calls each, {bad} not as expected {simulator.on()}")
sys.exit(bad != 0)
