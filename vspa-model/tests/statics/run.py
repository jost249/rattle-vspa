"""run.py BUILD: the functions of rattle/milestone_statics on the simulator, against the same arithmetic in Python (tests/statics/Makefile)."""
import pathlib
import random
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "program"))
import simulator  # noqa: E402

M = 0xFFFFFFFF
CASES = 60
WORDS = [1, 4, 9, 16, 25, 36, 49, 64, 0x80000000, 100, M, 144, 169, 196, 225, 256]
TAPS = [-1, 3, -300, 20000, 32767, -32768, 17, -5]
GAINS = [1, 65535, 32768, 7, 300]
SIGNED = [-7, 2147483647, -2147483648, 0]


def filter_(a, b):
    s = sum((a * i + b & 0x7FFF) * t for i, t in enumerate(TAPS))
    return s * 3 & 0x7FFFFFFF


def checked(a, b):
    if a & 7 > 3:
        return None  # a panic
    return b ^ 0x9E3779B9 if SIGNED[a & 7] < 0 else b


def passed(a, b):
    own = [0] * 16
    own[b & 15] = a
    return WORDS[b & 15] + own[a & 15] & M


FUNCTIONS = {
    "word": lambda a, b: WORDS[a & 15] ^ b,
    "filter": filter_,
    "gain": lambda a, b: a * GAINS[min(b & 7, 4)] + 65535 & M,
    "checked": checked,
    "passed": passed,
    "lines": lambda a, b: (0xC0DE if a & 1 else 3) * b + 0x5A5A0001 & M,
}


def calls(elf, want):
    m = simulator.Model()
    entry, sym = m.load_elf(str(elf))

    def read(name):
        return int(m.read_words(sym["_" + name], 1)[0])

    m.boot(entry)
    m.run(3000)
    rnd = random.Random(5)
    panics = 0
    for n in range(1, CASES + 1):
        a = n - 1 if n <= 32 else rnd.getrandbits(32)
        b = (n - 1) * 0x01010101 & M if n % 3 else rnd.getrandbits(32)
        for name, value in (("g_a", a), ("g_b", b), ("g_panicked", 0), ("g_go", n)):
            if "_" + name in sym:
                m.write_words(sym["_" + name], [value])
        start = m.cycles()
        while read("g_done") != n:
            if m.run(16) or m.cycles() - start > 40000:
                return f"no answer: {m.terminal[-1:]}"
        w = want(a, b)
        panicked = read("g_panicked") if "_g_panicked" in sym else 0
        panics += w is None
        if panicked != (w is None) or (w is not None and read("g_result") != w):
            return f"{a:#x}, {b:#x}: {read('g_result'):#x}, panicked {panicked}, expected {w if w is None else hex(w)}"
    return f"{CASES} calls right, {panics} of them panics"


at = pathlib.Path(sys.argv[1])
if at.suffix == ".elf":  # one model for each process
    print(calls(at, FUNCTIONS[at.stem]))
    sys.exit(0)
bad = 0
for name in FUNCTIONS:
    r = subprocess.run([sys.executable, "-I", __file__, str(at / f"{name}.elf")], capture_output=True, text=True)
    simulator.pass_on(r)
    said = (r.stdout + r.stderr).strip()
    bad += " calls right" not in said or (name == "checked") == (" 0 of them" in said)
    print(f"{name}: {said}")
print(f"statics: {len(FUNCTIONS)} programs, {bad} not as expected {simulator.on()}")
sys.exit(bad != 0)
