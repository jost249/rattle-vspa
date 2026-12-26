"""run.py BUILD: `twice` with and without the entry stub on the simulator, called from C, on random lines."""
import pathlib
import random
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "program"))
import simulator  # noqa: E402

LINES = 40


def calls(elf):
    """Checks the results, and counts the cycles from the request to the answer."""
    rnd, good, cycles = random.Random(1), 0, []
    m = simulator.Model()
    entry, sym = m.load_elf(str(elf))
    read = lambda name: int(m.read_words(sym[name], 1)[0])
    m.boot(entry)
    m.run(3000)
    for n in range(1, LINES + 1):
        line = [rnd.getrandbits(32) for _ in range(32)]
        m.write_words(sym["_g_line"], line)
        m.write_words(sym["_g_go"], [n])
        start = m.cycles()
        while read("_g_done") != n:
            if m.run(1) or m.cycles() - start > 20000:
                sys.exit(f"{elf.name}: no answer: {m.terminal[-1:]}")
        cycles.append(m.cycles() - start)
        # the kernel gives twice the sum of the low 15 bits; `twice` adds two of these
        good += read("_g_result") == 4 * sum(w & 0x7FFF for w in line) % 2**32 and ("_g_panicked" not in sym or read("_g_panicked") == 0)
    print(f"{elf.name}: {good} of {LINES} right, {min(cycles)} to {max(cycles)} cycles with C's loop around the call")
    sys.exit(0 if good == LINES else 1)


at = pathlib.Path(sys.argv[1])
if at.suffix == ".elf":  # one model for each process
    calls(at)
out = [subprocess.run([sys.executable, __file__, str(at / f"{n}.elf")], capture_output=True, text=True) for n in ("direct", "stub")]
for r in out:
    simulator.pass_on(r)
if any(r.returncode for r in out):
    print("".join(r.stdout + r.stderr for r in out), end="")
    sys.exit(1)
print("".join(r.stdout for r in out), end="")
c, d = [int(r.stdout.split(" right, ")[1].split()[0]) for r in out]
print(f"without the stub: {d - c} cycles less {simulator.on()}")
sys.exit(not c < d)
