"""run.py ELF...: own_fill and own_look on the simulator, called from C, against the meanings that OwnFill.lean and MachLook.lean prove.
own_fill gets every place in the buffer that has room for 8 words, and all other words of the buffer have to stay.
An ELF whose name has `other` in it holds a changed kernel: there at least one call has to be wrong."""
import pathlib
import random
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "program"))
import simulator  # noqa: E402

TAB = [3, 1, 4, 15]


def calls(elf):
    rnd, fill, look = random.Random(1), 0, 0
    m = simulator.Model()
    entry, sym = m.load_elf(str(elf))
    read = lambda name, n=1: [int(w) for w in m.read_words(sym[name], n)]
    m.boot(entry)
    m.run(3000)
    places = list(range(25))
    for n, at in enumerate(places, 1):
        before = [rnd.getrandbits(32) for _ in range(32)]
        index = n % 4
        m.write_words(sym["_g_buf"], before)
        m.write_words(sym["_g_index"], [index])
        m.write_words(sym["_g_at"], [at])
        m.write_words(sym["_g_go"], [n])
        start = m.cycles()
        while read("_g_done") != [n]:
            if m.run(1) or m.cycles() - start > 20000:
                sys.exit(f"{elf.name}: no answer: {m.terminal[-1:]}")
        after = before[:at] + [5] * 8 + before[at + 8:]
        fill += read("_g_filled") == [8] and read("_g_buf", 32) == after
        look += read("_g_looked") == [TAB[index]]
    print(f"{elf.name}: own_fill {fill} of {len(places)} right, own_look {look} of {len(places)} right")
    good = fill == look == len(places)
    sys.exit(0 if good != ("other" in elf.name) else 1)


if len(sys.argv) == 2:  # one model for each process
    calls(pathlib.Path(sys.argv[1]))
codes = [subprocess.run([sys.executable, __file__, elf]).returncode for elf in sys.argv[1:]]
sys.exit(simulator.SKIPPED if simulator.SKIPPED in codes else any(codes))
