"""What a `done` leaves for the next wake-up, on the simulator (docs/STARTUP.md).

    python3 sleep.py BUILD

Each image runs twice, once for the reset and once for a go. Between the two it either sleeps (`done`) or jumps back to its start:
the memory has to be the same at the end. The first run leaves an AU result k bundles old, S modes and precisions; the second
writes that result to memory, then multiplies with the modes it found. Then: no bundle behind a `done` runs, a store of the
bundle before it arrives, and control register 4 keeps its value.
"""
import os
import pathlib
import subprocess
import sys

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "program"))
import simulator  # noqa: E402

TOOL = os.environ.get("VSPA_TOOL", "/opt/VSPA_Tools_vbeta_14_00_781")
CC = [TOOL + "/bin/fsvspacc"] + ("-arch vspa2 -au_count 16 -core_type sp -DVSPA2 -O3 -Os -opt=noalias_by_type -ansi off --keep "
                                 f"-mvcpu -msgstyle gcc -env {TOOL} -isystem {TOOL}/include").split()
ENV = dict(os.environ, LD_LIBRARY_PATH=f"{TOOL}/lib:{TOOL}/library")
B = pathlib.Path(sys.argv[1]).resolve()
N3, N4 = ["nop"] * 3, ["nop"] * 4
MODES = ["set.creg 22, 0", "set.creg 4, 0"]


def cc(*a):
    r = subprocess.run([*CC, *a], cwd=B, env=ENV, capture_output=True, text=True)
    if r.returncode:
        sys.exit(r.stdout + r.stderr)


def image(name, first, second, pre=MODES):
    """The memory (512 words) before the go and at the end."""
    head = [*pre, "mv g0, 1", "mvip 2, g0, 1", "mv a0, _g_b", "nop", "ld g0, [a0+0]", *N3, "cmp g0, 0", "nop", "jmp.ne _L2",
            "nop", "nop", "mv g1, 1", "st [a0+0], g1", "nop"]
    text = ['    .section .init, "ax", @progbits', "    .global _start", "    .type _start, @function", "_start:"]
    text += [f"    {x};" for x in head + first] + ["_L2:"] + [f"    {x};" for x in second + ["done", "nop", "nop"]]
    (B / f"{name}.sx").write_text("\n".join(text + ["    .size _start, .-_start", ""]))
    cc("-c", name + ".sx", "-o", name + ".eln")
    cc("-nostartup-files", "-Xlnk", f"-Map {name}.map", "-mem", "w.lcf", name + ".eln", "sleepmem.eln",
       TOOL + "/lib/vspa2/librt_au16_sp.elb", "-o", name + ".elf")
    m = simulator.Model()
    entry, symbols = m.load_elf(str(B / f"{name}.elf"))
    at = symbols["_g_b"]
    m.write_words(at, [0] * 512)
    for line, v in ((1, 2.0), (2, 3.0), (3, 0.5)):
        m.write_words(at + 128 * line, [int(x) for x in (v + np.arange(32, dtype=np.float32)).view(np.uint32)])
    seen = []
    for start in (lambda: m.boot(entry), lambda: m.write_reg(2, 1)):
        start()
        for _ in range(8):
            if m.run(256):
                sys.exit(f"{name}: the simulator stopped: {m.terminal[-1:]}")
        seen.append(np.array(m.read_words(at, 512)).copy())
    return seen


(B / "sleepmem.c").write_text("__attribute__((aligned(128))) volatile unsigned int g_b[512] = {1};\n")
cc("-c", "sleepmem.c", "-o", "sleepmem.eln")
load = ["set.prec single, single, single, single, single", "set.Smode S0straight, S1straight, S2straight", "set.VRAincr rV, 0"]
for line in (1, 2, 3):
    load += [f"mv a1, _g_b+{64 * line}", "nop", "ld.laddr [a1]+1", *N3, f"ld.normal R{line - 1}"]
load += ["set.VRAptr rS0, 0", "set.VRAptr rS1, 64", "set.VRAptr rS2, 128", "set.VRAptr rV, 192", *N4]
rmad = ["rd S0; rd S1; rd S2", "nop", "nop", "rmad"]


def store(line):
    return ["wr.straight", *N4, "set.VRAptr rSt, 3", f"mv a1, _g_b+{64 * line}", *N4, "st.laddr [a1]+1", *N4]


second = store(8) + rmad + N4 + store(9)
x = np.arange(32, dtype=np.float32)
result, bad = (2 + x) * (3 + x) + (0.5 + x), 0
for conj in (False, True):
    for k in range(9):
        first = load + (["set.Smode S0straight, S1cplx_conj, S2straight"] if conj else []) + rmad + ["nop"] * k
        asleep, awake = (image("sleep_a", first + [end, "nop", "nop"], second)[1] for end in ("done", "jmp _start"))
        lines = asleep[256:320].view(np.float32).reshape(2, 32)
        ok = (asleep == awake).all() and (lines[0] == lines[1]).all() and (lines[0] == result).all() == (not conj)
        bad += not ok
stores = image("sleep_b", ["mv g1, 5", "st [a0+2], g1", "done", "st [a0+4], g1", "st [a0+6], g1"], ["nop"])
bad += any(list(s[1:4]) != [5, 0, 0] for s in stores)
flags = ["mv g1, 5", "cmp g1, 5", "nop", "nop", "add g4, g1, 1", "nop", "nop", "mv g2, 7", "mv.eq g2, 100", "nop", "st [a0+2], g2"]
for v, want in ((0, 100), (1, 7)):
    bad += image("sleep_c", [f"set.creg 4, {v}", *N4, "done", "nop", "nop"], flags, pre=MODES[:1])[1][1] != want
print(f"sleep: 18 pairs of images, the stores around a done, control register 4: {bad} wrong")
sys.exit(bool(bad))
