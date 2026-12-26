"""The hardware return stack after sleeps, on the simulator (docs/STARTUP.md, "What stays a premise", point 1).

    python3 -I sleep_calls.py BUILD

At each wake-up the program makes 16 nested calls, as many as the
stack has entries, and each level changes a number after its return. So the number is wrong, or the run does not end, if a sleep left an entry too many
or a return goes to the wrong place. (A stack that wraps round without an error would hide an entry too many; then it does no harm either.)
"""
import os
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "program"))
TOOL = os.environ.get("VSPA_TOOL", "/opt/VSPA_Tools_vbeta_14_00_781")
CC = [TOOL + "/bin/fsvspacc"] + ("-arch vspa2 -au_count 16 -core_type sp -DVSPA2 -O3 -Os -opt=noalias_by_type -ansi off --keep "
                                 f"-mvcpu -msgstyle gcc -env {TOOL} -isystem {TOOL}/include").split()
ENV = dict(os.environ, LD_LIBRARY_PATH=f"{TOOL}/lib:{TOOL}/library")
B = pathlib.Path(sys.argv[1]).resolve()
DEPTH, ROUNDS = 16, 40


def text(depth=DEPTH):
    t = ['    .section .init, "ax", @progbits', "    .global _start", "    .type _start, @function", "_start:"]
    say = lambda *xs: t.extend(f"    {x};" for x in xs)
    # g_c: the number, and the wake-ups so far
    say("set.creg 22, 0", "set.creg 4, 0", "mv g0, 1", "mvip 2, g0, 1", "mv a0, _g_c", "nop", "ld g2, [a0+2]", "mv g1, 1", "nop", "nop", "nop",
        "jsr _D1", "nop", "nop", "add g2, g2, 1", "nop", "st [a0+0], g1", "st [a0+2], g2", "nop", "done", "nop", "nop")
    for d in range(1, depth + 1):
        t.append(f"_D{d}:")
        say(*([f"jsr _D{d + 1}", "nop", "nop"] if d < depth else []), "add g1, g1, g1", "nop", f"add g1, g1, {d}", "nop", "rts", "nop", "nop")
    return "\n".join(t + ["    .size _start, .-_start", ""])


def number(depth=DEPTH):
    n = 1
    for d in range(depth, 0, -1):
        n = (2 * n + d) % 2 ** 32
    return n


def cc(*a):
    r = subprocess.run([*CC, *a], cwd=B, env=ENV, capture_output=True, text=True)
    if r.returncode:
        sys.exit(r.stdout + r.stderr)


def build():
    (B / "sleep_calls.sx").write_text(text())
    (B / "sleep_calls_mem.c").write_text("__attribute__((aligned(128))) volatile unsigned int g_c[32] = {1};\n")
    cc("-c", "sleep_calls.sx", "-o", "sleep_calls.eln")
    cc("-c", "sleep_calls_mem.c", "-o", "sleep_calls_mem.eln")
    cc("-nostartup-files", "-Xlnk", "-Map sleep_calls.map", "-mem", "w.lcf", "sleep_calls.eln", "sleep_calls_mem.eln",
       TOOL + "/lib/vspa2/librt_au16_sp.elb", "-o", "sleep_calls.elf")


def main():
    build()
    import simulator
    m = simulator.Model()
    entry, sym = m.load_elf(str(B / "sleep_calls.elf"))
    if entry != 0:
        sys.exit("the entry is not 0")
    c, bad = sym["_g_c"], 0
    m.write_words(c, [0, 0])
    for i in range(1, ROUNDS + 1):
        m.write_words(c, [0])
        if i == 1:
            m.boot(entry)
        else:
            m.write_reg(2, 1)
        if m.run(4096):
            sys.exit(f"round {i}: the simulator stopped: {m.terminal[-1:]}")
        got = [int(w) for w in m.read_words(c, 2)]
        if got != [number(), i]:
            print(f"round {i}: {got}, not {[number(), i]}")
            bad += 1
    print(f"return stack on the simulator: {ROUNDS} wake-ups with {DEPTH} nested calls: {bad} wrong")
    sys.exit(bool(bad))


main()
