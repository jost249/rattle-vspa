# SPDX-License-Identifier: Apache-2.0
"""A program around a kernel without NXP's tools: what a run.c of this folder says, as text for our assembler.

    python3 -I start.py run.c [-DNAME=VALUE]... > start.sx

The C preprocessor (CC, or gcc) reads the file first. Then it has to have the one form that the files here have, and everything else is refused:
- buffers `u32 g_x[SIZE] __attribute__((aligned(128)))`, and single words `volatile u32 g_n = 1u, …`, with g_go and g_done among them;
- one call in the loop of `main`, which waits until g_go changes, calls the kernel and then copies g_go to g_done. Its arguments are buffers, a place in
  one (`&g_y[32]`) or single words. Pointers go to a0, a1, … and numbers to g0, g1, …, as C passes them.
What it writes has the same names, so the same run.py runs it. The first value of a buffer is left out: run.py writes each before it says go."""
import os
import re
import subprocess
import sys


def refuse(why):
    sys.exit(f"start.py: {why}")


def number(text):
    """the value of a size or an index: numbers, + and *"""
    text = re.sub(r"\b(\d+)[uU]\b", r"\1", text)
    if not re.fullmatch(r"[\d\s+*()]+", text):
        refuse(f"no number: {text}")
    return eval(text, {"__builtins__": {}})                 # only digits, + and *, checked above


def read(text):
    """-> ({buffer: its words}, {word: its first value}, the kernel, its arguments)"""
    buffers, words = {}, {}
    text = " ".join(text.split())

    def take(pattern):
        nonlocal text
        found = re.findall(pattern, text)
        text = re.sub(pattern, " ", text)
        return found

    take(r"typedef unsigned int u32;")
    take(r"extern void \w+\([^()]*\);")
    for name, size in take(r"\bu32 (g_\w+)\[([^\]]*)\] __attribute__\(\(aligned\(128\)\)\) = \{1u\};"):
        buffers[name] = number(size)
    for line in take(r"\bvolatile u32 ([^;]*);"):
        for part in line.split(","):
            m = re.fullmatch(r"\s*(g_\w+) = (\d+)u\s*", part)
            if not m:
                refuse(f"no word with a first value: {part}")
            words[m[1]] = int(m[2])
    m = re.fullmatch(r"\s*void main\(void\) \{ u32 seen = 0u; for \(;;\) \{ while \(g_go == seen\) \{ ?\} seen = g_go; (\w+)\(([^;]*)\); g_done = seen; \} \}\s*", text)
    if not m:
        refuse(f"not the form of a run.c of this folder: {text.strip()[:200]}")
    if words.get("g_go") != 0 or words.get("g_done") != 0:
        refuse("g_go and g_done have to start as 0")
    return buffers, words, m[1], [a.strip() for a in m[2].split(",")]


def program(buffers, words, kernel, args):
    """the text. A pointer counts half-words, so word i of a buffer is at its name + 2 i"""
    a, g, load = 0, 0, []
    for x in args:
        m = re.fullmatch(r"(?:(g_\w+)|&(g_\w+)\[(.*)\])", x)
        name = m and (m[1] or m[2])
        if name in buffers:
            at = number(m[3]) if m[3] else 0
            load.append(f"    mv a{a}, _{name}{f' + {2 * at}' if at else ''};")
            a += 1
        elif name in words and m[1]:
            load += [f"    mv a8, _{name};", "    nop;", f"    ld g{g}, [a8];"]
            g += 1
        else:
            refuse(f"the argument {x} is neither a buffer nor a word of this file")
    if a > 4 or g > 4:
        refuse("more arguments than registers for them")
    out = [f"// The kernel {kernel} on the lines that run.py writes, called each time g_go changes. Written by kernels/start.py.",
           '    .section .init, "ax", @progbits', "    .global _start", "_start:",
           "    set.creg 22, 0;", "    set.creg 4, 0;",
           "_wait:", "    mv a8, _g_go;", "    mv a9, _g_done;", "    nop;", "    ld g8, [a8];", "    ld g9, [a9];", "    nop;", "    nop;", "    nop;",
           "    cmp g8, g9;", "    nop;", "    jmp.eq _wait;", "    nop;", "    nop;",
           *load, "    nop;", "    nop;", "    nop;", f"    jsr _{kernel};", "    nop;", "    nop;",
           "    mv a8, _g_go;", "    mv a9, _g_done;", "    nop;", "    ld g8, [a8];", "    nop;", "    nop;", "    nop;", "    nop;", "    st [a9], g8;",
           "    jmp _wait;", "    nop;", "    nop;", "    .section .data"]
    for name, value in words.items():
        out += ["    .align 4", f"    .global _{name}", f"_{name}:", f"    .long {value}"]
    out.append("    .section .bss")
    for name, size in buffers.items():
        out += ["    .align 128", f"    .global _{name}", f"_{name}:", f"    .space {4 * size}"]
    return "\n".join(out) + "\n"


def main(argv):
    if not argv or any(not x.startswith("-D") for x in argv[1:]):
        sys.exit(__doc__)
    r = subprocess.run([os.environ.get("CC") or "gcc", "-E", "-P", "-x", "c", *argv[1:], argv[0]], stdout=subprocess.PIPE, text=True)
    if r.returncode:
        refuse("the preprocessor failed")
    sys.stdout.write(program(*read(r.stdout)))


if __name__ == "__main__":
    main(sys.argv[1:])
