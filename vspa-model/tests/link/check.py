"""The small linker scripts/vspa_link.py (docs/ENCODING.md, "Our linker").

    python3 -I check.py VSPA_AS OUT [FOLDER...]

Links fields.sx and other.sx, which have each field that a linker fills, and gives it objects that it has to refuse. With VSPA_TOOL also: the program memory and
the data memory of both links, NXP's and ours, are the same byte for byte, here and for each FOLDER, one that tests/program made (its image.elf was linked by NXP's tools)."""
import os
import struct
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, f"{ROOT}/scripts")
import vspa_link  # noqa: E402

LIMIT = 0x3C00
START = '    .section .init, "ax", @progbits\n    .global _start\n_start:\n    done;\n    nop;\n    nop;\n'
# what has to be refused: the texts, what the message has to say, and arguments
REFUSED = {
    "no start": (["    .section .text\n    .global _f\n_f:\n    rts;\n    nop;\n    nop;\n"], "_start has to be at address 0", {}),
    "start not first": (['    .section .init, "ax", @progbits\n    nop;\n    .global _start\n_start:\n    done;\n    nop;\n    nop;\n'], "_start has to be at address 0", {}),
    "undefined": ([START + "    mv g0, _nowhere;\n"], "_nowhere is not defined", {}),
    "twice": ([START, START], "there is a second _start", {}),
    "a jump to data": ([START + "    jmp _x;\n    nop;\n    nop;\n    .section .data\n_x:\n    .word 1\n"], "a jump to _x, which is no code", {}),
    "an offset to code": ([START + "    mv g0, _start+2;\n"], "an offset to the code label _start", {}),
    "code in data": ([START + "    .section .data\n    .word _start\n"], "the address of the code _start in data", {}),
    "a byte too small": ([START + "    .section .data\n    .align 128\n_y:\n    .byte _y\n"], "does not fit into 1 bytes", {}),
    "a negative difference": ([START + "    .section .data\n_a:\n    .word 0\n_b:\n    .word _a - _b\n"], "no address of a half-word", {}),
    "too much room": ([START + "    .section .bss\n    .global _r\n_r:\n    .space 0x3000\n"], "does not fit", {}),
    "too much code": ([START + "    .section .text\n    .rept 8200\n    nop;\n    .endr\n"], "does not fit", {}),
    "tables without a place": ([START + '    .section .rattle_tables, "a", @progbits\n    .word 1\n'], "--tables has to say", {}),
    "tables too large": ([START + '    .section .rattle_tables, "a", @progbits\n    .word 1\n    .word 2\n'], "does not fit", {"tables": (0x80, 4)}),
    "no tables": ([START], "no object has a section .rattle_tables", {"tables": (0x80, 4)}),
    "code for the IPPU": ([START + "    .ippu\n    done;\n"], "only code of the VCPU", {}),
    "a common symbol": ([START + "    .comm _c, 4\n"], "weak or common", {}),
}


def memory(path):
    """What a loader writes: {(is code, address): byte}, with 0 for room. The stack is left out, which only NXP's file names. And the global symbols"""
    with open(path, "rb") as f:
        b = f.read()
    ph, sh = struct.unpack_from("<II", b, 28)
    count, size, sections = struct.unpack_from("<HHH", b, 44)
    found, names = {}, {}
    for i in range(count):
        kind, off, at, _, full, room, flags, _ = struct.unpack_from("<8I", b, ph + 32 * i)
        if kind == 1 and not (at == vspa_link.STACK and not full):
            found.update({(flags & 1, at + k): b[off + k] if k < full else 0 for k in range(room)})
    heads = [struct.unpack_from("<10I", b, sh + size * i) for i in range(sections)]
    for h in heads:
        for at in range(h[4], h[4] + h[5], 16) if h[1] == vspa_link.SYMTAB else ():
            name, value, _, how, _, _ = struct.unpack_from("<IIIBBH", b, at)
            name += heads[h[6]][4]
            if how >> 4:
                names[b[name:b.index(b"\0", name)].decode()] = value
    return found, names


def same(theirs, ours):
    (a, x), (b, y) = memory(theirs), memory(ours)
    wrong = sorted(k for k in a.keys() | b.keys() if a.get(k) != b.get(k))
    names = sorted(n for n in x.keys() & y.keys() if x[n] != y[n])
    if wrong or names:
        sys.exit(f"DIFFERENT: {ours}: {len(wrong)} bytes, the first at {wrong[:1]}, and the symbols {names}")
    return sum(k[0] for k in a), sum(1 - k[0] for k in a)


def main():
    vspa_as, out, *folders = sys.argv[1:]
    os.makedirs(out, exist_ok=True)

    def assemble(text, name):
        subprocess.run([vspa_as, "-o", f"{out}/{name}.o", text], check=True)
        return f"{out}/{name}.o"
    objects = [assemble(f"{HERE}/{n}.sx", n) for n in ("fields", "other")]
    defined = {"_rattle_stack_limit": LIMIT}
    vspa_link.link(objects, f"{out}/own.elf", f"{out}/own.map", None, defined)
    kinds = sorted({k for p in objects for _, _, k, _, _ in vspa_link.Object(p).relocations})
    print(f"linked: relocations of the types {', '.join(map(str, kinds))}")
    for name, (texts, says, more) in REFUSED.items():
        given = []
        for i, t in enumerate(texts):
            with open(f"{out}/bad{i}.sx", "w") as f:
                f.write(t)
            given.append(assemble(f"{out}/bad{i}.sx", f"bad{i}"))
        try:
            vspa_link.link(given, f"{out}/bad.elf", **more)
        except vspa_link.Refused as e:
            if says not in str(e):
                sys.exit(f"REFUSED FOR ANOTHER REASON: {name}: {e}")
        else:
            sys.exit(f"NOT REFUSED: {name}")
    print(f"refused: {', '.join(REFUSED)}")
    tool = os.environ.get("VSPA_TOOL")
    if not tool:
        print("no VSPA_TOOL: not compared with NXP's linker")
        return
    env = dict(os.environ, LD_LIBRARY_PATH=f"{tool}/lib:{tool}/library:" + os.environ.get("LD_LIBRARY_PATH", ""))
    cc = [f"{tool}/bin/fsvspacc", "-arch", "vspa2", "-au_count", "16", "-core_type", "sp", "-DVSPA2", "-msgstyle", "gcc", "-env", tool]
    with open(f"{tool}/etc/LA9310/lcf/la9310_sp.lcf") as f, open(f"{out}/own.lcf", "w") as g:
        g.write(f.read() + f"\n_rattle_stack = __stack; _rattle_stack_limit = {LIMIT:#x};\n")
    for n in ("fields", "other"):
        subprocess.run([*cc, "-c", f"{HERE}/{n}.sx", "-o", f"{n}.eln"], cwd=out, env=env, check=True)
    subprocess.run([*cc, "-nostartup-files", "-mem", "own.lcf", "fields.eln", "other.eln", "-o", "nxp.elf"], cwd=out, env=env, check=True)
    print("the same memory as NXP's link: %d bytes of code, %d of data" % same(f"{out}/nxp.elf", f"{out}/own.elf"))
    for folder in folders:
        with open(f"{folder}/main.sx.tables") as f:
            line = f.readline()
        tables = vspa_link.pair(line.split(": ")[1]) if line else None
        with open(f"{folder}/image.lcf") as f:
            limit = 2 * int(f.read().split("_rattle_stack_limit = 2 * ")[1].split(";")[0], 0)
        names = ["stub", "main", *(["tables"] if tables else []), "room", *sorted(n[:-3] for n in os.listdir(folder) if n.startswith("kernel") and n.endswith(".sx"))]
        vspa_link.link([assemble(f"{folder}/{n}.sx", n) for n in names], f"{out}/image.elf", None, tables, {"_rattle_stack_limit": limit})
        print("the same memory as NXP's link: %d bytes of code, %d of data: " % same(f"{folder}/image.elf", f"{out}/image.elf") + folder)


main()
