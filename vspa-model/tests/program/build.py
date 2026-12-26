"""From a Rattle program that gets its message from the M4 to an image, with the theorem about that image. Called by the Makefile here.

    build.py PROGRAM OUT [BAZEL=path] [MIR=folder] [ANTT=path] [UNPROVED=1] [KERNEL_SX=folder] [LIMIT=0x1e00] [TABLES=base,size] [LINKER=own|nxp]

PROGRAM is a folder of rattle/. What nobody has to write by hand:
- with BAZEL, the program's verdict and //compiler/cli/dump, which writes the MIR; without it they have to be there;
- the specialized MIR: from the source and the crates that it names, with the axioms of the program's verdict (MIR=folder takes one that is there);
- whose contracts are proved: the verdict is that of the program with all its crates, so it stands for each of them;
- PLACE: the message and the reply are two variables, which the linker places, and the addresses are read from the link map. The size is that of `receive`.
  The code has the addresses as constants, so the program is linked again until the map gives the addresses that the code has;
- the tools: our assembler and scripts/vspa_link.py. With VSPA_TOOL, or LINKER=nxp, NXP's; the images have the same memory (tests/link), and the comparison of the
  image with the texts of the theorem is ours in both cases;
- the kernels: the text of kernels/ or kernel_code/ that defines the C function which the MIR names.
"""
import glob
import os
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
RATTLE = os.path.join(os.path.dirname(ROOT), "rattle")


def stop(text):
    sys.exit(f"program: {text}")


def run(command, log=None, cwd=None, env=None):
    done = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if log:
        open(log, "w").write(done.stdout)
    if done.returncode:
        print("\n".join(done.stdout.splitlines()[-30:]))
        stop(f"failed: {' '.join(command[:4])} …" + (f" (all of it is in {log})" if log else ""))
    return done.stdout


def crates(program):
    """The crates of rattle/ that the source names, those first that others name."""
    found = []

    def visit(folder):
        text = "".join(open(f).read() for f in sorted(glob.glob(f"{folder}/src/**/*.rt", recursive=True)))
        for name in sorted(set(re.findall(r"\b([a-z]\w*)::", text))):
            below = f"{ROOT}/rattle/{name}"
            if name not in found and below != folder and os.path.exists(f"{below}/src/lib.rt"):
                visit(below)
                found.append(name)
    visit(f"{ROOT}/rattle/{program}")
    return found


def built(program, out, bazel):
    """The verdict of the program and the tool that writes its MIR. Bazel does nothing if they are there and nothing has changed."""
    run([bazel, "build", "--@rattle//bazel:target=vspa2", f"//rattle/{program}"], f"{out}/verdict.log", cwd=ROOT)
    run([bazel, "build", "//compiler/cli/dump"], f"{out}/dump.log", cwd=RATTLE)


def specialized(program, out, unproved):
    """The MIR from the source."""
    dump = os.environ.get("DUMP") or f"{RATTLE}/bazel-bin/compiler/cli/dump/dump"
    if not os.path.exists(dump):
        stop(f"there is no {dump}: set BAZEL=bazel to build it, DUMP to its path, or give MIR=folder")
    axioms = os.environ.get("AXIOMS") or f"{ROOT}/bazel-bin/rattle/{program}/{program}.verdict.axioms"
    env = {k: v for k, v in os.environ.items() if k not in ("AXIOMS", "AXIOMS_UNCHECKED")}
    if os.path.exists(axioms):
        env["AXIOMS"] = axioms
    elif unproved:
        env["AXIOMS_UNCHECKED"] = "1"
    else:
        stop(f"there is no {axioms}, the axioms of the program's verdict: set BAZEL=bazel to build it, AXIOMS to it, or set UNPROVED=1")
    folder = f"{out}/mir"
    if os.path.exists(folder):
        shutil.rmtree(folder)
    print(run([f"{RATTLE}/bootstrap/vspa/specialized-mir.sh", os.path.abspath(dump), "vspa2", f"{ROOT}/rattle/{program}/src", folder, "program",
               *[f"{c}={ROOT}/rattle/{c}/src" for c in crates(program)]], env=env), end="")
    return folder


def message_bytes(mir):
    """The size that `receive` is called with: the constant behind the name of the system call."""
    name = " ∷ ".join(str(ord(c)) for c in "vspa_receive")
    sizes = set()
    for f in glob.glob(f"{mir}/*.mir"):
        text = " ".join(open(f).read().split())
        for at in re.finditer(re.escape(name), text):
            size = re.search(r"M\.constant M\.usize (\d+)", text[at.end():at.end() + 200])
            if not size:
                stop("the size of `receive` is no constant")
            sizes.add(int(size[1]))
    if len(sizes) != 1:
        stop(f"the program has to have one `receive`, with one size; found {sorted(sizes) or 'none'}")
    return sizes.pop()


def kernel_texts(mir, instead):
    """One text for each C function of the MIR, by the label that it defines. A text of the folder `instead` goes before ours."""
    texts = []
    have = [f for folder in ([instead] if instead else []) + [f"{ROOT}/kernels/*", f"{ROOT}/kernel_code/*"] for f in sorted(glob.glob(f"{folder}/*.sx"))]
    for line in open(f"{mir}/foreign").read().splitlines():
        symbol = line.split()[1]
        text = next((f for f in have if re.search(rf"^\s*\.global\s+_{re.escape(symbol)}\s*;?\s*$", open(f).read(), re.M)), None)
        if not text:
            stop(f"no text in kernels/ or kernel_code/ defines _{symbol}")
        texts.append(text)
    return texts


def own_proof(program, mir):
    """What closes the chain for a program whose `main` waits for the platform, since `translate` doesn't take the two platform calls. AnTT has a proof about every program that gets a message, calls
    one function with kernels over lines, and answers (docs/TRANSLATION.md): the script that applies it to this MIR, with the crate's name, and the reason if this is no such program."""
    lines = f"{ROOT}/translation/tests/lines"
    done = subprocess.run([sys.executable, "-I", "-c", "import sys; sys.dont_write_bytecode = True; sys.path.insert(0, sys.argv[1]); import instance; instance.program(*sys.argv[2:])", lines, program, mir],
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if done.returncode == 0:
        return f"{lines}/closed.sh {program}", ""
    said = done.stderr.strip()
    return "", said.removeprefix("error: ") if said.startswith("error: ") else "translation/tests/lines/instance.py can't read this MIR"


def symbols(map_file):
    text = open(map_file).read()
    found = {}
    for name in ("_rattle_message", "_rattle_reply"):
        at = re.search(rf"^(0x[0-9a-fA-F]+)\s+(?:\d+\s+)?{name}\b", text, re.M)
        if not at:
            stop(f"{map_file} has no {name}")
        found[name] = int(at[1], 16)
    return found


def main():
    program, out, *rest = sys.argv[1:]
    for name in ("MAKEFLAGS", "MFLAGS", "MAKEOVERRIDES"):  # what this make was called with is not for the ones below
        os.environ.pop(name, None)
    given = dict(a.split("=", 1) for a in rest if a.split("=", 1)[1])
    unproved, antt = given.get("UNPROVED") == "1", given.get("ANTT")
    if not unproved and not antt:
        stop("set ANTT=path of the antt binary, which checks that the proof of the translation covers the program, or UNPROVED=1 to go on without")
    if not os.path.exists(f"{ROOT}/rattle/{program}/src/main.rt"):
        stop(f"there is no program rattle/{program}")
    tool = os.environ.get("VSPA_TOOL")
    linker = given.get("LINKER") or ("nxp" if tool else "own")
    if linker not in ("own", "nxp") or linker == "nxp" and not tool:
        stop("LINKER is own or nxp, and nxp needs VSPA_TOOL")
    limit = given.get("LIMIT", "0x1e00")
    out = os.path.abspath(out)
    os.makedirs(out, exist_ok=True)
    run(["make", "-s", "-C", f"{ROOT}/kernels", f"LAKE={os.environ.get('LAKE', 'lake')}"], f"{out}/kernels.log")
    if "BAZEL" in given and "MIR" not in given:
        built(program, out, given["BAZEL"])
    mir = os.path.abspath(given["MIR"]) if "MIR" in given else specialized(program, out, unproved)
    if os.path.exists(f"{mir}/axioms-unchecked") and not unproved:
        stop(f"{mir} was written without the axioms of a verdict")
    size = message_bytes(mir)
    kernels = kernel_texts(mir, given.get("KERNEL_SX"))
    # The kernels whose check takes minutes are in a list of their own. They have the runs of the check as files, which runs.py writes.
    proofs = "LineKernels"
    if any(os.path.exists(f"{os.path.dirname(k)}/runs.py") for k in kernel_texts(mir, None)):
        proofs = "LongKernels"
        run(["make", "-s", "-C", f"{ROOT}/kernels", "long", f"LAKE={os.environ.get('LAKE', 'lake')}"], f"{out}/kernels.log")
    contracts = " ".join(f"{c}=rattle/{program}" for c in open(f"{mir}/crates").read().split())
    vspa_as = f"{ROOT}/.lake/build/bin/vspa-as"
    if linker == "own":
        run([os.environ.get("LAKE", "lake"), "build", "vspa-as"], f"{out}/vspa-as.log", cwd=ROOT)
    env = dict(os.environ, LD_LIBRARY_PATH=f"{tool}/lib:{tool}/library:" + os.environ.get("LD_LIBRARY_PATH", ""))
    cc = [f"{tool}/bin/fsvspacc", "-arch", "vspa2", "-au_count", "16", "-core_type", "sp", "-DVSPA2", "-msgstyle", "gcc", "-env", tool]
    open(f"{out}/room.sx", "w").write(
        "// Room for the message and the reply. The linker places them.\n    .section .bss\n"
        f"    .align 128\n    .global _rattle_message\n_rattle_message:\n    .space {size}\n"
        "    .align 128\n    .global _rattle_reply\n_rattle_reply:\n    .space 12\n")
    vendor = f"{tool}/etc/LA9310/lcf/la9310_sp.lcf"
    tables = f"{out}/main.sx.tables"

    def linker_file():
        if linker == "own":
            return
        run([sys.executable, "-I", f"{ROOT}/tests/translation/tables_lcf.py", vendor, tables, f"{out}/image.lcf"])
        open(f"{out}/image.lcf", "a").write(f"\n_rattle_stack = __stack; _rattle_stack_limit = 2 * {limit};\n")

    open(tables, "w").close()
    linker_file()

    def assemble(text, name):
        shutil.copy(text, f"{out}/{name}.sx") if os.path.abspath(text) != f"{out}/{name}.sx" else None
        run([vspa_as, "-o", f"{name}.eln", f"{name}.sx"] if linker == "own" else [*cc, "-c", f"{name}.sx", "-o", f"{name}.eln"], cwd=out, env=env)
        return f"{name}.eln"

    objects = [assemble(f"{out}/room.sx", "room")] + [assemble(k, f"kernel{i}") for i, k in enumerate(kernels)]

    def link(others, name):
        if linker == "own":
            with open(tables) as f:
                said = re.match(r"// tables: (0x[0-9a-f]+,0x[0-9a-f]+)\n", f.read())
            run([sys.executable, "-I", f"{ROOT}/scripts/vspa_link.py", "-o", f"{name}.elf", "-Map", f"{name}.map", "--define", f"_rattle_stack_limit={2 * int(limit, 0)}",
                 *(["--tables", said[1]] if said and "tables.eln" in others else []), *others, *objects], f"{out}/link.log", cwd=out)
        else:
            run([*cc, "-nostartup-files", "-Xlnk", f"-Map {name}.map", "-mem", "image.lcf", *others, *objects, "-o", f"{name}.elf"], f"{out}/link.log", cwd=out, env=env)
        at = symbols(f"{out}/{name}.map")
        return f"{at['_rattle_message']:#x},{size},{at['_rattle_reply']:#x}"

    # a program that does nothing, to see where the linker puts the message
    open(f"{out}/empty.sx", "w").write("    .section .init, \"ax\", @progbits\n    .global _start\n_start:\n    done;\n    nop;\n    nop;\n")
    place = link([assemble(f"{out}/empty.sx", "empty")], "empty")
    prog = ["make", "-s", "-C", f"{ROOT}/tests/translation", "prog", f"MIR={mir}", "ENTRY=main", "KINDS=-", f"LIMIT={limit}", f"CONTRACTS={contracts}",
            f"KERNELS={proofs}:{proofs}.kernels", f"KERNELS_PATH={ROOT}/kernels/build", "PACKED=", "MAP=", "BUFFERS=", "KERNEL_PREMISES=", "CLOSED=", f"TABLES={given.get('TABLES', '')}"]
    for turn in range(4):
        run(prog + [f"PLACE={place}", f"SX={out}/main.sx", f"PROGFILE={out}/Program.lean", "ELF=", "ANTT=", f"UNPROVED={'1' if unproved else ''}"], f"{out}/program.log")
        shutil.copy(f"{out}/main.sx.stub", f"{out}/stub.sx")
        linker_file()
        data = []
        if os.path.getsize(tables):  # the statics that the program reads
            shutil.copy(tables, f"{out}/tables.sx")
            data = [assemble(f"{out}/tables.sx", "tables")]
        linked = link([assemble(f"{out}/stub.sx", "stub"), assemble(f"{out}/main.sx", "main"), *data], "image")
        if linked == place:
            break
        place = linked
    else:
        stop("the linker moves the message each time")
    closed, why = own_proof(program, mir) if antt else ("", "")
    if why:
        print(f"program: the proof about whole programs doesn't take this one: {why}")
    said = run(prog + [f"PLACE={place}", f"PROGFILE={out}/Image.lean", f"ELF={out}/image.elf", f"ANTT={os.path.abspath(antt) if antt else ''}", f"UNPROVED={'1' if unproved else ''}", "SX=", f"CLOSED={closed}"], f"{out}/image.log")
    print("\n".join(l for l in said.splitlines() if re.search(r"bundles|proved at|premise|stack:|tables:|UNPROVED|NOT CHECKED|image|AGREES|covers|are those|still supposed|^translated|the program of", l)))
    open(f"{out}/place", "w").write(place + "\n")
    print(f"PLACE={place}\n{out}/image.elf and {out}/Image.lean, the theorem about it")


main()
