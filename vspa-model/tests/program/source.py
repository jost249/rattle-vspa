"""Is the MIR that a test keeps still that of the program's source?

    source.py PROGRAM MIR          stops if a source has changed since MIR was written
    source.py PROGRAM MIR write    notes the sources that MIR was just written from, in MIR.from

MIR.from, beside the folder MIR, has a line for each crate of rattle/ in the program: its name and a hash of its src/, without comments and spaces. The crates are those that MIR lists.
It says nothing of Rattle's own library and of the tools: `make mir` compares the MIR itself.
"""
import glob
import hashlib
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def of(crate):
    """The hash of a crate's sources."""
    text = ""
    for path in sorted(glob.glob(f"{ROOT}/rattle/{crate}/src/**/*.rt", recursive=True)):
        text += os.path.relpath(path, ROOT) + "\n" + re.sub(r"\s+", "", re.sub(r"//.*", "", open(path).read())) + "\n"
    return hashlib.sha256(text.encode()).hexdigest()[:16]


def main():
    program, mir, *write = sys.argv[1:]
    names = [program if c == "app" else c for c in open(f"{mir}/crates").read().split()]
    now = {c: of(c) for c in names if os.path.isdir(f"{ROOT}/rattle/{c}/src")}
    note = f"{mir}.from"
    if write == ["write"]:
        with open(note, "w") as f:
            f.writelines(f"{c} {h}\n" for c, h in now.items())
        return
    then = dict(line.split() for line in open(note)) if os.path.exists(note) else {}
    changed = [c for c in now if then.get(c) != now[c]]
    if program not in now or changed:
        sys.exit(f"OLD MIR: {mir}/ is not from today's source of {', '.join(changed) or program}, so this would test an old program. `make take BAZEL=bazel` writes it anew")


main()
