#!/usr/bin/env python3
"""Prints what is left to believe of a program after its theorem was applied to its verdict:
    premises.py tests/PROGRAM/applied/Applied.antt
The premises are the binders above `applied_serves` in the module, so that a new one can't be missed: one that this script doesn't know is an error. Those that it says
are met are met by a declaration of the module, which has to be there.
"""
import re
import sys

TRUSTED = {
    "specialized": "the compiler's `pack` keeps its contract: with `functions` for the crates' own, the program is a specialization of the one that the verdict is about",
    "is_main": "`functions` has for `main` the MIR of the folder, which the dump tool wrote (rattle/compiler/cli/dump/README.md, \"What is trusted\")",
    "is_function": "the same for the function that `main` calls",
    "no_mir": "`functions` has no MIR for the kernel: the dump tool leaves out the body that lowering gives a C function. It refuses one that does more than call its "
              "adapter, but no theorem says that the program without that body is the one that `pack` had to be given",
}
SAME = {**{f"no_mir{i}": "no_mir" for i in range(1, 10)}, "is_run": "is_function", "is_equalize": "is_function", "is_callee": "is_function"}
ANY = {"config": "any", "functions": "what `pack` returns", "e": "any locals"}
# `near`: this start has the constant tables where the image has them, up to a multiple of 4096. A program without tables has no such premise.
START = {"first", "starts", "near"}
IMAGE = {"at", "reply", "c", "kernels", "own", "G", "top", "m", "its"}


def refuse(why):
    sys.exit("error: " + why)


def binders(text):
    """The names of the explicit binders `(a b : …)` of a header."""
    names, depth, start = [], 0, 0
    for at, char in enumerate(text):
        if char == "(":
            if depth == 0:
                start = at + 1
            depth += 1
        elif char == ")":
            depth -= 1
            if depth == 0:
                inside = text[start:at]
                if " : " not in inside:
                    refuse(f"no binder: ({inside})")
                names += inside.split(" : ")[0].split()
    return names


text = open(sys.argv[1]).read()
found = re.search(r"^ *pub applied_serves : (.*)$", text, re.M)
if not found or "→" in found[1]:
    refuse(f"{sys.argv[1]} has no `applied_serves` without premises of its own")
indent, names = len(found[0]) - len(found[0].lstrip()), []
# The modules that it stands in, from the inside.
for header in reversed(list(re.finditer(r"^( *)mod _ (.*?) where$", text[:found.start()], re.M | re.S))):
    if len(header[1]) < indent:
        indent, names = len(header[1]), binders(header[2]) + names
if indent:
    refuse("`applied_serves` stands in something else than `mod _ … where`")

message = {"words", "its_message"}
unknown = [name for name in names if SAME.get(name, name) not in TRUSTED and name not in ANY and name not in START | IMAGE | message]
if unknown or "specialized" not in names:
    refuse(f"tests/premises.py doesn't know the premise {', '.join(unknown)}" if unknown else "`specialized` is no premise")
for name, needs in (("can_start", START), ("applied_there", IMAGE), ("a_message", message)):
    if needs & set(names) and not re.search(rf"^ *(pub )?{name} : ", text, re.M):
        refuse(f"nothing shows that {', '.join(sorted(needs & set(names)))} can be met: {sys.argv[1]} has no `{name}`")

print("What remains to be believed of the program:")
for name in sorted((name for name in names if SAME.get(name, name) in TRUSTED), key=lambda name: list(TRUSTED).index(SAME.get(name, name))):
    print(f"  {name}: {TRUSTED[SAME.get(name, name)]}")
print("What is asked of a run, and shown to be possible for every message (`can_start`, `applied_there`):")
print(f"  a start of the program ({', '.join(n for n in names if n in START)}), a message of bytes ({', '.join(n for n in names if n in message)}), and an image that holds it "
      f"({', '.join(n for n in names if n in IMAGE)})")
print("Nothing is asked of: " + ", ".join(f"{name} ({ANY[name]})" for name in names if name in ANY))
