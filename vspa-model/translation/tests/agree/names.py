"""The names that the functions of a MIR folder are compiled under, as `FromRattle.uniqueNames` gives them.

    python3 -I names.py MIR-folder ID     prints the name of function ID

A function has the last part of its path for a name. Where several of the folder's Rattle functions have the same one (`wrapping_add` of `u8` and of
`u32`), each of them gets a number after it, in the order of the list: `wrapping_add_1`, `wrapping_add_2`. Foreign functions keep theirs.
"""
import os
import sys


def names_of(folder):
    """(id, name) of each function, in the list's order."""
    listed = []
    for line in open(os.path.join(folder, "functions")):
        number, _, path = line.strip().partition(" ")
        if number.isdigit():
            listed.append((int(number), path.split("::")[-1]))
    foreign = os.path.join(folder, "foreign")
    outside = {int(line.split()[0]) for line in open(foreign) if line.strip()} if os.path.exists(foreign) else set()
    names = [name for number, name in listed if number not in outside]
    given, out = {}, []
    for number, name in listed:
        if number in outside or names.count(name) == 1:
            out.append((number, name))
            continue
        k = given.get(name, 0) + 1
        while f"{name}_{k}" in names:
            k += 1
        given[name] = k
        out.append((number, f"{name}_{k}"))
    return out


if __name__ == "__main__":
    print(dict(names_of(sys.argv[1]))[int(sys.argv[2])])
