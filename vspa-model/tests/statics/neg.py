"""neg.py BUILD LCF MAKE...: what has to be refused around tables (tests/statics/Makefile). Each case has to fail with its own words."""
import os
import pathlib
import re
import shutil
import struct
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
B, LCF, PROG = pathlib.Path(sys.argv[1]), sys.argv[2], sys.argv[3:]
bad = 0


def make(*args, mir=None, name="neg"):
    r = subprocess.run([*PROG, f"MIR={mir or HERE / 'mir'}", *([] if any(a.startswith("ENTRY=") for a in args) else ["ENTRY=word"]), f"PROGFILE={B / name}.lean", *args], capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def refused(what, words, got):
    global bad
    good = got[0] != 0 and words in got[1]
    bad += not good
    print(f"{'refused' if good else 'NOT REFUSED AS EXPECTED'}: {what}" + ("" if good else f"\n{got[0]}: {got[1][-600:]}"))


def changed(name, change):
    """A copy of mir/ with the static of `word` changed."""
    d = B / f"mir_{name}"
    shutil.rmtree(d, ignore_errors=True)
    shutil.copytree(HERE / "mir", d)
    hit = [f for f in d.glob("*.static") if re.search(r"\b2147483648\b", f.read_text()) and re.search(r"\b169\b", f.read_text())]
    assert len(hit) == 1, hit
    if change is None:
        hit[0].unlink()
    else:
        text = change(hit[0].read_text())
        assert text != hit[0].read_text()
        hit[0].write_text(text)
    return d


def typed(name, change):
    """A copy of mir/ with the type of a line changed: no source of ours gives such a static, since a cell in one is computed (`const_eval`)."""
    d = B / f"mir_{name}"
    shutil.copytree(HERE / "mir", d, dirs_exist_ok=True)
    hit = [f for f in d.glob("*.type") if "align = 128" in f.read_text()]
    assert len(hit) == 1, hit
    text = change(hit[0].read_text())
    assert text != hit[0].read_text()
    hit[0].write_text(text)
    return d


UN = "UNPROVED=1"
(B / "neg.lean").unlink(missing_ok=True)
refused("a program with a table, without UNPROVED=1", "tables: not covered by the proof", make())
if (B / "neg.lean").exists():
    bad += 1
    print("NOT REFUSED AS EXPECTED: there is a theorem file")
code, said = make(UN)
if code or "tables: not covered by the proof" not in said:
    bad += 1
    print(f"NOT AS EXPECTED: UNPROVED=1 has to build and to say so\n{said[-600:]}")
r = subprocess.run([*os.environ.get("LAKE", "lake").split(), "env", "lean", str(B / "neg.lean")], cwd=HERE.parents[1], capture_output=True, text=True)
said = r.stdout + r.stderr
at = [i for i, line in enumerate((B / "neg.lean").read_text().split("\n"), 1) if line.startswith("theorem prg_ok ")]
refused("the theorem file: prg_ok is false", f"neg.lean:{at[0]}:", (r.returncode, said))
refused("a block that is too small", "the tables need 128 bytes, and their block has 32", make(UN, "TABLES=0x80,32"))
refused("a block that starts within a line", "it has to start at a line", make(UN, "TABLES=0x84,0x800"))
refused("a block at address 0", "and not at 0", make(UN, "TABLES=0,0x800"))
refused("a block beyond the data memory", "beyond the data memory", make(UN, "TABLES=0x8000,0x800"))
refused("a static of bytes", "is outside the subset (u32, i32, usize, u16, i16)", make(UN, mir=changed("bytes", lambda t: t.replace("M.u32", "M.u8"))))
refused("a static with an address in it", "a table holds numbers", make(UN, mir=changed("address", lambda t: re.sub(r"scalar_constant\b", "static_constant", t, count=1))))
refused("a line that is a cell", "holds a cell", make(UN, "ENTRY=lines", mir=typed("cell", lambda t: t.replace("hides_niche = false", "hides_niche = true"))))
refused("a line around a cell", "a struct in a table has one field, an array of words",
        make(UN, "ENTRY=lines", mir=typed("around", lambda t: t.replace("M.array_term 0 1 ∷ []", "M.named_term 1 (0 ∷ []) ∷ []"))))
refused("a value too large for its type", "does not fit", make(UN, mir=changed("large", lambda t: re.sub(r"\b169\b", "4294967296", t))))
refused("a folder without the static", ".static (its writer may be older", make(UN, mir=changed("none", None)))

image = (B / "word.elf").read_bytes()


def elf(name, data, *more):
    (B / f"neg_{name}.elf").write_bytes(data)
    return make(UN, f"ELF={B}/neg_{name}.elf", *more, name=f"neg_{name}")


said = elf("same", image)
if said[0]:
    bad += 1
    print(f"NOT AS EXPECTED: the image itself is refused\n{said[1][-600:]}")
table = struct.pack("<4I", 1, 4, 9, 16)
assert image.count(table) == 1
o = image.index(table)
refused("an image with one bit of the last word changed", "word 15 is", elf("word", image[:o + 61] + bytes([image[o + 61] ^ 2]) + image[o + 62:]))


def symbol(name, value, image=image):
    """The image with another value of a symbol."""
    data = bytearray(image)
    shoff, n = struct.unpack_from("<I", image, 32)[0], struct.unpack_from("<H", image, 48)[0]
    hits = 0
    for i in range(n):
        h = struct.unpack_from("<10I", image, shoff + 40 * i)
        if h[1] == 2:
            strs = struct.unpack_from("<10I", image, shoff + 40 * h[6])[4]
            for k in range(h[5] // 16):
                at = h[4] + 16 * k
                s = strs + struct.unpack_from("<I", image, at)[0]
                if image[s:image.index(b"\0", s)].decode() == name:
                    struct.pack_into("<I", data, at + 4, value)
                    hits += 1
    assert hits == 1, (name, hits)
    return bytes(data)


refused("an image with the tables at another place", "the tables are at byte", elf("place", symbol("_rattle_tables", 0x100)))
refused("an image with the stack over the tables", "overlap with the stack", elf("stack", symbol("__stack", 0x80, (B / "low.elf").read_bytes()), "LIMIT=0x180"))
print(f"statics: {bad} not as expected")
sys.exit(bad != 0)
