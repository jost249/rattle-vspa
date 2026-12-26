"""neg.py LIMIT SHORT: the images that `prog … ELF=` has to refuse, each for the reason of its case, after the untouched image, which
it has to take. Run from tests/image, after the images are made (Makefile)."""
import os
import pathlib
import subprocess
import sys

limit, short = sys.argv[1], sys.argv[2]
root = pathlib.Path.cwd().parents[1]
T = "tests/image/build"
call = ["tests/translation/mir/lines", "line_calls", "ii"]
other = ["tests/translation/mir/kernels", "copy_word", "i"]
lake = os.environ.get("LAKE", "lake")


def prog(program, lim, elf, text):
    """`text` is the assembly that the image was made from, where it is one of this program at this limit."""
    args = [lake, "env", "lean", "--run", "tests/translation/ProgFile.lean", *program, lim, f"{T}/neg.lean"]
    args += [f"{T}/{text}.sx", "line_calls"] if text else []
    r = subprocess.run([*args, f"--elf={T}/{elf}.elf"], capture_output=True, text=True, cwd=root)
    return r.returncode, r.stdout + r.stderr


NOT = "is not the image of this program: "
CASES = [
    ("g_panicked beyond the data memory", call, limit, "call_far_panicked", "frame", "g_panicked (0x4000) lies beyond the data memory"),
    ("a limit beyond the data memory", call, "0x3f80", "call", None, "for rattle_panic: beyond the data memory"),
    ("the stack beyond the data memory", call, limit, "call_far_stack", "frame", "the stack starts at byte 0x8000 (__stack), beyond the data memory"),
    ("loaded data beyond the data memory", call, limit, "call_far_data", "frame", "loaded data at bytes 0x8000"),
    ("another rattle_panic", call, limit, "call_panic", "frame", NOT + "_rattle_panic"),
    ("a kernel with one constant changed", call, limit, "call_kernel", "frame", NOT + "_pf_copy_sx"),
    ("another limit than compiled for", call, "0x1d00", "call", None, NOT + "_rattle_stack_limit is 0x1e00 in the image, not 0x1d00"),
    ("another program", other, limit, "call", None, NOT + "no symbol _copy_word"),
    ("a stack too short for the program", call, short, "call_short", "short", "is too short"),
]
bad = 0
code, out = prog(call, limit, "call", "frame")
print("the untouched image: " + ("taken" if code == 0 else "WRONG"))
if code:
    bad += 1
    print(out[-1500:])
for what, program, lim, elf, text, reason in CASES:
    code, out = prog(program, lim, elf, text)
    ok = code != 0 and reason in out
    said = next((line for line in out.splitlines() if reason in line), "")
    print(f"{what}: {'refused: ' + said[:200] if ok else 'WRONG'}")
    if not ok:
        bad += 1
        print(f"  wanted `{reason}`, exit {code}:\n" + out[-1500:])
print(f"image: {len(CASES)} to be refused, {bad} bad")
sys.exit(bad != 0)
