"""neg.py BUILD MAKE...: what `STACK_CHECK=0` has to refuse, and changed versions of BUILD/direct.lean, where Lean has to refuse `prg_directOn`."""
import pathlib
import re
import subprocess
import sys

build, make = pathlib.Path(sys.argv[1]), sys.argv[2:]
top = build.parents[2]
mir = top / "tests/translation/mir"
bad = 0


def case(what, cmd, reason, cwd):
    global bad
    r = subprocess.run(cmd, capture_output=True, text=True, cwd=cwd)
    text = r.stdout + r.stderr
    ok = r.returncode != 0 and reason in text
    print(f"{what}: {'refused' if ok else 'WRONG'}")
    if not ok:
        bad += 1
        print(text[-1500:])


for what, args in [
    ("stack arrays", ["MIR=%s/arrays" % mir, "ENTRY=array_calls", "KINDS=ii"]),
    ("a call of a Rattle function", ["MIR=%s/helpers" % mir, "ENTRY=smooth", "KINDS=ii"]),
    ("a leaf that may panic and keeps a register", ["MIR=%s/kernels" % mir, "ENTRY=copy_lines", "KINDS=iiiii"]),
]:
    case(what, [*make, *args, f"PROGFILE={build}/neg.lean"], "needs the stub", build.parent)

src = (build / "direct.lean").read_text()


def once(a, b):
    out, n = re.subn(a, b, src, count=1, flags=re.M)
    assert n == 1 and out != src, a
    return out


for what, text in {
    "a register of C's not saved": once(r"saves := \[\([^\]]*\)\]", "saves := []"),
    "a panic in the body": once(r"body :=\n  \[", "body :=\n  [.abort,"),
    "the flag taken away": once(r"^  direct := true\n", ""),
    "more parameters than C passes": once(r"params := \d+", "params := 3"),
}.items():
    (build / "changed.lean").write_text(text)
    line = text[:text.index("theorem prg_directOn")].count("\n") + 1
    case(what, ["lake", "env", "lean", str(build / "changed.lean")], f"changed.lean:{line}:", top)
print(f"direct: {bad} bad")
sys.exit(bad != 0)
