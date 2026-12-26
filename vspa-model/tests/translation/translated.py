"""Is the program that `make prog` compiles covered by the AnTT theorem on the translation?

    python3 -I tests/translation/translated.py MIR-folder ANTT NAMES     (in vspa-model, after `lake build`, under `lake env`)

NAMES has the names of the functions that are compiled, one a line (ProgFile.lean writes it). Runs the agreement test
(translation/tests/agree/run.sh) on a copy of the folder whose file `taken` lists them. It passes only if AnTT's `translate` takes
each of them and gives exactly FromRattle's `Fn`; what the test says of the folder's other functions does not count.

It then prints what the AnTT side leaves open for the compiled functions, which is no failure: those that the theorem that the twin is
never stuck does not cover, and those that ask Rattle for stack storage, a premise of that theorem. And it says
when `not_stuck_u`, the theorem that no word is read that nobody wrote, does not speak of the program, and through which functions: where
the folder has a file `loose` (whole enums loaded through references), and where a function stores a single byte (`u8`, `i8`, `bool`).
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.abspath("translation/tests/agree"))
sys.dont_write_bytecode = True
from names import names_of  # noqa: E402

folder, antt = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])


def has_mir(i):
    path = os.path.join(folder, i + ".mir")
    return os.path.exists(path) and open(path).read().strip() != "none"


names = open(sys.argv[3]).read().split()
listed = [(str(i), name) for i, name in names_of(folder)]
ids = [i for i, name in listed if name in names and has_mir(i)]
found = {name for i, name in listed if i in ids}
if not names or len(set(names)) != len(names) or found != set(names):
    sys.exit(f"translated: {len(names)} functions are compiled, {len(ids)} functions of {folder} with MIR have these names")
with tempfile.TemporaryDirectory() as tmp:
    copy = os.path.join(tmp, os.path.basename(folder))
    shutil.copytree(folder, copy)
    with open(os.path.join(copy, "taken"), "w") as out:
        out.write("".join(i + "\n" for i in ids))
    # The project's own kernels (`make prog KERNELS=`), which ProgFile.lean writes next to NAMES.
    own = re.sub(r"\.functions$", "", sys.argv[3]) + ".kernels"
    if os.path.exists(own) and os.path.getsize(own):
        shutil.copyfile(own, os.path.join(copy, "own"))
    # A program with stack memory of less than a word needs the file `small_arrays`, which the first run doesn't have.
    for small in ([True] if os.path.exists(os.path.join(copy, "small_arrays")) else [False, True]):
        if small:
            open(os.path.join(copy, "small_arrays"), "a").close()
        run = subprocess.run(["bash", "translation/tests/agree/run.sh", antt, os.path.abspath(".lake/build/lib/lean"), copy],
                             env={**os.environ, "FUSE": "1"}, capture_output=True, text=True)
        # Of a method of an impl the line goes on with what `translate_drop` says of it. `DIFFERS as a drop method` does not count.
        agrees = set(re.findall(r"^[^\n:]*/(\d+) [^\n:]*: AGREES(?:; (?:AGREES as a drop method|no drop method for translate_drop))?$", run.stdout, re.M))
        if agrees.issuperset(ids):
            break
text = run.stdout + run.stderr
agree = len([i for i in ids if i in agrees])
if "TEST BROKEN" in text or (run.returncode != 0 and not re.search(r"REFUSED|DIFFERS|FromRattle does not", text)):
    print(text)
    sys.exit("translated: the agreement test did not run to its end; nothing is said about this program")
if agree != len(ids):
    said = dict(re.findall(r"^[^\n:]*/(\d+) [^\n:]*: ([^\n]*)$", run.stdout, re.M))
    left = [(i, name) for i, name in listed if i in ids and i not in agrees]
    outside = [name for i, name in left if said.get(i, "").startswith("REFUSED") and "DIFFERS" not in said[i] and "FromRattle does not" not in said[i]]
    if len(outside) != len(left):
        print(text)
        sys.exit("translated: the two translations of this program are not the same, so one of them is wrong. Don't use the code, and report it. Functions: "
                 + ", ".join(name for _, name in left if name not in outside))
    sys.exit(f"""translated: NOT PROVED for this program: that the code does what the Rattle source says.
  The proof about the translation doesn't cover {len(outside)} of its {len(ids)} functions: {", ".join(outside)}
  The theorems in the generated file hold, but they start at Lean's reading of these functions. That this reading has the source's meaning is
  proved for the functions that AnTT's `translate` takes, and it refuses these. No proof speaks of them, so test them.
  A usual reason is a struct or an enum in memory that holds a reference: pass the references as arguments instead.
  What is covered: docs/TRANSLATION.md.""")

def open_for(what):
    """The compiled functions in the agreement test's line `<folder>: <what> ...: ...`, by reason."""
    line = re.search(rf"^[^\n:]*: {what} \([^)\n]*\): ([^\n]*)$", run.stdout, re.M)
    if not line:
        print(text)
        sys.exit(f"translated: the agreement test has no line on `{what}`")
    if line.group(1) in ("covers every function", "none"):
        return []
    found = []
    for part in line.group(1).split("; "):
        reason, _, them = part.rpartition(": ")
        them = [n for n in them.split(", ") if n in names]
        if them:
            found.append((reason + ": " if reason else "") + ", ".join(them))
    return found


stuck, storage = open_for("never stuck"), open_for("stack storage")
# This line is there only if a function of the folder calls a kernel.
kernels = open_for("calls a kernel") if re.search(r"^[^\n:]*: calls a kernel", run.stdout, re.M) else []
# This line is there only if the folder has a file `loose` (`Decls.loose`).
if os.path.exists(os.path.join(folder, "loose")):
    loose = open_for("loose")
    print("translated: loose is ON: this program may read words nobody wrote; not_stuck_u doesn't hold. Functions taken only so: "
          + (", ".join(loose) if loose else "none, so the file `loose` can go"))
if small:
    print("translated: small stack memory (a bool, an enum of one byte or an array of narrow integers whose address is used): the theorems are about "
          "Rattle's runs whose stack blocks lie at multiples of 4 (docs/TRANSLATION.md)")
# This line is there only if a function of the folder stores a byte.
stores = open_for("stores bytes") if re.search(r"^[^\n:]*: stores bytes", run.stdout, re.M) else []
if stores:
    print("translated: bytes are stored: not_stuck_u doesn't cover this program, so nothing proves that it reads no word nobody wrote. Functions that store bytes: "
          + ", ".join(stores))
print(f"translated: all {len(names)} functions are AnTT's translation of the same MIR")
print("translated: never stuck (NotStuck.not_stuck, not_stuck_in): " + ("NOT COVERED: " + "; ".join(stuck) if stuck else "covers every compiled function"))
if kernels:
    print("translated: calls a kernel (never stuck: NotStuck.not_stuck_in, with the premises Residues and ForeignRuns): " + ", ".join(kernels))
print("translated: stack storage (premise HasPlace): " + (", ".join(storage) if storage else "none"))
