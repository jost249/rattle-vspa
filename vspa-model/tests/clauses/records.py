"""Is a line kernel in the translation (translation/src/LineKernels.antt) the one that Lean describes?

    python3 -I tests/clauses/records.py ANTT MODULE:CONST NAME…        (in vspa-model, under `lake env`; the names are those of the crates, as cmul_conj)

The translation's theorems speak of a kernel as an AnTT record: how many lines it writes and loads, and the words that it writes. Lean prints from the kernel's description
(`LineCrate.record`) what the record has to be, and AnTT has to accept it by `refl`: the symbol, the lines, the inputs and the words, for all `n`. The words are those of the function that the crate's
clause names, which clauses.py compares with the kernel's formula.

Each statement is also forged once, and AnTT has to refuse it. A kernel that the translation doesn't have yet is named, and nothing is compared.
"""
import json
import os
import re
import subprocess
import sys
import tempfile

antt, what, names = os.path.abspath(sys.argv[1]), sys.argv[2], sys.argv[3:]
PARTS = ["symbol", "lines", "inputs", "made"]


def other(text, old, new):
    """`text` with the last `old` of one line changed."""
    at = text.rindex(old)
    return text[:at] + new + text[at + len(old):]


def forged(module, part):
    """The module with one statement changed."""
    line = re.search(rf"^pub {part} : .*$", module, re.M)[0]
    if part == "symbol":
        new = re.sub(r'line_k "\w+"', 'line_k "own_other"', line)
    elif part == "made":
        new = other(line, "n a b", "n b a")
    elif part == "lines":
        new = line + " + 1"
    else:
        new = other(line, ") ∷ []", " + 1) ∷ []")
    assert new != line
    return module.replace(line, new)


theirs = open("translation/src/LineKernels.antt").read()
modules = {}
for name in names:
    if not re.search(rf"^(?:abbrev |unfoldable )?pub {name}_k :", theirs, re.M):
        print(f"records: the translation has no {name}_k yet")
        continue
    if not re.search(rf"^pub from vspa\.Vspa\.Kernels use (?:.*, )?{name}(?:,.*)?$", open(f"rattle/kernel_{name}/specs/Lib.antt").read(), re.M):
        sys.exit(f"records: rattle/kernel_{name} doesn't take `{name}` from vspa.Vspa.Kernels, so the translation's function can't be compared with it")
    text = subprocess.run(["lean", "--run", "tests/clauses/Print.lean", "--record", name, what], check=True, capture_output=True, text=True).stdout
    modules[name] = text.replace("use FUNCTION as", "use vspa.Vspa.Kernels as")
if not modules:
    sys.exit(0)

files = {}
for name, text in modules.items():
    files[f"Is_{name}"] = text
    for part in PARTS:
        files[f"Not_{name}_{part}"] = forged(text, part)
with tempfile.TemporaryDirectory() as tmp:
    project = json.load(open("translation/antt-project.json"))
    mounts = {k: os.path.abspath(os.path.join("translation", v)) for k, v in project["mounts"].items()} | {"VspaTranslation": os.path.abspath("translation")}
    json.dump({"name": "VspaRecords", "mounts": mounts, "native-extensions": project["native-extensions"]}, open(f"{tmp}/antt-project.json", "w"))
    os.mkdir(f"{tmp}/src")
    for file, text in files.items():
        open(f"{tmp}/src/{file}.antt", "w").write(text)
    open(f"{tmp}/src/Lib.antt", "w").write("".join(f"pub mod {file}\n" for file in files))
    run = subprocess.run([antt, "check", "--no-cache", "src"], cwd=tmp, capture_output=True, text=True)
out, wrong = run.stdout + run.stderr, 0
for file in files:
    counts = re.search(rf"^src/{file}\.antt: (\d+) declaration\(s\) admitted, (\d+) rejected, 0 with holes$", out, re.M)
    good = ("4", "0") if file.startswith("Is_") else ("3", "1")
    part = file.rpartition("_")[2]
    # A forged statement has to be refused for its type, and no other one.
    if not counts or counts.groups() != good or (good[1] == "1" and not re.search(rf"^src/{file}\.antt:\d+:\d+: TypeMismatch: in `{part}`", out, re.M)):
        wrong += 1
        print(f"records: {file}: not as expected\n" + "\n".join([l for l in out.splitlines() if l.startswith(f"src/{file}.antt")][:6]))
if wrong:
    sys.exit(f"records: {wrong} of {len(files)} modules are not as expected")
print(f"records: {', '.join(modules)}: symbol, lines, inputs and words in translation/src/LineKernels.antt are Lean's; {len(files) - len(modules)} forged statements refused")
