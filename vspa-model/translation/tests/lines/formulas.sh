#!/bin/bash
# The words of a kernel in src/LineKernels.antt or src/FftWords.antt are those that the kernel's crate has in `specs/Formula.antt`: by `refl`, for each crate of rattle/ with a formula `NAME_word` that one of the
# two files defines too. applied.sh compares them as well, but only for the kernels of its program, and it takes minutes. Then a control for each file: with one number changed, that comparison must fail.
#   formulas.sh ANTT [CRATES]      (CRATES: ../../rattle)
set -euo pipefail
ANTT=$1
HERE=$(cd "$(dirname "$0")" && pwd)
PROJECT=$(cd "$HERE/../.." && pwd)
CRATES=$(cd "${2:-$PROJECT/../rattle}" && pwd)
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT
python3 -I - "$PROJECT" "$CRATES" "$WORK" <<'PY'
import glob, json, os, re, sys
project, crates, work = sys.argv[1:]
defined = lambda path: re.findall(r"^unfoldable pub (\w+) :", open(path).read(), re.M)
ours = {module: defined(f"{project}/src/{module}.antt") for module in ("LineKernels", "FftWords")}
spec = json.load(open(project + "/antt-project.json"))
mounts = {name: os.path.normpath(os.path.join(project, path)) for name, path in spec["mounts"].items()} | {"VspaTranslation": project}
os.mkdir(work + "/src")
json.dump({"name": "Formulas", "mounts": mounts, "native-extensions": spec["native-extensions"]}, open(work + "/antt-project.json", "w"))
modules, done, left = [], [], {word for those in ours.values() for word in those}


def write(module, text):
    open(f"{work}/src/{module}.antt", "w").write(text)
    modules.append(module)


def comparison(kernel, module, its):
    names = [name for name in ours[module] if name.startswith(kernel + "_")]
    if names != defined(f"{work}/src/{its}.antt"):
        sys.exit(f"error: src/{module}.antt and the crate of {kernel} define different names")
    return (f"use Formulas.{its} as F\nuse VspaTranslation.{module} as W\nfrom std.Path use refl, ◌≡◌\n\npub same : W.{kernel}_word ≡ F.{kernel}_word\n"
            f"unfolding {' '.join(f'{side}.{name}' for side in 'WF' for name in names)}\nsame = refl\n"), names


for path in sorted(glob.glob(crates + "/kernel_*/specs/Formula.antt")):
    kernel = path.split("/")[-3].removeprefix("kernel_")
    module = next((module for module, names in ours.items() if kernel + "_word" in names), None)
    if module is None:
        continue
    text, short = open(path).read(), "".join(part.capitalize() for part in kernel.split("_"))
    write("Its" + short, text)
    compared, names = comparison(kernel, module, "Its" + short)
    write("Same" + short, compared)
    left -= set(names)
    if module not in done:  # The control: the last number of the last definition with a body is another one.
        at = [it for it in re.finditer(r" (\d+)\b", text[:text.index(f"\nabbrev pub {kernel} :")])][-1]
        write("Changed" + module, text[:at.start(1)] + str(int(at[1]) + 1) + text[at.end(1):])
        compared, _ = comparison(kernel, module, "Changed" + module)
        write("Refused" + module, compared)
        done.append(module)
if left or len(done) != 2:
    sys.exit(f"error: no crate has the formula of {', '.join(sorted(left)) or 'a file'}")
open(work + "/src/Lib.antt", "w").write("".join(f"pub mod {module}\n" for module in modules))
PY
cd "$WORK"
for it in src/Same*.antt; do "$ANTT" check --no-advice "$it" > log 2>&1 || { echo "error: the words of a kernel are not those of its crate ($(basename "$it" .antt)):"; grep -v '^src' log | cut -c1-300 | head -6; exit 1; }; done
for it in src/Refused*.antt; do
  if "$ANTT" check --no-advice "$it" > log 2>&1; then echo "error: a changed formula passes ($it)"; exit 1; fi
  grep -q 'in `same`' log || { echo "error: a changed formula is refused for another reason:"; head -3 log | cut -c1-300; exit 1; }
done
echo "the words of $(ls src/Same*.antt | wc -l) kernels are those of their crates; a changed number is refused in each of the two files"
