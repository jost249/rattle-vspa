"""Runs docs/FROM_RATTLE.md (see Makefile). A code block with the line `<!-- file: PATH -->` before it is
that file, one with `<!-- run: STEP -->` is a step. All files are written first, then the steps run in the page's order."""
import filecmp
import os
import pathlib
import re
import shutil
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PAGE = ROOT / "docs" / "FROM_RATTLE.md"
MIR = HERE / "mir"
WORK = ROOT / "work"
MADE = [ROOT / "rattle" / "my", ROOT / "rattle" / "my_kernels", WORK]
MARK = ".from_page"
STEPS = ["contract", "source", "mir", "code", "assemble", "link", "theorem", "simulate"]
FILES = {"rattle/my_kernels/BUILD.bazel", "rattle/my_kernels/src/lib.rt", "rattle/my_kernels/proofs/Invariants.antt",
         "rattle/my_kernels/proofs/Lib.antt", "rattle/my/crates", "rattle/my/main.rt"}


def read_page():
    text = PAGE.read_text()
    blocks = re.findall(r"^<!-- (file|run): (\S+) -->\n```[^\n]*\n(.*?)^```$", text, re.M | re.S)
    if len(blocks) != len(re.findall(r"^<!-- (?:file|run):", text, re.M)):
        sys.exit("page: a mark has no code block behind it")
    files = {n: b for k, n, b in blocks if k == "file"}
    steps = [(n, b) for k, n, b in blocks if k == "run"]
    if set(files) != FILES or [n for n, _ in steps] != STEPS:
        sys.exit(f"page: files {sorted(files)} and steps {[n for n, _ in steps]} are not those of page.py")
    return files, steps


def clean():
    for d in MADE:
        if d.exists():
            if not (d / MARK).exists():
                sys.exit(f"page: {d.relative_to(ROOT)} is not from this test, I do not touch it")
    for d in MADE:
        if d.exists():
            shutil.rmtree(d)


def missing(step):
    """The tool that `step` needs and that is not here."""
    antt = os.environ.get("ANTT", "")
    if step == "contract":
        if not shutil.which("bazel"):
            return "no `bazel` in PATH"
        if not (ROOT.parent / "rattle/build/rattle").exists():
            return "no built Rattle compiler (rattle/build/rattle)"
    if step == "source" and not (ROOT.parent / "rattle/bootstrap/vspa/without-contracts.sh").exists():
        return "the Rattle tree (../rattle) is not here"
    if step == "mir" and not (antt and os.access(antt, os.X_OK)):
        return "ANTT does not name the `antt` program"
    if step == "link":
        cc = os.path.join(os.environ.get("VSPA_TOOL", ""), "bin/fsvspacc")
        if not os.access(cc, os.X_OK):
            return "no NXP linker (VSPA_TOOL does not name the tools)"
        try:
            subprocess.run([cc], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, stdin=subprocess.DEVNULL)
        except OSError:
            return "the NXP linker does not start here (it is a 32-bit program and needs an i386 loader)"
    if step == "simulate" and not os.path.exists(os.environ.get("VSPA_ISS_LIB", "/opt/ccssim2/bin/libvspa2_16au.so")):
        return "no NXP simulator (VSPA_ISS_LIB)"
    return None


def same_mir(a, b):
    names = sorted(p.name for p in a.iterdir()), sorted(p.name for p in b.iterdir())
    return names[0] == names[1] and not any(filecmp.cmpfiles(a, b, names[0], shallow=False)[1:])


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else ""
    files, steps = read_page()
    if mode == "--text":
        return print("page: files and steps ok")
    clean()
    if mode == "--clean":
        return None
    for d in MADE:
        d.mkdir(parents=True)
        (d / MARK).touch()
    for name, body in files.items():
        p = ROOT / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(body)
    skipped = {}
    for step, body in steps:
        why = missing(step)
        if mode == "--short" and step in ("contract", "source", "mir"):
            why = "asked for the short run"
        if step in ("theorem", "simulate") and "link" in skipped:
            why = "there is no image"
        if step == "mir" and "source" in skipped:
            why = why or skipped["source"]
        if why:
            print(f"page: SKIPPED {step}: {why}", flush=True)
            skipped[step] = why
            if step == "mir":
                shutil.copytree(MIR, WORK / "mir")
            continue
        print(f"page: {step}", flush=True)
        env = dict(os.environ)
        if step == "theorem" and not env.get("ANTT"):
            print("page: without ANTT the step runs with UNPROVED=1", flush=True)
            env["UNPROVED"] = "1"
        r = subprocess.run(["bash", "-euo", "pipefail", "-c", body], cwd=ROOT, env=env)
        if r.returncode:
            sys.exit(f"page: FAILED {step}")
        if step == "mir":
            if mode == "--update":
                shutil.rmtree(MIR, ignore_errors=True)
                shutil.copytree(WORK / "mir", MIR)
            elif not same_mir(WORK / "mir", MIR):
                sys.exit("page: FAILED: the MIR is not the one in tests/from_rattle/mir (make update takes the new one)")
    print(f"page: {len(steps) - len(skipped)} of {len(steps)} steps ok" + (f", skipped: {', '.join(skipped)}" if skipped else ""))
    if mode == "--strict" and skipped:
        sys.exit("page: FAILED: strict, and steps are skipped")


main()
