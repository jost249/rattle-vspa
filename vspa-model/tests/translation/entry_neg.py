"""Changed versions of an entry with the two platform calls: the driver has to refuse each of them (`Backend/EntryCalls.lean`).

    python3 entry_neg.py MIR_DIR PLACE

Run by `make entry`. Every change is made in the text of `main`'s MIR, and has to be found there.
"""
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

mir, place = pathlib.Path(sys.argv[1]), sys.argv[2]
main = (mir / "functions").read_text().split()[0]
text = (mir / f"{main}.mir").read_text()
size = "M.constant M.usize 8320"
receive = re.search(r"M\.assign 3 \(M\.intrinsic \(M\.system_call .*?" + size + r" ∷ \[\]\)\)", text)[0]
element = "M.element_of (M.deref (M.copy 0) (M.generic 0)) (M.constant M.usize 0)"
load = f"M.assign 6 (M.load ({element}))"
CASES = {
    "receive fills a part": (receive, receive.replace("8320", "8316"), "not the whole local"),
    "complete sends a part": (size, None, "not the whole message"),
    "complete sends another buffer": ("M.copy 0 ∷ " + size, None, "not the whole message"),
    "a read before receive": (f"M.seq ({receive})", f"M.seq ({load}) (M.seq ({receive})", "before receive"),
    "a write before receive": (f"M.seq ({receive})", f"M.seq (M.store ({element}) (M.constant (M.int M.u32) 7)) (M.seq ({receive})", "before receive"),
    "receive twice": (f"M.seq ({receive})", f"M.seq ({receive}) (M.seq ({receive})", "outside the subset"),
    "receive in a loop": (f"M.seq ({receive})", f"M.seq (M.loop (M.seq ({receive}) M.skip)) (M.seq ({receive})", "in a loop"),
    "uninitialised memory used later": (load, "M.assign 2 (M.operand (M.copy 2))", "uninitialised memory is used"),
    "the pointer assigned": (load, "M.assign 0 (M.operand (M.copy 0))", "is assigned"),
    "another system call": ("118 ∷ 115 ∷ 112 ∷ 97 ∷ 95 ∷ 99", "118 ∷ 115 ∷ 112 ∷ 97 ∷ 96 ∷ 99", "outside the subset"),
}


def close(old, new):
    """The changed text of `main`, with as many brackets behind the body as the change opened."""
    if new is None:  # an operand of `complete`: the last one like it
        i = text.rindex(old)
        return text[:i] + (old.replace("copy 0", "copy 6") if "copy" in old else old.replace("8320", "8316")) + text[i + len(old):]
    if text.count(old) == 0:
        sys.exit(f"entry_neg: not found: {old}")
    changed = text.replace(old, new, 1)
    extra = changed.count("(") - changed.count(")")
    i = changed.index("M.skip))))))))))")  # the end of the storage's scope
    return changed[:i + 6] + ")" * extra + changed[i + 6:]


def run(folder, where, claim="app=test"):
    out = folder / "Out.lean"
    r = subprocess.run(["lake", "env", "lean", "--run", "tests/translation/ProgFile.lean", str(folder), "main", "-", "0x1e00", str(out),
                        f"--contracts-proved={claim}", f"--place={where}"], capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr, out.exists()


bad = 0
with tempfile.TemporaryDirectory() as tmp:
    folder = pathlib.Path(tmp) / "mir"
    shutil.copytree(mir, folder)
    code, log, out = run(folder, place)
    if code != 0 or not out:
        sys.exit("entry_neg: the unchanged program is refused:\n" + log)
    for name, (old, new, why) in CASES.items():
        (folder / f"{main}.mir").write_text(close(old, new))
        code, log, out = run(folder, place)
        ok = code == 1 and why in log and not out
        bad += not ok
        print(f"{name}: " + ("refused" if ok else f"NOT AS EXPECTED ({code}): {log.strip()[-300:]}"))
    (folder / f"{main}.mir").write_text(text)
    # a crate whose code may be in the functions, and no proof named for it; then no list of crates
    crates = (folder / "crates").read_text()
    for name, now, claim, why in [("a crate without a proof", crates + "helper\n", "app=test and helper=test", "names no proof for helper"),
                                  ("no list of crates", None, "app=test", "without a file `crates`")]:
        (folder / "crates").unlink() if now is None else (folder / "crates").write_text(now)
        code, log, out = run(folder, place, claim)
        ok = code == 2 and why in log and not out
        bad += not ok
        print(f"{name}: " + ("refused" if ok else f"NOT AS EXPECTED ({code}): {log.strip()[-300:]}"))
    (folder / "crates").write_text(crates)
    m, n, r = place.split(",")
    for name, where in {"a message off the line": f"{int(m, 0) + 4},{n},{r}", "a reply inside the message": f"{m},{n},{int(m, 0) + 8}",
                        "too little room": f"{m},8316,{r}",
                        "a message that the M4 does not see": f"0x4000,{n},{r}", "a message that ends beyond": f"0x2000,{n},0x80",
                        "a reply that the M4 does not see": f"{m},{n},0x3ff8"}.items():
        code, log, out = run(folder, where)
        ok = code in (1, 2) and not out and any(w in log for w in ("has to start", "there is room for", "does not see it"))
        bad += not ok
        print(f"{name}: " + ("refused" if ok else f"NOT REFUSED: {log.strip()[-300:]}"))
sys.exit(bool(bad))
