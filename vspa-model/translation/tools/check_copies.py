#!/usr/bin/env python3
"""Anti-drift check for the files this project copied from rattle/ (tools/copies.json).

Fails (exit 1) if a paragraph of a copy, other than its header, its imports and the paragraphs it
declares its own, is not found verbatim in the source as it is now, or if a declared own paragraph
no longer exists. An own paragraph that changes a paragraph of the source names it (`from`, its
first line there) and lists the lines it adds (`ours`) and the source's lines it drops (`theirs`):
its line diff against the source paragraph as it is now must be exactly those, so the rest stays
verbatim and a change of the source shows. Every own paragraph says `why`. Reports, without
failing, a source that changed since it was copied.
Run from anywhere: python3 vspa-model/translation/tools/check_copies.py
"""
import difflib, json, pathlib, re, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent
PROJECT = HERE.parent
REPO = PROJECT.parent.parent

def paragraphs(text):
    out, cur = [], []
    for line in text.split("\n"):
        if line.strip() == "":
            if cur:
                out.append("\n".join(cur))
                cur = []
        else:
            cur.append(line)
    if cur:
        out.append("\n".join(cur))
    return out

def is_preamble(p):
    return re.match(r"^(from |use |-- Copied from |-- Copyright )", p) is not None

def blob_of(path):
    r = subprocess.run(["git", "-C", str(REPO), "hash-object", path], capture_output=True, text=True)
    return r.stdout.strip() if r.returncode == 0 else None

def main():
    spec = json.loads((HERE / "copies.json").read_text())
    failed = False
    for c in spec["copies"]:
        copy = (PROJECT / c["copy"]).read_text()
        source_path = REPO / c["source"]
        source = source_path.read_text()
        source_paragraphs = paragraphs(source)
        in_source = set(source_paragraphs)
        entries = {}
        for o in c["own"]:
            if isinstance(o, str) or "why" not in o:
                print(f"{c['copy']}: an own paragraph without `why`: {o if isinstance(o, str) else o.get('first')}")
                failed = True
                o = {"first": o} if isinstance(o, str) else o
            entries[o["first"]] = o
        own = set(entries)
        seen_own = set()
        drift = []
        checked = 0
        for p in paragraphs(copy):
            if is_preamble(p):
                continue
            first = p.split("\n")[0]
            if first in own:
                if first in seen_own:
                    drift.append(f"{first} (two own paragraphs start with this line)")
                seen_own.add(first)
                e = entries[first]
                if "from" in e:
                    bases = [q for q in source_paragraphs if q.split("\n")[0] == e["from"]]
                    if len(bases) != 1:
                        drift.append(f"{first} (its source paragraph `{e['from']}` found {len(bases)} times)")
                        continue
                    added, dropped = [], []
                    for l in difflib.ndiff(bases[0].split("\n"), p.split("\n")):
                        if l.startswith("+ "):
                            added.append(l[2:])
                        elif l.startswith("- "):
                            dropped.append(l[2:])
                    if sorted(added) != sorted(e.get("ours", [])) or sorted(dropped) != sorted(e.get("theirs", [])):
                        drift.append(f"{first} (its changes against the source are not the listed ones: "
                                     f"added {added}, dropped {dropped})")
                continue
            checked += 1
            if p not in in_source:
                drift.append(first)
        missing_own = own - seen_own
        blob = blob_of(str(source_path))
        status = "ok"
        if drift or missing_own:
            status = "DRIFT"
            failed = True
        print(f"{c['copy']}: {status}: {checked} paragraphs verbatim in {c['source']}, "
              f"{len(seen_own)} own (copied at {c['commit'][:12]})")
        for d in drift:
            print(f"  not in the source: {d}")
        for m in sorted(missing_own):
            print(f"  declared own but not in the copy: {m}")
        if blob != c["blob"]:
            print(f"  note: the source changed since it was copied (blob {c['blob'][:12]} -> {str(blob)[:12]})")
    sys.exit(1 if failed else 0)

if __name__ == "__main__":
    main()
