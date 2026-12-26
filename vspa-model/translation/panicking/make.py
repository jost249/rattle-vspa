#!/usr/bin/env python3
"""Lays out this project beside a Rattle semantics in which an assignment that `panics` (src/Panics.antt) and a store whose place does abort.

  make.py OUT             # a folder that doesn't exist yet
  make.py OUT --bare      # without the change in Translate.antt, which the proof has to refuse

Three texts change, each found exactly once, or this stops:
  Denotation.antt   `run_statement (assign target rvalue)` aborts with `user_abort` where `panics` holds, and is Rattle's elsewhere;
                    `run_statement (store place source)` likewise where `place_panics` holds
  Assigned.antt     the lemmas about these two lines (panicking/Assigned.antt)
  Translate.antt    a context is never `bare`: the code has its checks
`Panics.antt` moves to the semantics, which can't import this project; here a module with its names is left. The libraries that this project mounts
are copied too, since they mount the semantics themselves; AnTT's own are symlinks.
"""
import json
import os
import re
import shutil
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
MODEL = PROJECT.parent
REPO = MODEL.parent


def change(path, old, new):
    text = path.read_text()
    if text.count(old) != 1:
        sys.exit(f"make.py: {path.name} has {text.count(old)} times the text\n{old}")
    path.write_text(text.replace(old, new))


# The proof that the two semantics take the same steps up to such a place.
BESIDE = ("Alike", "Faults", "Bodies", "Reading", "FaultRuns")

# Rattle's own rules, kept beside the changed ones: from each file the definitions that reach `run_statement`, between two lines that are there once.
# What comes before them (values, trees, threads, states) is not changed, and the two semantics share it.
OWN = [
    ("denotation/src/Denotation.antt", "abbrev mutual\n", None),
    ("denotation/src/Program.antt", "mod _ (program : Program) where\n", None),
    ("machine/src/Thread.antt", "pub data ThreadStep (program : Program)", None),
    ("machine/src/Machine.antt", "-- One step of thread `me`.\n", "-- The state that is about to make a program's first call.\n"),
]
SHARED = {
    "RattleDenotation.Denotation": "Flow, after_block, after_iteration, after_scope, aborting, and_then, can_enter, choose_nans, exiting, finish_with, load_constant, normally, of_trait, "
                                   "or_fault, reserving, returning, run_action, run_actions, run_rvalue, run_transfer, total_size, with_terms, write",
    "RattleDenotation.Program": "Program",
    "RattleMachine.Thread": "Caller, Computation, Thread, at_node, new_thread",
    "RattleMachine.Machine": "Outcome, State, aborted, awaken, ending, faulted, halted, is_asleep, returned, running, runs_out, stopped",
}


def own_rules():
    """The text of a module with Rattle's own `run_statement` and all that is built on it, word for word."""
    uses, parts = {}, []
    for name, start, end in OWN:
        text = (REPO / "rattle/logic/semantics" / name).read_text()
        for mark in (start, end):
            if mark and text.count(mark) != 1:
                sys.exit(f"make.py: {name} has {text.count(mark)} times the text\n{mark}")
        parts.append(text[text.index(start):text.index(end) if end else len(text)].rstrip() + "\n")
        for module, names in re.findall(r"^from (\S+) use((?:\n    | )[^\n]*(?:\n    [^\n]*)*)$", text, re.M):
            uses.setdefault(module, set()).update(n.strip() for n in names.replace("\n", " ").split(",") if n.strip())
    for module, names in SHARED.items():
        uses[module] = set(names.split(", "))
    body = "\n".join(parts)
    lines = [f"from {module} use {', '.join(sorted(names))}\n" for module, names in sorted(uses.items())]
    return "-- Written by panicking/make.py: Rattle's own rules, word for word.\n\n" + "".join(lines) + "\n" + body


def lay_out(folder, out, seen):
    """Copies the project in `folder` (from the repository's root) and what it mounts, to the same places under `out`."""
    if folder in seen:
        return
    seen.add(folder)
    for library in ("antt", "rattle/antt"):
        if folder.is_relative_to(library):
            link = out / library
            if not link.is_symlink():
                link.parent.mkdir(parents=True, exist_ok=True)
                link.symlink_to((REPO / library).resolve())
            return
    shutil.copytree(REPO / folder, out / folder, dirs_exist_ok=True, ignore=shutil.ignore_patterns("tests", "tools", "panicking", ".lake", "build"))
    for mount in json.loads((REPO / folder / "antt-project.json").read_text()).get("mounts", {}).values():
        lay_out(Path(os.path.normpath(folder / mount)), out, seen)


def main():
    bare = sys.argv[2:] == ["--bare"]
    if len(sys.argv) != 2 + bare or Path(sys.argv[1]).exists():
        sys.exit("usage: make.py OUT [--bare], where the folder OUT doesn't exist yet")
    out = Path(sys.argv[1]).resolve()
    ours = out / "vspa-model/translation"
    lay_out(PROJECT.relative_to(REPO), out, set())

    denotation = out / "rattle/logic/semantics/denotation/src"
    change(denotation / "Denotation.antt",
           "      run_rvalue context.declarations.target rvalue (evaluate context locals rvalue)\n"
           "      >>= finish_with context types locals target\n",
           "      cond (panics context locals rvalue) (aborting user_abort) (\n"
           "      run_rvalue context.declarations.target rvalue (evaluate context locals rvalue)\n"
           "      >>= finish_with context types locals target)\n")
    change(denotation / "Denotation.antt",
           "      choose_nans (read context locals source) >>= λ nans.\n"
           "      run_action (store_action context locals place source nans) >>= λ _. pure (normally locals)\n",
           "      cond (place_panics context locals place) (aborting user_abort) (\n"
           "      choose_nans (read context locals source) >>= λ nans.\n"
           "      run_action (store_action context locals place source nans) >>= λ _. pure (normally locals))\n")
    change(denotation / "Denotation.antt", "from RattleDenotation.Expressions use", "from RattleDenotation.Panics use panics, place_panics\nfrom RattleLanguage.Syntax use user_abort\nfrom RattleDenotation.Expressions use")
    change(denotation / "Lib.antt", "pub mod Expressions\n", "pub mod Expressions\npub mod Panics\n")
    shutil.copy(PROJECT / "src/Panics.antt", denotation / "Panics.antt")
    names = re.findall(r"^abbrev pub (\w+) :", (PROJECT / "src/Panics.antt").read_text(), re.M)
    (ours / "src/Panics.antt").write_text("pub from RattleDenotation.Panics use " + ", ".join(names) + "\n")
    shutil.copy(HERE / "Assigned.antt", ours / "src/Assigned.antt")
    for name in ("Rule", *BESIDE):
        shutil.copy(HERE / f"{name}.antt", ours / f"src/{name}.antt")
    change(ours / "src/Lib.antt", "pub mod Panics\n", "pub mod Panics\npub mod Plain\npub mod Rule\n" + "".join(f"pub mod {name}\n" for name in BESIDE))
    (ours / "src/Plain.antt").write_text(own_rules())
    if not bare:
        change(ours / "src/Translate.antt", "  bare = types.bare;\n", "  bare = false;\n")


main()
