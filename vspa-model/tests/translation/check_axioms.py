"""Runs Axioms.lean and fails if a theorem there depends on an axiom that is not standard.

    python3 -I tests/translation/check_axioms.py     (in vspa-model, after `lake build`)
"""
import re
import subprocess
import sys

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
SRC = "tests/translation/Axioms.lean"

run = subprocess.run(["lake", "env", "lean", SRC], capture_output=True, text=True)
out = run.stdout + run.stderr
if run.returncode != 0:
    print(out)
    sys.exit(f"axioms: {SRC} failed")

wanted = len(re.findall(r"^#print axioms", open(SRC).read(), re.M))
deps = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", out)
free = re.findall(r"'([^']+)' does not depend on any axioms", out)
bad = 0
for name, axioms in deps:
    other = {a.strip() for a in axioms.split(",")} - STANDARD
    if other:
        bad += 1
        print(f"axioms: {name} uses {', '.join(sorted(other))}")
if len(deps) + len(free) != wanted:
    bad += 1
    print(f"axioms: {len(deps) + len(free)} answers for {wanted} theorems")
print(f"axioms: {wanted} theorems, {bad} bad")
sys.exit(1 if bad else 0)
