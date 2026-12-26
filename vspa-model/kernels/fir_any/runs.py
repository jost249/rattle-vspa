"""runs.py DIR: writes FirAnyRuns0.lean to FirAnyRuns5.lean into DIR, the runs of the checks for 13 to 33 taps. FirAny.lean asks for all of them."""
import sys

for k in range(6):
    with open(f"{sys.argv[1]}/FirAnyRuns{k}.lean", "w") as f:
        f.write("import FirAnyText\nopen FirAny Vspa.Backend.Fir\n")
        for t in range(13 + k, 34, 6):
            f.write(f"theorem FirAny.run{t} : checks text 0 3 (-12) plan splan {t} = true :=\n  checks_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n")
