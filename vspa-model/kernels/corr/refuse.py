"""refuse.py T DIR LEAN...: the check, run by the command LEAN..., has to refuse the changed texts in DIR and the right text as a correlation with a value less. It prints why."""
import os, re, subprocess, sys

taps, out, lean = int(sys.argv[1]), sys.argv[2], sys.argv[3:]
cases = [("the right text", f"corr{taps}", taps, True)] + [(t, t, taps, False) for t in ("taps", "start", "window")] + [("a value less", f"corr{taps}", taps - 1, False)]
path = os.path.abspath(f"{out}/changed.lean")
with open(path, "w") as f:
    f.write("import VspaModel.Backend.CorrKernel\nopen Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs\n")
    for i, (name, text, t, ok) in enumerate(cases):
        sh = f"(Backend.Corr.shape {t})"
        f.write(f"""def source{i} : String := include_str "{text}.sx"
def text{i} : MProg := text_of% source{i}
#guard accepts text{i}.code text{i}.loopEnd (line_plan_of% text{i} 0) 0 {sh} == {str(ok).lower()}
#eval IO.println s!"{name}: {{" ".intercalate (why text{i}.code text{i}.loopEnd 0 {sh})}}"
""")
r = subprocess.run(lean + [path], capture_output=True, text=True)
print((r.stdout + r.stderr)[:4000])
if r.returncode: sys.exit(r.returncode)

# a loop without a size: the file must not compile, and the size must be the reason
bare, n = re.subn(r"(set\.loop g0), \d+;", r"\1;", open(f"{out}/corr{taps}.sx").read())
open(f"{out}/bare.sx", "w").write(bare)
path = os.path.abspath(f"{out}/bare.lean")
with open(path, "w") as f:
    f.write("""import VspaModel.Backend.CorrKernel
open Vspa Vspa.Machine Vspa.Proofs
def source : String := include_str "bare.sx"
def text : MProg := text_of% source
def plan := line_plan_of% text 0
""")
r = subprocess.run(lean + [path], capture_output=True, text=True); said = r.stdout + r.stderr
print("no size:", said[:400])
sys.exit(0 if n == 1 and r.returncode and "size" in said else "a loop without a size is accepted")
