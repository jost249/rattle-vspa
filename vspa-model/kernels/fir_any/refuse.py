"""refuse.py DIR LEAN...: the check, run by the command LEAN..., has to refuse the changed texts in DIR and the right text as a filter with a tap less. It prints why."""
import os, subprocess, sys

out, lean = sys.argv[1], sys.argv[2:]
cases = [("the right text", "../fir_any", 16, 16, True)] + [(t, t, 16, 16, False) for t in ("taps", "start", "window")] + [("a tap less", "../fir_any", 16, 15, False), ("a tap more", "../fir_any", 16, 17, False)]
path = os.path.abspath(f"{out}/changed.lean")
with open(path, "w") as f:
    f.write("import VspaModel.Backend.FirCount\nopen Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs Vspa.Backend.Fir\n")
    for i, (name, text, t, formula, ok) in enumerate(cases):
        back = -11 if text == "taps" else -12
        f.write(f"""def source{i} : String := include_str "{text}.sx"
def text{i} : MProg := text_of% source{i}
#guard text{i}.code[0]? == some (takes G1 ({back}) (.reg G1))
def at{i} : MProg := withCount text{i} 0 G1 ({back}) {t}
#guard accepts at{i}.code at{i}.loopEnd (line_plan_of% at{i} 0) 0 (shape {formula} 3 [G1]) == {str(ok).lower()}
#eval IO.println s!"{name}: {{" ".intercalate (why at{i}.code at{i}.loopEnd 0 (shape {formula} 3 [G1]))}}"
""")
r = subprocess.run(lean + [path], capture_output=True, text=True)
print((r.stdout + r.stderr)[:4000])
sys.exit(r.returncode)
