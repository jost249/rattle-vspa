"""gen.py T DIR: writes fir_tapsT.sx and FirTapsT.lean for a filter with T taps (8 to 33) into DIR. Nothing here is trusted: Lean checks the text against the formula."""
import sys

T, out = int(sys.argv[1]), sys.argv[2]
if not 8 <= T <= 33: sys.exit("fir: 8 to 33 taps (for fewer, add zeros)")
NAME, MODULE = f"fir_taps{T}", f"FirTaps{T}"
TAPS, OUT, S = 448, 6, 7            # the taps are in R7, a line of y goes through R6; the loop starts with tap S of an even line
# The next line of x has to be in its window before the other window is done. From 11 taps on there is time for that behind tap S, else a line more is loaded ahead.
LOAD, LOW, HIGH = (7, 8, 10) if T >= 11 else (2, 3, 5)
AHEAD = 2 if T >= 11 else 3


def line(j, first=False):
    """The T bundles of line j: tap k is read in bundle k and added in bundle k + 2, so the line before is still on its way."""
    use, other = (0, 2) if j % 2 == 0 else (2, 0)
    bundles = []
    for k in range(T):
        ops = ["rd S0", "rd S1"]
        ops += ["ror"] if k < T - 1 else [f"set.VRAptr rS1, {64 * other}", f"set.rot R{other}R{other + 1}r2"]
        if first and k == 0: ops.append("rd S2")
        if k == 2: ops.append("rmad")
        elif k > 2 or not first: ops.append("rmac")
        if k == LOAD: ops.append("ld.laddr [a1]+1")
        if k == LOW: ops.append(f"ld.normal R{other}")
        if k == HIGH: ops.append(f"ld.normal R{other + 1}")
        if k == 5 and not first: ops.append("wr.straight")
        if k == 6 and not first: ops.append("st.laddr [a0]+1")
        bundles.append(ops)
    return bundles


text = [["clr.VRA"], [f"set.VRAptr rS0, {TAPS}", "set.VRAincr rS0, 1"], [f"set.VRArange1 rS0, {TAPS}, {TAPS + T - 1}"],
        ["ld.laddr [a2]+0", f"set.VRAptr rV, {64 * OUT}"], ["ld.laddr [a1]+1", f"set.VRAptr rSt, {OUT}"],
        ["ld.laddr [a1]+1", "set.prec half_fixed, half_fixed, half_fixed, single, half_fixed"],
        ["ld.normal R7", "set.Smode S0hword, S1straight, S2zeros"], ["ld.normal R0", "set.rot R0R1r2"], ["ld.normal R1"]]
start = line(0, True)
start[3].append(f"set.loop g0, {2 * T}")
loop = start[S:] + line(1) + line(2)[:S]
loop[0].append("loop_begin")
loop[-1].append("loop_end")
text += start[:S] + loop + [["rts"], ["nop"], ["nop"]]
bundles = len(text) - len(loop)

with open(f"{out}/{NAME}.sx", "w") as f:
    f.write(f"""// A filter with {T} real taps for complex samples, half_fixed (written by kernels/fir/gen.py):
//   y[j] = h[0] * x[j] + h[1] * x[j + 1] + ... + h[{T - 1}] * x[j + {T - 1}]     for the 64n samples of y
//   void own_{NAME}(cfixed16 *y, const cfixed16 *x, const fixed16 *h, unsigned n)
// {2 * T}n + {bundles} bundles, one for each tap of a line of y. All buffers start at a line, n >= 1. x is loaded for 2n + {AHEAD} lines.
    .section .text
    .global _own_{NAME}
    .type _own_{NAME}, @function
_own_{NAME}:
""" + "".join("    " + "; ".join(b) + ";\n" for b in text) + f"    .size _own_{NAME}, . - _own_{NAME}\n")

with open(f"{out}/{MODULE}.lean", "w") as f:
    f.write(f"""/- `own_{NAME}` (written by kernels/fir/gen.py): the checks of the text; formula and proof are in VspaModel/Backend/FirKernel.lean. -/
import VspaModel.Backend.FirKernel

namespace {MODULE}
open Vspa Vspa.Machine Vspa.Proofs

def source : String := include_str "{NAME}.sx"
def text : MProg := text_of% source

def kernel : Backend.LineKernel :=
  Backend.Fir.kernel {T} {AHEAD} [] (by decide) (by decide) source text "_own_{NAME}" 0 (line_plan_of% text 0) (plan_of% text 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel)

/-- For `make prog KERNELS={MODULE}:{MODULE}.kernels`. -/
def kernels : List Backend.FullKernel := [kernel.full]
end {MODULE}
""")
