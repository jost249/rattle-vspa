"""gen.py T DIR: writes corrT.sx and CorrT.lean, the correlation with a sequence of T complex values (8 to 32), into DIR. Nothing here is trusted: Lean checks the text against the formula."""
import sys

T, out = int(sys.argv[1]), sys.argv[2]
if not 8 <= T <= 32: sys.exit("corr: 8 to 32 values (for fewer, add zeros)")
NAME, MODULE = f"corr{T}", f"Corr{T}"
SEQ, OUT, S = 448, 6, 7             # the sequence is in R7, a line of y goes through R6; the loop starts with value S of the lower half


def half(h, first=False):
    """The T bundles for the lower (h = 0) or upper half of a line of y: value k is read in bundle k and added in bundle k + 2, so the half before is still on its way.
    The lower half is read from the window in R0 and R1, the upper one from R2 and R3, which hold the same two lines of x at the start."""
    bundles = []
    for k in range(T):
        ops = ["rd S0", "rd S1"]
        ops += ["ror"] if k < T - 1 else (["set.VRAptr rS1, 160", "set.rot R2R3r2"] if h == 0 else ["set.VRAptr rS1, 0", "set.rot R0R1r2"])
        if k == 2: ops.append("cmad")
        elif k > 2 or not first: ops.append("cmac")
        if h == 0:                  # lines i and i + 1 for the upper half
            if k == 1: ops.append("ld.laddr [a1]+1")
            if k == 2: ops.append("ld.laddr [a1]+1")
            if k == 4: ops.append("ld.normal R2")
            if k == 5: ops.append("ld.normal R3")
        else:                       # line i + 1, still there, and line i + 2 for the lower half of the next line
            if k == 0: ops.append("ld.normal R0")
            if k == 1: ops.append("ld.laddr [a1]-1")
            if k == 4: ops.append("ld.normal R1")
        if k == 5 and not first: ops.append("wr.hlinecplx")
        if k == 6 and h == 0 and not first: ops.append("st.laddr [a0]+1")
        bundles.append(ops)
    return bundles


text = [["clr.VRA"], [f"set.VRAptr rS0, {SEQ}", "set.VRAincr rS0, 2"], [f"set.VRArange1 rS0, {SEQ}, {SEQ + 2 * (T - 1)}"],
        [f"set.VRArange1 rV, {64 * OUT}, {64 * OUT + 32}"], ["ld.laddr [a2]+0", f"set.VRAptr rV, {64 * OUT}"], ["ld.laddr [a1]+1", "set.VRAincr rV, 32"],
        ["ld.laddr [a1]-1", "set.prec half_fixed, half_fixed, half_fixed, single, half_fixed"], ["ld.normal R7", "set.Smode S0conj, S0word, S1hlinecplx, S2zeros"],
        ["ld.normal R0", "rd S2", "set.rot R0R1r2"], ["ld.normal R1", f"set.VRAptr rSt, {OUT}"]]
start = half(0, True)
start[3].append("set.loop g0, " + str(2 * T))
loop = start[S:] + half(1) + half(0)[:S]
loop[0].append("loop_begin")
loop[-1].append("loop_end")
text += start[:S] + loop + [["rts", "rmad"], ["nop"], ["nop"]]
bundles = len(text) - len(loop)

with open(f"{out}/{NAME}.sx", "w") as f:
    f.write(f"""// Correlation with a sequence of {T} complex values, half_fixed (written by kernels/corr/gen.py):
//   y[j] = conj(s[0]) * x[j] + conj(s[1]) * x[j + 1] + ... + conj(s[{T - 1}]) * x[j + {T - 1}]     for the 32n samples of y
//   void own_{NAME}(cfixed16 *y, const cfixed16 *x, const cfixed16 *s, unsigned n)
// {2 * T}n + {bundles} bundles. All buffers start at a line, n >= 1. x is loaded for n + 2 lines, s for one.
// The rmad at the end is for the next kernel: its first wr.straight must not find a cmac.
    .section .text
    .global _own_{NAME}
    .type _own_{NAME}, @function
_own_{NAME}:
""" + "".join("    " + "; ".join(b) + ";\n" for b in text) + f"    .size _own_{NAME}, . - _own_{NAME}\n")

with open(f"{out}/{MODULE}.lean", "w") as f:
    f.write(f"""/- `own_{NAME}` (written by kernels/corr/gen.py): the checks of the text; formula and proof are in VspaModel/Backend/CorrKernel.lean. -/
import VspaModel.Backend.CorrKernel

namespace {MODULE}
open Vspa Vspa.Machine Vspa.Proofs

def source : String := include_str "{NAME}.sx"
def text : MProg := text_of% source

def kernel : Backend.LineKernel :=
  Backend.Corr.kernel {T} (by decide) source text "_own_{NAME}" 0 (line_plan_of% text 0) (plan_of% text 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Its function, as it is printed for Rattle. -/
def formula : Backend.Formula := Backend.Corr.formula "{NAME}" {T}
theorem formula_ok : formula.Of kernel := Backend.Corr.formula_ok "{NAME}" (by decide) rfl rfl

/-- For `make prog KERNELS={MODULE}:{MODULE}.kernels`. -/
def kernels : List Backend.FullKernel := [kernel.full]
end {MODULE}
""")
