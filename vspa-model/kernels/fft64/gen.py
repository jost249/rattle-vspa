"""gen.py L > fftL.sx: the text of own_fftL for L = 16, 32 or 64 (README.md). It places the stages on the bundles of one loop.
A round takes 64 samples: one transform of 64 points, two of 32 or four of 16. The data is in R0 to R3, the factors in R4 to R7."""
import sys
L = int(sys.argv[1]); S = {16: 4, 32: 5, 64: 6}[L]      # points, stages
G = int(L == 32)                        # with 32 points the sources of the first stage jump from one transform to the next, behind its second rd: that takes a bundle
A, late = {}, []                        # bundle of the loop -> ops; ops with a window of bundles
def at(t, *ops): A.setdefault(t, []).extend(ops)
def within(lo, hi, op): late.append((hi - lo, lo, hi, op))
D, C, W = 9, 2, 6                       # stage distance, rd -> cmad, rd -> wr
t = [7] + [7 + G + D * s for s in range(1, 4)]; t += [t[3] + 12]; t = (t + [t[4] + D])[:S]
for s in range(S):
    for i in (0, 1, 2 + G, 3 + G) if s == 0 else range(4): at(t[s] + i, "rd S0", "rd S1", "rd S2"); at(t[s] + C + i, "cmad"); at(t[s] + W + i, f"wr.fft{s + 1}" if s < 4 else "wr.fftn")
last = t[-1] + W + 3; st = {16: (-2, -1, 0, 1), 32: (-1, 0, 1, 2), 64: (-1, 1, 2, 3)}[L]; N = last + st[3] + 1
# data: two lines of x into R0, R1; the results of every stage stay in R0 to R3
at(0, "ld.laddr [a1]+1"); at(1, "ld.laddr [a1]+1"); at(3, "ld.normal R0"); at(4, "ld.normal R1")
# twiddles: one line for each of stages 1 to 4, two for stage 5, four for stage 6
w = [(2, 4), (5, 5), (6, 6), (7, 7)]
if S > 4: w += [(t[1] + 5, 4), (t[1] + 6, 5)]
if S > 5: w += [(t[3] + 4, 6), (t[3] + 5, 7), (t[4] + 4, 4), (t[4] + 5, 5)]
for i, (b, r) in enumerate(w): at(b, "ld.laddr [a2]" + ("+1" if i < len(w) - 1 else str(1 - len(w)))); at(b + 3, f"ld.normal R{r}")
for b, r in zip(st, (0, 2, 1, 3) if S == 6 else range(4)): at(last + b, "st.laddr [a0]+1"); at(last + b - 1, f"set.VRAptr rSt, {r}")
# sources: rS0 the second half of every transform, rS2 the first
def src(lo, hi, v, inc=None):
    within(lo, hi, f"set.VRAptr rS0, {v}"); within(lo, hi, "set.VRAptr rS2, 0")
    if inc: within(lo, hi, f"set.VRAincr rS0, {inc}"); within(lo, hi, f"set.VRAincr rS2, {inc}")
src(0, t[0] - 1, L, 32 if L == 16 else 16)
if G: within(t[0] + 1, t[0] + 2, "set.VRAptr rS0, 96"); within(t[0] + 1, t[0] + 2, "set.VRAptr rS2, 64")
for s in range(1, S): src(t[s - 1] + 4 + G * (s == 1), t[s] - 1, 32 if L == 16 else 128, (64 if L == 16 else 32) if s == 1 else None)
within(0, t[0] - 1, "set.VRAptr rS1, 256"); within(0, t[0] - 1, "set.VRAincr rS1, 0")
for s in range(1, S): within(t[s - 1] + 4, t[s] - 1, f"set.VRAptr rS1, {[0, 320, 384, 448, 256, 384][s]}")
if S > 4: within(t[3] + 4, t[4] - 1, "set.VRAincr rS1, 64"); at(t[4] + 1, "set.VRAptr rS1, 256")
if S > 5: at(t[5] + 1, "set.VRAptr rS1, 256")
# results; with 32 points the second line of a stage goes to R2 and the third to R1, so that the first halves of both transforms are in R0 and R1
within(0, t[0] + W - 1, "set.VRAptr rV, 0"); within(0, t[0] + W - 1, f"set.VRAincr rV, {64 + 64 * G}")
for s in range(1, S): within(t[s - 1] + W + 3 + G * (s == 1), t[s] + W - 1, "set.VRAptr rV, 0")
if G:
    for s in range(4): at(t[s] + W + 1, "set.VRAptr rV, 64")
if S > 4: within(t[3] + W + 4, t[4] + W - 1, "set.VRAincr rV, 32")
for s in range(4, S): at(t[s] + W + 1, "set.VRAptr rV, 128")
within(0, t[0] - 1, "set.prec half_fixed, single, half_fixed, single, single"); within(t[0] + 4 + G, t[1] - 2, "set.prec single, single, single, single, single")
if S > 4: at(t[3] + W + 4, "set.creg 15, 0xB"); at(N - 1, "set.creg 15, 0xF")
sets = lambda b: sum(o.startswith("set.") for o in A.get(b, []))
mem = lambda b: any(o.startswith(("ld", "st")) for o in A.get(b, []))
for _, lo, hi, op in sorted(late):
    for b in range(lo, hi + 1):
        solo = "prec" in op
        if not any("prec" in o or "creg" in o for o in A.get(b, [])) and sets(b) + 1 <= (1 if mem(b) or solo or len(A.get(b, [])) > 2 else 2): at(b, op); break
    else: sys.exit(f"no bundle for {op} in {lo}..{hi}")
order = lambda o: (o.startswith("set."), 0)
body = [sorted(A.get(b, ["nop"]), key=order) for b in range(N)]
if __name__ == "__main__":
    body[0].append("loop_begin"); body[-1].append("loop_end")
    head = [["clr.VRA"], ["set.creg 15, 0xF"], ["set.Smode S0fftn, S1hlinecplx, S2fftn"], [f"set.loop g0, {N}"], ["nop"]]
    # the `rmad` is for the next kernel: its first `wr.straight` must not find a `cmad`. It gets an `rd` of its own, two bundles before
    tail = [["nop"], ["rd S0", "rd S1", "rd S2"], ["set.creg 15, 0xA", "rts"], ["rmad"], ["nop"]]
    print(f"    .section .text\n    .global _own_fft{L}\n    .type _own_fft{L}, @function\n_own_fft{L}:")
    for i, b in enumerate(head + body + tail): print("    " + "; ".join(b) + ";" + f"    // {i - len(head)}")
    print(f"    .size _own_fft{L}, . - _own_fft{L}")
    print("loop", N, file=sys.stderr)
