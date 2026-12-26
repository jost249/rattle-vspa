"""table.py N > fftN_table.h: the factors for transforms of up to N = 128 or 256 points, and for the inverse ones. The first 10 lines are the table of own_fft64 (../fft64/table.py), whose check of the words `check` uses."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../fft64"))
import importlib.util
spec = importlib.util.spec_from_file_location("table64", os.path.join(os.path.dirname(os.path.abspath(__file__)), "../fft64/table.py")); T = importlib.util.module_from_spec(spec); spec.loader.exec_module(T)

def places(N):
    """(a, b) for each factor exp(-+2 pi i a / b): one line for each of the stages 0 to 3, then 2, 4, 8 and so on; every line has its eight twice."""
    rows = [[(m % 2 ** s, 2 ** (s + 1)) for m in range(8)] for s in range(4)]
    for s in range(4, N.bit_length() - 1): rows += [[(8 * i + m, 2 ** (s + 1)) for m in range(8)] for i in range(2 ** (s - 3))]
    return [p for row in rows for p in row * 2]

def table(N, inverse=False):
    T.places = lambda: places(N)
    return T.table(inverse)

if __name__ == "__main__":
    N = int(sys.argv[1]); bad = n = 0
    for inv in (False, True):
        for (a, b), (c, s) in zip(places(N), zip(*[iter(table(N, inv))] * 2)):
            x, y = T.turn(a, b); n += 2; bad += (not T.nearest(c, x)) + (not T.nearest(s, y if inv else -y))
    print(f"{n - bad} of {n} words are the nearest number", file=sys.stderr)
    if bad: sys.exit(1)
    k = len(places(N)) * 2
    print(f"/* The factors w of the passes of own_fft{N}, in single precision, real part first; from table.py. */")
    for name, inv, what in ((f"fft{N}_w", False, "exp(-2 pi i a / b), for the transform"), (f"fft{N}_w_inverse", True, f"exp(+2 pi i a / b), for the inverse transform without the factor 1/{N}")):
        t = table(N, inv); print(f"/* {what} */\nstatic const unsigned int {name}[{k}] __attribute__((aligned(128))) = {{")
        for i in range(0, k, 8): print("  " + ", ".join(f"0x{w:08x}" for w in t[i:i + 8]) + ",")
        print("};")
