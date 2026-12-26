#!/usr/bin/env python3
"""Tampered programs and certificates have to be refused (target `prog-neg` of the Makefile).

    python3 -I tests/translation/prog_neg.py GENERATED.lean WORKDIR [CASES]

GENERATED.lean is what ProgFile.lean wrote. Each case changes one thing in it, and Lean must not accept
the result. CASES, a regular expression, takes only the cases whose names have it. Run from the top of vspa-model."""
import re
import subprocess
import sys
from pathlib import Path

src = Path(sys.argv[1]).read_text()
work = Path(sys.argv[2])
work.mkdir(parents=True, exist_ok=True)


def nums(field, f):
    """Apply f to the number list of `field := [..]`."""
    m = re.search(rf"^  {field} := \[([0-9, ]+)\]$", src, re.M)
    xs = f([int(x) for x in m.group(1).split(",")])
    return src[:m.start(1)] + ", ".join(map(str, xs)) + src[m.end(1):]


def cert(f):
    """Apply f to the first block with at least three ops of the certificate."""
    at = src.index("def prgCert")
    for m in re.compile(r"\((\d+), (true|false), (\d+), \[([0-9, ]+)\]\)").finditer(src, at):
        pl = [int(x) for x in m.group(4).split(",")]
        new = f(int(m.group(1)), m.group(2), int(m.group(3)), pl) if len(pl) > 2 else None
        if new:
            n, t, k, pl = new
            return src[:m.start()] + f"({n}, {t}, {k}, [{', '.join(map(str, pl))}])" + src[m.end():]
    raise SystemExit("no block for this case")


def once(a, b):
    assert re.search(a, src, re.M), a
    return re.sub(a, b, src, count=1, flags=re.M)


cases = {
    "a function one op late": nums("at_", lambda x: x[:-1] + [x[-1] + 1]),
    "a need one too small": nums("need", lambda x: [x[0] - 1] + x[1:]),
    "frames too small": once(r"^  frames := \d+$", "  frames := 1"),
    "a parameter more": once(r"params := (\d+)", lambda m: f"params := {int(m.group(1)) + 1}"),
    "the code changed": once(r"\.assign (\d+) ", lambda m: f".assign {int(m.group(1)) + 1} "),
    "a limit below the frames": src.replace(re.search(r"prg\.ok (\d+)#32", src).group(1) + "#32", "1#32"),
    "a stack that ends beyond the data memory": once(r"^(theorem prg_stackIn : \()\d+#32", r"\g<1>16129#32"),
    "two dependent ops in one bundle": cert(lambda n, t, k, pl: (n, t, k, [0] * len(pl))),
    "the last op a bundle past the end": cert(lambda n, t, k, pl: (n, t, k, pl[:-1] + [k])),
    "an op dropped": cert(lambda n, t, k, pl: (n - 1, t, k, pl[:-1])),
    "a block one bundle short": cert(lambda n, t, k, pl: (n, t, k - 1, pl)),
}

# Functions of one name in Rattle are numbered (`wrapping_add_1`, `wrapping_add_2`): a call wired to the other one, in the compiled code
# or in the source program. Lean refuses either, because the two no longer belong together. Where both are changed alike it is another
# program, and AnTT's agreement test refuses that (translation/tests/agree/run.sh).
def rewired(start, end):
    """The first call between the two places of a function that shares its name with others, wired to one of them."""
    fns = {m.group(1): m.group(2) for m in re.finditer(r'\{ name := "(\w+)", params := (\d+)', src)}
    for m in re.compile(r'\.fn "(\w+)_(\d+)"').finditer(src, start, end):
        name = f"{m.group(1)}_{m.group(2)}"
        others = [f for f in fns if f != name and re.fullmatch(re.escape(m.group(1)) + r"_\d+", f) and fns[f] == fns.get(name)]
        if others:
            return src[:m.start()] + f'.fn "{others[0]}"' + src[m.end():]
    return None


code, source = src.index("def prg : Prg"), src.index("def prgSrc : Program")
assert code < source
if rewired(source, len(src)):
    cases |= {
        "a call wired to the other function of its name, in the code": rewired(code, source),
        "a call wired to the other function of its name, in the source": rewired(source, len(src)),
    }
else:
    print("left out: a call wired to the other function of its name: no call here has another one")

# with homes for the locals (not with HOMES=0): the allocation of the first function that keeps registers
ALLOC = r"\{ regs := \[([0-9, ]*[1-9][0-9, ]*)\], dead := (\d+), fused := (\d+), saves := \[%s\], arrays := (\d+)(, adrs := \[([0-9, ]+)\])?(, hw := true)?(, free := \d+)? \}"
m = re.search(ALLOC % r"(\(.*?\))", src) or re.search(ALLOC % "()", src)  # or, if none does, of the first with homes
assert m or not re.search(r"\{ regs := \[[0-9, ]*[1-9]", src), "no function for the cases with homes"
if m:
    regs, dead, fused, arrays = [int(x) for x in m.group(1).split(",")], int(m.group(2)), int(m.group(3)), int(m.group(5))

    def alloc(regs=regs, dead=dead, fused=fused, saves=m.group(4), arrays=arrays, adrs=m.group(6) or ""):
        return (src[:m.start()] + f"{{ regs := {regs}, dead := {dead}, fused := {fused}, saves := [{saves}], arrays := {arrays}{adrs}{m.group(8) or ''}{m.group(9) or ''} }}" +
                src[m.end():])

    a, b = [r for r in range(12) if regs[r]][:2]
    cases |= {
        "two registers' locals in one": alloc([regs[a] | regs[b] if r == a else 0 if r == b else x for r, x in enumerate(regs)]),
        "locals in a scratch register": alloc([regs[a] if r == 5 else 0 if r == a else x for r, x in enumerate(regs)]),
        "locals called dead that are read": alloc([0 if r == a else x for r, x in enumerate(regs)], dead | regs[a]),
        "locals called flags that are not": alloc([0 if r == a else x for r, x in enumerate(regs)], fused=fused | regs[a]),
    }
    if m.group(4):
        cases |= {
            "a kept register not saved": alloc(saves=m.group(4).split("), ", 1)[1] if "), " in m.group(4) else ""),
            "the save word in an array": alloc(arrays=arrays | 1 << int(re.search(r", (\d+)\)", m.group(4)).group(1))),
        }

    # addresses in a registers
    if m.group(6):
        adrs = [int(x) for x in m.group(7).split(",")]
        k = [i for i in range(10) if adrs[i]][0]

        def with_adrs(f):
            return ", adrs := " + str([f(i, x) for i, x in enumerate(adrs)])

        cases |= {
            "a local in an a register": alloc([0 if r == a else x for r, x in enumerate(regs)], adrs=with_adrs(lambda i, x: regs[a] if i == 9 else x)),
            "a local in a g and an a register": alloc(adrs=with_adrs(lambda i, x: regs[a] if i == 9 else x)),
            "addresses in a g register": alloc([x | adrs[k] if r == a else x for r, x in enumerate(regs)], adrs=with_adrs(lambda i, x: 0 if i == k else x)),
            "addresses in a0, which can be circular": alloc(adrs=with_adrs(lambda i, x: adrs[k] if i == 0 else 0 if i == k else x)),
        }
    # `hw` stands only at a function with a hardware loop (ProgFile.lean)
    if ", hw := true" in src:
        cases["the loops of a function called software loops"] = src.replace(", hw := true", "", 1)
    else:
        print("left out: the loops of a function called software loops: no function has a hardware loop")
    if "(fun _ => hTop)" in src:
        cases["the premise on the last word left out"] = src.replace("(fun _ => hTop)", "(Prg.no_data rfl)")

# with a new order of the ops (SCHED=1)
at = src.find("def prgOrders")
if at >= 0:
    def order(f):
        """Apply f to the first block with a new order for which it gives another one."""
        for m in re.compile(r"^  \[((?:some \d+|none)(?:, (?:some \d+|none))*)\]", re.M).finditer(src, at):
            old = m.group(1).split(", ")
            new = f(list(old))
            if new and new != old:
                return src[:m.start(1)] + ", ".join(new) + src[m.end(1):]
        raise SystemExit("no block for this case")

    if re.search(r"^  \[some", src[at:], re.M):
        cases |= {
            "a new order with an op left out": order(lambda ks: ks[:-1] + ["none"] if ks[-1] != "none" else None),
            "a new order one op longer": order(lambda ks: ks + ["none"]),
            "a new order one op shorter": order(lambda ks: ks[:-1]),
            "the ops from the last to the first": order(lambda ks: [f"some {len(ks) - 1 - i}" for i in range(len(ks))]),
        }

if len(sys.argv) > 3:
    cases = {name: text for name, text in cases.items() if re.search(sys.argv[3], name)}
    if not cases:
        raise SystemExit("no case of these names")

bad = 0
for i, (name, text) in enumerate(cases.items()):
    f = work / f"Neg{i}.lean"
    f.write_text(text or src)
    r = subprocess.run(["lake", "env", "lean", str(f)], capture_output=True, text=True)
    refused = r.returncode != 0 and text not in (None, src)
    print(f"{'refused' if refused else 'ACCEPTED'}: {name}")
    bad += not refused
r = subprocess.run(["lake", "env", "lean", sys.argv[1]], capture_output=True, text=True)
print(f"{'accepted' if r.returncode == 0 else 'REFUSED'}: the file itself")
bad += r.returncode != 0
print(f"{bad} bad")
sys.exit(bad != 0)
