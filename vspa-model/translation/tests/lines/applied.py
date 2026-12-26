#!/usr/bin/env python3
"""The module that applies the theorem of the line programs to one program's verdict, and its controls (tests/lines/applied.sh):
    applied.py PROGRAM module|controls|crates
`module` is tests/lines/Applied.antt with the program's names; `controls` are lines for applied.sh, each with one thing changed in that module; `crates` are the kernels' crates, each with the name that its proof (`proofs/Kept.antt`) gets here, and the crates between them and the program, with `-`.
The size and the ids come from the program's module in src/, that instance.py made. Nothing here is trusted: a wrong name or number is refused by the check.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
# The lines that each kernel loads of its two inputs for the count `n`.
KERNELS = {"cmul_conj": ("n + 4", "n + 4"), "fir16": ("n + 2", "1"), "dot_conj": ("2 * n + 4", "2 * n + 3"), "corr32": ("n + 2", "1"), "fir_any": ("2 * n + 3", "1"),
           "cmul_conj_sf": ("2 * n + 4", "2 * n + 4"), "fft64": ("2 * n", "10"), "fft128_1": ("4 * n", "3"), "fft128_2": ("8 * n", "6"), "fft128_3": ("8 * n", "18")}
# The kernels of each program, in the order of the MIR folder.
PROGRAMS = {"symbol": ["cmul_conj"], "fir": ["fir16"], "dot": ["dot_conj"], "corr": ["corr32"], "taps": ["fir_any"], "detect": ["fir16", "corr32"], "ofdm": ["fft64", "cmul_conj_sf"],
            "spectrum": ["fft128_1", "fft128_2", "fft128_3"]}
# The crates of the kernels, and of what calls them, in the order in which the verdict links them, where that is another one. A wrong order is refused.
LINKED = {"detect": ["kernel_corr32", "kernel_fir16"], "spectrum": ["fft128", "kernel_fft128_3", "kernel_fft128_2", "kernel_fft128_1"]}
# Kernels with one more number.
WITH = {"fir_any"}


def formula(kernel):
    """The definitions that give the kernel's words, where the crate has them as a formula of its own: they have to be opened here and there (tests/lines/formulas.sh)."""
    text = open(os.path.join(HERE, "../../src", words_in(kernel) + ".antt")).read()
    return [it for it in re.findall(r"^unfoldable pub (\w+) :", text, re.M) if re.fullmatch(kernel + r"_(sample|stage\d|word)", it)]


if len(sys.argv) != 3 or sys.argv[1] not in PROGRAMS or sys.argv[2] not in ("module", "controls", "crates"):
    sys.exit(f"usage: applied.py {'|'.join(PROGRAMS)} module|controls|crates")
name, wanted = sys.argv[1:]
kernels = PROGRAMS[name]
linked = LINKED.get(name, ["kernel_" + kernel for kernel in kernels])
source = open(os.path.join(HERE, f"../../src/{name.capitalize()}Message.antt")).read()
count = int(re.search(r"^  count = (\d+);", source, re.M)[1])
ids = {kernel: int(re.search(rf"^{kernel}_id = (0x[0-9a-f]+)$", source, re.M)[1], 16) for kernel in kernels}
reply = 3840 + 2 * count
code = {kernel: f"{'code_with' if kernel in WITH else 'line_code'} own_{kernel}" for kernel in kernels}
tame = {kernel: f"({'with_is_tame' if kernel in WITH else 'line_is_tame'} own_{kernel})" for kernel in kernels}
kept = {kernel: "Kept" + "".join(part.capitalize() for part in kernel.split("_")) for kernel in kernels}


def reads(lines):
    return f"λ {'n' if 'n' in lines else '_'}. {lines}"


def nested(those):
    return "".join(f"({it}, " for it in those) + "tt" + ")" * len(those)


def chain(those, last):
    """`cond` for each kernel's id, the first one outside."""
    return "".join(f"cond (eqb id {kernel}_id) ({those[kernel]}) (" for kernel in kernels) + last + ")" * len(kernels)


def is_kernel(kernel):
    first, second = KERNELS[kernel]
    more = kernel in WITH
    args, proper = ("n t", f"({kernel}_proper t)") if more else ("n", f"{kernel}_proper")
    opened = [f"{side}.{part}" for side in (words_in(kernel), f"{kept[kernel]}Words") for part in formula(kernel)]
    return f"""{kernel}_is : {kept[kernel]}.IsKernel {{0}} ⦃this_target = targeting vspa2⦄ own_{kernel}
{'unfolding ' + ' '.join(opened) + chr(10) if opened else ''}{kernel}_is = record {{
  f = {reads(first)};
  g = {reads(second)};
  inputs = refl;
  writes = λ _. refl;
  reads_a = λ _. refl;
  reads_b = λ _. refl;
  makes = λ {'_ _' if more else '_'} _ _. refl;
{'  bounds = λ _ _ it. it;' + chr(10) if more else ''}  words = λ {args} a b long_a long_b small_a small_b. {proper}.words n (a ∷ b ∷ []) (long_a, (long_b, tt)) (small_a, (small_b, tt));
}}
"""


def words_in(kernel):
    """The module of src/ with the kernel's formula."""
    return "FftWords" if kernel.startswith("fft") else "LineKernels"


def either():
    """`follows` for each id: that of the first kernel with this id, or that of no code."""
    test = lambda kernel: f"is_{kernel}"
    of = lambda those, last: "".join(f"cond {test(k)} ({those[k]}) (" for k in kernels) + last + ")" * len(kernels)
    lines = [f"    either : (id : ℕ) ({' '.join(map(test, kernels))} : Bool) (arguments : List Value) (result : Concrete)",
             f"        → {of(code, 'no_foreign_code id')} arguments result",
             f"          ≡ run (provenances arguments) ({of({k: tame[k] + '.script id' for k in kernels}, 'no_code_is_tame.script id')} (all_seen 0 arguments) result)"]
    for i, kernel in enumerate(kernels):
        lines.append("    either id " + "false " * i + "true " + "_ " * (len(kernels) - i - 1) + f"= {tame[kernel]}.follows id")
    return "\n".join(lines + ["    either id " + "false " * len(kernels) + "= no_code_is_tame.follows id\n"])


opened = [kernel for kernel in kernels if formula(kernel)]
names = {
    "NAME": name, "CRATE": name + "_message", "MODULE": name.capitalize() + "Message", "REPLY": str(reply),
    "KEPT": "\n".join(f"mod {kept[k]}" for k in kernels), "KEEPING": "\n".join(f"use {kept[k]} as {kept[k]}" for k in kernels),
    "QUOTED": "\n".join(f"use Quoted.{it} as {it}" for it in linked), "IDS": ", ".join(k + "_id" for k in kernels),
    "CODE": ", ".join(sorted({code[k].split()[0] for k in kernels})), "TAME": ", ".join(sorted({tame[k][1:].split()[0] for k in kernels})),
    "PROOFS": "\n".join(f"from VspaTranslation.{'FftKernels' if k.startswith('fft') else 'LineKernels'} use {k}_proper, own_{k}" for k in kernels),
    "MORE": "".join(f"use VspaTranslation.{module} as {module}\n" for module in sorted({words_in(k) for k in opened}))
            + "".join(f"use Rattle.kernel_{k}.specs.Formula as {kept[k]}Words\n" for k in opened),
    "CODES": chain(code, "no_foreign_code id"), "ARE_KERNELS": "\n".join(map(is_kernel, kernels)),
    "ALL_KEPT": "; ".join(f"kernel_{k}-{k}_kernel = {kept[k]}.keeps {{0}} ⦃this_target = targeting vspa2⦄ {k}_is _ _ kernel_code refl refl" for k in kernels),
    "KERNEL_CRATES": " ∷ ".join(it + ".code" for it in linked),
    "NO_MIR_THERE": " × ".join(f"(written.functions {k}_id ≡ none)" for k in kernels), "REFLS": ", ".join("refl" for _ in kernels),
    "SCRIPTS": chain({k: tame[k] + ".script id" for k in kernels}, "no_code_is_tame.script id"), "TESTS": " ".join(f"(eqb id {k}_id)" for k in kernels), "EITHER": either(),
    "NO_MIRS": " ".join(f"(no_mir{i or ''} : functions {k}_id ≡ none)" for i, k in enumerate(kernels)), "THERE": nested([f"(refl, no_mir{i or ''})" for i, _ in enumerate(kernels)]),
}
kernel = kernels[0]
own, first = "own_" + kernel, KERNELS[kernel][0]
more = first + " + 1" if first[-1] == "n" else first[:-1] + str(int(first[-1]) + 1)
controls = [
    ("depth", "max_type_depth = 128", "max_type_depth = 127", "`127`"),
    ("callee_id", "written.functions callee_id", "written.functions 3", "(written.functions 3) ≡ true"),
    *((f"kernel_{it}", f"cond (eqb id {it}_id)", "cond (eqb id main_id)", f"no_foreign_code {ids[it]} ≡ {code[it]}") for it in kernels),
    ("lines", "f = " + reads(first), f"f = {reads(more)}", more),
    ("tame", f"{tame[kernel]}.script id", "no_code_is_tame.script id", f"{code[kernel]} arguments result ≡ node"),
    ("written", "main_id tt) written.functions", "main_id tt) (λ _. none)", "none ≡ (loaded bare_loader written main_id"),
    ("name", f"(T.quiet {name}) (T.both", f'(record (T.quiet {name}) {{ sym = "{own}" }}) (T.both', f'T.ImageHas {name} words 3840 {reply} record {{sym = "{own}"'),
    ("code", "subst Serves", "subst InOrder", "InOrder"),
]
if wanted == "crates":
    for it in kernels:
        print("kernel_" + it, kept[it])
    for it in linked:
        if not it.startswith("kernel_"):
            print(it, "-")
elif wanted == "controls":
    for control in controls:
        print("\t".join(control))
else:
    text = open(os.path.join(HERE, "Applied.antt")).read()
    text = re.sub(r"@([A-Z_]+)@", lambda it: names[it[1]], text)
    if "*" in "".join("".join(KERNELS[it]) for it in kernels):
        text = text.replace("use ℕ, ◌+◌\n", "use ℕ, ◌*◌, ◌+◌\n", 1)
    sys.stdout.write(text)
