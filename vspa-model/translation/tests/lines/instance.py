#!/usr/bin/env python3
"""Writes the AnTT module of one `LineProgram` (src/LinesProgram.antt), from its MIR folder:
    instance.py CRATE MIR FN [NAME] > src/MODULE.antt
CRATE is the program's crate, MIR the folder of its specialized MIR (tests/*/mir), FN a file with the driver's code of the function that `main` calls
(PrintFn.lean MIR - main/FUNCTION AT,SIZE,REPLY). NAME is what the module calls the program, the crate's name without `_message` if it is not given. All that it writes besides the data is shown by `refl`, so a wrong term is refused by `antt check`.
"""
import os
import re
import sys

# The proof that a kernel makes as many words as it says (src/LineKernels.antt; src/FftKernels.antt for the Fourier transforms), and which kind it is (src/LineRoutines.antt): over lines, or `with` one more number.
KERNELS = {"own_cmul_conj": ("cmul_conj_proper", "line"), "own_fir16": ("fir16_proper", "line"), "own_dot_conj": ("dot_conj_proper", "line"),
           "own_corr32": ("corr32_proper", "line"), "own_fir_any": ("fir_any_proper", "with"),
           "own_cmul_conj_sf": ("cmul_conj_sf_proper", "line")}
KERNELS |= {f"own_{it}": (it + "_proper", "line") for it in ("fft16", "fft32", "fft64", "fft128_1", "fft128_2", "fft128_3")}
# What tests/agree/PrintFn.lean wants to know of the kernel (the file `own` of a folder): its arguments and that it has no result. It compares that with the MIR.
ARGUMENTS = {"line": "pppi", "with": "pppii"}


def refuse(why):
    sys.exit("error: " + why)


def of_path(path):
    """`ItemId::child` (compiler/base/src/item.rt)."""
    it = 0xcbf29ce484222325
    for name in path.split("::"):
        for byte in name.encode() + b"\xff":
            it = (it ^ byte) * 0x100000001b3 % 2 ** 64
    return it


def program(crate, mir):
    """The program's data, as a dictionary."""
    read = lambda name: open(os.path.join(mir, name)).read().strip()
    if read("target") != "vspa2":
        refuse("the MIR is not for vspa2")
    functions = [line.split() for line in read("functions").splitlines()]
    foreign = [line.split() for line in read("foreign").splitlines()]
    own = [(number, name.split("::")[-1]) for number, name in functions if number not in [f[0] for f in foreign]]
    if [name for _, name in own][:1] != ["main"]:
        refuse("the first function is not `main`")
    if len(own) == 1:
        refuse("`main` calls no function of the program between the message's arrival and its answer: the optimizer has put it into `main`, where the theorem finds "
               "no call to speak of.\nWrite `#[inline(never)]` on the function that `main` calls with the message (as rattle/fir_message/src/main.rt does), and dump the MIR again")
    if len(own) != 2 or not foreign:
        refuse(f"a line program has `main`, one function and one kernel or more; this one has {len(own)} functions and {len(foreign)} kernels")
    (_, _), (number, callee) = own
    kernels = [(kernel, sym, sym.removeprefix("own_")) for kernel, sym in foreign]
    for _, sym, _ in kernels:
        if sym not in KERNELS:
            refuse(f"the kernel {sym} is not in src/LineKernels.antt or src/FftKernels.antt, or tests/lines/instance.py doesn't know its proof")
    # The theorem tells kernels apart by their symbols and ids, and it would not notice two with one symbol that compute different things.
    if len({sym for _, sym, _ in kernels}) != len(kernels):
        refuse("two kernels have the same symbol")
    if "M.static_pointer" in read(f"{number}.mir"):
        refuse(f"`{callee}` reads a constant table. The theorems allow it (`LineProgram.tables`), but this script writes no tables yet")
    main = read("1.mir")
    if f"(M.call 10 (M.function {number} []) (M.copy 0 ∷ []))" not in main:
        refuse(f"`main` doesn't call `{callee}` with the message alone")
    size = int(re.search(r"M\.binary M\.eq M\.isize \(M\.copy 6\) \(M\.constant M\.isize (\d+)\)", main)[1])
    if size % 128:
        refuse(f"the message of {size} bytes is not whole lines")
    given = dict(line.split() for line in read("ids").splitlines())
    names = {number: "callee_id"} | {kernel: short + "_id" for kernel, _, short in kernels}
    for i in read("types").split():
        text = read(f"{i}.type")
        kind = ("room_id" if "M.const_term 0 ∷" in text else "line_id" if "align = 128" in text else "uninit_id" if "maybe_uninit" in text else
                "slice_id" if "M.usize" in text else "pair_id" if "parameter_count = 2" in text else refuse(f"type {i} is none of a line program"))
        if kind in names.values():
            refuse(f"two types look like {kind}")
        names[i] = kind
    text = re.sub(r"M\.(function|named_term) (\d+) ", lambda it: f"M.{it[1]} {names[it[2]]} ", read(number + ".mir"))
    form = re.fullmatch(r"some record \{generics = (.*); parameters = M\.non_null ∷ \[\]; result = M\.unit; variables = (.*?); body = (.*)\}", text)
    if not form:
        refuse(f"`{callee}` doesn't take the message alone and return nothing")
    ids = {name: int(given[i]) for i, name in names.items()}
    # The crate with `main` is `app` in the folder, and has its own name in the verdict.
    for i, name in (("1", "main"), (number, callee)):
        if int(given[i]) != of_path("app::" + name):
            refuse(f"the folder's id of `{name}` is not that of `app::{name}`")
    # The function that the verdict has a contract of, and not its adapter (`adapter_id`, compiler/lower/specs/Foreign.antt), which older dumps name.
    for kernel, _, _ in kernels:
        if int(given[kernel]) != of_path(dict(functions)[kernel]):
            refuse(f"the folder's id of the kernel is not that of `{dict(functions)[kernel]}`; dump the MIR again with the present tool")
    if len({given[kernel] for kernel, _, _ in kernels}) != len(kernels):
        refuse("two kernels have the same id")
    ids["main_id"], ids["callee_id"] = of_path(crate + "::main"), of_path(f"{crate}::{callee}")
    return dict(crate=crate, callee=callee, kernels=[(sym, short) for _, sym, short in kernels], size=size, ids=ids, names=names, generics=form[1], variables=form[2], body=form[3], number=number)


def module(p, fn, name=None):
    form = re.fullmatch(r'record \{ name = "(\w+)"; params = 1; locals = (\d+); body = (.*) \}', open(fn).read().strip())
    if not form or form[1] != p["callee"]:
        refuse(f"{fn} is not the driver's code of `{p['callee']}`")
    kernels, name, ids = p["kernels"], name or p["crate"].removesuffix("_message"), p["ids"]
    code = re.sub(r"\bown_(own_\w+)", lambda it: dict(kernels)[it[1]] + "_twin" if it[1] in dict(kernels) else it[0], form[3])
    if "V.addr_of" in code:
        refuse(f"`{p['callee']}` keeps an array in its own frame, or something else whose address it takes: what the theorem says of the run is less than Lean asks of such a function")
    if "own_own_" in code:
        refuse("the function calls another kernel")
    used = [n for n in ("pair_id", "slice_id", "uninit_id") if n in p["generics"] + p["body"]]
    used_types = [n for n in ("line_id", "room_id") if n in p["generics"] + p["body"]]
    kinds = [kind for kind in ("line", "with") if kind in [KERNELS[sym][1] for sym, _ in kernels]]
    known = {module: ", ".join(f"{KERNELS[sym][0]}, {sym}" for sym, _ in kernels if sym.startswith("own_fft") == (module == "FftKernels")) for module in ("FftKernels", "LineKernels")}
    uses = "".join(f"from VspaTranslation.{module} use {names}\n" for module, names in known.items() if names)
    kernel_ids = "\n".join(f"abbrev pub {short}_id : FunctionId\n{short}_id = {ids[short + '_id']:#x}\n" for _, short in kernels)
    routines = "\n".join(f"""abbrev {short}_routine : Routine
{short}_routine = {KERNELS[sym][1]}_routine "{sym}" {sym}

abbrev pub {short}_twin : V.Foreign
{short}_twin = {short}_routine.twin

pub {short}_works : Works {short}_routine
{short}_works = {KERNELS[sym][1]}_works "{sym}" {sym} {KERNELS[sym][0]}
""" for sym, short in kernels)
    return f"""-- `{p['crate']}` as a `LineProgram` (LinesProgram.antt), with all that the theorems ask of it. Made by tests/lines/instance.py from the program's MIR, not by hand;
-- tests/lines/run.sh says whether it still is that of the folder.

from Prim.Native.Nat use ◌%◌, ◌*◌, ◌+◌, ◌<◌
from Prim.Native.String use String
from RattleDenotation.Program use Program
from RattleLanguage.Syntax use Body, FunctionId, TypeId
use RattleLanguage.Syntax as M
from RattleMachine.Machine use State
{uses}from VspaTranslation.KernelList use AllWork
from VspaTranslation.LineRoutines use Routine, Works, {', '.join(f'{kind}_routine, {kind}_works' for kind in kinds)}
use VspaTranslation.LinesCallee as C
use VspaTranslation.LinesProgram as L
use VspaTranslation.LinesReturn as N
use VspaTranslation.LinesRuns as R
use VspaTranslation.LinesTwin as T
from VspaTranslation.LinesProgram use LineProgram
from VspaTranslation.MainWalk use on_chip
from VspaTranslation.MessageIds use {', '.join(used)}
use VspaTranslation.Mir as V
from VspaTranslation.Walk use NeverFaults
from std.List use List, [], ◌∷◌
from std.Path use refl, ◌≡◌

-- The ids that the compiler gives `{p['crate']}::main`, `{p['crate']}::{p['callee']}`, the kernels, `Room` and `Line`: hashes of their paths.
abbrev pub main_id : FunctionId
main_id = {ids['main_id']:#x}

abbrev pub callee_id : FunctionId
callee_id = {ids['callee_id']:#x}

{kernel_ids}
abbrev pub room_id : TypeId
room_id = {ids['room_id']:#x}

abbrev pub line_id : TypeId
line_id = {ids['line_id']:#x}

{routines}
abbrev its_generics : M.Generics
its_generics = {p['generics']}

abbrev its_variables : List M.Ty
its_variables = {p['variables']}

abbrev its_body : Body
its_body = {p['body']}

abbrev its_code : V.Stmts
its_code = {code}

abbrev pub {name} : LineProgram
{name} = record {{
  count = {p['size'] // 2}; words = {p['size'] // 4}; lines = {p['size'] // 128};
  main_id = main_id; callee_id = callee_id; room_id = room_id; line_id = line_id;
  kernels = {" ∷ ".join(f"({short}_id, {short}_routine)" for _, short in kernels)} ∷ []; tables = []; callee = "{p['callee']}";
  callee_generics = its_generics; callee_variables = its_variables; callee_body = its_body; callee_locals = {form[2]}; callee_stmts = its_code
}}

pub works : AllWork {name}.kernels
works = {nested([short + "_works" for _, short in kernels])}

pub translated : C.Translated {name}
translated = record {{ translates = refl; words = {{WORDS}}; clean = refl; found = refl; enough = refl; inks = refl; ending = refl; no_array = refl; tables = tt; apart = refl }}

pub sizes : T.Sizes {name}
sizes = record {{ bytes = record {{ some_bytes = omega; few_bytes = omega }}; same = refl; two_halves = omega; stays = refl; returns = refl; other = refl }}

pub fitting : T.Fitting {name}
fitting = record {{ room = omega; frame = omega; names = {nested(['refl'] * len(kernels))}; reply_word = refl; reply_fits = λ _ _ _. refl; tables_fit = refl; apart = refl }}

pub checks : (rest : Program) → L.Checks {name} rest
checks _ = record {{ calm = refl; there = {nested(['(refl, refl)'] * len(kernels))}; callee = refl; enters = λ _. refl; room = refl }}

pub shows : (rest : Program) (first : State) (fine : NeverFaults (on_chip (L.line_program {name} rest)) first) (at : ℕ) (even : at % 128 ≡ 0)
    → R.Facts {name} sizes.bytes.some_bytes sizes.bytes.few_bytes (L.line_program {name} rest) first fine at even
shows _ _ _ _ _ = record {{
  main = record {{
    called = refl; known = refl; tables = refl; goes = refl; checks = refl; pointer_first = λ _. refl; begins = refl; ends = λ _. refl; zero = λ _. refl; fits = refl
  }};
  made = _; makes = λ _ _ _ _ _. refl; encoded = _; stores = λ _ _ _ _ _ _ _. refl; address_before = λ _ _ _ _ _ _. refl; receive_is = λ _ _ _ _ _ _. refl;
  whole = λ _ _ _ _ _ _. refl; load_is = λ _ _ _ _ _ _. refl; address_after = λ _ _ _ _ _ _ _ _. refl; complete_is = λ _ _ _ _ _ _ _ _. refl
}}
""".replace("{WORDS}", words(code, kernels)).replace("use ◌%◌", "use ℕ, ◌%◌").replace("from Prim.Native.String use String\n", "").replace("◌*◌, ◌+◌, ◌<◌", "◌*◌").replace(", ◌*◌", "")


def nested(those):
    """A proof for each of a list (`Each`, src/KernelList.antt)."""
    return "".join(f"({it}, " for it in those) + "tt" + ")" * len(those)


def words(code, kernels):
    """`AllPlain`: each call of a kernel gives words."""
    calls = re.findall(r"\(V\.foreign (\w+)_twin\)", code)
    if set(calls) != {short for _, short in kernels}:
        refuse("the function doesn't call every kernel, or it calls another one")
    return f"((refl, trusts_from its_code {nested([call + '_works.words' for call in calls])}), tt)"


if __name__ == "__main__":
    text = module(program(*sys.argv[1:3]), *sys.argv[3:5])
    text = text.replace("from VspaTranslation.Walk use", "from VspaTranslation.Settles use trusts_from\nfrom VspaTranslation.Walk use")
    sys.stdout.write(text)
