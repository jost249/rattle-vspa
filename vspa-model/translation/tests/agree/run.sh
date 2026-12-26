#!/bin/bash
# Agreement test of `translate` (src/Translate.antt) with FromRattle (docs/TRANSLATION.md):
# for every function of the given MIR folders, FromRattle's translation (PrintFn.lean) and AnTT's
# `translate` of the same dumped MIR. A function that `translate` takes must translate to exactly
# FromRattle's `Fn` (checked by `refl`); one it refuses is outside T1 and only listed. (`translate`
# here is `translate_fn`, which also takes an array or a struct result, with the folder's type definitions, `types`
# and `<id>.type`, the struct results of the functions that the MIR calls, and the drop methods of the folder's impls,
# `impls` and `<id>.impl`.)
#   run.sh ANTT LEAN_LIB [MIR_DIR…]    ($LEAN, if set: the lean to run)
# By default (FUSE=1) FromRattle's option `fuse` (`fuseTemps`) is on (PrintFn.lean passes it on),
# and so is `translate_arrays`'s `fuse`; `translate` takes a fused temporary as it stands
# (`site_of`), to the fused code. FUSE=0 is the unfused check: FromRattle keeps the temporaries,
# which `translate` would still fuse, so `translate` is tested only on functions that have none
# (`has_temps`), the others are agreement only.
# A folder with a file `specialized` holds MIR that Rattle's verdict specialized: both sides leave out the checks of what is a fault
# in Rattle, which a proved program never has (`Decls.bare`, FromRattle's `specialized`).
# A folder with a file `loose` lets `translate` load whole enums through references (`Decls.loose`). Such a load may read words that nobody wrote, so
# `NotStuckU.not_stuck_u` doesn't hold for the program; the folder's line `loose` names the functions that are taken only so.
# A folder with a file `small_arrays` lets `translate` put arrays of narrow integers into the frame (`Decls.small_arrays`): the soundness theorem then
# speaks of the run of Rattle that places its arrays as the twin does.
# A folder with a file `own` calls a project's own kernels (docs/OWN_KERNELS.md; the lines: PrintFn.lean). Their meaning and precondition are
# variables of the test then, so the two translations are the same for every meaning.
# Without MIR_DIR, the fixtures in fixtures/ (a few functions of the milestone crates).
# For each folder it also says which functions `NotStuck.not_stuck` and `not_stuck_in` (with kernels) do not cover, and which ask Rattle for stack storage
# (`with_storage`), where that theorem's premise `HasPlace` asks for a free place. The first is per function: that the names called are there
# is not looked at. Neither makes the test fail.
# Exits 1 if a function that `translate` takes differs from FromRattle's translation, if it refuses one that
# the folder's file `taken` lists (one id a line; without the file nothing is asked), and if a folder is
# missing or none of its listed functions has a `.mir` file. A folder's file `refused` lists functions (an id and why, one a line) that `translate`
# refuses and FromRattle translates: the reason is printed, and the test fails when one of the two is no longer so. Ends with the count of checked functions.
set -euo pipefail
ANTT=$1; LEAN_LIB=$2; shift 2
export FUSE=${FUSE:-1}
HERE=$(cd "$(dirname "$0")" && pwd)
[ $# -gt 0 ] || set -- "$HERE"/fixtures/*/
PROJECT=$(cd "$HERE/../.." && pwd)
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT
mkdir -p "$WORK/src"
python3 - "$PROJECT" "$WORK" <<'PY'
import json, os, sys
project, work = sys.argv[1], sys.argv[2]
spec = json.load(open(os.path.join(project, "antt-project.json")))
mounts = {k: os.path.normpath(os.path.join(project, v)) for k, v in spec["mounts"].items()}
mounts["VspaTranslation"] = project
json.dump({"name": "VspaAgree", "mounts": mounts, "native-extensions": spec["native-extensions"]},
          open(os.path.join(work, "antt-project.json"), "w"), indent=2)
PY
: > "$WORK/src/Lib.antt"
: > "$WORK/cases"
n=0
for dir in "$@"; do
  # A folder that is missing, has no `functions` list or no `.mir` file of it fails the test: a
  # fixture folder that drops out must not pass silently.
  if [ ! -d "${dir%/}" ]; then echo "no MIR folder $dir"; exit 1; fi
  dir=$(cd "${dir%/}" && pwd)
  if [ ! -f "$dir/functions" ]; then echo "no functions list in $dir"; exit 1; fi
  before=$n
  tables=""
  if [ -f "$dir/statics" ]; then
    tables=$(cd "$WORK" && LEAN_PATH="$LEAN_LIB" "${LEAN:-lean}" --run "$HERE/PrintFn.lean" "$dir" --tables) || { echo "no tables for $dir"; exit 1; }
  fi
  while read -r id path; do
    [ -f "$dir/$id.mir" ] || continue
    # A function outside Rattle has no MIR (`none`): there is nothing to translate.
    if grep -qx "none" "$dir/$id.mir"; then continue; fi
    name=$(python3 -I "$HERE/names.py" "$dir" "$id")
    n=$((n + 1))
    mod="F$n"
    set +e
    lit=$(cd "$WORK" && LEAN_PATH="$LEAN_LIB" "${LEAN:-lean}" --run "$HERE/PrintFn.lean" "$dir" "$id" "$name" 2> "$WORK/lean.err")
    rc=$?
    set -e
    # PrintFn's own codes: 0 translated, 4 refused, 3 a call of a kernel src/Kernels.antt does not have; anything else is lean failing
    # to run (1, for example when LEAN_LIB is being rebuilt under the test): stop loudly.
    if [ "$rc" != 0 ] && [ "$rc" != 4 ] && [ "$rc" != 3 ]; then
      echo "lean --run PrintFn.lean failed for $dir/$id (rc $rc, LEAN=${LEAN:-lean}):"
      head -20 "$WORK/lean.err"; printf '%s\n' "$lit" | head -20; exit 1
    fi
    TABLES="$tables" python3 - "$dir" "$id" "$name" "$rc" "$WORK/src/$mod.antt" "$lit" "$FUSE" "$HERE" <<'PY'
import os, re, sys
d, id_, name, rc, out, lit, fuse = sys.argv[1:8]
sys.path.insert(0, sys.argv[8])
sys.dont_write_bytecode = True
from names import names_of
mir = open(f"{d}/{id_}.mir").read().strip()
if mir.startswith("some "):
    mir = mir[5:]
names = names_of(d)
expr = "none"
for i, nm in reversed(names):
    expr = f"pick (eqb id {i}) (some \"{nm}\") ({expr})"
# The foreign functions (`foreign`: id and symbol), as the kernels of src/Kernels.antt.
KERNELS = {"pf_sum_lo2_sx": "K.sum_lo2_k", "pf_bitrev_sx": "K.bitrev_k", "pf_copy_sx": "K.copy_k"}
OWN = [l.split() for l in open(f"{d}/own") if l.strip()] if os.path.exists(f"{d}/own") else []
KERNELS.update({sym: "own_" + sym for sym, _, _ in OWN})
fexpr = "none"
try:
    flines = [l.split() for l in open(f"{d}/foreign") if l.strip()]
except FileNotFoundError:
    flines = []
for parts in reversed(flines):
    if len(parts) == 2 and parts[0].isdigit() and parts[1] in KERNELS:
        fexpr = f"pick (eqb id {parts[0]}) (some {KERNELS[parts[1]]}) ({fexpr})"
# The struct and enum types (`types`, one id a line, and `<id>.type`).
texpr = "none"
try:
    tids = [l.strip() for l in open(f"{d}/types") if l.strip().isdigit()]
except FileNotFoundError:
    tids = []
for t in reversed(tids):
    texpr = f"pick (eqb id {t}) ({open(f'{d}/{t}.type').read().strip()}) ({texpr})"
# The functions with a struct result that this one calls (`Decls.outs`), from their own MIR.
oexpr = "none"
callees = {int(i) for i in re.findall(r"M\.function (\d+)", mir)}
for i, nm in reversed(names):
    if i in callees and os.path.exists(f"{d}/{i}.mir"):
        text = open(f"{d}/{i}.mir").read().strip()
        if text == "none":  # a function outside Rattle
            continue
        text = text[5:] if text.startswith("some ") else text
        oexpr = f"pick (eqb id {i}) (out_of defs \"{nm}\" ({text})) ({oexpr})"
# The drop methods (`Decls.drops`): of the impls (`impls`, one id a line, and `<id>.impl`), those whose method never
# reads its argument, by impl, trait and the method's number.
dexpr = "none"
methods = set()
try:
    iids = [l.strip() for l in open(f"{d}/impls") if l.strip().isdigit()]
except FileNotFoundError:
    iids = []
byid = dict(names)
for iid in reversed(iids):
    text = open(f"{d}/{iid}.impl").read()
    trait = re.search(r"trait = (\d+)", text).group(1)
    for j, mid in enumerate(re.findall(r"\((\d+), ", text.split("methods =")[1])):
        if int(mid) in byid and os.path.exists(f"{d}/{mid}.mir"):
            m = open(f"{d}/{mid}.mir").read().strip()
            if m == "none":
                continue
            m = m[5:] if m.startswith("some ") else m
            methods.add(mid)
            dexpr = (f"pick (eqb i {iid} && eqb t {trait} && eqb j {j}) (drop_named foreigns \"{byid[int(mid)]}\" ({m})) ({dexpr})")
# The constant tables (`Decls.tables`) that this function points to, where FromRattle's driver lays them. They have to lie apart, each at a word.
placed = sorted([[int(x) for x in l.split()] for l in os.environ["TABLES"].splitlines()], key=lambda t: t[1])
for one, two in zip(placed, placed[1:]):
    if one[1] + 4 * (len(one) - 2) > two[1]:
        sys.exit(f"the tables {one[0]} and {two[0]} of {d} overlap")
if any(t[1] % 4 for t in placed):
    sys.exit(f"a table of {d} does not lie at a word")
pointed = {int(i) for i in re.findall(r"static_pointer (\d+)", mir)}
placed = [t for t in placed if t[0] in pointed]
tables = "none"
for t in placed:
    tables = f"pick (eqb id {t[0]}) (some {t[1]}) ({tables})"
loose = "true" if os.path.exists(os.path.join(d, "loose")) else "false"
src = ["from Prim.Native.String use String",
       "from RattleLanguage.Syntax use Function",
       "use RattleLanguage.Syntax as M",
       "use VspaTranslation.Mir as V",
       "from VspaTranslation.Translate use Decls, drop_named, has_structs, has_temps, out_of, translate_drop, translate_fn",
       "from VspaTranslation.TranslateArrays use translate_arrays",
       "use VspaTranslation.Kernels as K",
       "from VspaTranslation.NotStuck use clean, wants_storage",
       "from VspaTranslation.Fuel use steady",
       "from VspaTranslation.KernelReads use no_bytes",
       "from VspaTranslation.Tables use in_words, table_of",
       "from RattleLanguage.Options use bind, is_some",
       "from native.Bool use eqb",
       "from std.Bool use Bool, false, true, ◌&&◌",
       "from std.Bool use cond as pick",
       "from std.List use [], ◌∷◌",
       "from std.Option use Option, none, some",
       "from std.Path use refl, ◌≡◌", "",
       "abbrev mir : Function", f"mir = {mir}", "",
       "abbrev names : M.FunctionId → Option String", f"names id = {expr}", "",
       "abbrev foreigns : M.FunctionId → Option V.Foreign", f"foreigns id = {fexpr}", "",
       "abbrev defs : M.TypeId → Option M.TypeDefinition", f"defs id = {texpr}", "",
       "abbrev types : Decls", f"types = record {{ defs = defs; outs = λ id. {oexpr}; drops = λ i t j. {dexpr}; bare = {'true' if os.path.exists(os.path.join(d, 'specialized')) else 'false'}; loose = {loose}; small_arrays = {'true' if os.path.exists(os.path.join(d, 'small_arrays')) else 'false'}; tables = λ id. {tables} }}", "",
       "abbrev t1 : Option V.Fn",
       (f"t1 = translate_fn types foreigns names \"{name}\" mir" if fuse == "1"
        else f"t1 = pick (has_temps mir.body) none (translate_fn types foreigns names \"{name}\" mir)"), "",
       "abbrev arrays : Option V.Fn",
       f"arrays = translate_arrays types foreigns names {'true' if fuse == '1' else 'false'} \"{name}\" mir", "",
       *[line for t in placed for line in [
           f"abbrev static_{t[0]} : Option M.Static", f"static_{t[0]} = {open(f'{d}/{t[0]}.static').read().strip()}", "",
           f"pub table_{t[0]} : bind static_{t[0]} (λ item. bind (table_of defs item) λ halves. some (in_words halves)) ≡ some ({''.join(f'{w} ∷ ' for w in t[2:])}[])",
           f"table_{t[0]} = refl", ""]],
       "pub no_structs : has_structs types mir ≡ false", "no_structs = refl", "",
       "pub accepts : is_some t1 ≡ true", "accepts = refl", ""]
# `translate_arrays` knows no arrays of narrow integers.
knows = not os.path.exists(os.path.join(d, "small_arrays"))
if knows:
    src += ["pub accepts_arrays : is_some arrays ≡ true", "accepts_arrays = refl", ""]
# The name of a system call, which the driver writes as a list of codes: `RattleGenerated`'s `string_of`, defined here.
if any("string_of" in line for line in src):
    at = src.index("abbrev mir : Function")
    src[at:at] = [
        "from Prim.Native.Char use Char, char", "from Prim.Native.Nat use compare, lt, ℕ", "from std.List use List", "",
        "abbrev char_of : ℕ → Char",
        "char_of n = (elim (compare n 0xd800) as (λ order. compare n 0xd800 ≡ order → Char) [",
        "  | lt ↦ λ is_small. char n (rw is_small tt)", "  | _ ↦ λ _. \"?\"", "]) refl", "",
        "abbrev string_of : List ℕ → String", "string_of [] = \"\"",
        "string_of (code ∷ rest) = String.◌∷◌ (char_of code) (string_of rest)", ""]
if id_ in methods:
    src += ["pub accepts_drop : is_some (translate_drop foreigns \"" + name + "\" mir) ≡ true", "accepts_drop = refl", ""]
if rc == "0" and id_ in methods:
    src += [f"pub agrees_drop : translate_drop foreigns \"{name}\" mir ≡ some ({lit})", "agrees_drop = refl", ""]
if rc == "0":
    src += ["abbrev fromrattle : V.Fn", f"fromrattle = {lit}", "",
            "pub agrees : t1 ≡ some fromrattle", "agrees = refl", "",
            *(["pub agrees_arrays : arrays ≡ some fromrattle", "agrees_arrays = refl", ""] if knows else []),
            "pub never_stuck : clean (λ _. true) fromrattle.body ≡ true", "never_stuck = refl", "",
            "pub loops_steady : steady fromrattle.body ≡ true", "loops_steady = refl", "",
            "pub no_byte_stores : no_bytes fromrattle.body ≡ true", "no_byte_stores = refl", ""]
    # A forgery that must not pass: the first call of a function that shares its path's last part with others goes to another of them.
    paths = {int(l.split(None, 1)[0]): l.split("::")[-1].strip() for l in open(f"{d}/functions") if l.strip()}
    stem = {nm: paths[i] for i, nm in names if nm != paths[i]}
    for call in re.finditer(r'V\.fn "([^"]*)"', lit):
        others = [nm for nm in stem if nm != call.group(1) and stem[nm] == stem.get(call.group(1))]
        if others:
            src += [f"pub rewired : t1 ≡ some ({lit[:call.start(1)]}{others[0]}{lit[call.end(1):]})", "rewired = refl", ""]
            break
if loose == "true":
    src += ["pub no_loose : is_some (translate_fn (record types { loose = false }) foreigns names \"" + name + "\" mir) ≡ true", "no_loose = refl", ""]
src += ["pub no_storage : wants_storage mir.body ≡ false", "no_storage = refl", ""]
if OWN:
    at = src.index("abbrev mir : Function")
    params, kernels = "", []
    for sym, kinds, result in OWN:
        params += f" (sem_{sym} : List V.Word → V.Mem → V.Word × List (ℕ × ℕ)) (pre_{sym} : List V.Word → Bool)"
        args = "".join({"p": "V.ptr", "i": "V.int"}[k] + " ∷ " for k in kinds.strip("-")) + "[]"
        kernels += [f"abbrev own_{sym} : V.Foreign", f"own_{sym} = record {{ sym = \"{sym}\"; kinds = {args}; sem = sem_{sym}; "
                    f"result = {'true' if result == '1' else 'false'}; pre = pre_{sym} }}", ""]
    imports = [] if any("string_of" in line for line in src) else ["from Prim.Native.Nat use ℕ", "from std.List use List"]
    src = src[:at] + imports + ["", f"mod _{params} where"] + ["  " + line if line else "" for line in kernels + src[at:]]
open(out, "w").write("\n".join(src))
PY
    echo "pub mod $mod" >> "$WORK/src/Lib.antt"
    # `taken`, if the folder has it: the ids that `translate` must take (with FUSE=1).
    must=0
    if [ "$FUSE" = 1 ] && [ -f "$dir/taken" ] && grep -qx "$id" "$dir/taken"; then must=1; fi
    echo "$mod $id $name $rc $(basename "$dir") $must" >> "$WORK/cases"
    if [ "$FUSE" = 1 ] && [ -f "$dir/refused" ]; then sed -n "s/^$id /$mod /p" "$dir/refused" >> "$WORK/refused"; fi
  done < "$dir/functions"
  if [ "$n" = "$before" ]; then echo "no function of $dir/functions has a .mir file"; exit 1; fi
done
touch "$WORK/refused"
(cd "$WORK" && "$ANTT" check --allow-holes src > "$WORK/check.out" 2>&1) || true
python3 - "$WORK/cases" "$WORK/check.out" <<'PY'
import os, re, sys
cases = [l.split() for l in open(sys.argv[1])]
out = open(sys.argv[2]).read()
bad = 0
why = dict(l.rstrip("\n").split(" ", 1) for l in open(os.path.join(os.path.dirname(sys.argv[1]), "refused")))
kinds, loose, bytes_, restless, rewired = {}, {}, {}, {}, 0
# A module of the translation that the checker does not admit leaves the tests below without errors of their own.
if re.search(r"not admitted in full", out) or not re.search(r"^antt-project\.json: .* declaration\(s\) admitted", out, re.M):
    print("TEST BROKEN: the translation itself is not admitted in full, or the check did not end:")
    print("\n".join(out.splitlines()[:8]))
    sys.exit(1)
for mod, id_, name, rc, d, must in cases:
    # Positive evidence only: the module's own summary line, and no error outside the two tests.
    summary = re.search(rf"^src/{mod}\.antt: (\d+) declaration\(s\) admitted", out, re.M)
    errors = set(re.findall(rf"^src/{mod}\.antt:\d+:\d+: \w+: in `(\w+)`", out, re.M))
    # Every declaration is admitted but those with an error; an error outside a declaration, or a file that is not read to its
    # end, breaks the test.
    source = open(os.path.join(os.path.dirname(sys.argv[1]), "src", mod + ".antt")).read()
    declared = len(re.findall(r"^ *(?:pub |abbrev )\w+ : ", source, re.M))
    whole = (summary is not None and int(summary.group(1)) == declared - len(errors)
             and not re.search(rf"^src/{mod}\.antt: .*stopped before the end", out, re.M)
             and not re.search(rf"^src/{mod}\.antt:\d+:\d+: (?!warning)\w+: (?!in `)", out, re.M))
    fr = {"0": "FromRattle translates", "4": "FromRattle refuses", "3": "a kernel outside src/Kernels.antt"}.get(rc, "FromRattle rc " + rc)
    tests = {e for e in errors if e.startswith("table_")} | {"rewired", "no_structs", "accepts", "agrees", "accepts_arrays", "agrees_arrays", "accepts_drop", "agrees_drop"}
    # What `NotStuck.not_stuck` covers, and which functions ask for stack storage: listed below, no test.
    facts = {"never_stuck", "loops_steady", "no_byte_stores", "no_storage", "no_loose"}
    if re.search(r"^ *pub no_loose", source, re.M):
        # It is loose only if `translate` takes it with `loose` alone.
        loose.setdefault(d, []).extend([name] if "no_loose" in errors and "accepts" not in errors else [])
    if summary is not None and "accepts" not in errors and rc == "0":
        if "no_byte_stores" in errors:
            bytes_.setdefault(d, []).append(name)
        if "loops_steady" in errors:
            restless.setdefault(d, []).append(name)
        kinds.setdefault(d, []).append((name, "never_stuck" not in errors, "no_storage" not in errors, "V.foreign" in source.split("fromrattle = ")[1]))
    else:
        kinds.setdefault(d, []).append((name, None, summary is not None and "no_storage" not in errors, False))
    # `translate_arrays` knows no struct locals: a function that has any is a test of `translate` only.
    arrays = {"accepts_arrays", "agrees_arrays"} if "no_structs" not in errors and "pub accepts_arrays" in source else set()
    if not whole or errors - tests - facts:
        status = "TEST BROKEN (not checked to its end, or errors in " + ", ".join(sorted(errors - tests - facts)) + ")"
        bad += 1
    elif any(e.startswith("table_") for e in errors):
        status = "DIFFERS in the words of " + ", ".join(sorted(e for e in errors if e.startswith("table_")))
        bad += 1
    elif "accepts" not in errors:
        # `translate` takes it: FromRattle's translation, and `translate_arrays` gives the same.
        if rc == "0":
            status = "DIFFERS" if errors & ({"agrees"} | arrays) else "AGREES"
            bad += status == "DIFFERS"
        else:
            status = "translate takes it, FromRattle does not (" + fr + ")"
            bad += 1
    elif arrays and "accepts_arrays" not in errors:
        # Only `translate_arrays` takes it (arrays as values): agreement only, no soundness theorem.
        if rc == "0":
            status = "DIFFERS (translate_arrays)" if "agrees_arrays" in errors else "AGREES (translate_arrays: arrays as values, soundness outside T1)"
            bad += "agrees_arrays" in errors
        else:
            status = "translate_arrays takes it, FromRattle does not (" + fr + ")"
            bad += 1
    else:
        status = "outside T1 (" + fr + ")"
    if re.search(r"^ *pub rewired", source, re.M) and "accepts" not in errors:
        # `translate` must not give the program with the call wired to the other function of the same name. (Where it gives none, that says nothing.)
        rewired += 1
        if "rewired" not in errors:
            status = "A CALL WIRED TO ANOTHER FUNCTION OF THE SAME NAME PASSES (" + status + ")"
            bad += 1
    if must == "1" and "accepts" in errors:
        # `translate` must take this fixture: a refusal is no "outside T1".
        status = "REFUSED by translate, but `taken` lists it (" + status + ")"
        bad += 1
    if mod in why and whole:
        if "accepts" not in errors:
            status = "TAKEN by translate, but `refused` lists it (" + status + "): " + why[mod]
            bad += 1
        elif rc != "0":
            status = "`refused` lists it, but " + fr + ": " + why[mod]
            bad += 1
        else:
            status = "refused, FromRattle translates it: " + why[mod]
    if re.search(r"^ *pub accepts_drop", source, re.M):
        # A method of an impl, which a drop may call: `translate_drop` must give FromRattle's translation too.
        if "accepts_drop" in errors:
            status += "; no drop method for translate_drop"
        elif rc == "0" and "agrees_drop" not in errors:
            status += "; AGREES as a drop method"
        else:
            status += "; DIFFERS as a drop method"
            bad += 1
    print(f"{d}/{id_} {name}: {status}")
# Per folder, what the theorem that the twin is never stuck (`NotStuck.not_stuck`) does not cover, and its open premise about storage.
for d, them in kinds.items():
    not_there = [n for n, clean, _, _ in them if clean is None]
    unclean = [n for n, clean, _, _ in them if clean is False]
    storage = [n for n, _, none, _ in them if not none]
    routines = [n for n, clean, _, calls in them if clean and calls]
    print(f"{d}: never stuck (NotStuck.not_stuck, not_stuck_in): " + ("covers every function" if not not_there + unclean else
          "; ".join(t for t in ["outside `translate`: " + ", ".join(not_there) if not_there else "",
                                "`clean` refuses: " + ", ".join(unclean) if unclean else ""] if t)))
    if routines:
        print(f"{d}: calls a kernel (NotStuck.not_stuck_in, with the premises Residues and ForeignRuns): " + ", ".join(routines))
    if d in loose:
        print(f"{d}: loose (on; may read words nobody wrote; not_stuck_u doesn't hold): " + (", ".join(loose[d]) if loose[d] else "none"))
    if d in restless:
        print(f"{d}: `steady` refuses a loop (some_result doesn't cover the program): " + ", ".join(restless[d]))
    if d in bytes_:
        print(f"{d}: stores bytes (not_stuck_u doesn't cover the program): " + ", ".join(bytes_[d]))
    print(f"{d}: stack storage (premise HasPlace): " + (", ".join(storage) if storage else "none"))
if rewired:
    print(f"tried in {rewired} function(s): a call wired to another function of the same name")
print(f"checked {len(cases)} function(s) from {len(set(c[4] for c in cases))} folder(s); {bad} failing"
      + (" (fuseTemps on)" if os.environ.get("FUSE") == "1" else " (fuseTemps off)"))
sys.exit(1 if bad else 0)
PY
