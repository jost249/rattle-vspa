"""Does a crate declare a kernel with the clause that Lean proves of it?

    python3 -I tests/clauses/clauses.py CRATE NAME ANTT        (in vspa-model, after `lake build`, under `lake env`)
    python3 -I tests/clauses/clauses.py CRATE NAME ANTT neg    the same, and forged crates have to be refused
    … more=FILE            the kernel's text is in the `List ClauseText` that FILE names as TEXTS; FILE also has its forgeries
    … own=MODULE:CONST     the kernel is one of a project's own `List LineCrate`, whose compiled module is in LEAN_PATH

Lean's `ClauseText` (VspaModel/Backend/ClauseText.lean) is the clause as data, with theorems that it is the contract of the kernel's
machine code. Print.lean writes it as Rattle and as AnTT. Compared are

1. the declaration in CRATE/src/lib.rt, token by token without comments, and that it is the only one of that kernel: no other file
   of the crate declares anything outside Rattle;
2. in CRATE/specs/Lib.antt the names that the declaration uses: `words_at` and `lent_at`, which it takes from rattle/kernel_words, as text (WORDS_AT below), and the premises,
   `copied`, `reversed` and `sum_lo2` by AnTT's checker, which has to accept the module that Lean wrote about them;
3. in kernel_code/src the test that the kernel's code makes first. By the same module it is the premises, one by one, and the code
   faults where it fails. A kernel whose text says `code := false` has no code there yet, and nothing is compared.

That Lean's words are Rattle's is `word_bytes`, on both sides: a `u32` is its four bytes, the lowest first.

`copy_word` and `rev10` are Lean's by proof. For a line kernel AnTT computes the crate's function on some words and compares with
what Lean's gives (`namedAntt`): a test, too. Its specs/Formula.antt has to be the text that Lean prints from the kernel's formula, which Lean proves the kernel to compute
(`Formula.Of`), and the function that the declaration names has to be the printed one, by a proof that AnTT checks: `NAME_is` of the crate, or `refl`.

Trusted: the printers in ClauseText.lean, this script, and that WORDS_AT is Rattle's way to say "these numbers, one `u32` after the other":
`words_at` of memory that the caller owns, `lent_at` of memory of which it has a share (never an empty one: `Share` is a half of a half of the whole).
"""
import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile

WORDS_AT = """
mod _ ⦃D : Declarations⦄ where
  abbrev pub words_at {𝓁} : Pointer → List ℕ → Formula {𝓁}
  words_at p words = values_at (Scalar (Ty.int u32)) p (map number words)

  abbrev pub Spells : Bytes → List ℕ → Type 0
  Spells _ [] = Unit {0}
  Spells held (word ∷ rest) =
      (read_number D.target.endianness 4 held ≡ some word) × Spells (from_offset 4 held) rest

  abbrev pub lent_at {𝓁} : Pointer → Share → List ℕ → Bytes → Formula {𝓁}
  lent_at p share words held = fgiven (Spells held words) (shared_bytes p share (4 * length words) held)
"""
FROM_WORDS = "pub from Rattle.kernel_words.specs use Bytes, Share, Spells, lent_at, words_at\n"
# How often the text has each of its names.
WORDS_AT_NAMES = {"words_at": 2, "Spells": 5, "lent_at": 2}
# For the safe functions of the crate; no kernel's declaration uses it.
WORDS_OF = """
abbrev pub words_of : List Line → List ℕ
words_of [] = []
words_of (line ∷ rest) = line.words ++ words_of rest
"""
# Where the names in WORDS_AT have to come from. The other names of the file are the checker's business.
WORDS_AT_USES = {"values_at": "Rattle.core.specs.Unsafe.Memory", "Ty": "RattleLanguage.Syntax", "u32": "RattleLanguage.Syntax",
                 "Declarations": "RattleLanguage.Types", "Pointer": "RattleLanguage.Value", "Scalar": "RattleOwnership.Builtin",
                 "Formula": "RattleOwnership.Formula", "number": "RattleOwnership.Model", "List": "std.List", "map": "std.List",
                 "ℕ": "Prim.Native.Nat", "shared_bytes": "Rattle.core.specs.Unsafe.Memory", "Share": "RattleAssertions.Shares",
                 "Bytes": "RattleLanguage.Bytes", "from_offset": "RattleLanguage.Bytes", "read_number": "RattleLanguage.Bytes",
                 "fgiven": "RattleOwnership.Formula.Binders", "length": "native.List", "some": "std.Option", "[]": "std.List",
                 "◌∷◌": "std.List", "◌*◌": "Prim.Native.Nat", "◌≡◌": "std.Path"}
KNOWN = ("Prim.", "native.", "std.", "vspa.", "VspaClauses.Formula")
# Stands between the module about the clause and the printed function of a line kernel.
PRINTED = "\n-- ## The printed function\n"


class Refused(Exception):
    pass


def tokens(text):
    text = re.sub(r"//[^\n]*", "", text)
    if "/*" in text or "macro" in text:
        raise Refused("lib.rt has a block comment or a macro, which this comparison doesn't read")
    return re.findall(r'"[^"\n]*"|\w+|[^\w\s]', text)


def find(name, haystack, needle):
    at = [i for i in range(len(haystack) - len(needle) + 1) if haystack[i:i + len(needle)] == needle]
    if len(at) != 1:
        raise Refused(name)
    return at[0]


def declaration(lib, clause, name, link):
    have, want = tokens(lib), tokens(clause)
    i = find(f"lib.rt does not declare {name} with Lean's clause", have, want)
    before = have[max(i - 1, 0):i]
    if before not in (["{"], [";"]):
        raise Refused("something stands before the declaration's attributes")
    if sum(have[k:k + 2] == ["fn", name] for k in range(len(have))) != 1 or have.count(f'"{link}"') != 1:
        raise Refused(f"{name} or {link} is declared twice")
    j = max(k for k in range(i) if have[k] == "extern")
    if have[j - 1:j + 3] != ["unsafe", "extern", '"C"', "{"] or "}" in depth_zero(have[j + 3:i]):
        raise Refused("the declaration is not in an `unsafe extern \"C\"` block")


def others(files):
    """The crate's other source files, by name: Rattle only."""
    for file, text in files.items():
        if {"extern", "link_name"} & set(tokens(text)):
            raise Refused(f"{file} declares something outside Rattle")


def depth_zero(ts):
    """The closing brackets that close nothing opened in `ts`."""
    depth, out = 0, []
    for t in ts:
        depth += (t == "{") - (t == "}")
        if depth < 0:
            out.append("}")
            depth = 0
    return out


def inlined(spec, words):
    """specs/Lib.antt with the text of kernel_words/specs/Lib.antt in the place of the line that imports it, so that the rest reads one text."""
    if spec.count(FROM_WORDS) != 1:
        raise Refused("specs/Lib.antt doesn't take `words_at` and `lent_at` from kernel_words")
    words = words.replace("\npub mod Lemmas\n", "\n")
    imports = lambda text: re.findall(r"^(?:pub )?from (\S+) use (.*)$", text, re.M)
    have = {(m, n.strip()) for m, names in imports(spec) for n in names.split(",")}
    for m, names in imports(words):  # what both import from the same place is there once
        rest = [n.strip() for n in names.split(",") if (m, n.strip()) not in have]
        words = re.sub(rf"^((?:pub )?from {re.escape(m)} use) {re.escape(names)}\n", lambda it: f"{it[1]} {', '.join(rest)}\n" if rest else "", words, flags=re.M)
    return words[:words.index("\nmod _ ")] + "\n" + spec.replace(FROM_WORDS, "") + words[words.index("\nmod _ "):]


FROM_LINES = re.compile(r"^pub from Rattle\.line_kernels\.specs use (.*)\n", re.M)


def on_lines(spec, lines):
    """specs/Lib.antt of a line kernel's crate with that of line_kernels in front, from which it takes `LinesReq`, `words_at` and `lent_at`."""
    taken = [n.strip() for names in FROM_LINES.findall(spec) for n in names.split(",")]
    if not {"words_at", "lent_at"} <= set(taken) or not {"LinesReq", "LinesReq1", "LinesReq3"} & set(taken):
        raise Refused("specs/Lib.antt doesn't take `LinesReq`, `words_at` and `lent_at` from line_kernels")
    spec = FROM_LINES.sub("", spec)
    lines = lines.replace("\npub mod Lemmas\n", "\n")
    spec = re.sub(r"^pub mod Formula\n", "", spec, flags=re.M)
    imports = lambda text: re.findall(r"^(?:pub )?from (\S+) use (.*)$", text, re.M)
    have = {(m, n.strip()) for m, names in imports(spec) for n in names.split(",")}
    for m, names in imports(lines):  # what both import from the same place is there once
        rest = [n.strip() for n in names.split(",") if (m, n.strip()) not in have]
        lines = re.sub(rf"^((?:pub )?from {re.escape(m)} use) {re.escape(names)}\n", lambda it: f"{it[1]} {', '.join(rest)}\n" if rest else "", lines, flags=re.M)
    return lines + "\n" + spec


def specs(text):
    """The part of specs/Lib.antt that needs no more than AnTT's libraries and `vspa`, once `words_at` is the known text."""
    if "{-" in text:
        raise Refused("specs/Lib.antt has a block comment, which this comparison doesn't read")
    text = "\n".join(line.rstrip() for line in re.sub(r"--[^\n]*", "", text).split("\n"))
    text = re.sub(r"\n{3,}", "\n\n", text)
    if text.count(WORDS_AT) != 1:
        raise Refused("specs/Lib.antt has another `words_at` or `lent_at`")
    for n, times in WORDS_AT_NAMES.items():
        if len(re.findall(rf"\b{n}\b", text)) != times:
            raise Refused(f"specs/Lib.antt has `{n}` in another place, too")
    text = text.replace(WORDS_AT, "\n").replace(WORDS_OF, "\n")
    uses, rest, kept = {}, [], []
    for part in re.split(r"\n(?=\S)", "\n" + text):
        m = re.fullmatch(r"\s*(?:pub )?from (\S+) use\s+(.*?)\s*", part, re.S)
        if not m:
            (kept if re.fullmatch(r"\s*use \S+ as \S+\s*", part) else rest).append(part)
            continue
        names = [n.strip() for n in m[2].split(",")]
        for n in names:
            if n in uses:
                raise Refused(f"specs/Lib.antt imports `{n}` twice")
            uses[n] = m[1]
        if m[1].startswith(KNOWN):
            kept.append(part)
    wrong = [n for n, where in WORDS_AT_USES.items() if uses.get(n) != where]
    if wrong:
        raise Refused("specs/Lib.antt takes from another place: " + ", ".join(wrong))
    return "\n".join(kept + rest) + "\n"


def compare(lib, spec, module, code, clause, name, link, antt):
    declaration(lib, clause, name, link)
    module, _, printed = module.partition(PRINTED)
    up = os.path.abspath
    project = json.load(open("translation/antt-project.json"))
    with tempfile.TemporaryDirectory() as tmp:
        for new in "src", "code", "code/src":
            os.mkdir(os.path.join(tmp, new))
        mounts = {k: up(os.path.join("translation", v)) for k, v in project["mounts"].items() if k != "VspaCode"}
        for at, called, more in ("", "VspaClauses", {"VspaCode": os.path.join(tmp, "code")}), ("code", "VspaCode", {}):
            with open(os.path.join(tmp, at, "antt-project.json"), "w") as out:
                json.dump({"name": called, "mounts": mounts | more, "native-extensions": project["native-extensions"]}, out)
        codes = {"Kernels": open("kernel_code/src/Kernels.antt").read(), code_in(module): code}
        for file, text in codes.items():
            open(os.path.join(tmp, "code", "src", f"{file}.antt"), "w").write(text)
        open(os.path.join(tmp, "code", "src", "Lib.antt"), "w").write("".join(f"pub mod {file}\n" for file in codes))
        files = [("Specs.antt", specs(spec)), ("Clause.antt", module), ("Lib.antt", "pub mod Specs\npub mod Clause\n")]
        if printed:
            files[2:] = [("Formula.antt", printed), ("Lib.antt", "pub mod Formula\npub mod Specs\npub mod Clause\n")]
        for file, text in files:
            open(os.path.join(tmp, "src", file), "w").write(text)
        run = subprocess.run([antt, "check", "--no-cache", "src"], cwd=tmp, capture_output=True, text=True)
    out = run.stdout + run.stderr
    declared = len(re.findall(r"^(?:pub|abbrev) ", module, re.M))
    whole = re.search(rf"^src/Clause\.antt: {declared} declaration\(s\) admitted, 0 rejected, 0 with holes$", out, re.M)
    if run.returncode or not whole or not re.search(r"^src/Specs\.antt: \d+ declaration\(s\) admitted, 0 rejected, 0 with holes$", out, re.M):
        errors = [line for line in out.splitlines() if re.match(r"(code/)?src/\w+\.antt:\d", line) and " warning: " not in line] or out.splitlines()
        raise Refused("AnTT does not accept that the crate's names are Lean's: " + "\n".join(errors[:12]))
    return declared


def opened(module, printed=""):
    """`unfolding ARITHMETIC` opens all definitions of the kernels' arithmetic, and those of the printed function, so that `refl` computes."""
    names = [f"{short}.{n}" for short, file in (("K", "Kernels"), ("O", "Ops"), ("S", "F32"))
             for n in re.findall(r"^unfoldable pub (\S+) :", open(f"antt/src/Vspa/{file}.antt").read(), re.M)]
    names += ["Printed." + n for n in re.findall(r"^unfoldable pub (\S+) :", printed, re.M)]
    return module.replace("unfolding ARITHMETIC", "unfolding " + " ".join(names + ["xor"]))


def code_in(module):
    """The file of kernel_code/src that has the kernel's code."""
    return re.search(r"^use VspaCode\.(\w+) as Code$", module, re.M)[1]


def without_lemmas(code):
    first, after = more.LEMMAS if more else ("pub is_zero : ", "-- And then the test changes nothing.")
    return code[:code.index(first)] + code[code.index(after):]


def other_input(printed):
    """The printed formula, with the first load from its first input taken from the second one, or from another place if there is only one."""
    a, *more = re.search(r"\((\w+(?: \w+)*) : List ℕ\)", printed)[1].split()
    forged = re.sub(rf"\b(K\.half|get_or) {a} ", rf"\1 {more[0]} ", printed, count=1) if more else re.sub(rf"\b(K\.half|get_or) {a} \(", rf"\1 {a} (1 + ", printed, count=1)
    if forged == printed:
        sys.exit("clauses: the forgery of the input has no place")
    return forged


def line_forgeries(lib, spec, module, clause, L, M):
    """For a line kernel, whose clause has always the same form."""
    record = re.search(r"requires \{ specs\.(\w+Req\d?) ", clause)[1]
    asks = re.search(rf"^pub record {record} .*?(?=\n\S|\Z)", spec, re.M | re.S)
    if not asks:
        sys.exit(f"clauses: no record {record}")
    head, *fields = asks[0].rstrip().split("\n")
    S = lambda new: (lib, spec.replace(asks[0], "\n".join([head] + new) + "\n"), module, None)
    own = lambda old, new: L(clause, clause.replace(old, new, 1))
    ahead = re.search(r"\(([^()]*n) \+ (\d+)\) \}", clause)
    fixed = re.search(r" (\d+) \}", clause)  # a second input that has the same lines for any count
    fewer = ("the lines that are read ahead left out", ahead[0], f"({ahead[1]}) }}") if ahead else ("a line of the second input left out", fixed[0], f" {int(fixed[1]) - 1} }}")
    words = re.search(r"\n    ≡ \[ (\d+)(,[^\]]*\])", module)  # the whole list: the results for one round and for two may begin with the same word
    range_ = re.search(r"    requires \{ (\d+) ≤ t × t ≤ (\d+) \}\n", clause)  # a kernel with a second count
    printed = module.partition(PRINTED)[2]
    return [
        ("the output's length left out", own(re.search(r"    requires \{ length into .*\n", clause)[0], "")),
        (fewer[0], own(*fewer[1:])),
        ("an input may change", own(re.findall(r"\n    ensures\* \{ specs\.lent_at .*", clause)[0], "")),
        ("other bytes given back", own(re.findall(r"    ensures\* \{ specs\.lent_at .*", clause)[0], "    ensures* { specs.lent_at other share_a from_a held_a }")),
        ("the kernel has another formula", M(printed, other_input(printed))),
        ("another word of the result", M(words[0], f"\n    ≡ [ {int(words[1]) ^ 1}{words[2]}")),
    ] + [(f"without the premise `{f.split()[1]}`", S(fields[:i] + fields[i + 1:])) for i, f in enumerate(fields)] + [
        ("a premise more", S(fields + ["  pub few : n < 100"]))] + ([] if not range_ else [
        ("any second count", own(range_[0], "")),
        ("a second count more", own(range_[0], range_[0].replace(f"t ≤ {range_[2]}", f"t ≤ {int(range_[2]) + 1}"))),
        ("the two counts exchanged", own(" n t from_a", " t n from_a"))])


def forgeries(lib, spec, module, code, name, link, clause=None):
    def sub(text, old, new):
        if text.count(old) != 1:
            sys.exit(f"clauses: the forgery `{old}` has no place")
        return text.replace(old, new)
    L = lambda old, new: (sub(lib, old, new), spec, module, code)
    S = lambda old, new: (lib, sub(spec, old, new), module, code)
    # Lean's bytes in another order: not a forged crate, but a Lean model that numbers bytes otherwise than Rattle.
    M = lambda old, new: (lib, spec, sub(module, old, new), code)
    # The kernel's code asks for something else. The lemmas that lead from the premises to the test are left out, since they break first.
    # The part for all line kernels stays: it has the same tests once more.
    ours, mark, lines = code.partition("\n-- ## Kernels over lines\n")
    bare = without_lemmas(ours)
    C = lambda old, new: (lib, spec, module, sub(bare, old, new) + mark + lines)
    # One name of the specs taken for another function. The rest of the import stays.
    def T(name, text):
        line = "pub from vspa.Vspa.Kernels use copied, copy_word, reversed, sum_lo2\n"
        rest = line.replace(f" {name},", "") if name != "sum_lo2" else line.replace(", sum_lo2", "")
        return S(line, rest + "from native.List use take\n\n" + text + "\n")
    if clause:
        kept = [("half of the bytes lent", S("(4 * length words)", "(2 * length words)")),
                ("not total", L(f'    #[total]\n    #[link_name = "{link}"]', f'    #[link_name = "{link}"]')),
                ("another symbol", L(f'"{link}"', '"pf_other_sx"'))]
        inside = "\n".join("    " + line for line in clause.rstrip().split("\n"))
        LL = lambda old, new: L(inside, "\n".join("    " + line for line in new.rstrip().split("\n")))
        return kept + [(what, (*forged[:3], code)) for what, forged in line_forgeries(lib, spec, module, clause, LL, M)]
    always = [
        ("the bytes of a word swapped", M("      ≡ some (a + b * 2 ^ 8 + c * 2 ^ 16 + d * 2 ^ 24)", "      ≡ some (d + c * 2 ^ 8 + b * 2 ^ 16 + a * 2 ^ 24)")),
        ("the half-words of a word swapped", M("      ≡ some (a + b * 2 ^ 8 + c * 2 ^ 16 + d * 2 ^ 24)", "      ≡ some (c + d * 2 ^ 8 + a * 2 ^ 16 + b * 2 ^ 24)")),
        ("bytes for words", S("Scalar (Ty.int u32)", "Scalar (Ty.int u8)")),
        ("another number", S("from RattleOwnership.Model use number", "from RattleOwnership.Other use number")),
        ("half of the bytes lent", S("(4 * length words)", "(2 * length words)")),
        ("the bytes lent, but not what they are", S("fgiven (Spells held words) (shared_bytes p share (4 * length words) held)",
                                                   "shared_bytes p share (4 * length words) held")),
        ("words that overlap", S("(from_offset 4 held)", "(from_offset 2 held)")),
        ("words read from the other end", S("D.target.endianness 4", "big_endian 4")),
        ("another share", S("from RattleAssertions.Shares use Share", "from RattleAssertions.Other use Share")),
        ("not total", L(f'    #[total]\n    #[link_name = "{link}"]', f'    #[link_name = "{link}"]')),
        ("an attribute more", L(f'    #[total]\n    #[link_name = "{link}"]', f'    #[pure]\n    #[total]\n    #[link_name = "{link}"]')),
        ("the declaration in a comment", (sub(lib, f'    #[total]\n    #[link_name = "{link}"]', f'    /*\n    #[total]\n    #[link_name = "{link}"]') + "*/\n", spec, module, code)),
        ("another symbol", L(f'"{link}"', '"pf_other_sx"')),
    ]
    return always + ({
        "copy_kernel": lambda: [
            ("a premise less in the declaration", L("        requires { length into ≡ 32 * n }\n", "")),
            ("four lines past the last one", L("(n + 5) }", "(n + 4) }")),
            ("the arguments swapped", L("CopyReq y.address x.address n", "CopyReq x.address y.address n")),
            ("x owned whole", L("        requires* { specs.lent_at x share from held }", "        requires* { specs.words_at x from }")),
            ("other bytes given back", L("ensures* { specs.lent_at x share from held }", "ensures* { specs.lent_at x share from other }")),
            ("x may change", L("        ensures* { specs.words_at y (specs.copied n from) }\n        ensures* { specs.lent_at x share from held };",
                               "        ensures* { specs.words_at y (specs.copied n from) };")),
            ("a promise more", L("        ensures* { specs.lent_at x share from held };", "        ensures* { specs.lent_at x share from held }\n        ensures { n ≡ 1 };")),
            ("a premise less in CopyReq", S("  pub x_line : x % 128 ≡ 0\n", "")),
            ("a premise more in CopyReq", S("  pub pos : 0 < n\n", "  pub pos : 0 < n\n  pub few : n < 100\n")),
            ("a weaker bound", S("n ≤ 65536", "n ≤ 65537")),
            ("the wrong pointer on a line", S("y_line : y % 128", "y_line : x % 128")),
            ("less distance", S("(x + 128 * (n + 5) ≤ y)", "(x + 128 * n ≤ y)")),
            ("the words unchanged", T("copied", "abbrev pub copied : (n : ℕ) (from : List ℕ) → List ℕ\ncopied n from = take (32 * n) from\n")),
            ("a line too few", T("copied", "abbrev pub copied : (n : ℕ) (from : List ℕ) → List ℕ\ncopied n from = map copy_word (take (31 * n) from)\n")),
            ("the code doesn't test", C("    asked (copy_asks y.address x.address n) (", "    asked true (")),
            ("the code tests the pointers swapped", C("(copy_asks y.address x.address n)", "(copy_asks x.address y.address n)")),
            ("the code allows a line more", C("leb n 65536", "leb n 65537")),
            ("the code allows no line", C("ltb 0 n && ", "")),
            ("the code allows x on a word", C("eqb (x % 128) 0", "eqb (x % 4) 0")),
            ("the code allows y close after x", C("leb (x + 128 * (n + 5)) y", "leb (x + 128 * n) y")),
            ("the code doesn't ask for y before x", C("(leb (x + 128 * (n + 5)) y || leb (y + 128 * n) x)", "(leb (x + 128 * (n + 5)) y || true)")),
            ("the code asks for y after x", C(" || leb (y + 128 * n) x)", ")")),
            ("the code asks for no distance", C(" && (leb (x + 128 * (n + 5)) y || leb (y + 128 * n) x)", "")),
        ],
        "bitrev_kernel": lambda: [
            ("the pointers swapped", L("BitrevReq dst.address src.address", "BitrevReq src.address dst.address")),
            ("dst on a line only", S("dst_block : dst % 4096", "dst_block : dst % 128")),
            ("the words in order", T("reversed", "unfoldable pub reversed : (from : List ℕ) → List ℕ\nreversed from = take 1024 from\n")),
            ("the source reversed", L("        ensures* { specs.lent_at src share from held };", "        ensures* { specs.lent_at src share (specs.reversed from) held };")),
            ("another table", M("[ 0, 512, 256,", "[ 0, 256, 512,")),
            ("the code doesn't test", C("    asked (bitrev_asks dst.address src.address) (", "    asked true (")),
            ("the code allows dst on a line", C("eqb (dst % 4096) 0", "eqb (dst % 128) 0")),
            ("the code allows src on a word", C("eqb (src % 128) 0", "eqb (src % 4) 0")),
            ("the code allows dst in src's last line", C("leb (src + 4096) dst", "leb (src + 3968) dst")),
            ("the code asks for no distance", C(" && (leb (src + 4096) dst || leb (dst + 4096) src)", "")),
        ],
        "sum_lo2_kernel": lambda: [
            ("aligned to a half-word", S("aligned : line % 4", "aligned : line % 2")),
            ("another sum", L("result ≡ specs.sum_lo2 words", "result ≡ specs.sum_lo2 words + 1")),
            ("no promise", L("        ensures { result ≡ specs.sum_lo2 words }\n", "")),
            ("no result", L("(line: *const u32) -> u32", "(line: *const u32)")),
            ("line may change", L("sum_lo2_kernel(line: *const u32)", "sum_lo2_kernel(line: *mut u32)")),
            ("33 words", L("length words ≡ 32 }", "length words ≡ 33 }")),
            ("a sum of whole words", T("sum_lo2", "abbrev pub sum_lo2 : List ℕ → ℕ\nsum_lo2 [] = 0\nsum_lo2 (w ∷ rest) = 2 * w + sum_lo2 rest\n")),
            ("the code doesn't test", C("    asked (sum_lo2_asks line.address) (", "    asked true (")),
            ("the code allows a half-word", C("sum_lo2_asks line = eqb (line % 4) 0", "sum_lo2_asks line = eqb (line % 2) 0")),
            ("the low 16 bits", M("low_sum (w ∷ rest) = w % 2 ^ 15", "low_sum (w ∷ rest) = w % 2 ^ 16")),
        ],
    } | (more.kernels(L, S, M, C) if more else {}))[name]()


crate, name, antt = sys.argv[1], sys.argv[2], os.path.abspath(sys.argv[3])
own = [a[4:] for a in sys.argv[4:] if a.startswith("own=")]
more = None
for a in sys.argv[4:]:
    if a.startswith("more="):
        its = importlib.util.spec_from_file_location("more", a[5:])
        more = importlib.util.module_from_spec(its)
        its.loader.exec_module(more)
lib, spec = open(f"{crate}/src/lib.rt").read(), open(f"{crate}/specs/Lib.antt").read()
rest = {os.path.relpath(os.path.join(d, f), crate): open(os.path.join(d, f)).read() for d, _, fs in os.walk(f"{crate}/src") for f in fs if f != "lib.rt"}
with tempfile.TemporaryDirectory() as tmp:
    subprocess.run(["lean", "--run", "tests/clauses/Print.lean"] + (["--texts", name, tmp, more.TEXTS] if more else [name, tmp, *own]), check=True)
    its, printed = (open(f"{tmp}/{f}.antt").read() for f in ("Printed", "Formula")) if own else ("", "")
    clause, module = open(f"{tmp}/clause.rt").read(), opened(open(f"{tmp}/Clause.antt").read(), printed)
code = open(f"kernel_code/src/{code_in(module)}.antt").read()
link = re.search(r'link_name = "(\w+)"', clause)[1]


def as_printed(text):
    if text != printed:
        at = next((i for i, (a, b) in enumerate(zip(text.split("\n") + [None], printed.split("\n") + [None]), 1) if a != b), 0)
        raise Refused(f"specs/Formula.antt is not what Lean prints for this kernel, from line {at} on: `make -C kernels crate` writes it")


try:
    others(rest)
    if own:
        as_printed(open(f"{crate}/specs/Formula.antt").read())
        spec = spec.replace(f"Rattle.{os.path.basename(crate)}.specs.Formula", "VspaClauses.Formula")
        if not re.search(rf"^pub {name.removesuffix('_kernel')}_is :", spec, re.M):  # then the crate has to use the printed function itself
            its = re.sub(r"^(is_printed .* =) .*$", r"\1 refl", its, flags=re.M)
        uses, _, its = its.partition("\n\n")
        module = uses + "\n" + module + "\n" + its + PRINTED + printed
    if FROM_LINES.search(spec):
        spec = on_lines(spec, open(os.path.join(os.path.dirname(os.path.abspath(crate)), "line_kernels/specs/Lib.antt")).read())
    spec = inlined(spec, open(os.path.join(os.path.dirname(os.path.abspath(crate)), "kernel_words/specs/Lib.antt")).read())
    n = compare(lib, spec, module, code, clause, name, link, antt)
except Refused as why:
    sys.exit(f"clauses: {why}")
its_code = "and its code faults where the premises fail" if "faults_else" in module else "which has no code in kernel_code"
print(f"clauses: {name} is declared with the clause that Lean proves of {link}, {its_code}; {n} AnTT declarations accepted")
if "neg" in sys.argv[4:]:
    accepted = 0
    compare(lib, spec, module, without_lemmas(code), clause, name, link, antt)
    try:
        others(rest | {"src/more.rt": f'unsafe extern "C" {{\n    #[link_name = "{link}"]\n    pub fn more();\n}}\n'})
        print("  ACCEPTED: another file declares the symbol")
        accepted += 1
    except Refused as why:
        print(f"  refused: another file declares the symbol: {why}")
    if own:
        try:
            as_printed(other_input(printed))
            print("  ACCEPTED: specs/Formula.antt has another input")
            accepted += 1
        except Refused as why:
            print(f"  refused: specs/Formula.antt has another input: {why}")
    for what, forged in forgeries(lib, spec, module, code, name, link, clause if own else None):
        try:
            compare(*forged, clause, name, link, antt)
            print(f"  ACCEPTED: {what}")
            accepted += 1
        except Refused as why:
            print(f"  refused: {what}: {(str(why).splitlines() + [''])[0]}")
    if accepted:
        sys.exit(f"clauses: {accepted} forgeries were accepted")
