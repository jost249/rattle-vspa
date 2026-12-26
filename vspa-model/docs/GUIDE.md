# Guide for kernel authors

How to use the tools on a hand-written `.sx` kernel. Nothing here needs the Rattle compiler, and sections 1 to 4 need no tool of NXP.

## 1. Setup

Install Lean with [elan](https://github.com/leanprover/elan); the version is in `lean-toolchain`. Then, in `vspa-model/`:

```sh
lake build vspa-check vspa-run vspa-eval      # about 1 GB of memory
lake build vspa-as                            # the assembler: about 1 GB as well, a minute
```

## 2. Check for pipeline hazards: `vspa-check`

```sh
lake exe vspa-check path/to/kernel.sx              # errors and warnings, exit 1 on an error
lake exe vspa-check -v path/to/kernel.sx           # also infos
lake exe vspa-check --json a.sx b.sx               # for programs
lake exe vspa-check -DNLINES=32 kernel.sx          # macros that your build defines
lake exe vspa-check --strict kernel.sx             # for generated code: more rules are errors
```

`--error RULE` makes the warnings of one rule errors. Output is `file:line: error[RULE]: …`; every rule is explained in [RULES.md](RULES.md) with its evidence
and its limits.

- Errors are violations of a measured or documented rule.
- `vspa-check` is no assembler: it doesn't report a mnemonic that it doesn't know. `vspa-as` refuses it, so assemble first.
- Warnings are patterns that can be intended, but also some that are mostly mistakes, such as a missing `rd` (T1-rd-reuse). Read them all. If yours is, put `// lint:ok <reason>` on that line. Errors cannot be suppressed.
- The checker follows straight-line code and hardware loops (each loop twice, so a hazard over the wrap-around is found). It does not follow `jmp` or `jsr`
  targets or `#include`, and it does not model stalls.

## 3. Assemble: `vspa-as`

```sh
lake exe vspa-as -o kernel.eln kernel.sx           # ELF object
lake exe vspa-as kernel.sx                         # prints each section as hex
lake exe vspa-as -DNLINES=32 -o kernel.eln kernel.sx
```

`--section NAME` with `-o` writes the raw bytes of one section. A `.sx` file is preprocessed, but `#include` is not followed; run your own preprocessor first
if you need it. What the assembler knows of the encodings: [ENCODING.md](ENCODING.md).

## 4. Run a routine on the model: `vspa-run`

It reads one JSON object per line. This runs `own_add_sf(c, a, b, n)` on one line of ones and one of twos:

```sh
python3 - <<"P" | lake exe vspa-run
import json
print(json.dumps({"file": "kernels/add_sf/add_sf.sx", "entry": "_own_add_sf",
    "regs": {"a0": "0x1800", "a1": "0xb00", "a2": "0x1000", "g0": "1"},
    "mem": [{"addr": "0xb00", "words": ["0x3f800000"] * 160}, {"addr": "0x1000", "words": ["0x40000000"] * 160}],
    "out": [{"addr": "0x1800", "n": 4}]}))
P
```

It answers with four times `0x40400000`, which is 3. Pointer arguments are in `a0`, `a1`, … and numbers in `g0`, `g1`, …, each kind in the order of the C arguments. Addresses are in half-words, words are 32 bits, and a line of
the memory is 64 half-words, that is 32 words. The kernel loads four lines ahead, so the inputs have more than one line here. The answer has the words asked for, a list `undef` of those that depend on values nobody wrote, the number of
bundles, and `notes`. An instruction that the model does not know gives an `error` ([MACHINE.md](MACHINE.md)).

## 5. The arithmetic alone: `vspa-eval`

It evaluates single operations on raw bit patterns, one JSON object per line, and writes each back with `out`:

```sh
echo '{"op":"smad","a":"0x3f800000","b":"0x40000000","c":"0x00000000"}' | lake exe vspa-eval
lake exe vspa-eval --selftest
```

Values are hex strings. The operations are listed in `VspaModel/Arith/Eval.lean` (they have names of their own, such as `smad64`, not those of the assembler; an unknown one gives `err`); `--cfg manual|ieee` chooses how corner cases round in the basic operations.

Facts for a reference model of your own: there is no infinity and no NaN (exponent 255 is a number), overflow gives plus or minus `0x7f800000`, subnormals are read
and written as signed zero, `rmad` truncates the product before the add, an add is `a * 1 + b`, and `half_fixed` is sign and magnitude.

## 6. Prove it

A kernel that works line by line needs a description and a small proof ([PROOFS.md](PROOFS.md), "Line kernels"). Copy the folder of the example that is nearest to yours, say `kernels/add_sf`: the text `add_sf.sx`, the Lean file `AddSf.lean`,
and a `Makefile` that names both (`NAME`, `MODULE`) and leaves the rest to `kernels/kernel.mk`. Then, in that folder:

```sh
make prove        # Lean accepts the text, the description and the formula
make check        # vspa-check --strict, without a warning
```

`make run-own` runs the kernel on our simulator ([FASTSIM.md](FASTSIM.md)) and compares it with reference values; it needs gcc and numpy. `make run` calls it from C and needs NXP's compiler.

If Lean refuses the text, add this line to the Lean file, behind `shape`. It names the bundle, the term found and the term expected:

```lean
#eval why text.code text.loopEnd 0 shape
```

The proof of `word` uses a lemma for each way to read a register (`rd_straight1`, `rd_real1`, …). If yours reads with a sign, which these don't have, it is short. For `S0chs` with `S0straight` in single precision:

```lean
theorem rd_chs1 (w : Nat → Word) (i : Nat) (hi : i < 64) : rdVal .straight { chs := true } 0 .single 0 w i = fneg (w i) := by
  rw [← tc_single w i hi]
  unfold rdVal readPort lineHalves
  exact arr_get 64 i hi _
```

To call your proved kernel
from Rattle: [OWN_KERNELS.md](OWN_KERNELS.md) and [KERNEL_TO_PROGRAM.md](KERNEL_TO_PROGRAM.md).
