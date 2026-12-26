# From a Rattle function to an image and a theorem

For a user of the tool: the commands from a `.rt` file to the code on the VSPA and to the theorem about that code, and what
is left to prove or to trust. The details are in [BACKEND.md](BACKEND.md) (compiler), [PACK.md](PACK.md) (packer) and
[PROOFS.md](PROOFS.md) (theorems).

All commands start in `vspa-model/`. The Rattle compiler has to be there as `../rattle/build/rattle`
([how to build it](../../rattle/README.md#building-from-source), hours). `export ANTT=…` names the `antt` that this build leaves in
`../rattle/build/cargo/release/antt`. The Lean steps build the proofs, which needs a machine with
enough memory for that. `my` and `my_kernels` stand for your
program, `f` for your function; the commands use a small example, `xor_key`, and work as they are: `make -C tests/from_rattle` runs them from the text of this page.

There is a second, larger example with its proof, the CRC-32 of a message: the function in `rattle/crc_message`,
and `make -C tests/crc_message` for the theorem, the image and a run on the simulator against zlib.

## 1. The source and its contract

Two folders. The first is a crate as `rattle/vspa_kernels` with the functions, their contracts and the proofs. `rattle/my_kernels/BUILD.bazel`:

<!-- file: rattle/my_kernels/BUILD.bazel -->
```
load("@rattle//bazel:rules.bzl", "rattle_library")

rattle_library(name = "my_kernels")
```

`rattle/my_kernels/src/lib.rt`, the example:

<!-- file: rattle/my_kernels/src/lib.rt -->
```rattle
#![targets("x86_64-linux", "vspa2")]

ghost { from native.List use get_elem? as item_at };

#[total]
pub fn xor_key(line: &mut [u32; 16], key: u32) -> u32
    ensures words { (j w : ℕ) → item_at line.old j ≡ Some w → item_at line.new j ≡ Some (bit_xor w key) }
    ensures count { result ≤ 16 }
{
    let mut ones: u32 = 0;
    let mut i: usize = 0;
    while i < 16 {
        let w = line[i] ^ key;
        line[i] = w;
        ones += w & 1;
        i += 1;
    }
    ones
}
```

`specs/Lib.antt` (empty here), `proofs/Invariants.antt` and `proofs/Lib.antt` as the skill `skills/rattle/SKILL.md` says; those of the
example are at the end of this page. `bazel run` shows
the goals that are open, `bazel build` gives the verdict. **That verdict is for x86-64 only**; the `#![targets(..)]` line
makes the goals hold for the VSPA2 as well, with its `usize` of 32 bits, and lets you ask for a verdict there. The compiler gives that one for a program, not for a library alone: write a `rattle_binary` whose `main` calls
your function, with the same line in its `main.rt`, give `my_kernels` `visibility = ["//visibility:public"]`, and build the program with `bazel build --@rattle//bazel:target=vspa2`. Without `vspa2` in the line the compiler refuses that. The commands for the library:

<!-- run: contract -->
```sh
mkdir -p rattle/my_kernels/src rattle/my_kernels/specs rattle/my_kernels/proofs rattle/my && touch rattle/my_kernels/specs/Lib.antt
bazel run //rattle/my_kernels:my_kernels.dev
bazel build //rattle/my_kernels
```

The second folder is the program for stage 0, `rattle/my`. `crates`:

<!-- file: rattle/my/crates -->
```
core ../../../rattle/library/core/src/lib.rt
app main.rt core
```

`main.rt`, whose `main` has to call each function that you want compiled:

<!-- file: rattle/my/main.rt -->
```rattle
mod kernels;

fn main() -> u8 {
    let mut line = [5u32; 16];
    kernels::xor_key(&mut line, 3) as u8
}
```

Stage 0 does not read contracts, so `kernels.rt` is made from the proved file without them; the bodies stay as they are. Name every
function of the file that is called, also those that `f` calls. The script copies functions only and says nothing of the rest: write each `const`, `struct` and `use` that they need
into `kernels.rt` by hand:

<!-- run: source -->
```sh
../rattle/bootstrap/vspa/without-contracts.sh rattle/my_kernels/src/lib.rt xor_key > rattle/my/kernels.rt
```

## 2. MIR

<!-- run: mir -->
```sh
mkdir -p work
(cd rattle/my && FRONT_END_ONLY=1 TARGET=vspa2 JOBS=6 WORK=$PWD/../../work/my \
    ../../../rattle/reference/stage0/stage0.sh --unproved crates "$PWD/../../work/my.out")
../rattle/bootstrap/vspa/vspa-mir.sh work/my work/mir
```

The first command takes about ten minutes. It lists many functions of `core` as `skipped`, which is harmless. A `skipped` line with **`app::`** is an error in your
program, such as a constant that is missing in `kernels.rt`. The command ends without an error all the same, and only the second one stops, with
`function N has no MIR and is no foreign function`. So search the output of the first for `skipped .* app::`; after such an error remove `work/mir` too. `WORK` must be a new folder: stage 0
reuses what it finds there, so remove it after each change of the source. If the program calls C routines (`extern "C"`), give the `.axioms` file of its verdict as a
third argument of `vspa-mir.sh`: it checks that the MIR calls exactly the routines that the verdict assumes.

## 3. The code and the theorem

<!-- run: code -->
```sh
make -C tests/translation prog MIR=$PWD/work/mir ENTRY=xor_key KINDS=pi LIMIT=0x1e00 SX=$PWD/work/f.sx
```

- `ENTRY` is the last part of the function's path. `KINDS` are the C arguments in order, `p` for a pointer and `i` for an integer, `-` if there are
  none. The table below has the types. `LIMIT` is the stack limit in half-words; if you do not know it yet, take any value that is large enough (step 4 checks the real one).
- Locals live in registers ([REGALLOC.md](REGALLOC.md)). `HOMES=0` leaves all of them in the stack frame: the code is slower, and the file has fewer theorems (step 5).
- It writes `f.sx`, the packed code of the C routine `xor_key`, and `tests/translation/ProgTheorem.lean` with the same program and `prg_runs`,
  and has Lean check that file. There is nothing to prove by hand. `PROGFILE=…` takes another place for it.
- If something is outside the proved fragment, it names the function and the statement and stops.
- With `ANTT` set, it stops with `NOT PROVED for this program` and the names of the functions if the proof about the translation does not cover them; the usual way out is to pass
  references as arguments instead of storing them in a struct or an enum. Without `ANTT` it only says `NOT CHECKED`.

What the function's parameters are for C, in `KINDS`:

| Rattle | `KINDS` | In C |
|---|---|---|
| `u32`, `i32`, `usize`, `bool` | `i` | one 32-bit integer; a `bool` is 0 or 1 |
| `&T`, `&mut T`, with `T` such a type, `i16`, `u16`, `i8`, `u8`, or an array of one of them | `p` | a pointer |
| `&[u32]`, `&mut [u32]`, `&[i16]`, `&[u8]`, … | `pi` | the pointer, and as the next argument the number of elements |

The result is one of the types of the first row, or `()`. `u64` is refused everywhere, and so are floats.

`u16`, `i16`, `u8` and `i8` are taken as locals, as parameters and results between Rattle functions, as fields, and as the elements of arrays and slices behind a reference. There a `u16` or `i16` is one half-word, as C's `int16_t` is,
and a `u8` or `i8` one byte, two to a half-word. An array of them as a local of a function is taken if it starts as `[x; n]`, like `let mut line: [i16; 8] = [0; 8];`. Three things are refused:
a parameter or a result of such a type at a function that C calls, because nothing says which side extends it to 32 bits (take a `u32` or `i32` there and cast it), an array of them that is copied whole or given by its elements (`[1, 2, 3]`), and `/` and `%`.

**A store of a byte rewrites its half-word.** The VSPA stores no single byte: the code reads the half-word, changes the byte and writes the half-word back. If something else writes the other byte in between, that write is lost.
So never store a `u8`, an `i8` or a `bool` through a pointer into a half-word that the M4 or a DMA also writes. No check and no theorem catches it: both speak of the one core.
For the same reason a buffer of bytes that you pass from C has to start at an even address, and if its length is odd, the byte behind it belongs to it.
An array of 32-bit words as a local can be given as `[x; n]` or by its elements, `[x, y, z]`.

The `strict` operators of these types check the range of 16 or 8 bits, their shifts an amount below 16 or 8. A cast to one of them panics if the number does not fit.

Operators on `i32`: `+`, `-`, `*`, the shifts, the bit operators and the comparisons all work; `/` and `%` are refused, and so are the `saturating` operators on every type. A shift
right by a constant is a division that rounds down. In a program with a verdict `*` on `i32` is one multiplication. Without one it also checks for overflow, which costs a division.
A cast between `u32` and `i32` must keep the number; otherwise it panics.

In Rattle an overflow is a fault, which a verdict excludes, and of a run that faults the soundness theorems say nothing. So a program without a verdict needs a claim of its own: where Rattle's operator has no value, the check panics.
That is proved for the code of each checked operator: `+`, `-`, `*`, `/`, `%`, the shifts, `-x`, the casts and the index of an array (`translation/src/OverflowPanics.antt`, and `SmallPanics.antt` for the narrow types). It is also proved of a whole run: if the first
thing that goes wrong in Rattle's run is one of these, the compiled function's run in the model ends in a panic, and not in a wrong number ([TRANSLATION.md](TRANSLATION.md)). That holds for every index of an array that the compiler takes, also in a direct load or
store `a[i]`.

**A state machine.** With `ANTT` set, the build says whether the proof covers your program. A struct with an enum in it, kept in a local, `let mut m = Machine { mode: Mode::Idle, on: true, steps: 0 }`, is compiled but not covered. These five
forms of the same machine are:

- The state belongs to the caller: `pub fn step(m: &mut Machine, x: u32)` with `match m.mode { … }` and `m.mode = Mode::Run`. The enum has no fields. C passes the pointer, sets the first state, and has to keep to Rattle's layout of the struct, with the variant's number in one byte.
- The enum and the data are locals of their own, and the `match` stands in the function that has them: `let mut mode = Mode::Idle; let mut steps: u32 = 0; loop { match mode { … } }`.
- The same locals, handed on by reference: `fn step(mode: &mut Mode, on: &mut bool, steps: &mut u32, x: u32)` with `match *mode { … }` and `*mode = Mode::Run`. The proof is then about the runs in which Rattle places its stack blocks at multiples of 4, as the
  compiled code does, and the build says so.
- The state goes in and comes back as a value: `fn next(m: Mode, x: u32) -> Mode` with `match m { … }`, called as `mode = next(mode, x)`. This is for calls between Rattle functions. An enum with fields can't be an argument.
- The state is a number: `const RUN: u32 = 1;`, and `mode: u32` in a struct of `u32`. Such a struct can be a local and can go to other functions as `&mut`. The compiler then no longer checks that you thought of every state.

## 4. The image

<!-- run: assemble -->
```sh
lake exe vspa-as -o work/f.eln work/f.sx
```

Link `f.eln` with your firmware. The linker needs from you:

- the symbol `_rattle_stack_limit`: the first address the stack must not reach, in bytes. The commands below set it to the stack's end less 0x200;
- a C routine `void rattle_panic(void)`, called when the stack does not suffice or the program aborts. It may return. For the comparison
  below it has to be the one in `main.c`: it sets the word `g_panicked` to 1;
- the kernels the program calls, such as `pf_copy_sx`. A kernel of your own needs a proof in Lean: OWN_KERNELS.md.

With the NXP tools in `$VSPA_TOOL`, and `tests/from_rattle/main.c` as the firmware of the example; the map is for the next step:

<!-- run: link -->
```sh
export LD_LIBRARY_PATH=$VSPA_TOOL/lib:$VSPA_TOOL/library
L=$VSPA_TOOL/lib/vspa2
CC="$VSPA_TOOL/bin/fsvspacc -arch vspa2 -au_count 16 -core_type sp -DVSPA2 -O3 -Os -opt=noalias_by_type
    -ansi off -mvcpu -msgstyle gcc -env $VSPA_TOOL -isystem $VSPA_TOOL/include"
cp $VSPA_TOOL/etc/LA9310/lcf/la9310_sp.lcf work/fw.lcf
echo '_rattle_stack_limit = __stack + StackSize - 0x200;' >> work/fw.lcf
$CC -c tests/from_rattle/main.c -o work/main.eln
$CC -Xlnk "-Map $PWD/work/firmware.map" -mem work/fw.lcf $L/startup_au16_sp.eln work/main.eln work/f.eln \
    $L/libc_au16_sp.elb $L/librt_au16_sp.elb -o work/firmware.elf
```

The linker's note that the size of `_xor_key` is zero is harmless.

If C passes buffers, add `BUFFERS=SYM:SIZE:ALIGN,...` to the next command (PROOFS.md, "The linked file"): it compares alignment, size and overlap with the image. Then make the theorem for this image: the stack limit from its link map, the packing from the text it was assembled from, and with `ELF=` the
linked code itself. Our own assembler encodes the program, its kernels and `rattle_panic`, and every word has to be the one in the image
([PROOFS.md](PROOFS.md), "The linked file").

<!-- run: theorem -->
```sh
make -C tests/translation prog MIR=$PWD/work/mir ENTRY=xor_key KINDS=pi PACKED=$PWD/work/f.sx NAME=xor_key MAP=$PWD/work/firmware.map \
    ELF=$PWD/work/firmware.elf
```

This step refuses to run without `ANTT`, since nothing would then check that the proof covers your source. `UNPROVED=1` skips that check, and the output says that nothing is proved about the source.

### Try it on the simulator

`main.c` calls `xor_key` on 25 edge values and 400 random inputs and compares each result with the same function in plain C: the array,
the number returned, and the words beside the array. A simulator runs the image, without a board:

<!-- run: simulate -->
```sh
python3 -I tests/from_rattle/sim.py work/firmware.elf
```

It prints the number of cases, how many were wrong, whether `rattle_panic` was called, and `ok`. The simulator is the one of `tests/program/simulator.py`. The script needs `numpy`. This is a test, not part of the proof: it covers what step 7 lists as trusted, for these inputs. For
your own function you need both a `main.c` and a `sim.py` of your own: this script has the example's number of cases, inputs and checksum in it.

## 5. What `prg_runs` says

C calls the routine with an even `sp` in the stack region, and `execG`, the meaning of the MIR, runs the function to a result `v` on
a guarded region of memory `Gd`. Then the packed code

- returns to C with `v` in `g0`,
- leaves in `Gd` exactly what the MIR run leaves there,
- changes nothing else below `sp`, and gives `sp` and `g8` to `g11` back,
- or, without room on the stack, goes to the panic instead. If no function checks its own frame (no recursion), `prg_runs` has the premise that
  there is room, and this case is gone.

## 6. What you still have to prove

`prg_source` has one premise about your function, and some about its call.

**The premise: `execG` runs the MIR `prgSrc` to a result**, `execG Gd … = some (.ret v, …)` (or to a panic, `.abort`). `v` and the memory are then what your contract says.
It asks for four things: the run ends; every load and store stays in `Gd`; no division by 0 and no call of an unknown function; every C
routine is called with its precondition. No theorem in this repository concludes it from your contract. What there is:

| Part | State | By whom |
|---|---|---|
| The source keeps its contract, and does not fault | proved, by the verdict of step 1 | you, in Rattle |
| The specialized MIR never faults and keeps the contract of `main` | proved for the MIR that the compiler's `pack` makes from a program with a verdict (`packed_is_safe`, `packed_keeps_contract`, AnTT). Step 2 of this page takes the MIR of stage 0 instead, which this theorem does not speak of | once, in AnTT |
| A run that never faults is not stuck in `exec_told`, AnTT's twin of `execG` | proved with limits (`NotStuck.not_stuck`, with C routines `not_stuck_in`, [TRANSLATION.md](TRANSLATION.md)), which hold for every function of the program: it divides only by a constant or by a variable that the code has tested first, and each C routine has a proof of its own (the ones in `kernel_code` and the line kernels) | once, in AnTT |
| From the verdict to "`exec_told` has a result at some fuel" | **not proved** for a program of your own in general; [TRANSLATION.md](TRANSLATION.md) says for which forms it is | AnTT |
| `exec_told` and Lean's `execG` are the same function | **not proved, and not provable in either system**: the two share no terms. Tests on random programs compare them (`translation/tests/mirror`) | tests |

`not_stuck` has premises of its own that no theorem gives you:

- "never faults" also excludes the abort for a type without a layout (`type_overflow`), and has to hold for the call of `f`; the verdict speaks of the runs of `main`;
- every stack allocation in Rattle finds a free place, at any aligned residue of its address modulo 4096 (`HasPlace`);
- memory and arguments of the C call match those of the Rattle run (`Mirror`, `Covers`, `ArgWords`);
- if the program calls C routines, the caller's buffers lie at the same addresses modulo 4096 in both (`Residues`).

If a function that `f` calls has an array on its stack, `execG` asks for one thing more: the call has to end the same whatever the array held at
the start (`Settled`, `Backend/TranslationExecG.lean`). A run of `execU` (`Backend/ExecU.lean`) gives you that: it keeps track of the bytes that
were written and has no result where another is read (`execU_execG`). AnTT's `exec_told` has no such track. `exec_u` has one, and `not_stuck_u` (`translation/src/NotStuckU.antt`) is about it. For these functions the
result of `execU` is a premise; it does not follow from the verdict's theorem as it stands.
`xor_key` calls no function.

So for a function of your own you have two ways. Prove the premise in Lean; then
nothing of the table is needed. Or accept it on the strength of the contract and the tests; then say so when you quote the theorem.
For `xor_key` it is accepted, not proved.

**The premises about the call**, which you or your firmware have to meet:

- each `requires` of your contract. The code doesn't test it: with `requires { n ≤ 64 }`, C has to see to it that `n` is at most 64. (`xor_key` has none);
- `sp` is even and above C's arguments; the addresses in `Gd` are not on the free stack; the return address is outside the program;
- all of `Gd` lies in the data memory, the 32 KiB from address 0 (`hG`). That the stack does is proved in the file (`prg_stackIn`).

**For a C routine of your own**: its effect, as `copybits_fok` (`Backend/CopybitsCall.lean`) shows it for one. Routines with a proof:
`pf_sum_lo2_sx`, `pf_copy_sx`, `pf_bitrev_sx`, `pf_add_sx`, `pf_mul_sx`, and the line kernels that `KERNELS` names. The tool refuses others.

## 7. What you trust

- Lean's kernel, and the axioms `propext`, `Classical.choice`, `Quot.sound`. The file fails if `prg_runs` uses others.
- The front end: that the MIR means what the source means. And the reading of the MIR folder into Lean. Tested.
- The tool changes the MIR before it compiles it: loops that fill an array become copies of a line (`Program.fill`), values and checks that
  are known already are dropped (`Program.simp`), locals get new numbers (`Program.lay`, `Program.orderBy`), and locals that may be read before
  they are written start at 0 (`Program.init`, not with `HOMES=0`). `prg_runs` is about the MIR after that. The kernel checks that `prg` is what the passes make of
  the MIR Rattle handed over, `prgSrc` (`prg_passes`), and `prg_carries` says that every run of a call in `prgSrc` is one in `prg`.
  `prg_source` puts both together: its premise is a run of `prgSrc`.
- Without `ELF=`: the reading of the packed text and of the link map; the assembler and the linker. With it: our encoding table, that the loader puts the
  image where the file says, and the C code of the image, which is not compared.
- The Lean machine: that the VSPA does what it says. Tested against the ISS and, for some images, on one chip.
- C's own routine `rattle_panic` after a panic: that it returns with `g8`, the return address and the stub's stack words as they were.

## The proofs of the example

`rattle/my_kernels/proofs/Invariants.antt`:

<!-- file: rattle/my_kernels/proofs/Invariants.antt -->
```antt
from RattleGenerated.Prelude use ThisTarget
mod invariants ⦃this_target : ThisTarget⦄ where

from Rattle.my_kernels.crate.given use xor_key-given
from Prim.Native.Nat use suc, zero
from RattleGenerated.Prelude use
    Bool, List, None, Option, Some, [], bit_and, bit_xor, length, refl, inl, inr, ℕ, ◌%◌, ◌*◌, ◌+◌, ◌-◌, ◌<◌, ◌^◌, ◌∷◌, ◌≡◌, ◌≢◌, ◌≤◌, ◌⊎◌
from native.List use get_elem?, set

abbrev pub xor_key {𝓁} : xor_key-given {𝓁, _}
xor_key = record {
  loop-i = λ now. ((j w : ℕ) → j < now.i → get_elem? now.args.line.old j ≡ Some w → get_elem? now.line.old j ≡ Some (bit_xor w now.key))
    × ((j : ℕ) → now.i ≤ j → get_elem? now.line.old j ≡ get_elem? now.args.line.old j)
    × (now.i ≤ 16) × (now.ones ≤ now.i) × (length now.line.old ≡ 16);
  loop-i-measure = λ now. 16 - now.i;
}
```

`rattle/my_kernels/proofs/Lib.antt`:

<!-- file: rattle/my_kernels/proofs/Lib.antt -->
```antt
from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where

from Rattle.core.specs.Lemmas.Auto use auto
from Prim.Native.Nat use suc, zero
from RattleGenerated.Prelude use
    Bool, List, None, Option, Some, [], bit_and, bit_xor, length, refl, inl, inr, ℕ, ◌%◌, ◌*◌, ◌+◌, ◌-◌, ◌<◌, ◌^◌, ◌∷◌, ◌≡◌, ◌≢◌, ◌≤◌, ◌⊎◌
from native.List use get_elem?, set
from Rattle.my_kernels.crate.needs use xor_key-loop-i-preserved-goal, xor_key-returns-clause-words-goal
from Rattle.core.specs.Lemmas.Unsafe.Elements use at_bound, at_set_other, at_set_same
from native.List use length-set
from native.Bits use bit_and-two-pow-sub-one, two-pow-pos
from native.Nat use mod-lt
from std.Path use ◌∙◌

pub ruleset default_tactic = (auto)

pub xor_key-loop-i-preserved {𝓁} : xor_key-loop-i-preserved-goal {𝓁}
xor_key-loop-i-preserved known =
    let inv = known.loop-i.invariant in
    let i : ℕ = known.loop-i.i in
    let below : i < length known.loop-i.line = omega (known.loop-i-test.is, inv.4) in
    let bit : bit_and known.w.result 1 ≡ known.w.result % 2 ^ 1 = bit_and-two-pow-sub-one 1 known.w.result in
    rw (known.i.is, known.ones.is) (
      (λ j w lt found.
        let c : (j < known.loop-i.i) ⊎ (j ≡ known.loop-i.i) = omega in
        elim c [
          | inl old ↦
              let ne : j ≢ known.loop-i.i = λ e. absurd (omega (old, e)) in
              at_set_other known.loop-i.line known.loop-i.i j known.w.result ne ∙ inv.0 j w old found
          | inr same ↦
              grind (at_set_same known.loop-i.line known.loop-i.i known.w.result below, same, found, known.w.is,
                known.element-line.is, inv.1 known.loop-i.i omega)
        ]),
      (λ j le. at_set_other known.loop-i.line known.loop-i.i j known.w.result (λ e. absurd (omega (le, e))) ∙ inv.1 j (omega le)),
      omega known.loop-i-test.is,
      omega (inv.3, bit, mod-lt known.w.result (two-pow-pos 1)),
      length-set known.loop-i.line known.loop-i.i known.w.result ∙ inv.4)

pub xor_key-returns-clause-words {𝓁} : xor_key-returns-clause-words-goal {𝓁}
xor_key-returns-clause-words known j w found =
    let below : j < length known.args.line.old = at_bound known.args.line.old j found in
    let lt : j < known.loop-i.i = omega (below, known.ranges.line-length, known.loop-i-test.is) in
    rw known.end-line (known.loop-i.invariant.0 j w lt found)
```
