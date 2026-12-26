# From a kernel in Lean to a program with a verdict

You have written a kernel for the vector unit and want to call it from Rattle, in a program with a proof from the message to the answer. This page goes through all steps
along one example: `rattle/symbol_message` equalizes an OFDM symbol, `y = conj(h) * (conj(s) * x)`, with two calls of `own_cmul_conj`.

**If the kernels that are here are enough, start with [RECEIVER_STEP.md](RECEIVER_STEP.md)**, a shorter page.

It is for kernels that make lines of 32 words from **two inputs, line by line**. For others see [OWN_KERNELS.md](OWN_KERNELS.md). All commands start in `vspa-model/`.
Steps 1 to 3 need Lean, 4 also the `antt` binary, 5 to 7 the bootstrapped Rattle compiler ([FROM_RATTLE.md](FROM_RATTLE.md)), and 7 a simulator (`tests/program/simulator.py`).

## What you write and what is made for you

| Step | By hand | Made or found for you |
|---|---|---|
| 1. kernel | the text, a description in Lean, the proof of one element, the same function as a formula | the check of the text, the theorem about every run |
| 2. list of kernels | an entry in `kernels/LineKernels.lean`, the module's name in `kernels/Makefile` | |
| 3. crate | | declaration, clause, the kernel's function in AnTT, `impl Kernel2` and its proof |
| 4. comparison | the kernel's name in `tests/clauses/Makefile` | clause and function against Lean |
| 5. program | code, contract, stand-in for the kernel in C, `BUILD.bazel` | |
| 6. proof | what the goals need about lines and words | the simple goals, `apply2`, everything about memory |
| 7. verdict and code | one command | verdict, specialized MIR, places in memory, image, theorem on the machine code |

## 1. The kernel

A folder `kernels/NAME` with the text `NAME.sx` and a Lean module: the description (`Shape`), a function for one element, the proof that the two agree, and the same function as a `Formula`,
which can be printed for Rattle, with the proof `formula_ok`. Copy `kernels/cmul_conj`. "Line kernels" in [PROOFS.md](PROOFS.md) says how to write the description, and what the check refuses;
[OWN_KERNELS.md](OWN_KERNELS.md), "From Rattle", what a formula can say.

```sh
make -C kernels/cmul_conj          # Lean accepts the module, and vspa-check has no warning
make -C kernels/cmul_conj run      # the simulator and the Lean machine agree, and changed texts give wrong words
```

`run` needs a `run.c` and `run.py` for your kernel. The proof doesn't need them, but they show that your formula is the one you had in mind.

## 2. The list

In `kernels/LineKernels.lean`: an `import`, a `LineCrate` with the description, the formula and its proof, a name and the comments for the crate, and the kernel's name in `crates` and `kernels`.
In `kernels/Makefile`: the module in `MODULES`.

## 3. The crate

```sh
make -C kernels crate NAME=cmul_conj
```

writes `rattle/kernel_cmul_conj`, all of it. The kernel's function `NAME n a b`, the words written from the count and the words loaded, is in `specs/Formula.antt`, printed from the
formula, with `NAME_long`, how many words it gives. `specs/Lib.antt` hands it on; the command writes that file only if there is none.

You may put a function there that suits your program's proofs better, as the crates in this repository do. Then prove `NAME_is`, that it is the printed one, and give the `LineCrate` the term
`long`, AnTT text that proves how many words your function gives.

Every kernel has a crate of its own, because a program's verdict takes the contract of every kernel in its crates as an axiom.

### A kernel with a second count

`kernels/fir_any` gets the number of taps as an argument, `t` from 13 to 33. Its description is a `CountKernel` ("Line kernels" in [PROOFS.md](PROOFS.md)), and all the steps are the same. In
Rattle the count is a parameter of the kernel's type:

```rust
apply2::<FirAny<25>>(y, x, taps, n);
```

A number that the kernel doesn't take makes the program's proof fail. Only the words may depend on the count, not the numbers of lines. The crate's proofs are copied from `rattle/kernel_fir_any`.

Lean checks such a kernel once for each count, which takes minutes. So it is listed in `kernels/LongKernels.lean`, and in `LONG` in the two Makefiles, and is checked again only when its files or
the library change. `make -C tests/program` finds out by itself which list a program needs. `rattle/taps_message` is a program with such a kernel: 512 samples from the M4, filtered with 25 taps.
For a filter with fewer than 13 taps, and for which filter to take at all, see [FILTERS.md](FILTERS.md).
For a program with an FFT, two different kernels one after the other (`rattle/ofdm_message`), see [FFT.md](FFT.md).

## 4. Is it the same kernel?

Lean proves the clause of the declaration, and that the kernel computes the formula. Whether the crate has that clause and that function is compared here:

```sh
make -C tests/clauses ANTT=path/to/antt LINES="cmul_conj NAME"
```

Add the name to `LINES` in that Makefile, too. AnTT proves that the clause's function is the printed one. **The printer is trusted**, and tested: AnTT and Lean compute the function on some words,
for one round and for two.

## 5. The program

```rust
fn equalize(message: &mut [Line; LINES])
    ensures { specs.Equalized (specs.words_of message.old) (specs.words_of message.new) }
{
    …
    apply2::<CmulConj>(&mut clear[..SYMBOL], s, x, SYMBOL as u32);
    apply2::<CmulConj>(y, h, clear, SYMBOL as u32);
}
```

- **Lines.** A kernel takes `&[Line]`, which gives it the alignment. A message arrives as words. `Room` is both. Make it in `main`, as
  `Room::<WORDS> { words: MaybeUninit::uninit(), lines: [] }`: our backend refuses a function that returns one. Then `message::receive(&mut room.words)`, `room.lines::<LINES>()`,
  and at the end `message::complete(…, unsafe { room.words.assume_init_mut() })`. That is the only `unsafe` in the example, and Rattle proves that the words are there.
- **Lines read ahead.** An input has the lines that the kernel loads past the end, here 4. Plan them in the layout of the message: `x`, `s` and `h` have 12 lines for 8 of data.
  An output that is the next call's input needs them as well: `clear` has 12 lines, and the first call writes 8 of them.
- **The count** is from 1 to 65536. If it comes from the message, test it.
- **The contract** speaks of words. `words_of` gives those of a slice of lines. Say what is left as it was, and say it if something isn't promised: `Equalized` says nothing about `clear`.
- If the kernel's function writes out its words by the count alone, as `fir16` does, make the relation in your contract `unfoldable` (`Filtered` in `rattle/fir_message`). Otherwise the
  prover sees hundreds of words in every goal of `main` and gives up.
- `main` promises what the program does with the outside: that it asks for one message, and answers it with the result.
- **The function that works on the message, between `receive` and `complete`, gets `#[inline(never)]`** (`filter` in `rattle/fir_message`). In the specialized MIR `main` is then only receive, a call and complete,
  whatever the program computes, and a proof about `main` can be the same for all programs. Without the attribute the specializer may put the function into `main`, as it did with `filter`. The call
  costs 12 cycles there, 370 instead of 358 for a message on the simulator. `equalize` in `rattle/symbol_message` stays a call without the attribute; a new program shouldn't rely on that.
- `#![targets("x86_64-linux", "vspa2")]` stands at the top of every crate.

`BUILD.bazel` names the kernel twice: `axioms = ["kernel_cmul_conj::cmul_conj_kernel"]`, and `cc_deps` with a C function of the kernel's name. **Bazel refuses `axioms` without `cc_deps`**, so the
C function has to be there also for a program that only runs on the VSPA. On x86-64 it stands in for the kernel. The verdict does not look into it.

## 6. The proof

```sh
bazel run --@rattle//bazel:target=vspa2 //rattle/symbol_message:symbol_message.dev      # the open goals, with all that is known at that place
```

A program with one call and arrays of the right lengths needs no proof of its own (`rattle/line_message`). In `symbol_message` two functions need one, about 50 lines in all:

- `equalize`: that `x`, `s`, `h`, `clear` and `y` are the parts of the message that the contract speaks of. This is arithmetic with `take` and `drop`. `line_kernels/specs/Lemmas.antt` has
  it for the two usual layouts (`one_call`, `two_calls`, below), and for others the steps (`words_take`, `words_drop`, `words_of-append`). `whole` turns what a goal knows about each line's length into the form that these lemmas ask for.
- `answer`: that the first word of the first line is the message's first (`first_word`, in the same file). This function is the same in every such program.

`rattle/fir_message` has one call instead of two, and `one_call`, below, does the arithmetic for it.

**With one call you hardly need to prove anything yourself.** If the message is one line, then the lines of the two inputs in the order of the kernel, then the result, `one_call` in the same file
is the whole first part. You give it the kernel's function and the numbers of lines:

```
correlated = one_call (corr32 16) 18 1 16      -- 18 lines of samples, 1 with the sequence, 16 for the result
```

Copy `rattle/corr_message`, which finds a known sequence in 512 samples, or `rattle/taps_message` for a kernel with a second count. What changes is the names, the kernel's function and the
numbers of lines and words, in `specs/Lib.antt` and in the two files of `proofs/`.

**Two calls in a row**, the second on what the first wrote: `two_calls`, in the same file. The layout is the inputs, the lines in between, the result. The second kernel's own input is the
last of the inputs. Copy `equalize-returns` from `rattle/symbol_message/proofs/Lib.antt`. You give `two_calls` the two functions and the places and numbers of lines; the rest of the text is
what the goal knows of the slices.

There the second call reads 12 lines, and only 8 of them have a value that the contract can name. `cmul_conj_first` says that the other 4 make no difference. A kernel that reads lines ahead
needs such a lemma if it is the second one, and you write it.
With two different kernels copy `rattle/detect_message`: it filters samples with `own_fir16` and looks for a known sequence in the result with `own_corr32`, the first step of a receiver.
`corr32_first` is the lemma of the correlation there. Give `two_calls` the function `λ v w. corr32 16 w v`, as there the samples are what
is in between and the sequence is the last of the inputs. `corr_first` (`antt/src/Vspa/Corr.antt`) proves it for all lengths of `kernels/corr/gen.py`.

**More than two calls**: `rattle/packet_message` has four, a product and a moving sum, twice. Each pair is a function of its own on the front of the message, up to and with its result, so
`two_calls_in` gives the whole proof of a pair: like `two_calls`, but the second kernel's own input may lie anywhere among the inputs. The second function's inputs include the first one's result,
which stays as it is. `measure-returns` puts the pairs together, with `within` for a part of the first words of a message; it knows nothing of the kernels but which lines they use.

**Several kernels as one function**: `rattle/fft128` and `rattle/fft256` call the passes of a long FFT one behind the other. Their contract names the passes' functions, each with the lines of the
table that it reads, so whoever calls `fft128` has one call to prove and needs a second buffer for what is in between. `rattle/spectrum_message` does it: `one_call_room` is `one_call` with lines behind the
result of which nothing is said. That the passes make up the whole transform is proved in Lean ([kernels/fft128_1](../kernels/fft128_1/README.md)), not in AnTT.

`apply2` itself and the addresses give no goals: alignment, overlap and the lines read ahead follow from the types and the lengths.

Then change the program so that it is wrong (two inputs exchanged, a line too few) and see that the trial fails. That is how you find a contract that says too little.

## 7. Verdict and machine code

```sh
make -C tests/program PROGRAM=symbol_message BAZEL=bazel ANTT=path/to/antt      # image.elf and Image.lean, in tests/program/build/symbol_message
cat bazel-bin/rattle/symbol_message/symbol_message.verdict.axioms               # has to name your kernels and nothing else
```

A trial (`.dev`) is no verdict. A library alone has none at `vspa2`: build the program.

The first command builds the verdict and the tool that writes MIR (`bazel build --@rattle//bazel:target=vspa2 //rattle/symbol_message`, and `//compiler/cli/dump` in `rattle/`; the first time that
takes minutes). Then it makes the specialized MIR from the source, compiles it, links it with your kernel's text and writes the theorem about the linked image, which is compared with it word by word. It finds the rest
itself: the crates from the source, the kernels from the MIR, the size of the message from `receive`. The linker places the message and the reply, and the code gets the addresses from the
link map (the file `place`). The stack ends at half-word 0x1e00 unless you set `LIMIT`. `MIR=folder` takes MIR that is there.

With `ANTT` it also checks that the program in the theorem is the one that the proof about the source speaks of. That proof is there for every program whose `main` receives into a `Room`, calls one function with kernels over
lines, one or several, and answers, so also for yours if it has this form ([TRANSLATION.md](TRANSLATION.md)). `translation/tests/lines/closed.sh` makes the instance from your MIR and compares the two programs, the addresses, the stack
and the statements ([MESSAGE_CLOSED.md](MESSAGE_CLOSED.md), "The line programs"). For a new program some premises of that proof stay open: the command says `NOT SHOWN`, and until they are shown the step from the source to the image may say nothing about your program.
You need two things for it:

- `#[inline(never)]` on the function that `main` calls. Else the optimizer puts it into `main`, and the command says so.
- Your kernel in `translation/src/LineKernels.antt`, as `own_NAME` with `NAME_proper` (a Fourier transform: its name in `translation/tools/fft_words.py`), and a line for it in `KERNELS` of `translation/tests/lines/instance.py`. The kernels of `kernels/` are there.

**A program of another form stops here** with `NOT PROVED` and with the reason: two functions, a message that is not whole lines. With `UNPROVED=1` instead of `ANTT` the command goes through and says so. Then the theorem about
the image starts at Lean's reading of the MIR.

`make -C tests/symbol_message` does all this from MIR in the repository and runs 60 messages on the simulator, with the kernel as it is and with a changed one.

The specializer makes a direct call of the kernel out of `apply2`. In the theorems your kernel's text runs bundle by bundle.
The step below this command is `make prog`, see "The command" in [OWN_KERNELS.md](OWN_KERNELS.md).

## What you still have to believe

- That the printer writes the formula that Lean has proved, and that the basic functions in `antt/src/Vspa` are Lean's. Both are tested (step 4). That your own function is the printed one is proved.
- That Lean's machine is the chip, and that Rattle's semantics and its provers are right.
- That the specialized MIR does what the source does. See "What you trust" in [FROM_RATTLE.md](FROM_RATTLE.md).
- That every input was written before the call. In Rattle's types it was; for a buffer that another processor fills, that processor has to have done it.
