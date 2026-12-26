# Write a receiver step from kernels

You want a program for the VSPA that takes samples from another processor (the M4), runs two vector kernels over them, one after the other, and sends the result back. The kernels are here, with proofs. This page goes
from the empty folder to an image, a proof and a test on the simulator. You don't have to write a kernel, know the machine, or know Lean.

Two finished programs are your templates. Both have the same shape, and **a new program is a copy of `detect_message` with other names and numbers**.

| Program | First call | Second call |
|---|---|---|
| `rattle/detect_message` | filter with 16 taps, `Fir16` | look for a known sequence, `Corr32` |
| `rattle/ofdm_message` | FFT of 64 points, `Fft64` | correct the channel, `CmulConjSf` |

For one call copy `rattle/corr_message` instead, with `one_call` in its proof ([KERNEL_TO_PROGRAM.md](KERNEL_TO_PROGRAM.md), step 6). For your own kernel read that page from the start.

## What is proved in the end, and what isn't

Proved, if everything below goes through:

- **About the source** (the *verdict*): for every message, the lines of the result are the second kernel's function of what the first makes of the inputs, bit for bit, and the request and the inputs are as they were. The program
  asks for one message, answers it once, never panics and ends. The kernels' contracts are assumed there, as axioms with their names.
- **About the image**: the machine code does what Lean reads in the compiled program, on Lean's model of the machine, with the kernels running bundle by bundle. The stack is large enough.

- **That these two speak of the same program**, but for a program of your own not completely. With `ANTT=` in step 6 a third proof goes from the source's meaning to the program in the theorem about the image. It covers programs
  whose `main` receives the message, calls one function with it and answers, if that function calls one or more kernels that this proof knows (the list is in step 1). This proof has premises. For `symbol_message`, `fir_message`, `dot_message`,
  `corr_message`, `taps_message`, `detect_message`, `ofdm_message` and `spectrum_message` they are shown, as far as [MESSAGE_CLOSED.md](MESSAGE_CLOSED.md) says. **For a new program step 6 leaves some of them open** and says `NOT SHOWN`,
  without an error. Until they are shown, this third proof may say nothing about your program. The first two don't depend on it.

Not proved:

- **For a program of your own, the premises that step 6 calls `NOT SHOWN`**, see above. This version has no command that shows them for any program.
- **The seams between the three.** They are proofs in two systems, and programs compare what one hands to the other: the statements, the program, the addresses, and each kernel's function. The command lists what is
  "still supposed", and [MESSAGE_CLOSED.md](MESSAGE_CLOSED.md) explains it.
- **That the formula is what you wanted.** The verdict says "the result is `corr32` of `fir16`". Whether these functions do your job is for you to test. No theorem speaks of signal quality.
- **Anything about the values that arrive.** Wrong taps or factors give a wrong result, with a verdict.

## What you need

All commands start in `vspa-model/`.

| Needed | Check |
|---|---|
| the Rattle compiler, built once ([how](../../rattle/README.md#building-from-source), hours) and `bazel` | `ls ../rattle/build/rattle` |
| Lean, with this folder's library built (`lake build`, half an hour with two threads) | `lake build` says that it is complete |
| a simulator, for step 7 | see `tests/program/simulator.py`: `fastsim` if it is here, or what `VSPA_SIM` names |
| the `antt` binary, which the Rattle build leaves behind | `ls ../rattle/build/cargo/release/antt` |
| Python with numpy | `python3 -c "import numpy"` |

With `LEAN_NUM_THREADS=2`, `lake build` took up to 10 GB of memory in one process and 17 GB in all; more threads take more. On a shared machine give Bazel fewer workers with `build --jobs=8` in `../rattle/user.bazelrc`.

## 1. Choose the kernels

A *line* is 32 words of 32 bits, 128 bytes. Each call is `apply2::<Kernel>(y, a, b, n)`: output, two inputs, and a count `n` of at least 1.

| Kernel | Computes | `y`, lines | `a`, lines | `b`, lines | In → out | C stand-in |
|---|---|---|---|---|---|---|
| `Fir16` | `y[j] = Σ b[k] a[j+k]`, k < 16, real taps | n | n + 2 | 1, taps two in a word | hf → hf | `//rattle/fir_message:fir_c` |
| `FirAny<T>` | the same with T = 13 to 33 taps | 2n | 2n + 3 | 1 | hf → hf | `//rattle/taps_message:fir_c` |
| `CmulConj` | `y[i] = conj(a[i]) b[i]` | n | n + 4 | n + 4 | hf → hf | `//rattle/line_message:own_c` |
| `Corr32` | `y[j] = Σ conj(b[k]) a[j+k]`, k < 32 | n | n + 2 | 1, the sequence | hf → hf | `//rattle/corr_message:corr_c` |
| `DotConj` | one sum of `conj(a[i]) b[i]` over 2n lines | 1, 16 copies | 2n + 4 | 2n + 3 | hf → sp | `//rattle/dot_message:dot_c` |
| `Fft64` | n transforms of 64 points, not scaled ([FFT.md](FFT.md)) | 4n | 2n | 10, factors | hf, factors sp → sp | `//rattle/ofdm_message:own_c` |
| `Fft32`, `Fft16` | 2n transforms of 32 points, 4n of 16 | 4n | 2n | 6 and 4, factors: the first lines of the table of `Fft64` | as `Fft64` | none yet, see below |
| `CmulConjSf` | `y[i] = conj(a[i]) b[i]` | n | 2n + 4 | 2n + 4 | sp → hf | `//rattle/ofdm_message:own_c` |

- **hf** (half_fixed): a complex value in one word, the real part in the lower half. Each half is a sign bit and 15 bits of fraction, so below 1. **sp**: two words of single precision, the real part first.
- The out format of the first kernel has to be the in format of the second.
- **Lines read ahead.** Some of the lines of `a` and `b` are loaded and not used, or used only in part. They have to be there anyway, inside your message.
- **The C stand-in** is for the host only, where Bazel wants a C function for each kernel; the VSPA never runs it. For `Fft32` and `Fft16` write one yourself, `own_fft32` or `own_fft16`: take `own_fft64` in
  `rattle/ofdm_message/c/own.c` as a pattern, and the `cc_library` of the `BUILD.bazel` there with its `load` line. The name has to be the `link_name` in the kernel's `src/lib.rt`.
- What a kernel computes to the last bit is in `kernels/NAME/README.md`.

**Which kernels the proof from the source to the image knows** (`ANTT=` in step 6; `KERNELS` in `translation/tests/lines/instance.py`):

| Kernels | Known |
|---|---|
| `cmul_conj`, `cmul_conj_sf`, `fir16`, `fir_any`, `corr32`, `dot_conj`, `fft16`, `fft32`, `fft64`, `fft128_1` to `fft128_3` | yes |
| `cmul`, `add_sf`, `mul_sf`, `sub_abs`, `lag16`, `fft256_1` to `fft256_4`, and `shuf96`, `shuf192`, `shuf192t`, `rows3`, `mix3` of the interleaver | not yet: build with `UNPROVED=1`. The verdict and the theorem about the image are the same |

The names, which you need in all four files:

| Kernel | NAME | in `main.rt` | axiom | function in `specs` and `proofs` |
|---|---|---|---|---|
| `Fir16` | `fir16` | `use kernel_fir16::Fir16;` | `kernel_fir16::fir16_kernel` | `fir16 n a b` |
| `CmulConj` | `cmul_conj` | `use kernel_cmul_conj::CmulConj;` | `kernel_cmul_conj::cmul_conj_kernel` | `cmul_conj n a b` |

and so on: `fir_any` (its function is `fir_any n T a b`), `corr32`, `dot_conj`, `fft64`, `fft32`, `fft16`, `cmul_conj_sf`. The crate is always `kernel_NAME`, in `rattle/kernel_NAME`, and the function comes from `Rattle.kernel_NAME.specs`.

For 128 and 256 points there are functions in place of a kernel, `fft128` and `fft256`; see `rattle/spectrum_message`. For more than two calls see `rattle/packet_message`. Both are explained at the end of step 6 in
[KERNEL_TO_PROGRAM.md](KERNEL_TO_PROGRAM.md); this page stays with two kernels.

**The second kernel has to be `Corr32`, `Fir16`, `CmulConj` or `CmulConjSf`**, unless you prove a small lemma: that it uses only the lines that the first one wrote, not those behind them. These four have it: `corr32_first`,
`fir16_first`, `cmul_conj_first` and `cmul_conj_sf_first`.

## 2. Lay out the message

One array of lines, in this order. It is the order that the proof expects, so keep it:

| Lines | Holds |
|---|---|
| 1 | the request, any number other than the last one, in the first word |
| … | the inputs of the first kernel, `a` and `b` |
| … | the second kernel's own input, **last of the inputs** |
| `m + e` | room for what the first kernel makes: `m` lines that it writes, and `e` that the second one only loads |
| `r` | the result |

Write down these numbers now. The proof takes them in step 5, in this order. Lines are counted from 0:

| | Meaning | `detect_message` | `ofdm_message` |
|---|---|---|---|
| `a1` `n1` | the first line and the number of lines of the first kernel's `a` | 1 19 | 11 8 |
| `a2` `n2` | the same for its `b` | 20 1 | 1 10 |
| `b` `u` | the first line of the second kernel's own input, and how many of its lines count (without those read ahead) | 21 1 | 19 16 |
| `k` | lines of request and inputs together | 22 | 39 |
| `m` `e` | lines that the first kernel makes, and lines that are only loaded | 17 1 | 16 4 |
| `r` | lines of the result | 16 | 8 |

How `m` and `e` come about, from the end: the result has 16 lines, so `Corr32` has n = 16 and loads 18 lines of `a`. It uses 17 of them (32 values reach into the next line), so the filter has to make `m` = 17, and `e` = 1.
So `Fir16` has n = 17 and needs 19 lines of samples. `Fir16` as the second kernel is the same: `m` = n + 1 and `e` = 1. For `CmulConj` as the second kernel, `m` = n and `e` = 4; for `CmulConjSf`, `m` = 2n and `e` = 4.

The first kernel also loads lines that it doesn't use, `CmulConj` four behind its `a` and four behind its `b`. `n1` and `n2` count them. The next input may lie there; where none follows, leave lines free in the message, and count them in `k`.

A message can have up to about 12 KB, 96 lines. The address space for data, message and stack is 32 KB.

## 3. Copy the program

```sh
cp -r rattle/detect_message rattle/NAME_message
grep -rn "detect\|Detect" rattle/NAME_message        # every name to change
```

`NAME_message` stands for your program. There are four files. The comments at the top of `main.rt`, `BUILD.bazel` and `specs/Lib.antt` describe the old program; change them too.

**`src/main.rt`**: the constants of the layout, the two `use` lines of the kernels, and the function that `answer` calls (`detect` there). Name its parts as you like; the proof uses the names, see step 5. Keep
`#[inline(never)]`, the function `answer` and `main` as they are, but for the name of your function in `answer`. The first kernel writes a part of the room, `&mut filtered[..FILTERED]`; the second reads all of it.

**`specs/Lib.antt`**: what you promise. Only these places change:

- the comment and the two `use` lines of the kernels' functions;
- `Detected`, by your name for it, everywhere;
- its two lines. All numbers are words, so 32 times a line. In general:

```
(take (32·r) (drop (32·(k+m+e)) after) ≡ SECOND (… FIRST n (take (32·n1) (drop (32·a1) before)) (take (32·n2) (drop (32·a2) before)) …))
× (take (32·k) after ≡ take (32·k) before)
```

  with the products written out, as `take 512 (drop 1280 after)`. A kernel's function takes `n`, then `a`, then `b`: `fir16 17 samples taps`, `corr32 16 samples sequence`. The second kernel's own input counts
  with `u` lines from line `b` on. Leave `unfoldable` in place;
- 1792, the words of the message, in seven places.

**`BUILD.bazel`**: the name, the two axioms, the two C stand-ins from the table in step 1 (Bazel wants a C function for each kernel; it never runs here), and the kernels' crates in `deps`.

**`proofs/Lib.antt`**: step 5.

## 4. See the goals

```sh
bazel run --@rattle//bazel:target=vspa2 //rattle/NAME_message:NAME_message.dev
```

takes from seconds to some minutes, depending on what Bazel has already. **`bazel run`, not `bazel build`**: a build of `….dev` checks nothing and never fails. It ends with `NAME_message passes its trial`, or with the first errors and what is known at that place. Errors in `src/` and `specs/` come first; go on when only
`proofs/` is left.

## 5. The proof

In `proofs/Lib.antt` change the names. In the `use` lines, name your program, the first kernel's function, and the second's function and lemma (`corr32, corr32_first`). The first proof has the name of your function with
`-returns`, and its goal with `-returns-goal`. In it change these places:

- `known.split_at_mut-inputs`, `known.end-inputs`, `known.end-rest`, `known.split_at_mut-filtered`, `known.end-filtered`, `known.end-y`, `known.index-samples`, `known.index-taps`, `known.index-sequence`:
  **the last part is the name of your variable** in `main.rt`;
- `take 22 old`: your `k`. `drop 17 room`, three times: your `m`. `take 18` and `drop 18` behind `inner.ensures`: your `m + e`;
- the call of `two_calls`: the first kernel's function with its `n`; the second's as a function of *its own input* `v` and *what is in between* `w`; then the eleven numbers of step 2:

```
two_calls (fir16 17) (λ v w. corr32 16 w v) 1 19 20 1 21 1 22 17 1 16      -- a1 n1 a2 n2 b u k m e r
```

- the three arguments `known.index-….result.now` behind `old`: the first kernel's `a`, its `b`, and then the second kernel's own input, whatever their order in the message;
- the lemma of the second kernel, with `v` and `w` in the same order as above:

| Second kernel | its function | the lemma |
|---|---|---|
| `Corr32`, the room is `a` | `λ v w. corr32 n w v` | `λ v w _ _. corr32_first n w v` |
| `Fir16`, the room is `a` | `λ v w. fir16 n w v` | `λ v w _ _. fir16_first n w v` |
| `CmulConj`, the room is `b` | `cmul_conj n` | `λ v w _ _. cmul_conj_first n v w` |
| `CmulConjSf`, the room is `b` | `cmul_conj_sf n` | `λ v w _ _. cmul_conj_sf_first n v w` |

- the three lines `known.index-….ensures.value`, in the same order as those arguments: where each input is cut out. `drop A (take B l)` for `&inputs[A..B]`, and `drop A` for `&inputs[A..]`;
- the last line, `known.apply2-2.ensures.value ∙ …`: the second kernel's function again, on `words_of l` where the room stands and on `words_of known.index-….result.now` where its own input stands.

The second proof, `answer-returns`, changes only in `known.detect`, your function's name.

Then the trial of step 4 passes. It may take only seconds, as Bazel keeps what hasn't changed. **Now break the program and see that it fails.** Exchange the inputs of the first call in `main.rt`, or give it
another count, and run the trial. Then put it back. A contract that lets this pass says too little. This also shows you that the trial does check your proof.

A trial is no verdict: it leaves out the last steps, where everything is put together. Only step 6 gives one.

## 6. Verdict and image

```sh
export ANTT=$PWD/../rattle/build/cargo/release/antt
make -C tests/program PROGRAM=NAME_message BAZEL=bazel ANTT=$ANTT
cat bazel-bin/rattle/NAME_message/NAME_message.verdict.axioms      # has to name your two kernels and nothing else
```

The first command takes some minutes, the first time up to half an hour, mostly without a word. It builds the verdict, compiles the program, links it with the kernels, and has Lean check the theorem about the image. The result is in `tests/program/build/NAME_message`: `image.elf`,
the theorem in `Image.lean`, the addresses of message, size and reply in `place`, and the compiled program in `mir/`. The output says how much stack is used, that the program of `Image.lean` is that of NAME_message, and what is
still supposed. With `UNPROVED=1` instead of `ANTT` it is faster and leaves out the comparison with the source; it says so.

## 7. Test on the simulator

```sh
mkdir tests/NAME_message
cp tests/detect_message/Makefile tests/detect_message/run.py tests/NAME_message/
# now change both files, see below
make -C tests/NAME_message take BAZEL=bazel      # keeps the compiled program in tests/NAME_message/mir
make -C tests/NAME_message
```

**`run.py`** computes the answer a second time, in Python, with the arithmetic of the chip. Change

- the comment and the layout at the top, and `wanted(message)`, which gets the words of a message and gives the list of the result's words. The functions of the kernels are there to copy: `filtered` and `correlated` in
  `tests/detect_message/run.py`, `conj_mul` in `tests/symbol_message/run.py` (it gives a list; leave out `.tolist()` if an array has to go into the next function), `fft64` and the product in single precision in
  `tests/ofdm_message/run.py` (for 32 points leave out its last stage, for 16 the last two, and change the numbers of points);
- the last line, `check(words, result, kept, wanted, text, inputs=…)`: the number of words of a message; the words of the result and the words that have to stay as they were, each as a `slice`; your function; and a text for the output. It sends
  60 messages and compares;
- `inputs`: called once for each word of a message but the first, the request, in order, it gives that word. Leave it out for random words, which are enough to compare the arithmetic. `a_signal` in this file is a signal for this filter and this correlation: take
  it out, or write one for your program, which is the only place where you see whether the program does what you want.

**`Makefile`**: `PROGRAM`, `KERNEL` (one of your two, by NAME), and `CHANGE`, a `sed` command that breaks this kernel's text. Take both from a test that has your kernel: `corr32` in `tests/detect_message`, `fir16` in `tests/fir_message`,
`cmul_conj` in `tests/symbol_message`, `fft64` in `tests/ofdm_message`, `dot_conj` in `tests/dot_message`, `fir_any` in `tests/taps_message`. For the others the lines `EDIT_…` in `kernels/NAME/Makefile` are such commands. Leave out `FORGED`: it is a list of falsified programs that
`forge.py` in `tests/symbol_message` makes, to test the tool itself.

Add the line `tests/NAME_message/build/` to `vspa-model/.gitignore`. **After a change of the program** call `take` again: the test runs
what is in `mir/`, and refuses to start with `OLD MIR` if the source of the program or of its kernels' crates has changed since.

Each of the two `make` can take ten minutes. The second one builds the image without `ANTT` and says `UNPROVED=1: NOTHING IS PROVED ABOUT THE RATTLE SOURCE OF THIS PROGRAM`. That is expected: what is proved about the source was the work of step 6, and
this step tests the image.

The output has to have these three lines, here for `detect_message`, and `make` ends without an error:

```
30720 of 30720 words of the results are …; besides the results: inputs unchanged and the reply `done` for 60 of 60 messages; …
…/changed/image.elf is not the image of this program: _own_corr32: the word at …
16015 of 30720 words of the results are …; besides the results: inputs unchanged and the reply `done` for 60 of 60 messages; …
```

The first is your program: all words right. The second says that the image with the broken kernel is refused, and the third that its results are wrong on the simulator, as they have to be. It still replies, so the rest of that line is as before.

## When it doesn't work

| What you see | Usual reason |
|---|---|
| the trial says that two types differ in a number | a number of step 2 is wrong in one of the three files |
| `known.…` has no such field | the variable has another name in `main.rt` |
| a goal in `src/` about lengths or ranges | an input has too few lines, often those read ahead, or too many: the numbers have to be exact |
| Bazel refuses `axioms` | `cc_deps` is missing |
| `the proof about whole programs doesn't take this one: …`, then `NOT PROVED for this program` | the reason stands behind the colon. The function that does the calls has no `#[inline(never)]`; or the proof doesn't know a kernel (step 1); or the program has a second function of its own (`packet_message`) or reads a constant table (`table_message`). In the last three cases take `UNPROVED=1` |
| `OLD MIR` | the source has changed: `make -C tests/NAME_message take BAZEL=bazel` |
| `no text in kernels/ … defines` | the kernel's folder has no `.sx` with that function |
| step 7 finds wrong words in your program | the formula in `run.py`, or two inputs exchanged on one side |
