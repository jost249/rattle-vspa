# Rattle for the NXP VSPA2

This is a fork of [Rattle](https://github.com/anthropics/rattle), a Rust-like language whose programs carry machine-checked proofs. It adds a second target:
the VSPA2, the vector signal processor in NXP's LA9310.

You write a program in Rattle and say in its contract what it computes. Rattle checks the proof with AnTT, its own proof assistant. A backend written in Lean turns the program into VSPA2 code, and Lean checks a theorem about that
code. Vector kernels, such as filters and FFTs, are written in assembly and have proofs of their own.

> [!WARNING]
> Research preview. The theorems end at a model of the processor, not at the chip, and some links in the chain are tested, not proved.
> Don't rely on it for anything that matters. This is not a product of NXP or Anthropic, and neither supports it.

## What is here

| Folder | Content |
|---|---|
| [`vspa-model/VspaModel`](vspa-model/VspaModel) | in Lean: a model of the VSPA2, an assembler, a timing checker, the backend and its proofs |
| [`vspa-model/kernels`](vspa-model/kernels/README.md) | vector kernels in assembly, each with a contract and a proof |
| [`vspa-model/rattle`](vspa-model/rattle) | example programs in Rattle that call these kernels |
| [`vspa-model/translation`](vspa-model/translation) | the proof, in AnTT, that the first step of the backend keeps the meaning of the program |
| [`vspa-model/fastsim`](vspa-model/fastsim) | a fast simulator |
| [`rattle`](rattle/README.md), [`antt`](antt/README.md), [`x86-model`](x86-model/README.md) | Rattle itself. [CHANGED_FILES.md](CHANGED_FILES.md) lists what differs from upstream, and [README-rattle.md](README-rattle.md) is upstream's README |

If you only want the assembler and the timing checker, take [vspa-tools](https://github.com/jost249/vspa-tools). It is much smaller.

## An example

[`rattle/fir_message`](vspa-model/rattle/fir_message) gets 512 complex samples and 16 taps from another processor, filters them, and answers. This is its core:

```rust
fn filter(message: &mut [Line; LINES])
    ensures { specs.Filtered (specs.words_of message.old) (specs.words_of message.new) }
{
    let (inputs, y) = message.split_at_mut(INPUTS);
    apply2::<Fir16>(y, &inputs[1..1 + SAMPLES], &inputs[1 + SAMPLES..], RESULT as u32);
}
```

`Filtered` says that the last 512 words of the message are `fir16` of the samples and the taps, bit for bit, and that the rest of the message is as it was. `fir16` is a formula. That the assembly computes it, on the
model of the machine, is a theorem in Lean ([`kernels/fir16`](vspa-model/kernels/fir16/README.md)).

## What is proved, and what isn't

| Step | How sure |
|---|---|
| The Rattle program keeps its contract | proved (AnTT) |
| The backend's first step keeps the program's meaning | proved (AnTT), for the part of the language that it takes |
| The program that AnTT speaks of is the one that Lean speaks of | compared by a program, term by term |
| "Run" means the same in both systems | tested on random programs |
| What AnTT proves about the run is what Lean's theorem assumes | read and compared by an AI model (Claude), not yet by a person |
| The machine code does what the program says, from wake-up to sleep, with the kernels running instruction by instruction | proved (Lean) |
| The linked file has these instructions | checked word by word |
| The model of the machine is the chip | tested against NXP's simulator and in part on boards |

**The step from the source to the machine code is complete only for the example programs.** The theorem that joins the two has premises. They are proved for eight programs of this repository ([list](vspa-model/docs/MESSAGE_CLOSED.md#the-line-programs)); for a new one
the build leaves some of them open and says `NOT SHOWN`. Then you still have a proof about your source and a proof about your machine code, but nothing proved that joins them.

The backend's first step turns Rattle's intermediate form (MIR) into the form that the backend works on.

Also assumed: that the compiled tools do what their source says, that the other processor sends its messages and waits for the answers as [STARTUP.md](vspa-model/docs/STARTUP.md) says, and what upstream lists in its [threat model](rattle/docs/THREAT_MODEL.md).
Nothing is proved about time, or about signal quality: the theorem says which formula is computed, not that it is the right one for your radio. [MESSAGE_CLOSED.md](vspa-model/docs/MESSAGE_CLOSED.md) goes through each step.

## Quick start

You need Linux, [elan](https://github.com/leanprover/elan) (it fetches the right Lean), `make` and Python 3.

> [!IMPORTANT]
> The proofs need memory: the largest process of `lake build` takes 10 GB, and all processes together took up to 17 GB with two threads (`export LEAN_NUM_THREADS=2`) and 26 GB with four.
> With 32 GB set two threads. With 16 GB set one: that took 40 minutes, under a limit of 14 GB. Without the setting Lean uses all cores.
> The assembler, the timing checker and the model need little: `lake build vspa-as vspa-check vspa-run` in `vspa-model` takes 0.9 GB in its largest process, and a minute or two.

This takes a program in Rattle's intermediate form (MIR), which is in the repository, to code for the VSPA2,
without Rattle's compiler and without NXP's tools:

```sh
cd vspa-model
lake build
make -C tests/program PROGRAM=symbol_message MIR=$PWD/tests/symbol_message/mir UNPROVED=1
```

`lake build` makes the Lean library with its proofs and shows its progress. Its warnings are normal. With four threads on a server with 64 cores and 256 GB all the commands together took 21 minutes, and the result takes 3.8 GB on the disk. The next command checks the proofs of the kernels, for some minutes without a word. Then the backend compiles the program, our assembler and linker make `tests/program/build/symbol_message/image.elf`, and
Lean checks the theorem in `Image.lean` beside it and compares the image with it, word by word.

`UNPROVED=1` is there because this run does not look at the Rattle source: the theorem is about the machine code and the MIR as Lean reads it, not about the contract in the source.

```sh
make -C tests/symbol_message
```

sends 60 messages to the image on the simulator in `fastsim` and compares the answers with a second computation in Python (needs numpy). It also changes one constant of the kernel and four places of the compiled program, and shows that each is refused. The whole test took 38 minutes on our server, which had other work too, most of it for the refusals.

The simulator needs gcc and an x86-64 processor with AVX2; on another one the tests say `skipped`. It uses AVX-512 if the processor has it, which is faster. Its results were compared with those of NXP's simulator, not with a chip, and with AVX2 less widely than with AVX-512. It ends a run at an instruction
that it has no compared rule for, rather than guess, and the test then says `skipped` too. More in [FASTSIM.md](vspa-model/docs/FASTSIM.md).

Next: [check and assemble a kernel of your own](vspa-model/docs/GUIDE.md), [write a program from the kernels that are here](vspa-model/docs/RECEIVER_STEP.md), or [go from a Rattle function to an image](vspa-model/docs/FROM_RATTLE.md).
The last two need the Rattle compiler, which you [build from source](rattle/README.md#building-from-source) in some hours.

## Speed

Two whole programs were measured on one LA9310 at 512 MHz, and the simulator gives the same numbers: `ofdm_message`, which transforms and corrects four OFDM symbols, takes 427 cycles (0.83 µs on the chip), and `detect_message`,
a filter and a correlation, 1,448 cycles (2.83 µs on the chip). They count from the fourth bundle of the program to the one that writes the last word of the reply; waking the core isn't included. The images measured were built with `UNPROVED=1`.

## What needs NXP's tools

Nothing in the quick start. If `VSPA_TOOL` names NXP's toolchain, the same commands use its assembler, compiler and linker instead of ours. You need it also for tests that call a routine from C, such as `make run` in a kernel's folder. `make run-own` there compares the same kernel with its reference values without them.

To run the tests on another simulator than `fastsim`, set `VSPA_SIM` to a Python module with the interface that [`simulator.py`](vspa-model/tests/program/simulator.py) describes.

## Status

A preview, version `vspa2-preview-1`. It covers the LA9310's VSPA2 with 16 arithmetic units. The language of the backend is a part of Rattle: no floating point and no 64-bit integers in scalar code, no recursion through
kernels, and a program of your own gets the theorem that joins source and machine code only if it has the form of the examples (receive a message, call one function that calls one or more kernels, answer). Even then some premises stay open, see above. Other programs build too, and the tool says which step is not proved.

## Where the content comes from

The model was written after NXP's VSPA-16SP instruction set manual, which NXP publishes under its own licence, and corrected by what the simulator and a board compute. The encodings are observations of the
output of NXP's assembler. No file or text of the manual or of the tools is included.

## Licence

[Apache-2.0](LICENSE), as upstream. [NOTICE](NOTICE) has the notices of upstream and of others.
