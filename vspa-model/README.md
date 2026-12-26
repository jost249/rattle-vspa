# vspa-model

A formal model of the NXP VSPA2, the vector processor of the LA9310 (16 arithmetic units, single precision), with tools, a backend for
[Rattle](../rattle/README.md) and proofs.

> **Where the content comes from.** The semantics are written after NXP's VSPA-16SP instruction set manual, published under NXP's own licence, and corrected by
> what NXP's simulator and an LA9310 compute. The instruction encodings are observations of the output of NXP's assembler. No text of the manual and no file of
> the toolchain is included. This is not an NXP product. See [PROVENANCE.md](PROVENANCE.md).

## Parts

| Part | What | Where |
|---|---|---|
| Arithmetic | bit-exact AU arithmetic | `VspaModel/Arith/`, `vspa-eval` |
| `.sx` front end | parser for hand-written VSPA assembly, one line per bundle | `VspaModel/Sx/` |
| Timing checker | hazards of the exposed pipeline | `VspaModel/Timing/`, `vspa-check` |
| Assembler | encodings and ELF objects | `VspaModel/Target/`, `VspaModel/Encode/`, `vspa-as` |
| Machine model | kernels and whole programs | `VspaModel/Machine/`, `vspa-run`, `vspa-full` |
| Backend and packer | Rattle MIR to VLIW code, with theorems | `VspaModel/Backend/`, `VspaModel/Pack/` |
| Kernel proofs | contracts of assembly kernels | `VspaModel/Proofs/`, `kernels/` |
| Translation proof | the first backend step, in AnTT | `translation/` |
| FECU model | checks of the forward error correction unit's commands | `VspaModel/Fecu/`, `vspa-check` |

## Pages

| Page | For |
|---|---|
| [GUIDE](docs/GUIDE.md) | checking, assembling and running your own kernel |
| [RECEIVER_STEP](docs/RECEIVER_STEP.md) | a program from two ready kernels |
| [KERNEL_TO_PROGRAM](docs/KERNEL_TO_PROGRAM.md), [OWN_KERNELS](docs/OWN_KERNELS.md) | from your kernel to a program |
| [FROM_RATTLE](docs/FROM_RATTLE.md) | from a Rattle function to an image and a theorem |
| [MESSAGE_CLOSED](docs/MESSAGE_CLOSED.md) | what is proved for a whole program, step by step |
| [FILTERS](docs/FILTERS.md), [FFT](docs/FFT.md), [kernels](kernels/README.md) | the kernels |
| [PROOFS](docs/PROOFS.md), [TRANSLATION](docs/TRANSLATION.md), [MACHINE](docs/MACHINE.md) | theorems, translation proof, model |
| [BACKEND](docs/BACKEND.md), [PACK](docs/PACK.md), [REGALLOC](docs/REGALLOC.md), [STARTUP](docs/STARTUP.md) | how code is made and how it starts |
| [RULES](docs/RULES.md), [ENCODING](docs/ENCODING.md), [FECU](docs/FECU.md) | rules, encodings, FECU |

Comments in the sources name sections, such as "BACKEND.md §8.8", scripts and simulator tests that these pages don't have. They belong to longer working notes that are not in this repository.

## Build

```sh
cd vspa-model
lake build vspa-check vspa-run      # the timing checker and the model: 1 GB of memory, under a minute
lake build vspa-as                  # the assembler: 1 GB, about a minute
LEAN_NUM_THREADS=2 lake build       # the library with all proofs: up to 10 GB in one process and 17 GB in all, half an hour
```

A program in Rattle also needs the Rattle compiler, built from source ([how](../rattle/README.md#building-from-source), hours), and for the proof about the
source its `antt` binary.

## What needs NXP's tools

Not needed: the Lean build, `vspa-check`, `vspa-as`, `vspa-run`, `vspa-eval` and the theorems.
Nor for the image of a program that gets messages (`tests/program`, with our linker `scripts/vspa_link.py`).

Needed, named by `VSPA_TOOL`: whatever has C code in it, such as `kernels/*/run.py` and an image in which C calls Rattle ([FROM_RATTLE](docs/FROM_RATTLE.md)).

A fast simulator for long tests, without NXP's tools: [docs/FASTSIM.md](docs/FASTSIM.md).
Tests that run an image take the simulator from [`tests/program/simulator.py`](tests/program/simulator.py).
