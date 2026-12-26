# Theorems

All of this is in Lean (`VspaModel/`). `lake build` checks the library; the theorems about one program are written and checked by
`make -C tests/translation prog` ([FROM_RATTLE.md](FROM_RATTLE.md)).

## Trust base

- **Axioms**: `propext`, `Classical.choice`, `Quot.sound`. A generated theorem file fails if its theorems use others. No `sorry`.
  The `*_load` lemmas, which tie a kernel's literal program to its source text, use `native_decide` and so trust Lean's compiler. The kernel contracts do not use them.
- **The machine model** ([MACHINE.md](MACHINE.md)). It is a model, tested against NXP's simulator and in part on a chip.
- **The front end**: the reading of the MIR folder into Lean, and the Rattle compiler that made the MIR. No theorem in Lean ([TRANSLATION.md](TRANSLATION.md)).
- **The source premise**: most theorems start from a run of the MIR, `execG`. That this run exists and what it gives has to come from somewhere else (see below).

## The main theorems

| Theorem | File | What it says |
|---|---|---|
| `Prg.packed_returns`, `Prg.packed_total` | `Pack/ProgPacked.lean`, `ProgPanic.lean` | the packed code, called from C, returns with what `execG` says (or panics), kernels as one step each |
| `Prg.full_returns`, `Prg.full_total` | `Pack/ProgFull.lean`, `FullTotal.lean` | the same on the whole-program machine, bundle by bundle, with the kernels' instructions |
| `Prg.wake_total`, `Prg.wake_again` | `Pack/Wake.lean` | from the wake-up stub to `done`, and the core can sleep and wake again |
| `Prg.wake_full` | `Pack/FullWake.lean` | the same bundle by bundle; memory before every bundle is as allowed |
| `Prg.message_closed`, `Prg.message_answered` | `Pack/MessageClosed.lean`, `SourceTwin.lean` | from a message in memory to the answer, given a premise about the source (`SourceGives`) |
| `reply_only`, `answer_after` | `Pack/AnswerFirst.lean`, `AnswerLast.lean` | when `answer` has the request's number, the rest of the reply is there |
| `lines_run` | `Proofs/LineSound.lean` | a line kernel that passes the check computes its description |
| `clause_pre`, `clause_ok` | `Backend/LineClause.lean`, `CountClause.lean` | the clause that Rattle gets for a line kernel is implied by the kernel's theorem |
| `pack_sound`, `reorder_sound` | `Pack/Sched.lean`, `Reorder.lean` | [PACK.md](PACK.md) |
| `homes_ok`, `home_run` | `Backend/HomeStmts.lean`, `HomeFn.lean` | [REGALLOC.md](REGALLOC.md) |

For a program the generated file has instances: `prg_runs`, `prg_source`, `prg_total`, `prg_fullTotal`, `prg_fullSource`, and for an entry with a message
`prg_wake`, `prg_fullWake`, `prg_closed`, `prg_answered`. Variants ending in `At` have the unproved conditions of your own kernels as premises; quote those.
The command says which theorems it wrote.

## What is not proved by these

- That a run of the source exists (the program ends, stays in its memory, meets each kernel's precondition), and that it meets your contract. For a program of a
  certain form this comes from the proof in AnTT, joined by comparisons and reading ([MESSAGE_CLOSED.md](MESSAGE_CLOSED.md)). For other programs it is a premise.
- Anything about time.
- That the image on the chip is the file that was compared, and that the C code in it leaves the program's stack and code alone.

## From Rattle source to silicon

The chain is: Rattle's verdict on the source; the translation of the MIR (AnTT); the comparison of the two systems; the theorems above; the linked file; the model
against the chip. Each step and how sure it is: [MESSAGE_CLOSED.md](MESSAGE_CLOSED.md).

## The linked file

With `ELF=image.elf` the theorem file is written only if the image has its texts: our assembler encodes each text, fills in the addresses of the image and compares
every word (`Encode/Image.lean`, `Pack/LinkedImage.lean`). It also checks the stack limit, the panic flag and, with `BUFFERS=`, the buffers that C passes.
It is a test of one image, not a theorem. It trusts the encoding table, the loader, and the C code of the image, which is not compared.

## Inside a kernel

For the scalar machine a kernel is one step, but another bus master sees memory at each of its bundles. So there is a proof about each kernel's text that **every
bundle stores in the kernel's output only** (`Proofs/AddrCheck.lean`, `KernelStores.lean`, `BitrevStores.lean`). With it `full_total`, `wake_full` and `reply_only`
hold at every bundle, also for your own kernels if you give them as a `List FullKernel` ([OWN_KERNELS.md](OWN_KERNELS.md)).

## The kernels' two texts

A Rattle program calls a kernel through a clause, which is an axiom there. The same clause is written in Lean and proved from the kernel's theorem.
`make -C tests/clauses ANTT=path` checks that the two texts are the same. One condition is not in the clause: all that a call reads and writes lies in the data memory.
It is a premise of the theorems about the image (`InDataMemory`).

## How a kernel proof works

The machine is executable and never branches on data, so for a fixed program a run can be evaluated with the data left as variables. Proofs by hand do that in pieces
with a loop invariant (`Proofs/Bitrev*.lean` is an example). For most vector kernels the check below does it for you.

## Line kernels

Many kernels do the same to every line: load a line of each input, compute, store a line, in a pipelined hardware loop. For these you write down *what* a line of the
output is, and a check that Lean's kernel evaluates finds out whether the text computes it.

**The description** is a `Shape` (`Proofs/LineCheck.lean`):

| Field | Meaning |
|---|---|
| `out` | the register with the output pointer |
| `bufs` | the inputs: pointer register, lines read ahead, whether the output may lie on it |
| `clob` | the registers that may change |
| `want` | a term for each half of an output line |
| `unit`, `outs`, `order` | for rounds that read or write several lines |
| `sum`, `rest` | for sums over the lines, written behind the loop |

A term is built like the machine's data path: `ld b k h` (half `h` of line `i + k` of input `b`), `rd` with mode, sign and precision, `au` (`rmad`, `cmad`),
`wr`. `Proofs/LineMul.lean` is a small example with its proof; `kernels/` has more. `Backend/CountKernel.lean` adds a second count at run time, such as the number
of taps. `Backend/Formula.lean` states the kernel's function as an expression, from which Rattle's declaration is printed.

**The check** (`accepts`) runs the text on terms with the real latencies, finds a description that holds at the start of every round, and compares each stored term
with `want`. **The theorem** (`lines_run`) then says: from any state in which a kernel may be called, with a count from 1 to 65536 and buffers that fit, the routine
returns without a fault, each output word is `want` of the inputs as they were at the call, and nothing else changes.

If a kernel is refused, `#eval why text.code text.loopEnd 0 shape` in its Lean file names the bundle, the round, the term found and the term expected.

Know as an author:

- Every `set.loop` needs its size. A count of 0 is not covered (the hardware takes it as 65536).
- A loop inside or beside the main loop is followed only if its count is a number in the text; a third level is refused.
- The last arithmetic op has to be an `rmad` or `rmac`, so that the next kernel may start.
- FFT modes need the switches in control register 15 on before and off after.
- Only values are checked. The kernel also has to pass `vspa-check` ([RULES.md](RULES.md)).
- The theorem says nothing about unknown words: inputs that were never written give a result that is worth nothing.
