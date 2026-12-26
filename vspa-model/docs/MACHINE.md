# The machine model

`VspaModel/Machine/` is an executable model of the VSPA2 with 16 arithmetic units (LA9310). One step is one VLIW bundle. It has two levels:

- `Step.lean`, `Run.lean`: the vector machine that the kernels are proved on. `lake exe vspa-run` runs a routine on it.
- `Full.lean`: a whole program, scalar code and its kernels. A kernel's bundle is exactly a step of the vector machine. `lake exe vspa-full` runs it.

## What it covers

- Registers `a0` to `a19`, `g0` to `g11`, the vector registers, pointer sets with increments and ranges, S modes and precisions.
- The arithmetic pipeline as it is exposed: `rd` snapshots, results, `wr`, loads in flight, with their latencies.
- The source path (type conversion, S modes, sign modifiers), the arithmetic of each lane bit for bit (`VspaModel/Arith/`), butterflies, the divider, flags.
- Hardware loops, jumps with delay slots, the return stack, `done` and wake-up, data memory.
- Values that nobody wrote are tracked as unknown.

It does not model time beyond the latencies above, interrupts, DMA, the IPPU, or how far the data memory reaches (the theorems have a premise for that, `InDataMemory`).

## Where the knowledge comes from

The model is written after NXP's instruction set manual and corrected by test programs on NXP's instruction-set simulator (ISS) and, for part of it, on a chip.
Where manual and simulator disagree, or the manual says "undefined", the model follows what was measured or refuses to run. **A theorem about the model does not
show that a chip behaves this way.**

## What stops the run

Every instruction or case the model does not know stops the run with an error, so nothing is silently skipped. Examples:

- an unsupported instruction or mode;
- a `set.loop` without a size, or one whose size disagrees with its markers; a register count above 65536;
- a 17th nested `jsr`;
- a change of control register 4 or 22 from 0 in a program's code; `set.creg` of a register other than 4, 15, 22 and 24;
- an `rd`, `wr` or arithmetic op that does not fit the state of the FFT switches;
- a jump in the delay slots of another jump, or out of a hardware loop; `done` with something still in flight;
- the bundles in which simulator and chip differ (below).

A fault that depends on data, such as an odd address, is reported when the routine returns.

## Where simulator and chip differ

In these bundles the simulator departs from the chip. The model follows neither: **it stops**, so no theorem depends on them. `vspa-check` reports most of them as
errors (the T17 rules in [RULES.md](RULES.md)):

- `fill.w` or `mv.w [rV]` beside a `set.VRAptr` of another port, beside `set.VRAincr rV`, or beside a commit 3 bundles after a scalar load;
- an `mv` from some registers beside a `set.VRAptr` or `set.VRAincr` with a large value;
- `sth` beside `rmad`, `rmac`, `mads` or `maf`; `ldh.s` beside `mads`;
- certain loads after a store to an odd address;
- `S0conj` with `S0group2nc`;
- `clr.VRA` beside `set.VRAincr`.

Elsewhere the model takes a side. After an `nco` the S1 lanes are marked unknown. For `nco_freq` it follows the chip.

## Bits of an address

An address register has 32 bits, but a step cuts the result: the chip keeps 19 bits, the simulator 20. The scalar steps of the models keep 19. The vector machine
of the kernel proofs steps over 32 bits. `Machine/AddrBits.lean` has the same machine with `n` bits, and `runFuelN_eq` says that the two runs are equal if every
value that a step writes is below `2 ^ n`. The kernels are checked for this (`Proofs/AddrSteps.lean`), and the theorems about whole programs state each run both ways,
`run` and `runN 19`. The data memory lies far below this limit.

## Flags, control registers, wake-up

- Only `cmp` and `btst` (and two forms of `add` and `sub` that the model does not take further) set the flags.
- Register 22 is 1 after a reset; compiled code needs it and register 4 to be 0. The entry stub sets them.
- Register 15 holds the two FFT switches ("Butterflies" below). They stay as they are written, over `done` and the next wake-up too.
- `done` ends the run. A new go starts at address 0 with the state at the `done` ([STARTUP.md](STARTUP.md)).

## Butterflies

With the FFT switches on, `cmad` computes eight radix-2 butterflies `u + v w` and `u - v w` from the vector registers, and `S0fft<n>`, `S2fft<n>` and `wr.fft<n>`
choose the elements. The model takes these modes and `S1hlinecplx` then, and stops for what else would use the arithmetic unit. A routine has to leave the switches
off: with one on, plain arithmetic gives other results.
