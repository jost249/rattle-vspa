# Kernels

Kernels for the VSPA2, written by hand and proved in Lean. Each has a folder with its text, the Lean file with contract and proof, a comparison with the simulator, and a README.
How to write one: "Line kernels" in [PROOFS.md](../docs/PROOFS.md). How a Rattle program calls one: [OWN_KERNELS.md](../docs/OWN_KERNELS.md). All steps to a program with a verdict: [KERNEL_TO_PROGRAM.md](../docs/KERNEL_TO_PROGRAM.md).
Which filter to take for how many taps: [FILTERS.md](../docs/FILTERS.md). The FFT in a program: [FFT.md](../docs/FFT.md).

In a kernel's folder `make prove`, `make check` and `make run-own` need no tool of NXP. `make run-own` compares the kernel with its reference values: our assembler and our
linker make a program from the kernel and `run.c`, and it runs on [fastsim](../fastsim/README.md) and on the Lean machine. `make -C kernels run-own` does it for all.
`make run` does the same with NXP's compiler and start-up code; the simulator is fastsim there too, unless `VSPA_SIM` names another one. The targets `chain`, which
run several kernels one behind the other, need NXP's compiler. You can also run a kernel's text alone on the model with `vspa-run` ([GUIDE.md](../docs/GUIDE.md)), or as part of a Rattle program.

Both also run changed texts, which have to give wrong words. In 8 kernels fastsim stops in one of them, because it uses a value that nothing wrote or a form that fastsim
doesn't take: `order` in fft128_2, fft128_3, fft256_3 and fft256_4, `start` in corr, fir, fir16 and fir_any. `run-own` names it in its last line and does not count it.

What each contract asks of the caller, besides the addresses:

- **At least one round.** `n = 0` is not allowed: the hardware loop would run 65536 times.
- **The lines that are read ahead.** They are loaded and dropped, so what is in them doesn't matter, but the buffer has to have them. The README of each kernel says how many.
- **Inputs that are written.** The theorem gives the output as a formula of the words in memory. It does not say that the output is free of unknown words: if the program never wrote an input,
  the formula still holds and the result is worth nothing. Write the inputs before the call, the lines read ahead excepted.
