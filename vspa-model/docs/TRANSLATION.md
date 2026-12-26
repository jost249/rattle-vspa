# The translation proof in AnTT

The first step of the backend turns Rattle's MIR into the backend's smaller MIR. Rattle's semantics of MIR is defined in AnTT, so this step is proved in AnTT
(`vspa-model/translation`). The later steps are proved in Lean ([PROOFS.md](PROOFS.md)).

The two proof assistants share no terms. The backend's MIR and its interpreter are therefore written twice, in Lean (`Backend/Mir.lean`, `execG`) and in AnTT
(the "twin", `exec_told`). That they mean the same is **tested on random programs, not proved** (`translation/tests/mirror`). That the AnTT translation gives the
same program as the Lean one (`FromRattle`) is compared on your MIR by `tests/translation/translated.py` when you give `ANTT=`.

## What is proved

No holes and no axioms; AnTT's native extensions for numbers, characters and strings are trusted.

| Theorem | What it says |
|---|---|
| `translation_sound` (`src/Sound.antt`) | if the twin runs the translated body and returns `v`, then every run of the function on Rattle's machine faults, runs out of room, or returns a value that `v` stands for, with memory as the twin has it |
| `translation_aborts` | if the twin panics, Rattle aborts or faults |
| `not_stuck` (`src/NotStuck.antt`) | where Rattle's run never faults, the compiled function's run in the model is not stuck, with any fuel. It does not say that the run ends. Limits below |
| `some_result` (`src/Total.antt`) | the run ends, for a program without C routines, if you prove the premises, among them that every fair run of the Rattle program halts |
| `verdict_main_meets`, `verdict_lines_gives` (`verdict/src/`) | for programs that receive a message, call one function and answer: from the verdict on `main`, the run from a memory that holds the message ends and its answer meets `main`'s contract |

`translation_sound` is partial correctness: that a run does not fault and does end comes from the Rattle verdict and the theorems about the twin.
The instances in the repository are proved for each function by name; for a program of your own `translated.py` says which functions are covered.

## The limits of the fragment

- **Targets**: 32-bit, little endian (`vspa2`).
- **Values**: `u32`, `i32`, `usize`, `bool`, `()`, pointers; `u16`, `i16`, `u8`, `i8` as locals, parameters, results, fields and elements behind a pointer.
- **Aggregates**: stack arrays; structs of words in locals, memory and calls; many enums of words, also behind references. Several layouts are refused, among them
  tags of one byte in memory, niches and pointers inside enum fields.
- **Code**: the checked and wrapping operators, loads and stores, loops, calls of functions of the program, calls of kernels through their clauses, panics.
- **Not taken**: generic functions, methods and trait tables, vectors, bulk operations, `/` and `%` on narrow integers, and intrinsics other than the system
  calls and array fills.
- `not_stuck` needs code that never divides by something that may be 0: a constant, or a variable that the code has tested first. With C routines the form is `not_stuck_in`, and each routine needs a proof of its own.
  `not_stuck_u` (`src/NotStuckU.antt`) also covers reads of memory that was never written; it excludes programs that store single bytes or that load enum words which the value's variant doesn't use.
- That a verdict exists does not by itself prove that the compiled run ends. For a program that receives a message, calls one function and answers, `verdict_lines_gives` (`verdict/src/Lines.antt`) says that the run ends,
  without a premise about termination: a check on the function's code, shown by `refl` for each program, proves it.

## What stays trusted

- Rattle's MIR semantics and the statement of the verdict.
- The twin against `Mir.lean` (tested).
- The kernels' meanings in AnTT against those in Lean (tested).
- The compiled Rattle compiler: that the MIR in the folder is what its sources say.

## Checking it

```sh
ANTT=/path/to/antt translation/tools/recheck.sh        # copies, proofs, axioms
```

With `LEAN_LIB` it also runs the tests that compare the two interpreters and the two translations. The head of the script lists the options.
The chain for a whole program with a message, step by step: [MESSAGE_CLOSED.md](MESSAGE_CLOSED.md).
