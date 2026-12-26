# The specialized MIR, as a folder

This tool runs the compiler's own front end and its specializer on a program, for `x86_64` or
`vspa2`, and writes the MIR of the functions that `main` calls. The specializer inlines the
iterators, so `for i in 0..n` and `for &w in xs` become plain loops with no call and no `Option`.
The VSPA backend reads the folder in place of one from `bootstrap/vspa/vspa-mir.sh`.

The specialized MIR comes from `pack`, which is proved. The text that is written from it isn't; see
"What is trusted" below.

## Use

From the folder `rattle`, with the tool built (`bazel build //compiler/cli/dump`):

    bootstrap/vspa/specialized-mir.sh TOOL vspa2 SOURCES OUTPUT

`SOURCES` is a folder with `main.rt`, which becomes the crate `app` above `core`, `std` and `vspa_host`. It has to
start with `#![targets("x86_64-linux", "vspa2")]`, or the front end refuses it for `vspa2`. `OUTPUT`
must not exist yet. A last argument chooses what is written:

| Argument | Functions |
|---|---|
| `specialized`, or none | those that `main` calls, each on its own. `main` only names them, and isn't written |
| `program` | `main` as the only root, and what it still calls once it is specialized. This is for a program that runs as it is |
| `written` | as `specialized`, but as the front end wrote them |

For `x86_64` there is only `written`: the specializer compiles for that target directly, and leaves no MIR.

After that argument, each `NAME=FOLDER` is one more crate that `app` may name, with its `lib.rt`. It may use `core` and the crates named before it. So the folder can be
of the same sources as a program with a verdict, contracts and all:

    bootstrap/vspa/specialized-mir.sh TOOL vspa2 SOURCES OUTPUT program vspa_kernels=../vspa-model/rattle/vspa_kernels/src

Most of the run, about a minute, is `std`.

## The folder

| File | Contents |
|---|---|
| `target` | `x86_64` or `vspa2` |
| `functions` | `id path` for each function |
| `roots` | the ids of the functions that `main` calls, in the order of its text; with `program`, that of `main` |
| `<id>.mir` | `some` of the function, in the form in which `antt nf` prints it |
| `ids` | `id number` for each item that the terms name: the compiler's own number for it, a hash of its path, in decimal. The crate of `main` is `app` here, so its own items have other numbers in the program's verdict |
| `types`, `<id>.type` | the types that the terms name, and those that these name |
| `impls`, `<id>.impl` | the same for impls |
| `statics`, `<id>.static` | the same for statics, with their initial values; without a static there is no `statics` |
| `specialized` | only in a folder of specialized MIR: a line that says that bounds checks may be missing |
| `crates` | `app` and each NAME of a `NAME=FOLDER`, a line each, from `specialized-mir.sh` |
| `foreign` | `id symbol` for each C function that is called |
| `<id>.foreign` | that function's symbol, and what each parameter and the result is to C. Its `<id>.mir` is `none` |

- Ids are small numbers in the order of the walk, with the roots first. They change when the program
  does. The stable name of a function is its path.
- An instance of a generic function, if a call of one is left, has the path `GENERIC::instance`. A
  path that occurs again gets a number at its end, such as `_2`.
- A C function's id and path are those of its declaration, as in a verdict. The body that lowering
  gives it, a call of its adapter for a link with another calling convention, is left out before
  `pack`. So the program that `pack` specializes is the one that the verdict is about. If a body does
  anything else, the tool stops with an error (`forwarding/`).

## What is trusted

`pack` (`compiler/backend/build/specializing/src/packed.rt`) specializes the whole program and gives
the functions that it changed. It ensures `ArePacked`: with these in the place of the crates' own
functions, the program is a specialization (`AreSpecialized`) of the one that was linked from the crates.
`compiler/backend/build/packed` adds the program's verdict: then the new program never faults and keeps
`main`'s contract.

Whoever relies on a folder has to believe:

1. The contract of `pack`, and not a proof about this folder. The proof is of the tool's source: for
   every input, what it returns meets the contract. That the program that ran is that source, compiled
   right, rests on the bootstrapped compiler. No theorem names this text.
2. The front end, as for the compiler's own programs, and that the verdict is of the same crates.
3. The writer, `src/terms.rt`, which turns the terms of the proved crate `quote` into text and puts
   numbers for the ids.
4. `src/kernels.rt`, which writes `<id>.foreign` from the front end's types. Nothing reads that again.
   And that a C function's body may be left out. No theorem says that the program without the bodies is
   the verdict's; the two were compared for two programs.
5. `specialized-mir.sh`, which chooses the sources.

The tool guards the third step at every run. After the last file is written, `src/readback.rt` reads
them all from the disk, parses them, and compares them with the terms of the MIR in memory. It has its
own parser and no code of `terms.rt`. Each number that is an item's id has to be there as that item's
number. Any difference is an error, and the exit code is 1. This is a test and no proof. It shares
`quote`, and the names that `src/main.rt` gives to the functions aren't checked.

`tests/loops.sh TOOL` compares the MIR of three loops with `tests/loops.txt`. It shows a change, not
that the MIR is right. `tests/kernels.sh TOOL` does the same for what the folder says of C functions.
`bazel test //compiler/cli/dump/forwarding:forwarding_test` tests which bodies are left out: no source can
have a C function with another body, so it builds them.

## Only for programs with a proof

The specializer may drop a strict operation whose result nothing uses, since a strict operation has no
meaning outside its range. An index `xs[i]` checks its bounds with strict subtractions of that kind. So
the specialized MIR of a function can read past a slice where the written MIR would have stopped in a
backend that turns such a subtraction into a panic. `copy_lines` in the shared kernels is a case.

This is right for a function whose contracts are proved, where the index is always in range. Do not run
the folder's code for a program without a proof, and do not test it with arguments that break a
`requires`.

So such a folder has the file `specialized`, which the tool writes before any function. A reader has to
refuse a folder with that file, unless its caller states that the contracts are proved. The VSPA
backend's option for that is `--contracts-proved="CRATE=PROOF .."`, and it
refuses the folder if a crate in `crates` has no PROOF there. It has to be all of them, and not `app` alone: `specialized` holds for the whole folder, and code of any of them can be in a function of another,
since the specializer inlines. Neither the file nor that statement is a proof, and nothing checks what PROOF says. With `written`, the bounds checks are all there, and
there is no such file.

## What the backend needs for a loop

The three loops in `tests/loops` need these forms:

| Form | From |
|---|---|
| only words | `for i in 0..n` |
| `extract x 0 f`, a field of a struct in a local | `for &w in xs`: the pointer and the length of the slice |
| a struct with a struct in it: `construct` with a struct as a field, and `load` and `store` of the inner one as a whole | the slice's iterator, `{{pointer, length}, index}` |
| that struct in a `with_storage`, with `load` and `store` of `field_of (deref p) 0 f` | the same |
| `load (further (deref p) i)` with a word type | the element |

These also come out without calls, but need more. The backend doesn't take them yet:

| Loop | More forms |
|---|---|
| `enumerate`, `zip`, `chunks_exact` | a field of a field, `field_of (field_of ..)` |
| `zip`, `enumerate` | a `with_storage` of an `Option` of a tuple that nothing reads |
| `for w in xs` with `xs: &mut [u32]` | `further` over `u8` with a step of 4, and `with_addr` |
| `for &w in xs` with `xs: &[i16]` | loads of half a word |
