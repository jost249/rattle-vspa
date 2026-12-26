# The backend

The backend turns the MIR that the Rattle compiler writes for a `vspa2` program into VSPA code. It is written in Lean (`VspaModel/Backend/`, `VspaModel/Pack/`).
The commands to run it are in [FROM_RATTLE.md](FROM_RATTLE.md).

## The passes, in order

| # | Pass | File | Proved |
|---|---|---|---|
| 1 | MIR folder to the backend's own MIR (the "driver's MIR"). Takes a checked subset, adds the checks that panic | `AnttTerm.lean`, `FromRattle.lean`, `LoadMir.lean` | no theorem in Lean. The same step is written again in AnTT and proved there for part of the language ([TRANSLATION.md](TRANSLATION.md)); a program compares the two on your MIR |
| 2 | Passes on the MIR: fills as line copies, simplification, loop rewrites, new numbers for the locals, a first value for locals that may be read before they are written | `ProgPass.lean`, `Simp.lean`, `Unroll.lean`, `Layout.lean`, `Init.lean`, `Order.lean` and others | each pass keeps every run (`*_carries`); the generated theorem file checks that its program is what the passes make |
| 3 | Locals get homes in registers. The allocator is not trusted; a check decides | `Allocate.lean`, `Home.lean`, `Live.lean` | [REGALLOC.md](REGALLOC.md) |
| 4 | MIR to ops of the scalar machine, with the C entry stub and the stack check | `Driver.lean`, `Home*.lean` | yes |
| 5 | Ops to VLIW bundles, in another order where that fills waits | `Pack/` | [PACK.md](PACK.md) |
| 6 | Bundles to text; `vspa-as` makes the object; the linked image is compared with the text | `Encode/`, `Pack/LinkedImage.lean` | compared word by word, not a theorem |

The source of pass 1 is the MIR's meaning `execG` (`Backend/TranslationExecG.lean`). The theorems about passes 2 to 5 are in [PROOFS.md](PROOFS.md).

## What it takes

- Values: `u32`, `i32`, `usize` (32 bits), `bool`, `()`, and `u16`, `i16`, `u8`, `i8`.
- Structs and enums as values and behind references, arrays on the stack, references and pointers, slices.
- Calls of functions of the program, recursion included, and calls of proved kernels.
- The operators that can be checked exactly at 32 bits. A failed check, an index out of range and an `abort` panic.

## The calling convention

It is the convention of NXP's C compiler, so that C and Rattle call each other.

| | Rule |
|---|---|
| Integer arguments | `g0` to `g5`, then the caller's stack |
| Pointer arguments | `a0` to `a5`, counted separately, as half-word addresses |
| Result | `g0` |
| Kept by the callee | `g8` to `g11`, `a12` to `a19` |
| Stack | `sp` counts half-words and grows upward |
| Jumps, calls, `rts` | two delay slots |

Inside Rattle code a pointer is a **byte** address (twice the half-word address); the entry stub converts the pointers that come from C.

## Calls

Rattle functions call each other with a return address in `g7` ("soft linkage"): the caller jumps, a function that calls others keeps the address in its frame.
So recursion is bounded by the data stack only, not by the hardware return stack of 16 entries. `jsr` and `rts` are used at the C boundary and for kernels.

## The stack

DMEM has no guard page. The entry stub checks once that the stack has room for the deepest chain of calls, against the link-time symbol `_rattle_stack_limit`.
Functions in a recursion check their own frames. A failed check panics. Two forms have no stub and no check, and take the room as a premise of their theorems:
a leaf that needs no frame (`Pack/BareLeaf.lean`), and `STACK_CHECK=0` for an entry that only calls C routines.

## The two calls of the entry

A Rattle `main` on the chip gets a message with `receive` and answers with `complete` (`Backend/EntryCalls.lean`). The message and the reply are at fixed places
(`PLACE=MESSAGE,SIZE,REPLY`), below byte 0x4000. `receive` becomes no code: the other processor has written the message before the wake-up.
`complete` becomes a routine that stores `result`, `status` and then `answer`. The `rattle_panic` of such a program stores status 3 and then `answer`.
Anything else around these calls is refused: a second `receive`, a call in a loop or in another function, any other access to the message before `receive`.

## Kernels and C routines

A call to `extern "C"` goes to a routine with a proof: one the backend knows by name (`FromRattle.knownForeign`), or one of your own
([OWN_KERNELS.md](OWN_KERNELS.md)). The calls in the MIR must be exactly the axioms of the program's verdict; `rattle/bootstrap/vspa/vspa-mir.sh` checks this
if you give it the verdict's `.axioms` file.

## What it refuses

Anything outside the subset stops the build with the function's name and the reason. For instance:

- `u64` and floats;
- `i32` division and remainder, and `saturating` operators;
- calls through traits that are not resolved by a known impl, and generic functions whose body names a generic parameter;
- a parameter or result of a narrow integer type at a function that C calls;
- a C routine without a proof;
- a pointer that escapes in a way the translation cannot follow.
