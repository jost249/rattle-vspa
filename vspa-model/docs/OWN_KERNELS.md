# Your own proved kernels

Rattle code can call C routines (`extern "C"`). The backend knows five routines of this repository by name (`FromRattle.knownForeign`); any other
is refused. A project that has proved a kernel of its own in Lean can give it to `make prog` as a list. There are two kinds of list:

| | `List OwnKernel` | `List FullKernel` |
|---|---|---|
| Your proof is about | any machine you have | your text on `Machine/Step.lean` |
| Theorems for the program | up to its packed code, your routine as one step | the same, and those on `Machine/Full.lean`, where your text runs |
| Asked of the stores | nothing | each lies in the output; most texts only need a check that runs by itself |

**With an `OwnKernel` there is no whole-machine theorem.** `Machine/Full.lean` never runs your routine, and the generated file and the command
both say so. What the theorem adds to your own proof is that the code around the kernel calls it as the proof wants, and uses its result rightly.
The next sections are about this kind. For the other see "With the theorems on the whole machine".

## What you give

A Lean module with a constant of type `List OwnKernel` (`VspaModel/Pack/OwnKernel.lean`). `tests/own_kernel/OwnLook.lean` is a small one to copy
from. An entry has:

| Field | What it is |
|---|---|
| `g : Mir.Foreign` | The meaning for the caller: `sym` (C name without `_`), `kinds` of the arguments, `result`, `pre`, `reads`, `writes`, `sem` |
| `Runs u t` | The routine, started in state `u`, returns in state `t`: a run on any machine you have, seen as `Backend.St` |
| `reads` | `pre` and `sem` look at no memory outside `g.reads` |
| `det` | A run has one end at most |
| `contract` | Called with the arguments in their registers and `g.pre` true, the routine returns, with result, memory and kept registers as `g` says (`CallEff`) |
| `fixed` | The places the kernel knows from the linker: symbol, byte address, and the words that have to lie there |
| `source` | The assembler text |
| `conds`, `covers` | `g.pre` taken apart into named conditions ("The conditions of the call"). Without them the whole `pre` is one condition, named `pre` |

`pre args m` gets the memory at the call. It may ask for what an argument points to (an index below the ring's size) and for a table
at a fixed place. Name both in `reads`.

## A kernel that finds a buffer by its name

Some kernels take a pointer in C and use the linker's address of one certain buffer all the same. Such a contract holds only for
that buffer. Say it in `pre`: the argument equals the constant, and the constant is in `fixed`. For a call with another buffer there is
then no theorem, because the run of the source that the theorem starts from does not exist. Without that line the entry could not be proved;
if the meaning named the fixed buffer instead of the argument, the reader of the Rattle code would be told about other memory than the code names.

## The conditions of the call

A condition is about addresses and numbers. None of them, and no theorem, says that the words a kernel reads were ever written, or that its result is free of unknown words. That is up to you:
the program has to write the inputs before the call ("Words that nobody wrote" below).

The theorem for a program starts from a run of the source, and there is such a run only if `pre` holds at every call of your routine. A program that passes
another buffer has none, and a theorem about it would say nothing. So `make prog` settles each condition in the open. Give `pre` in pieces:

```lean
conds := [
  { name := "ring", says := "the first argument is my_ring", form := .argIs 0 0x1080 },
  { name := "count", says := "there is at least one word", form := .argIn 3 1 (2 ^ 32) },
  { name := "table", says := "the table is in place", form := .other "fun _ m => Mine.TableIn m" fun _ m => TableIn m }]
covers := …   -- all of them together give g.pre
```

| `form` | The condition | Can it be computed? |
|---|---|---|
| `.argIs i v` | argument `i` is the number `v` | if the argument is known |
| `.argIn i lo hi` | it is from `lo` to `hi` | the same |
| `.argMul i k` | it is a multiple of `k` | the same |
| `.apart i n j k` | `n` bytes at argument `i` and `k` bytes at argument `j` have none in common | if both are known |
| `.apartAt i n a k` | `n` bytes at argument `i` and `k` bytes at byte `a` have none in common | if the argument is known |
| `.apartBy same l i n a j k b` | `n + a * c` bytes at argument `i` and `k + b * c` bytes at argument `j` have none in common, where `c` is argument `l`, a count. With `same = true` the two arguments may also be equal | if all three are known |
| `.other text holds` | anything else, such as the contents of memory. `text` is Lean source for `holds`, with full names; Lean compares the two | never |

Arguments are counted from 0; addresses and sizes are in bytes. For each condition one of four things happens:

1. **It is proved.** The command follows the known values through the program to each call (`walk`, `VspaModel/Backend/KernelPremises.lean`), and Lean's kernel repeats
   that. Known are numbers and what is computed from them: in a program that gets a message the message's address (`PLACE=`), and with `ELF=` and `BUFFERS=` the buffers
   that C passes. That C passes them is then a premise too, `prg_arg0 : … = address`.
2. **It fails at a call**: the buffer is another one. The command refuses the program, and no option changes that.
3. **You list it**: `KERNEL_PREMISES=my_kernel:table,my_kernel:count`. The theorems with `At` at the end of their names (`prg_sourceAt`, `prg_fullSourceAt`, `prg_answeredAt`, …) have
   it as a premise `my_kernel_table`, with the condition written out, and the head of the file repeats the list in words. Those are the theorems to read and to quote.
4. **Otherwise the command stops** and prints the list to copy.

A premise `AtCalls … "my_kernel" C …` says: wherever the program ends if its own kernels ask for nothing, it also ends if `my_kernel` asks for `C`. That is, `C` holds at every
call of it that the run reaches.

A list with places that depend on the image writes the numbers into `text` (`s!"… {p.table} …"`).

## The command

```sh
make -C tests/translation prog MIR=… ENTRY=… KINDS=… LIMIT=… KERNELS=OwnLook:OwnLook.kernels KERNELS_PATH=…/build
```

`KERNELS` is module and constant, `KERNELS_PATH` the folder with your compiled modules (`.olean`), built with the same Lean and against this
`vspa-model`. With `ELF=image.elf` the linked image is compared as well: your routine's words with `source`, each place in `fixed` with the
symbol's address, and its words with the data that is loaded there.

It also compares the stack: from `__stack` to the limit there has to be room for the routine. How much of it the C code uses at the call is not in the image; the command prints how much it may be.
For a program that gets a message the start of the stack is known, and the comparison is complete.

The addresses in `fixed` are those of one image, so linking comes first:

1. Run the command with any addresses in the list and `SX=`, and link that text. The addresses don't change the code.
2. Read the addresses of your symbols in the link map and put them into the list.
3. Run the command again with `ELF=` (and `BUFFERS=` if C passes buffers), and with `ANTT=` and the path of the antt binary: for an image it refuses without, unless `UNPROVED=1` says
   that nothing is proved about the Rattle source. An address that is not the image's is refused.

The image needs a `rattle_panic` that does nothing but set the word `g_panicked` to 1, unless the routine cannot panic and has no stack check:
`volatile unsigned g_panicked; void rattle_panic(void) { g_panicked = 1u; }`.

If the entry function does no more than some work around such calls and cannot panic, `STACK_CHECK=0` leaves out the entry stub and its stack check. The theorem then
asks for the room on the stack (BACKEND.md, "The stack").

Refused are a routine in neither list, two kernels of one name, a name that is taken, a condition that fails or is open, and an image that differs. `make -C tests/own_kernel all image`
runs examples of each kind and such refusals (`image` needs NXP's tools). `make -C tests/own_kernel run` calls two of the example kernels on the simulator.

## What stays yours

- **That `Runs` is about `source`** (`OwnKernel` only; the text of a `FullKernel` is compared). The command compares `source` with the image, but cannot know what your proof ran. Prove it, as `look_text` does in the example.
- **That your machine is the chip's.** Nothing here runs the kernel on another model.
- **The conditions that you list.** `KERNEL_PREMISES=` proves nothing. For each one say yourself why it holds at every call. Some of it a clause says (`requires` in Rattle: a number in
  range, the words of a table that is passed), some follows from the types (what is behind a `&mut` lies apart from the other arguments). **Some of it no clause can say**, for
  example that a table which is no argument is in place. That a clause implies its condition is compared for the kernels of this repository only (PROOFS.md).
- **That a table still has its words at the call.** The comparison sees the image as loaded. A program that writes over the table later has no run in which `pre` holds.
- **The stack.** An `OwnKernel` leaves all memory outside `writes` as it was, so a kernel that saves registers on the stack does not fit.

- **Words that nobody wrote.** The model gives a value to a word that was never written, and marks it as unknown (`memU`). Contract and theorems are about the values; no theorem for a program
  asks for the marks or says that an output has none (`fits` and `does` hold for any marks). So nothing is missing when one kernel works on the output of another. What you have to see to is that
  the program has written what the kernel reads, the lines read ahead excepted. That no junk of the *registers* gets into the result does follow: `holds` is for every content of the
  registers at the entry, and the result is a function of the arguments and the memory.

## With the theorems on the whole machine

Give a `List FullKernel` (`VspaModel/Backend/FullKernel.lean`) with the same command. The program then gets every theorem that one with our own
kernels gets: `prg_fullTotal` and `prg_fullSource`, and for an entry with a message `prg_fullWake`, `prg_replyOnly`, `prg_closed` and `prg_answered`. Your text runs
in them, bundle by bundle. Nothing in this repository has to be changed. `tests/own_kernel/OwnFill.lean` is a complete example, with a loop and a store.
`MachLook.lean` beside it has two kernels for one program: one reads a table, the other stores as many lines as its argument says.

If the program also calls a kernel that you have only as an `OwnKernel`, give one `List OwnKernel`, with `FullKernel.toOwn` for the others. The theorems then end at the packed code.

| Field | What it is |
|---|---|
| `g` | The meaning, as above |
| `spec : KernelSpec` | Text (`code`, `labels`, `loopEnd`, `entry`), registers it may change, `pre` and `post` in the registers (`VspaModel/Proofs/Kernel.lean`) |
| `source` | The assembler text. The command refuses one that does not decode to `spec` |
| `holds : spec.Holds` | From every state that meets `pre` the text returns without a fault, and `post` holds. This is your proof, on `Machine.run` |
| `rest` | The machine is ready for the next kernel after it. `rest_of_spec` gives it for a kernel that ends with an AU result; one that leaves the AU alone shows that (`fill_rest`) |
| `fits`, `does` | `g.pre` gives `spec.pre`, and `spec.post` gives `g.sem`: memory and result |
| `reads`, `even`, `few`, `sym` | Small facts, most by `decide` |
| `modes` | The text sets none of the control registers 4, 15 and 22 (`.inl (by decide +kernel)`). Or it uses the FFT switches in 15: then `modes_given` with the check `okModes` |
| `conds`, `covers` | As above |
| `stores` | Every bundle stores in the output only, that is, in the words that `g.sem` writes |
| `steps` | Every step of an address register stays below 2^19, for a call whose buffers lie in the data memory (below) |
| `fixed` | As above, for a table or a buffer that the text has as a number |

`text_of% source` (`VspaModel/Proofs/OwnText.lean`) writes the decoded text into your file.

### The check of the stores

`stores` is no consequence of the contract: a kernel could write somewhere else and put the old value back. For most texts you only say where the
output is, and a check that Lean's kernel evaluates does the rest:

```lean
def areas : List Walk.Area := [⟨rA 0, false, 8, 0⟩]   -- from a0 on, in words (not lines), 8 + 0 * count of them
def plan : Walk.Plan := plan_of% prog 0                -- found by itself; a wrong one makes the check fail, never pass
stores := stores_checked plan areas 0 (by decide) (by decide +kernel) fun vals u h => …
```

What is left to show at the `…` is arithmetic about the arguments: the pointer is at a word (or a line), the area ends in the address space, and
`g.sem` writes all of it (`wordIn_run`). The count is the register that the loops take it from; it has to be at least 1. A text without any store needs
`stores_nothing` alone, and may do anything else.

The check takes line stores and `st.w` through pointers that are an argument plus a number, also stepped in hardware loops (`set.loop` with a number or with the
count register), one loop after another. Scalar loads are no matter if no such pointer comes from them.

**It refuses**, and `#eval Walk.complaints code loopEnd plan entry areas` says which bundle and why:

- a store that can lie outside the area, in any round, for any count: a round too many, a step too wide, a word before or behind;
- a store whose address comes from memory, from a logic op, or from a register that is not an argument;
- `st.w.br` (bit-reversed), and a hardware loop inside another whose count is not a number in the text;
- a loop count that is neither a number nor an argument, or that is computed from one;
- a pointer that does not grow by the same amount in every round;
- division, `mvip`, and reading the NCO's phase, wherever they stand.

A refused text may still be right. Then prove `stores` by hand; `VspaModel/Proofs/BitrevStores.lean` does it for bit-reversed addresses in nested loops.
What is no such text at all: `Machine/Step.lean` decodes no jump, no call and no symbol, so a kernel with these has no `KernelSpec` to begin with. Give it as an `OwnKernel`.
Of a table that the linker places, write the address as a number in the text and name the table in `fixed`: the image is then compared, address and words.

### The check of the steps

The proofs of a kernel are about a machine whose vector loads and stores step a register over 32 bits. The chip keeps 19 (docs/MACHINE.md, "Bits of an address"). `steps` says that this makes
no difference for the text. `steps_checked` closes it like `stores`: you say how far from the entry pointers the steps go, and the check goes through the text.

```lean
steps := steps_checked plan [⟨rA 0, 0, 64⟩, ⟨rA 1, 384, 64⟩] 0 (by decide) (by decide +kernel) fun vals u h hI => …
```

`plan` is `line_plan_of% prog 0` here: it also follows the pointers of the loads, which `plan_of%` leaves out. `⟨rA 1, 384, 64⟩`: no step leaves more than `a1` + 384 + 64 · count in `a1`, in half-words. Count the last step of a loop too, which goes past the end of the buffer. At the `…` you show that each of these
sums is below 2^19. `hI : g.InMem vals u.mem` says that all that `g` reads and writes lies in the data memory. A program's call always has that, so it is not in `g.pre`, and nobody who calls the
kernel is asked for it. `tests/own_kernel/MachLook.lean` has it for a kernel without a step (no reach at all) and for one with two buffers. A kernel over lines (`LineKernel`, `kernels/`) gets it by itself.

### A kernel that uses the stack

It does not fit into either kind. `Machine/Step.lean` has no `sp`, so no such text gets as far as a contract, and the proof of the compiler takes memory after a call to be what `g.sem` wrote and otherwise unchanged.
Keep what a kernel saves in registers that C does not keep, or in a buffer that the caller passes: that is an output like any other.

## From Rattle: a line kernel with one input, two or three

A kernel with a description ("Line kernels" in [PROOFS.md](PROOFS.md)) gets its Rattle declaration from it. `rattle/kernel_cmul_conj` is an
example, `rattle/line_message` a program that calls it. [KERNEL_TO_PROGRAM.md](KERNEL_TO_PROGRAM.md) goes through all steps to a program with a verdict.

1. **Write the kernel's function as a formula** beside its proof, in the kernel's Lean module: a `Formula` (`Backend/Formula.lean`) and `formula_ok : formula.Of kernel`, that the kernel computes
   it. A formula gives one word of the output for its place `g` and the count `n`: loads of a half-word or a word of an input, the unit's `smad` and `cmad`, a sign, a fold that runs a fixed
   number of times or as often as `n` or another argument says, and functions that it calls. `kernels/cmul_conj` is the shortest example, `kernels/dot_conj` has all of it.
   It has no tables, no comparisons of values and no permutations that depend on data.
2. **Name the kernel** in `kernels/LineKernels.lean`: a `LineCrate` with the description, the formula, a name and a comment.
3. **`make -C kernels crate NAME=cmul_conj`** writes `rattle/kernel_cmul_conj`: the `extern` declaration with its clause, the kernel's function in AnTT (`specs/Formula.antt`, printed from the
   formula), the implementation of `Kernel2` (`Kernel1` for one input, `Kernel3` for three) and its proof. Lean proves for every description that the clause's premises are enough for the kernel (`LineKernel.clause_pre`) and that the kernel
   does what the clause ensures (`LineKernel.clause_ok`). You write no AnTT. If your program's proofs want the function in another form, put that one into `specs/Lib.antt` as `NAME` and prove
   `NAME_is`, that it is the printed one. The three crates here do so; `vspa.Vspa.Formula` has lemmas for it.
4. **`make -C tests/clauses ANTT=path of the antt binary`** compares the crate's declaration with Lean's clause, and `specs/Formula.antt` with what Lean prints. AnTT has to accept that the
   function in the clause is the printed one, for all inputs. For a new kernel add its name to `LINES` in that Makefile. **What is left to trust** is the printer: that the AnTT text means what
   the formula means in Lean. As a test of it Lean writes the results for some words, for one round and for two, and AnTT has to compute the same.
5. **Call it** with `apply2::<CmulConj>(y, a, b, n)` of `rattle/line_kernels`. The slices are of `Line`, which gives them their alignment, and the inputs have the lines that the kernel reads ahead.
   After specialization nothing is left of `apply2`: the program calls the kernel. A kernel with one input is called with `apply1::<Shuf96>(y, a, n)`, one with three with `apply3::<Mix3>(y, a, b, c, n)`.
