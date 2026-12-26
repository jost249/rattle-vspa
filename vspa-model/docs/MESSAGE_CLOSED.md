# From the M4's message to the answer in memory

The M4 writes a message of 8320 bytes into the VSPA's memory and wakes the core. The program checks the message, copies lines, writes an answer and sleeps again. This page says what is proved
about that, what is only compared, and what is assumed. The program is `rattle/tests/target/message`, written in Rattle; its image is made by `make -C tests/translation entry`.

## Words on this page

| Word | Means |
|---|---|
| verdict | Rattle's proof that the program keeps its contract, as AnTT checks it |
| twin | the backend's program written down once more in AnTT, so that both systems have it |
| seam | the place where one system's proof ends and the other's begins. Nothing is proved across it; programs compare the two sides, or somebody reads them |
| premise | what a theorem supposes. If a premise doesn't hold for a program, the theorem says nothing about that program |
| specialized | the MIR after Rattle's simplifier: generic functions have their types filled in, small ones are put into their callers. The backend starts from it |

## The statement

`Prg.message_answered` (`Pack/SourceTwin.lean`), for this program `prg_answered` in the generated theorem file:

> The core is woken, with any message in memory. Then it goes to sleep again. After that `result` is 0, `answer` is the first word of the message, and `status` and the message as it
> now is are what `main`'s contract allows for the message that was there. All other memory outside the stack is unchanged, and the core is ready for the next message.

For this program the contract says: if the message asks for a copy of `n` lines that lie inside and do not overlap, then `status` is 1, those lines are copied and nothing else in the message has changed.
Otherwise `status` is 2 and the message is unchanged.

The statement is not proved in one system. Two proof assistants each prove a part, and the seam between them is compared by programs and, in one step, by reading. It is not proved.

## The steps

| | Step | By | How sure |
|---|---|---|---|
| 1 | Rattle's `main` keeps its contract, whatever the message is | Rattle's verdict | **proved** (AnTT) |
| 2 | That also holds of the simplified MIR that the backend reads | `returns_meet` | **proved** (AnTT), for every MIR that is a version of the crates' MIR (`AreSpecialized`). That the compiler's `pack` returns such versions is proved of its source; that the compiled tool does what the source says is **trusted** |
| 3 | The MIR in the folder is the MIR that steps 2 and 4 speak of | `translation/tests/message/run.sh` | **compared**, term by term |
| 4 | The backend's program, run from a memory that holds the message (`ImageHas`), ends, returns 0, and answers as the contract allows | `main_twin`, `verdict_main_meets`; for the verdict of this program `applied_serves` | **proved** (AnTT) |
| 5 | The backend's program in AnTT is the one in Lean's theorem, at the addresses there | `translation/tests/message/closed.sh` | **compared**, term by term |
| 6 | "Run" means the same in both systems (`exec_told` and `execG`) | `translation/tests/mirror` | **compared**, on random programs only |
| 7 | What step 4 states in AnTT is what Lean takes as its premise (`SourceGives`) | by reading, see "The reading" | **read** by an AI model, not checked by a program and not yet by a person; `translation/tests/message/statement.sh` fails when either text changes |
| 8 | The memory at the wake-up has the form that step 4 asks for | `imageHas_of_wake`, `SourceGives.answers` | **proved** (Lean) |
| 9 | The packed machine code does what that run says, from the wake-up to the sleep, stub, `rattle_complete` and `rattle_panic` included, and does not run out of stack | `Prg.wake_full`, `Prg.message_closed` | **proved** (Lean) |
| 10 | The linked file has exactly these instructions | `make prog … ELF=` | **checked** word by word if `ELF=` is given, otherwise assumed |
| 11 | The machine model is the chip | test programs run on NXP's simulator and on a chip | **tested** |

Steps 3, 5, 6 and 7 are the seam. Steps 3 and 5 compare whole programs, and changed programs are refused. Step 6 is the weakest: it is evidence from random programs, and says nothing about a program that was not drawn.
Step 7 was read by two instances of an AI model (Claude Opus 5.6), once each. No program checks it, and no person has reviewed it yet. The test `statement.sh` does not repeat the reading, it only notices that it is out of date; it also changes a number in AnTT's text, in Lean's and in the contract, and each change has to be noticed. `SourceForm.lean` shows that the premise can be met: for a small program it is proved in Lean, and with a wrong contract it is refuted.

## What Lean's premise is

`prg_answered` has one premise about the source, `SourceGives`. In AnTT it corresponds to `verdict_main_twin` and `verdict_main_meets`. These two are theorems with arguments of their own:

- the verdict on `main`, and that the simplified program is the message program (`IsMessage`);
- that the two platform calls are the ones that `RattleVspaHost.Messages` describes, and that the program has a start.

`translation/tests/message/applied/` gives them the verdict that `rattle verdict` writes for this program, and proves the rest (`applied_meets`, `applied_serves`). `antt-core`, a second checker with a kernel of its own, accepts the result
and finds no axiom in it. **One premise remains, `specialized`**: the simplified program that the backend reads is a correct version of the program that the verdict is about. The simplifier is proved to ensure that, as source code; that the compiled tool does what its source says is trusted.
`applied.sh` checks it again; it needs a built compiler and is not a part of `recheck.sh`.

`Contract` in Lean is a variable. That it is `main`'s `ensures` is part of step 7.

## The reading

`translation/tests/message/seam.txt` has the statements as AnTT and Lean print them, with `main`'s contract. Two instances of an AI model (Claude Opus 5.6) compared them, part by part, one after the other. No person has reviewed this yet:

| AnTT | Lean | |
|---|---|---|
| `ImageHas`: `whole`, `ends`, `allowed`, `clear`, `above`, `fits`, `below`, `even` | the fields of the same names | the same, with `at` for `q.message` and 8320 for `q.size`. `closed.sh` checks that size and that `need` is `56 + message_run_need "run"` |
| `holds`, and `Message` (length, bytes) | `message : HoldsBytes` | the same |
| `small` | the type of `m` | memory holds half-words |
| `known`, `may` | `reads`, `may` | Both ask that the routine declares no reads. AnTT also has the table `kernels` of what routines read. It is a variable there, so it can be the one that `execG` stands for. `pre` sees the memory in Lean and only the arguments in AnTT; `may` holds for every memory, so AnTT can take a routine that may always be called (`cut`), and `execG` gets its `pre` from `may` |
| `writes`, for every memory and all numbers | `writes`, for memories of half-words and for words | `ImageHas` asks for more than Lean, and **it is proved that Lean's form is enough** (`WordRoutine.antt`). `WordImageHas` is `ImageHas` as Lean has it. For the routine that first cuts its arguments to words and the memory to half-words (`cut`) it gives `ImageHas` (`cut_image`), and the run ends with what the routine itself leaves (`words_twin`) |
| `Answers.ends` | the equation of `execG` | the same call, result 0 in local 0, and the same writes of the routine |
| `Answers.is_sent` | `HoldsBytes after … sent` | the same |
| `verdict_main_meets`: `ensures 0` of `received_log words ++ answered request status sent` | `Contract words request status sent` | the same. For exit code 0 the contract is `Serves`, so `Declines` cannot be meant |

## The line programs

`rattle/symbol_message` (57 lines from the M4, two calls of the kernel `cmul_conj`), `fir_message`, `dot_message`, `corr_message`, `taps_message`, and with several kernels `detect_message`, `ofdm_message` and `spectrum_message`, have the same chain, and so has every program that gets a message, calls one function with
kernels over lines, and answers ([TRANSLATION.md](TRANSLATION.md)). In Lean nothing is new: `SourceGives` takes the size from the place, and the theorem that `make -C tests/program` writes, `prg_answeredAt`, has it as a premise for the size
of the message. On AnTT's side the statement is `verdict_lines_gives`, for any such program `p` (`LineProgram`): from a memory as Lean's `ImageHas` has it (`WordImageHas`, `LinesWords.antt`) the run ends as `SourceGives` says (`Gives`).
`translation/tests/lines/seam.txt` has the text, and it was read once for all these programs, also by an AI model. Lean's part of it is, line by line, the one of the message program. What differs from the table above:

| AnTT | Lean | |
|---|---|---|
| `WordImageHas`: `ends`, `holds`, `allowed`, `clear` | the fields of the same names, `message` for `holds` | the same, with `size p` for `q.size` and `p.count` for half of it. `closed.sh` checks that size, and that `need` is `80 + callee_need p p.callee` |
| `aligned`: the message lies at a multiple of 128 | only `whole`, a multiple of 4 | Lean's premise is about one fixed place. `closed.sh` checks that its address is such a multiple |
| `reply_word`: the reply's address is below 2³² | `BitVec.ofNat 32 q.reply` | the address is a number in the theorem file, and it lies in data memory (`prg_answeredAt` proves that) |
| `kernels`, a table of what the foreign functions read: nothing for the routine that sends the answer, and for a kernel what its entry in `p.kernels` says (`reads_of`) | the kernels are a part of the program, and `reads` says that the routine reads nothing | the same. AnTT tells them apart by the symbol, and Lean's premise is about a routine of any name, also a kernel's. So AnTT gives the routine a name of its own (`named`), and what a routine does doesn't depend on its name. Two kernels with one symbol and different words would not make the statement false, but an image has one text for a symbol; `instance.py` refuses two kernels with the same symbol or id. That each kernel has another name is asked of the program, and `closed.sh` checks it (`fitting`) |
| the kernel's `pre` in AnTT is asked at each call | the program asks for nothing (`asks … .nothing`) | A run that ends where the kernel asks for something also ends where it asks for nothing. The theorem proves the conditions of the machine code itself (`prg_callsM`) |
| `Gives.no_array`, and `exec_told` without a word about arrays | `called` and `Settled` in `execG`: a call of a function that takes the address of something in its frame must end the same way whatever the memory outside the guard holds | `called` is the run itself where the called function takes no such address. The program's function takes none (`no_array`, shown by `refl`), and `main`, which `SourceGives` calls too, takes none either: `LinesTwin.main_fn` is printed in the text. A program whose function keeps an array is refused (`instance.py`) |
| `Gives.status_word`, `Gives.halves` | the types of `status` and `after` | numbers below 2³² and 2¹⁶, which are Lean's words and half words |
| `Gives.meets`: `ensures 0` of `received_log words ++ answered request status sent` | `Contract words request status sent` | the same, for whatever contract the program has. The exit code is 0, so a contract that also speaks of no message (`Declines`) can't be met by that |
| `WordImageHas.tables`, `beside`, and the premise `PlacedAs`: the program's constant tables (`LineProgram.tables`) lie in the memory, and this start of Rattle's program has them at the same addresses, up to a multiple of 4096 | nothing | For a program without tables each of them is `Unit`, so the two sides say the same. For one with tables Lean's premise would ask for less than AnTT needs, so `instance.py` refuses it |

This table too was read by two instances of an AI model (Claude Opus 5.6), one of which had not written it. No program checks it, and no person has reviewed it yet. The first reading found that `Gives` said nothing about the size of the status and of the half words, the second that it said nothing about arrays in the function's
frame; both are now in `Gives`, and the text that `statement.sh` compares has the two runs, `execG` and `exec_told`, in it.
What the constant tables added to AnTT's side was read once, by the instance of the AI model that wrote it; Lean's side is as it was.

**What `closed.sh` does for one program.** `translation/tests/lines/closed.sh` needs no module written by hand for the program: it makes the program's module from the MIR folder (`instance.py`), checks it, compares `main`, the types and the twin's `main`
with the folder and with the driver (`run.sh`), and then the program, the addresses, the size and the stack of the theorem file with that module. Twelve changed ones are refused, one of them with an array in the function's frame. `make -C tests/program` runs it for every program, and says why if a program
is not of this form.

What remains about the source:
- `specialized`, as above.
- The contract. The seam holds for whatever contract the program has, also for an empty one, and it says of the status only what the contract says (that it is 1 comes from `Serves`). So somebody has to read the `ensures` of each program.
- That the verdict meets the other premises of `verdict_lines_gives`, among them that the kernel's code keeps the contract in the kernel's crate. `translation/tests/lines/applied.sh` proves that for the eight programs that `applied.py` lists (`symbol`, `fir`, `dot`, `corr`, `taps`, `detect`, `ofdm`, `spectrum`). It needs a built compiler, and `make -C tests/program` doesn't run it. For any other program nobody has shown it, and `closed.sh` says so. Until then the step from the source to the image may say nothing about that program; what is proved about its source alone and about its image alone stands. This version doesn't support `applied.sh` for a new program.
- The kernel in Lean and the one in AnTT do the same. `closed.sh` goes by the name. `tests/clauses/records.py` compares the numbers of lines and the words written for all `n`, and `translation/tests/mirror/lines.sh` whole calls.

**What the command says in the end.** With `ANTT=` the last lines of `make -C tests/program` begin with "still supposed". In plain words:

- *that the statement in AnTT and the premise in Lean say the same*: the two texts were compared by reading (the table above). If they differ in a point that was overlooked, the two proofs don't fit together.
- *that this MIR is a specialized version of the MIR in the verdict, and that the verdict meets the other premises*: the first half is the trust in Rattle's compiler, that its simplifier does what its proved source says. The second is a proof that exists for the
  eight programs above. With `NOT SHOWN` it doesn't exist for yours.
- *that the kernel in Lean and the one in AnTT do the same*: each system has its own text of the kernel's function. Programs compare the numbers of lines and words, and the results of whole calls.

## Can the premises be met?

A theorem with a premise that nobody can meet says nothing. So here is each premise of `applied_serves`, for both kinds of programs, and what shows that it can be met. `applied_there` (`translation/tests/message/applied`, `translation/tests/lines/Applied.antt`) puts all of it together, for every message: a start, an image, and
no premise left but those of the last two rows.

| Premise | `tests/target/message` | the line programs | Shown by |
|---|---|---|---|
| The code without MIR keeps the contract in the verdict (`Axioms`) | the program calls none | `kept` | proof |
| The program has these types, this target, this depth of types, and room for its statics | `its_types`, `refl`, `fits` | the same | proof, about the verdict's own MIR |
| The two platform calls are those of `RattleVspaHost.Messages` | `refl` | `refl` | the same |
| The program has a start | `can_start` | `can_start` | proof |
| A message: so many bytes | `zeros_come_there` | `zeros_come` | proof (`ImagesThere.antt`) |
| The image and its memory (`ImageHas`) | `loud_there`, `quiet_there` in `TwinMain.antt` | the same in `LinesTwin.antt` | proof, for every message; in Lean `imageHas_of_wake`, for every wake-up. The routine that answers must not be a kernel: `taken_name` (`ImagesThere.antt`) proves that no image has it then, if that kernel reads something |
| `specialized`, with code that is a script (`IsTame`) | `as_written` | `tame`, `as_written` | proof, for the crates' own functions |
| `specialized` together with `is_main` and the like: the functions are those of the MIR folder | by the contract of `pack` | the same | **trusted**: `pack`'s contract is proved of its source, and there is no term for one program. `functions_there` proves that the ids are those of functions in the verdict's MIR, and `run.sh` compares the folder |

`applied.sh` changes one thing at a time, among them the kernel's id, the kernel's script, the functions in `as_written`, and the routine that answers. Each change has to be refused.

## What is assumed

- **Of the M4** ([STARTUP.md](STARTUP.md), "Assumed of the M4"): the message is in memory before the core wakes, nobody writes to it or to the reply until `answer` has come, and the results are read after that. See "No message" below.
- **Of the linker script**: the start of the stack is even and at least 274 half-words up, and from there to the limit there is room for what the program needs (150 half-words, and the line that the stub skips). Message and reply lie outside the stack.
- **Of the core**: it wakes as `Awake` says, for example at the start of the stub with fewer than 15 return addresses in use, and with the FFT switches of control register 15 off. The stub does not clear those:
  a program that ran before on the same core, without a reset since, may have left them on (STARTUP.md, "The facts").

## No message

In Rattle `receive` may answer that there is no message. Then `main` returns 1 and answers nothing, and its contract covers that (`Declines`). **The image has no such case.** The backend puts "yes, all 8320 bytes" in the place of
`receive` (`EntryCalls.entryMain`), so every wake-up counts as a message, and the bytes that lie there are taken for one.

A wake-up without a new message can happen on the chip: when the M4 sets `host_go` without having written one, or when it is set again while the program runs. Other sources of a wake-up are assumed to be off
(STARTUP.md). Then the program works on the old bytes once more, and `answer` gets their first word again. The theorem holds for that too, since it is about any bytes. It does not say that the message is new. The M4 sees this by the
request number: an answer with an old number is not the one it waits for. If the M4 is writing the next message at that moment, assumption 1 of STARTUP.md is broken, and nothing is said.

## What is not said

- Nothing about a run that uses memory which the chip does not have. Both models have a place for every address, the chip has 0x8000 bytes of data memory. So the theorems in Lean ask that message, reply and stack lie inside (`InDataMemory`,
  [PROOFS.md](PROOFS.md)), and the generated file proves it for its addresses. The start of the stack is the linker's: `make prog … ELF=` checks it.
- Nothing about time. The core does go to sleep again, but there is no bound on the cycles.
- Nothing about other programs. Steps 8 and 9 hold for any program that `make prog … PLACE=` accepts. Step 4 is proved for this one and for any program that receives a message into a `Room`, calls one
  function with kernels over lines, and answers ("The line programs").
- Nothing about C. The image has none.

## How to check it

```
make -C tests/translation entry ANTT=path/to/antt     # steps 5, 7, 8 and 9, with the refused variants
make -C tests/program PROGRAM=symbol_message MIR=$PWD/tests/symbol_message/mir ANTT=path/to/antt    # the same for a line program
translation/tools/recheck.sh                          # steps 2, 3, 4 and 6 (needs LEAN_LIB for 5 and 6)
translation/tests/message/applied/applied.sh RATTLE WORK   # step 4 for the verdict itself (some 5 GB in WORK)
translation/tests/lines/applied.sh symbol RATTLE WORK NEW  # the same for a line program, after that one
```
