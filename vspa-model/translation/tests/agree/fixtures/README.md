# MIR fixtures for the agreement test

Rattle MIR of a few functions of the project's own milestone crates, as the backend driver dumps
them (`<id>.mir`, and `functions`: every function id of the crate with its path). `run.sh` uses
these when it is given no MIR folder.

- `kernels/`: `copy_half`, `copy_word`, `sum_lo2_indexed`, `rev10`, `wrapping_add` and `wrapping_mul`.
  `rev10` has a local of Rattle's empty type (`4294967296.type`), which has no words.
  `copy_lines` (18071) takes two slices and calls the drop method of slices, `drop` (1240): its impl is in `impls`
  (the ids) and `1239.impl`, the types of the slice references in `types` and `<id>.type` (`src/CopyLines.antt`).
  `copy_lines_at` (18064) calls it on slices of two arrays of its own (`src/CopyLinesAt.antt`; `translate` takes it only
  with `FUSE=1`, it has two sites).
- `arith/`: `add3`, `ratio`, `checked_sum`, `signed_step`, `wrapping_add`.
- `arrays/`: `line4` and `line32`, written for the test (not dumped): a stack array of 4 and of 32
  words, written through a pointer to an element and read back (`src/Lines.antt`).
- `calls/`: `fill_at`, written for the test, which passes a stack `[u32; 32]` of its own to
  `store_line` (dumped, function 18065; it calls `wrapping_add`, 14187) and reads an element back
  (`src/Calls.antt`).
- `casts/`: `flip` and `from_bool`, written for the test: casts from `u32` to `i32`, `i32` to
  `usize`, `usize` to `i32` and `i32` to `u32`, each of which FromRattle checks for the top bit, and
  of a `bool` to `u32`, `i32` and `usize` (`src/Flip.antt`).
- `fills/`: `fill4`, written for the test: `a := [x; 4]; *q := a`, the fused pair that the twin
  writes word by word (`src/Fill4.antt`).
- `copies/`: `copy4`, written for the test: a stack `[u32; 4]` filled with `x`, then
  `a := *p; *q := a` into a second one, the fused copy between two pinned arrays that the twin
  copies word by word (`src/Copy4.antt`).

- `sites/`: `fill_site` and `fill_site_refused`, written for the test: a site of `fuseTemps`
  (`[x; 4]` filled into a stack temporary `T` and moved to `*q`), which `translate` takes as it
  stands, and the same with `p := T` before the fill, which it refuses (`src/FillSite.antt`). Only
  with `FUSE=1` does FromRattle give the fused code; without it both are outside T1.
- `blocks/`: functions with blocks (array locals kept as frame words). In `keep_site` FromRattle
  also fuses a site. `keep_site`, written for the test: `fill_site`'s site between two loads
  `a := *q` (`src/KeepSite.antt`). This one only with `FUSE=1`. `swap_lines`, written for the test: a block copied into a block (`b := a`) and
  blocks stored (`*q := b`), without a site (`src/SwapLines.antt`). `get_line`, written for the test:
  `a := *p; return a`, an array result (`src/GetLine.antt`).
- `narrow/`: `u16` and `i16`, dumped from `rattle/milestone_narrow`: the operators in both modes, comparisons, casts, `[i16; 8]`
  and `&[i16]` behind references, fields in one word (`tap`), narrow parameters and results (`narrow_calls`, `narrow_ops`).
  `narrow_frame` (18085) is not in `taken`: `translate` refuses its struct of two narrow fields in the frame.
- `bytes/`: `u8` and `i8`, dumped from `rattle/milestone_bytes`, in the same way: arrays of bytes and a slice behind references (`scale`, `crc8`, `level`),
  byte fields (`step`), casts between all narrow types (`casts`). Nine functions of `core` in it share three names (`names.py`). `byte_frame` (18085) is not in `taken`, as `narrow_frame`.
- `lists/`: arrays given by their elements (`src/ListStep.antt`), dumped from `rattle/milestone_lists`: `list_one` with `[x]`, `list_three` with
  `[x, y, z]`, assigned twice and copied. `list_call` also calls other functions, beside its arrays.
  `put_one` and `put_three`, written for the test: the array as optimized MIR has it, with constants as elements, and stored through a pointer.
- `structs/`: struct locals and struct results (`src/Pairs.antt`). `make_pair` (18070) and `swap2` (18072), dumped:
  a struct of two `u32` and a tuple `(u32, u32)`, built, copied and returned. `tagged`, written for the
  test: fields of three word types, in another order in memory than by number (`repr.orders`).
  `pair_use` (18071), dumped with its callee `wrapping_sub` (14188), and `tagged_use` (2), written for the test: calls with a
  struct result, and structs in `with_storage` memory (`src/PairUse.antt`). The
  folder's type definitions are in `types` (their ids) and `<id>.type`, as the driver dumps them.
- `enums/`: enums as values and matches on them (`src/Options.antt`). `checked_add` (14195), `checked_or` (18063),
  `half_if_even` (18064), `opt_use` (18065), `shape_of` (18067) and `shape_area` (18068), dumped: functions that
  return an `Option<u32>` or an enum of three variants, and their callers. `mode_of` (18061) and `mode_code` (18062),
  dumped: the same for an enum of three variants without fields, which the twin returns as a word. `mixed` (1), written for the test: an enum
  whose variants have fields of other word types at the same place, in another order in memory than by number.
- `extracts/`: fields of struct and enum locals read as values (`src/Extracts.antt`). `copy_lines` (12), `copy_word` (15) and
  `copy_half` (16), dumped as the compiler writes them for this target: `copy_lines` takes two slices and reads their pointers
  and lengths. `parts` (1), written for the test, reads both fields of a variant of an enum.
- `fields/`: words behind references (`src/FieldRefs.antt`). `weigh` (18061) and `bump` (18064) read and write a struct's fields
  through a reference and call `wrapping_add` and `wrapping_mul`; `index` (4) reads a slice. Written for the test:
  `turn_fields` (1), on a struct whose fields lie in memory in another order than by number (`9003.type`), with the address of a
  field, and `swap_ends` (2), which loads and stores `(*q)[i]` and the word 3 words on.
- `wholes/`: whole structs loaded and stored through references (`src/WholeRefs.antt`). `swap` (18066) exchanges two structs. Written for
  the test: `trade` (1), on a struct of four words of three types (`9004.type`), which also copies a single field.
  `give_turned` (2) is not in `taken`: its struct (`9005.type`) lies in memory in another order than by number.
- `framed/`: `with_storage` memory whose address the body uses (`src/FrameRefs.antt`). `swap_refs` (18067) and `word_refs` (18069) pass
  references to structs, fields and numbers in their frames to `swap`, `weigh` and `add_to`. Written for the test: `hold` (1), which
  changes a struct in its frame through the address of a field.
- `behind/`: enums behind references (`src/EnumRefs.antt`). `weigh` (18067) matches on one. Written for the test: `tune` (1), which
  reads and writes fields of two variants of an enum whose fields lie in memory in another order than by number; and `tune_niche` (2,
  not in `taken`), the same for an enum with a `bool`, whose tag Rattle keeps in the `bool`'s byte.
- `specialized/`: MIR that the compiler specialized for a program with a verdict, translated without the tests of what is a
  fault in Rattle (`src/BareKernels.antt`). `sum_lo2_fixed` (2), `bitrev` (6) and `copy_lines` (9), `bitrev_at` (3) and `copy_lines_at` (4), which
  have them inlined. `to_three` (20), written for the test: a panic, which stays, and a `strict` `sub`, whose test goes.
  `minus_half` (21), too: a `strict` `shr` and `neg` of `i32`. `gain` (22), `shifts` (23) and `scale` (24): those of `signed/`, without the tests.
  `narrowed` (25), written for the test: casts between `u32`, `i32`, `u16` and `i16`, each a copy here. The same MIR is `narrowed` (4) in `signed/`, where each has its test.
- `signed/`: written for the test, on `i32`: `gain` (1), a Q15 gain, `(x * g) >> 15`; `shifts` (2), shifts by a variable amount, `strict` and `wrapping`; `scale` (3),
  products by a constant below 0 and of a local with itself.
  The file `specialized` in a folder asks for this mode.
- `split/`: array locals with several assignments (`src/Split.antt`). Written for the test, two pointers to four words and a `bool`: `early_exit` (20), an `exit` between the assignments, so that nothing
  is split; `in_branches` (21), in both branches of a `cond` and read after it; `used_inside` (22), the first value read in a branch;
  `inner_exit` (23), an `exit` that stays inside the list; `two_locals` (24), two such locals; `from_itself` (25), `a := a` between two others.
- `message/`: `run` (3) of the message program (`vspa-model/tests/entry/mir`), specialized (`src/Message.antt`). It has two `with_storage` of a struct with
  structs in it (`5.type`, a pair of the slices `4.type`) that nothing reads or writes.

A function listed in `functions` without a `.mir` file is skipped, and so is one whose `.mir` is `none` (a function
outside Rattle).

A folder's file `taken` lists the ids that `translate` must take (with `FUSE=1`): `run.sh` fails when it
refuses one of them, which would otherwise pass as "outside T1".
- `lines/`: a buffer in a struct that is nothing but an array, a page of 4096 bytes `#[repr(C, align(4096))]` (`8.type`) with lines
  `struct Line { words: [u32; 32] }` (`4.type`), dumped and specialized: `reversed_word` (3), which calls `bitrev`. FromRattle takes
  such a struct for its array (`unwrapArrays`), and so does `translate` (`Cx.lines`).
- `pages/`: `line_calls` (1) and `page_calls` (2), with arrays of lines and a page in stack storage, and `lines[i].words[j]`: `translate` takes both.
- `helpers/`: `rattle/milestone_helpers`, dumped by `tests/translation/regen-mir.sh`: `smooth` (18080) calls functions beside its array local, with a word, a struct and an
  enum as the result (`mix`, `wrapping_add`, `halves`, `side`); `mix` has an array of its own. `translate` takes all of them.
- `chunks/`: `s.first_chunk()` and rows of a slice, dumped and specialized (`tests/translation/mir/chunks`). `row` (3) steps a pointer on by arrays of 4 words. `sum_front` (1) and `sum_split` (2) keep structs in struct locals. Written for the
  test: `steps` (20), with steps by arrays of 1, 4 and 12 words, a constant index and an `i32` one.
- `growing/`: whole enums through references (`src/GrownSteps.antt`), from the milestone crate with enums. `grow` (18081) stores variants of `[] | [u32] | [u32, u32]`;
  `swap_options` (18093) exchanges two `Option<u32>` and so loads them whole, which the folder's file `loose` allows. The load also reads the `u32` of a `None`, which may never
  have been written. Without the file, `translate` refuses `swap_options` and still takes `grow`.
- `line_copy/`: `line_copy` (1), written for the test: an array of seven lines, each a struct of 32 words at a multiple of 128 bytes, filled and copied to a second one.
- `buffers/`: arrays of narrow integers of a function's own (`src/SmallArrays.antt`), dumped from `rattle/milestone_buffers`: `fir` (18077) with its delay line in an `[i16; 8]`,
  and `header` (18079) with a packet's header in a `[u8; 7]` and its CRC-8. The folder's file `small_arrays` lets `translate` take them; without it both are refused.
- `inner/`: structs inside structs, behind references (`src/InnerStructs.antt`) and in `with_storage` memory (`src/TreeSlots.antt`). `turn` (18089, from `rattle/milestone_structs`, with its callee `bump`) loads and stores whole inner structs, and words and addresses in them.
  Written for the test: `parts` (1), three structs deep (`9008.type`), with an inner struct at the start of the outer one, one that has structs itself, and the outer struct whole.
  `inner_structs` (18090, dumped) keeps such structs in two `with_storage`s, one of them in the frame because its address is used. `kept` (2), written for the test: such a struct with a pointer and a `bool`,
  whose fields lie in memory in another order than by number.
- `enum_slots/`: enums in `with_storage` memory whose address is used (`Translate.frame_words`), from the milestone crate with enums: `swap_opts` (18094) hands two
  `Option<u32>` to `swap_options` by reference and matches on them after the call; `grow_shape` (18083) does so with `[] | [u32] | [u32, u32]`. `mode_number` (18078) asks for the variant of
  an enum without fields behind a reference, whose tag is one byte. The folder has `loose` for `swap_options` alone.
- `flags/`: `bool`s in memory (`Translate.is_elem`, `place_word`), written for the test: `flags` (1) loads and stores the two `bool` fields of a `{ bool, u32, bool }` behind a
  reference, `swap_bools` (2) exchanges two `bool`s behind references. A byte that is neither 0 nor 1 is a fault in Rattle, so the twin need not say what it does with one.
- `tag_fields/`: a struct with a field that is an enum without fields, one byte in memory (`Translate.mixed_places`): `advance` (18077, from the crate of `enum_refs`) reads and writes the state in a
  `{ Mode, bool, u32 }` behind a reference; `take_mode` (3), written for the test, does so in a `{ u32, bool, Mode }`, where the enum is not at the start. (14202 is a callee.)
- `line_product/`: `product` (1) of `rattle/line_message`, dumped and specialized: the safe `apply2` over a kernel for lines is one call of `own_cmul_conj` here
  (`src/LineProduct.antt`). As the front end wrote it, with `apply2`, `as_ptr` and `as_mut_ptr`, `translate` refuses it.
- `line_main/`: `main` (1) of the same program, with `product` inlined: three arrays of lines in stack storage, each at a multiple of 128 bytes, and the call.
- `line_fir/`, `line_dot/`: `filter` (1) of `rattle/fir_message` and `correlate` (1) over three slices, as an earlier `rattle/dot_message` had it, dumped and specialized: `own_fir16`, whose taps are one line for
  any count, and `own_dot_conj`, which writes one line.
- `symbol/`: `rattle/symbol_message`, dumped as a program and specialized. `equalize` (5) calls `own_cmul_conj` twice and keeps two words of a slice in storage of its own.
  `main` (1) waits for the platform: `translate` doesn't take it, and its twin is that of src/LinesTwin.antt. tests/lines/run.sh compares the program with the proof's.
- `fir/`: `rattle/fir_message`, dumped as a program and specialized. `filter` (5) calls `own_fir16` once. `main` (1) waits for the platform, as in `symbol/`; its twin is that of src/LinesTwin.antt, and
  tests/lines/run.sh compares the program with the proof's.
- `dot/`, `corr/`, `taps/`: the same for `rattle/dot_message`, `rattle/corr_message` and `rattle/taps_message`. `own_fir_any` in `taps/` takes one number more than the count.
- `detect/`, `ofdm/`, `spectrum/`: the same for programs whose function calls several kernels, `rattle/detect_message` (`own_fir16`, then `own_corr32`) and `rattle/ofdm_message` (`own_fft64`, then `own_cmul_conj_sf`)
  and `rattle/spectrum_message` (the three passes of `fft128`).
- `state_parts/`: a state in variables of its own, handed on by reference (`Translate.tag_put`, `frame_words`), dumped from a small crate. `machine_parts` (18080) keeps the state, an enum
  without fields, and a `bool` in `with_storage` memory whose addresses it hands to `advance_parts` (18078), which stores `*mode = Mode::Run` and `*on = false`. `machine_data` (18084) has a struct of
  numbers beside the enum. `mode_number` (18079) matches on the state behind a reference. `machine_values` (18086) loads its state as a whole
  (`Translate.byte_load`) for `next` (18085), which takes it as a value. The enum and the `bool` have one byte each, which takes a frame word, so the folder has `small_arrays`.
- `field_loads/`: an enum without fields loaded out of a struct's field as a whole (`Translate.byte_load`), dumped from a small crate: `step` (18078) has `let m = p.mode` for a
  `{ u32, bool, Mode }` behind a reference, gives `m` to `next` (18077), stores what comes back, and matches on `m` at the end. (14202 is a callee.)
- `state_struct/`: a state machine that keeps its state in a struct of its own, `{ u32, bool, Mode }`, with an enum without fields in it. The crate is `main.rt`. `translate` takes `step` and `turn`,
  which have such a struct behind a reference, and `settle` (18079), which builds, copies and reads it as a value. The file `refused` says what it doesn't take yet, and why: `reset` (18080) stores the struct whole
  behind a reference, and `run_machine` (18082) keeps it and hands on its address. `run_flags` (18084) has a struct of bytes only and stays refused.
- `statics/`: constant tables (`<id>.static`, listed in `statics`): words, 16-bit integers, a single word, a repeated word, lines, and a table behind a reference. The crate is `main.rt`. The driver's addresses
  are constants of the code, and the test compares the words of each table too.
- `enum_params/`: an enum without fields as an argument (`Translate.params_ok`, `words_of`), dumped from a small crate: `next` (18077) takes the state and a number and returns the state,
  `weight` (18078) has the enum behind a struct of two numbers, and `run_values` (18079) calls both. The twin passes the variant's number, one word.
- `many_params/`: eight parameters, so two on the stack, and the result of a foreign function, dumped and specialized. The crate is `main.rt`, with `c_kernels` beside it. `weighted_sums` (2) calls
  `pf_sum_lo2_sx` in a loop and computes with its result; `both_sums` (1) calls `weighted_sums` twice, with eight arguments.
