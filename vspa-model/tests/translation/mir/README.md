# Rattle MIR fixtures

The MIR that `vspa-isel-test` takes when `RATTLE_MIR` is not set (`rattleFixtures`,
`VspaModel/Backend/Test.lean`). `../regen-mir.sh` writes the folders with stage 0
(`FRONT_END_ONLY=1 TARGET=vspa2`) and `rattle/bootstrap/vspa/vspa-mir.sh`:

- `kernels/`: `rattle/milestone_kernels`, which has no foreign calls.
- `crc/`: `rattle/crc_message`, a checksum over a message, no foreign calls. Only `tests/crc_message` takes it.
- `enums/`, `structs/`, `enum_refs/`, `arrays/`, `narrow/`, `bytes/`, `buffers/`, `lists/`, `helpers/`: `rattle/milestone_enums`, `milestone_structs`,
  `milestone_enum_refs`, `milestone_arrays`, `milestone_narrow`, `milestone_bytes`, `milestone_buffers`, `milestone_lists` and `milestone_helpers`, no foreign calls. Test cases only; no proof literal is from them.
- `lines/`: `rattle/milestone_lines`, which calls the copy kernel. It has no verdict, so its foreign call
  is checked against nothing (`axioms-unchecked`). A test case only. `make arrays` never compares it with AnTT's
  `translate`, which does not take the copy of an array of aligned structs.

- `chunks/`: specialized MIR of `../chunks/src/main.rt`, which takes parts of a slice as arrays (`first_chunk`, `split_first_chunk`, `as_chunks`), from
  `rattle/bootstrap/vspa/specialized-mir.sh`. Not in the default run: the source has no proof, so a caller has to say `--contracts-proved="app=.."`, and no case breaks
  what the code assumes. The other scripts don't check this folder.

All also hold a few functions of Rattle's core library that the programs call
(`wrapping_add`, `wrapping_mul`, a slice's `drop`). They come from `rattle/library/core`, which is
part of Rattle and under the Apache License 2.0 (`rattle/LICENSE`); the MIR here is the front end's
output for them, unchanged.

`kernels/` holds the function of every proof literal (`Mir.literals`,
`Backend/TranslationLiterals.lean`): the default run compares all of them and fails if one is
missing. `RATTLE_MIR=DIR[:DIR...]` takes other folders, `RATTLE_MIR=none` takes none.

`PROVENANCE` has the hashes of the sources and the build id of `antt`.
`../regen-mir.sh --sources` compares those hashes with the tree in seconds, without `antt`;
`../regen-mir.sh` runs the front end again and compares the MIR itself; `--update` replaces the
folders.
