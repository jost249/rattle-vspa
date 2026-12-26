# Locals in registers

Each local of a function has one **home** for the whole function: a register or a word of the stack frame. An allocator that is not trusted chooses
(`Backend/Allocate.lean`), a check in Lean decides whether the choice is right (`Alloc.ok`, `Backend/Home.lean`), and the code generator for checked homes is proved.

## The certificate

| Field | Meaning |
|---|---|
| `regs` | which locals live in each of `g0` to `g11` |
| `adrs` | which locals live in an address register, as half-word addresses (only `a4` to `a9`) |
| `dead` | locals that nobody reads |
| `fused` | comparison results that live in the flags |
| `saves` | frame words that keep the caller's `g8` to `g11` |
| `arrays` | locals whose words belong to stack arrays |
| `hw`, `free` | counted loops run in hardware; counters that then need no code |

Live sets are not part of it: they are computed from the MIR (`Live.lean`), and `live_sound` proves that only the live locals matter.

## What the check demands

- A read local has its value in its home. A written local shares its register with no other live local, except the source of a copy.
- Across a call nothing live is in `g0` to `g7`; arguments and parameters can be moved without overwriting one that is still needed.
- At the start only parameters are live, so no local is read before it is written (`Init.lean` adds the 0 where the MIR needs it).
- `g5`, `g6` and, in functions without calls, `g7` are scratch or the return address; `g8` is no home.
- `a0` to `a3` are no homes: a range that another routine left on would make their steps circular, and the model has no such ranges for scalar ops.

## Counted loops

A loop `while i < n` with a body of one block (no call, branch or panic) and a step of 1, or a power of 2 with a constant bound, runs as a hardware loop.
A count of 0 is tested before. Where the count can exceed 65536 a software loop stands beside it.

## The theorem

`homes_ok` (`HomeStmts.lean`) and `home_run` (`HomeFn.lean`): for every allocation that passes the check, the code with homes does what the MIR does.
Code with homes and code without can call each other. After a panic the entry stub gives C its `sp` and saved registers back.
`HOMES=0` keeps every local in the frame; `make -C tests/translation homes` runs good and broken allocations through the check.
