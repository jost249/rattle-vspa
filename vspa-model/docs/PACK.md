# The packer

The packer turns the backend's list of ops into VLIW bundles (`VspaModel/Pack/`). Its choices are not trusted; what it produces is checked.

## Parts

| Part | File | Proved or tested |
|---|---|---|
| Which ops fit one instruction word (`legalBundle`) | `Legal.lean` | compared with NXP's assembler, not proved |
| Greedy packer and `pack_sound` | `Sched.lean` | proved: every op has a place, every dependence edge holds, every bundle is legal |
| Which resources an op reads and writes, with latencies | `Deps.lean` | a table; tied to the backend's machine as below |
| Edges imply that each read sees the same write as before | `Visibility.lean` | proved (`resCons_sees`, `toEdge_sound`) |
| A new order of the ops of a block | `Schedule.lean`, `PackOps.lean` | not trusted |
| The check of an order, and of a packed block | `BlockCheck.lean`, `Reorder.lean` | proved (`reorder_sound`) |
| The whole program | `Prg.packed` and on | proved ([PROOFS.md](PROOFS.md)) |

`lake exe vspa-pack` has the tools for bundles alone.

## The certificate

For each block the packer gives a list: which op comes next, or a `nop`. The ops themselves are not in it. The block keeps its length in ops, so jump targets
do not move. The check, which Lean evaluates, asks:

- An op passes another only if neither writes what the other reads or writes. Memory counts as one resource.
- In both orders no op reads or writes anything still in flight, and at the end of a block everything has landed.
- What a jump reads has landed at the jump, and its delay slots do not write it. The slots of a call stay empty.

## The dependence table against the machine

For every straight-line op, `ScalarSound.lean` proves that executing it is the same as writing its declared outputs, computed from its declared inputs, after the
declared latencies. `Timed.lean` proves that two positions of the ops under which every read sees the same writes end in the same state. That the text the packer
reads and the ops of the proof agree is a check that runs (`DepsCheck.lean`), not a proof. An op that the model does not cover keeps its block as it is.

## Loops and jumps

- A hardware loop's body is a block. The packer sets the loop marks afterwards and writes the size into `set.loop`. A check compares marks, count register and the
  machine's loop table with the ops (`FullCheck.lean`), so none of this is trusted.
- A jump to the next line is replaced by `nop` and the blocks become one (`Fall.lean`, proved).

## Limits

At most one scalar op goes into each slot, the scratch registers are few and fixed, and a check with a panic ends a block.
The theorems are about the model of the machine; that the assembler encodes the text as meant is compared on the linked image ([PROOFS.md](PROOFS.md)).
