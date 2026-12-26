# How a program starts on the core

One page for whoever builds an image that runs without a C caller: how the program gets onto the core, how it starts, how it
sleeps and wakes, and what each step rests on. The proofs are in [PROOFS.md](PROOFS.md), the code for C callers in [BACKEND.md](BACKEND.md).

Where a fact was seen: **board** = measured on one LA9310, **ISS** = on NXP's simulator, **manual** = read there, by
section of the VSPA instruction set manual. A fact with only "manual" or "ISS" has not been seen on the chip.

## The steps

1. **Halt and load.** The host stops the core and writes the program to PRAM and its data to DMEM.
2. **Reset the core** with `vcpu_reset`. This does not clear `VCPU_GO_ADDR`, see below.
3. **Go.** The host sets `host_go`. The core starts at `VCPU_GO_ADDR`, which has to be 0, the start of the image.
4. **The stub** at that address clears `host_go`, sets the modes and `sp`, and calls the program.
5. **The program** takes the message (`receive`), works, and answers (`complete`).
6. **`done`.** The core sleeps. The next `host_go` starts again at step 4, at the same address.

## The facts

| Fact | Seen | What follows |
|---|---|---|
| `vcpu_reset` leaves `VCPU_GO_ADDR` as the last program set it. Its value after a full reset is 0. | board; the value: manual §14.2.55 | An image that never writes the register keeps it at 0. Another image may have moved it, and then ours does not start at its stub. Known to help: a full reset, or a write of 0 through the debug port. The M4 can write the 0 too (next line). |
| The M4 can write `VCPU_GO_ADDR` and `VCPU_GO_STACK` as an ordinary bus host, with the core halted or running. | board (three passes, read back by the M4 and by the debug port); manual §14.2.55 says that only the VCPU can. ISS: the host can write `VCPU_GO_ADDR` too, and the next go starts there, but the host always reads it back as 0 | A loader on the M4 can set `VCPU_GO_ADDR` to 0 itself. On the chip a go then starts at the address that the M4 wrote: 201 of 201, one start for each go. **Not measured**: whether the PCIe host can write it too. |
| After `done` a go starts at `VCPU_GO_ADDR`, not behind the `done`. | board | The stub runs at every wake-up. |
| Without `VCPU_GO_STACK`, `sp` is not reset at a wake-up: it creeps from one to the next. | board, ISS | The stub sets `sp`. A test program without that overwrote its own data after about 122,800 wake-ups; with it, 268,376 ran without an error, in each of three passes. |
| With `VCPU_GO_STACK` written, `sp` had that value at the wake-up on the chip, and the value of the last run on the ISS. | board (the last wake-up of three passes), ISS | **The chip and the ISS differ.** With the stub it does not matter. |
| A go event that is not cleared causes another go right after `done`. The VCPU clears `host_go` by writing a 1 to it. | manual §3.5 | The stub clears it, once per wake-up. |
| Control register 22 is 1 after a reset; the code of the compiler and of this backend needs 0. Register 4 is 0 after a reset and has to stay so. | manual §4.5 | The stub sets both. |
| Control register 15 holds the two FFT switches ([MACHINE.md](MACHINE.md), "Butterflies"). They are off after `vcpu_reset` with a new image, and stay as a program last set them, over `done` and the next `host_go` too. With one on, plain AU code gives other results. | board (one, three equal runs), ISS | **The stub does not clear them.** So they have to be off when it starts (`Awake.fft`). A reset gives that, and so does every run that the theorem covers. It fails when another program ran on the core before, left a switch on, and the core was not reset since. |
| `done` stops the core at once. A load needs three bundles before it, a store one. | manual §4.8.3; ISS: nothing behind it runs, the store arrives | The stub's `done` follows the return of the program, with its two empty delay bundles. |
| Sleep keeps the newest AU result, the S modes, the precisions and control register 4. | board (102 cases, three equal runs), ISS | What the kernels ask of the AU still holds at the next wake-up. |
| The M4 sees the VSPA's data memory at 0x20400000. The same memory shows again at 0x20404000. | board | The message block and the pool have to lie below 0x4000 bytes. |
| The M4 writes the data and the request and then wakes the sleeping VSPA: the VSPA found the new data. | board: 0 wrong of 10,000 for each size (32, 512, 2048 words), in three passes; one start for each `host_go`, none lost or merged | Evidence for point 2 of "Assumed of the M4", not a proof. A single word written too late was seen in 1000 of 1000 cases. |
| The VSPA writes the data and then `answer`: the M4 found the new data. | board: 0 wrong of 10,000 for each size, in three passes | Evidence only. A line 64 bundles late was seen in 42 to 99 % of the cases, one 32 or fewer bundles late never. So a delay below about 32 to 64 cycles would have gone unseen. |


## The order at a wake-up

`host_go` has to be cleared **before** the request is read. If a new request comes in between, its go is still set at the `done`, and the core
starts again. The other way round, the go of a request that came after the read would be cleared, and the request would wait for the next one.

A go without a new request does no harm if the program compares `request` with `answer` first.

## The stub

`wakeOps` in `VspaModel/Pack/Wake.lean`. In the theorem its ops are numbered behind the program's; in PRAM the linker puts it at address 0.

    mv g0, _rattle_stack        -- the start of the stack, in half-words
    mv sp, g0
    nop
    jsr <program>
    nop
    nop
    done

Before these go the two mode registers and the write that clears `host_go`. The scalar machine has neither, so they are not in the theorem.
`wakeText` prints the whole stub; `tests/translation/WakeText.lean` writes it to a file. It takes the place of NXP's startup code: such an image is
linked without that (`-nostartup-files`).

**Proved**, for a packed program with homes whose entry takes no arguments:

- `Prg.wake_total`: from the stub, control comes to the `done`, with `sp` at the start of the stack and the return stack as before. The
  run returned as the MIR says, or it panicked, and memory outside the free stack is as `packed_total` says. **Nothing is asked of `sp`, of
  the registers or of the flags.**
- `Prg.wake_again`: what it asks of the state holds again at the next wake-up, so the core can sleep and wake any number of times.
- `Prg.wake_full` (`Pack/FullWake.lean`): the same on the whole-program machine, bundle by bundle, for a program that gets a message. Here the stub runs from address 0 to
  its `done`, the two mode registers and the `host_go` write included, and so do the kernels, `rattle_complete` and `rattle_panic`. The two registers may have any value
  before. That `host_go` is cleared is not in the machine: it only logs the write. It says what memory is before every bundle, not only at the `done` (`Moment`): outside the
  stack and the guarded region nothing is written but the reply of `rattle_panic`, not even for a moment. That holds inside the
  kernels too (PROOFS.md, "Inside a kernel").

**What stays a premise**, because the stub cannot set it or the model does not have it:

1. At the wake-up nothing is in flight, and the return stack is as at the `done`, or empty. It is empty after a reset. `tests/wake/sleep_calls.py` makes 16 nested calls, as many as the stack has entries, at each of 40 wake-ups:
   right on the ISS, which stops at a 17th; not run on the chip.
2. The two mode registers and the `host_go` write do what the manual says, and touch no register or memory that the model has. (`wake_full` runs them, and needs only that clearing `host_go` works.)
3. For the kernels: no hardware loop runs, the S1 and S2 modes have no sign modifier, and the arithmetic pipeline is empty or its newest record is a
   real result (`AuReady`, `Fresh`). The model's reset state is like this. A run of the program ends like this (`packed_machine`). That sleep and wake-up keep it was seen on the ISS (`tests/wake/sleep.py`) and on the chip (one board, 102 cases, three equal runs).
4. `rattle_panic` keeps what `PanicC` says. The one for a program with a message (`Pack/PanicReply.lean`: status 3, then `answer`) is proved to.
5. No other go source is enabled: no DMA, external or IPPU go.
6. The linker puts the stub at PRAM address 0, and `_rattle_stack` and `_rattle_stack_limit` where the theorem's `base` and `lim` are. `prog … ELF=` checks this in the linked file, and that its code is the text of the theorem (PROOFS.md, "The linked file").

`wake_total` takes the kernels as their proved effects, as `packed_total` does; `wake_full` runs them. In both, points 1 and 3 are what a sleep has to keep: `wake_full`
shows that they hold at the `done` (`Slept.again`), and that they hold after a reset is `reset_awake`.

**On the ISS** (`make -C tests/wake`): an image with this stub and no NXP startup code. 300 requests gave 300 wake-ups and 300 right answers, with `sp` at the
start of the stack each time, although the test program leaves another `sp`. 20 goes without a request changed nothing. A second request with its go at 400 different
times after the first was never lost. Two controls fail as they should: without the two instructions that set `sp` it creeps, and
without clearing `host_go` the core starts again and again. Between the stub and the `done` runs a small C program.

`make -C tests/entry` is the same with a real program: a Rattle `main` that copies lines within its message (BACKEND.md, "The two calls of the entry"), compiled and packed, with the stub,
`rattle_complete` and `rattle_panic` as generated, and no C at all. 300 random messages, good and bad, gave 300 right replies and messages. The test looks at memory after
every step of the simulator: when `answer` came, the reply and the message were whole each time. The control in which `complete` stores `answer` first
fails, as it should. With `rattle_panic` in the place of `main` the status is 3 and the message is untouched.
On the chip (one board, three equal passes) the same two images, with `main` and with `rattle_panic`, gave 300 right replies of 300 each. The M4 wrote the
message's head and `request`, and read the reply; the rest of the message and `host_go` came through the debug port. **Not measured there**: a cold start, and
whether everything is in memory in the first cycle in which `answer` is.

## Assumed of the M4

1. While `request` differs from `answer`, it writes neither the block nor the pool, and no DMA does.
2. Its writes have arrived before it sets `host_go`.
3. It reads the results only after it has seen its `request` in `answer`.
