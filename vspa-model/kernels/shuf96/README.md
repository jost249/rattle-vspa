# Half-words in another order: `shuf96`, `shuf192`, `shuf192t`, `mix3`, `rows3`

These five kernels undo the interleaver of IEEE 802.11 (20 MHz, 48 carriers) on soft bits in half_fixed. Each output half-word is one input half-word; a minus zero (0x8000) becomes 0x0000, and everything else stays as it is, bit for bit.

| Kernel | What it does in a round | Bundles in a round | Before and behind the loop | Lines read behind the last round |
|---|---|---|---|---|
| `own_shuf96(out, in, n)` | 3 lines, two blocks of 96: the first half of a block goes to its even places, the second to the odd ones | 10 | 42 | 4 |
| `own_shuf192(out, in, n)` | 3 lines, the same for one block of 192 | 7 | 24 | 6 |
| `own_shuf192t(out, in, n)` | 3 lines, `shuf192`, where in the odd places 8 half-words change places with the next 8 | 11 | 64 | 5 |
| `own_mix3(out, a, b, c, n)` | one line of each input, 3 of the output: place `g` in a row of 16 comes from another input for each `g % 3` | 9 | 68 | 2 |
| `own_rows3(out, in, n)` | 3 lines: rows of 16 from the first, the second and the third by turns. `in` starts one round, 3 lines, before the first that counts | 12 | 43 | 5 (and the 3 before) |

One behind the other, `n` symbols at a time:

- **QPSK**: `shuf96` four times; 2 symbols in a round.
- **16-QAM**: the lines of the outer and the inner bits of a symbol stand one behind the other (192 half-words). Then `shuf192` four times and `shuf192t` once: 39 bundles for a symbol.
- **64-QAM**: the three levels in arrays of their own. `shuf96` four times on each, then `mix3` and `rows3`: 183 bundles for 2 symbols.
- **BPSK** has blocks of 48 and no kernel here.

That these chains give the coded bits in their order is a theorem for each of the three ([Interleaver.lean](../Interleaver.lean): `qpsk`, `qam16`, `qam64`), for every number of symbols that the kernels take and every content. The interleaver there is the one of the encoder's model ([FECU.md](../../docs/FECU.md)), and `arrives_eq` has the standard's formula beside it. The layouts of the input are the hypotheses `hx`. Each step is what the clause says of the kernel's output, so the theorems fit a program that calls the kernels in this order.

## How they work

The first half of a block goes to the even places when `S1r2c_im0` spreads 32 half-words over the 64 lanes and leaves the odd ones at zero; `rmad` with one takes it, and `rmac` adds the other half from `S1r2c_re0` in the odd lanes. Where a block ends inside a
line, and in the other three kernels, the ones come from a register with a mask. The kernels make the masks themselves at the start, so there is no table to pass. Sources that do not begin at a line come with `ld.h2l` and `ld.l2h`.

`gen.py` writes the texts and `msched.py` puts the rounds over each other. Neither is trusted: Lean checks the text.

## Proof

The order is one expression in each kernel's file (`idx`, and `buf` for the input). `Pick.ok` compares it with the text's terms for all half-words of a round, by an evaluator that is proved sound ([PickKernel.lean](../../VspaModel/Backend/PickKernel.lean)); `ok_at`, `word` and
`formula_ok` go from there to the contract. `clean_eq` is the statement about 0x8000.

## Checks

    make prove
    make check
    make run VSPA_TOOL=… VSPA_ISS_LIB=…

`run` calls the kernel from C on the simulator and runs the same text on the Lean machine, 20 calls with 1 to 5 rounds: random values, borders and minus zeros, and once every half-word a different number. Changed texts have to fail. `make chain` runs the three chains in one C program on the simulator, 8 calls each with 2 and 4 symbols, against the standard's formula: 13824 of 13824 soft bits. With one shuffle left out the places are wrong.

Nothing here has run on the chip.
