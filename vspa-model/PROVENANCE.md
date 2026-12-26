# Where parts of this folder come from

Everything here is under Apache-2.0 (the file `LICENSE` at the top), except the files below. Their headers say so too.

| File | Origin | Licence |
|---|---|---|
| `tests/machine/vspa/bitrev.sx` | adapted from `_veccpy32` in `vspa-sdk/src/vcpu.sx` of NXP's [la931x_vspa_common](https://github.com/nxp-qoriq/la931x_vspa_common), Copyright NXP Semiconductors, BSD-3-Clause OR GPL-2.0. Taken under BSD-3-Clause | [BSD-3-Clause](LICENSES/BSD-3-Clause.txt) |
| `tests/machine/vspa/timedomain.sx`, `tests/machine/vspa/copybits.sx`, `tests/full/vspa/panic.sx`, `runtime/*.sx` | written by the author of this repository, some of them for an earlier project | [BSD-3-Clause](LICENSES/BSD-3-Clause.txt) |

`VspaModel/Proofs/Programs/Bitrev.lean` holds the decoded instructions of `bitrev.sx`, so the first line is about it as well.

- **Encoding tables** (`VspaModel/Target/Data.lean`, `encoding/vspa2_insns.json`, `fastsim/more_insns.json`): learned from the output of NXP's assembler `vspa2-as` (toolchain 14.00 beta, which NXP distributes). Its source was not used. See [docs/ENCODING.md](docs/ENCODING.md).
- **Semantics and timing rules**: written after NXP's VSPA-16SP instruction set manual, public in [vspa-agent-skills](https://github.com/nxp-agentic-ai/vspa-agent-skills) under NXP's own licence, which is not an open-source licence, and corrected by test programs on
  NXP's simulator ccssim2 and in part on an LA9310 board.
- **FECU registers** (`VspaModel/Fecu`): names and places as in the public header `vspa-lib/fecu/include/ipreg_fecu.h` of la931x_vspa_common, BSD-3-Clause OR GPL-2.0. The header itself is not included.
- No file of the manual, the toolchain or the simulator is included.
