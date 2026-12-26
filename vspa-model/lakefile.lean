-- SPDX-License-Identifier: Apache-2.0
-- vspa-model: a formal model of the NXP VSPA2 (LA9310, 16 AU, single-precision class).
-- Origin: NXP's VSPA-16SP instruction set manual (ISA v2.0) and observation of the 14.00 toolchain and
-- its simulator (README.md).
import Lake
open Lake DSL

package «vspa-model» where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib VspaModel

/-- `vspa-eval`: evaluates JSONL operation vectors with the Lean semantics. -/
lean_exe «vspa-eval» where
  root := `VspaModel.Arith.Eval

/-- `vspa-check`: static timing/hazard checker for hand-written `.sx` kernels. -/
lean_exe «vspa-check» where
  root := `VspaModel.Timing.Main

/-- `vspa-run`: executes `.sx` routines on the Lean machine semantics (docs/MACHINE.md). -/
lean_exe «vspa-run» where
  root := `VspaModel.Machine.Main

/-- `vspa-full`: executes whole programs, scalar code and its kernels (Machine/Full.lean, tests/full). -/
lean_exe «vspa-full» where
  root := `VspaModel.Machine.FullMain

/-- `vspa-as`: our VSPA2 assembler (T1), from the target description in `VspaModel/Target/`. -/
lean_exe «vspa-as» where
  root := `VspaModel.Encode.Main

/-- `vspa-isel-test`: writes the ISS differential test of the backend's instruction selection
(docs/BACKEND.md, tests/backend). -/
lean_exe «vspa-isel-test» where
  root := `VspaModel.Backend.Test

/-- `vspa-nco`: the machine's NCO samples for the ISS check (oracle/probe_nco.py). -/
lean_exe «vspa-nco» where
  root := `VspaModel.Machine.NcoCheck

/-- `vspa-pack`: bundle legality and the packetizer (toolchain layer T2, docs/PACK.md). -/
lean_exe «vspa-pack» where
  root := `VspaModel.Pack.Main
