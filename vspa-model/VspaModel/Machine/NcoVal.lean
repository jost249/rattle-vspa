/-
The NCO's output words, abstractly (docs/MACHINE.md §NCO, decision 2026-12-21: model (a)).

`ncoVal mode k f idx` is the line that one `nco` puts into the SAU result. The words are
the generator's hardware approximation of cos/sin, not IEEE `Float.cos`/`Float.sin`, and this
model does not say what they are: `ncoVal` is opaque, so nothing can be proved about its words,
only about where they go. What the model asserts is that they are a function of (mode, k, f, idx)
and of nothing else: no hidden state. That is the claim the ISS check tests
(`oracle/probe_nco.py`, check 2 and 3: the same four values through different histories give
bit-identical words, and every `wr.fn` of the machine's run writes the words of the sample the
machine predicts).

The machine (`Machine/Run.lean`) marks a `wr.fn` line as unknown and records the `NcoSample` it
wrote in `St.nco.out`; the line's words are `ncoVal` of that sample (`NcoSample.words`). Bit-exact
value tables are not modelled, and reverse-engineered values are not part of this repository.
-/
import VspaModel.Machine.NcoState

namespace Vspa.Machine

/-- The words of one `nco` (the SAU result line that a `wr.fn` writes), an opaque
function of the four values. -/
opaque ncoVal (mode : NcoMode) (k : Nat) (f : BitVec 32) (idx : BitVec 32) : Array (BitVec 32)

/-- The line a `wr.fn` writes for the recorded sample. -/
def NcoSample.words (x : NcoSample) : Array (BitVec 32) := ncoVal x.mode x.k x.f x.idx

end Vspa.Machine
