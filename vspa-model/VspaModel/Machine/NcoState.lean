/-
The NCO's state (docs/MACHINE.md §NCO). The ISA describes the generator in 03g §4.20; the
timing and the state below are 🧪 ISS-measured (oracle/probe_nco.py, 2026-12-21).

The output words are not modelled. An `nco` gives `NcoSample` = (mode, k, f, sample index), and
the ISS words are a function of these four alone. The probe checks this: the same four, reached
through different histories (earlier `nco`s, other start phases, swaps, mode and frequency
switches, k rewrites), give bit-identical words. Everything else that matters is state here:
the pending updates with their latencies. (The ISS differs from silicon at the immediate `nco_k`
forms: it puts f back to the f of the last `set.nco`. The model follows silicon, ✅ one board
2026-12-21, probe_nco.py check 8; MACHINE.md §NCO, "ISS bug".)
-/
namespace Vspa.Machine

inductive NcoMode where
  | normal | radix2 | singles
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Samples per `nco` (the step of the accumulator). -/
def NcoMode.v : NcoMode → Nat
  | .normal => 16 | .radix2 => 8 | .singles => 1

/-- One `nco` result, abstractly: the generator's mode, multiplier, frequency and the index of
its first sample. -/
structure NcoSample where
  mode : NcoMode
  k    : Nat
  f    : BitVec 32
  idx  : BitVec 32
  deriving Repr, BEq, Inhabited

/-- An update that reaches the generator some bundles after its instruction. -/
inductive NcoUpd where
  /-- `set.nco mode, k, f`: all of it, `f` latched as `fSet`, accumulator cleared. -/
  | setAll (mode : NcoMode) (k : Nat) (f : BitVec 32)
  /-- `mv nco_k, gX`: k (16 bits), accumulator cleared. -/
  | setK (k : Nat)
  /-- `mv nco_k, n` (`add` false) / `add nco_k, n` (`add` true): k, accumulator cleared; f is
  kept, as with the register form (✅ silicon, one board; the ISS restores the f of `set.nco`). -/
  | immK (v : Int) (add : Bool)
  /-- `mv nco_freq, gX`. -/
  | setF (f : BitVec 32)
  /-- `mv nco_phase, gX`: the accumulator. -/
  | setPhase (p : BitVec 32)
  deriving Repr, BEq, Inhabited

structure Nco where
  mode : NcoMode := .normal
  k    : Nat := 0
  f    : BitVec 32 := 0
  /-- Index of the next sample. -/
  acc  : BitVec 32 := 0
  /-- Updates in flight: bundles left, update; in issue order. -/
  pend : List (Nat × NcoUpd) := []
  /-- SAU results of `nco`s: age, sample; newest first. A consumer sees the newest one that
  is at least 2 bundles old. -/
  sau  : List (Nat × NcoSample) := []
  /-- What each `wr.fn` wrote, in order (the words are not modelled; this is what the ISS
  check compares). -/
  out  : Array (Option NcoSample) := #[]
  /-- What each `rd S1` under `S1nco` loaded, in order: the first 8 samples of the line
  `ncoVal` of this sample, each twice (🧪 ISS, oracle/probe_nco.py check 5). -/
  rd   : Array NcoSample := #[]
  deriving Repr, Inhabited

def NcoUpd.apply (n : Nco) : NcoUpd → Nco
  | .setAll m k f => { n with mode := m, k := k % 2 ^ 16, f := f, acc := 0 }
  | .setK k => { n with k := k % 2 ^ 16, acc := 0 }
  | .immK v add =>
    { n with k := ((if add then (n.k : Int) + v else v) % 2 ^ 16).toNat, acc := 0 }
  | .setF f => { n with f := f }
  | .setPhase p => { n with acc := p }

/-- Updates that are due land, in issue order. -/
def Nco.land (n : Nco) : Nco :=
  let (due, still) := n.pend.partition (·.1 == 0)
  due.foldl (fun n (_, u) => u.apply n) { n with pend := still }

def Nco.age (n : Nco) : Nco :=
  { n with pend := n.pend.map (fun (d, u) => (d - 1, u)),
           sau := (n.sau.map fun (a, x) => (a + 1, x)).take 4 }

/-- The newest SAU result that a consumer of this bundle sees. -/
def Nco.visible (n : Nco) : Option NcoSample :=
  (n.sau.find? (2 ≤ ·.1)).map (·.2)

end Vspa.Machine
