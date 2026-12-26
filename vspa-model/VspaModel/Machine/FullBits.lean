/-
The machine of a whole program with `n` bits in an address register, also for the vector loads and stores (docs/MACHINE.md, "Bits of an address").

In `Machine/Full.lean` the scalar loads and stores step an address register over `Target.addrBits` bits, those of `Machine/Step.lean` (`ld [aX]+n`, `st [aX]+n`, `st.w`) over all 32.
`stepN n` is the same machine with `n` bits for those. `runN_eq`: where every one of these steps fits, the run is the same.
-/
import VspaModel.Machine.Full
import VspaModel.Machine.AddrBits

namespace Vspa.Machine.Full

/-- `step` with `Machine.stepN`. -/
def stepN (n : Nat) (P : Prog) (s : St) : M St := do
  let some sg := P.segs[s.seg]? | throw s!"no segment {s.seg}"
  let xs := sg.ext[s.m.pc]?.getD []
  let ins := sg.p.code[s.m.pc]?.getD []
  if jumpClash s ins xs then
    throw s!"{sg.p.file}:{sg.p.line s.m.pc}: a jump beside another or in its delay slots, or set.creg 15 there"
  if h2lClash s ins then
    throw s!"{sg.p.file}:{sg.p.line s.m.pc}: ld.h2l 3 bundles after a store at an odd address (not modelled)"
  if halfAu ins xs then
    throw s!"{sg.p.file}:{sg.p.line s.m.pc}: sth or ldh.s beside an AU op (the ISS gives a wrong AU result)"
  if modeClash s ins xs then
    throw s!"{sg.p.file}:{sg.p.line s.m.pc}: control register 4 or 22 is not 0, or an op beside the FFT modes of register 15 (not modelled)"
  -- the kernel machine's ops, and the passing of the bundle for everything in flight
  let m ← Machine.stepN n sg.p s.m
  -- the other scalar ops; a direct write beats a result that lands in the same bundle
  let t ← xs.foldlM (exec P s) { ageFlags s with
    m := m, gPrev := s.m.g, odd := (s.odd.map (· + 1)).filter (· < 3) }
  control s t

/-- Every address that the steps of the next bundle write is below `2 ^ n`. -/
def Fit (n : Nat) (P : Prog) (s : St) : Prop := ∀ sg, P.segs[s.seg]? = some sg → Machine.Fit n sg.p s.m

theorem stepN_eq {n : Nat} {P : Prog} {s : St} (h : Fit n P s) : stepN n P s = step P s := by
  unfold stepN step
  cases hs : P.segs[s.seg]? with
  | none => rfl
  | some sg => simp only [Machine.stepN_eq (h sg hs)]

theorem stepN_32 (P : Prog) (s : St) : stepN 32 P s = step P s := stepN_eq fun sg _ => Machine.Fit.all sg.p s.m

/-- `runFuel` with `stepN`. -/
def runFuelN (n : Nat) (P : Prog) : Nat → St → M St
  | 0, _ => throw "fuel exhausted"
  | k + 1, s =>
    if s.halted || s.out.isSome then
      match s.m.fault with
      | none => pure s
      | some why => throw why
    else stepN n P s >>= runFuelN n P k

/-- **Run the routine `entry` of the program with `n` bits in every address register**, until it returns. -/
def runN (n : Nat) (P : Prog) (entry : String) (s : St) (fuel : Nat := 10_000_000) : M St := do
  let some (i, pc) := P.entry entry | throw s!"no routine {entry}"
  runFuelN n P fuel { s with seg := i, m := { s.m with pc := pc } }

/-- A text whose own ops step no address register. The scalar ops beside them (`Seg.ext`) do, over `Target.addrBits` bits. -/
def still (p : MProg) : Bool := p.code.all (·.all fun | .stV .. | .ldV .. | .ldScalar .. | .stW .. => false | _ => true)

theorem Fit.still {n : Nat} {p : MProg} (h : still p = true) (m : Machine.St) : Machine.Fit n p m := by
  intro ins hi i hin r v e
  have := List.all_eq_true.mp (Array.all_eq_true_iff_forall_mem.mp h ins (Array.mem_of_getElem? hi)) i hin
  cases i <;> first | (cases e; done) | (cases this; done)

/-- `still` over lists, for the kernel. -/
def stillB (p : MProg) : Bool := p.code.toList.all (·.all fun | .stV .. | .ldV .. | .ldScalar .. | .stW .. => false | _ => true)

theorem still_of {p : MProg} (h : stillB p = true) : still p = true := by unfold still; rw [← Array.all_toList]; exact h

end Vspa.Machine.Full
