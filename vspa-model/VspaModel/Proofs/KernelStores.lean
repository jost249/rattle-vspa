/-
Where the six kernels store (docs/PROOFS.md, "Inside a kernel"): each in its output only, at every bundle of its run.

Six of them by the check of `AddrCheck.lean`. `bitrev` has nested loops and bit-reversed addresses, and is done by hand on the slim state.
-/
import VspaModel.Proofs.AddrCheck
import VspaModel.Proofs.Kernel
import VspaModel.Proofs.Programs.Copybits
import VspaModel.Proofs.Bitrev
import VspaModel.Proofs.BitrevArith

namespace Vspa.Proofs
open Vspa.Machine Vspa.Machine.Walk Vspa.Proofs.Programs

/-- Words `n` lines from the pointer `Y` on. -/
def linesAt (Y : Word) (n w : Nat) : Prop := Y.toNat / 2 ≤ w ∧ w < Y.toNat / 2 + 32 * n

/-- What the kernels need of the state at the entry. -/
structure Entered (p : MProg) (code : Array (List Instr)) (le : List (Nat × Nat)) (pc : Nat) (s : St) : Prop where
  code : p.code = code
  loopEnd : p.loopEnd = le
  a_size : s.a.size = 20
  g_size : s.g.size = 12
  halted : s.halted = false
  jump : s.jump = none
  loops : s.loops = []
  sload : s.sload = []
  pc : s.pc = pc

def rA (n : Nat) : Reg := ⟨true, n⟩
def rG (n : Nat) : Reg := ⟨false, n⟩

def bareProg (code : Array (List Instr)) (le : List (Nat × Nat)) : MProg := ⟨"", #[], code, [], le⟩

/-- The check looks at the text and at the ends of the loops only. -/
theorem walk_bare (p : MProg) (q : Plan) (ns : List Node) :
    closed p q ns = closed (bareProg p.code p.loopEnd) q ns ∧ storesOf p ns = storesOf (bareProg p.code p.loopEnd) ns := ⟨rfl, rfl⟩

def nodesOf (code : Array (List Instr)) (le : List (Nat × Nat)) (q : Plan) (pc : Nat) : List Node := explore (bareProg code le) q 1000 [] [start q pc]

/-- What is evaluated for a kernel: the check, and the list of its stores. -/
def okWalk (code : Array (List Instr)) (le : List (Nat × Nat)) (q : Plan) (pc : Nat) (fs : List (Option Store)) : Bool :=
  let ns := nodesOf code le q pc
  ns.contains (start q pc) && closed (bareProg code le) q ns && storesOf (bareProg code le) ns == fs

theorem stores_ok {p : MProg} {code : Array (List Instr)} {le : List (Nat × Nat)} {q : Plan} {pc : Nat} {s : St} {fs : List (Option Store)}
    (h : Entered p code le pc s) (hk : okWalk code le q pc fs = true) {R : Nat → Prop} (h0 : 0 < q.m s) (hR : ListIn (slim s) (q.m s) fs R) : StoresIn p R s := by
  unfold okWalk at hk
  rw [Bool.and_eq_true, Bool.and_eq_true] at hk
  obtain ⟨⟨h2, h3⟩, h4⟩ := hk
  refine stores_of_walk p q (nodesOf code le q pc) s R h.a_size h.g_size h.halted h.jump h.loops h.sload (by rw [h.pc]; exact h2) ?_ h0 ?_
  · rw [(walk_bare p q _).1, h.code, h.loopEnd]; exact h3
  · rw [(walk_bare p q _).2, h.code, h.loopEnd, eq_of_beq h4]; exact hR

/-- The address of line `d` from `Y` on. -/
theorem line_val (s : St) (m d : Nat) (r : Reg) (a b c : Int) (k : Nat) (hk : a + b * m + c * d = 64 * k) (hr : (s.reg r).toNat + 64 * k < 2 ^ 32) :
    ((⟨some r, a, b, c⟩ : Lin).val (slim s) m d).toNat = (s.reg r).toNat + 64 * k := by
  unfold Lin.val
  dsimp only
  rw [hk, show ((64 : Int) * k) = ((64 * k : Nat) : Int) by omega, BitVec.ofInt_natCast, BitVec.toNat_add, BitVec.toNat_ofNat, slim_reg]
  omega

/-- One line of an output of `n` lines. -/
theorem line_in (s : St) (m d n : Nat) (r : Reg) (a b c : Int) (k : Nat) (hk : a + b * m + c * d = 64 * k) (hn : k < n) (hal : (s.reg r).toNat % 64 = 0)
    (hr : (s.reg r).toNat + 64 * n < 2 ^ 32) (w : Nat) (h1 : ((⟨some r, a, b, c⟩ : Lin).val (slim s) m d).toNat / 64 * 32 ≤ w)
    (h2 : w < ((⟨some r, a, b, c⟩ : Lin).val (slim s) m d).toNat / 64 * 32 + 32) : linesAt (s.reg r) n w := by
  rw [line_val s m d r a b c k hk (by omega)] at h1 h2
  unfold linesAt
  omega

/-! ## The kernels of timedomain.sx -/

/-- One output, a line a round. -/
def linePlan : Plan := ⟨some (rG 0), [rA 0, rG 0], timedomainLoopEnd.map fun (x : Nat × Nat) => (x.1, rA 0, (64 : Int)), [], false⟩
def lineStores : List (Option Store) := [some (⟨some (rA 0), 0, 0, 64⟩, some .m, true, false), some (⟨some (rA 0), 0, 0, 64⟩, some .m, false, false)]

theorem lines_ok {p : MProg} {pc : Nat} {s : St} (h : Entered p timedomainCode timedomainLoopEnd pc s) (hk : okWalk timedomainCode timedomainLoopEnd linePlan pc lineStores = true)
    (h0 : 0 < (s.reg (rG 0)).toNat) (hal : (s.reg (rA 0)).toNat % 64 = 0) (hr : (s.reg (rA 0)).toNat + 64 * (s.reg (rG 0)).toNat < 2 ^ 32) :
    StoresIn p (linesAt (s.reg (rA 0)) (s.reg (rG 0)).toNat) s := by
  refine stores_ok h hk h0 ?_
  intro f hf
  simp only [lineStores, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;>
    exact ⟨_, _, _, _, rfl, fun d hd w ⟨h1, h2⟩ => line_in s _ d _ (rA 0) 0 0 64 d (by omega) hd.1 hal hr w h1 h2⟩

theorem copy_walk : okWalk timedomainCode timedomainLoopEnd linePlan 55 lineStores = true := by decide +kernel
theorem add_walk : okWalk timedomainCode timedomainLoopEnd linePlan 27 lineStores = true := by decide +kernel
theorem mul_walk : okWalk timedomainCode timedomainLoopEnd linePlan 0 lineStores = true := by decide +kernel
/-- `pf_sum_lo2_sx`, the last routine of the text, stores nothing. -/
theorem sumLo2_walk : (timedomainCode.toList.drop 79).all (·.all noStore) = true := by decide +kernel

theorem none_ok {p : MProg} {s : St} (h : Entered p timedomainCode timedomainLoopEnd 79 s) : StoresIn p (fun _ => False) s :=
  stores_none p s h.jump h.loops (by rw [h.pc, h.code]; exact sumLo2_walk)

/-! ## copybits -/

def copybitsPlan : Plan := ⟨some (rG 0), [rA 0, rA 2, rG 0], [(5, rA 0, 64), (5, rA 2, 64)], [], false⟩
def copybitsStores : List (Option Store) :=
  [some (⟨some (rA 0), -64, 64, 0⟩, none, false, false), some (⟨some (rA 0), -64, 0, 64⟩, some .m, true, false), some (⟨some (rA 0), 0, 0, 64⟩, some .m, false, false)]
theorem copybits_walk : okWalk copybitsCode copybitsLoopEnd copybitsPlan 0 copybitsStores = true := by decide +kernel

theorem copybits_ok {p : MProg} {s : St} (h : Entered p copybitsCode copybitsLoopEnd 0 s)
    (h0 : 0 < (s.reg (rG 0)).toNat) (hal : (s.reg (rA 0)).toNat % 64 = 0) (hr : (s.reg (rA 0)).toNat + 64 * (s.reg (rG 0)).toNat < 2 ^ 32) :
    StoresIn p (linesAt (s.reg (rA 0)) (s.reg (rG 0)).toNat) s := by
  refine stores_ok h copybits_walk h0 ?_
  have e : copybitsPlan.m s = (s.reg (rG 0)).toNat := rfl
  rw [e]
  generalize (s.reg (rG 0)).toNat = m at h0 hr
  intro f hf
  simp only [copybitsStores, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · refine ⟨_, _, _, _, rfl, fun d hd w ⟨h1, h2⟩ => line_in s m d _ (rA 0) (-64) 64 0 (m - 1) (by omega) (by omega) hal hr w h1 h2⟩
  · refine ⟨_, _, _, _, rfl, fun d hd w ⟨h1, h2⟩ => line_in s m d _ (rA 0) (-64) 0 64 (d - 1) ?_ ?_ hal hr w h1 h2⟩
    · have := hd.2 rfl; omega
    · have : d < m := hd.1; omega
  · exact ⟨_, _, _, _, rfl, fun d hd w ⟨h1, h2⟩ => line_in s m d _ (rA 0) 0 0 64 d (by omega) hd.1 hal hr w h1 h2⟩

end Vspa.Proofs
