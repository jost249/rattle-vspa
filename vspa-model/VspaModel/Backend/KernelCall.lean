/-
The kernels' side of `foreign_call_ok` (docs/PROOFS.md, "Kernel effects for the backend"): from the
state `foreign_call_pre` leaves (pointers halved in `a0`…, integers in `g0`…), the state after the
`jsr`'s two delay ops and the kernel's effect, as `runK` builds it, meets every hypothesis of
`foreign_call_ok` about it, with the writes and the result of the routine's `Mir.Foreign` meaning.
-/
import VspaModel.Backend.ForeignCall

namespace Vspa.Backend

open Vspa.Proofs

theorem runOps_nop2 (u : St) (hq : u.Quiet) : runOps [.nop, .nop] u = u := by
  show exec (exec u (age u) .nop) (age (exec u (age u) .nop)) .nop = u
  simp only [exec, age_quiet u hq]

/-- The state at the kernel's entry, as `runK` builds it from the state before the `jsr`. -/
def kentry (u : St) : St := runOps [.nop, .nop] { u with trap := false, jump := none }

theorem kentry_eq (u : St) (hq : u.Quiet) : kentry u = { u with trap := false, jump := none } :=
  runOps_nop2 _ hq

/-- What `foreign_call_pre` gives about the state `u` before the `jsr`, minus the arguments. -/
structure CallPre (s u : St) : Prop where
  quiet : u.Quiet
  mem : u.mem = s.mem
  sp : u.sp = s.sp
  keeps : Keeps s u
  g8 : ∀ j : G, 8 ≤ j.val → u.g j = s.g j
  a10 : ∀ x : A, 10 ≤ x.val → x ≠ ta → u.a x = s.a x

/-- The hypotheses of `foreign_call_ok` on the state `v` after the routine. -/
structure CallEff (g : Mir.Foreign) (vals : List Word) (s v : St) : Prop where
  quiet : v.Quiet
  sp : v.sp = s.sp
  rs : v.rs = s.rs
  mem : v.mem = Mir.applyWrites s.mem (g.sem vals s.mem).2
  res : g.result = true → v.g (wr 0) = (g.sem vals s.mem).1
  g8 : ∀ j : G, 8 ≤ j.val → v.g j = s.g j
  a12 : ∀ x : A, 12 ≤ x.val → v.a x = s.a x

theorem a12_ne_ta (x : A) (hx : 12 ≤ x.val) : x ≠ ta := by
  intro h; subst h; revert hx; decide

/-- **`pf_sum_lo2_sx(q)`**: `a0` holds `q` halved. -/
theorem sumLo2_call_eff (s u : St) (hu : CallPre s u) (q : Word) (h0 : u.a 0 = q >>> 1) :
    CallEff Mir.sumLo2 [q] s (sumLo2Eff (kentry u)) := by
  rw [kentry_eq u hu.quiet]
  obtain ⟨hg, hm⟩ := sumLo2_sem_ok { u with trap := false, jump := none } q h0
  refine ⟨hu.quiet, hu.sp, hu.keeps.rs, ?_, fun _ => ?_, fun j hj => ?_, fun x hx => ?_⟩
  · rw [hm]; show Mir.applyWrites u.mem _ = _; rw [hu.mem]
  · show (sumLo2Eff { u with trap := false, jump := none }).g 0 = _
    rw [hg]; show (Mir.sumLo2.sem [q] u.mem).1 = _; rw [hu.mem]
  · have h0 : j.val ≠ 0 := by omega
    have h1 : j.val ∉ sumLo2ClobG := by simp [sumLo2ClobG]; omega
    show (if j.val = 0 then _ else if j.val ∈ sumLo2ClobG then poison else u.g j) = _
    rw [if_neg h0, if_neg h1, hu.g8 j hj]
  · have h0 : x.val ≠ 0 := by omega
    show (if x.val = 0 then poison else u.a x) = _
    rw [if_neg h0, hu.a10 x (by omega) (a12_ne_ta x hx)]

/-- **`pf_copy_sx(y, x, n)`**: `a0`, `a1` hold `y`, `x` halved, `g0` holds `n`. -/
theorem copy_call_eff (s u : St) (hu : CallPre s u) (y x n : Word) (h0 : u.a 0 = y >>> 1)
    (h1 : u.a 1 = x >>> 1) (hn : u.g 0 = n) (hpre : copyPreB [y, x, n]) :
    CallEff Mir.copy [y, x, n] s (copyEff (kentry u)) := by
  rw [kentry_eq u hu.quiet]
  have hm := copy_sem_ok { u with trap := false, jump := none } y x n h0 h1 hn hpre
  refine ⟨hu.quiet, hu.sp, hu.keeps.rs, ?_, fun h => absurd h (by decide), fun j hj => ?_,
    fun z hz => ?_⟩
  · rw [hm]; show Mir.applyWrites u.mem (Mir.copy.sem [y, x, n] u.mem).2 = _; rw [hu.mem]
  · show (if j.val ∈ ([] : List Nat) then poison else u.g j) = _
    rw [if_neg (by simp), hu.g8 j hj]
  · show (if z.val ∈ [0, 1] then poison else u.a z) = _
    rw [if_neg (by simp; omega), hu.a10 z (by omega) (a12_ne_ta z hz)]

/-- `foreign_call_ok` from `CallEff`. -/
theorem foreign_call_eff (g : Mir.Foreign) (vals : List Word) (home : Expr) (hh : home.need ≤ 7)
    (s : St) (hok : SpOk s.sp) (d : Word) (hd : ∀ mm, home.eval s.sp mm = some d) (v : St)
    (hv : CallEff g vals s v) :
    let w := runOps (cPost home g.result) v
    w.mem = (if g.result then storeEffect (Mir.applyWrites s.mem (g.sem vals s.mem).2) .bits32 d
        (g.sem vals s.mem).1 else Mir.applyWrites s.mem (g.sem vals s.mem).2) ∧
      w.Quiet ∧ w.sp = s.sp ∧ w.rs = s.rs ∧ (∀ j : G, 8 ≤ j.val → w.g j = s.g j) ∧
      (∀ x : A, 12 ≤ x.val → w.a x = s.a x) :=
  foreign_call_ok g home hh s hok d hd _ _ v hv.quiet hv.sp hv.rs hv.mem hv.res hv.g8 hv.a12

end Vspa.Backend
