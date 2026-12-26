/-
The packer's text constraints against the machine footprint (toolchain layer T2, docs/PACK.md).

`Measure` builds its constraints from the text model (`Deps.effOf`) over a block and its window:
for every resource `R`, `resCons (wsE occs R) (rsE occs R)` over the occurrences `occs` of the
block's ops and the window's ops. The proofs of §7 take the constraints from the machine footprint
(`wsOf`, `rsOf` of Pack/ScalarSim.lean). `sameView_of_measure` closes that gap: if

* the text model covers each op's machine footprint (`Covers`, which `DepsCheck.depsCheck`
  checks for every op the backend emits),
* every op of the block with a footprint has its occurrence `e j` in `occs`, at position `k0 + j`
  and with `ord` in the order of `j` (how `Measure` builds them), and
* the per-resource guard (`ord`s of the writers distinct) and the certificate (the new positions
  meet every constraint) hold, as `Measure` checks them,

then the new positions have the same view as the original, and `packed_eq` applies. Further
occurrences (the window, writes the text names but the machine does not make, exact read
distances) only add constraints.
-/
import VspaModel.Pack.ScalarSim
import VspaModel.Pack.DepsCheck
import VspaModel.Pack.Measure

namespace Vspa.Pack.MeasureSound

open Vspa.Backend Vspa.Pack Vspa.Pack.Timed Vspa.Pack.ScalarSound Vspa.Pack.ScalarSim
  Vspa.Pack.DepsCheck

/-- The text model `e` covers the machine footprint of `op`: every machine read is a text read,
and every machine write is the text's (first) write of that resource, with the same latency. -/
def Covers (op : Op) (e : Eff) : Prop :=
  (∀ r ∈ rds op, ∃ x, e.reads.find? (·.1 == resOf r) = some x) ∧
  (∀ r L, (r, L) ∈ wrs op → ∃ x, e.writes.find? (·.1 == resOf r) = some x ∧ x.2 = L)

theorem covers_of_coversB (op : Op) (e : Eff) (h : coversB op e = true) : Covers op e := by
  unfold coversB at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  constructor
  · intro r hr
    exact Option.isSome_iff_exists.mp (h.1 r hr)
  · intro r L hw
    have := h.2 (r, L) hw
    simp only at this
    split at this
    · rename_i x hx; exact ⟨x, hx, by simpa using this⟩
    · exact absurd this Bool.false_ne_true

theorem mem_wsE (occs : List (Occ × Eff)) (R : Res) (o : Occ) (e : Eff) (x : Res × Nat)
    (h : (o, e) ∈ occs) (hx : e.writes.find? (·.1 == R) = some x) : (o, x.2) ∈ wsE occs R := by
  unfold wsE
  exact List.mem_filterMap.mpr ⟨(o, e), h, by simp [hx]⟩

theorem mem_rsE (occs : List (Occ × Eff)) (R : Res) (o : Occ) (e : Eff)
    (x : Res × Option Nat) (h : (o, e) ∈ occs) (hx : e.reads.find? (·.1 == R) = some x) :
    (o, x.2) ∈ rsE occs R := by
  unfold rsE
  exact List.mem_filterMap.mpr ⟨(o, e), h, by simp [hx]⟩

theorem wsOf_inv (xs : List Op) (r : R) (x : Occ × Nat) (h : x ∈ wsOf xs r) :
    ∃ j op L, xs[j]? = some op ∧ (r, L) ∈ wrs op ∧ x = (occ j, L) := by
  unfold wsOf at h
  obtain ⟨⟨op, j⟩, hz, hx⟩ := List.mem_flatMap.mp h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hw, hr⟩ := List.mem_filter.mp hw
  have hr : w.1 = r := of_decide_eq_true hr
  refine ⟨j, op, w.2, List.mk_mem_zipIdx_iff_getElem?.mp hz, ?_, rfl⟩
  rw [← hr]; exact hw

theorem rsOf_inv (xs : List Op) (r : R) (y : Occ × Option Nat) (h : y ∈ rsOf xs r) :
    ∃ j op, xs[j]? = some op ∧ r ∈ rds op ∧ y = (occ j, none) := by
  unfold rsOf at h
  obtain ⟨⟨op, j⟩, hz, hy⟩ := List.mem_flatMap.mp h
  by_cases hr : r ∈ rds op
  · simp only [hr, if_true, List.mem_singleton] at hy
    exact ⟨j, op, List.mk_mem_zipIdx_iff_getElem?.mp hz, hr, hy⟩
  · simp [hr] at hy

/-- **Measure's constraints give the same view.** `effs j` is the text model of op `j`
(`effOf` of its text), `e j` its occurrence, `P` the new positions (`P (e j) = p j + c0`). -/
theorem sameView_of_measure (xs : List Op) (p : Nat → Nat) (e : Nat → Occ) (k0 c0 : Int)
    (P : Occ → Int) (occs : List (Occ × Eff)) (effs : Nat → Eff)
    (hpos : ∀ j, ((e j).pos : Int) = k0 + j)
    (hord : ∀ i j, (e i).ord ≤ (e j).ord ↔ i ≤ j)
    (hP : ∀ j, P (e j) = (p j : Int) + c0)
    (hcov : ∀ j op, xs[j]? = some op → Covers op (effs j))
    (hocc : ∀ j op, xs[j]? = some op → ((rds op).length + (wrs op).length > 0) → (e j, effs j) ∈ occs)
    (hnd : ∀ r, ((wsE occs (resOf r)).map (·.1.ord)).Nodup)
    (hsat : ∀ r, ∀ c ∈ resCons (wsE occs (resOf r)) (rsE occs (resOf r)), P c.1 ≤ P c.2.1 + c.2.2)
    (hnow : Landed p xs) :
    SameView sem xs (fun i => i) p := by
  refine sameView_of_superset xs p e k0 c0 P hpos hord hP ?_ hnow
  intro r
  refine ⟨wsE occs (resOf r), rsE occs (resOf r), ?_, ?_, hnd r, hsat r⟩
  · intro x hx
    obtain ⟨j, op, L, hj, hw, rfl⟩ := wsOf_inv xs r x hx
    obtain ⟨y, hy, hyL⟩ := (hcov j op hj).2 r L hw
    have hin := hocc j op hj (by
      have : 0 < (wrs op).length := List.length_pos_of_mem hw
      omega)
    have := mem_wsE occs (resOf r) (e j) (effs j) y hin hy
    rw [hyL] at this
    exact this
  · intro x hx
    obtain ⟨j, op, hj, hr, rfl⟩ := rsOf_inv xs r x hx
    obtain ⟨y, hy⟩ := (hcov j op hj).1 r hr
    have hin := hocc j op hj (by
      have : 0 < (rds op).length := List.length_pos_of_mem hr
      omega)
    exact ⟨y.2, mem_rsE occs (resOf r) (e j) (effs j) y hin hy⟩

/-- **End to end, from Measure's checks.** -/
theorem packed_eq_of_measure (p : Nat → Nat) (s0 : Backend.St) (hq : s0.Quiet) (xs : List Op)
    (hne : xs ≠ []) (hst : ∀ op ∈ xs, straight op = true) (hmono : ∀ i j, i ≤ j → p i ≤ p j)
    (e : Nat → Occ) (k0 c0 : Int) (P : Occ → Int) (occs : List (Occ × Eff)) (effs : Nat → Eff)
    (hpos : ∀ j, ((e j).pos : Int) = k0 + j)
    (hord : ∀ i j, (e i).ord ≤ (e j).ord ↔ i ≤ j)
    (hP : ∀ j, P (e j) = (p j : Int) + c0)
    (hcov : ∀ j op, xs[j]? = some op → Covers op (effs j))
    (hocc : ∀ j op, xs[j]? = some op → ((rds op).length + (wrs op).length > 0) → (e j, effs j) ∈ occs)
    (hnd : ∀ r, ((wsE occs (resOf r)).map (·.1.ord)).Nodup)
    (hsat : ∀ r, ∀ c ∈ resCons (wsE occs (resOf r)) (rsE occs (resOf r)), P c.1 ≤ P c.2.1 + c.2.2)
    (hnow : Landed p xs) (r : R) :
    ScalarSound.get r (closeN 8 (runB p xs s0)).s =
      ScalarSound.get r (runOps (xs ++ List.replicate 7 .nop) s0) :=
  packed_eq p s0 hq xs hne hst hmono
    (sameView_of_measure xs p e k0 c0 P occs effs hpos hord hP hcov hocc hnd hsat hnow) r

end Vspa.Pack.MeasureSound
