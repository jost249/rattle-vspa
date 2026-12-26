/-
Ops of a block in another order (docs/PACK.md), proved sound.

The scheduler (untrusted, `Pack/Schedule.lean`) moves ops of a block into the empty bundles after loads and into the two
slots behind the jump. The check takes the new order as a list of places: each time, which of the ops that are
left comes next, or a `nop`. An op may pass another one only if neither writes what the other reads or writes
(`free`). With both blocks settled (`Pack/Settled.lean`), latencies do not matter, and the two end in the same
state (`reorder_sound`).
-/
import VspaModel.Pack.Settled

namespace Vspa.Pack.Reorder
open Vspa.Backend Vspa.Pack.ScalarSound Vspa.Pack.ScalarSim Vspa.Pack.BlockEnd Vspa.Pack.Settled

/-! ## Two ops that may change places -/

def hasR (l : List R) (r : R) : Bool := l.any fun q => Nat.beq (code q) (code r)

theorem hasR_false {l : List R} {r : R} (h : hasR l r = false) : r ∉ l := by
  intro hr
  have := List.any_eq_false.mp h r hr
  simp at this

/-- Neither writes what the other reads or writes. -/
def free (x y : Op) : Bool :=
  (wregs (wrs x)).all (fun r => !hasR (dep y) r && !hasR (wregs (wrs y)) r) &&
  (wregs (wrs y)).all fun r => !hasR (dep x) r

theorem app_comm {x y : Op} (h : free x y = true) (m : Vals) : app y (app x m) = app x (app y m) := by
  simp only [free, Bool.and_eq_true] at h
  have hx : ∀ r L, (r, L) ∈ wrs x → r ∉ dep y ∧ r ∉ wregs (wrs y) := fun r L hw => by
    have := List.all_eq_true.mp h.1 r (mem_wregs hw)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact ⟨hasR_false this.1, hasR_false this.2⟩
  have hy : ∀ r L, (r, L) ∈ wrs y → r ∉ dep x := fun r L hw => by
    have := List.all_eq_true.mp h.2 r (mem_wregs hw)
    simp only [Bool.not_eq_true'] at this
    exact hasR_false this
  have dy : ∀ r ∈ dep y, app x m r = m r := fun r hr => app_other fun L hw => (hx r L hw).1 hr
  have dx : ∀ r ∈ dep x, app y m r = m r := fun r hr => app_other fun L hw => hy r L hw hr
  funext r
  by_cases h1 : ∃ L, (r, L) ∈ wrs y
  · obtain ⟨L, hL⟩ := h1
    have hnx : ∀ L, (r, L) ∉ wrs x := fun L' hw => (hx r L' hw).2 (mem_wregs hL)
    rw [app_dep dy hL, app_other hnx]
  · have h1 : ∀ L, (r, L) ∉ wrs y := fun L hL => h1 ⟨L, hL⟩
    rw [app_other h1]
    by_cases h2 : ∃ L, (r, L) ∈ wrs x
    · obtain ⟨L, hL⟩ := h2
      rw [app_dep dx hL]
    · have h2 : ∀ L, (r, L) ∉ wrs x := fun L hL => h2 ⟨L, hL⟩
      rw [app_other h2, app_other h2, app_other h1]

/-! ## The new order -/

/-- Op `k` of the list, if it may pass all the ones before it, and the list without it. -/
def pull : Nat → List Op → Option (Op × List Op)
  | _, [] => none
  | 0, x :: xs => some (x, xs)
  | k + 1, x :: xs => match pull k xs with
    | some (y, r) => if free x y then some (y, x :: r) else none
    | none => none

theorem pull_plain : ∀ {k : Nat} {xs : List Op} {y : Op} {r : List Op}, pull k xs = some (y, r) →
    ∀ m, plain (y :: r) m = plain xs m
  | _, [], _, _, h => by simp [pull] at h
  | 0, x :: xs, y, r, h => by
    simp only [pull, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact fun _ => rfl
  | k + 1, x :: xs, y, r, h => fun m => by
    simp only [pull] at h
    split at h
    · rename_i y' r' h1
      split at h
      · rename_i hf
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := pull_plain h1 (app x m)
        show plain r' (app x (app y' m)) = plain xs (app x m)
        rw [← this, ← app_comm hf]; rfl
      · cases h
    · cases h

/-- The ops in the order `ks` (`none`: a `nop`), and the ones that are left. -/
def order : List (Option Nat) → List Op → Option (List Op × List Op)
  | [], xs => some ([], xs)
  | none :: ks, xs => match order ks xs with
    | some (l, r) => some (.nop :: l, r)
    | none => none
  | some k :: ks, xs => match pull k xs with
    | some (y, xs') => match order ks xs' with
      | some (l, r) => some (y :: l, r)
      | none => none
    | none => none

theorem app_nop (m : Vals) : app .nop m = m := by
  funext r; exact app_other (by simp [wrs])

theorem order_plain : ∀ {ks : List (Option Nat)} {xs l r : List Op}, order ks xs = some (l, r) →
    ∀ m, plain r (plain l m) = plain xs m
  | [], xs, l, r, h => by
    simp only [order, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact fun _ => rfl
  | none :: ks, xs, l, r, h => fun m => by
    simp only [order] at h
    split at h
    · rename_i l' r' h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      show plain r' (plain l' (app .nop m)) = _
      rw [app_nop]; exact order_plain h1 m
    · cases h
  | some k :: ks, xs, l, r, h => fun m => by
    simp only [order] at h
    split at h
    · rename_i y xs' h1
      split at h
      · rename_i l' r' h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [← pull_plain h1 m]
        exact order_plain h2 (app y m)
      · cases h
    · cases h

def isNop : Op → Bool
  | .nop => true
  | _ => false

theorem plain_nops : ∀ {l : List Op}, l.all isNop = true → ∀ m, plain l m = m
  | [], _, _ => rfl
  | x :: l, h, m => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hx : x = .nop := by cases x <;> simp_all [isNop]
    subst hx
    show plain l (app .nop m) = m
    rw [app_nop]; exact plain_nops h.2 m

theorem plain_append (a b : List Op) (m : Vals) : plain (a ++ b) m = plain b (plain a m) := by
  simp [plain, List.foldl_append]

/-- The jump's place does nothing. -/
theorem plain_gap (a b : List Op) (m : Vals) : plain (a ++ .nop :: b) m = plain (a ++ b) m := by
  rw [plain_append, plain_append]
  show plain b (app .nop _) = _
  rw [app_nop]

/-! ## A block and its new order -/

/-- A run that starts quiet and touches nothing in flight ends quiet, and `rs` has landed after the first part. -/
def calm (rs : List R) (B D : List Op) : Bool :=
  match settled 0 [] B with
  | some l => landed l B.length rs && (match settled B.length l D with
    | some l' => landed l' (B.length + D.length) allR
    | none => false)
  | none => false

theorem calm_spec {rs : List R} {B D : List Op} (h : calm rs B D = true) :
    (∀ op ∈ B ++ D, straight op = true) ∧ ∀ s : Backend.St, s.Quiet →
      (runOps (B ++ D) s).Quiet ∧
      (∀ r, ScalarSound.get r (runOps (B ++ D) s) = plain (B ++ D) (fun r => ScalarSound.get r s) r) ∧
      ∀ r ∈ rs, ScalarSound.get r (runOps B s) = plain B (fun r => ScalarSound.get r s) r := by
  unfold calm at h
  split at h
  · rename_i l h1
    simp only [Bool.and_eq_true] at h
    obtain ⟨h2, h3⟩ := h
    split at h3
    · rename_i l' h4
      refine ⟨fun op ho => (List.mem_append.mp ho).elim (settled_straight h1 op) (settled_straight h4 op), fun s hq => ?_⟩
      have M1 := settled_mach (Mach.start hq) h1
      rw [Nat.zero_add] at M1
      have M2 := settled_mach M1 h4
      rw [← runOps_app, ← plain_append] at M2
      refine ⟨M2.quiet fun r => landed_spec h3 r (mem_allR r), fun r => M2.get (landed_spec h3 r (mem_allR r)), fun r hr => ?_⟩
      exact M1.get (landed_spec h2 r hr)
    · cases h3
  · cases h


/-- Nothing in `D` writes anything of `rs`. -/
def keeps (rs : List R) (D : List Op) : Bool :=
  D.all fun op => (wregs (wrs op)).all fun r => !hasR rs r

theorem keeps_plain {rs : List R} : ∀ {D : List Op}, keeps rs D = true → ∀ m, ∀ r ∈ rs, plain D m r = m r
  | [], _, _, _, _ => rfl
  | op :: D, h, m, r, hr => by
    simp only [keeps, List.all_cons, Bool.and_eq_true] at h
    show plain D (app op m) r = m r
    rw [keeps_plain (D := D) h.2 _ r hr]
    refine app_other fun L hL => ?_
    have := List.all_eq_true.mp h.1 r (mem_wregs hL)
    simp only [Bool.not_eq_true'] at this
    exact hasR_false this hr

/-- **A block in another order ends in the same state**, and its jump reads the same. `D`, `D'` are what stands
in the places of the jump and its slots (or nothing). -/
theorem reorder_sound {rs : List R} {B D B' D' : List Op}
    (hp : ∀ m, plain (B' ++ D') m = plain (B ++ D) m)
    (h : calm rs B D = true) (h' : calm rs B' D' = true) (hk : keeps rs D = true) (hk' : keeps rs D' = true)
    (s : Backend.St) (hq : s.Quiet) :
    runOps (B' ++ D') s = runOps (B ++ D) s ∧
      ∀ r ∈ rs, ScalarSound.get r (runOps B' s) = ScalarSound.get r (runOps B s) := by
  obtain ⟨st, h⟩ := calm_spec h
  obtain ⟨st', h'⟩ := calm_spec h'
  obtain ⟨q, a, b⟩ := h s hq
  obtain ⟨q', a', b'⟩ := h' s hq
  refine ⟨quiet_ext q' q (fun r => by rw [a, a', hp]) ?_, fun r hr => ?_⟩
  · rw [ctl_runOps _ _ st, ctl_runOps _ _ st']
  · have := congrFun (hp fun r => ScalarSound.get r s) r
    rw [plain_append, plain_append, keeps_plain hk _ r hr, keeps_plain hk' _ r hr] at this
    rw [b r hr, b' r hr, this]

/-- From the new order to the plain runs' equality: `X` is what is reordered, `N` what is not (the jump's place). -/
theorem order_same {ks : List (Option Nat)} {X l r : List Op} (h : order ks X = some (l, r)) (hr : r.all isNop = true)
    (m : Vals) : plain l m = plain X m := by
  rw [← order_plain h m, plain_nops hr]

end Vspa.Pack.Reorder
