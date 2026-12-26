/-
Packed blocks inside a program (docs/PACK.md, gap P1 of the list "From the unpacked theorem to
the packed image").

`packed_eq` (Pack/ScalarSim.lean) compares a packed block with the original after 8 drain
bundles. In a program the next block starts at once. Here:

- `block_eq`: if every write of the packed block is visible by its end (`Lands`) and the original
  block ends quiet, the packed bundles (`bun`, run with `stepB`) end in **the same state** as the
  original ops on `runOps`: registers, memory, flags, `sp`, nothing in flight, control fields.
- `block_obs`: in the middle of the block, a resource has the value the original has there, if the
  same writes are visible (what a jump at that place reads: the flags, or its register).

A block that ends in a jump may have writes in flight at the jump that land in its delay slots.
Such a block is taken up to the end of the delay slots, with the jump as a `nop` (it touches the
control fields only) and `block_obs` for what the jump reads.
-/
import VspaModel.Pack.ScalarSim

namespace Vspa.Pack.BlockEnd
open Vspa.Backend Vspa.Pack.Timed Vspa.Pack.ScalarSound Vspa.Pack.ScalarSim

/-! ## The bundles of a block -/

/-- The ops of `xs` in bundle `k`. -/
def bun (p : Nat → Nat) (xs : List Op) (k : Nat) : List Op :=
  (xs.zipIdx.filter fun x => decide (p x.2 = k)).map (·.1)

/-- The state before bundle `n`. -/
def runBuns (p : Nat → Nat) (xs : List Op) (n : Nat) (s : Backend.St) : Backend.St :=
  ((List.range n).map (bun p xs)).foldl stepB s

theorem runBuns_succ (p : Nat → Nat) (xs : List Op) (n : Nat) (s : Backend.St) :
    runBuns p xs (n + 1) s = stepB (runBuns p xs n s) (bun p xs n) := by
  simp [runBuns, List.range_succ]

theorem bun_snoc (p : Nat → Nat) (xs : List Op) (op : Op) (k : Nat) :
    bun p (xs ++ [op]) k = bun p xs k ++ (if p xs.length = k then [op] else []) := by
  unfold bun
  rw [List.zipIdx_append, List.filter_append, List.map_append]
  congr 1
  by_cases h : p xs.length = k <;> simp [h]

theorem bun_nil_of (p : Nat → Nat) (xs : List Op) (k : Nat) (h : ∀ j, j < xs.length → p j ≠ k) :
    bun p xs k = [] := by
  unfold bun
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro x hx
  have := (List.mem_zipIdx hx).2.1
  simpa using h x.2 (by omega)

theorem runBuns_congr (p : Nat → Nat) (xs ys : List Op) (n : Nat) (s : Backend.St)
    (h : ∀ k, k < n → bun p xs k = bun p ys k) : runBuns p xs n s = runBuns p ys n s := by
  unfold runBuns
  rw [List.map_congr_left (fun k hk => h k (List.mem_range.mp hk))]

/-- One op per bundle. -/
theorem bun_id (xs : List Op) (k : Nat) : bun (fun i => i) xs k = xs[k]?.toList := by
  induction xs using snoc_induction with
  | h0 => rfl
  | h1 ys y ih =>
    rw [bun_snoc, ih]
    rcases Nat.lt_trichotomy k ys.length with h | h | h
    · rw [if_neg (by omega), List.append_nil, List.getElem?_append_left h]
    · subst h; simp
    · rw [if_neg (by omega), List.append_nil, List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by simp; omega)]

/-- The open run `MS` is the bundles so far. -/
structure BI (p : Nat → Nat) (xs : List Op) (s0 : Backend.St) (m : MS) : Prop where
  s : m.s = runBuns p xs m.K s0
  t : m.t = stepB m.s (bun p xs m.K)
  le : ∀ j, j < xs.length → p j ≤ m.K

theorem BI.close {p : Nat → Nat} {xs : List Op} {s0 : Backend.St} {m : MS} (h : BI p xs s0 m) :
    BI p xs s0 m.close := by
  refine ⟨?_, ?_, fun j hj => Nat.le_succ_of_le (h.le j hj)⟩
  · show m.t = runBuns p xs (m.K + 1) s0
    rw [runBuns_succ, ← h.s, h.t]
  · show age m.t = stepB m.t (bun p xs (m.K + 1))
    rw [bun_nil_of p xs _ (fun j hj => by have := h.le j hj; omega)]; rfl

theorem BI.closeN {p : Nat → Nat} {xs : List Op} {s0 : Backend.St} :
    ∀ n (m : MS), BI p xs s0 m → BI p xs s0 (closeN n m)
  | 0, _, h => h
  | n + 1, _, h => BI.closeN n _ h.close

theorem runB_BI (p : Nat → Nat) (hmono : ∀ i j, i ≤ j → p i ≤ p j) (s0 : Backend.St) :
    ∀ xs : List Op, BI p xs s0 (runB p xs s0) ∧ ∀ j, xs.length ≤ j → (runB p xs s0).K ≤ p j := by
  intro xs
  induction xs using snoc_induction with
  | h0 => exact ⟨⟨rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩, fun _ _ => Nat.zero_le _⟩
  | h1 ys y ih =>
    obtain ⟨h, hK⟩ := ih
    rw [runB_snoc]
    have h' := BI.closeN (p ys.length - (runB p ys s0).K) _ h
    have hK' : (ScalarSim.closeN (p ys.length - (runB p ys s0).K) (runB p ys s0)).K = p ys.length := by
      rw [closeN_K]; have := hK _ (Nat.le_refl _); omega
    unfold MS.feed
    generalize ScalarSim.closeN (p ys.length - (runB p ys s0).K) (runB p ys s0) = m at h' hK' ⊢
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · show m.s = runBuns p (ys ++ [y]) m.K s0
      rw [h'.s]
      refine runBuns_congr p _ _ _ _ fun k hk => ?_
      rw [bun_snoc, if_neg (by omega), List.append_nil]
    · show exec m.s m.t y = stepB m.s (bun p (ys ++ [y]) m.K)
      rw [bun_snoc, if_pos hK'.symm, h'.t]
      unfold stepB; rw [List.foldl_append]; rfl
    · intro j hj
      show p j ≤ m.K
      rw [hK']; simp at hj; exact hmono _ _ (by omega)
    · intro j hj
      show m.K ≤ p j
      rw [hK']; simp at hj; exact hmono _ _ (by omega)

/-- The state before bundle `n`, `n` past the block's last op, is the run `MS` with the bundles up
to `n` closed. -/
theorem runBuns_eq_closeN (p : Nat → Nat) (hmono : ∀ i j, i ≤ j → p i ≤ p j) (s0 : Backend.St)
    (xs : List Op) (n : Nat) (hn : (runB p xs s0).K ≤ n) :
    runBuns p xs n s0 = (closeN (n - (runB p xs s0).K) (runB p xs s0)).s := by
  have h := BI.closeN (n - (runB p xs s0).K) _ (runB_BI p hmono s0 xs).1
  rw [h.s, closeN_K]
  congr 1; omega

theorem runB_K_le (p : Nat → Nat) (hmono : ∀ i j, i ≤ j → p i ≤ p j) (s0 : Backend.St)
    (xs : List Op) (n : Nat) (hn : ∀ j, j < xs.length → p j ≤ n) : (runB p xs s0).K ≤ n := by
  induction xs using snoc_induction with
  | h0 => exact Nat.zero_le _
  | h1 ys y _ =>
    have := (runB_BI p hmono s0 ys).2 ys.length (Nat.le_refl _)
    rw [runB_snoc]
    show (closeN _ _).K ≤ n
    rw [closeN_K]
    have := hn ys.length (by simp)
    omega

/-- One op per bundle: the original run. -/
theorem runBuns_id (s0 : Backend.St) (xs : List Op) :
    runBuns (fun i => i) xs xs.length s0 = runOps xs s0 := by
  induction xs using snoc_induction with
  | h0 => rfl
  | h1 ys y ih =>
    rw [List.length_append, List.length_singleton, runBuns_succ, runOps_snoc, bun_snoc, if_pos rfl,
      bun_nil_of _ ys _ (fun j hj => by omega), ← ih,
      runBuns_congr _ (ys ++ [y]) ys _ _ (fun k hk => by
        rw [bun_snoc, if_neg (by omega), List.append_nil])]
    rfl

/-! ## The control fields -/

/-- What straight-line ops leave alone. -/
def ctl (s : Backend.St) : Nat × Option (Nat × Nat) × List Nat × Bool × Nat := (s.pc, s.jump, s.rs, s.trap, s.lc)

theorem ctl_age (s : Backend.St) : ctl (age s) = ctl s := rfl

theorem ctl_write (t : Backend.St) (d : G) (v : Word) (l : Nat) : ctl (t.write d v l) = ctl t := by
  unfold Backend.St.write; split <;> rfl

theorem ctl_exec (s t : Backend.St) (op : Op) (h : straight op = true) : ctl (exec s t op) = ctl t := by
  cases op <;> first
    | exact ctl_write _ _ _ _
    | rfl
    | (simp only [straight] at h; exact absurd h (by decide))
    | (simp only [exec]; split <;> first | exact ctl_write _ _ _ _ | rfl)

theorem ctl_stepB (s : Backend.St) (b : List Op) (h : ∀ op ∈ b, straight op = true) :
    ctl (stepB s b) = ctl s := by
  have : ∀ (b : List Op) (t : Backend.St), (∀ op ∈ b, straight op = true) →
      ctl (b.foldl (exec s) t) = ctl t := by
    intro b
    induction b with
    | nil => intro t _; rfl
    | cons op b ih =>
      intro t h
      rw [List.foldl_cons, ih _ (fun o ho => h o (by simp [ho])), ctl_exec _ _ _ (h op (by simp))]
  rw [stepB, this b _ h, ctl_age]

theorem mem_bun {p : Nat → Nat} {xs : List Op} {k : Nat} {op : Op} (h : op ∈ bun p xs k) : op ∈ xs := by
  unfold bun at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact List.fst_mem_of_mem_zipIdx (List.mem_filter.mp hx).1

theorem ctl_runBuns (p : Nat → Nat) (xs : List Op) (hst : ∀ op ∈ xs, straight op = true)
    (s : Backend.St) : ∀ n, ctl (runBuns p xs n s) = ctl s
  | 0 => rfl
  | n + 1 => by
    rw [runBuns_succ, ctl_stepB _ _ (fun op h => hst op (mem_bun h)), ctl_runBuns p xs hst s n]

theorem ctl_runOps : ∀ (xs : List Op) (s : Backend.St), (∀ op ∈ xs, straight op = true) →
    ctl (runOps xs s) = ctl s
  | [], _, _ => rfl
  | op :: xs, s, h => by
    rw [runOps, ctl_runOps xs _ (fun o ho => h o (by simp [ho]))]
    exact (ctl_exec _ _ _ (h op (by simp))).trans (ctl_age s)

/-! ## A quiet state -/

theorem age_quiet {s : Backend.St} (h : s.Quiet) : age s = s := by
  obtain ⟨h1, h2⟩ := h
  unfold age; simp only [h1, h2]
  cases s; simp_all

theorem runOps_nops {s : Backend.St} (h : s.Quiet) : ∀ n, runOps (List.replicate n .nop) s = s
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, runOps, show Backend.step s .nop = age s from rfl, age_quiet h]
    exact runOps_nops h n

/-- Two quiet states with the same resources and control fields are equal. -/
theorem quiet_ext {s t : Backend.St} (hs : s.Quiet) (ht : t.Quiet)
    (hg : ∀ r, ScalarSound.get r s = ScalarSound.get r t) (hc : ctl s = ctl t) : s = t := by
  have g := funext fun d => Val.w.inj (hg (.g d))
  have a := funext fun d => Val.w.inj (hg (.a d))
  have m := Val.m.inj (hg .mem)
  have f := Val.fl.inj (hg .flags)
  have sp := Val.w.inj (hg .sp)
  obtain ⟨p1, q1⟩ := hs
  obtain ⟨p2, q2⟩ := ht
  simp only [ctl, Prod.mk.injEq] at hc
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  cases s; cases t
  simp_all

/-! ## Block ends -/

/-- Every write of the block is visible before bundle `n`. -/
def Lands (p : Nat → Nat) (xs : List Op) (n : Nat) : Prop :=
  ∀ j op r L, xs[j]? = some op → (r, L) ∈ wrs op → p j + L ≤ n

/-- At a place where every write has landed, nothing is in flight and every resource holds its
last value. -/
theorem runBuns_end (p : Nat → Nat) (s0 : Backend.St) (hq : s0.Quiet) (hmono : ∀ i j, i ≤ j → p i ≤ p j)
    (xs : List Op) (hst : ∀ op ∈ xs, straight op = true) (hrmw : NoRMW p xs) (n : Nat)
    (hn : ∀ j, j < xs.length → p j < n) (hl : Lands p xs n) :
    (runBuns p xs n s0).Quiet ∧ ∀ r, ScalarSound.get r (runBuns p xs n s0) =
      proj r (valueEnd p (fun r => ScalarSound.get r s0)
        (log sem xs p (fun r => ScalarSound.get r s0)) r) := by
  obtain ⟨hJ, hK⟩ := run_J p s0 hq hmono xs hst hrmw
  have hL := logOk_of p (fun r => ScalarSound.get r s0) hmono xs
  have hlat := latOk_of p (fun r => ScalarSound.get r s0) xs
  have hwf := (log_wf sem sem_lawful xs p (fun r => ScalarSound.get r s0)).1
  have hKn := runB_K_le p hmono s0 xs n (fun j hj => Nat.le_of_lt (hn j hj))
  have hJn := J.closeN p _ hL hlat (n - (runB p xs s0).K) _ hJ
  have hinv := hJn.inv
  rw [closeN_K, show (runB p xs s0).K + (n - (runB p xs s0).K) = n by omega,
    ← runBuns_eq_closeN p hmono s0 xs n hKn] at hinv
  have hvis : ∀ e ∈ log sem xs p (fun r => ScalarSound.get r s0), vis p e ≤ n ∧ p e.1 < n := by
    intro e he
    obtain ⟨op, hop, hw⟩ := hwf e he
    exact ⟨hl e.1 op _ _ hop hw, hn _ (List.getElem?_eq_some_iff.mp hop).1⟩
  refine ⟨⟨?_, ?_⟩, fun r => ?_⟩
  · rw [hinv.pend, List.filter_eq_nil_iff.mpr]
    · rfl
    · intro e he; have := (hvis e he).1; simp; omega
  · rw [hinv.flagsP, List.filter_eq_nil_iff.mpr]
    · rfl
    · intro e he; have := (hvis e he).1; simp; omega
  · rw [hinv.get p _ r]
    congr 1
    have hb : before p (log sem xs p (fun r => ScalarSound.get r s0)) n =
        log sem xs p (fun r => ScalarSound.get r s0) :=
      List.filter_eq_self.mpr fun e he => by have := (hvis e he).2; simpa using this
    rw [hb]
    unfold valueAt valueEnd visibleAt
    congr 2
    apply filter_congr'
    intro e he
    have := (hvis e he).1
    simp [this]

/-- **A packed block ends like the original.** Straight-line ops `xs` from a quiet state, at
positions `p` with the same view as the original (`packed_eq`), in `n` bundles. If every write of
the packed block is visible by its end and the original ends quiet, the two states are equal: the
next block may start at once. -/
theorem block_eq (p : Nat → Nat) (s0 : Backend.St) (hq : s0.Quiet) (xs : List Op)
    (hst : ∀ op ∈ xs, straight op = true) (hmono : ∀ i j, i ≤ j → p i ≤ p j)
    (hv : SameView sem xs (fun i => i) p) (n : Nat) (hn : ∀ j, j < xs.length → p j < n)
    (hl : Lands p xs n) (hqe : (runOps xs s0).Quiet) :
    runBuns p xs n s0 = runOps xs s0 := by
  obtain ⟨hq1, hg⟩ := runBuns_end p s0 hq hmono xs hst (noRMW_of_view p xs hv) n hn hl
  refine quiet_ext hq1 hqe (fun r => ?_) ((ctl_runBuns p xs hst s0 n).trans (ctl_runOps xs s0 hst).symm)
  rw [hg r]
  by_cases hne : xs = []
  · subst hne
    show proj r (ScalarSound.get r s0) = ScalarSound.get r s0
    cases r <;> rfl
  · rw [← run_final p s0 hq hmono xs hst (noRMW_of_view p xs hv) r,
      packed_eq p s0 hq xs hne hst hmono hv r, runOps_app, runOps_nops hqe]

/-! ## Inside a block -/

/-- **What the middle of a block sees.** Before bundle `n` of the packed run, `r` has the value it
has in the original after `i` ops, if the ops of `xs` before `i` are the ones in bundles below `n`
as far as `r` is concerned: a write of `r` by op `j` is visible at `n` exactly if `j < i` and it is
visible at `i`. -/
theorem block_obs (p : Nat → Nat) (s0 : Backend.St) (hq : s0.Quiet) (xs : List Op)
    (hst : ∀ op ∈ xs, straight op = true) (hmono : ∀ i j, i ≤ j → p i ≤ p j)
    (hv : SameView sem xs (fun i => i) p) (n i : Nat) (hi : i ≤ xs.length)
    (hlo : ∀ j, j < i → p j ≤ n) (hhi : ∀ j, i ≤ j → n ≤ p j) (r : R)
    (hr : ∀ j op L, xs[j]? = some op → (r, L) ∈ wrs op → j < i → (j + L ≤ i ↔ p j + L ≤ n)) :
    ScalarSound.get r (runBuns p xs n s0) = ScalarSound.get r (runOps (xs.take i) s0) := by
  have hlen : (xs.take i).length = i := by rw [List.length_take]; omega
  have hget : ∀ {j op}, (xs.take i)[j]? = some op → xs[j]? = some op ∧ j < i := by
    intro j op h
    have hj := (List.getElem?_eq_some_iff.mp h).1
    rw [hlen] at hj
    rw [List.getElem?_take_of_lt hj] at h
    exact ⟨h, hj⟩
  have hv' : SameView sem (xs.take i) (fun i => i) p :=
    ⟨fun a opa ha r hr j opj hj hji L hw => hv.reads a opa (hget ha).1 r hr j opj (hget hj).1 hji L hw,
     fun r j opj Lj k opk Lk hj hwj hk hwk => hv.order r j opj Lj k opk Lk (hget hj).1 hwj (hget hk).1 hwk,
     fun a opa ha r hr j opj hj hji L hw => hv.now a opa (hget ha).1 r hr j opj (hget hj).1 hji L hw⟩
  have hst' : ∀ op ∈ xs.take i, straight op = true := fun op h => hst op (List.mem_of_mem_take h)
  -- a read of `r` at `N`, at positions `q`
  have obs : ∀ (q : Nat → Nat) (N : Nat), (∀ i j, i ≤ j → q i ≤ q j) → NoRMW q (xs.take i) →
      (∀ j, j < (xs.take i).length → q j ≤ N) →
      ScalarSound.get r (runBuns q (xs.take i) N s0) = proj r (valueAt q (fun r => ScalarSound.get r s0)
        (log sem (xs.take i) q (fun r => ScalarSound.get r s0)) r N) := by
    intro q N hm hn hN
    have hL := logOk_of q (fun r => ScalarSound.get r s0) hm (xs.take i)
    have hlat := latOk_of q (fun r => ScalarSound.get r s0) (xs.take i)
    have hK := runB_K_le q hm s0 (xs.take i) N hN
    have hinv := (J.closeN q _ hL hlat (N - (runB q (xs.take i) s0).K) _
      (run_J q s0 hq hm (xs.take i) hst' hn).1).inv
    rw [closeN_K, show (runB q (xs.take i) s0).K + (N - (runB q (xs.take i) s0).K) = N by omega,
      ← runBuns_eq_closeN q hm s0 (xs.take i) N hK] at hinv
    rw [hinv.get q _ r, valueAt_before q _ _ hL.lat]
  have hpre : runBuns p xs n s0 = runBuns p (xs.take i) n s0 := by
    refine runBuns_congr p _ _ _ _ fun k hk => ?_
    unfold bun
    conv => lhs; rw [← List.take_append_drop i xs]
    rw [List.zipIdx_append, List.filter_append, List.map_append, hlen]
    have : (List.zipIdx (xs.drop i) (0 + i)).filter (fun x => decide (p x.2 = k)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      have h1 := (List.mem_zipIdx hx).1
      have := hhi x.2 (by omega)
      simp; omega
    rw [this]; simp
  have horig : runOps (xs.take i) s0 = runBuns (fun i => i) (xs.take i) i s0 := by
    have := runBuns_id s0 (xs.take i)
    rw [hlen] at this; exact this.symm
  rw [hpre, horig, obs p n hmono (noRMW_of_view p _ hv') (fun j hj => hlo j (by omega)),
    obs (fun i => i) i (fun _ _ h => h) (noRMW_id p _ hv')
      (fun j hj => by show j ≤ i; omega),
    log_congr sem sem_lawful (xs.take i) (fun i => i) p _ hv']
  congr 1
  obtain ⟨hwf, hone⟩ := log_wf sem sem_lawful (xs.take i) p (fun r => ScalarSound.get r s0)
  unfold valueAt
  have hvs : visibleAt p (log sem (xs.take i) p fun r => ScalarSound.get r s0) r n =
      visibleAt (fun i => i) (log sem (xs.take i) p fun r => ScalarSound.get r s0) r i := by
    unfold visibleAt
    apply filter_congr'
    intro e he
    obtain ⟨op, hop, hw⟩ := hwf e he
    obtain ⟨h1, h2⟩ := hget hop
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine and_congr_right fun hr' => ?_
    exact (hr e.1 op e.2.2.2 h1 (hr' ▸ hw) h2).symm
  rw [hvs, pick_congr p (fun i => i)]
  · intro a ha b hb
    obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
    obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha2 hb2
    obtain ⟨oa, hoa, hwa⟩ := hwf a ha1
    obtain ⟨ob, hob, hwb⟩ := hwf b hb1
    have := hv'.order r a.1 oa a.2.2.2 b.1 ob b.2.2.2 hoa (ha2.1 ▸ hwa) hob (hb2.1 ▸ hwb)
    unfold KeyLe vis; exact this.symm
  · intro a ha b hb hab
    obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
    obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha2 hb2
    exact hone a ha1 b hb1 hab (ha2.1.trans hb2.1.symm)

/-! ## Bundles as they are written -/

def notNop : Op → Bool
  | .nop => false
  | _ => true

/-- `nop`s in a bundle change nothing: the packed text leaves them out. -/
theorem stepB_nops (s : Backend.St) (b : List Op) : stepB s (b.filter notNop) = stepB s b := by
  unfold stepB
  generalize age s = t
  induction b generalizing t with
  | nil => rfl
  | cons op b ih => cases op <;> exact ih _

end Vspa.Pack.BlockEnd
