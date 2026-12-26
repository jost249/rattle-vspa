/-
What another master of the memory sees of a packed block (docs/PACK.md, "The order of the stores").

A packed block ends in the state of the original (`block_eq`). The M4 also looks while the block runs. `block_mem`: before every bundle of
the packed block, memory is what it is in the original before some op, and later bundles have later ops. So the packed code takes memory
through states of the original, in their order, and may only skip some: no store overtakes another one.
-/
import VspaModel.Pack.BlockCheck

namespace Vspa.Pack.MemOrder
open Vspa.Backend Vspa.Pack.Timed Vspa.Pack.ScalarSound Vspa.Pack.ScalarSim Vspa.Pack.BlockEnd Vspa.Pack.BlockCheck

/-- The number of the first `len` ops that are in bundles before `n`. -/
def opsBefore (p : Nat → Nat) (len n : Nat) : Nat := ((List.range len).filter fun j => decide (p j < n)).length

theorem opsBefore_spec {p : Nat → Nat} (hmono : ∀ i j, i ≤ j → p i ≤ p j) (n : Nat) : ∀ len,
    opsBefore p len n ≤ len ∧ (∀ j, j < opsBefore p len n → p j < n) ∧ ∀ j, opsBefore p len n ≤ j → j < len → n ≤ p j
  | 0 => ⟨Nat.le_refl _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | len + 1 => by
    obtain ⟨h1, h2, h3⟩ := opsBefore_spec hmono n len
    have e : opsBefore p (len + 1) n = opsBefore p len n + if p len < n then 1 else 0 := by
      unfold opsBefore
      rw [List.range_succ, List.filter_append, List.length_append]
      by_cases h : p len < n <;> simp [h]
    rw [e]
    by_cases h : p len < n
    · have : opsBefore p len n = len := by
        rcases Nat.lt_or_ge (opsBefore p len n) len with hlt | hge
        · have := h3 _ (Nat.le_refl _) hlt
          have := hmono _ _ (Nat.le_of_lt hlt); omega
        · omega
      rw [if_pos h, this]
      exact ⟨Nat.le_refl _, fun j hj => Nat.lt_of_le_of_lt (hmono j len (by omega)) h, fun j a b => by omega⟩
    · rw [if_neg h, Nat.add_zero]
      refine ⟨by omega, h2, fun j a b => ?_⟩
      rcases Nat.lt_or_ge j len with hj | hj
      · exact h3 j a hj
      · obtain rfl : j = len := by omega
        omega

theorem opsBefore_mono {p : Nat → Nat} (len : Nat) {n n' : Nat} (h : n ≤ n') : opsBefore p len n ≤ opsBefore p len n' := by
  unfold opsBefore
  induction List.range len with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [List.filter_cons]
    by_cases h1 : p a < n
    · simp [h1, Nat.lt_of_lt_of_le h1 h]; exact ih
    · by_cases h2 : p a < n' <;> simp [h1, h2]
      · omega
      · exact ih

theorem mem_lat {op : Op} {L : Nat} (h : (R.mem, L) ∈ wrs op) : L = 1 := by
  cases op <;> simp [wrs] at h <;> exact h

/-- **Memory inside a packed block is memory inside the original**, after the ops of the bundles before. -/
theorem block_mem (p : Nat → Nat) (s : Backend.St) (hq : s.Quiet) (xs : List Op) (hst : ∀ op ∈ xs, straight op = true)
    (hmono : ∀ i j, i ≤ j → p i ≤ p j) (hv : SameView sem xs (fun i => i) p) (n : Nat) :
    (runBuns p xs n s).mem = (runOps (xs.take (opsBefore p xs.length n)) s).mem := by
  obtain ⟨h1, h2, h3⟩ := opsBefore_spec hmono n xs.length
  -- past the last op the positions of the block do not matter
  have hhi : ∀ j, opsBefore p xs.length n ≤ j → j < xs.length → n ≤ p j := h3
  let q : Nat → Nat := fun j => if j < xs.length then p j else max n (p j)
  have hqp : ∀ j, j < xs.length → q j = p j := fun j hj => if_pos hj
  have hb : runBuns p xs n s = runBuns q xs n s := by
    refine congrArg (fun l => List.foldl stepB s l) (List.map_congr_left fun k _ => ?_)
    unfold bun
    congr 1
    refine List.filter_congr fun x hx => ?_
    rw [hqp x.2 (by have := (List.mem_zipIdx hx).2.1; omega)]
  have hlt : ∀ {j : Nat} {op : Op}, xs[j]? = some op → j < xs.length := fun h => (List.getElem?_eq_some_iff.mp h).1
  have hv' : SameView sem xs (fun i => i) q :=
    ⟨fun i opi hi r hr j opj hj hji L hw => by rw [hqp i (hlt hi), hqp j (hlt hj)]; exact hv.reads i opi hi r hr j opj hj hji L hw,
     fun r j opj Lj k opk Lk hj hwj hk hwk => by rw [hqp k (hlt hk), hqp j (hlt hj)]; exact hv.order r j opj Lj k opk Lk hj hwj hk hwk,
     fun i opi hi r hr j opj hj hji L hw => by rw [hqp i (hlt hi), hqp j (hlt hj)]; exact hv.now i opi hi r hr j opj hj hji L hw⟩
  have hm' : ∀ i j, i ≤ j → q i ≤ q j := by
    intro i j hij
    have := hmono i j hij
    show (if i < xs.length then p i else max n (p i)) ≤ if j < xs.length then p j else max n (p j)
    split <;> split <;> omega
  have := block_obs q s hq xs hst hm' hv' n (opsBefore p xs.length n) h1
    (fun j hj => by rw [hqp j (by omega)]; exact Nat.le_of_lt (h2 j hj))
    (fun j hj => by
      by_cases hjl : j < xs.length
      · rw [hqp j hjl]; exact hhi j hj hjl
      · show n ≤ if j < xs.length then p j else max n (p j)
        rw [if_neg hjl]; omega)
    .mem (fun j op L hj hw hji => by
      have := mem_lat hw; subst this
      rw [hqp j (hlt hj)]
      have := h2 j hji; omega)
  rw [hb]; exact Val.m.inj this

/-! ## A block in a new order

The ops of a block may change places (Pack/Reorder.lean), but no op passes a store with another access. So memory goes through the
same states. -/

open Vspa.Pack.Settled Vspa.Pack.Reorder

def Mono (f : Nat → Nat) : Prop := ∀ i j, i ≤ j → f i ≤ f j

/-- What `l` has in memory after each op, `xs` has after some op, later ones after later ones. -/
def MemIn (l xs : List Op) : Prop :=
  ∃ f, Mono f ∧ f 0 = 0 ∧ ∀ m i, plain (l.take i) m .mem = plain (xs.take (f i)) m .mem

theorem MemIn.refl (l : List Op) : MemIn l l := ⟨fun i => i, fun _ _ h => h, rfl, fun _ _ => rfl⟩

theorem MemIn.trans {a b c : List Op} (h : MemIn a b) (h' : MemIn b c) : MemIn a c := by
  obtain ⟨f, m1, z1, e1⟩ := h
  obtain ⟨g, m2, z2, e2⟩ := h'
  exact ⟨fun i => g (f i), fun i j hij => m2 _ _ (m1 _ _ hij), by simp only [z1, z2], fun m i => by rw [e1, e2]⟩

/-- One op more in front of both. -/
theorem MemIn.cons {a b : List Op} {x : Op} (h : MemIn a b) : MemIn (x :: a) (x :: b) := by
  obtain ⟨f, m1, -, e1⟩ := h
  refine ⟨fun i => match i with | 0 => 0 | i + 1 => f i + 1, fun i j hij => ?_, rfl, fun m i => ?_⟩
  · match i, j with
    | 0, _ => exact Nat.zero_le _
    | i + 1, j + 1 => exact Nat.succ_le_succ (m1 i j (by omega))
  · match i with
    | 0 => rfl
    | i + 1 => exact e1 (app x m) i

/-- Two ops that may change places. -/
theorem MemIn.swap {x y : Op} (h : free x y = true) (l : List Op) : MemIn (y :: x :: l) (x :: y :: l) := by
  have hc := app_comm h
  by_cases hw : ∃ L, (R.mem, L) ∈ wrs y
  · -- `y` stores: `x` neither reads nor writes memory
    obtain ⟨L, hL⟩ := hw
    simp only [free, Bool.and_eq_true] at h
    have hx : ∀ L, (R.mem, L) ∉ wrs x := fun L' hL' => by
      have := List.all_eq_true.mp h.1 _ (mem_wregs hL')
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact hasR_false this.2 (mem_wregs hL)
    refine ⟨fun i => if i = 0 then 0 else max i 2, fun i j hij => by dsimp only; split <;> split <;> omega, rfl, fun m i => ?_⟩
    match i with
    | 0 => rfl
    | 1 =>
      show app y m .mem = app y (app x m) .mem
      rw [hc, app_other hx]
    | i + 2 =>
      have : max (i + 2) 2 = i + 2 := by omega
      simp only [Nat.succ_ne_zero, if_false, this]
      show plain (l.take i) (app x (app y m)) .mem = plain (l.take i) (app y (app x m)) .mem
      rw [hc]
  · have hy : ∀ L, (R.mem, L) ∉ wrs y := fun L hL => hw ⟨L, hL⟩
    refine ⟨fun i => if i ≤ 1 then 0 else i, fun i j hij => by dsimp only; split <;> split <;> omega, rfl, fun m i => ?_⟩
    match i with
    | 0 => rfl
    | 1 => exact app_other hy
    | i + 2 =>
      have : ¬ i + 2 ≤ 1 := by omega
      simp only [this, if_false]
      show plain (l.take i) (app x (app y m)) .mem = plain (l.take i) (app y (app x m)) .mem
      rw [hc]

theorem pull_mem : ∀ {k : Nat} {xs : List Op} {y : Op} {r : List Op}, pull k xs = some (y, r) → MemIn (y :: r) xs
  | _, [], _, _, h => by simp [pull] at h
  | 0, x :: xs, y, r, h => by
    simp only [pull, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .refl _
  | k + 1, x :: xs, y, r, h => by
    simp only [pull] at h
    split at h
    · rename_i y' r' h1
      split at h
      · rename_i hf
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact (MemIn.swap hf r').trans (.cons (pull_mem h1))
      · cases h
    · cases h

/-- A `nop` does nothing to memory. -/
theorem MemIn.nop {l xs : List Op} (h : MemIn l xs) : MemIn (.nop :: l) xs := by
  obtain ⟨f, m1, z1, e1⟩ := h
  refine ⟨fun i => f (i - 1), fun i j hij => m1 _ _ (by omega), z1, fun m i => ?_⟩
  match i with
  | 0 => exact e1 m 0
  | i + 1 =>
    show plain (l.take i) (app .nop m) .mem = _
    rw [app_nop]; exact e1 m i

theorem order_mem : ∀ {ks : List (Option Nat)} {xs l r : List Op}, order ks xs = some (l, r) → MemIn l xs
  | [], xs, l, r, h => by
    simp only [order, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ => 0, fun _ _ _ => Nat.le_refl _, rfl, fun _ i => by simp⟩
  | none :: ks, xs, l, r, h => by
    simp only [order] at h
    split at h
    · rename_i l' r' h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact (order_mem h1).nop
    · cases h
  | some k :: ks, xs, l, r, h => by
    simp only [order] at h
    split at h
    · rename_i y xs' h1
      split at h
      · rename_i l' r' h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact (MemIn.cons (order_mem h2)).trans (pull_mem h1)
      · cases h
    · cases h

/-- The same ops behind both. -/
theorem MemIn.append {a b : List Op} (h : MemIn a b) (hl : a.length = b.length) (hp : ∀ m, plain a m = plain b m)
    (d : List Op) : MemIn (a ++ d) (b ++ d) := by
  obtain ⟨f, m1, z1, e1⟩ := h
  refine ⟨fun i => if i ≤ a.length then min (f i) b.length else i, fun i j hij => ?_, by simp [z1], fun m i => ?_⟩
  · have := m1 i j hij
    dsimp only; split <;> split <;> omega
  · dsimp only
    split
    · rename_i hi
      rw [List.take_append_of_le_length hi, List.take_append_of_le_length (by omega), e1]
      rcases Nat.le_total (f i) b.length with h | h
      · rw [Nat.min_eq_left h]
      · rw [Nat.min_eq_right h, List.take_of_length_le h, List.take_length]
    · rename_i hi
      rw [List.take_append, List.take_append, List.take_of_length_le (by omega), List.take_of_length_le (l := b) (by omega),
        plain_append, plain_append, hp, hl]

/-- The jump's place, a `nop`, put in or left out. -/
theorem MemIn.gapOut (a b : List Op) : MemIn (a ++ .nop :: b) (a ++ b) := by
  induction a with
  | nil => exact (MemIn.refl b).nop
  | cons x a ih => exact ih.cons

theorem MemIn.gapIn (a b : List Op) : MemIn (a ++ b) (a ++ .nop :: b) := by
  induction a with
  | nil => exact ⟨fun i => if i = 0 then 0 else i + 1, fun i j h => by dsimp only; split <;> split <;> omega, rfl, fun m i => by
      match i with
      | 0 => rfl
      | i + 1 =>
        show _ = plain (b.take (i + 1)) (app .nop m) .mem
        rw [app_nop]; rfl⟩
  | cons x a ih => exact ih.cons

theorem settled_take : ∀ {xs : List Op} {i : Nat} {l l' : List (Nat × Nat)}, settled i l xs = some l' → ∀ k,
    ∃ l2, settled i l (xs.take k) = some l2
  | xs, _, l, _, _, 0 => ⟨l, by simp [settled]⟩
  | [], _, l, _, _, _ + 1 => ⟨l, by simp [settled]⟩
  | x :: xs, i, l, l', h, k + 1 => by
    simp only [settled] at h
    split at h
    · rename_i hr
      obtain ⟨l2, h2⟩ := settled_take h k
      exact ⟨l2, by simp only [List.take_succ_cons, settled, hr, if_true]; exact h2⟩
    · cases h

/-- Inside a calm block, memory is what the ops give one after the other. -/
theorem calm_mem {rs : List R} {B D : List Op} (h : calm rs B D = true) {s : Backend.St} (hq : s.Quiet) (k : Nat) :
    (runOps ((B ++ D).take k) s).mem = (plain ((B ++ D).take k) (fun r => ScalarSound.get r s) .mem).mem := by
  obtain ⟨l, hl⟩ : ∃ l, settled 0 [] (B ++ D) = some l := by
    unfold calm at h
    split at h
    · rename_i l h1
      simp only [Bool.and_eq_true] at h
      obtain ⟨-, h3⟩ := h
      split at h3
      · rename_i l' h4
        refine ⟨l', ?_⟩
        have app : ∀ {a b : List Op} {i : Nat} {x y z : List (Nat × Nat)}, settled i x a = some y →
            settled (i + a.length) y b = some z → settled i x (a ++ b) = some z := by
          intro a
          induction a with
          | nil => intro b i x y z h1 h2; simp only [settled, Option.some.injEq] at h1; subst h1; exact h2
          | cons c a ih =>
            intro b i x y z h1 h2
            simp only [settled] at h1
            split at h1
            · rename_i hr
              simp only [List.cons_append, settled, hr, if_true]
              exact ih h1 (by rw [List.length_cons] at h2; rw [Nat.add_right_comm, Nat.add_assoc]; exact h2)
            · cases h1
        exact app h1 (by rw [Nat.zero_add]; exact h4)
      · cases h3
    · cases h
  obtain ⟨l2, h2⟩ := settled_take hl k
  exact (settled_mach (Mach.start hq) h2).mem

/-- From the plain runs to the machine's. -/
theorem mem_of_plain {rs rs' : List R} {B D B' D' : List Op} (h : calm rs B D = true) (h' : calm rs' B' D' = true)
    (hm : MemIn (B' ++ D') (B ++ D)) :
    ∃ f, Mono f ∧ f 0 = 0 ∧ ∀ s : Backend.St, s.Quiet → ∀ i, (runOps ((B' ++ D').take i) s).mem = (runOps ((B ++ D).take (f i)) s).mem := by
  obtain ⟨f, m1, z1, e1⟩ := hm
  exact ⟨f, m1, z1, fun s hq i => by rw [calm_mem h' hq, calm_mem h hq, e1]⟩

/-- The new order of a checked block takes memory through states of the old one, in their order. -/
theorem ordOk_mem (b : Blk) (h : ordOk b.B b.tail b.ks = true) :
    ∃ f, Mono f ∧ f 0 = 0 ∧ ∀ s : Backend.St, s.Quiet → ∀ i, (runOps (b.ys.take i) s).mem = (runOps (b.xs.take (f i)) s).mem := by
  obtain ⟨B, tail, pl, kc, ks⟩ := b
  cases ks with
  | nil => exact ⟨fun i => i, fun _ _ h => h, rfl, fun _ _ _ => rfl⟩
  | cons k ks =>
    have keep : ∀ (l r : List Op), order (k :: ks) B = some (l, r) →
        (r.all isNop && Nat.beq l.length B.length && calm tail.crds B tail.data && calm tail.crds l tail.data && keeps tail.crds tail.data) = true →
        ∃ f, Mono f ∧ f 0 = 0 ∧ ∀ s : Backend.St, s.Quiet → ∀ i, (runOps ((l ++ tail.data).take i) s).mem = (runOps ((B ++ tail.data).take (f i)) s).mem := by
      intro l r ho h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := h
      exact mem_of_plain h3 h4 ((order_mem ho).append (Nat.eq_of_beq_eq_true h2) (order_same ho h1) _)
    cases tail with
    | ctl c d1 d2 =>
      simp only [ordOk] at h
      split at h
      · rename_i l r ho
        have hm : moved B (.ctl c d1 d2) (k :: ks) =
            (l.take B.length, .ctl c ((l.drop B.length).headD .nop) (((l.drop B.length).drop 1).headD .nop)) := by
          simp only [moved, ho]
        rw [hm] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨⟨⟨-, h2⟩, h3⟩, -⟩, h5⟩, -⟩, -⟩ := h
        have h2 := Nat.eq_of_beq_eq_true h2
        obtain ⟨e1, e2, he⟩ : ∃ e1 e2, l.drop B.length = [e1, e2] := by
          have hl : (l.drop B.length).length = 2 := by rw [List.length_drop]; omega
          match l.drop B.length, hl with
          | [e1, e2], _ => exact ⟨e1, e2, rfl⟩
        rw [he] at hm h5
        simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero] at hm h5
        have hl : l = l.take B.length ++ [e1, e2] := by rw [← he, List.take_append_drop]
        have := mem_of_plain h3 h5 (((MemIn.gapOut _ _).trans (hl ▸ order_mem ho)).trans (MemIn.gapIn _ _))
        show ∃ f, Mono f ∧ f 0 = 0 ∧ ∀ s : Backend.St, s.Quiet → ∀ i, (runOps (((moved B (.ctl c d1 d2) (k :: ks)).1 ++ (moved B (.ctl c d1 d2) (k :: ks)).2.data).take i) s).mem = _
        rw [hm]; exact this
      · cases h
    | fall =>
      simp only [ordOk] at h
      split at h
      · rename_i l r ho
        have hm : moved B .fall (k :: ks) = (l, .fall) := by simp only [moved, ho]
        show ∃ f, Mono f ∧ f 0 = 0 ∧ ∀ s : Backend.St, s.Quiet → ∀ i, (runOps (((moved B .fall (k :: ks)).1 ++ (moved B .fall (k :: ks)).2.data).take i) s).mem = _
        rw [hm]; exact keep l r ho h
      · cases h
    | call name =>
      simp only [ordOk] at h
      split at h
      · rename_i l r ho
        have hm : moved B (.call name) (k :: ks) = (l, .call name) := by simp only [moved, ho]
        show ∃ f, Mono f ∧ f 0 = 0 ∧ ∀ s : Backend.St, s.Quiet → ∀ i, (runOps (((moved B (.call name) (k :: ks)).1 ++ (moved B (.call name) (k :: ks)).2.data).take i) s).mem = _
        rw [hm]; exact keep l r ho h
      · cases h
    | lp c =>
      simp only [ordOk] at h
      split at h
      · rename_i l r ho
        have hm : moved B (.lp c) (k :: ks) = (l, .lp c) := by simp only [moved, ho]
        show ∃ f, Mono f ∧ f 0 = 0 ∧ ∀ s : Backend.St, s.Quiet → ∀ i, (runOps (((moved B (.lp c) (k :: ks)).1 ++ (moved B (.lp c) (k :: ks)).2.data).take i) s).mem = _
        rw [hm]; exact keep l r ho h
      · cases h

/-- **For a block that the certificate's check accepts**, in its own order or a new one: memory before bundle `n` is memory in the
original before op `f n`, and later bundles have later ops. `f` belongs to the block; it is the same for every start. -/
theorem _root_.Vspa.Pack.BlockCheck.Blk.mem_order {b : Blk} (h : b.check = true) :
    ∃ f, Mono f ∧ f 0 = 0 ∧ (∀ n, f n ≤ b.xs.length) ∧
      ∀ s : Backend.St, s.Quiet → ∀ n, (runBuns b.pos b.ys n s).mem = (runOps (b.xs.take (f n)) s).mem := by
  have ho : ordOk b.B b.tail b.ks = true := by
    simp only [Blk.check, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1
  have g := b.good_of_check h
  obtain ⟨f, m1, z1, e1⟩ := ordOk_mem b ho
  have z0 : opsBefore b.pos b.ys.length 0 = 0 := by simp [opsBefore]
  refine ⟨fun n => min (f (opsBefore b.pos b.ys.length n)) b.xs.length, fun i j hij => ?_, by simp only [z0, z1, Nat.zero_min],
    fun n => Nat.min_le_right _ _, fun s hq n => ?_⟩
  · have := m1 _ _ (opsBefore_mono (p := b.pos) b.ys.length hij)
    dsimp only; omega
  · rw [block_mem b.pos s hq b.ys g.straight g.mono g.view n, e1 s hq]
    dsimp only
    rcases Nat.le_total (f (opsBefore b.pos b.ys.length n)) b.xs.length with h | h
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right h, List.take_of_length_le h, List.take_length]

end Vspa.Pack.MemOrder
