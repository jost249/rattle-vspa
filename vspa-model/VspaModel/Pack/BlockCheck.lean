/-
A checker for the conditions of `packed_steps` (Pack/BlockRun.lean), proved sound (docs/PACK.md, gap P5 of the list "From the unpacked theorem to the packed image").

A program is a list of blocks (`Blk`): the ops, how the block ends, and the bundle of every op.
`opsOf` is the original, the blocks' ops one after the other; `pbOf` the packed program, with the
bundles the positions give. `pok_of_check`: if `check` accepts the list, `POk` holds, so
`packed_steps` applies. `check` is written to be evaluated by the Lean kernel: registers and
memory are numbers (`code`), and one pass over a block carries the writes so far.
-/
import VspaModel.Pack.BlockRun
import VspaModel.Pack.Reorder
import Lean.Elab.Tactic.ElabTerm

variable [Vspa.Backend.Outs]

namespace Vspa.Pack.BlockCheck
open Vspa.Backend Vspa.Pack.Timed Vspa.Pack.ScalarSound Vspa.Pack.ScalarSim Vspa.Pack.BlockEnd
  Vspa.Pack.BlockRun
open Vspa.Pack.Settled (code code_inj)
open Vspa.Pack.Reorder

/-! ## One block -/

omit [Vspa.Backend.Outs] in
/-- An op writes a resource at one latency only. -/
theorem wrs_lat_unique {op : Op} {r : R} {L L' : Nat} (h : (r, L) ∈ wrs op) (h' : (r, L') ∈ wrs op) :
    L = L' := by
  have hlen := wrs_length op r
  have m : (r, L) ∈ (wrs op).filter fun w => decide (w.1 = r) := by simp [h]
  have m' : (r, L') ∈ (wrs op).filter fun w => decide (w.1 = r) := by simp [h']
  generalize (wrs op).filter (fun w => decide (w.1 = r)) = l at hlen m m'
  match l with
  | [] => cases m
  | [w] =>
    simp only [List.mem_singleton] at m m'
    rw [← m] at m'; exact (Prod.mk.inj m').2.symm
  | _ :: _ :: _ => simp only [List.length_cons] at hlen; omega

/-- A write so far: the resource, and when it is visible in the original and in the packed block. -/
abbrev Wr := Nat × Nat × Nat

/-- The writes of `r` in `ws` are visible at `i` in the original exactly if they are at `p` in the
packed block. -/
def same (ws : List Wr) (i p : Nat) (r : R) : Bool :=
  ws.all fun w => !(Nat.beq w.1 (code r)) || (Nat.ble w.2.1 i == Nat.ble w.2.2 p)

omit [Vspa.Backend.Outs] in
theorem same_spec {ws : List Wr} {i p : Nat} {r : R} (h : same ws i p r = true) {o q : Nat}
    (hw : (code r, o, q) ∈ ws) : o ≤ i ↔ q ≤ p := by
  have := List.all_eq_true.mp h _ hw
  simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, beq_iff_eq] at this
  rw [← Nat.ble_eq, ← Nat.ble_eq, this]

/-- The writes of `r` in `ws` are visible at `p` in the packed block. -/
def there (ws : List Wr) (p : Nat) (r : R) : Bool :=
  ws.all fun w => !(Nat.beq w.1 (code r)) || Nat.ble w.2.2 p

omit [Vspa.Backend.Outs] in
theorem there_spec {ws : List Wr} {p : Nat} {r : R} (h : there ws p r = true) {o q : Nat} (hw : (code r, o, q) ∈ ws) : q ≤ p := by
  have := List.all_eq_true.mp h _ hw
  simpa only [Nat.beq_refl, Bool.not_true, Bool.false_or, Nat.ble_eq] using this

/-- One pass over the ops of a block, each with further reads (what the jump in its place reads)
and its bundle. -/
def scan (n len : Nat) : Nat → List Wr → List (Op × List R × Nat) → Bool
  | _, _, [] => true
  | i, ws, (op, ex, p) :: rest =>
    straight op && (rds op).all (same ws i p) && ex.all (same ws i p) && (now op).all (there ws p) &&
    (wrs op).all (fun w => same ws (i + w.2) (p + w.2) w.1 && Nat.ble (p + w.2) n && Nat.ble (i + w.2) len) &&
    scan n len (i + 1) ((wrs op).map (fun w => (code w.1, i + w.2, p + w.2)) ++ ws) rest

/-- What the pass has checked of op `i`. -/
structure Good (n len : Nat) (l : List (Op × List R × Nat)) (i : Nat) (op : Op) (ex : List R) (p : Nat) :
    Prop where
  straight : straight op = true
  reads : ∀ r, r ∈ rds op ∨ r ∈ ex → ∀ j opj exj pj L, l[j]? = some (opj, exj, pj) → j < i →
    (r, L) ∈ wrs opj → (j + L ≤ i ↔ pj + L ≤ p)
  order : ∀ r L, (r, L) ∈ wrs op → ∀ j opj exj pj Lj, l[j]? = some (opj, exj, pj) → j < i →
    (r, Lj) ∈ wrs opj → (j + Lj ≤ i + L ↔ pj + Lj ≤ p + L)
  lands : ∀ r L, (r, L) ∈ wrs op → p + L ≤ n ∧ i + L ≤ len
  now : ∀ r ∈ now op, ∀ j opj exj pj L, l[j]? = some (opj, exj, pj) → j < i → (r, L) ∈ wrs opj → pj + L ≤ p

omit [Vspa.Backend.Outs] in
theorem scan_spec (n len : Nat) (l : List (Op × List R × Nat)) : ∀ (rest : List (Op × List R × Nat)) (i : Nat)
    (ws : List Wr), l.drop i = rest →
    (∀ j opj exj pj r L, l[j]? = some (opj, exj, pj) → j < i → (r, L) ∈ wrs opj →
      (code r, j + L, pj + L) ∈ ws) →
    scan n len i ws rest = true →
    ∀ k op ex p, i ≤ k → l[k]? = some (op, ex, p) → Good n len l k op ex p := by
  intro rest
  induction rest with
  | nil =>
    intro i ws hd _ _ k op ex p hk hl
    have := List.drop_eq_nil_iff.mp hd
    rw [List.getElem?_eq_none (by omega)] at hl; cases hl
  | cons x rest ih =>
    obtain ⟨op0, ex0, p0⟩ := x
    intro i ws hd hws hs k op ex p hk hl
    simp only [scan, Bool.and_eq_true] at hs
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h6⟩, h4⟩, h5⟩ := hs
    have hi : l[i]? = some (op0, ex0, p0) := by
      have := congrArg (·[0]?) hd; simpa using this
    have h4' : ∀ r L, (r, L) ∈ wrs op0 → same ws (i + L) (p0 + L) r = true ∧ p0 + L ≤ n ∧ i + L ≤ len := by
      intro r L hw
      have := List.all_eq_true.mp h4 _ hw
      simp only [Bool.and_eq_true, Nat.ble_eq] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    rcases Nat.eq_or_lt_of_le hk with rfl | hk
    · rw [hi] at hl
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl, rfl⟩ := hl
      refine ⟨h1, ?_, ?_, fun r L hw => (h4' r L hw).2, fun r hr j opj exj pj L hj hji hw =>
        there_spec (List.all_eq_true.mp h6 r hr) (hws j opj exj pj r L hj hji hw)⟩
      · intro r hr j opj exj pj L hj hji hw
        have hsame : same ws i p0 r = true := by
          rcases hr with hr | hr
          · exact List.all_eq_true.mp h2 r hr
          · exact List.all_eq_true.mp h3 r hr
        exact same_spec hsame (hws j opj exj pj r L hj hji hw)
      · intro r L hw j opj exj pj Lj hj hji hwj
        exact same_spec (h4' r L hw).1 (hws j opj exj pj r Lj hj hji hwj)
    · refine ih (i + 1) _ ?_ ?_ h5 k op ex p hk hl
      · rw [← List.drop_drop, hd]; rfl
      · intro j opj exj pj r L hj hji hw
        rcases Nat.lt_or_ge j i with h | h
        · exact List.mem_append_right _ (hws j opj exj pj r L hj h hw)
        · obtain rfl : j = i := by omega
          rw [hi] at hj
          simp only [Option.some.injEq, Prod.mk.injEq] at hj
          obtain ⟨rfl, rfl, rfl⟩ := hj
          exact List.mem_append_left _ (List.mem_map.mpr ⟨(r, L), hw, rfl⟩)

/-- A block: its ops before the jump or call, how it ends, the bundle of each op of `B`, and the
number of bundles before the jump. `ks` is the new order of the ops of `B` and the two slots
(Pack/Reorder.lean), or empty if they keep their places. -/
structure Blk where
  B : List Op
  tail : Tail
  pl : List Nat
  kc : Nat
  ks : List (Option Nat) := []

/-- The ops that are packed, and their tail. -/
def moved (B : List Op) (tail : Tail) : List (Option Nat) → List Op × Tail
  | [] => (B, tail)
  | k :: ks => match tail with
    | .ctl c d1 d2 => match order (k :: ks) (B ++ [d1, d2]) with
      | some (l, _) => (l.take B.length, .ctl c ((l.drop B.length).headD .nop) (((l.drop B.length).drop 1).headD .nop))
      | none => (B, tail)
    | t => match order (k :: ks) B with
      | some (l, _) => (l, t)
      | none => (B, tail)

def Blk.B' (b : Blk) : List Op := (moved b.B b.tail b.ks).1
def Blk.tail' (b : Blk) : Tail := (moved b.B b.tail b.ks).2

/-- `jmp gR` reads one op earlier than other readers, which the model does not know (Backend/Scalar.lean): in a new
order its operand has to have landed by then. -/
def earlyOk (c : Op) (B : List Op) : Bool :=
  match c with
  | .jmpR r => match Settled.settled 0 [] B with
    | some l => Nat.blt (Settled.look 0 l (code (.g r))) B.length
    | none => false
  | _ => true

/-- The ops of a block in their new order do what they did in the old one. -/
def ordOk (B : List Op) (tail : Tail) : List (Option Nat) → Bool
  | [] => B.all straight && tail.data.all straight
  | k :: ks => match tail with
    | .ctl c d1 d2 => match order (k :: ks) (B ++ [d1, d2]) with
      | some (l, r) => r.all isNop && Nat.beq l.length (B.length + 2) &&
        calm (cRds c) B [.nop, d1, d2] && keeps (cRds c) [.nop, d1, d2] &&
        calm (cRds c) (moved B tail (k :: ks)).1 (moved B tail (k :: ks)).2.data &&
        keeps (cRds c) (moved B tail (k :: ks)).2.data && earlyOk c (moved B tail (k :: ks)).1
      | none => false
    | t => match order (k :: ks) B with
      | some (l, r) => r.all isNop && Nat.beq l.length B.length && calm t.crds B t.data && calm t.crds l t.data && keeps t.crds t.data
      | none => false

def Blk.pos (b : Blk) (j : Nat) : Nat :=
  if j < b.pl.length then b.pl.getD j 0 else b.kc + (j - b.pl.length)

def Blk.ops (b : Blk) : List Op := b.B ++ b.tail.ops
def Blk.xs (b : Blk) : List Op := b.B ++ b.tail.data
def Blk.ys (b : Blk) : List Op := b.B' ++ b.tail'.data
def Blk.n (b : Blk) : Nat := b.kc + b.tail.data.length

/-- The tail for `scan`. -/
def tailItems (kc : Nat) : Tail → List (Op × List R × Nat)
  | .fall => []
  | .ctl c d1 d2 => [(.nop, cRds c, kc), (d1, [], kc + 1), (d2, [], kc + 2)]
  | .call _ => [(.nop, [], kc), (.nop, [], kc + 1), (.nop, [], kc + 2)]
  | .lp c => [(.nop, cRds c, kc)]

def items (B : List Op) (pl : List Nat) : List (Op × List R × Nat) :=
  List.zipWith (fun op p => (op, [], p)) B pl

/-- Non-decreasing and below `kc`. -/
def sorted (kc : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | m, p :: ps => Nat.ble m p && Nat.blt p kc && sorted kc p ps

/-- The block's own ops may be in the bundle of a `loopEnd`: it is a mark there, not an op. A `setLoop` has a bundle of its own. -/
def share : Tail → Nat
  | .lp (.loopEnd _) => 1
  | _ => 0

/-- `jmp gR` reads one bundle earlier than other readers (Backend/Scalar.lean): what writes `gR` has landed a bundle before the
jump, and so has what the block before left. The model does not know the rule, so no theorem on runs needs it. `set.loop gR` is held
to the same. -/
def gapOk (kc : Nat) (l : List (Op × List R × Nat)) : Tail → Bool
  | .ctl (.jmpR r) _ _ | .lp (.setLoop r) => Nat.blt 0 kc && l.all fun (op, _, p) => (wrs op).all fun (r', L) =>
      !Nat.beq (code r') (code (.g r)) || Nat.blt (p + L) kc
  | _ => true

def Blk.check (b : Blk) : Bool :=
  ordOk b.B b.tail b.ks && Nat.beq b.pl.length b.B'.length && Nat.blt 0 b.ops.length && Nat.ble b.n b.ops.length &&
  sorted (b.kc + share b.tail) 0 b.pl && (tailOk b.tail && gapOk b.kc (items b.B' b.pl) b.tail) &&
  scan b.n b.ys.length 0 [] (items b.B' b.pl ++ tailItems b.kc b.tail')

omit [Vspa.Backend.Outs] in
theorem sorted_spec {kc : Nat} : ∀ {l : List Nat} {m : Nat}, sorted kc m l = true →
    (∀ i, i < l.length → m ≤ l.getD i 0 ∧ l.getD i 0 < kc) ∧
    ∀ i j, i ≤ j → j < l.length → l.getD i 0 ≤ l.getD j 0
  | [], _, _ => ⟨fun i h => absurd h (Nat.not_lt_zero i), fun _ j _ h => absurd h (Nat.not_lt_zero j)⟩
  | p :: ps, m, h => by
    simp only [sorted, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨a1, a2⟩ := sorted_spec h3
    constructor
    · intro i hi
      match i with
      | 0 => exact ⟨h1, h2⟩
      | i + 1 =>
        have := a1 i (by simpa using hi)
        rw [List.getD_cons_succ]; exact ⟨by omega, this.2⟩
    · intro i j hij hj
      match i, j with
      | 0, 0 => exact Nat.le_refl _
      | 0, j + 1 => rw [List.getD_cons_succ]; exact (a1 j (by simpa using hj)).1
      | i + 1, j + 1 =>
        rw [List.getD_cons_succ, List.getD_cons_succ]; exact a2 i j (by omega) (by simpa using hj)

omit [Vspa.Backend.Outs] in
theorem items_length (B : List Op) (pl : List Nat) (h : pl.length = B.length) :
    (items B pl).length = B.length := by simp [items, h]

omit [Vspa.Backend.Outs] in
/-- The items of a block: op `i` at bundle `pos i`; only the jump's place has further reads. -/
theorem items_get (b : Blk) (hl : b.pl.length = b.B'.length) (i : Nat) (op : Op) (h : b.ys[i]? = some op) :
    ∃ ex, (items b.B' b.pl ++ tailItems b.kc b.tail')[i]? = some (op, ex, b.pos i) ∧
      (i = b.B'.length → ex = b.tail'.crds) := by
  unfold Blk.ys at h
  by_cases hi : i < b.B'.length
  · rw [List.getElem?_append_left hi] at h
    refine ⟨[], ?_, fun he => by omega⟩
    rw [List.getElem?_append_left (by rw [items_length _ _ hl]; exact hi)]
    unfold items Blk.pos
    rw [if_pos (by omega), List.getElem?_zipWith, h,
      List.getElem?_eq_getElem (l := b.pl) (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (l := b.pl) (by omega)]
    rfl
  · rw [List.getElem?_append_right (by omega)] at h
    rw [List.getElem?_append_right (by rw [items_length _ _ hl]; omega), items_length _ _ hl]
    have hp : b.pos i = b.kc + (i - b.B'.length) := by unfold Blk.pos; rw [if_neg (by omega), hl]
    rw [hp]
    revert h
    generalize hm : i - b.B'.length = m
    cases b.tail' with
    | fall => intro h; simp [Tail.data] at h
    | ctl c d1 d2 =>
      intro h
      match m, hm with
      | 0, _ => simp [Tail.data] at h; subst h; exact ⟨_, rfl, fun _ => rfl⟩
      | 1, _ => simp [Tail.data] at h; subst h; exact ⟨_, rfl, fun he => by omega⟩
      | 2, _ => simp [Tail.data] at h; subst h; exact ⟨_, rfl, fun he => by omega⟩
      | m + 3, _ => simp [Tail.data] at h
    | call name =>
      intro h
      match m, hm with
      | 0, _ => simp [Tail.data] at h; subst h; exact ⟨_, rfl, fun _ => rfl⟩
      | 1, _ => simp [Tail.data] at h; subst h; exact ⟨_, rfl, fun _ => rfl⟩
      | 2, _ => simp [Tail.data] at h; subst h; exact ⟨_, rfl, fun _ => rfl⟩
      | m + 3, _ => simp [Tail.data] at h
    | lp c =>
      intro h
      match m, hm with
      | 0, _ => simp [Tail.data] at h; subst h; exact ⟨_, rfl, fun _ => rfl⟩
      | m + 1, _ => simp [Tail.data] at h

omit [Vspa.Backend.Outs] in
theorem straight_append {a b : List Op} (h1 : a.all straight = true) (h2 : b.all straight = true) :
    ∀ op ∈ a ++ b, straight op = true := fun op ho =>
  (List.mem_append.mp ho).elim (List.all_eq_true.mp h1 op) (List.all_eq_true.mp h2 op)

omit [Vspa.Backend.Outs] in
/-- What `ordOk` gives. -/
theorem Blk.ordOk_spec (b : Blk) (h : ordOk b.B b.tail b.ks = true) : b.B'.length = b.B.length ∧
    b.tail.like b.tail' ∧
    (∀ op ∈ b.xs, straight op = true) ∧ ∀ s : Backend.St, s.Quiet → runOps b.ys s = runOps b.xs s ∧
      ∀ r ∈ b.tail.crds, ScalarSound.get r (runOps b.B' s) = ScalarSound.get r (runOps b.B s) := by
  obtain ⟨B, tail, pl, kc, ks⟩ := b
  cases ks with
  | nil =>
    simp only [ordOk, Bool.and_eq_true] at h
    exact ⟨rfl, Tail.like_refl _, straight_append h.1 h.2, fun s _ => ⟨rfl, fun _ _ => rfl⟩⟩
  | cons k ks =>
    -- a tail that keeps its place
    have keep : ∀ (l r : List Op), order (k :: ks) B = some (l, r) →
        (r.all isNop && Nat.beq l.length B.length && calm tail.crds B tail.data && calm tail.crds l tail.data && keeps tail.crds tail.data) = true →
        l.length = B.length ∧ (∀ op ∈ B ++ tail.data, straight op = true) ∧ ∀ s : Backend.St, s.Quiet →
          runOps (l ++ tail.data) s = runOps (B ++ tail.data) s ∧
          ∀ r ∈ tail.crds, ScalarSound.get r (runOps l s) = ScalarSound.get r (runOps B s) := by
      intro l r ho h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
      refine ⟨Nat.eq_of_beq_eq_true h2, (calm_spec h3).1, fun s hq => ?_⟩
      refine reorder_sound (fun m => ?_) h3 h4 h5 h5 s hq
      rw [plain_append, plain_append, order_same ho h1]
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
        obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩ := h
        have h2 := Nat.eq_of_beq_eq_true h2
        -- the last two ops
        obtain ⟨e1, e2, he⟩ : ∃ e1 e2, l.drop B.length = [e1, e2] := by
          have hl : (l.drop B.length).length = 2 := by rw [List.length_drop]; omega
          match l.drop B.length, hl with
          | [e1, e2], _ => exact ⟨e1, e2, rfl⟩
        rw [he] at hm h5 h6
        simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero] at hm h5 h6
        have hl : l = l.take B.length ++ [e1, e2] := by rw [← he, List.take_append_drop]
        have hp : ∀ m, Settled.plain (l.take B.length ++ [.nop, e1, e2]) m = Settled.plain (B ++ [.nop, d1, d2]) m := by
          intro m; rw [plain_gap, plain_gap, ← hl, order_same ho h1]
        have hs := reorder_sound hp h3 h5 h4 h6
        refine ⟨?_, ?_, (calm_spec h3).1, fun s hq => ⟨?_, fun r hr => ?_⟩⟩
        · show (moved B (.ctl c d1 d2) (k :: ks)).1.length = B.length
          rw [hm, List.length_take]; omega
        · show Tail.like _ (moved B (.ctl c d1 d2) (k :: ks)).2
          rw [hm]; rfl
        · show runOps ((moved B (.ctl c d1 d2) (k :: ks)).1 ++ (moved B (.ctl c d1 d2) (k :: ks)).2.data) s = _
          rw [hm]; exact (hs s hq).1
        · show ScalarSound.get r (runOps (moved B (.ctl c d1 d2) (k :: ks)).1 s) = _
          rw [hm]; exact (hs s hq).2 r hr
      · cases h
    | fall =>
      simp only [ordOk] at h
      split at h
      · rename_i l r ho
        have hm : moved B .fall (k :: ks) = (l, .fall) := by simp only [moved, ho]
        obtain ⟨h1, h2, h3⟩ := keep l r ho h
        refine ⟨?_, ?_, h2, fun s hq => ⟨?_, fun r hr => by cases hr⟩⟩
        · show (moved B .fall (k :: ks)).1.length = B.length
          rw [hm]; exact h1
        · show Tail.like _ (moved B .fall (k :: ks)).2
          rw [hm]; trivial
        · show runOps ((moved B .fall (k :: ks)).1 ++ (moved B .fall (k :: ks)).2.data) s = _
          rw [hm]; exact (h3 s hq).1
      · cases h
    | call name =>
      simp only [ordOk] at h
      split at h
      · rename_i l r ho
        have hm : moved B (.call name) (k :: ks) = (l, .call name) := by simp only [moved, ho]
        obtain ⟨h1, h2, h3⟩ := keep l r ho h
        refine ⟨?_, ?_, h2, fun s hq => ⟨?_, fun r hr => by cases hr⟩⟩
        · show (moved B (.call name) (k :: ks)).1.length = B.length
          rw [hm]; exact h1
        · show Tail.like _ (moved B (.call name) (k :: ks)).2
          rw [hm]; rfl
        · show runOps ((moved B (.call name) (k :: ks)).1 ++ (moved B (.call name) (k :: ks)).2.data) s = _
          rw [hm]; exact (h3 s hq).1
      · cases h
    | lp c =>
      simp only [ordOk] at h
      split at h
      · rename_i l r ho
        have hm : moved B (.lp c) (k :: ks) = (l, .lp c) := by simp only [moved, ho]
        obtain ⟨h1, h2, h3⟩ := keep l r ho h
        refine ⟨?_, ?_, h2, fun s hq => ⟨?_, fun r hr => ?_⟩⟩
        · show (moved B (.lp c) (k :: ks)).1.length = B.length
          rw [hm]; exact h1
        · show Tail.like _ (moved B (.lp c) (k :: ks)).2
          rw [hm]; rfl
        · show runOps ((moved B (.lp c) (k :: ks)).1 ++ (moved B (.lp c) (k :: ks)).2.data) s = _
          rw [hm]; exact (h3 s hq).1
        · show ScalarSound.get r (runOps (moved B (.lp c) (k :: ks)).1 s) = _
          rw [hm]; exact (h3 s hq).2 r hr
      · cases h

omit [Vspa.Backend.Outs] in
/-- The distance to a jump through a register, in bundles. -/
theorem Blk.gap_of_check (b : Blk) (h : b.check = true) (r : G) (d1 d2 : Op) (ht : b.tail = .ctl (.jmpR r) d1 d2) :
    0 < b.kc ∧ ∀ j op L, b.B'[j]? = some op → (.g r, L) ∈ wrs op → b.pos j + L < b.kc := by
  simp only [Blk.check, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨-, hl⟩, -⟩, -⟩, -⟩, -, hg⟩, -⟩ := h
  rw [ht] at hg
  simp only [gapOk, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at hg
  refine ⟨hg.1, fun j op L hj hw => ?_⟩
  have hlt : j < b.B'.length := (List.getElem?_eq_some_iff.mp hj).1
  have hm : (op, [], b.pos j) ∈ items b.B' b.pl := by
    refine List.mem_of_getElem? (i := j) ?_
    unfold items Blk.pos
    rw [if_pos (by omega), List.getElem?_zipWith, hj, List.getElem?_eq_getElem (l := b.pl) (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (l := b.pl) (by omega)]
    rfl
  have := hg.2 _ hm _ hw
  simpa using this

/-- What `Blk.check` gives. -/
structure Blk.Good (b : Blk) : Prop where
  pos_len : 0 < b.ops.length
  n_le : b.n ≤ b.ops.length
  tail : tailOk b.tail = true
  straightO : ∀ op ∈ b.xs, straight op = true
  straight : ∀ op ∈ b.ys, straight op = true
  len' : b.B'.length = b.B.length
  tails : b.tail.like b.tail'
  same : ∀ s : Backend.St, s.Quiet → runOps b.ys s = runOps b.xs s ∧
    ∀ r ∈ b.tail.crds, ScalarSound.get r (runOps b.B' s) = ScalarSound.get r (runOps b.B s)
  mono : ∀ i j, i ≤ j → b.pos i ≤ b.pos j
  below : ∀ j, j < b.B.length → b.pos j < b.kc + share b.tail
  above : ∀ j, b.B.length ≤ j → b.pos j = b.kc + (j - b.B.length)
  view : SameView sem b.ys (fun i => i) b.pos
  lands : Lands b.pos b.ys b.n
  landsO : Lands (fun i => i) b.ys b.ys.length
  ctlRead : ∀ r ∈ b.tail.crds, ∀ j op L,
    b.ys[j]? = some op → (r, L) ∈ wrs op → j < b.B.length → (j + L ≤ b.B.length ↔ b.pos j + L ≤ b.kc)

omit [Vspa.Backend.Outs] in
theorem Blk.good_of_check (b : Blk) (h : b.check = true) : b.Good := by
  simp only [Blk.check, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hsy, hl⟩, h0⟩, hn⟩, hs⟩, ht, -⟩, hsc⟩ := h
  obtain ⟨hlen, hlike, hstO, hsame⟩ := b.ordOk_spec hsy
  obtain ⟨s1, s2⟩ := sorted_spec hs
  have hsh : share b.tail ≤ 1 := by unfold share; split <;> omega
  have hbelow : ∀ j, j < b.B.length → b.pos j < b.kc + share b.tail := fun j hj => by
    unfold Blk.pos; rw [if_pos (by omega)]; exact (s1 j (by omega)).2
  have habove : ∀ j, b.B.length ≤ j → b.pos j = b.kc + (j - b.B.length) := fun j hj => by
    unfold Blk.pos; rw [if_neg (by omega), hl, hlen]
  have hgood := scan_spec b.n b.ys.length _ _ 0 [] rfl (fun j _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero j)) hsc
  have hat : ∀ i op, b.ys[i]? = some op → ∃ ex, BlockCheck.Good b.n b.ys.length
      (items b.B' b.pl ++ tailItems b.kc b.tail') i op ex (b.pos i) ∧
      (i = b.B'.length → ex = b.tail'.crds) := by
    intro i op hi
    obtain ⟨ex, h1, h2⟩ := items_get b hl i op hi
    exact ⟨ex, hgood i op ex _ (Nat.zero_le _) h1, h2⟩
  refine ⟨h0, hn, ht, hstO, ?_, hlen, hlike, hsame, ?_, hbelow, habove, ⟨?_, ?_, fun i opi hi r hr j opj hj hji L hw => ?_⟩, ?_, ?_, ?_⟩
  · intro op hop
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hop
    obtain ⟨ex, hg, -⟩ := hat i op hi
    exact hg.straight
  · intro i j hij
    by_cases hj : j < b.B.length
    · unfold Blk.pos; rw [if_pos (by omega), if_pos (by omega)]; exact s2 i j hij (by omega)
    · rw [habove j (by omega)]
      by_cases hi : i < b.B.length
      · have := hbelow i hi; omega
      · rw [habove i (by omega)]; omega
  · intro i opi hi r hr j opj hj hji L hw
    obtain ⟨ex, hg, -⟩ := hat i opi hi
    obtain ⟨exj, h1, -⟩ := items_get b hl j opj hj
    exact hg.reads r (Or.inl hr) j opj exj _ L h1 hji hw
  · intro r j opj Lj k opk Lk hj hwj hk hwk
    obtain ⟨exj, hgj, -⟩ := hat j opj hj
    obtain ⟨exk, hgk, -⟩ := hat k opk hk
    obtain ⟨xj, ij, -⟩ := items_get b hl j opj hj
    obtain ⟨xk, ik, -⟩ := items_get b hl k opk hk
    rcases Nat.lt_trichotomy j k with h | h | h
    · have := hgk.order r Lk hwk j opj xj _ Lj ij h hwj; omega
    · subst h
      rw [hj] at hk; obtain rfl := Option.some.inj hk
      have hL : Lj = Lk := wrs_lat_unique hwj hwk
      subst hL; omega
    · have := hgj.order r Lj hwj k opk xk _ Lk ik h hwk; omega
  · obtain ⟨ex, hg, -⟩ := hat i opi hi
    obtain ⟨exj, h1, -⟩ := items_get b hl j opj hj
    exact hg.now r hr j opj exj _ L h1 hji hw
  · intro j op r L hj hw
    obtain ⟨_, hg, -⟩ := hat j op hj
    exact (hg.lands r L hw).1
  · intro j op r L hj hw
    obtain ⟨_, hg, -⟩ := hat j op hj
    exact (hg.lands r L hw).2
  · intro r hr j op L hj hw hjB
    have hcr : b.tail'.crds = b.tail.crds := by
      cases ht : b.tail <;> cases ht' : b.tail' <;> rw [ht, ht'] at hlike <;>
        first | exact hlike.elim | rfl | exact congrArg cRds hlike
    have hc : b.ys[b.B'.length]? = some .nop := by
      rw [← hcr] at hr
      unfold Blk.ys; rw [List.getElem?_append_right (Nat.le_refl _)]
      cases ht' : b.tail' <;> rw [ht'] at hr <;> first | cases hr | simp [Tail.data]
    obtain ⟨ex, hg, hex⟩ := hat _ _ hc
    obtain ⟨xj, ij, -⟩ := items_get b hl j op hj
    have := hg.reads r (Or.inr (by rw [hex rfl, hcr]; exact hr)) j op xj _ L ij (by omega) hw
    rw [hlen] at this
    rw [habove _ (Nat.le_refl _), Nat.sub_self, Nat.add_zero] at this
    exact this

/-! ## A program -/

/-- The original: the blocks' ops one after the other. -/
def opsOf (bl : List Blk) : List Op := bl.flatMap Blk.ops

/-- The block that holds index `x`, and where it starts. -/
def locate : List Blk → Nat → Nat → Option (Nat × Blk)
  | [], _, _ => none
  | b :: bl, a, x =>
    if Nat.blt x (a + b.ops.length) then some (a, b) else locate bl (a + b.ops.length) x

/-- Bundle `k` of a block: the ops at that position, the jump or call in its place. -/
def Blk.bundle (b : Blk) (k : Nat) : List Op :=
  match b.tail with
  | .fall => bun b.pos b.ys k
  | .ctl c _ _ => if k = b.kc then [c] else bun b.pos b.ys k
  | .call name => if k = b.kc then [.jsrExt name] else bun b.pos b.ys k
  | .lp c => if k = b.kc then bun b.pos b.ys k ++ [c] else bun b.pos b.ys k

/-- The packed program. -/
def pbOf (bl : List Blk) : PProg where
  bundle x := match locate bl 0 x with
    | some (a, b) => if x - a < b.n then some (b.bundle (x - a)) else none
    | none => none
  next x := match locate bl 0 x with
    | some (a, b) => if x - a + 1 < b.n then x + 1 else a + b.ops.length
    | none => x + 1

def segsOf (bl : List Blk) (x : Nat) : Option (Seg (opsOf bl).toArray (pbOf bl) x) :=
  match locate bl 0 x with
  | some (a, b) => if a = x then some ⟨b.B, b.B', b.tail, b.tail', b.pos, b.n⟩ else none
  | none => none

/-- `x` starts a block. -/
def isStart (bl : List Blk) (x : Nat) : Bool :=
  match locate bl 0 x with
  | some (a, _) => Nat.beq a x
  | none => true

def targetOk (bl : List Blk) : Tail → Bool
  | .ctl (.jmp t) _ _ => isStart bl t
  | .ctl (.jmpc _ t) _ _ => isStart bl t
  | .lp (.loopEnd t) => isStart bl t
  | _ => true

/-- The address of a label the block loads is a block start. -/
def labelOk (bl : List Blk) : Op → Bool
  | .mvLabel _ t => isStart bl t
  | _ => true

/-- **The checker.** -/
def check (bl : List Blk) : Bool :=
  (bl.all Blk.check && bl.all fun b => targetOk bl b.tail) && bl.all fun b => b.ops.all (labelOk bl)

omit [Vspa.Backend.Outs] in
theorem locate_spec : ∀ (bl : List Blk) (a0 x : Nat), a0 ≤ x → (∀ b ∈ bl, 0 < b.ops.length) →
    match locate bl a0 x with
    | none => (opsOf bl)[x - a0]? = none
    | some (a, b) => b ∈ bl ∧ a0 ≤ a ∧ a ≤ x ∧ x < a + b.ops.length ∧
      (∀ i, i < b.ops.length → (opsOf bl)[a - a0 + i]? = b.ops[i]? ∧ locate bl a0 (a + i) = some (a, b)) ∧
      ((opsOf bl)[a - a0 + b.ops.length]? = none ∨ ∃ b', locate bl a0 (a + b.ops.length) = some (a + b.ops.length, b'))
  | [], a0, x, _, _ => by simp [locate, opsOf]
  | b :: bl, a0, x, hx, hpos => by
    have hp := hpos b (by simp)
    have hpos' : ∀ b ∈ bl, 0 < b.ops.length := fun c hc => hpos c (by simp [hc])
    have happ : opsOf (b :: bl) = b.ops ++ opsOf bl := by simp [opsOf]
    have hloc : ∀ y, locate (b :: bl) a0 y =
        if y < a0 + b.ops.length then some (a0, b) else locate bl (a0 + b.ops.length) y := by
      intro y; simp only [locate, Nat.blt_eq]
    rw [hloc x]
    by_cases h : x < a0 + b.ops.length
    · rw [if_pos h]
      refine ⟨by simp, Nat.le_refl _, hx, h, fun i hi => ⟨?_, ?_⟩, ?_⟩
      · rw [happ, Nat.sub_self, Nat.zero_add, List.getElem?_append_left hi]
      · rw [hloc, if_pos (by omega)]
      · rw [Nat.sub_self, Nat.zero_add, happ, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          hloc, if_neg (by omega)]
        cases bl with
        | nil => left; rfl
        | cons b' bl' =>
          right
          have := hpos' b' (by simp)
          exact ⟨b', by simp only [locate, Nat.blt_eq]; rw [if_pos (by omega)]⟩
    · rw [if_neg h]
      have ih := locate_spec bl (a0 + b.ops.length) x (by omega) hpos'
      revert ih
      cases locate bl (a0 + b.ops.length) x with
      | none =>
        intro ih
        show (opsOf (b :: bl))[x - a0]? = none
        rw [happ, List.getElem?_append_right (by omega)]
        rw [show x - a0 - b.ops.length = x - (a0 + b.ops.length) by omega]; exact ih
      | some v =>
        obtain ⟨a, c⟩ := v
        rintro ⟨h1, h2, h3, h4, h5, h6⟩
        have hidx : ∀ i, (opsOf (b :: bl))[a - a0 + i]? = (opsOf bl)[a - (a0 + b.ops.length) + i]? := by
          intro i
          rw [happ, List.getElem?_append_right (by omega)]
          congr 1; omega
        refine ⟨by simp [h1], by omega, h3, h4, fun i hi => ⟨?_, ?_⟩, ?_⟩
        · rw [hidx]; exact (h5 i hi).1
        · rw [hloc, if_neg (by omega)]; exact (h5 i hi).2
        · rw [hidx, hloc, if_neg (by omega)]; exact h6

omit [Vspa.Backend.Outs] in
theorem bd_of_isStart {bl : List Blk} (h : check bl = true) {x : Nat} (hx : isStart bl x = true) :
    Bd (opsOf bl).toArray (segsOf bl) x := by
  simp only [check, Bool.and_eq_true] at h
  have hs := locate_spec bl 0 x (Nat.zero_le _)
    (fun b hb => (b.good_of_check (List.all_eq_true.mp h.1.1 b hb)).pos_len)
  unfold isStart at hx
  unfold Bd segsOf
  revert hs hx
  cases locate bl 0 x with
  | none => intro _ hs; left; simpa using hs
  | some v =>
    obtain ⟨a, b⟩ := v
    intro hx _; right
    have : a = x := by simpa using hx
    simp [this]

omit [Vspa.Backend.Outs] in
/-- Where the original has no op the packed program has no bundle. -/
theorem pbOf_out {bl : List Blk} (h : check bl = true) {x : Nat} (hx : (opsOf bl).toArray[x]? = none) :
    (pbOf bl).bundle x = none := by
  simp only [check, Bool.and_eq_true] at h
  have hs := locate_spec bl 0 x (Nat.zero_le _)
    (fun b hb => (b.good_of_check (List.all_eq_true.mp h.1.1 b hb)).pos_len)
  show (match locate bl 0 x with
    | some (a, b) => if x - a < b.n then some (b.bundle (x - a)) else none
    | none => none) = none
  revert hs
  cases locate bl 0 x with
  | none => intro _; rfl
  | some v =>
    obtain ⟨a, b⟩ := v
    intro hs; exfalso
    obtain ⟨-, -, h1, h2, h3, -⟩ := hs
    have h4 := (h3 (x - a) (by omega)).1
    rw [show a - 0 + (x - a) = x by omega,
      List.getElem?_eq_getElem (l := b.ops) (i := x - a) (by omega)] at h4
    rw [List.getElem?_toArray, h4] at hx; cases hx

omit [Vspa.Backend.Outs] in
/-- **The checker is sound.** -/
theorem pok_of_check (bl : List Blk) (h : check bl = true) :
    POk (opsOf bl).toArray (pbOf bl) (segsOf bl) := by
  have hck := h
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hgood : ∀ b ∈ bl, b.Good := fun b hb => b.good_of_check (List.all_eq_true.mp h1 b hb)
  have hpos : ∀ b ∈ bl, 0 < b.ops.length := fun b hb => (hgood b hb).pos_len
  have hstart : ∀ x, isStart bl x = true → Bd (opsOf bl).toArray (segsOf bl) x :=
    fun x hx => bd_of_isStart hck hx
  -- a block and its facts
  have hseg : ∀ a g, segsOf bl a = some g → ∃ b ∈ bl, locate bl 0 a = some (a, b) ∧
      g = ⟨b.B, b.B', b.tail, b.tail', b.pos, b.n⟩ := by
    intro a g hg
    have hs := locate_spec bl 0 a (Nat.zero_le _) hpos
    unfold segsOf at hg
    revert hs hg
    cases locate bl 0 a with
    | none => intro hg; cases hg
    | some v =>
      obtain ⟨a', b⟩ := v
      intro hg hs
      simp only at hg
      split at hg
      · rename_i he; subst he
        exact ⟨b, hs.1, rfl, (Option.some.inj hg).symm⟩
      · cases hg
  have hfall : ∀ a g, segsOf bl a = some g → Bd (opsOf bl).toArray (segsOf bl) (a + g.len) := by
    intro a g hg
    obtain ⟨b, hb, hloc, rfl⟩ := hseg a g hg
    have hs := locate_spec bl 0 a (Nat.zero_le _) hpos
    rw [hloc] at hs
    obtain ⟨-, -, -, -, -, h6⟩ := hs
    show Bd _ _ (a + b.ops.length)
    rcases h6 with h6 | ⟨b', h6⟩
    · left; simpa using h6
    · right; unfold segsOf; rw [h6]; simp
  refine ⟨?_, ?_, hfall, ?_, ?_, ?_⟩
  · intro a g hg
    obtain ⟨b, hb, hloc, rfl⟩ := hseg a g hg
    have G := hgood b hb
    have hs := locate_spec bl 0 a (Nat.zero_le _) hpos
    rw [hloc] at hs
    obtain ⟨-, -, -, -, h5, -⟩ := hs
    have hlen : (⟨b.B, b.B', b.tail, b.tail', b.pos, b.n⟩ : Seg (opsOf bl).toArray (pbOf bl) a).len = b.ops.length := rfl
    have haddr : ∀ k, k < b.n → (⟨b.B, b.B', b.tail, b.tail', b.pos, b.n⟩ : Seg (opsOf bl).toArray (pbOf bl) a).addr k = a + k := by
      intro k hk; simp [Seg.addr, hk]
    have hbun : ∀ k, k < b.n → (pbOf bl).bundle (a + k) = some (b.bundle k) := by
      intro k hk
      simp only [pbOf]
      rw [(h5 k (by have := G.n_le; omega)).2]
      simp only [show a + k - a = k by omega, hk, if_true]
    have hxl : b.ys.length = b.B.length + b.tail.data.length := by simp [Blk.ys, G.len', Tail.like_data G.tails]
    refine
      { orig := ?_, pos_len := G.pos_len, straightO := G.straightO, straight := G.straight, len' := G.len', tails := G.tails, same := G.same, mono := G.mono, view := G.view,
        lands := G.lands, landsO := G.landsO, within := ?_, next := ?_, bundle := ?_, ctlAt := ?_, lpAt := ?_, tailOk := G.tail, ctlRead := ?_ }
    · intro i hi
      have := (h5 i hi).1
      simp only [Nat.sub_zero] at this
      rw [List.getElem?_toArray]; exact this
    · intro j hj
      have hj : j < b.ys.length := hj
      show b.pos j < b.n
      unfold Blk.n
      by_cases hB : j < b.B.length
      · have := G.below j hB
        have : share b.tail ≤ b.tail.data.length := by cases b.tail <;> simp [share, Tail.data]; split <;> omega
        omega
      · rw [G.above j (by omega)]; omega
    · intro k hk
      have hk : k < b.n := hk
      rw [haddr k hk]
      simp only [pbOf]
      rw [(h5 k (by have := G.n_le; omega)).2]
      simp only [show a + k - a = k by omega]
      by_cases h' : k + 1 < b.n
      · rw [if_pos h']; exact (haddr _ h').symm
      · rw [if_neg h']; simp only [Seg.addr]; rw [if_neg h']; rfl
    · intro k hk hne
      have hk : k < b.n := hk
      refine ⟨b.bundle k, by rw [haddr k hk]; exact hbun k hk, ?_⟩
      have hne : k + b.tail.back ≠ b.n := hne
      have : b.bundle k = bun b.pos b.ys k := by
        unfold Blk.bundle Blk.n at *
        cases htl : b.tail <;> rw [htl] at hne <;> simp only [Tail.data, Tail.back, List.length_cons, List.length_nil] at hne <;>
          first | rfl | (dsimp only; rw [if_neg (by omega)])
      rw [this]; rfl
    · intro c d1 d2 htl
      have htl : b.tail.ops = [c, d1, d2] := htl
      have hn3 : b.n = b.kc + 3 := by
        unfold Blk.n; cases ht : b.tail <;> rw [ht] at htl <;> simp [Tail.ops, Tail.data] at htl ⊢
      have hs0 : share b.tail = 0 := by cases ht : b.tail <;> rw [ht] at htl <;> first | rfl | simp [Tail.ops] at htl
      have hc0 : b.bundle b.kc = [c] := by
        unfold Blk.bundle
        cases ht : b.tail <;> rw [ht] at htl <;> simp only [Tail.ops, List.cons.injEq, reduceCtorEq, and_false] at htl <;>
          simp only [if_true, htl.1]
      have hcn : [c].filter notNop = [c] := by
        have := G.tail
        cases ht : b.tail with
        | fall => rw [ht] at htl; cases htl
        | ctl c' d1 d2 =>
          rw [ht] at htl this
          obtain rfl : c' = c := (List.cons.inj htl).1
          have hc : isCtl c' = true := this
          cases c' <;> first | rfl | exact absurd hc (by decide)
        | call name =>
          rw [ht] at htl
          obtain rfl : Op.jsrExt name = c := (List.cons.inj htl).1
          rfl
        | lp c' => rw [ht] at htl; simp [Tail.ops] at htl
      have hsub : b.n - 3 = b.kc := by omega
      refine ⟨by show 3 ≤ b.n; omega, fun j hj => ?_, fun j hj => ?_, ⟨[c], ?_, hcn⟩, ?_⟩
      · have := G.below j hj; show b.pos j + 3 < b.n; omega
      · have := G.above j hj; show b.n ≤ b.pos j + 3; omega
      · show (pbOf bl).bundle (Seg.addr _ (b.n - 3)) = _
        rw [hsub, haddr _ (by omega), hbun _ (by omega), hc0]
      · show (bun b.pos b.ys (b.n - 3)).filter notNop = []
        rw [hsub, List.filter_eq_nil_iff]
        intro op hop
        unfold bun at hop
        obtain ⟨⟨op', j⟩, hz, rfl⟩ := List.mem_map.mp hop
        obtain ⟨hz1, hz2⟩ := List.mem_filter.mp hz
        have hp : b.pos j = b.kc := of_decide_eq_true hz2
        have hj : j = b.B.length := by
          rcases Nat.lt_or_ge j b.B.length with h | h
          · have := G.below j h; omega
          · have := G.above j h; omega
        have hget := List.mk_mem_zipIdx_iff_getElem?.mp hz1
        rw [hj, ← G.len'] at hget
        unfold Blk.ys at hget
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget
        cases ht : b.tail' <;> rw [ht] at hget <;> simp [Tail.data] at hget <;>
          (subst hget; simp [notNop])
    · intro c htl
      have htl : b.tail = .lp c := htl
      have hn1 : b.n = b.kc + 1 := by unfold Blk.n; rw [htl]; rfl
      have hl : isLp c = true := by have := G.tail; rw [htl] at this; exact this
      refine ⟨fun j hj => ?_, b.bundle b.kc, ?_, ?_⟩
      · have := G.above j hj; show b.n ≤ b.pos j + 1; omega
      · show (pbOf bl).bundle (Seg.addr _ (b.n - 1)) = _
        rw [show b.n - 1 = b.kc by omega, haddr _ (by omega), hbun _ (by omega)]
      · show _ = (bun b.pos b.ys (b.n - 1)).filter notNop ++ [c]
        unfold Blk.bundle
        rw [htl, show b.n - 1 = b.kc by omega]
        simp only [if_true, List.filter_append]
        congr 1
        cases c <;> first | rfl | simp [isLp] at hl
    · intro r hr j op L hj hw hjB
      have hr : r ∈ b.tail.crds := hr
      have := G.ctlRead r hr j op L hj hw hjB
      have hn3 : b.n = b.kc + b.tail.back := by
        unfold Blk.n; cases ht : b.tail <;> rfl
      show _ ↔ b.pos j + L + b.tail.back ≤ b.n
      exact this.trans (by omega)
  · intro a g hg k h0 hk
    obtain ⟨b, hb, hloc, rfl⟩ := hseg a g hg
    have hs := locate_spec bl 0 a (Nat.zero_le _) hpos
    rw [hloc] at hs
    obtain ⟨-, -, -, -, h5, -⟩ := hs
    unfold segsOf
    rw [(h5 k hk).2]
    simp only; rw [if_neg (by omega)]
  · intro a g hg c d1 d2 t htl hc
    obtain ⟨b, hb, hloc, rfl⟩ := hseg a g hg
    have := List.all_eq_true.mp h2 b hb
    have htl : b.tail = .ctl c d1 d2 := htl
    rw [htl] at this
    rcases hc with rfl | ⟨cd, rfl⟩ <;> exact hstart t this
  · intro a g hg t htl
    obtain ⟨b, hb, hloc, rfl⟩ := hseg a g hg
    have := List.all_eq_true.mp h2 b hb
    have htl : b.tail = .lp (.loopEnd t) := htl
    rw [htl] at this
    exact hstart t this
  · intro i d t ho
    rw [List.getElem?_toArray] at ho
    obtain ⟨b, hb, hop⟩ := List.mem_flatMap.mp (List.mem_of_getElem? ho)
    exact hstart t (List.all_eq_true.mp (List.all_eq_true.mp h3 b hb) _ hop)

/-! ## Blocks from positions -/

/-- How the ops after a block's straight-line part end it. -/
def mkTail : List Op → Option Tail
  | [] => some .fall
  | [.jsrExt name, .nop, .nop] => some (.call name)
  | [c, d1, d2] => some (.ctl c d1 d2)
  | [c] => some (.lp c)
  | _ => none

/-- The number of ops that end a block, from those after its straight-line part. -/
def tailLen : List Op → Nat
  | .setLoop _ :: _ | .loopEnd _ :: _ => 1
  | _ => 3

omit [Vspa.Backend.Outs] in
theorem mkTail_ops : ∀ {l : List Op} {t : Tail}, mkTail l = some t → t.ops = l := by
  intro l t h
  unfold mkTail at h
  split at h
  · obtain rfl := Option.some.inj h; rfl
  · obtain rfl := Option.some.inj h; rfl
  · obtain rfl := Option.some.inj h; rfl
  · obtain rfl := Option.some.inj h; rfl
  · cases h

/-- One block of a certificate: the number of ops before the jump, whether a jump or call (with
its two delay ops) ends the block, the bundles before it, the bundle of each op. -/
abbrev Cert := Nat × Bool × Nat × List Nat

/-- The new order of each block's ops, from the first block on; `[]` for a block that keeps its order. -/
abbrev Orders := List (List (Option Nat))

/-- The blocks of `ops`, cut as the certificate says. -/
def mkBlksW : List Cert → Orders → List Op → Option (List Blk)
  | [], _, [] => some []
  | [], _, _ :: _ => none
  | (m, t, kc, pl) :: cs, os, ops =>
    let rest := ops.drop m
    let e := if t then tailLen rest else 0
    match mkTail (rest.take e), mkBlksW cs (os.drop 1) (rest.drop e) with
    | some tl, some bl => some (⟨ops.take m, tl, pl, kc, os.headD []⟩ :: bl)
    | _, _ => none

/-- A packing: the certificate of its blocks, and their new orders. -/
abbrev Packing := List Cert × Orders

/-- A certificate alone: every op keeps its place. -/
instance : Coe (List Cert) Packing := ⟨fun cs => (cs, [])⟩

def mkBlks (cs : Packing) (ops : List Op) : Option (List Blk) := mkBlksW cs.1 cs.2 ops

omit [Vspa.Backend.Outs] in
theorem mkBlksW_ops : ∀ {cs : List Cert} {os : Orders} {ops : List Op} {bl : List Blk},
    mkBlksW cs os ops = some bl → opsOf bl = ops
  | [], _, [], _, h => by obtain rfl := Option.some.inj h; rfl
  | [], _, _ :: _, _, h => by cases h
  | (m, t, kc, pl) :: cs, os, ops, bl, h => by
    simp only [mkBlksW] at h
    split at h
    · rename_i tl bl' h1 h2
      obtain rfl := Option.some.inj h
      have e1 := mkTail_ops h1
      have e2 := mkBlksW_ops h2
      show (ops.take m ++ tl.ops) ++ opsOf bl' = ops
      rw [e1, e2, List.append_assoc, List.take_append_drop, List.take_append_drop]
    · cases h

/-- A certificate for `ops`, checked. -/
def checkCert (cs : Packing) (ops : List Op) : Bool :=
  match mkBlks cs ops with
  | some bl => check bl
  | none => false

omit [Vspa.Backend.Outs] in
/-- **From a checked certificate to `packed_steps`' premises**, for the program `ops`. -/
theorem pok_of_cert {cs : Packing} {ops : List Op} (h : checkCert cs ops = true) :
    ∃ bl, mkBlks cs ops = some bl ∧ opsOf bl = ops ∧ POk (opsOf bl).toArray (pbOf bl) (segsOf bl) := by
  unfold checkCert at h
  split at h
  · rename_i bl hbl; exact ⟨bl, hbl, mkBlksW_ops hbl, pok_of_check bl h⟩
  · cases h

/-- Closes `t = true` with `Eq.refl true`: only the kernel evaluates `t`, in which `lim` stays a
variable (`decide +kernel` takes closed terms only). -/
macro "kernel_true" : tactic => `(tactic| run_tac do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true)))

end Vspa.Pack.BlockCheck
