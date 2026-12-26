/-
Words that need more registers than `g0`–`g7` (docs/BACKEND.md): the bootstrap backend
spills to temporaries below `rsp` (`X64.antt` `in_order`, `spill`, `reload`). Here a spill goes
to an address register: `mv aS, gK` is seen by the next op and `mv gK, aS` too (Scalar.lean
header), so a spill costs two ops and no memory, and the code of a word still stores nothing.

Slots, in order: `a9`, `a8`, `a7`, `a6`, `a11`. They are caller-saved in NXP's ABI (`a0`–`a11`),
apart from `a0`–`a5` (pointer arguments of a C call, §8.6) and `a10` (the address temporary of
loads and stores). A word lives within one command, so no slot outlives a call.

When the right operand of a binary operator does not fit above the left one, the right operand is
computed first, parked in a slot, the left one computed in the same registers, the right one
fetched into the register above it. Words have no side effects (loads only), so the order does
not change the value.
-/
import VspaModel.Backend.CommandsProofs

namespace Vspa.Backend

/-- Spill slot `u` (`u < 5`). -/
def slotA (u : Nat) : A := ⟨[9, 8, 7, 6, 11].getD u 11, by
  rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ 5 ≤ u) with h | h | h | h | h | h <;>
    simp [h, List.getD] <;> (try simp [List.getElem?_eq_none (by simp; omega : 5 ≤ u)])⟩

/-- The registers the spilling code of `e` at depth `k` uses: `g k … g (top − 1)`. -/
def topS : Expr → Nat → Nat
  | .number _, k => k + 1
  | .frame _, k => k + 1
  | .load _ a, k => max (topS a k) (k + 2)
  | .unary _ a, k => topS a k
  | .binary _ a b, k =>
    let plain := max (max (topS a k) (topS b (k + 1))) (k + 3)
    if plain ≤ 8 then plain else max (max (topS b k) (topS a k)) (k + 3)

/-- Whether the binary word `a op b` at depth `k` spills its right operand. -/
def spills (a b : Expr) (k : Nat) : Bool := 8 < max (max (topS a k) (topS b (k + 1))) (k + 3)

/-- The slots the spilling code of `e` uses from slot `t`: `t … slotsS − 1`. -/
def slotsS : Expr → Nat → Nat → Nat
  | .number _, _, t => t
  | .frame _, _, t => t
  | .load _ a, k, t => slotsS a k t
  | .unary _ a, k, t => slotsS a k t
  | .binary _ a b, k, t =>
    if spills a b k then max (max (slotsS b k t) (slotsS a k (t + 1))) (t + 1)
    else max (slotsS a k t) (slotsS b (k + 1) t)

/-- Code that leaves the value of `e` in `g k`, spilling to slots from `t` on. -/
def intoS : Expr → Nat → Nat → List Op
  | .number v, k, _ => [.mvi (wr k) v]
  | .frame off, k, _ => [.fromSp (wr k), .alui .sl (wr k) (wr k) 1#32,
                         .alui .sub (wr k) (wr k) (BitVec.ofNat 32 off)]
  | .load w a, k, t => intoS a k t ++ selLoad w (wr k) (wr k) (wr (k + 1)) ta
  | .unary op a, k, t => intoS a k t ++ selUnary op (wr k) (wr k)
  | .binary op a b, k, t =>
    if spills a b k then
      intoS b k t ++ [.toA (slotA t) (wr k)] ++ intoS a k (t + 1) ++ [.fromA (wr (k + 1)) (slotA t)] ++
        selBinary op (wr k) (wr k) (wr (k + 1)) (wr (k + 2))
    else
      intoS a k t ++ intoS b (k + 1) t ++ selBinary op (wr k) (wr k) (wr (k + 1)) (wr (k + 2))

theorem topS_ge (e : Expr) (k : Nat) : k + 1 ≤ topS e k := by
  induction e generalizing k with
  | number => simp [topS]
  | frame => simp [topS]
  | load w a ih => simp [topS]; omega
  | unary o a ih => simp [topS]; exact ih k
  | binary o a b iha ihb => simp only [topS]; split <;> omega

/-- With room for three registers, every word fits in `g0`–`g7`. -/
theorem topS_le (e : Expr) (k : Nat) (hk : k ≤ 5) : topS e k ≤ 8 := by
  induction e generalizing k with
  | number => simp [topS]; omega
  | frame => simp [topS]; omega
  | load w a ih => simp only [topS]; exact Nat.max_le.mpr ⟨ih k hk, by omega⟩
  | unary o a ih => simp [topS]; exact ih k hk
  | binary o a b iha ihb =>
    simp only [topS]; split
    · assumption
    · have := iha k hk; have := ihb k hk; omega

theorem slotsS_ge (e : Expr) (k t : Nat) : t ≤ slotsS e k t := by
  induction e generalizing k t with
  | number => simp [slotsS]
  | frame => simp [slotsS]
  | load w a ih => simp [slotsS]; exact ih k t
  | unary o a ih => simp [slotsS]; exact ih k t
  | binary o a b iha ihb =>
    simp only [slotsS]; split
    · have := ihb k t; omega
    · have := iha k t; omega

/-! ## What the code touches -/

/-- A slot from `t` up to (not including) `hi`. -/
def InSlots (t hi : Nat) (x : A) : Prop := ∃ u, t ≤ u ∧ u < hi ∧ x = slotA u

/-- An op of spilling word code: straight, no store, no `sp` move, writes `a10` or a slot in
`[t, th)` and a `g` register in `[lo, hi)`. -/
def OpInS (lo hi t th : Nat) (op : Op) : Prop :=
  op.straight ∧ op.stores = false ∧ op.movesSp = false ∧
    (∀ x, op.dstA = some x → x = ta ∨ InSlots t th x) ∧ (∀ r, op.dst = some r → lo ≤ r.val ∧ r.val < hi)

theorem opInS_mono {lo hi t th lo' hi' t' th' : Nat} {op : Op} (h : OpInS lo hi t th op)
    (h1 : lo' ≤ lo) (h2 : hi ≤ hi') (h3 : t' ≤ t) (h4 : th ≤ th') : OpInS lo' hi' t' th' op := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨a, b, c, fun x hx => ?_, fun r hr => ⟨by have := (e r hr).1; omega, by have := (e r hr).2; omega⟩⟩
  rcases d x hx with h | ⟨u, hu1, hu2, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨u, by omega, by omega, rfl⟩

theorem sel_opInS {ta' : A} {d tmp : G} {op : Op} (lo hi t th : Nat) (h : SelIn ta' d tmp op)
    (hta : ta' = ta) (hd : lo ≤ d.val ∧ d.val < hi) (ht : lo ≤ tmp.val ∧ tmp.val < hi) :
    OpInS lo hi t th op := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, fun x hx => Or.inl ((h4 x hx).trans hta), fun r hr => ?_⟩
  rcases h5 r hr with rfl | rfl <;> assumption

theorem intoS_in (e : Expr) (k t : Nat) (h : topS e k ≤ 12) :
    ∀ op ∈ intoS e k t, OpInS k (topS e k) t (slotsS e k t) op := by
  induction e generalizing k t with
  | number v =>
    simp [intoS, OpInS, Op.straight, Op.stores, Op.movesSp, Op.dstA, Op.dst, topS] at h ⊢
    rw [wr_val k (by omega)]; omega
  | frame off =>
    simp [intoS, OpInS, Op.straight, Op.stores, Op.movesSp, Op.dstA, Op.dst, topS] at h ⊢
    rw [wr_val k (by omega)]; omega
  | load w a ih =>
    simp only [topS] at h
    intro op hop
    simp only [intoS, List.mem_append] at hop
    rcases hop with hop | hop
    · exact opInS_mono (ih k t (by omega) op hop) (Nat.le_refl _) (by simp only [topS]; omega)
        (Nat.le_refl _) (by simp [slotsS])
    · exact sel_opInS _ _ _ _ (selLoad_in w _ _ _ _ op hop) rfl
        (by rw [wr_val k (by omega)]; simp only [topS]; omega)
        (by rw [wr_val (k + 1) (by omega)]; simp only [topS]; omega)
  | unary o a ih =>
    simp only [topS] at h
    intro op hop
    simp only [intoS, List.mem_append] at hop
    have := topS_ge a k
    rcases hop with hop | hop
    · simpa [topS, slotsS] using ih k t h op hop
    · exact sel_opInS _ _ _ _ (selUnary_in o _ _ (wr k) ta op hop) rfl
        (by rw [wr_val k (by omega)]; simp [topS]; omega)
        (by rw [wr_val k (by omega)]; simp [topS]; omega)
  | binary o a b iha ihb =>
    have ha1 := topS_ge a k
    have hb1 := topS_ge b k
    have hb2 := topS_ge b (k + 1)
    intro op hop
    by_cases hs : spills a b k = true
    · have hT : topS (.binary o a b) k = max (max (topS b k) (topS a k)) (k + 3) := by
        simp only [topS]; simp only [spills, decide_eq_true_eq] at hs; rw [if_neg (by omega)]
      have hS : slotsS (.binary o a b) k t =
          max (max (slotsS b k t) (slotsS a k (t + 1))) (t + 1) := by simp [slotsS, hs]
      rw [hT] at h ⊢; rw [hS]
      have hsa := slotsS_ge a k (t + 1)
      have hsb := slotsS_ge b k t
      simp only [intoS, hs, if_true, List.mem_append, List.mem_singleton] at hop
      rcases hop with (((hop | rfl) | hop) | rfl) | hop
      · exact opInS_mono (ihb k t (by omega) op hop) (Nat.le_refl _) (by omega) (Nat.le_refl _)
          (by omega)
      · refine ⟨rfl, rfl, rfl, fun x hx => Or.inr ⟨t, Nat.le_refl _, by omega, ?_⟩, ?_⟩
        · simp [Op.dstA] at hx; exact hx.symm
        · simp [Op.dst]
      · exact opInS_mono (iha k (t + 1) (by omega) op hop) (Nat.le_refl _) (by omega) (by omega)
          (by omega)
      · refine ⟨rfl, rfl, rfl, fun x hx => by simp [Op.dstA] at hx, fun r hr => ?_⟩
        simp [Op.dst] at hr; subst hr; rw [wr_val _ (by omega)]; omega
      · exact sel_opInS _ _ _ _ (selBinary_in o _ _ _ _ ta op hop) rfl
          (by rw [wr_val k (by omega)]; omega) (by rw [wr_val (k + 2) (by omega)]; omega)
    · have hs' : spills a b k = false := by simpa using hs
      have hT : topS (.binary o a b) k = max (max (topS a k) (topS b (k + 1))) (k + 3) := by
        simp only [topS]; simp only [spills, decide_eq_false_iff_not] at hs'; rw [if_pos (by omega)]
      have hS : slotsS (.binary o a b) k t = max (slotsS a k t) (slotsS b (k + 1) t) := by
        simp [slotsS, hs']
      rw [hT] at h ⊢; rw [hS]
      simp only [intoS, hs', Bool.false_eq_true, if_false, List.mem_append] at hop
      rcases hop with (hop | hop) | hop
      · exact opInS_mono (iha k t (by omega) op hop) (Nat.le_refl _) (by omega) (Nat.le_refl _)
          (by omega)
      · exact opInS_mono (ihb (k + 1) t (by omega) op hop) (by omega) (by omega) (Nat.le_refl _)
          (by omega)
      · exact sel_opInS _ _ _ _ (selBinary_in o _ _ _ _ ta op hop) rfl
          (by rw [wr_val k (by omega)]; omega) (by rw [wr_val (k + 2) (by omega)]; omega)

/-- What the spilling code of a word leaves alone. -/
theorem intoS_frame (e : Expr) (k t : Nat) (hk : topS e k ≤ 12) (s : St) (hq : s.Quiet) :
    let r := runOps (intoS e k t) s
    (∀ j : G, (j.val < k ∨ topS e k ≤ j.val) → r.g j = s.g j) ∧ r.mem = s.mem ∧ r.sp = s.sp ∧
      (∀ x, x ≠ ta → ¬ InSlots t (slotsS e k t) x → r.a x = s.a x) ∧ Keeps s r := by
  have hin := intoS_in e k t hk
  refine ⟨fun j hj => ?_, ?_, ?_, fun x hx hx' => ?_, ?_⟩
  · refine runOps_g _ _ _ (fun op hop => ⟨(hin op hop).1, fun hd => ?_⟩) (quiet_nopend hq j)
    have := (hin op hop).2.2.2.2 j hd; omega
  · exact runOps_mem _ _ (fun op hop => ⟨(hin op hop).1, (hin op hop).2.1⟩)
  · exact runOps_sp _ _ (fun op hop => ⟨(hin op hop).1, (hin op hop).2.2.1⟩)
  · refine runOps_a _ _ _ (fun op hop => ⟨(hin op hop).1, fun hd => ?_⟩)
    rcases (hin op hop).2.2.2.1 x hd with h | h
    · exact hx h
    · exact hx' h
  · exact runOps_keeps _ _ (fun op hop => (hin op hop).1)

theorem slotA_val (u : Nat) (hu : u < 5) : (slotA u).val = [9, 8, 7, 6, 11][u]'(by simp; omega) := by
  rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem slotA_inj (u u' : Nat) (hu : u < 5) (hu' : u' < 5) (h : slotA u = slotA u') : u = u' := by
  have := congrArg Fin.val h
  rw [slotA_val u hu, slotA_val u' hu'] at this
  rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : u' = 0 ∨ u' = 1 ∨ u' = 2 ∨ u' = 3 ∨ u' = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp_all

theorem slotA_ne_ta (u : Nat) (hu : u < 5) : slotA u ≠ ta := by
  rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with rfl | rfl | rfl | rfl | rfl <;>
    decide

theorem run_toA (x : A) (r : G) (S : St) (hq : S.Quiet) :
    runOps [.toA x r] S = { S with a := upd S.a x (S.g r) } := by
  simp [runOps, step, exec, age_quiet S hq]

theorem run_fromA (d : G) (x : A) (S : St) (hq : S.Quiet) :
    runOps [.fromA d x] S = { S with g := upd S.g d (S.a x) } := by
  simp [runOps, step, exec, age_quiet S hq, St.write]

/-- **The spilling code of a word** leaves its value in `g k` and nothing in flight, for every
word whose registers fit (`topS e k ≤ 8`, always so for `k ≤ 5`, `topS_le`) and whose spills fit
the five slots. -/
theorem intoS_ok (e : Expr) (k t : Nat) (hk : topS e k ≤ 8) (ht : slotsS e k t ≤ 5) (s : St)
    (hq : s.Quiet) (v : Word) (hv : e.eval s.sp s.mem = some v) :
    (runOps (intoS e k t) s).g (wr k) = v ∧ (runOps (intoS e k t) s).Quiet := by
  induction e generalizing k t s v with
  | number w =>
    obtain ⟨hp, hf⟩ := hq
    simp [Expr.eval] at hv; subst hv
    simp [St.Quiet, intoS, into, runOps, step, exec, age, St.write, upd, hp, hf]
  | frame off =>
    obtain ⟨hp, hf⟩ := hq
    simp [Expr.eval] at hv; subst hv
    simp [St.Quiet, intoS, into, runOps, step, exec, age, St.write, upd, hp, hf, Alu.eval,
      Alu.latency]
  | load w a ih =>
    simp only [topS] at hk
    simp only [slotsS] at ht
    simp only [Expr.eval, Option.map_eq_some_iff] at hv
    obtain ⟨p, hp, rfl⟩ := hv
    obtain ⟨hva, hqa⟩ := ih k t (by omega) ht s hq p hp
    have hfa := intoS_frame a k t (by omega) s hq
    simp only [intoS, runOps_append]
    refine ⟨?_, selLoad_quiet _ _ _ _ _ _ hqa⟩
    have hne : wr (k + 1) ≠ wr k := by
      intro h; have := congrArg Fin.val h; rw [wr_val _ (by omega), wr_val _ (by omega)] at this; omega
    cases w with
    | bits8 => rw [load8_ok _ _ _ _ _ hqa hne hne, hva, hfa.2.1]; rfl
    | bits16 => rw [load16_ok _ _ _ _ _ hqa, hva, hfa.2.1]; rfl
    | bits32 => rw [load32_ok _ _ _ _ _ hqa, hva, hfa.2.1]; rfl
  | unary o a ih =>
    simp only [topS] at hk
    simp only [slotsS] at ht
    simp only [Expr.eval, Option.map_eq_some_iff] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    obtain ⟨hva, hqa⟩ := ih k t hk ht s hq x hx
    simp only [intoS, runOps_append]
    exact ⟨by rw [unary_ok _ _ _ _ hqa, hva], selUnary_quiet _ _ _ _ hqa⟩
  | binary o a b iha ihb =>
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨x, hx, y, hy, hv⟩ := hv
    split at hv
    case isFalse => simp at hv
    case isTrue hc =>
    simp only [Option.some.injEq] at hv; subst hv
    have ha1 := topS_ge a k
    have hb1 := topS_ge b k
    have hb2 := topS_ge b (k + 1)
    have hk3 : k + 3 ≤ 8 := by simp only [topS] at hk; split at hk <;> omega
    have hne : wr (k + 2) ≠ wr k := by
      intro h; have := congrArg Fin.val h; rw [wr_val _ (by omega), wr_val _ (by omega)] at this
      omega
    by_cases hs : spills a b k = true
    · have hT : topS (.binary o a b) k = max (max (topS b k) (topS a k)) (k + 3) := by
        simp only [topS]; simp only [spills, decide_eq_true_eq] at hs; rw [if_neg (by omega)]
      have hS : slotsS (.binary o a b) k t =
          max (max (slotsS b k t) (slotsS a k (t + 1))) (t + 1) := by simp [slotsS, hs]
      rw [hT] at hk; rw [hS] at ht
      -- b first, into g k
      obtain ⟨hvb, hqb⟩ := ihb k t (by omega) (by omega) s hq y hy
      have hfb := intoS_frame b k t (by omega) s hq
      let s1 := runOps (intoS b k t) s
      have hq1 : s1.Quiet := hqb
      -- park it in slot t
      let s2 : St := { s1 with a := upd s1.a (slotA t) (s1.g (wr k)) }
      have hq2 : s2.Quiet := hq1
      -- then a, into g k, with the slots above t
      have hx2 : a.eval s2.sp s2.mem = some x := by
        show a.eval s1.sp s1.mem = some x; rw [hfb.2.2.1, hfb.2.1]; exact hx
      obtain ⟨hva, hqa⟩ := iha k (t + 1) (by omega) (by omega) s2 hq2 x hx2
      have hfa := intoS_frame a k (t + 1) (by omega) s2 hq2
      let s3 := runOps (intoS a k (t + 1)) s2
      have hq3 : s3.Quiet := hqa
      have hslot : s3.a (slotA t) = y := by
        show (runOps (intoS a k (t + 1)) s2).a (slotA t) = y
        rw [hfa.2.2.2.1 (slotA t) (slotA_ne_ta t (by omega)) (by
          rintro ⟨u, hu1, hu2, hu3⟩
          have := slotA_inj t u (by omega) (by omega) hu3; omega)]
        show upd s1.a (slotA t) (s1.g (wr k)) (slotA t) = y
        simp only [upd, if_true]; exact hvb
      -- fetch it into g (k+1)
      let s4 : St := { s3 with g := upd s3.g (wr (k + 1)) (s3.a (slotA t)) }
      have hq4 : s4.Quiet := hq3
      have hne1 : wr (k + 1) ≠ wr k := by
        intro h; have := congrArg Fin.val h; rw [wr_val _ (by omega), wr_val _ (by omega)] at this
        omega
      have hx4 : s4.g (wr k) = x := by simp [s4, upd, Ne.symm hne1]; exact hva
      have hy4 : s4.g (wr (k + 1)) = y := by simp [s4, upd, hslot]
      have hcode : intoS (.binary o a b) k t = intoS b k t ++ [.toA (slotA t) (wr k)] ++
          intoS a k (t + 1) ++ [.fromA (wr (k + 1)) (slotA t)] ++
          selBinary o (wr k) (wr k) (wr (k + 1)) (wr (k + 2)) := by simp [intoS, hs]
      have hrun : runOps (intoS (.binary o a b) k t) s =
          runOps (selBinary o (wr k) (wr k) (wr (k + 1)) (wr (k + 2))) s4 := by
        rw [hcode, runOps_append, runOps_append, runOps_append, runOps_append]
        show runOps _ (runOps _ (runOps _ (runOps [.toA (slotA t) (wr k)] s1))) = _
        rw [run_toA _ _ s1 hq1]
        show runOps _ (runOps [.fromA (wr (k + 1)) (slotA t)] s3) = _
        rw [run_fromA _ _ s3 hq3]
      have hcan : CanApply o (s4.g (wr (k + 1))) := by
        rw [hy4]; cases o <;> simp_all [canApplyB, CanApply]
      rw [hrun]
      refine ⟨?_, (binary_quiet _ _ _ _ _ _ hq4).1⟩
      rw [binary_ok _ _ _ _ _ _ hq4 hne hne hcan, hx4, hy4]
    · have hs' : spills a b k = false := by simpa using hs
      have hT : topS (.binary o a b) k = max (max (topS a k) (topS b (k + 1))) (k + 3) := by
        simp only [topS]; simp only [spills, decide_eq_false_iff_not] at hs'; rw [if_pos (by omega)]
      have hS : slotsS (.binary o a b) k t = max (slotsS a k t) (slotsS b (k + 1) t) := by
        simp [slotsS, hs']
      rw [hT] at hk; rw [hS] at ht
      obtain ⟨hva, hqa⟩ := iha k t (by omega) (by omega) s hq x hx
      have hfa := intoS_frame a k t (by omega) s hq
      let s1 := runOps (intoS a k t) s
      have hy1 : b.eval s1.sp s1.mem = some y := by rw [hfa.2.2.1, hfa.2.1]; exact hy
      obtain ⟨hvb, hqb⟩ := ihb (k + 1) t (by omega) (by omega) s1 hqa y hy1
      have hfb := intoS_frame b (k + 1) t (by omega) s1 hqa
      have hk1 : (runOps (intoS b (k + 1) t) s1).g (wr k) = x := by
        rw [hfb.1 (wr k) (Or.inl (by rw [wr_val _ (by omega)]; omega))]; exact hva
      have hcode : intoS (.binary o a b) k t = intoS a k t ++ intoS b (k + 1) t ++
          selBinary o (wr k) (wr k) (wr (k + 1)) (wr (k + 2)) := by simp [intoS, hs']
      rw [hcode, runOps_append, runOps_append]
      have hcan : CanApply o ((runOps (intoS b (k + 1) t) s1).g (wr (k + 1))) := by
        rw [hvb]; cases o <;> simp_all [canApplyB, CanApply]
      refine ⟨?_, (binary_quiet _ _ _ _ _ _ hqb).1⟩
      rw [binary_ok _ _ _ _ _ _ hqb hne hne hcan, hk1, hvb]

end Vspa.Backend
