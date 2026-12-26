/-
From the lines of a kernel to its elements (docs/PROOFS.md, "Line kernels"): what the terms of the common modes are for one half word, and `lines_run` as a run from a label.
-/
import VspaModel.Proofs.LineSound

namespace Vspa.Machine.Lines
open Vspa.Proofs
open Vspa.Arith.Lane (Prec SignMod srcConv wrConv zero one)

theorem port3 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (q : Nat) (hq : q < 3) : P q :=
  match q, hq with | 0, _ => h0 | 1, _ => h1 | 2, _ => h2

theorem rd_straight (q : Nat) (hq : q < 3) (p : Prec) (hp : p ≠ .single) (off : Nat) (ho : off < 64) (w : Nat → Word) (i : Nat) (hi : i < 64) :
    rdVal .straight {} q p off w i = srcConv p ((hw w i).setWidth 32) := by
  rw [← tc_half p hp w i hi]
  unfold rdVal readPort lineHalves
  rw [show off / 64 % 8 = 0 by omega]
  revert q
  refine port3 ?_ rfl rfl
  exact arr_get 64 i hi _

theorem rd_zeros (q : Nat) (hq : q < 3) (p : Prec) (off : Nat) (w : Nat → Word) (i : Nat) (hi : i < 64) : rdVal .zeros {} q p off w i = zero := by
  have h : (Array.replicate nLanes zero)[i]! = zero := by simp [nLanes, hi]
  unfold rdVal readPort
  revert q
  refine port3 ?_ h h
  exact (arr_get 64 i hi _).trans h

theorem rd_real1 (q : Nat) (hq : q < 3) (p : Prec) (off : Nat) (w : Nat → Word) (i : Nat) (hi : i < 64) : rdVal .real1 {} q p off w i = one := by
  have h : (Array.replicate nLanes one)[i]! = one := by simp [nLanes, hi]
  unfold rdVal readPort
  revert q
  refine port3 ?_ h h
  exact (arr_get 64 i hi _).trans h

/-- `srcConv` of a half word, what the AU sees of an element. -/
abbrev rdH (p : Prec) (h : BitVec 16) : BitVec 32 := srcConv p (h.setWidth 32)

/-- `S1hlinecplx`: the pair of lanes `2k`, `2k+1` has the element that `S0hlinecplx` multiplies it with, real part first, each element twice. -/
theorem rd_hline1 (p : Prec) (hp : p ≠ .single) (h : Nat) (hh : h < 2) (w : Nat → Word) (i : Nat) (hi : i < 64) :
    rdVal .hlinecplx {} 1 p (32 * h) w i = rdH p (hw w (2 * (i / 4 + 16 * h) + i % 2)) := by
  unfold rdH
  rw [← tc_half p hp w _ (by omega)]
  unfold rdVal readPort lineHalves
  rw [show 32 * h / 64 % 8 = 0 by omega, show 32 * h % 64 = 32 * h by omega]
  refine (arr_get 64 i hi _).trans ?_
  have : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  have two : h = 0 ∨ h = 1 := by omega
  cases p with
  | single => exact absurd rfl hp
  | half | halfFixed =>
    rcases two with rfl | rfl
    all_goals
      dsimp only
      rcases this with e | e | e | e
      · rw [e, show i % 2 = 0 by omega]; rfl
      · rw [e, show i % 2 = 1 by omega]; rfl
      · rw [e, show i % 2 = 0 by omega]; rfl
      · rw [e, show i % 2 = 1 by omega]; rfl

/-- What `S0conj, S0hlinecplx` make of an element `re`, `im`: four lanes, in pairs for the real and for the imaginary part of the product. -/
def conjLane (re im : BitVec 32) (l : Nat) : BitVec 32 :=
  if l = 0 then re else if l = 1 then im else if l = 2 then im ^^^ 0x80000000#32 else re

theorem rd_hline0_conj (p : Prec) (hp : p ≠ .single) (h : Nat) (hh : h < 2) (w : Nat → Word) (i : Nat) (hi : i < 64) :
    rdVal .hlinecplx { conj := true } 0 p (32 * h) w i = conjLane (rdH p (hw w (2 * (i / 4 + 16 * h)))) (rdH p (hw w (2 * (i / 4 + 16 * h) + 1))) (i % 4) := by
  unfold rdH
  rw [← tc_half p hp w _ (by omega), ← tc_half p hp w _ (by omega)]
  unfold rdVal readPort lineHalves
  rw [show 32 * h / 64 % 8 = 0 by omega, show 32 * h % 64 = 32 * h by omega]
  refine (arr_get 64 i hi _).trans ?_
  refine (congrArg (fun x => SignMod.apply { conj := true } (imagLane .hlinecplx i) x) (arr_get 64 i hi _)).trans ?_
  have twice : ∀ x : BitVec 32, x ^^^ 0x80000000#32 ^^^ 0x80000000#32 = x := fun x => by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  have two : h = 0 ∨ h = 1 := by omega
  cases p with
  | single => exact absurd rfl hp
  | half | halfFixed =>
    rcases two with rfl | rfl
    all_goals
      dsimp only [imagLane]
      rcases this with e | e | e | e
      · rw [e]; rfl
      · rw [e]; exact twice _
      · rw [e]; rfl
      · rw [e]; rfl

/-- `S0conj, S0hlinecplx` in single precision: the 16 elements of the register. -/
theorem rd_hline0_conj1 (w : Nat → Word) (i : Nat) (hi : i < 64) : rdVal .hlinecplx { conj := true } 0 .single 0 w i = conjLane (w (2 * (i / 4))) (w (2 * (i / 4) + 1)) (i % 4) := by
  rw [← tc_single w _ (by omega), ← tc_single w (2 * (i / 4) + 1) (by omega)]
  unfold rdVal readPort lineHalves
  refine (arr_get 64 i hi _).trans ?_
  refine (congrArg (fun x => SignMod.apply { conj := true } (imagLane .hlinecplx i) x) (arr_get 64 i hi _)).trans ?_
  have twice : ∀ x : BitVec 32, x ^^^ 0x80000000#32 ^^^ 0x80000000#32 = x := fun x => by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  dsimp only [imagLane]
  rcases this with e | e | e | e
  · rw [e]; rfl
  · rw [e]; exact twice _
  · rw [e]; rfl
  · rw [e]; rfl

/-- `S1hlinecplx` in single precision: every element twice. -/
theorem rd_hline_s (off : Nat) (ho : off < 64) (w : Nat → Word) (i : Nat) (hi : i < 64) : rdVal .hlinecplx {} 1 .single off w i = w (2 * (i / 4) + i % 2) := by
  rw [← tc_single w _ (by omega)]
  unfold rdVal readPort lineHalves
  rw [show off / 64 % 8 = 0 by omega]
  refine (arr_get 64 i hi _).trans ?_
  have : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  dsimp only
  rcases this with e | e | e | e
  · rw [e, show i % 2 = 0 by omega]; rfl
  · rw [e, show i % 2 = 1 by omega]; rfl
  · rw [e, show i % 2 = 0 by omega]; rfl
  · rw [e, show i % 2 = 1 by omega]; rfl

/-- `S0hword`: half word `k` of the register in all lanes. -/
theorem rd_hword (p : Prec) (hp : p ≠ .single) (k : Nat) (hk : k < 64) (w : Nat → Word) (i : Nat) (hi : i < 64) : rdVal .hword {} 0 p k w i = rdH p (hw w k) := by
  unfold rdH
  rw [← tc_half p hp w k hk]
  have h : ∀ x : Word, (Array.replicate nLanes x)[i]! = x := fun x => by simp [nLanes, hi]
  have hk' : k % 64 % nLanes = k := by unfold nLanes; omega
  unfold rdVal readPort lineHalves
  rw [show k / 64 % 8 = 0 by omega]
  cases p with
  | single => exact absurd rfl hp
  | half => exact ((arr_get 64 i hi _).trans (h _)).trans (congrArg (fun n => (tcOut { vra := ((List.range 256).map w).toArray } .half 0).1[n]!) hk')
  | halfFixed => exact ((arr_get 64 i hi _).trans (h _)).trans (congrArg (fun n => (tcOut { vra := ((List.range 256).map w).toArray } .halfFixed 0).1[n]!) hk')

theorem rd_straight1 (q : Nat) (hq : q < 3) (w : Nat → Word) (i : Nat) (hi : i < 64) : rdVal .straight {} q .single 0 w i = w i := by
  rw [← tc_single w i hi]
  unfold rdVal readPort lineHalves
  revert q
  refine port3 ?_ rfl rfl
  exact arr_get 64 i hi _

/-- What `S0word` makes of a complex element: `S0hlinecplx` without `S0conj`, the same element in all lanes. -/
def pairLane (re im : BitVec 32) (l : Nat) : BitVec 32 :=
  if l = 0 then re else if l = 1 then im ^^^ 0x80000000#32 else if l = 2 then im else re

theorem rd_word (k : Nat) (hk : k < 16) (w : Nat → Word) (i : Nat) (hi : i < 64) :
    rdVal (.perm .cbcast) {} 0 .single (4 * k) w i = pairLane (w (2 * k)) (w (2 * k + 1)) (i % 4) := by
  rw [← tc_single w (2 * k) (by omega), ← tc_single w (2 * k + 1) (by omega)]
  unfold rdVal readPort lineHalves
  rw [show 4 * k / 64 % 8 = 0 by omega, show 4 * k % 64 = 4 * k by omega]
  refine (arr_get 64 i hi _).trans ?_
  refine (arr_get 64 i hi _).trans ?_
  have m : 2 * (4 * k / 4) % nLanes = 2 * k ∧ (2 * (4 * k / 4) + 1) % nLanes = 2 * k + 1 := by unfold nLanes; omega
  have : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  dsimp only
  rcases this with e | e | e | e <;> rw [e]
  · exact congrArg (fun x => (tcOut { vra := ((List.range 256).map w).toArray } .single 0).1[x]!) m.1
  · exact congrArg (fun x => (tcOut { vra := ((List.range 256).map w).toArray } .single 0).1[x]! ^^^ 0x80000000#32) m.2
  · exact congrArg (fun x => (tcOut { vra := ((List.range 256).map w).toArray } .single 0).1[x]!) m.2
  · exact congrArg (fun x => (tcOut { vra := ((List.range 256).map w).toArray } .single 0).1[x]!) m.1

/-- `S1cplx1`: a one for each pair of lanes. -/
theorem rd_cplx1 (p : Prec) (off : Nat) (w : Nat → Word) (i : Nat) (hi : i < 64) : rdVal (.perm .cplx1S1) {} 1 p off w i = if i % 2 = 0 then one else zero := by
  unfold rdVal readPort
  refine (arr_get 64 i hi _).trans ?_
  have : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases this with e | e <;> simp [e]

/-- `wantW` for a shape whose lines are all of one form. -/
theorem wantW_one (e : Env) (sh : Shape) (ho : sh.outs = []) (i j : Nat) : wantW e sh i j = if j < 16 then sh.want.1.val e i j else sh.want.2.val e i (j - 16) := by
  have : sh.many = false := by unfold Shape.many; rw [ho]; simp
  unfold wantW; rw [this]; rfl

/-- A result in single precision, written by `wr.straight`. -/
theorem want_straight1 (e : Env) (sh : Shape) (v : Tm) (h : sh.want = (.wr .straight .single 0 v, .wr .straight .single 1 v)) (i j : Nat) (hj : j < 32) (ho : sh.outs = [] := by rfl) : wantW e sh i j = v.val e i j := by
  rw [wantW_one e sh ho]
  rw [h]
  dsimp only [Tm.val, wrVal]
  split <;> rw [if_pos rfl]
  · rw [Nat.mul_zero, Nat.zero_add]
  · rw [show 16 * 1 + (j - 16) = j by omega]

/-- A `cmad` in single precision, written by `wr.hlinecplx` in both halves. -/
theorem want_single (e : Env) (sh : Shape) (v : Tm) (h : sh.want = (.wr .hlinecplx .single 0 v, .wr .hlinecplx .single 1 v)) (i j : Nat) (hj : j < 32) (ho : sh.outs = [] := by rfl) :
    wantW e sh i j = v.val e i (2 * j) := by
  rw [wantW_one e sh ho]
  rw [h]
  dsimp only [Tm.val, wrVal]
  split <;> rw [if_pos rfl]
  · rw [Nat.mul_zero, Nat.zero_add]
  · rw [show 16 * 1 + (j - 16) = j by omega]

/-! ## The two halves of one line -/

/-- Line `k` of buffer `b` as `rd` finds it. -/
theorem join_ld (e : Env) (t : Int) (b : Nat) (k : Int) (x y : Nat → Word) (j : Nat) (hj : j < 32) :
    join ((Tm.ld b k 0).val e t) ((Tm.ld b k 1).val e t) x y j = e b (t + k).toNat j := by
  unfold join
  split
  · show e b _ (16 * 0 + j) = _; rw [Nat.mul_zero, Nat.zero_add]
  · show e b _ (16 * 1 + (j - 16)) = _; rw [show 16 * 1 + (j - 16) = j by omega]

/-- Line `k` of a buffer that stays, as `rd` finds it. -/
theorem join_fix (e : Env) (t : Int) (b k : Nat) (x y : Nat → Word) (j : Nat) (hj : j < 32) : join ((Tm.fix b k 0).val e t) ((Tm.fix b k 1).val e t) x y j = e b k j := by
  unfold join
  split
  · show e b _ (16 * 0 + j) = _; rw [Nat.mul_zero, Nat.zero_add]
  · show e b _ (16 * 1 + (j - 16)) = _; rw [show 16 * 1 + (j - 16) = j by omega]

theorem hw_congr (x y : Nat → Word) (h : ∀ j, j < 32 → x j = y j) (i : Nat) (hi : i < 64) : hw x i = hw y i := by
  unfold hw; rw [h (i / 2) (by omega)]

/-- `wr.straight` from both halves of a result, as one line. -/
theorem want_straight (e : Env) (sh : Shape) (p : Prec) (hp : p ≠ .single) (v : Tm) (h : sh.want = (.wr .straight p 0 v, .wr .straight p 1 v)) (i j : Nat) (hj : j < 32) (ho : sh.outs = [] := by rfl) :
    wantW e sh i j = mergeHalves (conv p (v.val e i (2 * j))) (conv p (v.val e i (2 * j + 1))) := by
  rw [wantW_one e sh ho]
  rw [h]
  dsimp only [Tm.val, wrVal]
  rw [if_neg hp]
  split
  · rw [Nat.mul_zero, Nat.zero_add]
  · rw [show 16 * 1 + (j - 16) = j by omega]

/-- `wr.hlinecplx` of a `cmad` for the lower and one for the upper half of a line. -/
theorem want_hline (e : Env) (sh : Shape) (p : Prec) (hp : p ≠ .single) (v : Nat → Tm) (h : sh.want = (.wr .hlinecplx p 0 (v 0), .wr .hlinecplx p 0 (v 1))) (i j : Nat) (hj : j < 32) (ho : sh.outs = [] := by rfl) :
    wantW e sh i j = mergeHalves (conv p ((v (j / 16)).val e i (4 * (j % 16)))) (conv p ((v (j / 16)).val e i (4 * (j % 16) + 2))) := by
  rw [wantW_one e sh ho]
  rw [h]
  dsimp only [Tm.val, wrVal]
  rw [if_neg hp]
  split
  · rw [show j / 16 = 0 by omega, show 2 * (2 * j) = 4 * (j % 16) by omega, show 2 * (2 * j + 1) = 4 * (j % 16) + 2 by omega]
  · rw [show j / 16 = 1 by omega, show 2 * (2 * (j - 16)) = 4 * (j % 16) by omega, show 2 * (2 * (j - 16) + 1) = 4 * (j % 16) + 2 by omega]

/-! ## From a label -/

theorem env_word (s : St) (sh : Shape) (b : Nat) (bf : Buf) (h : sh.bufs[b]? = some bf) (i w : Nat) (hb : b ≠ accB := by decide) : env s sh b i w = s.memWord ((s.reg bf.ptr).toNat / 2 + 32 * i + w) := by
  unfold env Env.withSum lineEnv; rw [if_neg hb, h]; rfl

/-- The sum behind `n` lines: one more step on the one before. -/
theorem env_sum_succ (s : St) (sh : Shape) (x : Tm) (h : sh.sum = some x) (n : Nat) :
    env s sh accB (n + 1) = x.val (fun b i => if b = accB then env s sh accB n else lineEnv s sh b i) n := by
  unfold env Env.withSum
  rw [if_pos rfl, if_pos rfl, h]; rfl

theorem env_sum_zero (s : St) (sh : Shape) (h : sh.sum.isSome = true) : env s sh accB 0 = fun _ => Vspa.Arith.Lane.zero := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  unfold env Env.withSum
  rw [if_pos rfl, hx]; rfl

/-- `lines_run`, for a call at a label. The clobber list is that of the shape. -/
theorem run_lines (p : MProg) (q : Walk.Plan) (sh : Shape) (entry : String) (pc : Nat) (hl : p.labels.lookup entry = some pc) (hc : accepts p.code p.loopEnd q pc sh = true)
    (s : St) (hs : Fresh s) (ha : AuReady s) (m : Nat) (hm : CountOk s q m) (room : Room s sh m) (cA cG : List Nat) (hcl : ∀ r ∈ sh.clob, (if r.isA then cA else cG).contains r.n = true) :
    ∃ t, run p entry s = .ok t ∧
      (∀ g, g < 32 * sh.lines m → t.memWord ((s.reg sh.out).toNat / 2 + g) = wantW (env s sh) sh (sh.at m (g / 32)) (g % 32)) ∧
      (∀ w, (w < (s.reg sh.out).toNat / 2 ∨ (s.reg sh.out).toNat / 2 + 32 * sh.lines m ≤ w) → t.memWord w = s.memWord w) ∧
      kept cA 20 t.a = kept cA 20 s.a ∧ kept cG 12 t.g = kept cG 12 s.g ∧ t.sload = [] ∧ t.halted = true ∧ t.fault = none ∧ AuRest t := by
  obtain ⟨k, t, tk, t1, t2, t3, t4, t5, t6, t7, t8⟩ := lines_run p q sh { s with pc := pc } ⟨hs.1, hs.2, hs.3, hs.4, hs.5, hs.6, hs.7, hs.8, hs.9, hs.10, hs.11⟩ ⟨ha.1, ha.2, ha.3, ha.4, ha.5⟩ hc m
    ⟨hm.reg, hm.pos, hm.le⟩ ⟨room.out, room.bufs⟩
  have keep : ∀ r : Reg, (if r.isA then cA else cG).contains r.n = false → t.reg r = s.reg r := fun r hr => t8 r (by
    cases hx : sh.clob.contains r with
    | false => rfl
    | true => rw [hcl r (List.contains_iff_mem.mp hx)] at hr; cases hr)
  refine ⟨t, ?_, fun g hg => ?_, fun w hw => t7 w (fun k => ?_), ?_, ?_, t4, t2, t3, t5⟩
  · rw [run_eq p entry s pc hl, show 10_000_000 = k + ((9999999 - k) + 1) by omega, runFuel_of_steps t1]
    exact runFuel_halted p _ t t2 t3
  · have := t6 (g / 32) (g % 32) (by omega) (Nat.mod_lt _ (by decide))
    rw [show (s.reg sh.out).toNat / 2 + g = (s.reg sh.out).toNat / 2 + 32 * (g / 32) + g % 32 by omega]
    exact this
  · have : (s.reg sh.out).toNat / 2 ≤ w ∧ w < (s.reg sh.out).toNat / 2 + 32 * sh.lines m := k
    omega
  · unfold kept
    refine List.map_congr_left fun i hi => ?_
    simp only [List.mem_filter, Bool.not_eq_true'] at hi
    exact keep ⟨true, i⟩ hi.2
  · unfold kept
    refine List.map_congr_left fun i hi => ?_
    simp only [List.mem_filter, Bool.not_eq_true'] at hi
    exact keep ⟨false, i⟩ hi.2

end Vspa.Machine.Lines
