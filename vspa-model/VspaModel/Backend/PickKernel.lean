/-
Kernels that put half-words into another order (docs/PROOFS.md, "Line kernels"): each half-word of the output is one of the input, where a minus zero (0x8000) becomes 0x0000 and everything else is kept.
The text gets it with factors 1 and 0: `S1r2c_re0` and `S1r2c_im0` spread half a line over a whole one and leave the lanes between at zero, and masks take some lanes only.
`ev` follows a term lane by lane and says which half-word is left. The kernel's file says the order (`Pick.idx`), and Lean runs the comparison (`Pick.ok`).
-/
import VspaModel.Backend.Formula
import VspaModel.Arith.LaneLemmas

namespace Vspa.Backend.Pick
open Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs
open Vspa.Arith (Canonical)
open Vspa.Arith.Lane (Prec SignMod srcConv wrConv rmad zero one)

/-! ## Factors 0 and 1 -/

/-- A half-word in half_fixed, as the arithmetic unit reads it. -/
abbrev raw (h : BitVec 16) : Word := srcConv .halfFixed (h.setWidth 32)
/-- One times this and zero: the same number, and zero without a sign. -/
def cp (h : BitVec 16) : Word := rmad one (raw h) zero
/-- What is stored of it. -/
def clean (h : BitVec 16) : BitVec 16 := conv .halfFixed (cp h)

theorem canonical_zero : Canonical 0#32 := by
  have := Arith.canonical_mk_zero false
  rwa [show Arith.F32.mk false 0 0 = 0#32 by decide] at this

theorem raw_canonical (h : BitVec 16) : Canonical (raw h) := Arith.ldHfx_canonical _

theorem cp_eq (h : BitVec 16) : cp h = Arith.zcanon (raw h) := by
  show Arith.sadd Arith.Cfg.manual 0#32 (Arith.smul Arith.Cfg.manual 0x3f800000#32 (raw h)) = _
  rw [Arith.smul_comm, Arith.smul_one _ (raw_canonical h), Arith.sadd_posZero _ (raw_canonical h).2]
  rfl

theorem cp_canonical (h : BitVec 16) : Canonical (cp h) := by
  rw [cp_eq]; unfold Arith.zcanon
  split
  · exact canonical_zero
  · exact raw_canonical h

/-- `clean` is the identity but for 0x8000. -/
theorem clean_eq (h : BitVec 16) : clean h = if h = 0x8000#16 then 0#16 else h := by
  unfold clean
  rw [cp_eq]
  have key : ∀ x : BitVec 16, conv .halfFixed (raw x) = x := fun x => by
    have := Arith.Lane.halfFixed_roundtrip x
    rw [show rmad (srcConv .halfFixed (x.setWidth 32)) one 0x80000000#32 = Arith.sadd Arith.Cfg.manual 0x80000000#32 (Arith.smul Arith.Cfg.manual (raw x) 0x3f800000#32) from rfl,
      Arith.smul_one _ (raw_canonical x), Arith.sadd_negZero _ (raw_canonical x)] at this
    unfold conv
    rw [this]; ext i hi; simp [hi]
  by_cases e : Arith.F32.expField (raw h) = 0
  · have z : raw h = Arith.F32.mk (Arith.F32.neg (raw h)) 0 0 := by
      conv => lhs; rw [← Arith.F32.mk_fields (raw h)]
      rw [e, (raw_canonical h).1 e]
    rw [Arith.zcanon, if_pos e]
    have k := key h
    rw [z] at k
    cases hn : Arith.F32.neg (raw h) <;> rw [hn] at k
    · have : h = 0#16 := k.symm.trans (by decide)
      subst this; decide
    · have : h = 0x8000#16 := k.symm.trans (by decide)
      subst this; decide
  · rw [Arith.zcanon, if_neg e, key, if_neg]
    rintro rfl
    exact e (by decide)

/-- A number that a zero can be added to: a canonical one, and no minus zero. -/
def Plain (p : Word) : Prop := Canonical p ∧ (Arith.F32.expField p = 0 → p = 0#32)

theorem cp_plain (h : BitVec 16) : Plain (cp h) := ⟨cp_canonical h, by
  rw [cp_eq]; unfold Arith.zcanon
  split
  · exact fun _ => rfl
  · exact fun h => absurd h ‹_›⟩

theorem zero_plain : Plain zero := ⟨canonical_zero, fun _ => rfl⟩

/-- Zero times a half-word adds nothing. -/
theorem zero_mul_add (h : BitVec 16) {p : Word} (hp : Plain p) : rmad zero (raw h) p = p := by
  show Arith.sadd Arith.Cfg.manual p (Arith.smul Arith.Cfg.manual 0#32 (raw h)) = _
  rw [Arith.smul_comm, Arith.smul_posZero, Arith.sadd_comm, Arith.sadd_zero_left _ _ hp.1]
  split
  · rename_i e
    rw [hp.2 e]
    generalize Arith.F32.neg (raw h) = b
    cases b <;> decide
  · rfl

/-! ## The modes -/

/-- Half-word `j` of a register in precision `p`. -/
abbrev raw' (p : Prec) (w : Nat → Word) (j : Nat) : Word := srcConv p ((hw w j).setWidth 32)

theorem rd_abs (p : Prec) (hp : p ≠ .single) (off : Nat) (ho : off < 64) (w : Nat → Word) (i : Nat) (hi : i < 64) :
    rdVal .straight { abs := true } 0 p off w i = srcConv p ((hw w i).setWidth 32) &&& 0x7fffffff#32 := by
  rw [← tc_half p hp w i hi]
  unfold rdVal readPort lineHalves
  rw [show off / 64 % 8 = 0 by omega]
  exact arr_get 64 i hi _

theorem rd_perm1 (k : PermKind) (hk : k ≠ .interp2nc) (p : Prec) (hp : p ≠ .single) (off : Nat) (ho : off < 64) (w : Nat → Word) (i : Nat) (hi : i < 64) :
    (k = .r2c → rdVal (.perm k) {} 1 p off w i = raw' p w (i / 2 + 32 * (off / 32))) ∧
    (k = .r2cRe0 → rdVal (.perm k) {} 1 p off w i = if i % 2 = 0 then zero else raw' p w (i / 2 + 32 * (off / 32))) ∧
    (k = .r2cIm0 → rdVal (.perm k) {} 1 p off w i = if i % 2 = 1 then zero else raw' p w (i / 2 + 32 * (off / 32))) := by
  have m : (i / 2 + 32 * (off / 32)) % nLanes = i / 2 + 32 * (off / 32) := by unfold nLanes; omega
  have tc := tc_half p hp w (i / 2 + 32 * (off / 32)) (by omega)
  have h2 : i % 2 = 0 ∨ i % 2 = 1 := by omega
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  all_goals
    unfold raw'
    rw [← tc]
    unfold rdVal readPort lineHalves
    rw [show off / 64 % 8 = 0 by omega, show off % 64 = off by omega]
    refine (arr_get 64 i hi _).trans ?_
    cases p with
    | single => exact absurd rfl hp
    | half | halfFixed =>
      have g : ∀ q, (tcOut { vra := ((List.range 256).map w).toArray } q 0).1[(i / 2 + 32 * (off / 32)) % nLanes]! = (tcOut { vra := ((List.range 256).map w).toArray } q 0).1[i / 2 + 32 * (off / 32)]! :=
        fun q => by rw [m]
      first
      | exact g .half
      | exact g .halfFixed
      | (rcases h2 with e | e <;> dsimp only <;> rw [e] <;> first | rfl | exact g .half | exact g .halfFixed)

/-- What a source lane takes: a constant, or half-word `j` of the register, with the sign modifiers of S0. -/
inductive Src where
  | const (x : Word)
  | at (j : Nat) (s : SignMod)

def port0 (m : SMode) (q off i : Nat) : Option Src :=
  match m, q with
  | .zeros, _ => some (.const zero)
  | .real1, _ => some (.const one)
  | .perm .cplx1S0, 0 => some (.const (if i % 4 = 0 ∨ i % 4 = 3 then one else zero))
  | .perm .cplx1S1, 1 => some (.const (if i % 2 = 0 then one else zero))
  | .perm .cplx1S2, 2 => some (.const (if i % 4 = 0 then one else zero))
  | .straight, _ => some (.at i {})
  | .perm .r2c, 1 => some (.at (i / 2 + 32 * (off / 32)) {})
  | .perm .r2cRe0, 1 => some (if i % 2 = 0 then .const zero else .at (i / 2 + 32 * (off / 32)) {})
  | .perm .r2cIm0, 1 => some (if i % 2 = 1 then .const zero else .at (i / 2 + 32 * (off / 32)) {})
  | _, _ => none

def port (m : SMode) (s : SignMod) (q off i : Nat) : Option Src :=
  if s = {} then port0 m q off i else
  if q = 0 ∧ s.conj = false then (port0 m q off i).map fun
    | .const x => .const (s.apply false x)
    | .at j _ => .at j s
  else none

def Src.Is (p : Prec) (w : Nat → Word) (x : Word) : Src → Prop
  | .const c => x = c
  | .at j s => j < 64 ∧ x = s.apply false (raw' p w j)

theorem port0_ok {m : SMode} {q off i : Nat} {r : Src} (h : port0 m q off i = some r) (hq : q < 3) (p : Prec) (hp : p ≠ .single) (ho : off < 64) (w : Nat → Word) (hi : i < 64) :
    r.Is p w (rdVal m {} q p off w i) := by
  unfold port0 at h
  split at h
  · cases h; exact rd_zeros q hq p off w i hi
  · cases h; exact rd_real1 q hq p off w i hi
  · cases h
    show rdVal _ _ _ _ _ _ _ = _
    unfold rdVal readPort
    refine (arr_get 64 i hi _).trans ((congrArg (fun x => SignMod.apply {} (imagLane (.perm .cplx1S0) i) x) (arr_get 64 i hi _)).trans ?_)
    have : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases this with e | e | e | e <;> simp [e, SignMod.apply]
  · cases h; exact rd_cplx1 p off w i hi
  · cases h
    show rdVal _ _ _ _ _ _ _ = _
    unfold rdVal readPort
    refine (arr_get 64 i hi _).trans ?_
    have : i % 4 = 0 ∨ i % 4 ≠ 0 := by omega
    rcases this with e | e <;> simp [e]
  · cases h; exact ⟨hi, rd_straight q hq p hp off ho w i hi⟩
  · cases h; exact ⟨by omega, (rd_perm1 .r2c (by decide) p hp off ho w i hi).1 rfl⟩
  · have := (rd_perm1 .r2cRe0 (by decide) p hp off ho w i hi).2.1 rfl
    cases h
    split <;> rename_i e <;> rw [this]
    · exact if_pos e
    · exact ⟨by omega, if_neg e⟩
  · have := (rd_perm1 .r2cIm0 (by decide) p hp off ho w i hi).2.2 rfl
    cases h
    split <;> rename_i e <;> rw [this]
    · exact if_pos e
    · exact ⟨by omega, if_neg e⟩
  · cases h

/-- The sign modifiers come behind the mode. -/
theorem rd_sign (m : SMode) (s : SignMod) (p : Prec) (off : Nat) (w : Nat → Word) (i : Nat) (hi : i < 64) (hs : s.conj = false) {r : Src} (h : port0 m 0 off i = some r) :
    rdVal m s 0 p off w i = s.apply false (rdVal m {} 0 p off w i) := by
  have a : ∀ b x, s.apply b x = s.apply false x := fun b x => by unfold SignMod.apply; rw [hs]; rfl
  unfold port0 at h
  split at h
  all_goals first
    | cases h
    | (rename_i hq; cases hq)
    | skip
  all_goals
    unfold rdVal readPort
    refine (arr_get 64 i hi _).trans ((a _ _).trans (congrArg (s.apply false) ?_))
    exact (arr_get 64 i hi _).symm

theorem port_ok {m : SMode} {s : SignMod} {q off i : Nat} {r : Src} (h : port m s q off i = some r) (hq : q < 3) (p : Prec) (hp : p ≠ .single) (ho : off < 64) (w : Nat → Word) (hi : i < 64) :
    r.Is p w (rdVal m s q p off w i) := by
  unfold port at h
  split at h
  · rename_i e; subst e; exact port0_ok h hq p hp ho w hi
  · split at h
    · rename_i e
      obtain ⟨rfl, e⟩ := e
      cases h0 : port0 m 0 off i with
      | none => rw [h0] at h; cases h
      | some r0 =>
        have k := port0_ok h0 hq p hp ho w hi
        rw [h0] at h
        have g := rd_sign m s p off w i hi e h0
        cases r0 with
        | const x => cases h; exact g.trans (congrArg _ k)
        | «at» j s' =>
          cases h
          refine ⟨k.1, g.trans (congrArg _ (k.2.trans ?_))⟩
          have : s' = {} := by
            unfold port0 at h0
            split at h0 <;> first | cases h0 <;> rfl | (split at h0 <;> cases h0 <;> rfl)
          subst this; rfl
    · cases h

/-! ## A term, lane by lane -/

/-- What a place of a term holds. The first two and the last are half-words of half a register, the others lanes; `b`, `k`, `i`: half-word `i` of line `k` of input `b`. -/
inductive Val where
  | half (x : BitVec 16)
  | inp (b : Nat) (k : Int) (i : Nat)
  | word (x : Word)
  | raw (b : Nat) (k : Int) (i : Nat)
  | cp (b : Nat) (k : Int) (i : Nat)
  | clean (b : Nat) (k : Int) (i : Nat)
  deriving DecidableEq

def Val.Is (e : Env) (t : Int) (f : Nat → Word) (n : Nat) : Val → Prop
  | .half x => hw f n = x
  | .inp b k i => hw f n = hw (e b (t + k).toNat) i
  | .word x => f n = x
  | .raw b k i => f n = Pick.raw (hw (e b (t + k).toNat) i)
  | .cp b k i => f n = Pick.cp (hw (e b (t + k).toNat) i)
  | .clean b k i => hw f n = Pick.clean (hw (e b (t + k).toNat) i)

/-- It is a half-word of half a register. -/
def Val.isHalf : Val → Bool
  | .half _ | .inp _ _ _ | .clean _ _ _ => true
  | _ => false

theorem Val.Is.to {e : Env} {t : Int} {f g : Nat → Word} {n m : Nat} {v : Val} (h : v.Is e t g m) (k : v.isHalf = true) (hh : hw f n = hw g m) : v.Is e t f n := by
  cases v <;> first | exact hh.trans h | cases k

/-- One lane of `rmad`: constants, or a half-word with a factor 1 or 0. -/
def mad : Val → Val → Val → Option Val
  | .word a, .word b, .word c => some (.word (rmad a b c))
  | .word a, .raw b k i, .word c => if c = zero then (if a = one then some (.cp b k i) else if a = zero then some (.word zero) else none) else none
  | .word a, .raw _ _ _, .cp b k i => if a = zero then some (.cp b k i) else none
  | .word a, .word b, .cp d k i => if a = zero ∧ b = one ∨ a = one ∧ b = zero ∨ a = zero ∧ b = zero then some (.cp d k i) else none
  | _, _, _ => none

/-- What `x` holds at place `n`: half-word `n` of 32, or lane `n` of 64. `tb b k i`: what is known of the lines that are the same in all rounds. -/
def ev (tb : Nat → Nat → Nat → Option (BitVec 16)) : Tm → Nat → Option Val
  | .nil, _ => some (.half 0#16)
  | .ld b k h, n => if n < 32 then some (.inp b k (32 * h + n)) else none
  | .fix b k h, n => if n < 32 then (tb b k (32 * h + n)).map .half else none
  | .win k r0 r1 r2 r3 q, n =>
    let w := (16 * q + n / 2 + k) % 64
    let j := 2 * (w % 16) + n % 2
    if n < 32 then (if w < 16 then ev tb r0 j else if w < 32 then ev tb r1 j else if w < 48 then ev tb r2 j else ev tb r3 j).filter Val.isHalf else none
  | .wr m p h v, n =>
    if n < 32 ∧ h < 2 ∧ p ≠ .single then
      match m with
      | .straight | .hlinecplx => match ev tb v (if m = .straight then 32 * h + n else 2 * n) with
        | some (.word x) => some (.half (conv p x))
        | some (.cp b k i) => if p = .halfFixed then some (.clean b k i) else none
        | _ => none
      | _ => none
    else none
  | .rd m s q p off r0 r1 _ _, n =>
    if n < 64 ∧ off < 64 ∧ q < 3 ∧ p ≠ .single then
      match port m s q off n with
      | some (.const x) => some (.word x)
      | some (.at j sg) => match if j < 32 then ev tb r0 j else ev tb r1 (j - 32) with
        | some (.half x) => some (.word (sg.apply false (srcConv p (x.setWidth 32))))
        | some (.inp b k i) => if sg = {} ∧ p = .halfFixed then some (.raw b k i) else none
        | _ => none
      | none => none
    else none
  | .au .rmad x y z, n => match ev tb x n, ev tb y n, ev tb z n with
    | some a, some b, some c => mad a b c
    | _, _, _ => none
  | _, _ => none

theorem hw_join (a b c d : Nat → Word) (j : Nat) (hj : j < 64) : hw (join a b c d) j = if j < 32 then hw a j else hw b (j - 32) := by
  by_cases h : j < 32
  · rw [if_pos h]; unfold hw
    rw [show join a b c d (j / 2) = a (j / 2) by unfold join; rw [if_pos (by omega)]]
  · rw [if_neg h]; unfold hw
    rw [show join a b c d (j / 2) = b (j / 2 - 16) by unfold join; rw [if_neg (by omega), if_pos (by omega)],
      show (j - 32) % 2 = j % 2 by omega, show (j - 32) / 2 = j / 2 - 16 by omega]

theorem hw_merge (a b : Nat → BitVec 16) (n : Nat) : hw (fun j => mergeHalves (a j) (b j)) n = if n % 2 = 0 then a (n / 2) else b (n / 2) := by
  unfold hw
  dsimp only
  have : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases this with e | e
  · rw [if_pos (by simp [e]), if_pos e, mergeHalves_lo]
  · rw [if_neg (by simp [e]), if_neg (by omega), mergeHalves_hi]

theorem no_mul_add {a b p : Word} (h : Arith.smul Arith.Cfg.manual a b = 0#32) (hp : Plain p) : rmad a b p = p := by
  show Arith.sadd Arith.Cfg.manual p (Arith.smul Arith.Cfg.manual a b) = _
  rw [h, Arith.sadd_comm, Arith.sadd_posZero _ hp.1.2]
  split
  · rename_i e; exact (hp.2 e).symm
  · rfl

theorem mad_ok {e : Env} {t : Int} {x y z : Nat → Word} {n : Nat} {a b c r : Val} (h : mad a b c = some r) (ha : a.Is e t x n) (hb : b.Is e t y n) (hc : c.Is e t z n) :
    r.Is e t (fun i => rmad (x i) (y i) (z i)) n := by
  unfold mad at h
  split at h
  · cases h; show rmad _ _ _ = _; rw [show x n = _ from ha, show y n = _ from hb, show z n = _ from hc]
  · split at h
    · rename_i hz
      split at h
      · rename_i h1
        cases h; show rmad _ _ _ = _
        rw [show x n = _ from ha, show y n = _ from hb, show z n = _ from hc, hz, h1]; rfl
      · split at h
        · rename_i h1
          cases h; show rmad _ _ _ = _
          rw [show x n = _ from ha, show y n = _ from hb, show z n = _ from hc, hz, h1]; exact zero_mul_add _ zero_plain
        · cases h
    · cases h
  · split at h
    · rename_i h1
      cases h; show rmad _ _ _ = _
      rw [show x n = _ from ha, show y n = _ from hb, show z n = _ from hc, h1]; exact zero_mul_add _ (cp_plain _)
    · cases h
  · split at h
    · rename_i h1
      cases h; show rmad _ _ _ = _
      rw [show x n = _ from ha, show y n = _ from hb, show z n = _ from hc]
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> exact no_mul_add (by decide) (cp_plain _)
    · cases h
  · cases h

/-- **What `ev` says is so.** -/
theorem ev_ok {tb : Nat → Nat → Nat → Option (BitVec 16)} {e : Env} (H : ∀ b k i x, tb b k i = some x → hw (e b k) i = x) (t : Int) : ∀ (x : Tm) (n : Nat) (r : Val), ev tb x n = some r → r.Is e t (x.val e t) n
  | .nil, n, r, h => by
    unfold ev at h; cases h
    show hw (fun _ => 0#32) n = 0#16
    unfold hw; simp
  | .ld b k h', n, r, h => by
    unfold ev at h
    split at h
    · cases h
      show hw (fun j => e b (t + k).toNat (16 * h' + j)) n = hw (e b (t + k).toNat) (32 * h' + n)
      unfold hw
      rw [show (32 * h' + n) % 2 = n % 2 by omega, show (32 * h' + n) / 2 = 16 * h' + n / 2 by omega]
    · cases h
  | .fix b k h', n, r, h => by
    unfold ev at h
    split at h
    · cases hx : tb b k (32 * h' + n) with
      | none => rw [hx] at h; cases h
      | some x =>
        rw [hx] at h; cases h
        refine Eq.trans ?_ (H _ _ _ _ hx)
        show hw (fun j => e b k (16 * h' + j)) n = hw (e b k) (32 * h' + n)
        unfold hw
        rw [show (32 * h' + n) % 2 = n % 2 by omega, show (32 * h' + n) / 2 = 16 * h' + n / 2 by omega]
    · cases h
  | .win k r0 r1 r2 r3 q, n, r, h => by
    unfold ev at h
    dsimp only at h
    split at h
    · obtain ⟨h, k'⟩ := Option.filter_eq_some_iff.1 h
      generalize hw' : (16 * q + n / 2 + k) % 64 = w at h
      have lt : w < 64 := by omega
      have go : ∀ (x : Tm) (o : Nat), (∀ n r, ev tb x n = some r → r.Is e t (x.val e t) n) → o + w % 16 = w → (∀ y, o ≤ y → y < o + 16 → join (r0.val e t) (r1.val e t) (r2.val e t) (r3.val e t) y = x.val e t (y - o)) →
          ev tb x (2 * (w % 16) + n % 2) = some r → r.Is e t ((Tm.win k r0 r1 r2 r3 q).val e t) n := by
        intro x o ih ho hx h
        rw [ho.symm] at hw'
        refine (ih _ _ h).to k' ?_
        show hw (fun j => join _ _ _ _ ((16 * q + j + k) % 64)) n = _
        unfold hw
        dsimp only
        rw [hw', hx _ (by omega) (by omega), show o + w % 16 - o = (2 * (w % 16) + n % 2) / 2 by omega, show (2 * (w % 16) + n % 2) % 2 = n % 2 by omega]
      split at h
      · exact go r0 0 (fun n r => ev_ok H t r0 n r) (by omega) (fun y _ _ => by unfold join; rw [if_pos (by omega)]; rfl) h
      · split at h
        · exact go r1 16 (fun n r => ev_ok H t r1 n r) (by omega) (fun y _ _ => by unfold join; rw [if_neg (by omega), if_pos (by omega)]) h
        · split at h
          · exact go r2 32 (fun n r => ev_ok H t r2 n r) (by omega) (fun y _ _ => by unfold join; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]) h
          · exact go r3 48 (fun n r => ev_ok H t r3 n r) (by omega) (fun y _ _ => by unfold join; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]) h
    · cases h
  | .wr m p h' v, n, r, h => by
    unfold ev at h
    split at h
    · rename_i hc
      obtain ⟨c1, c2, c3⟩ := hc
      have go : ∀ l, (∀ f, hw (wrVal m p h' f) n = conv p (f l)) → ∀ r : Val, (match ev tb v l with
          | some (Val.word x) => some (Val.half (conv p x)) | some (Val.cp b k i) => if p = .halfFixed then some (Val.clean b k i) else none | _ => none) = some r → Val.Is e t (wrVal m p h' (v.val e t)) n r := by
        intro l hl r h
        split at h
        · rename_i x hx
          cases h
          exact (hl _).trans (congrArg _ (ev_ok H t v l _ hx))
        · rename_i b k i hx
          split at h
          · rename_i hp
            cases h
            refine (hl _).trans ?_
            rw [show v.val e t l = _ from ev_ok H t v l _ hx, hp]; rfl
          · cases h
        · cases h
      cases m with
      | fft => cases h
      | straight =>
        refine go (32 * h' + n) (fun f => ?_) r h
        unfold wrVal
        dsimp only
        simp only [if_neg c3]
        rw [hw_merge]
        split <;> congr 2 <;> omega
      | hlinecplx =>
        refine go (2 * n) (fun f => ?_) r h
        unfold wrVal
        dsimp only
        simp only [if_neg c3]
        rw [hw_merge]
        split <;> congr 2 <;> omega
    · cases h
  | .rd m s q p off r0 r1 r2 r3, n, r, h => by
    unfold ev at h
    split at h
    · rename_i hc
      obtain ⟨c1, c2, c3, c4⟩ := hc
      have P := fun r hr => port_ok (r := r) (m := m) (s := s) (q := q) (off := off) (i := n) hr c3 p c4 c2 (join (r0.val e t) (r1.val e t) (r2.val e t) (r3.val e t)) c1
      split at h
      · rename_i x hx
        cases h; exact P _ hx
      · rename_i j sg hx
        obtain ⟨j1, j2⟩ := P _ hx
        have S : ∀ v, (if j < 32 then ev tb r0 j else ev tb r1 (j - 32)) = some v → (∀ y, v ≠ .word y) → (∀ b k i, v ≠ .raw b k i) → (∀ b k i, v ≠ .cp b k i) →
            v.Is e t (join (r0.val e t) (r1.val e t) (r2.val e t) (r3.val e t)) j := by
          intro v hv h1 h2 h3
          have hh := hw_join (r0.val e t) (r1.val e t) (r2.val e t) (r3.val e t) j j1
          have : v.Is e t (if j < 32 then r0.val e t else r1.val e t) (if j < 32 then j else j - 32) := by
            split at hv <;> rename_i hj
            · rw [if_pos hj, if_pos hj]; exact ev_ok H t r0 _ _ hv
            · rw [if_neg hj, if_neg hj]; exact ev_ok H t r1 _ _ hv
          have hh : hw (join (r0.val e t) (r1.val e t) (r2.val e t) (r3.val e t)) j = hw (if j < 32 then r0.val e t else r1.val e t) (if j < 32 then j else j - 32) := by
            rw [hh]; split <;> rfl
          cases v with
          | word y => exact absurd rfl (h1 y)
          | raw b k i => exact absurd rfl (h2 b k i)
          | cp b k i => exact absurd rfl (h3 b k i)
          | half | inp | clean => exact hh.trans this
        split at h
        · rename_i x hx'
          cases h
          have := S _ hx' (by intros; nofun) (by intros; nofun) (by intros; nofun)
          refine Eq.trans j2 ?_
          unfold raw'
          rw [show hw _ j = x from this]
        · rename_i b k i hx'
          split at h
          · rename_i hc
            cases h
            have := S _ hx' (by intros; nofun) (by intros; nofun) (by intros; nofun)
            refine Eq.trans j2 ?_
            rw [hc.1, hc.2]
            unfold raw'
            rw [show hw _ j = _ from this]; rfl
          · cases h
        · cases h
      · cases h
    · cases h
  | .au .rmad x y z, n, r, h => by
    unfold ev at h
    split at h
    · rename_i a b c ha hb hc
      exact mad_ok h (ev_ok H t x n _ ha) (ev_ok H t y n _ hb) (ev_ok H t z n _ hc)
    · cases h
  | .au .cmad _ _ _, n, r, h => by unfold ev at h; cases h
  | .acc _, n, r, h => by unfold ev at h; cases h
  | .zero, n, r, h => by unfold ev at h; cases h

/-! ## A kernel's order -/

def A (n : Nat) : Reg := ⟨true, n⟩

/-- The variables of an index are among the first `n`. -/
def below (n : Nat) : Ix → Bool
  | .var i => decide (i < n)
  | .num _ => true
  | .add a b | .mul a b => below n a && below n b
  | .div a _ | .mod a _ => below n a

theorem below_eval {vs vs' : List Nat} {n : Nat} (h : ∀ i, i < n → vs.getD i 0 = vs'.getD i 0) : ∀ x : Ix, below n x = true → x.eval vs = x.eval vs'
  | .var i, hx => h i (by simpa [below] using hx)
  | .num _, _ => rfl
  | .add a b, hx | .mul a b, hx => by
    simp only [below, Bool.and_eq_true] at hx
    simp only [Ix.eval, below_eval h a hx.1, below_eval h b hx.2]
  | .div a _, hx | .mod a _, hx => by simp only [Ix.eval, below_eval h a hx]

/-- The place of a half-word in what a round writes. -/
def h : Ix := .var 0

structure Pick where
  /-- Lines of the input in a round, and those that are read behind the last round. -/
  unit : Nat
  ahead : Nat := 0
  clob : List Reg
  /-- The two halves of each line that a round writes, as the text makes them. -/
  outs : List (Tm × Tm)
  /-- Half-word `h` of a round's output is this half-word of its input. -/
  idx : Ix
  /-- Inputs, and which one it is. -/
  bufs : Nat := 1
  buf : Ix := .num 0

namespace Pick
variable (P : Pick)

def shape : Shape where
  out := A 0
  bufs := (List.range P.bufs).map fun b => { ptr := A (b + 1), ahead := P.ahead }
  unit := P.unit
  clob := P.clob
  want := (.nil, .nil)
  outs := P.outs

/-- Where half-word `h` of round `k` comes from. -/
def src (k h : Nat) : Nat := 64 * P.unit * k + P.idx.eval [h]
def out (e : Env) (k h : Nat) : BitVec 16 := clean (hw (Formula.flat e (P.buf.eval [h])) (P.src k h))
/-- Word `j` of line `i` of the output. -/
def wordOut (e : Env) (i j : Nat) : Word :=
  mergeHalves (P.out e (i / P.outs.length) (64 * (i % P.outs.length) + 2 * j)) (P.out e (i / P.outs.length) (64 * (i % P.outs.length) + 2 * j + 1))

/-- **The check**: every half-word of the lines is the one that `idx` says, and lies in the lines that the contract names. -/
def ok : Bool :=
  decide (0 < P.outs.length) && below 1 P.idx && below 1 P.buf &&
  (List.range P.outs.length).all fun q => (List.range 64).all fun n =>
    let o := P.outs.getD q (.nil, .nil)
    match ev (fun _ _ _ => none) (if n < 32 then o.1 else o.2) (n % 32) with
    | some (.clean b k i) => decide (b = P.buf.eval [64 * q + n]) && decide (b < P.bufs) && decide (0 ≤ k) && decide (i < 64) && decide (64 * k.toNat + i = P.idx.eval [64 * q + n]) && decide (P.idx.eval [64 * q + n] < 64 * (P.unit + P.ahead))
    | _ => false

/-- What `ok` says of one half-word. -/
theorem ok_at (h : P.ok = true) {q n : Nat} (hq : q < P.outs.length) (hn : n < 64) :
    ∃ k i, ev (fun _ _ _ => none) (if n < 32 then (P.outs.getD q (.nil, .nil)).1 else (P.outs.getD q (.nil, .nil)).2) (n % 32) = some (.clean (P.buf.eval [64 * q + n]) k i) ∧
      P.buf.eval [64 * q + n] < P.bufs ∧ 0 ≤ k ∧ i < 64 ∧
      64 * k.toNat + i = P.idx.eval [64 * q + n] ∧ P.idx.eval [64 * q + n] < 64 * (P.unit + P.ahead) := by
  unfold ok at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.2 q hq n hn
  split at this
  · rename_i b k i he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := this
    subst h0
    exact ⟨k, i, he, h1, h2, h3, h4, h5⟩
  · cases this

theorem ok_pos (h : P.ok = true) : (0 < P.outs.length ∧ below 1 P.idx = true) ∧ below 1 P.buf = true := by
  unfold ok at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem many (h : P.ok = true) : P.shape.many = true := by
  show (!P.outs.isEmpty) = true
  cases hl : P.outs with
  | nil => have := (P.ok_pos h).1.1; rw [hl] at this; exact absurd this (by decide)
  | cons _ _ => rfl

theorem outU (h : P.ok = true) : P.shape.outU = P.outs.length := (Shape.outU_many (P.many h)).1

theorem hw_flat (e : Env) (b l i : Nat) (hi : i < 64) : hw (Formula.flat e b) (64 * l + i) = hw (e b l) i := by
  unfold hw Formula.flat
  rw [show (64 * l + i) % 2 = i % 2 by omega, show (64 * l + i) / 2 / 32 = l by omega, show (64 * l + i) / 2 % 32 = i / 2 by omega]

theorem merge_hw (f : Nat → Word) (j : Nat) : f j = mergeHalves (hw f (2 * j)) (hw f (2 * j + 1)) := by
  rw [hw_even, hw_odd]
  unfold mergeHalves
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 16
  · simp [h, hi]
  · simp [h, hi, show i - 16 < 32 by omega, show i - 16 < 16 by omega, show 16 + (i - 16) = i by omega]

theorem word (h : P.ok = true) (e : Env) (i j : Nat) (hj : j < 32) : wantW e P.shape i j = P.wordOut e i j := by
  have h1 := (P.ok_pos h).1.1
  generalize hq : i % P.outs.length = q
  have q1 : q < P.outs.length := by rw [← hq]; exact Nat.mod_lt _ h1
  have val : ∀ n, n < 64 → hw ((if n < 32 then (P.outs.getD q (.nil, .nil)).1 else (P.outs.getD q (.nil, .nil)).2).val e ((P.unit * (i / P.outs.length) : Nat) : Int)) (n % 32) =
      P.out e (i / P.outs.length) (64 * q + n) := fun n hn => by
    obtain ⟨k, c, h1, -, h2, h3, h4, -⟩ := P.ok_at h q1 hn
    refine (ev_ok (fun _ _ _ _ h => by cases h) _ _ _ _ h1).trans ?_
    unfold out src
    rw [← h4, show (((P.unit * (i / P.outs.length) : Nat) : Int) + k).toNat = P.unit * (i / P.outs.length) + k.toNat by omega,
      show 64 * P.unit * (i / P.outs.length) + (64 * k.toNat + c) = 64 * (P.unit * (i / P.outs.length) + k.toNat) + c by rw [Nat.mul_assoc]; omega, hw_flat e _ _ _ h3]
  unfold wantW wordOut
  rw [if_pos (P.many h), P.outU h, hq]
  show (if j < 16 then (P.outs.getD q (.nil, .nil)).1.val e ((P.unit * (i / P.outs.length) : Nat) : Int) j else (P.outs.getD q (.nil, .nil)).2.val e ((P.unit * (i / P.outs.length) : Nat) : Int) (j - 16)) = _
  rw [← val (2 * j) (by omega), Nat.add_assoc, ← val (2 * j + 1) (by omega)]
  by_cases c : j < 16
  · rw [if_pos c, if_pos (by omega), if_pos (by omega), show 2 * j % 32 = 2 * j by omega, show (2 * j + 1) % 32 = 2 * j + 1 by omega]
    exact merge_hw _ _
  · rw [if_neg c, if_neg (by omega), if_neg (by omega), show 2 * j % 32 = 2 * (j - 16) by omega, show (2 * j + 1) % 32 = 2 * (j - 16) + 1 by omega]
    exact merge_hw _ _

theorem sees (h : P.ok = true) (n : Nat) (e e' : Env) (he : ∀ b bf i w, P.shape.bufs[b]? = some bf → i < bf.lines P.shape n → w < 32 → e b i w = e' b i w) (i j : Nat) (hi : i < P.shape.lines n) (hj : j < 32) :
    P.wordOut e i j = P.wordOut e' i j := by
  have h1 := (P.ok_pos h).1.1
  have hi : i < P.outs.length * n := by unfold Shape.lines at hi; rw [P.outU h] at hi; exact hi
  have hk : i / P.outs.length < n := Nat.div_lt_of_lt_mul hi
  have key : ∀ c, c < 64 → P.out e (i / P.outs.length) (64 * (i % P.outs.length) + c) = P.out e' (i / P.outs.length) (64 * (i % P.outs.length) + c) := fun c hc => by
    obtain ⟨-, -, -, h6, -, -, -, h5⟩ := P.ok_at h (Nat.mod_lt i h1) hc
    unfold out src
    generalize P.idx.eval _ = x at h5
    generalize P.buf.eval _ = b at h6
    generalize i / P.outs.length = k at hk
    have hm := Nat.mul_le_mul_left P.unit (Nat.succ_le_of_lt hk)
    rw [Nat.mul_succ] at hm
    have hs : 64 * P.unit * k + x = 64 * (P.unit * k + x / 64) + x % 64 := by rw [Nat.mul_assoc]; omega
    rw [hs, hw_flat e _ _ _ (by omega), hw_flat e' _ _ _ (by omega)]
    have g := fun w hw => he b { ptr := A (b + 1), ahead := P.ahead } (P.unit * k + x / 64) w (by
      show ((List.range P.bufs).map _)[b]? = _
      rw [List.getElem?_map, List.getElem?_range h6]; rfl) (by show _ < P.unit * n + P.ahead; omega) hw
    unfold hw
    rw [g _ (by omega)]
  unfold wordOut
  rw [key _ (by omega), Nat.add_assoc, key _ (by omega)]

/-! ## The formula, printed for Rattle -/

/-- None of the inputs is the sum. -/
theorem wordOut_sum (h : P.ok = true) (hb : P.bufs ≤ 5) (e : Env) (i j : Nat) (hj : j < 32) : P.wordOut (e.withSum none) i j = P.wordOut e i j := by
  have key : ∀ k c, c < 64 → P.out (e.withSum none) k (64 * (i % P.outs.length) + c) = P.out e k (64 * (i % P.outs.length) + c) := fun k c hc => by
    obtain ⟨-, -, -, h6, -⟩ := P.ok_at h (Nat.mod_lt i (P.ok_pos h).1.1) hc
    unfold out
    rw [show Formula.flat (e.withSum none) (P.buf.eval [64 * (i % P.outs.length) + c]) = Formula.flat e (P.buf.eval [64 * (i % P.outs.length) + c]) from
      funext fun x => congrFun (if_neg (show _ ≠ accB from fun h => by rw [h] at h6; unfold accB at h6; omega)) _]
  unfold wordOut
  rw [key _ _ (by omega), Nat.add_assoc, key _ _ (by omega)]

/-- Half-word `i` of input `buf`, one of `m + 1` from number `b` on. -/
def from' (buf i : Ix) : Nat → Nat → Fx
  | 0, b => .half b i
  | m + 1, b => .ifZero (.div buf (b + 1)) (.half b i) (from' buf i m (b + 1))

theorem from_eval (W : Nat → Nat → Word) (F : Nat → List Nat → Word) (vs : List Nat) (acc : Word) (buf i : Ix) : ∀ m b, b ≤ buf.eval vs → buf.eval vs ≤ b + m →
    (from' buf i m b).eval W F vs acc = raw (hw (W (buf.eval vs)) (i.eval vs))
  | 0, b, h1, h2 => by rw [show buf.eval vs = b by omega]; rfl
  | m + 1, b, h1, h2 => by
    show (if buf.eval vs / (b + 1) = 0 then _ else _) = _
    by_cases h : buf.eval vs = b
    · rw [if_pos (by rw [h]; exact Nat.div_eq_of_lt (Nat.lt_succ_self b)), h]; rfl
    · rw [if_neg (by rw [Nat.div_eq_zero_iff]; omega)]
      exact from_eval W F vs acc buf i m (b + 1) (by omega) (by omega)

def formula (name : String) : Formula where
  name := name
  inputs := (List.range P.bufs).map fun b => ["a", "b", "c", "d", "e"].getD b "?"
  fns := [{ name := "half", params := ["h", "k"], body := .smad .one (from' P.buf (Ix.num (64 * P.unit) * Ix.var 1 + P.idx) (P.bufs - 1) 0) .zero }]
  out :=
    let at' := fun c : Ix => Fx.call 0 [c, .div (.var 1) (32 * P.outs.length)]
    .halves (at' (Ix.num 2 * (Ix.var 1 % (32 * P.outs.length)))) (at' (Ix.num 2 * (Ix.var 1 % (32 * P.outs.length)) + Ix.num 1))

/-- **The formula is that of the kernel.** -/
theorem formula_ok {k : LineKernel} (ok : P.ok = true) (name : String) (h1 : k.shape = P.shape) (h2 : k.el = P.wordOut) : (P.formula name).Of k := fun e n g hg => by
  have p0 := (P.ok_pos ok).1.1
  have ev : ∀ x, below 1 x = true → ∀ h k, x.eval [h, k] = x.eval [h] := fun x hx h k => below_eval (n := 1) (fun i hi => by
    obtain rfl : i = 0 := by omega
    rfl) x hx
  rw [h2, h1, show P.shape.at n (g / 32) = g / 32 from rfl]
  have e1 : g / 32 / P.outs.length = g / (32 * P.outs.length) := Nat.div_div_eq_div_mul _ _ _
  have e2 : g % (32 * P.outs.length) = 32 * (g / 32 % P.outs.length) + g % 32 := by rw [Nat.mod_mul, Nat.add_comm]
  have hb : 64 * (g / 32 % P.outs.length) + 2 * (g % 32) = 2 * (g % (32 * P.outs.length)) := by rw [e2]; omega
  have key : ∀ c, c < 64 → (conv .halfFixed (rmad one ((from' P.buf (Ix.num (64 * P.unit) * Ix.var 1 + P.idx) (P.bufs - 1) 0).eval (Formula.flat e) (fun _ _ => zero) [64 * (g / 32 % P.outs.length) + c, g / (32 * P.outs.length)] zero) zero)) =
      P.out e (g / (32 * P.outs.length)) (64 * (g / 32 % P.outs.length) + c) := fun c hc => by
    obtain ⟨-, -, -, h6, -⟩ := P.ok_at ok (Nat.mod_lt (g / 32) p0) hc
    rw [from_eval _ _ _ _ _ _ _ _ (Nat.zero_le _) (by rw [ev _ (P.ok_pos ok).2]; omega), ev _ (P.ok_pos ok).2]
    show _ = clean (hw _ (P.src _ _))
    unfold src
    rw [← ev _ (P.ok_pos ok).1.2 _ (g / (32 * P.outs.length))]
    rfl
  unfold wordOut
  rw [e1, Nat.add_assoc, ← key _ (by omega), ← key _ (by omega), ← Nat.add_assoc, hb]
  rfl

/-- The kernel of a text: `out` and the inputs in `a0`, `a1`, …, and the rounds in `g0`. -/
def kernel (ok : P.ok = true) (source : String) (prog : MProg) (entry : String) (plan splan : Walk.Plan)
    (label : prog.labels.lookup entry = some 0)
    (taken : accepts prog.code prog.loopEnd plan 0 P.shape = true)
    (stored : Walk.okAreas prog.code prog.loopEnd splan 0 [⟨⟨true, 0⟩, true, 0, P.shape.outU⟩] = true)
    (counts : plan.count = some ⟨false, 0⟩ ∧ splan.count = some ⟨false, 0⟩)
    (modes : Vspa.Machine.Modes.keeps prog.code = true)
    (stepped : (Walk.okSteps prog.code prog.loopEnd plan 0 P.shape.reaches && P.shape.allUsed) = true)
    (small : (decide (P.bufs ≤ 5) && P.clob.all (fun r => if r.isA then decide (r.n < 12) else decide (r.n < 8)) && decide (P.shape.outU * 65536 + 0 ≤ 2 ^ 24) && decide (P.unit * 65536 + P.ahead ≤ 2 ^ 24)) = true) : LineKernel where
  source := source
  prog := prog
  entry := entry
  pc := 0
  plan := plan
  splan := splan
  shape := P.shape
  el := P.wordOut
  label := label
  taken := taken
  word := fun e i j hj => (P.word ok (e.withSum none) i j hj).trans (P.wordOut_sum ok (by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at small; exact small.1.1.1) e i j hj)
  sees := fun n e e' h i j hi hj => P.sees ok n e e' h i j hi hj
  stored := stored
  counts := counts
  ptrs := ⟨rfl, by
    show ((List.range P.bufs).map _).map _ = (List.range ((List.range P.bufs).map _).length).map _
    rw [List.map_map, List.length_map, List.length_range]; rfl⟩
  small := by
    simp only [Bool.and_eq_true] at small
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := small
    show (decide (((List.range P.bufs).map _).length ≤ 5) && P.clob.all _ && decide (P.shape.outU * 65536 + 0 ≤ 2 ^ 24) && ((List.range P.bufs).map _).all _) = true
    rw [List.length_map, List.length_range, h0, h1, h2]
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_map]
    refine ⟨by decide, ?_⟩
    rintro _ ⟨b, -, rfl⟩
    exact h3
  modes := .inl modes
  stepped := stepped
end Pick

/-! ## The terms of such a text

A line is a sum of products. The first factor, from S0, is a mask or one, the second, from S1, is 32 half-words of a register, each in a lane of its own (`even`, `odd`) or in two (`both`), or a whole register (`Part.all`). -/

/-- Constant lanes. -/
def const (m : SMode) (port : Nat) (p : Prec := .halfFixed) (s : SignMod := {}) : Tm := .rd m s port p 0 .nil .nil .nil .nil
/-- A register's two halves. -/
abbrev Reg2 := Tm × Tm
def Reg2.rd (r : Reg2) (port : Nat) (p : Prec := .half) (s : SignMod := {}) : Tm := .rd .straight s port p 0 r.1 r.2 .nil .nil
def one0 : Tm := const .real1 0 .half
def zero2 (p : Prec := .halfFixed) : Tm := const .zeros 2 p

/-- 32 half-words: a register and which half of it (0 or 1). -/
structure Part where
  of : Reg2
  h : Nat
def Part.even (x : Part) (p : Prec := .halfFixed) : Tm := .rd (.perm .r2cIm0) {} 1 p (32 * x.h) x.of.1 x.of.2 .nil .nil
def Part.odd (x : Part) (p : Prec := .halfFixed) : Tm := .rd (.perm .r2cRe0) {} 1 p (32 * x.h) x.of.1 x.of.2 .nil .nil
def Part.both (x : Part) (p : Prec := .halfFixed) : Tm := .rd (.perm .r2c) {} 1 p (32 * x.h) x.of.1 x.of.2 .nil .nil

/-- Line `k` of input `b`. -/
def ln (k : Int) (b : Nat := 0) : Reg2 := (.ld b k 0, .ld b k 1)
/-- The 32 words from word `w` of line `k` on, where line `l` comes behind line `k`. -/
def cut (k l : Int) (w : Nat) : Reg2 := let r := Tm.win w (.ld 0 k 0) (.ld 0 k 1) (.ld 0 l 0) (.ld 0 l 1); (r 0, r 1)

/-- `rmad` and as many `rmac` as there are more products. -/
def sum (l : List (Tm × Tm)) (z : Tm := zero2) : Tm := l.foldl (fun z x => .au .rmad x.1 x.2 z) z
/-- What `wr.straight` leaves, and `wr.hlinecplx` in half a register: every second lane. -/
def all (v : Tm) (p : Prec := .halfFixed) : Reg2 := (.wr .straight p 0 v, .wr .straight p 1 v)
def every2 (v : Tm) (p : Prec := .halfFixed) : Tm := .wr .hlinecplx p 0 v

/-- Half a register of ones or zeros, for masks. -/
def ones : Tm := every2 (sum [(one0, const .real1 1)]) .half
def zeros : Tm := every2 (sum [(const .zeros 0 .half, const .real1 1)]) .half

end Vspa.Backend.Pick
