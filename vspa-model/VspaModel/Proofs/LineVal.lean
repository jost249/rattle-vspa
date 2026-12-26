/-
What the terms of LineCheck.lean stand for, and that the machine's `rd`, AU ops, `wr` and `ld.normal` compute it (docs/PROOFS.md, "Line kernels").

A term is a function: 16 words for half a register, 64 lanes for a source or a result. The value of an `rd` is `readPort` itself, on a state that holds nothing but the
register it reads, so nothing about a mode or a sign modifier is written down twice.
-/
import VspaModel.Proofs.LineCheck
import VspaModel.Proofs.AuFree
import VspaModel.Proofs.Ror

namespace Vspa.Machine.Lines
open Vspa.Proofs
open Vspa.Arith.Lane (Prec SignMod srcConv wrConv cmadLane zero)

/-- `line b i w`: word `w` of line `i` of buffer `b` at the entry. -/
abbrev Env := Nat → Nat → Nat → Word

/-- Control register 15 with the FFT switch on. -/
def fftOnly : Std.HashMap Nat Nat := (∅ : Std.HashMap Nat Nat).insert 15 1

theorem fftOnly_on (s : St) (h : s.creg = fftOnly) : s.fftOn = true := by
  unfold St.fftOn St.cregD fftOnly at *; rw [h, Std.HashMap.getD_insert_self]; rfl

/-- `rd` of the register with the words `w` (32, and those of the partner), with the pointer at `off`. The FFT switch is on; only the fft modes ask for it. -/
def rdVal (m : SMode) (sg : SignMod) (port : Nat) (p : Prec) (off : Nat) (w : Nat → Word) (i : Nat) : Word :=
  match readPort { vra := ((List.range 256).map w).toArray } { mode := #[⟨m, sg⟩, ⟨m, sg⟩, ⟨m, sg⟩], sprec := #[p, p, p], auPrec := .single, creg := fftOnly } port off with
  | .ok (v, _) => v[i]!
  | .error _ => 0#32

def auVal (op : AuK) (x y z : Nat → Word) (i : Nat) : Word :=
  match op with
  | .rmad => Vspa.Arith.Lane.rmad (x i) (y i) (z i)
  | .cmad => if i % 2 = 0 then cmadLane (x i) (y i) (x (i + 1)) (y (i + 1)) (z i) else zero

def conv (p : Prec) (x : Word) : BitVec 16 := (wrConv p x).setWidth 16

def wrVal (m : WrMode) (p : Prec) (h : Nat) (v : Nat → Word) (j : Nat) : Word :=
  match m with
  | .straight => if p = .single then v (16 * h + j) else mergeHalves (conv p (v (2 * (16 * h + j)))) (conv p (v (2 * (16 * h + j) + 1)))
  | .hlinecplx => if p = .single then v (2 * (16 * h + j)) else mergeHalves (conv p (v (2 * (2 * j)))) (conv p (v (2 * (2 * j + 1))))
  | .fft n => v (2 * fftWord (decide (h < 2)) n (16 * (h % 2) + j))

/-- Two halves of a register, or four. -/
def join (a b c d : Nat → Word) (w : Nat) : Word :=
  if w < 16 then a w else if w < 32 then b (w - 16) else if w < 48 then c (w - 32) else d (w - 48)

/-- The value of a term in the round that starts at line `t`. -/
def Tm.val (e : Env) (t : Int) : Tm → Nat → Word
  | .nil => fun _ => 0#32
  | .ld b k h => fun j => e b (t + k).toNat (16 * h + j)
  | .fix b k h => fun j => e b k (16 * h + j)
  | .rd m s q p o r0 r1 r2 r3 => rdVal m s q p o (join (r0.val e t) (r1.val e t) (r2.val e t) (r3.val e t))
  | .au op x y z => auVal op (x.val e t) (y.val e t) (z.val e t)
  | .acc k => e accB (t + k).toNat
  | .zero => fun _ => Vspa.Arith.Lane.zero
  | .wr m p h v => wrVal m p h (v.val e t)
  | .win k r0 r1 r2 r3 q => fun j => join (r0.val e t) (r1.val e t) (r2.val e t) (r3.val e t) ((16 * q + j + k) % 64)

theorem Tm.val_sh (e : Env) (t u : Int) : ∀ x : Tm, (x.sh u).val e t = x.val e (t + u)
  | .nil => rfl
  | .ld b k h => by simp only [Tm.sh, Tm.val]; rw [show t + (k + u) = t + u + k by omega]
  | .fix _ _ _ => rfl
  | .rd _ _ _ _ _ r0 r1 r2 r3 => by simp only [Tm.sh, Tm.val, val_sh e t u r0, val_sh e t u r1, val_sh e t u r2, val_sh e t u r3]
  | .au _ x y z => by simp only [Tm.sh, Tm.val, val_sh e t u x, val_sh e t u y, val_sh e t u z]
  | .acc k => by simp only [Tm.sh, Tm.val]; rw [show t + (k + u) = t + u + k by omega]
  | .zero => rfl
  | .wr _ _ _ v => by simp only [Tm.sh, Tm.val, val_sh e t u v]
  | .win _ r0 r1 r2 r3 _ => by simp only [Tm.sh, Tm.val, val_sh e t u r0, val_sh e t u r1, val_sh e t u r2, val_sh e t u r3]

/-- One more `ror`: every word is the next one's. -/
theorem Tm.val_ror (e : Env) (t : Int) (a b c d : Tm) (q j : Nat) (hj : j < 16) :
    (Tm.ror a b c d q).val e t j = join (a.val e t) (b.val e t) (c.val e t) (d.val e t) ((16 * q + j + 1) % 64) := by
  unfold Tm.ror
  split
  · split
    · rename_i k a' b' c' d' h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Tm.val]
      have hlt : (16 * q + j + 1) % 64 < 64 := Nat.mod_lt _ (by decide)
      rw [show (16 * q + j + (k + 1) % 64) % 64 = ((16 * q + j + 1) % 64 + k) % 64 by omega]
      generalize (16 * q + j + 1) % 64 = w at hlt
      generalize join (a'.val e t) (b'.val e t) (c'.val e t) (d'.val e t) = J
      unfold join
      dsimp only
      split
      · rw [show 16 * 0 + w = w by omega]
      · split
        · rw [show 16 * 1 + (w - 16) = w by omega]
        · split
          · rw [show 16 * 2 + (w - 32) = w by omega]
          · rw [show 16 * 3 + (w - 48) = w by omega]
    · rfl
  · rfl

/-! ### Sums -/

/-- What the AU holds after `n` lines, if `s` is one step. -/
def sumV (s : Tm) (e : Env) : Nat → Nat → Word
  | 0 => fun _ => zero
  | n + 1 => s.val (fun b i => if b = accB then sumV s e n else e b i) n

/-- The inputs, and the sum as one more. -/
def Env.withSum (e : Env) (sum : Option Tm) : Env := fun b i => if b = accB then (match sum with | some s => sumV s e i | none => fun _ => 0#32) else e b i

theorem Tm.val_only0 (e e' : Env) (n : Nat) (hb : ∀ b i, b ≠ accB → e b i = e' b i) (h0 : e accB n = e' accB n) : ∀ x : Tm, x.only0 = true → x.noAcc = true → x.val e n = x.val e' n
  | .nil, _, _ => rfl
  | .ld b k h, _, hn => by simp only [Tm.val]; rw [hb b _ (by simpa [Tm.noAcc] using hn)]
  | .fix b k h, _, hn => by simp only [Tm.val]; rw [hb b _ (by simpa [Tm.noAcc] using hn)]
  | .acc k, h, _ => by
    have : k = 0 := by simpa [Tm.only0] using h
    subst this
    simp only [Tm.val, Int.add_zero, Int.toNat_natCast]; exact h0
  | .zero, _, _ => rfl
  | .rd _ _ _ _ _ r0 r1 r2 r3, h, hn => by
    simp only [Tm.only0, Tm.noAcc, Bool.and_eq_true] at h hn
    simp only [Tm.val, val_only0 e e' n hb h0 r0 h.1.1.1 hn.1.1.1, val_only0 e e' n hb h0 r1 h.1.1.2 hn.1.1.2, val_only0 e e' n hb h0 r2 h.1.2 hn.1.2, val_only0 e e' n hb h0 r3 h.2 hn.2]
  | .au _ x y z, h, hn => by
    simp only [Tm.only0, Tm.noAcc, Bool.and_eq_true] at h hn
    simp only [Tm.val, val_only0 e e' n hb h0 x h.1.1 hn.1.1, val_only0 e e' n hb h0 y h.1.2 hn.1.2, val_only0 e e' n hb h0 z h.2 hn.2]
  | .wr _ _ _ v, h, hn => by
    simp only [Tm.only0, Tm.noAcc] at h hn
    simp only [Tm.val, val_only0 e e' n hb h0 v h hn]
  | .win _ r0 r1 r2 r3 _, h, hn => by
    simp only [Tm.only0, Tm.noAcc, Bool.and_eq_true] at h hn
    simp only [Tm.val, val_only0 e e' n hb h0 r0 h.1.1.1 hn.1.1.1, val_only0 e e' n hb h0 r1 h.1.1.2 hn.1.1.2, val_only0 e e' n hb h0 r2 h.1.2 hn.1.2, val_only0 e e' n hb h0 r3 h.2 hn.2]

/-- The sum among the inputs is the sum. -/
def SumOk (e : Env) (sum : Option Tm) : Prop := ∀ s, sum = some s → (∀ i, e accB 0 i = zero) ∧ ∀ n : Nat, s.val e n = e accB (n + 1)

theorem withSum_ok (e : Env) (sum : Option Tm) (h : ∀ s, sum = some s → s.only0 = true ∧ s.noAcc = true) : SumOk (e.withSum sum) sum := by
  intro s hs
  subst hs
  have at_ : ∀ n, e.withSum (some s) accB n = sumV s e n := fun n => by unfold Env.withSum; rw [if_pos rfl]
  refine ⟨fun i => by rw [at_]; rfl, fun n => ?_⟩
  rw [at_]
  unfold sumV
  refine Tm.val_only0 _ _ n (fun b i hb => ?_) ?_ s (h s rfl).1 (h s rfl).2
  · unfold Env.withSum; dsimp only; rw [if_neg hb, if_neg hb]
  · rw [at_, if_pos rfl]

/-! ## Arrays -/

theorem arr_get {α : Type} [Inhabited α] (n i : Nat) (h : i < n) (f : Nat → α) : ((List.range n).toArray.map f)[i]! = f i := by
  simp [h]

theorem arr_get' {α : Type} [Inhabited α] (n i : Nat) (h : i < n) (f : Nat → α) : (((List.range n).map f).toArray)[i]! = f i := by
  simp [h]

theorem set_get {α : Type} [Inhabited α] (z : Array α) (n w : Nat) (v : α) (hz : n < z.size) : (z.set! n v)[w]! = if w = n then v else z[w]! := by
  by_cases e : w = n
  · subst e; rw [if_pos rfl]; simp [hz]
  · rw [if_neg e]; rw [Array.set!_eq_setIfInBounds, getElem!_def, getElem!_def, Array.getElem?_setIfInBounds_ne (Ne.symm e)]

/-! ## `rd` -/

theorem tcOut_same (s s' : St) (p : Prec) (r r' : Nat) (h : ∀ i, i < 32 → s.vraWord r i = s'.vraWord r' i)
    (h' : p = .single → ∀ i, i < 32 → s.vraWord (r ||| 1) i = s'.vraWord (r' ||| 1) i) : (tcOut s p r).1 = (tcOut s' p r').1 := by
  have half : ∀ i, i < 64 → s.vraHalf r i = s'.vraHalf r' i := fun i hi => by
    unfold St.vraHalf; dsimp only; rw [h (i / 2) (by omega)]
  unfold tcOut
  dsimp only
  cases p <;> dsimp only <;> refine Array.map_congr_left fun i hi => ?_ <;> have hi : i < 64 := by simpa [nLanes] using hi
  · split
    · rename_i hlt; exact h i hlt
    · exact h' rfl _ (by omega)
  · rw [half i hi]
  · rw [half i hi]

/-- `readPort` looks at the pointer's place in the line and at what the type converter gives. -/
theorem readPort_same (s0 mp sv sm : St) (q ptr off : Nat) (m : PortMode) (p : Prec) (h1 : mp.mode[q]! = m) (h2 : sm.mode[q]! = m) (p1 : mp.sprec[q]! = p)
    (p2 : sm.sprec[q]! = p) (a1 : mp.auPrec = .single) (a2 : sm.auPrec = .single) (hm : okMode m.mode = true)
    (hf : isFft m.mode = true → q ≠ 1 ∧ m.sign = {} ∧ mp.fftOn = true ∧ sm.fftOn = true)
    (hc : constMode m.mode = false → (tcOut s0 p (ptr / 64 % 8)).1 = (tcOut sv p (off / 64 % 8)).1 ∧ ptr % 64 = off % 64) :
    ∃ v u u', readPort s0 mp q ptr = .ok (v, u) ∧ readPort sv sm q off = .ok (v, u') := by
  obtain ⟨m, sg⟩ := m
  unfold readPort lineHalves
  rw [h1, h2, p1, p2, a1, a2]
  dsimp only
  generalize ht : tcOut s0 p (ptr / 64 % 8) = x at hc ⊢
  generalize ht' : tcOut sv p (off / 64 % 8) = x' at hc ⊢
  obtain ⟨tc, tu⟩ := x
  obtain ⟨tc', tu'⟩ := x'
  dsimp only at hc hm hf ⊢
  cases hk : constMode m with
  | true =>
    cases m <;> (try exact absurd hk Bool.false_ne_true)
    case zeros => by_cases hq : (q == 0) = true <;> simp only [hq] <;> exact ⟨_, _, _, rfl, rfl⟩
    case real1 => by_cases hq : (q == 0) = true <;> simp only [hq] <;> exact ⟨_, _, _, rfl, rfl⟩
    case perm k => cases k <;> (try exact absurd hk (by decide)) <;> by_cases hq : (q == 0) = true <;> simp only [hq] <;> exact ⟨_, _, _, rfl, rfl⟩
  | false =>
    obtain ⟨e1, e2⟩ := hc hk
    subst e1
    rw [e2]
    by_cases hz : isFft m = true
    · obtain ⟨q1, e3, e4, e5⟩ := hf hz
      subst e3
      have q1 : (q == 1) = false := by simpa using q1
      cases m <;> first | (cases hz; done) | skip
      rw [e4, e5, q1]
      by_cases hq : (q == 0) = true <;> simp only [hq] <;> exact ⟨_, _, _, rfl, rfl⟩
    rw [Bool.not_eq_true] at hz
    clear hf
    cases m <;> (first | (cases hz; done) | skip) <;> (try exact absurd hm (by decide)) <;> (try exact absurd hk (by decide))
    case perm k => cases k <;> (try exact absurd hm (by decide)) <;> (try exact absurd hk (by decide)) <;> by_cases hq : (q == 0) = true <;> simp only [hq] <;> exact ⟨_, _, _, rfl, rfl⟩
    all_goals by_cases hq : (q == 0) = true <;> simp only [hq] <;> exact ⟨_, _, _, rfl, rfl⟩

/-- **`rd`**: with the register's words `w`, the lanes are `rdVal`. For a constant mode nothing is asked. -/
theorem rd_val (s0 mp : St) (q ptr : Nat) (hq : q < 3) (m : PortMode) (p : Prec) (h1 : mp.mode[q]! = m) (p1 : mp.sprec[q]! = p) (a1 : mp.auPrec = .single)
    (hm : okMode m.mode = true) (hf : isFft m.mode = true → q ≠ 1 ∧ m.sign = {} ∧ mp.fftOn = true) (off : Nat) (w : Nat → Word)
    (hc : constMode m.mode = false → off = ptr % 64 ∧ (∀ i, i < 32 → s0.vraWord (ptr / 64) i = w i) ∧ (p = .single → ∀ i, i < 32 → s0.vraWord (ptr / 64 ||| 1) i = w (32 + i))) :
    ∃ v u, readPort s0 mp q ptr = .ok (v, u) ∧ ∀ i, v[i]! = rdVal m.mode m.sign q p off w i := by
  have get3 : ∀ {α : Type} [Inhabited α] (x : α), (#[x, x, x] : Array α)[q]! = x := fun x => by
    match q, hq with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
  obtain ⟨v, u, u', e1, e2⟩ := readPort_same s0 mp { vra := ((List.range 256).map w).toArray }
    { mode := #[⟨m.mode, m.sign⟩, ⟨m.mode, m.sign⟩, ⟨m.mode, m.sign⟩], sprec := #[p, p, p], auPrec := .single, creg := fftOnly } q ptr off m p h1 (get3 _) p1 (get3 _) a1 rfl hm
    (fun k => ⟨(hf k).1, (hf k).2.1, (hf k).2.2, fftOnly_on _ rfl⟩) fun hk => by
      obtain ⟨ho, hw, hw'⟩ := hc hk
      have hlt : ptr % 64 < 64 := Nat.mod_lt _ (by decide)
      have h8 : ∀ i, s0.vraWord (ptr / 64 % 8) i = s0.vraWord (ptr / 64) i := fun i => by unfold St.vraWord; rw [Nat.mod_mod]
      have h9 : ∀ i, s0.vraWord (ptr / 64 % 8 ||| 1) i = s0.vraWord (ptr / 64 ||| 1) i := fun i => by
        unfold St.vraWord
        rw [show (ptr / 64 % 8 ||| 1) % 8 = (ptr / 64 ||| 1) % 8 by
          rw [show 8 = 2 ^ 3 from rfl, Nat.or_mod_two_pow, Nat.or_mod_two_pow, Nat.mod_mod]]
      have get : ∀ i, i < 256 → ((List.range 256).map w).toArray[i]! = w i := fun i hi => arr_get' 256 i hi w
      subst ho
      rw [show ptr % 64 / 64 % 8 = 0 by omega]
      refine ⟨tcOut_same _ _ _ _ _ (fun i hi => ?_) (fun hp i hi => ?_), by omega⟩
      · rw [h8, hw i hi]; unfold St.vraWord; dsimp only; rw [show 0 % 8 * 32 + i % 32 = i by omega, get i (by omega)]
      · rw [h9, hw' hp i hi]; unfold St.vraWord; dsimp only; rw [show (0 ||| 1) % 8 * 32 + i % 32 = 32 + i by show 1 * 32 + i % 32 = _; omega, get _ (by omega)]
  refine ⟨v, u, e1, fun i => ?_⟩
  unfold rdVal
  rw [e2]

/-- Half word `i` of a line of words. -/
def hw (w : Nat → Word) (i : Nat) : BitVec 16 := if i % 2 == 0 then (w (i / 2)).setWidth 16 else (w (i / 2) >>> 16).setWidth 16

theorem hw_even (w : Nat → Word) (j : Nat) : hw w (2 * j) = (w j).setWidth 16 := by
  unfold hw; rw [if_pos (by simp), show 2 * j / 2 = j by omega]
theorem hw_odd (w : Nat → Word) (j : Nat) : hw w (2 * j + 1) = (w j >>> 16).setWidth 16 := by
  unfold hw; rw [if_neg (by simp), show (2 * j + 1) / 2 = j by omega]

theorem sign_none (b : Bool) (x : BitVec 32) : SignMod.apply {} b x = x := rfl

/-- The register that `rdVal` reads, lane by lane. -/
theorem tc_half (p : Prec) (hp : p ≠ .single) (w : Nat → Word) (i : Nat) (hi : i < 64) :
    (tcOut { vra := ((List.range 256).map w).toArray } p 0).1[i]! = srcConv p ((hw w i).setWidth 32) := by
  have h : ∀ i, i < 64 → St.vraHalf { vra := ((List.range 256).map w).toArray } 0 i = hw w i := fun i hi => by
    unfold St.vraHalf St.vraWord hw
    dsimp only
    rw [arr_get' 256 _ (by omega) w, show 0 % 8 * 32 + i / 2 % 32 = i / 2 by omega]
  unfold tcOut
  cases p with
  | single => exact absurd rfl hp
  | half | halfFixed => dsimp only; refine (arr_get 64 i hi _).trans ?_; rw [h i hi]

theorem tc_single (w : Nat → Word) (i : Nat) (hi : i < 64) : (tcOut { vra := ((List.range 256).map w).toArray } .single 0).1[i]! = w i := by
  unfold tcOut
  dsimp only
  refine (arr_get 64 i hi _).trans ?_
  unfold St.vraWord
  dsimp only
  split
  · rw [arr_get' 256 _ (by omega) w, show 0 % 8 * 32 + i % 32 = i by omega]
  · rw [show (0 ||| 1) % 8 * 32 + (i - 32) % 32 = i by show 1 % 8 * 32 + _ = _; omega, arr_get' 256 _ (by omega) w]

/-! ## What an `rd` looks at -/

/-- `rd` in an fft mode, lane by lane. -/
theorem rd_fft (n q : Nat) (hq : q < 3) (h1 : q ≠ 1) (p : Prec) (off : Nat) (ho : off < 64) (w : Nat → Word) (i : Nat) (hi : i < 64) :
    rdVal (.fft n) {} q p off w i = (if (fftLane q n (if p = .single then off / 2 else off) i).2 then
        (tcOut { vra := ((List.range 256).map w).toArray } p 0).1[(fftLane q n (if p = .single then off / 2 else off) i).1]! ^^^ 0x80000000#32
      else (tcOut { vra := ((List.range 256).map w).toArray } p 0).1[(fftLane q n (if p = .single then off / 2 else off) i).1]!) := by
  have on : ∀ a b, (St.fftOn { mode := a, sprec := b, auPrec := .single, creg := fftOnly }) = true := fun _ _ => fftOnly_on _ rfl
  have two : q = 0 ∨ q = 2 := by omega
  unfold rdVal readPort lineHalves
  rw [show off / 64 % 8 = 0 by omega, show off % 64 = off by omega]
  rcases two with rfl | rfl
  · dsimp only
    rw [on]
    refine (arr_get 64 i hi _).trans ?_
    refine (arr_get 64 i hi _).trans ?_
    cases p <;> rfl
  · dsimp only
    rw [on]
    refine (arr_get 64 i hi _).trans ?_
    cases p <;> rfl

theorem fftLane_lt (n q off : Nat) (hn : n ≤ 4) (ho : off < 64) (h1 : q ≠ 1) (i : Nat) (hi : i < 64) :
    (fftLane q n (off / 2) i).1 < 32 ∧ (n = 0 → (fftLane q n (off / 2) i).1 / 16 = off / 32) ∧ (fftLane q n off i).1 < 64 ∧ (n = 0 → (fftLane q n off i).1 / 32 = off / 32) := by
  have elem : ∀ m v, m < 8 → fftElem n (off / 2) m v < 16 ∧ (n = 0 → fftElem n (off / 2) m v / 8 = off / 32) ∧ fftElem n off m v < 32 ∧ (n = 0 → fftElem n off m v / 16 = off / 32) := by
    intro m v hm
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> cases v <;> simp [fftElem] <;> omega
  have em : i / 2 % 16 / 2 < 8 := by omega
  unfold fftLane
  dsimp only
  split
  · obtain ⟨a, b, c, d⟩ := elem _ true em
    dsimp only
    refine ⟨?_, fun h => ?_, ?_, fun h => ?_⟩
    · split <;> omega
    · have := b h; split <;> omega
    · split <;> omega
    · have := d h; split <;> omega
  · obtain ⟨a, b, c, d⟩ := elem _ false em
    dsimp only
    refine ⟨?_, fun h => ?_, ?_, fun h => ?_⟩
    · split <;> omega
    · have := b h; split <;> omega
    · split <;> omega
    · have := d h; split <;> omega

/-- An `rd` in an fft mode looks at one register, and in `fftn` at the half that the pointer is in. -/
theorem look_fft (n q : Nat) (hn : n ≤ 4) (hq : q < 3) (h1 : q ≠ 1) (p : Prec) (off : Nat) (ho : off < 64) (w w' : Nat → Word)
    (h : ∀ j, j < 32 → (n = 0 → j / 16 = off / 32) → w j = w' j) (i : Nat) (hi : i < 64) : rdVal (.fft n) {} q p off w i = rdVal (.fft n) {} q p off w' i := by
  obtain ⟨a, b, c, d⟩ := fftLane_lt n q off hn ho h1 i hi
  rw [rd_fft n q hq h1 p off ho w i hi, rd_fft n q hq h1 p off ho w' i hi]
  have key : (tcOut { vra := ((List.range 256).map w).toArray } p 0).1[(fftLane q n (if p = .single then off / 2 else off) i).1]! =
      (tcOut { vra := ((List.range 256).map w').toArray } p 0).1[(fftLane q n (if p = .single then off / 2 else off) i).1]! := by
    by_cases hp : p = .single
    · subst hp
      rw [if_pos rfl, tc_single _ _ (by omega), tc_single _ _ (by omega)]
      exact h _ a b
    · rw [if_neg hp, tc_half p hp _ _ c, tc_half p hp _ _ c]
      have e := h ((fftLane q n off i).1 / 2) (by omega) (fun k => by have := d k; omega)
      unfold hw; rw [e]
  rw [key]

/-- `hlinecplx` of single precision looks at one register. -/
theorem look_hline (sg : SignMod) (q : Nat) (hq : q < 3) (off : Nat) (ho : off < 64) (w w' : Nat → Word) (h : ∀ j, j < 32 → w j = w' j) (i : Nat) (hi : i < 64) :
    rdVal .hlinecplx sg q .single off w i = rdVal .hlinecplx sg q .single off w' i := by
  have key : ∀ j, j < 32 → (tcOut { vra := ((List.range 256).map w).toArray } .single 0).1[j]! = (tcOut { vra := ((List.range 256).map w').toArray } .single 0).1[j]! := fun j hj => by
    rw [tc_single _ _ (by omega), tc_single _ _ (by omega)]; exact h j hj
  have k0 := key (2 * (i / 4 + 16 * 0)) (by omega)
  have k1 := key (2 * (i / 4 + 16 * 0) + 1) (by omega)
  have : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  unfold rdVal readPort lineHalves
  rw [show off / 64 % 8 = 0 by omega]
  match q, hq with
  | 0, _ =>
    refine (arr_get 64 i hi _).trans (Eq.trans ?_ (arr_get 64 i hi _).symm)
    refine congrArg (SignMod.apply sg (imagLane .hlinecplx i)) ?_
    refine (arr_get 64 i hi _).trans (Eq.trans ?_ (arr_get 64 i hi _).symm)
    dsimp only
    rcases this with e | e | e | e <;> rw [e] <;> first | exact k0 | exact k1 | exact congrArg (· ^^^ 0x80000000#32) k1
  | 1, _ =>
    refine (arr_get 64 i hi _).trans (Eq.trans ?_ (arr_get 64 i hi _).symm)
    dsimp only
    rcases this with e | e | e | e <;> rw [e] <;> first | exact k0 | exact k1
  | 2, _ =>
    refine (arr_get 64 i hi _).trans (Eq.trans ?_ (arr_get 64 i hi _).symm)
    dsimp only
    rcases this with e | e | e | e <;> rw [e] <;> first | exact k0 | exact k1 | rfl

/-! ## The VRA -/

theorem word_set (s : St) (hs : s.vra.size = 256) (r w : Nat) (x : Word) (u : Bool) (r' w' : Nat) (h' : r' < 8) (hw' : w' < 32) :
    (s.setVraWord r w x u).vraWord r' w' = if r' = r % 8 ∧ w' = w % 32 then x else s.vraWord r' w' := by
  unfold St.setVraWord St.vraWord
  dsimp only
  rw [set_get _ _ _ _ (by rw [hs]; omega)]
  by_cases h : r' = r % 8 ∧ w' = w % 32
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

/-- Only the VRA differs. -/
structure VraOnly (s t : St) : Prop where
  eq : t = { s with vra := t.vra, vraU := t.vraU }
  size : t.vra.size = s.vra.size
  sizeU : t.vraU.size = s.vraU.size

theorem VraOnly.rfl {s : St} : VraOnly s s := ⟨Eq.refl _, Eq.refl _, Eq.refl _⟩
theorem VraOnly.trans {a b c : St} (h : VraOnly a b) (k : VraOnly b c) : VraOnly a c :=
  ⟨by rw [k.eq, h.eq], k.size.trans h.size, k.sizeU.trans h.sizeU⟩

theorem vra_word (s : St) (r w : Nat) (x : Word) (u : Bool) : VraOnly s (s.setVraWord r w x u) := by
  refine ⟨Eq.refl _, ?_, ?_⟩ <;> simp [St.setVraWord]

theorem vra_half (s : St) (r w : Nat) (x : BitVec 16) (u : Bool) : VraOnly s (s.setVraHalf r w x u) := by
  refine ⟨Eq.refl _, ?_, ?_⟩ <;> simp [St.setVraHalf]

/-- Words 0 … n-1 of a register written. -/
theorem words_set (s : St) (hs : s.vra.size = 256) (r : Nat) (x : Nat → Word) (u : Nat → Bool) : ∀ n, n ≤ 32 →
    let t := (List.range n).foldl (fun t i => t.setVraWord r i (x i) (u i)) s
    VraOnly s t ∧ ∀ r' w, r' < 8 → w < 32 → t.vraWord r' w = if r' = r % 8 ∧ w < n then x w else s.vraWord r' w
  | 0, _ => ⟨.rfl, fun r' w _ _ => by rw [if_neg (by omega)]; rfl⟩
  | n + 1, hn => by
    obtain ⟨a, b⟩ := words_set s hs r x u n (by omega)
    rw [List.range_succ, List.foldl_append]
    dsimp only [List.foldl_cons, List.foldl_nil] at a b ⊢
    refine ⟨a.trans (vra_word _ _ _ _ _), fun r' w hr hw => ?_⟩
    rw [word_set _ (a.size.trans hs) _ _ _ _ _ _ hr hw, b r' w hr hw]
    by_cases h : r' = r % 8 ∧ w = n % 32
    · rw [if_pos h, if_pos (by omega)]; congr 1; omega
    · rw [if_neg h]
      by_cases k : r' = r % 8 ∧ w < n
      · rw [if_pos k, if_pos (by omega)]
      · rw [if_neg k, if_neg (by omega)]

theorem halves_set (s : St) (r m : Nat) (hm : m < 32) (a b : BitVec 16) (u0 u1 : Bool) :
    (s.setVraHalf r (2 * m) a u0).setVraHalf r (2 * m + 1) b u1 =
      { s with vra := s.vra.set! ((r % 8) * 32 + m) (mergeHalves a b), vraU := (s.vraU.set! ((r % 8) * 64 + 2 * m) u0).set! ((r % 8) * 64 + 2 * m + 1) u1 } := by
  have h := setVraHalf_pair s r m hm (mergeHalves a b) u0 u1
  rwa [mergeHalves_lo, mergeHalves_hi] at h

/-- Half words `2 b` … `2 (b + n) - 1` of a register written. -/
theorem halves_fold (s : St) (hs : s.vra.size = 256) (r b : Nat) (y : Nat → BitVec 16) (u : Nat → Bool) : ∀ n, b + n ≤ 32 →
    let t := (List.range (2 * n)).foldl (fun t i => t.setVraHalf r (2 * b + i) (y i) (u i)) s
    VraOnly s t ∧ ∀ r' w, r' < 8 → w < 32 → t.vraWord r' w = if r' = r % 8 ∧ b ≤ w ∧ w < b + n then mergeHalves (y (2 * (w - b))) (y (2 * (w - b) + 1)) else s.vraWord r' w
  | 0, _ => ⟨.rfl, fun r' w _ _ => by rw [if_neg (by omega)]; rfl⟩
  | n + 1, hn => by
    obtain ⟨a, c⟩ := halves_fold s hs r b y u n (by omega)
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ, List.range_succ, List.foldl_append, List.foldl_append]
    dsimp only [List.foldl_cons, List.foldl_nil] at a c ⊢
    generalize (List.range (2 * n)).foldl _ s = t at a c ⊢
    rw [show 2 * b + 2 * n = 2 * (b + n) by omega, show 2 * b + (2 * n + 1) = 2 * (b + n) + 1 by omega, halves_set t r (b + n) (by omega)]
    refine ⟨a.trans ⟨rfl, by simp, by simp⟩, fun r' w hr hw => ?_⟩
    unfold St.vraWord at c ⊢
    dsimp only
    rw [set_get _ _ _ _ (by rw [a.size, hs]; omega)]
    by_cases h : r' = r % 8 ∧ w = b + n
    · rw [if_pos (by omega), if_pos (by omega), show w - b = n by omega]
    · rw [if_neg (by omega), c r' w hr hw]
      by_cases k : r' = r % 8 ∧ b ≤ w ∧ w < b + n
      · rw [if_pos k, if_pos (by omega)]
      · rw [if_neg k, if_neg (by omega)]

/-- A whole register written. -/
theorem block_word (s : St) (hs : s.vra.size = 256) (r : Nat) (f : Nat → Word) (g : Nat → Bool) :
    let t := { s with vra := blockMap s.vra 32 (r % 8) 32 f, vraU := blockMap s.vraU 64 (r % 8) 64 g }
    VraOnly s t ∧ ∀ r' w, r' < 8 → w < 32 → t.vraWord r' w = if r' = r % 8 then f w else s.vraWord r' w := by
  refine ⟨⟨rfl, blockMap_size _ _ _ _ _, blockMap_size _ _ _ _ _⟩, fun r' w hr hw => ?_⟩
  unfold St.vraWord
  dsimp only
  rw [blockMap_get _ _ _ _ _ _ (by omega)]
  have e1 : (r' % 8 * 32 + w % 32) / 32 = r' := by omega
  have e2 : (r' % 8 * 32 + w % 32) % 32 = w := by omega
  rw [e1, e2]
  by_cases h : r' = r % 8
  · rw [if_pos ⟨h, hw⟩, if_pos h]
  · rw [if_neg (fun k => h k.1), if_neg h]

/-! ## `wr` -/

/-- The words that `wr.straight` writes. -/
theorem straight_word (o : OpRes) (v : Nat → Word) (hv : ∀ i, i < 64 → o.v[i]! = v i) (h j : Nat) (hh : h < 2) (hj : j < 16) :
    wrWordAny o (16 * h + j) = wrVal .straight o.vprec h v j := by
  unfold wrWordAny wrVal conv
  cases o.vprec <;> dsimp only <;> simp only [reduceCtorEq, if_true, if_false] <;> rw [hv _ (by omega)]
  all_goals rw [hv _ (by omega)]

theorem wr_straight (s : St) (hs : s.vra.size = 256) (ops : List OpRes) (r pc : Nat) :
    (∀ o, ops.find? (fun o => 4 ≤ o.age) = some o → o.kind = .real → ∃ t, doWr s ops .straight r pc = .ok t ∧ VraOnly s t ∧
      ∀ r' w, r' < 8 → w < 32 → t.vraWord r' w = if r' = r % 8 then wrWordAny o w else s.vraWord r' w) := by
  intro o ho hk
  rw [doWr_straight]
  unfold doWrS
  rw [ho]
  dsimp only
  rw [hk]
  exact ⟨_, rfl, block_word s hs r _ _⟩

/-- Words written one after the other, each to a place of its own. -/
theorem places_set (s : St) (hs : s.vra.size = 256) (f g : Nat → Nat) (x : Nat → Word) (u : Nat → Bool) : ∀ n, (∀ j, j < n → f j < 8 ∧ g j < 32) →
    (∀ i j, i < n → j < n → f i = f j → g i = g j → i = j) → let t := (List.range n).foldl (fun t j => t.setVraWord (f j) (g j) (x j) (u j)) s
    VraOnly s t ∧ (∀ j, j < n → t.vraWord (f j) (g j) = x j) ∧ ∀ r w, r < 8 → w < 32 → (∀ j, j < n → ¬ (r = f j ∧ w = g j)) → t.vraWord r w = s.vraWord r w
  | 0, _, _ => ⟨.rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl⟩
  | n + 1, hb, hi => by
    obtain ⟨a, b, c⟩ := places_set s hs f g x u n (fun j hj => hb j (by omega)) (fun i j h1 h2 => hi i j (by omega) (by omega))
    obtain ⟨b1, b2⟩ := hb n (by omega)
    rw [List.range_succ, List.foldl_append]
    dsimp only [List.foldl_cons, List.foldl_nil] at a b c ⊢
    refine ⟨a.trans (vra_word _ _ _ _ _), fun j hj => ?_, fun r w hr hw hn => ?_⟩
    · obtain ⟨j1, j2⟩ := hb j hj
      rw [word_set _ (a.size.trans hs) _ _ _ _ _ _ j1 j2, Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2]
      by_cases e : f j = f n ∧ g j = g n
      · rw [if_pos e, hi j n hj (by omega) e.1 e.2]
      · rw [if_neg e]
        refine b j (Nat.lt_of_le_of_ne (by omega) fun k => e ?_)
        rw [k]; exact ⟨rfl, rfl⟩
    · rw [word_set _ (a.size.trans hs) _ _ _ _ _ _ hr hw, Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2, if_neg (hn n (by omega))]
      exact c r w hr hw fun j hj => hn j (by omega)

/-- The place of element `j` of a `wr.fft<n>` in single precision. -/
def fftReg (line : Bool) (r j : Nat) : Nat := if line then r else r / 2 * 2 + j / 16
def fftAt (line : Bool) (q j : Nat) : Nat := if line then j else 16 * q + j % 16

/-- **`wr.fft<n>`** in single precision, with the pointer in half `q` of register `r`. -/
theorem wr_fft (s : St) (hs : s.vra.size = 256) (ops : List OpRes) (line : Bool) (n r off pc : Nat) (hr : r < 8) (ho : off < 64) (o : OpRes)
    (h1 : ops.find? (fun o => 4 ≤ o.age) = some o) (h2 : o.kind = .cplx) (h3 : line = true ∨ n < 2) (h4 : o.vprec = .single) :
    ∃ t, doWrFft s ops line n r off pc = .ok t ∧ VraOnly s t ∧ (∀ j, j < 32 → t.vraWord (fftReg line r j) (fftAt line (off / 32) j) = o.v[2 * fftWord line n j]!) ∧
      ∀ r' w, r' < 8 → w < 32 → (∀ j, j < 32 → ¬ (r' = fftReg line r j ∧ w = fftAt line (off / 32) j)) → t.vraWord r' w = s.vraWord r' w := by
  obtain ⟨a, b, c⟩ := places_set s hs (fftReg line r) (fftAt line (off / 32)) (fun j => o.v[2 * fftWord line n j]!) (fun j => o.u[2 * fftWord line n j]!) 32
    (fun j hj => by cases line <;> simp only [fftReg, fftAt, if_true, if_false, Bool.false_eq_true] <;> omega)
    (fun i j hi hj => by cases line <;> simp only [fftReg, fftAt, if_true, if_false, Bool.false_eq_true] <;> omega)
  refine ⟨_, ?_, a, b, c⟩
  unfold doWrFft
  rw [h1]
  dsimp only
  rw [h2, h4]
  have k1 : (OpKind.cplx == OpKind.real) = false := rfl
  have k2 : (!line && decide (2 ≤ n)) = false := by
    rcases h3 with h | h
    · rw [h]; rfl
    · rw [decide_eq_false (by omega), Bool.and_false]
  rw [k1, k2]
  have k3 : ((Prec.single == Prec.single) = true) := rfl
  simp only [Bool.false_eq_true, if_false, if_true, k3]
  have ext : ∀ (f g : St → Nat → St) (l : List Nat) (t : St), (∀ t, ∀ j ∈ l, f t j = g t j) → l.foldl f t = l.foldl g t := by
    intro f g l
    induction l with
    | nil => intro t _; rfl
    | cons j l ih => intro t h; rw [List.foldl_cons, List.foldl_cons, h t j (.head _)]; exact ih _ fun t j hj => h t j (.tail _ hj)
  refine congrArg Except.ok (ext _ _ _ _ fun t j hj => ?_)
  have hj : j < 32 := List.mem_range.mp hj
  cases line
  · simp only [fftReg, fftAt, Bool.false_eq_true, if_false]
    rw [show off / 2 / 16 * 16 = 16 * (off / 32) by omega]
  · simp only [fftReg, fftAt, if_true]
    rw [show off / 2 / 32 * 32 + j = j by omega]

/-- Something is written to one register. -/
theorem wr_any (s : St) (hs : s.vra.size = 256) (r : Nat) (n : Array String) :
    let t := (List.range lineWords).foldl (fun t i => t.setVraWord r i 0#32 true) { s with notes := n }
    VraOnly { s with notes := n } t ∧ ∀ r' w, r' < 8 → w < 32 → r' ≠ r % 8 → t.vraWord r' w = s.vraWord r' w := by
  obtain ⟨a, b⟩ := words_set { s with notes := n } hs r (fun _ => 0#32) (fun _ => true) 32 (Nat.le_refl _)
  exact ⟨a, fun r' w hr hw h => (b r' w hr hw).trans (if_neg fun k => h k.1)⟩

end Vspa.Machine.Lines
