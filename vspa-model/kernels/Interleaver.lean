/-
The kernels of this folder that put half-words into another order, one behind the other, undo the interleaver of IEEE 802.11 for 20 MHz (docs/OWN_KERNELS.md; the layouts are in shuf96/README.md).
The interleaver is that of the encoder's model (docs/FECU.md), which is compared with the simulator, and `arrives_eq` has the standard's formula beside it. Each step of a chain is `LineKernel.made`, the words that the clause says of the kernel's output, so the theorems are about what a program gets that calls the kernels in this order.
They hold for every number of symbols that the kernels take, and for all contents; a minus zero (0x8000) becomes 0x0000 on the way (`clean_eq`).
-/
import VspaModel.Backend.LineClause
import VspaModel.Fecu.Coding
import Shuf96
import Shuf192
import Shuf192t
import Mix3
import Rows3

namespace Interleaver
open Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs Vspa.Backend Vspa.Backend.Pick

/-! ## The standard -/

/-- The interleaver of a symbol of 48 carriers with `b` coded bits each, as the model of the chip's encoder has it. -/
def block (b : Nat) : Fecu.Block := let s := max 1 (b / 2); ⟨s, 3 * b / s, 16⟩
theorem block_is : Fecu.block? 0 1 = some (block 2) ∧ Fecu.block? 0 2 = some (block 4) ∧ Fecu.block? 0 3 = some (block 6) := ⟨rfl, rfl, rfl⟩

/-- Where coded bit `k` of a symbol is sent: bit `j % b` of carrier `j / b`, for `j = arrives b k`. -/
def arrives (b k : Nat) : Nat := (block b).place k

/-- In the standard's words: with `N = 48 * b` and `s` half the bits of a carrier, bit `k` goes to `i` and then to `j`. -/
theorem arrives_eq : ∀ b ∈ [2, 4, 6], ∀ k < 48 * b, let N := 48 * b; let s := b / 2; let i := N / 16 * (k % 16) + k / 16
    arrives b k = s * (i / s) + (i + N - 16 * i / N) % s := by decide +kernel

/-- So the soft bit at place `arrives b k` is the one of coded bit `k`. -/
theorem arrives_sent {b : Nat} (hb : b ∈ [2, 4, 6]) {k : Nat} (hk : k < 48 * b) : (block b).source (arrives b k) = k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> exact Fecu.Block.source_place _ (by decide) hk

/-! ## One kernel -/

/-- Half-word `i` of a list of words. -/
def half (l : List Word) (i : Nat) : BitVec 16 := hw (fun j => l.getD j 0#32) i

/-- The words that a call with `n` rounds leaves in the output, by the words of the inputs. -/
def call (k : LineKernel) (n : Nat) (ins : List (List Word)) : List Word := k.made [BitVec.ofNat 32 n] ins

theorem clean_clean (h : BitVec 16) : clean (clean h) = clean h := by
  rw [clean_eq (clean h), clean_eq h]; split <;> simp_all

theorem merge_lo (a b : BitVec 16) : (mergeHalves a b).setWidth 16 = a := by
  unfold mergeHalves
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]
theorem merge_hi (a b : BitVec 16) : (mergeHalves a b >>> 16).setWidth 16 = b := by
  unfold mergeHalves
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show 16 + i < 32 by omega]

/-- Each half-word of the output is the one that the kernel's order says. -/
theorem half_call (P : Pick) (k : LineKernel) (h1 : k.shape = P.shape) (h2 : k.el = P.wordOut) (ok : P.ok = true) {n : Nat} (hn : n ≤ 65536) (ins : List (List Word)) {r h : Nat}
    (hr : r < n) (hh : h < 64 * P.outs.length) :
    half (call k n ins) (64 * P.outs.length * r + h) = clean (half (ins.getD (P.buf.eval [h]) []) (64 * P.unit * r + P.idx.eval [h])) := by
  have L0 := (P.ok_pos ok).1.1
  have en : (BitVec.ofNat 32 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  have hl : k.shape.lines n = P.outs.length * n := by rw [h1]; unfold Shape.lines; rw [P.outU ok]; rfl
  generalize hL : P.outs.length = L at *
  generalize hi : 64 * L * r + h = i
  have a1 : i / (64 * L) = r := by rw [← hi, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hh, Nat.add_zero]
  have a2 : i % (64 * L) = h := by rw [← hi, Nat.mul_add_mod, Nat.mod_eq_of_lt hh]
  have b1 : i / 64 / L = r := by rw [Nat.div_div_eq_div_mul, a1]
  have b2 : 64 * (i / 64 % L) + i % 64 = h := by rw [← a2, Nat.mod_mul]; omega
  have lt : i / 2 < 32 * (L * n) := by
    have := Nat.mul_le_mul_left (64 * L) (Nat.succ_le_of_lt hr)
    rw [Nat.mul_succ, Nat.mul_assoc 64 L n] at this
    omega
  have w : (call k n ins).getD (i / 2) 0#32 = P.wordOut (LineKernel.blockEnv ins) (i / 64) (i / 2 % 32) := by
    unfold call LineKernel.made
    show ((List.range (32 * k.shape.lines (BitVec.ofNat 32 n).toNat)).map _).getD _ _ = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by show i / 2 < 32 * k.shape.lines (BitVec.ofNat 32 n).toNat; rw [en, hl]; exact lt)]
    show k.el _ (k.shape.at _ (i / 2 / 32)) _ = _
    rw [h2, h1, show i / 2 / 32 = i / 64 by omega]; rfl
  have o : half (call k n ins) i = P.out (LineKernel.blockEnv ins) (i / 64 / L) (64 * (i / 64 % L) + i % 64) := by
    unfold half hw
    dsimp only
    rw [w]; unfold Pick.wordOut
    rw [merge_lo, merge_hi, hL]
    by_cases e : i % 2 = 0
    · rw [if_pos (by simp [e]), show 64 * (i / 64 % L) + 2 * (i / 2 % 32) = 64 * (i / 64 % L) + i % 64 by omega]
    · rw [if_neg (by simp [e]), show 64 * (i / 64 % L) + 2 * (i / 2 % 32) + 1 = 64 * (i / 64 % L) + i % 64 by omega]
  rw [o, b1, b2]
  unfold Pick.out Pick.src half
  congr 2
  funext x
  show (ins.getD _ []).getD (32 * (x / 32) + x % 32) _ = _
  rw [Nat.div_add_mod]

/-- A kernel that keeps every 3 lines among themselves. -/
theorem step3 (P : Pick) (k : LineKernel) (h1 : k.shape = P.shape) (h2 : k.el = P.wordOut) (ok : P.ok = true)
    (three : (decide (P.unit = 3) && decide (P.outs.length = 3) && (List.range 192).all fun h => P.buf.eval [h] == 0) = true)
    {n : Nat} (hn : n ≤ 65536) (x : List Word) {r h : Nat} (hr : r < n) (hh : h < 192) :
    half (call k n [x]) (192 * r + h) = clean (half x (192 * r + P.idx.eval [h])) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at three
  obtain ⟨⟨u, l⟩, b⟩ := three
  have := half_call P k h1 h2 ok hn [x] hr (h := h) (by rw [l]; exact hh)
  rw [l, u, b h hh] at this
  exact this

/-! ## Four times the shuffle of 96 -/

def four (n : Nat) (x : List Word) : List Word :=
  let s := fun y => call Shuf96.kernel n [y]
  s (s (s (s x)))

def o96 (h : Nat) : Nat := Shuf96.pick.idx.eval [h]

theorem shuf96 {n : Nat} (hn : n ≤ 65536) (x : List Word) {r h : Nat} (hr : r < n) (hh : h < 192) :
    half (call Shuf96.kernel n [x]) (192 * r + h) = clean (half x (192 * r + o96 h)) :=
  step3 Shuf96.pick Shuf96.kernel rfl rfl (by decide +kernel) (by decide +kernel) hn x hr hh

theorem o96_lt : ∀ h < 192, o96 h < 192 := by decide +kernel

theorem four_half {n : Nat} (hn : n ≤ 65536) (x : List Word) {r h : Nat} (hr : r < n) (hh : h < 192) :
    half (four n x) (192 * r + h) = clean (half x (192 * r + o96 (o96 (o96 (o96 h))))) := by
  have h1 := o96_lt h hh
  have h2 := o96_lt _ h1
  have h3 := o96_lt _ h2
  unfold four
  rw [shuf96 hn _ hr hh, shuf96 hn _ hr h1, shuf96 hn _ hr h2, shuf96 hn _ hr h3]
  simp only [clean_clean]

/-- What the four do: in each block of 96 the order of the standard for two bits on a carrier. -/
theorem o96_four : ∀ h < 192, o96 (o96 (o96 (o96 h))) = 96 * (h / 96) + arrives 2 (h % 96) ∧ arrives 2 (h % 96) < 96 := by decide +kernel

/-! ## The chains -/

/-- **QPSK**, two symbols in a round: `soft s j` is soft bit `j` of symbol `s` as it arrives, and coded bit `k` comes out at place `k`. -/
theorem qpsk {n : Nat} (hn : n ≤ 65536) (x : List Word) (soft : Nat → Nat → BitVec 16)
    (hx : ∀ s < 2 * n, ∀ j < 96, half x (96 * s + j) = soft s j) :
    ∀ s < 2 * n, ∀ k < 96, half (four n x) (96 * s + k) = clean (soft s (arrives 2 k)) := by
  intro s hs k hk
  obtain ⟨c1, c2⟩ := o96_four (96 * (s % 2) + k) (by omega)
  rw [show (96 * (s % 2) + k) / 96 = s % 2 by omega, show (96 * (s % 2) + k) % 96 = k by omega] at c1
  rw [show (96 * (s % 2) + k) % 96 = k by omega] at c2
  rw [show 96 * s + k = 192 * (s / 2) + (96 * (s % 2) + k) by omega, four_half hn x (by omega) (by omega), c1,
    show 192 * (s / 2) + (96 * (s % 2) + arrives 2 k) = 96 * s + arrives 2 k by omega, hx s hs _ c2]

def o192 (h : Nat) : Nat := Shuf192.pick.idx.eval [h]
def o192t (h : Nat) : Nat := Shuf192t.pick.idx.eval [h]

theorem shuf192 {n : Nat} (hn : n ≤ 65536) (x : List Word) {r h : Nat} (hr : r < n) (hh : h < 192) :
    half (call Shuf192.kernel n [x]) (192 * r + h) = clean (half x (192 * r + o192 h)) :=
  step3 Shuf192.pick Shuf192.kernel rfl rfl (by decide +kernel) (by decide +kernel) hn x hr hh
theorem shuf192t {n : Nat} (hn : n ≤ 65536) (x : List Word) {r h : Nat} (hr : r < n) (hh : h < 192) :
    half (call Shuf192t.kernel n [x]) (192 * r + h) = clean (half x (192 * r + o192t h)) :=
  step3 Shuf192t.pick Shuf192t.kernel rfl rfl (by decide +kernel) (by decide +kernel) hn x hr hh

/-- **16-QAM**, a symbol in a round. The input has bit 0 of the real and the imaginary part (`q`) of all 48 carriers, and then bit 1. -/
def qam16Chain (n : Nat) (x : List Word) : List Word :=
  let s := fun y => call Shuf192.kernel n [y]
  call Shuf192t.kernel n [s (s (s (s x)))]

theorem qam16 {n : Nat} (hn : n ≤ 65536) (x : List Word) (soft : Nat → Nat → BitVec 16)
    (hx : ∀ s < n, ∀ c < 48, ∀ q < 2, ∀ b < 2, half x (192 * s + 96 * b + 2 * c + q) = soft s (4 * c + 2 * q + b)) :
    ∀ s < n, ∀ k < 192, half (qam16Chain n x) (192 * s + k) = clean (soft s (arrives 4 k)) := by
  intro s hs k hk
  have l : ∀ h < 192, o192 h < 192 ∧ o192t h < 192 := by decide +kernel
  have c : ∀ h < 192, let j := arrives 4 h; o192 (o192 (o192 (o192 (o192t h)))) = 96 * (j % 2) + 2 * (j / 4) + j / 2 % 2 ∧ j < 192 := by decide +kernel
  have h0 := (l k hk).2
  have h1 := (l _ h0).1
  have h2 := (l _ h1).1
  have h3 := (l _ h2).1
  obtain ⟨c1, c2⟩ := c k hk
  unfold qam16Chain
  rw [shuf192t hn _ hs hk, shuf192 hn _ hs h0, shuf192 hn _ hs h1, shuf192 hn _ hs h2, shuf192 hn _ hs h3, c1]
  simp only [clean_clean]
  generalize arrives 4 k = j at c2 ⊢
  rw [show 192 * s + (96 * (j % 2) + 2 * (j / 4) + j / 2 % 2) = 192 * s + 96 * (j % 2) + 2 * (j / 4) + j / 2 % 2 by omega,
    hx s hs _ (by omega) _ (by omega) _ (by omega), show 4 * (j / 4) + 2 * (j / 2 % 2) + j % 2 = j by omega]

/-- **64-QAM**, two symbols in a round of the first four calls. `a`, `b`, `c` have the three bits of the real and the imaginary part of each carrier, `front` is what stands in the 3 lines before the output of `mix3`. -/
def qam64Chain (n : Nat) (front a b c : List Word) : List Word :=
  call Rows3.kernel (3 * n) [front ++ call Mix3.kernel (3 * n) [four n a, four n b, four n c]]

/-- Which half-word of `mix3`'s output, from the one that `rows3`'s pointer means. -/
def oRows (h : Nat) : Nat := Rows3.pick.idx.eval [h] - 192
def oMix (h : Nat) : Nat := Mix3.pick.idx.eval [h]
def bMix (h : Nat) : Nat := Mix3.pick.buf.eval [h]

theorem half_append (f l : List Word) (hf : f.length = 96) (i : Nat) : half (f ++ l) (192 + i) = half l i := by
  unfold half hw
  have : (f ++ l).getD ((192 + i) / 2) 0#32 = l.getD (i / 2) 0#32 := by
    rw [show (192 + i) / 2 = f.length + i / 2 by omega, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
  dsimp only
  rw [this, show (192 + i) % 2 = i % 2 by omega]

theorem rows3 {n : Nat} (hn : n ≤ 65536) (f x : List Word) (hf : f.length = 96) {r h : Nat} (hr : r < n) (hh : h < 192) :
    half (call Rows3.kernel n [f ++ x]) (192 * r + h) = clean (half x (192 * r + oRows h)) := by
  have g : ∀ h < 192, 192 ≤ Rows3.pick.idx.eval [h] := by decide +kernel
  have := g h hh
  rw [step3 Rows3.pick Rows3.kernel rfl rfl (by decide +kernel) (by decide +kernel) hn _ hr hh,
    show 192 * r + Rows3.pick.idx.eval [h] = 192 + (192 * r + oRows h) by unfold oRows; omega, half_append f x hf]

theorem mix3 {n : Nat} (hn : n ≤ 65536) (xs : List (List Word)) {r h : Nat} (hr : r < n) (hh : h < 192) :
    half (call Mix3.kernel n xs) (192 * r + h) = clean (half (xs.getD (bMix h) []) (64 * r + oMix h)) :=
  half_call Mix3.pick Mix3.kernel rfl rfl (by decide +kernel) hn xs hr hh

theorem qam64 {n : Nat} (hn : 3 * n ≤ 65536) (front a b c : List Word) (hf : front.length = 96) (soft : Nat → Nat → BitVec 16)
    (hx : ∀ s < 2 * n, ∀ i < 48, ∀ q < 2, ∀ p < 3, half ([a, b, c].getD p []) (96 * s + 2 * i + q) = soft s (6 * i + 3 * q + p)) :
    ∀ s < 2 * n, ∀ k < 288, half (qam64Chain n front a b c) (288 * s + k) = clean (soft s (arrives 6 k)) := by
  intro s hs k hk
  have l : ∀ h < 192, oRows h < 192 ∧ oMix h < 64 ∧ bMix h < 3 := by decide +kernel
  -- Two symbols are three rounds of the last two kernels: `t` in the round `v`, and then place `u` of one of the levels.
  have m : ∀ h < 576, let v := h / 192; let t := oRows (h % 192); let u := o96 (o96 (o96 (o96 (64 * v + oMix t)))); let j := arrives 6 (h % 288)
      u = 96 * (h / 288) + 2 * (j / 6) + j / 3 % 2 ∧ bMix t = j % 3 ∧ j < 288 := by decide +kernel
  generalize hh : 288 * (s % 2) + k = h
  have h5 : h < 576 := by omega
  obtain ⟨c1, c2, c3⟩ := m h h5
  have t1 := (l (h % 192) (by omega)).1
  have t2 := (l _ t1).2.1
  unfold qam64Chain
  rw [show 288 * s + k = 192 * (3 * (s / 2) + h / 192) + h % 192 by omega, rows3 hn _ _ hf (by omega) (by omega), mix3 hn _ (by omega) t1, c2,
    show 64 * (3 * (s / 2) + h / 192) + oMix (oRows (h % 192)) = 192 * (s / 2) + (64 * (h / 192) + oMix (oRows (h % 192))) by omega]
  have pickOne : ∀ p < 3, [four n a, four n b, four n c].getD p [] = four n ([a, b, c].getD p []) := fun p hp => by
    match p, hp with
    | 0, _ | 1, _ | 2, _ => rfl
  rw [pickOne _ (Nat.mod_lt _ (by decide)), four_half (by omega) _ (by omega) (by omega), c1]
  simp only [clean_clean]
  rw [show h % 288 = k by omega] at c3 ⊢
  generalize arrives 6 k = j at c3 ⊢
  rw [show 192 * (s / 2) + (96 * (h / 288) + 2 * (j / 6) + j / 3 % 2) = 96 * s + 2 * (j / 6) + j / 3 % 2 by omega,
    hx s hs _ (by omega) _ (by omega) _ (Nat.mod_lt _ (by decide)), show 6 * (j / 6) + 3 * (j / 3 % 2) + j % 3 = j by omega]

end Interleaver
