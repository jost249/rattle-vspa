/-
Filters with `T` real taps for complex samples, half_fixed: `y[j] = h[0] x[j] + … + h[T-1] x[j+T-1]`. One formula, one description for the check of the text, and one proof that the
two agree, for every `T` up to 33. What is left for a length is the text: `kernel` asks for the runs of the checks on it, and kernels/fir makes both the text and the file with those runs.
The script that writes the text is not trusted; a text that computes something else is refused.
-/
import VspaModel.Backend.LineKernel

namespace Vspa.Backend.Fir
open Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs
open Vspa.Arith.Lane (srcConv zero rmad)

def A (n : Nat) : Reg := ⟨true, n⟩

/-- Sample `j` of buffer `b`, a word: the real part in the lower half. -/
def sample (e : Env) (b j : Nat) : Word := e b (j / 32) (j % 32)

/-- Tap `k`, two in each word. -/
def tap (e : Env) (k : Nat) : BitVec 16 := hw (e 1 0) k

/-- Part `p` (0 real, 1 imaginary) of the first `k` products for output sample `j`, added up. `rmad` rounds each step as the arithmetic unit does. -/
def firSum (e : Env) (j p : Nat) : Nat → Word
  | 0 => zero
  | k + 1 => rmad (rdH .halfFixed (tap e k)) (rdH .halfFixed (hw (fun _ => sample e 0 (j + k)) p)) (firSum e j p k)

/-- Output sample `j` of the filter with `T` taps. -/
def fir (T : Nat) (e : Env) (j : Nat) : Word := mergeHalves (conv .halfFixed (firSum e j 0 T)) (conv .halfFixed (firSum e j 1 T))

/-- Half `q` of R0 after `k` times `ror`. -/
def win : Nat → Nat → Tm
  | 0, q => .ld 0 0 q
  | k + 1, q => .win (k + 1) (.ld 0 0 0) (.ld 0 0 1) (.ld 0 1 0) (.ld 0 1 1) q

def sumT : Nat → Tm
  | 0 => .rd .zeros {} 2 .halfFixed 0 .nil .nil .nil .nil
  | k + 1 => .au .rmad (.rd .hword {} 0 .halfFixed k (.fix 1 0 0) (.fix 1 0 1) .nil .nil) (.rd .straight {} 1 .halfFixed 0 (win k 0) (win k 1) .nil .nil) (sumT k)

/-- `a` is how many lines of `x` are read ahead, `more` are registers that the text changes beside the pointers. -/
def shape (T a : Nat) (more : List Reg := []) : Shape where
  out := A 0
  bufs := [{ ptr := A 1, ahead := a }, { ptr := A 2, fixed := true, ahead := 1 }]
  unit := 2
  clob := [A 0, A 1, A 2] ++ more
  want := (.wr .straight .halfFixed 0 (sumT T), .wr .straight .halfFixed 1 (sumT T))

/-- The window: word `w` of R0 is sample `w + k` from the line's first on. -/
theorem win_val (e : Env) (i k w : Nat) (hk : k ≤ 32) (hw : w < 32) : join ((win k 0).val e i) ((win k 1).val e i) ((Tm.nil).val e i) ((Tm.nil).val e i) w = sample e 0 (32 * i + w + k) := by
  have ld : ∀ (l h j : Nat), h < 2 → j < 16 → (Tm.ld 0 l h).val e i j = sample e 0 (32 * i + 32 * l + 16 * h + j) := fun l h j hh hj => by
    show e 0 ((i : Int) + (l : Int)).toNat (16 * h + j) = e 0 _ _
    rw [show ((i : Int) + (l : Int)).toNat = (32 * i + 32 * l + 16 * h + j) / 32 by omega, show 16 * h + j = (32 * i + 32 * l + 16 * h + j) % 32 by omega]
  cases k with
  | zero =>
    unfold join win
    split
    · refine (ld 0 0 w (by decide) (by omega)).trans ?_; congr 1
    · refine (ld 0 1 (w - 16) (by decide) (by omega)).trans ?_; congr 1; omega
  | succ k =>
    have ring : ∀ q j, 16 * q + j = w → (win (k + 1) q).val e i j = sample e 0 (32 * i + w + (k + 1)) := fun q j h => by
      show join ((Tm.ld 0 (0 : Nat) 0).val e i) ((Tm.ld 0 (0 : Nat) 1).val e i) ((Tm.ld 0 (1 : Nat) 0).val e i) ((Tm.ld 0 (1 : Nat) 1).val e i) ((16 * q + j + (k + 1)) % 64) = _
      rw [h, show (w + (k + 1)) % 64 = w + (k + 1) by omega]
      unfold join
      split
      · rw [ld 0 0 _ (by decide) (by omega)]; congr 1; omega
      · split
        · rw [ld 0 1 _ (by decide) (by omega)]; congr 1; omega
        · split
          · rw [ld 1 0 _ (by decide) (by omega)]; congr 1; omega
          · rw [ld 1 1 _ (by decide) (by omega)]; congr 1; omega
    unfold join
    split
    · exact ring 0 w (by omega)
    · exact ring 1 (w - 16) (by omega)

theorem hw_half (x : Nat → Word) (w p : Nat) (hp : p < 2) : hw x (2 * w + p) = hw (fun _ => x w) p := by
  unfold hw; rw [show (2 * w + p) / 2 = w by omega, show (2 * w + p) % 2 = p % 2 by omega]

theorem sum_val (e : Env) (i j p : Nat) (hj : j < 32) (hp : p < 2) : ∀ k, k ≤ 33 → (sumT k).val e i (2 * j + p) = firSum e (32 * i + j) p k
  | 0, _ => rd_zeros 2 (by decide) _ _ _ _ (by omega)
  | k + 1, hk => by
    show rmad (rdVal .hword {} 0 .halfFixed k (join ((Tm.fix 1 0 0).val e i) ((Tm.fix 1 0 1).val e i) ((Tm.nil).val e i) ((Tm.nil).val e i)) (2 * j + p))
      (rdVal .straight {} 1 .halfFixed 0 (join ((win k 0).val e i) ((win k 1).val e i) ((Tm.nil).val e i) ((Tm.nil).val e i)) (2 * j + p)) ((sumT k).val e i (2 * j + p)) = _
    rw [rd_hword _ (by decide) _ (by omega) _ _ (by omega), rd_straight 1 (by decide) _ (by decide) 0 (by decide) _ _ (by omega), sum_val e i j p hj hp k (by omega),
      hw_congr _ _ (join_fix e i 1 0 _ _) k (by omega), hw_half _ _ _ hp, win_val e i k j (by omega) hj]
    rfl

theorem fir_congr {T : Nat} {e e' : Env} (j : Nat) (h0 : ∀ k, k < T → sample e 0 (j + k) = sample e' 0 (j + k)) (h1 : ∀ k, k < T → tap e k = tap e' k) : fir T e j = fir T e' j := by
  have : ∀ p k, k ≤ T → firSum e j p k = firSum e' j p k := by
    intro p k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; unfold firSum; rw [h0 k (by omega), h1 k (by omega), ih (by omega)]
  unfold fir
  rw [this 0 T (Nat.le_refl _), this 1 T (Nat.le_refl _)]

/-- The kernel of a text: two lines of `y` in a round, `y`, `x`, `h` in `a0`, `a1`, `a2` and the rounds in `g0`. -/
def kernel (T a : Nat) (more : List Reg) (hT : T ≤ 33) (ha : 2 ≤ a) (source : String) (prog : MProg) (entry : String) (pc : Nat) (plan splan : Walk.Plan)
    (label : prog.labels.lookup entry = some pc)
    (taken : accepts prog.code prog.loopEnd plan pc (shape T a more) = true)
    (stored : Walk.okAreas prog.code prog.loopEnd splan pc [⟨⟨true, 0⟩, true, 0, 2⟩] = true)
    (counts : plan.count = some ⟨false, 0⟩ ∧ splan.count = some ⟨false, 0⟩)
    (small : 2 * 65536 + a ≤ 2 ^ 24)
    (free : more.all (fun r => if r.isA then decide (r.n < 12) else decide (r.n < 8)) = true)
    (modes : Modes.keeps prog.code = true)
    (stepped : (Walk.okSteps prog.code prog.loopEnd plan pc (shape T a more).reaches && (shape T a more).allUsed) = true) : LineKernel where
  source := source
  prog := prog
  entry := entry
  pc := pc
  plan := plan
  splan := splan
  shape := shape T a more
  el := fun e i j => fir T e (32 * i + j)
  label := label
  taken := taken
  word := fun e i j hj => (want_straight _ (shape T a more) .halfFixed (by decide) (sumT T) rfl i j hj).trans (by
    rw [show 2 * j = 2 * j + 0 from rfl, sum_val _ i j 0 hj (by decide) T hT, show 2 * j + 0 + 1 = 2 * j + 1 from rfl, sum_val _ i j 1 hj (by decide) T hT]
    exact fir_congr _ (fun _ _ => rfl) (fun _ _ => rfl))
  sees := fun n e e' h i j hi hj => by
    have hi : i < 2 * n + 0 := hi
    refine fir_congr _ (fun k hk => ?_) (fun k hk => ?_)
    · exact h 0 _ _ _ rfl (by show (32 * i + j + k) / 32 < 2 * n + a; omega) (Nat.mod_lt _ (by decide))
    · exact hw_congr _ _ (fun w hw => h 1 _ 0 w rfl (by show 0 < 1; decide) hw) k (by omega)
  stored := stored
  counts := counts
  ptrs := ⟨rfl, rfl⟩
  small := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨by show 2 ≤ 5; decide, fun r hr => ?_⟩, by show 2 * 65536 + 0 ≤ 2 ^ 24; decide⟩, fun b hb => ?_⟩
    · rcases List.mem_append.mp (show r ∈ [A 0, A 1, A 2] ++ more from hr) with hr | hr
      · exact (by decide : ∀ r ∈ [A 0, A 1, A 2], (if r.isA then decide (r.n < 12) else decide (r.n < 8)) = true) r hr
      · exact List.all_eq_true.mp free r hr
    have hb : b ∈ ([{ ptr := A 1, ahead := a }, { ptr := A 2, fixed := true, ahead := 1 }] : List Buf) := hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact small
    · show 2 * 65536 + 1 ≤ 2 ^ 24; decide
  modes := .inl modes
  stepped := stepped

end Vspa.Backend.Fir
