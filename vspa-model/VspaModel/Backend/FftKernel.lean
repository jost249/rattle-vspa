/-
FFT kernels of `2 ^ m` points: a whole transform that stays in the registers (`m` = 4, 5, 6), or some stages of a longer one, from memory to memory. Samples in half_fixed, all else in single precision,
in natural order. One formula, one description of the lines (`Pass`), and one proof that the two agree; what is left for a kernel is its text and what its registers hold, and Lean runs the checks on both.
The texts come from generators (kernels/fft64/gen.py, kernels/fft128_1/gen.py), which are not trusted.

The formula is the network of butterflies with the chip's rounding; that the network without rounding is the DFT, or the inverse one without its factor `1 / 2 ^ m`, says `Vspa.Arith.Dft.exact_dft`: it is the table that makes the difference.
Passes one behind the other are the network (`Dft.stages_stages`).
-/
import VspaModel.Backend.Formula
import VspaModel.Proofs.LineFft
import VspaModel.Arith.DftPass

namespace Vspa.Backend.Fft
open Vspa Vspa.Machine Vspa.Machine.Lines Vspa.Proofs
open Vspa.Arith.Lane (srcConv zero)
open Vspa.Arith.Dft (net stages stages_congr stages_map)

def A (n : Nat) : Reg := ⟨true, n⟩

/-! ## The contract -/

/-- Sample `a` of the input, two half words. -/
def sample (x : Nat → Nat → Word) (a : Nat) : Cx2 := cplx true x a
/-- The line of the table for butterfly `p` of stage `s` (from 0): one line for each of the stages 0 to 3, then 2, 4, 8 and so on. The table for fewer points is the beginning of the one for more. -/
def line (s p : Nat) : Nat := if s < 4 then s else 2 ^ (s - 3) + 2 + p / 8 % 2 ^ (s - 3)
def tab (w : Nat → Nat → Word) (s p : Nat) : Cx2 × Cx2 := factor (w (line s p)) (p % 8)
/-- Lines of the table that the first `s` stages need. -/
def rows (s : Nat) : Nat := if s ≤ 4 then s else 2 ^ (s - 3) + 2

/-- Place `k` of transform `i` after `d` stages of the network of `2 ^ m` points, the first with number `s0`; the input is half_fixed or what earlier stages left in single precision. -/
def stagesOf (m s0 d : Nat) (half : Bool) (x w : Nat → Nat → Word) (i k : Nat) : Cx2 := stages up down (tab w) m s0 (fun j => cplx half x (2 ^ m * i + j)) d k
/-- Word `j` of line `i` of the output: the results of all transforms, one behind the other. -/
def wordOut (m s0 d : Nat) (half : Bool) (x w : Nat → Nat → Word) (i j : Nat) : Word :=
  let z := stagesOf m s0 d half x w ((16 * i + j / 2) / 2 ^ m) ((16 * i + j / 2) % 2 ^ m)
  if j % 2 = 0 then z.1 else z.2

/-- Output `k` of transform `i`, of samples in half_fixed. -/
def fft (m : Nat) (x w : Nat → Nat → Word) (i k : Nat) : Cx2 := net up down (tab w) m (fun j => sample x (2 ^ m * i + j)) m k
theorem fft_is (m : Nat) (x w : Nat → Nat → Word) (i k : Nat) : fft m x w i k = stagesOf m 0 m true x w i k := Arith.Dft.net_stages _ _ _ _ _ _ _

/-! ## A kernel's lines -/

structure Pass where
  m : Nat
  s0 : Nat
  d : Nat
  half : Bool
  /-- The two halves of each line that a round writes. A round takes as many samples as it writes results. -/
  lines : List (Hr × Hr)
  /-- The order of the stores, if it is not that of the lines (`Shape.order`). -/
  order : List Nat := []

namespace Pass
variable (P : Pass)

/-- Lines of the input in a round. -/
def unit : Nat := if P.half then P.lines.length / 2 else P.lines.length

def shape : Shape where
  out := A 0
  bufs := [{ ptr := A 1 }, { ptr := A 2, fixed := true, ahead := rows (P.s0 + P.d) }]
  unit := P.unit
  clob := [A 0, A 1, A 2]
  want := (.nil, .nil)
  outs := P.lines.map fun l => (l.1.tm, l.2.tm)
  order := P.order

/-- What place `g` of a round has to be, as butterflies. -/
def goal (g : Nat) : Ex := stages (.bf false) (.bf true) (fun s p => (line s p, p % 8)) P.m P.s0 (fun j => .inp P.half (2 ^ P.m * (g / 2 ^ P.m) + j)) P.d (g % 2 ^ P.m)

/-- **The check**: the lines are what the network says, element by element, and the table is long enough. -/
def ok : Bool :=
  decide (0 < P.lines.length) && 16 * P.lines.length % 2 ^ P.m == 0 && (!P.half || P.lines.length % 2 == 0) && decide (P.s0 + P.d ≤ P.m) &&
  (P.lines.all fun l => l.1.ok && l.2.ok) &&
  ((List.range P.lines.length).all fun q => (List.range 8).all fun c =>
    let l := P.lines.getD q (.mem 0 0, .mem 0 0)
    decide (l.1.el c = P.goal (16 * q + c)) && decide (l.2.el c = P.goal (16 * q + 8 + c))) &&
  (List.range P.d).all fun s => (List.range (2 ^ (P.m - 1))).all fun p => decide (line (P.s0 + s) p < rows (P.s0 + P.d))

theorem goal_val (e : Env) (t g : Nat) : (P.goal g).val (e 0) (e 1) t =
    stages up down (tab (e 1)) P.m P.s0 (fun j => cplx P.half (e 0) ((if P.half then 32 else 16) * t + (2 ^ P.m * (g / 2 ^ P.m) + j))) P.d (g % 2 ^ P.m) :=
  stages_map _ _ _ _ (Ex.val (e 0) (e 1) t) (fun f : Nat × Nat => factor (e 1 f.1) f.2) (fun _ _ _ => rfl) (fun _ _ _ => rfl) P.s0 _ P.d _

theorem word (h : P.ok = true) (e : Env) (i j : Nat) (hj : j < 32) : wantW e P.shape i j = wordOut P.m P.s0 P.d P.half (e 0) (e 1) i j := by
  unfold ok at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h5⟩, h6⟩, -⟩ := h
  have hU : P.shape.many = true := by
    show (!P.shape.outs.isEmpty) = true
    show (!(P.lines.map _).isEmpty) = true
    cases hl : P.lines with
    | nil => rw [hl] at h1; exact absurd h1 (by decide)
    | cons _ _ => rfl
  have hO : P.shape.outU = P.lines.length := by
    rw [(Shape.outU_many hU).1]; exact List.length_map _
  generalize hq : i % P.lines.length = q
  have q1 : q < P.lines.length := by rw [← hq]; exact Nat.mod_lt _ h1
  have hget : P.lines[q]? = some (P.lines.getD q (.mem 0 0, .mem 0 0)) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem q1]; rfl
  have l6 := h6 q q1 (j % 16 / 2) (by omega)
  generalize hl : P.lines.getD q (.mem 0 0, .mem 0 0) = l at hget l6
  have l5 := h5 l (List.mem_of_getElem? hget)
  have val : wantW e P.shape i j = (if j < 16 then l.1.tm else l.2.tm).val e ((P.unit * (i / P.lines.length) : Nat) : Int) (j % 16) := by
    unfold wantW
    rw [if_pos hU, hO, hq, show P.shape.outs = P.lines.map fun l => (l.1.tm, l.2.tm) from rfl, List.getElem?_map, hget]
    show (if j < 16 then l.1.tm.val e ((P.unit * (i / P.lines.length) : Nat) : Int) j else l.2.tm.val e ((P.unit * (i / P.lines.length) : Nat) : Int) (j - 16)) = _
    split
    · rw [show j % 16 = j by omega]
    · rw [show j % 16 = j - 16 by omega]
  -- place `g` of the round is place `16 i + j / 2` of all
  have key : ∀ g, g = 16 * q + j / 2 → (P.goal g).val (e 0) (e 1) (P.unit * (i / P.lines.length)) = stagesOf P.m P.s0 P.d P.half (e 0) (e 1) ((16 * i + j / 2) / 2 ^ P.m) ((16 * i + j / 2) % 2 ^ P.m) := by
    intro g hg
    rw [goal_val]
    have u : (if P.half then 32 else 16) * (P.unit * (i / P.lines.length)) = 16 * P.lines.length * (i / P.lines.length) := by
      unfold unit
      cases hh : P.half
      · simp only [Bool.false_eq_true, if_false]; rw [Nat.mul_assoc]
      · rw [hh] at h3
        simp only [if_true, ← Nat.mul_assoc]
        congr 1
        have : P.lines.length % 2 = 0 := by simpa using h3
        omega
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h2
    have hi : 16 * i + j / 2 = 2 ^ P.m * (c * (i / P.lines.length)) + g := by
      rw [← Nat.mul_assoc, ← hc, hg, ← hq, Nat.mul_assoc]
      have := Nat.div_add_mod i P.lines.length
      omega
    rw [u, hc, hi, Nat.mul_add_div (Nat.two_pow_pos _), Nat.mul_add_mod]
    unfold stagesOf
    congr 1
    funext a
    congr 1
    rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  rw [val]
  unfold wordOut
  dsimp only
  rw [← key _ rfl]
  have el : ∀ r : Hr, r.ok = true → r.el (j % 16 / 2) = P.goal (16 * q + j / 2) → r.tm.val e ((P.unit * (i / P.lines.length) : Nat) : Int) (j % 16) =
      if j % 2 = 0 then ((P.goal (16 * q + j / 2)).val (e 0) (e 1) (P.unit * (i / P.lines.length))).1 else ((P.goal (16 * q + j / 2)).val (e 0) (e 1) (P.unit * (i / P.lines.length))).2 := by
    intro r hr hg
    rw [← hg, ← Hr.el_val e _ r hr _ (by omega)]
    unfold eltS
    split
    · dsimp only; congr 1; omega
    · dsimp only; congr 1; omega
  by_cases hj' : j < 16
  · rw [if_pos hj']
    exact el _ l5.1 (by rw [l6.1]; congr 1; omega)
  · rw [if_neg hj']
    exact el _ l5.2 (by rw [l6.2]; congr 1; omega)

/-- The formula looks only at the lines that the contract lets it see. -/
theorem sees (h : P.ok = true) (n : Nat) (e e' : Env) (he : ∀ b bf i w, P.shape.bufs[b]? = some bf → i < bf.lines P.shape n → w < 32 → e b i w = e' b i w) (i j : Nat) (hi : i < P.shape.lines n) (hj : j < 32) :
    wordOut P.m P.s0 P.d P.half (e 0) (e 1) i j = wordOut P.m P.s0 P.d P.half (e' 0) (e' 1) i j := by
  unfold ok at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, -⟩, h7⟩ := h
  have hU : P.shape.many = true := by
    show (!(P.lines.map _).isEmpty) = true
    cases hl : P.lines with
    | nil => rw [hl] at h1; exact absurd h1 (by decide)
    | cons _ _ => rfl
  have hO : P.shape.outU = P.lines.length := by
    rw [(Shape.outU_many hU).1]; exact List.length_map _
  have hi : i < P.lines.length * n := by unfold Shape.lines at hi; rw [hO] at hi; exact hi
  have hT : ∀ s p, P.s0 ≤ s → s < P.s0 + P.d → p < 2 ^ (P.m - 1) → tab (e 1) s p = tab (e' 1) s p := fun s p s1 s2 hp => by
    have hl := h7 (s - P.s0) (by omega) p hp
    rw [show P.s0 + (s - P.s0) = s by omega] at hl
    have g := fun w hw => he 1 _ (line s p) w rfl (by show _ < rows (P.s0 + P.d); exact hl) hw
    unfold tab factor
    rw [g _ (by omega), g _ (by omega), g _ (by omega), g _ (by omega)]
  have hX : ∀ a, a < 16 * P.lines.length * n → cplx P.half (e 0) a = cplx P.half (e' 0) a := fun a ha => by
    have g := fun l w hl hw => he 0 _ l w rfl (by show _ < P.unit * n + 0; exact hl) hw
    unfold cplx
    unfold unit at g
    cases hh : P.half
    · rw [hh] at g
      simp only [Bool.false_eq_true, if_false] at g ⊢
      have : a / 16 < P.lines.length * n + 0 := by rw [Nat.mul_assoc] at ha; omega
      rw [g _ _ this (by omega), g _ _ this (by omega)]
    · rw [hh] at g h3
      simp only [if_true] at g ⊢
      have : a / 32 < P.lines.length / 2 * n + 0 := by
        have : P.lines.length % 2 = 0 := by simpa using h3
        rw [show 16 * P.lines.length = 32 * (P.lines.length / 2) by omega, Nat.mul_assoc] at ha; omega
      have g' : ∀ c, c < 2 → hw (e 0 (a / 32)) (2 * (a % 32) + c) = hw (e' 0 (a / 32)) (2 * (a % 32) + c) := fun c hc => by unfold hw; rw [g _ _ this (by omega)]
      have g0 := g' 0 (by decide)
      rw [Nat.add_zero] at g0
      rw [g0, g' 1 (by decide)]
  unfold wordOut stagesOf
  dsimp only
  rw [stages_congr _ _ _ P.s0 (fun a ha => hX _ ?_) P.d h4 hT _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h2
  have g1 : 16 * i + j / 2 < 2 ^ P.m * (c * n) := by rw [← Nat.mul_assoc, ← hc, Nat.mul_assoc]; omega
  have g2 := Nat.mul_le_mul_left (2 ^ P.m) (Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul g1))
  rw [Nat.mul_succ] at g2
  rw [hc, Nat.mul_assoc]; omega
end Pass

/-! ## What the texts have in their registers

All the kernels work alike: 64 samples in the four registers R0 to R3, and every stage takes them through four `cmad`. `lay` follows a pass through its stages; nothing about it has to be proved, since `Pass.ok` looks at what comes out. -/

/-- `cmad` `i` of a stage takes its first operands from half `fst` of the four registers, counted 0 to 7, and the second ones from half `snd`. With less than 64 points several transforms are in the registers. -/
def fst (m i : Nat) : Nat := let a := min m 6; 2 ^ (a - 3) * (i / 2 ^ (a - 4)) + i % 2 ^ (a - 4)
def snd (m i : Nat) : Nat := fst m i + 2 ^ (min m 6 - 4)

/-- A register: the line of the round's results that it would be now, and its halves. -/
abbrev Held := Nat × Hr × Hr
def Held.at (R : List Held) (h : Nat) : Hr := let r := R.getD (h / 2) (0, .mem 0 0, .mem 0 0); if h % 2 = 0 then r.2.1 else r.2.2

/-- The registers after stage `s`, from what each `cmad` gives: `ps i` is the half line of the round that its first operands are, `mk i n h` what `wr.fft<n>` puts into half `h`. -/
def put (m s : Nat) (ps : Nat → Nat) (mk : Nat → Nat → Nat → Hr) : List Held :=
  let T := fun i => ps i / 2 ^ (m - 3) * 2 ^ (m - 4)
  let p := fun i => ps i % 2 ^ (m - 3)
  if s < 4 then (List.range 4).map fun i => (T i + p i, mk i (s + 1) 0, mk i (s + 1) 1)
  else (List.range 4).map fun r =>
    let i := r / 2 * 2
    let l := 2 ^ (s - 4)
    (T i + 2 * l * (p i / 2 / l) + p i / 2 % l + r % 2 * l, mk i 0 (2 + r % 2), mk (i + 1) 0 (2 + r % 2))

/-- Stage 0, from quarters `us i` and `vs i` of the input lines. -/
def lay0 (m : Nat) (us vs : Nat → Nat) : List Held := put m 0 us fun i n h => .first n h (vs i) (line 0 0) (us i)
/-- Stage `s` behind the first. -/
def lay1 (m s : Nat) (R : List Held) : List Held :=
  let half := fun h : Nat => 2 * (R.getD (h / 2) (0, .mem 0 0, .mem 0 0)).1 + h % 2
  put m s (fun i => half (fst m i)) fun i n h => .next n h (snd m i % 2) (Held.at R (snd m i)) (line s (8 * (half (fst m i) % 2 ^ (m - 3)))) (fst m i % 2) (Held.at R (fst m i))
/-- Stages `s` to `s + d - 1`. -/
def lays (m : Nat) : Nat → Nat → List Held → List Held
  | _, 0, R => R
  | s, d + 1, R => lays m (s + 1) d (lay1 m s R)
/-- A load of four lines, `2 ^ m / 64` lines apart. -/
def loads (m r : Nat) : List Held := (List.range 4).map fun j => let l := r + 2 ^ (m - 6) * j; (l, .mem l 0, .mem l 1)

/-- The pass whose groups of 64 samples leave these registers. Every group stores its four lines in the order of their places. -/
def passOf (m s0 d : Nat) (half : Bool) (groups : List (List Held)) : Pass :=
  let all := groups.flatten
  let order := groups.flatMap fun g => (List.range all.length).filter fun l => g.any (·.1 == l)
  { m := m, s0 := s0, d := d, half := half, order := if order = List.range all.length then [] else order
    lines := (List.range all.length).map fun l => (all.find? fun r => r.1 == l).elim (.mem 0 0, .mem 0 0) (·.2) }

/-- The transforms of 16, 32 and 64 points: 64 samples in a round. -/
def whole (m : Nat) : Pass := passOf m 0 m true [lays m 1 (m - 1) (lay0 m (fst m) (snd m))]
/-- The first stages of 128 (three) and 256 points (two). -/
def head128 : Pass := passOf 7 0 3 true ((List.range 2).map fun r => lays 7 1 2 (lay0 7 (fun i => 2 * i + r) (fun i => 2 * i + r + 8)))
def head256 : Pass := passOf 8 0 2 true ((List.range 4).map fun r => lays 8 1 1 (lay0 8 (fun i => 2 * r + i % 2 + 8 * (i / 2)) (fun i => 2 * r + i % 2 + 8 * (i / 2) + 16)))
/-- Stages `s0` and `s0 + 1` of `2 ^ m` points, from memory. -/
def two (m s0 : Nat) : Pass := passOf m s0 2 false ((List.range (2 ^ (m - 6))).map fun r => lays m s0 2 (loads m r))

example : ([4, 5, 6].map fun m => (whole m).ok) = [true, true, true] := by decide +kernel
example : [head128, two 7 3, two 7 5].map Pass.ok = [true, true, true] := by decide +kernel
example : [head256, two 8 2, two 8 4, two 8 6].map Pass.ok = [true, true, true, true] := by decide +kernel

/-- The kernel of a text: `y`, `x`, the table in `a0`, `a1`, `a2` and the rounds in `g0`. -/
def kernel (P : Pass) (ok : P.ok = true) (source : String) (prog : MProg) (entry : String) (plan splan : Walk.Plan)
    (label : prog.labels.lookup entry = some 0)
    (taken : accepts prog.code prog.loopEnd plan 0 P.shape = true)
    (stored : Walk.okAreas prog.code prog.loopEnd splan 0 [⟨⟨true, 0⟩, true, 0, P.shape.outU⟩] = true)
    (counts : plan.count = some ⟨false, 0⟩ ∧ splan.count = some ⟨false, 0⟩)
    (modes : Walk.okModes prog.code prog.loopEnd plan 0 = true)
    (stepped : (Walk.okSteps prog.code prog.loopEnd plan 0 P.shape.reaches && P.shape.allUsed) = true)
    (small : (decide (P.shape.outU * 65536 ≤ 2 ^ 24) && decide (P.unit * 65536 + rows (P.s0 + P.d) ≤ 2 ^ 24)) = true) : LineKernel where
  source := source
  prog := prog
  entry := entry
  pc := 0
  plan := plan
  splan := splan
  shape := P.shape
  el := fun e => wordOut P.m P.s0 P.d P.half (e 0) (e 1)
  label := label
  taken := taken
  word := fun e => P.word ok (e.withSum none)
  sees := fun n e e' h i j hi hj => P.sees ok n e e' h i j hi hj
  stored := stored
  counts := counts
  ptrs := ⟨rfl, rfl⟩
  small := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at small
    obtain ⟨h1, h2⟩ := small
    have c : ([A 0, A 1, A 2].all fun r => if r.isA then decide (r.n < 12) else decide (r.n < 8)) = true := by decide
    show (decide (2 ≤ 5) && ([A 0, A 1, A 2].all fun r => if r.isA then decide (r.n < 12) else decide (r.n < 8)) && decide (P.shape.outU * 65536 + 0 ≤ 2 ^ 24) &&
      (decide (P.unit * 65536 + 0 ≤ 2 ^ 24) && (decide (P.unit * 65536 + rows (P.s0 + P.d) ≤ 2 ^ 24) && true))) = true
    rw [c]
    have h3 : P.unit * 65536 ≤ 2 ^ 24 := Nat.le_trans (Nat.le_add_right _ _) h2
    rw [Nat.add_zero, Nat.add_zero, decide_eq_true h1, decide_eq_true h2, decide_eq_true h3]
    rfl
  modes := .inr modes
  stepped := stepped

/-! ## The formula, printed for Rattle -/

/-- `line` as an index of the formula. -/
def lineIx (s : Nat) (b : Ix) : Ix := if s < 4 then .num s else Ix.num (2 ^ (s - 3) + 2) + b / 8 % 2 ^ (s - 3)

/-- Part `p` of place `k` after stage `s + 1` of transform `i`, from function `f`, which is the stage before. -/
def stageFn (m s f : Nat) : Fx.Fn where
  name := s!"stage{s + 1}"
  params := ["i", "k", "p"]
  body :=
    let i : Ix := .var 0; let k : Ix := .var 1; let p : Ix := .var 2
    let b : Ix := .num (2 ^ s) * (k / 2 ^ s / 2) + k % 2 ^ s
    let u := .call f [i, b, p]
    let v := fun q : Ix => .call f [i, b + .num (2 ^ (m - 1)), q]
    let w := fun q : Ix => .word 1 (32 * lineIx s b + 16 * p + 2 * (b % 8) + q)
    .ifZero (k / 2 ^ s % 2)
      (.ifZero p (.cmad (v 0) (w 0) (.neg (v 1)) (w 1) u) (.cmad (v 1) (w 0) (v 0) (w 1) u))
      (.ifZero p (.cmad (.neg (v 0)) (w 0) (v 1) (w 1) u) (.cmad (.neg (v 1)) (w 0) (.neg (v 0)) (w 1) u))

def sampleFn (m : Nat) (half : Bool) : Fx.Fn where
  name := "sample"
  params := ["i", "k", "p"]
  body := let a : Ix := .num (2 * 2 ^ m) * .var 0 + 2 * .var 1 + .var 2; if half then .half 0 a else .word 0 a

def formula (P : Pass) (name : String) : Formula where
  name := name
  fns := sampleFn P.m P.half :: (List.range P.d).map fun j => stageFn P.m (P.s0 + j) j
  out := let g : Ix := .var 1; .single (.call P.d [g / (2 * 2 ^ P.m : Nat), g % (2 * 2 ^ P.m : Nat) / 2, g % 2])

def part (p : Nat) (z : Cx2) : Word := if p = 0 then z.1 else z.2
/-- What function `j` has to be. -/
def Is (P : Pass) (e : Env) (F : Nat → List Nat → Word) (j : Nat) : Prop :=
  ∀ i k p, k < 2 ^ P.m → p < 2 → F j [i, k, p] = part p (stages up down (tab (e 1)) P.m P.s0 (fun a => cplx P.half (e 0) (2 ^ P.m * i + a)) j k)

theorem word_flat (e : Env) (b l j : Nat) (hj : j < 32) : Formula.flat e b (32 * l + j) = e b l j := by
  unfold Formula.flat; rw [show (32 * l + j) / 32 = l by omega, show (32 * l + j) % 32 = j by omega]

theorem sample_is (e : Env) (m : Nat) (half : Bool) (F : Nat → List Nat → Word) (i k p : Nat) (hp : p < 2) : (sampleFn m half).body.eval (Formula.flat e) F [i, k, p] zero = part p (cplx half (e 0) (2 ^ m * i + k)) := by
  generalize ha : 2 ^ m * i + k = a
  have h2 : 2 * 2 ^ m * i + 2 * k + p = 2 * a + p := by rw [← ha, Nat.mul_add, Nat.mul_assoc]
  have h : ∀ q, q < 2 → hw (Formula.flat e 0) (2 * a + q) = hw (e 0 (a / 32)) (2 * (a % 32) + q) := fun q hq => by
    unfold hw
    rw [show (2 * a + q) / 2 = 32 * (a / 32) + a % 32 by omega, word_flat _ _ _ _ (by omega), show (2 * (a % 32) + q) / 2 = a % 32 by omega, show (2 * a + q) % 2 = (2 * (a % 32) + q) % 2 by omega]
  unfold sampleFn cplx
  cases half
  · show Formula.flat e 0 (2 * 2 ^ m * i + 2 * k + p) = _
    rw [h2, show 2 * a + p = 32 * (a / 16) + (2 * (a % 16) + p) by omega, word_flat _ _ _ _ (by omega)]
    obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    · rfl
    · rfl
  · show srcConv .halfFixed ((hw (Formula.flat e 0) (2 * 2 ^ m * i + 2 * k + p)).setWidth 32) = _
    rw [h2, h p hp]
    obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    · rfl
    · rfl

theorem line_eval (s b : Nat) (vs : List Nat) (x : Ix) (hx : x.eval vs = b) : (lineIx s x).eval vs = line s b := by
  unfold lineIx line
  split
  · rfl
  · show 2 ^ (s - 3) + 2 + x.eval vs / 8 % 2 ^ (s - 3) = _; rw [hx]

theorem stage_is (P : Pass) (e : Env) (F : Nat → List Nat → Word) (j : Nat) (hj : P.s0 + j < P.m) (h : Is P e F j) (i k p : Nat) (hk : k < 2 ^ P.m) (hp : p < 2) :
    (stageFn P.m (P.s0 + j) j).body.eval (Formula.flat e) F [i, k, p] zero = part p (stages up down (tab (e 1)) P.m P.s0 (fun a => cplx P.half (e 0) (2 ^ P.m * i + a)) (j + 1) k) := by
  obtain ⟨hb, h2⟩ := Arith.Dft.place_lt (m := P.m) hj hk
  unfold stages
  dsimp only
  generalize P.s0 + j = s at *
  generalize hB : 2 ^ s * (k / 2 ^ s / 2) + k % 2 ^ s = B at hb
  have hw' : ∀ q, q < 2 → Formula.flat e 1 (32 * line s B + 16 * p + 2 * (B % 8) + q) = e 1 (line s B) (16 * p + 2 * (B % 8) + q) := fun q hq => by
    rw [show ∀ l, 32 * l + 16 * p + 2 * (B % 8) + q = 32 * l + (16 * p + 2 * (B % 8) + q) by intro l; omega, word_flat _ _ _ _ (by omega)]
  have hl := line_eval s B [i, k, p] (Ix.num (2 ^ s) * (Ix.var 1 / 2 ^ s / 2) + Ix.var 1 % 2 ^ s : Ix)
    (by simp only [Ix.eval_add, Ix.eval_mul, Ix.eval_div, Ix.eval_mod]; exact hB)
  have hu := h i B p (by omega) hp
  have hv0 := h i (B + 2 ^ (P.m - 1)) 0 (by omega) (by decide)
  have hv1 := h i (B + 2 ^ (P.m - 1)) 1 (by omega) (by decide)
  unfold stageFn
  simp only [Fx.eval, List.map, Ix.eval_add, Ix.eval_mul, Ix.eval_div, Ix.eval_mod, hl]
  simp only [Ix.eval, List.getD_cons_zero, List.getD_cons_succ, hB, hu, hv0, hv1, hw' 0 (by decide), hw' 1 (by decide)]
  by_cases hc : k / 2 ^ s % 2 = 0
  all_goals simp only [hc, if_true, if_false]
  all_goals obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
  all_goals first | rfl | (simp only [Nat.mul_zero, Nat.zero_add]; rfl)

/-- One function behind the other. -/
theorem fns_is (P : Pass) (e : Env) : ∀ (d j : Nat) (F : Nat → List Nat → Word), P.s0 + (j + d) ≤ P.m → Is P e F j →
    Is P e (Formula.fnsOf (Formula.flat e) F (j + 1) ((List.range' j d).map fun j => stageFn P.m (P.s0 + j) j)) (j + d)
  | 0, _, _, _, h => h
  | d + 1, j, F, hs, h => by
    have h' : Is P e (fun a vs => if a = j + 1 then (stageFn P.m (P.s0 + j) j).body.eval (Formula.flat e) F vs zero else F a vs) (j + 1) := fun i k p hk hp =>
      (if_pos rfl).trans (stage_is P e F j (by omega) h i k p hk hp)
    have := fns_is P e d (j + 1) _ (by omega) h'
    rw [show j + (d + 1) = j + 1 + d by omega]
    exact this

/-- **The formula is that of the kernel.** -/
theorem formula_ok {k : LineKernel} (P : Pass) (ok : P.ok = true) (name : String) (h1 : k.shape = P.shape) (h2 : k.el = fun e => wordOut P.m P.s0 P.d P.half (e 0) (e 1)) : (formula P name).Of k := fun e n g hg => by
  unfold Pass.ok at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  have hd := ok.1.1.1.2
  have h0 : Is P e (fun j vs => if j = 0 then (sampleFn P.m P.half).body.eval (Formula.flat e) (fun _ _ => zero) vs zero else zero) 0 := fun i k p _ hp => sample_is e P.m P.half _ i k p hp
  have hF := fns_is P e P.d 0 _ (by omega) h0
  rw [Nat.zero_add, ← List.range_eq_range'] at hF
  have p0 := Nat.two_pow_pos P.m
  have := hF (g / (2 * 2 ^ P.m)) (g % (2 * 2 ^ P.m) / 2) (g % 2) (by have := Nat.mod_lt g (show 0 < 2 * 2 ^ P.m by omega); omega) (by omega)
  rw [h2, h1, show P.shape.at n (g / 32) = g / 32 from rfl]
  rw [Nat.zero_add] at this
  refine Eq.trans ?_ (show (formula P name).word (Formula.flat e) [n] g = _ from this).symm
  unfold wordOut stagesOf
  dsimp only
  rw [show 16 * (g / 32) + g % 32 / 2 = g / 2 by omega, show g / 2 / 2 ^ P.m = g / (2 * 2 ^ P.m) from Nat.div_div_eq_div_mul _ _ _,
    show g / 2 % 2 ^ P.m = g % (2 * 2 ^ P.m) / 2 from (Nat.mod_mul_right_div_self _ _ _).symm, show g % 32 % 2 = g % 2 by omega]
  rfl
end Vspa.Backend.Fft
