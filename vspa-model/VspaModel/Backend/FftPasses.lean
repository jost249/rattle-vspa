/-
FFTs of 128 and 256 points: the passes one behind the other, each on the memory that the one before has written, are the whole transform, bit for bit (`fft128`, `fft256`), and so near the DFT as `Fft.error` says.
-/
import VspaModel.Backend.FftError
namespace Vspa.Backend.Fft
open Vspa Vspa.Machine Vspa.Machine.Lines
open Vspa.Arith.Dft (stages_stages stages_congr)

/-- Word `j` of line `i` of transforms that are done, one behind the other. -/
def result (m : Nat) (x w : Nat → Nat → Word) (i j : Nat) : Word := part (j % 2) (fft m x w ((16 * i + j / 2) / 2 ^ m) ((16 * i + j / 2) % 2 ^ m))

theorem all_stages (m : Nat) (x w : Nat → Nat → Word) : wordOut m 0 m true x w = result m x w := by
  funext i j
  unfold result part wordOut
  dsimp only
  rw [fft_is]

/-- **A pass on what a pass has written is one pass with the stages of both.** -/
theorem wordOut_wordOut (m s0 d d' : Nat) (half : Bool) (x w : Nat → Nat → Word) (h : s0 + d + d' ≤ m) : wordOut m (s0 + d) d' false (wordOut m s0 d half x w) w = wordOut m s0 (d + d') half x w := by
  have mid : ∀ i : Nat, ∀ a, a < 2 ^ m → cplx false (wordOut m s0 d half x w) (2 ^ m * i + a) = stagesOf m s0 d half x w i a := fun i a ha => by
    generalize hg : 2 ^ m * i + a = g
    have e : ∀ q, q < 2 → (16 * (g / 16) + (2 * (g % 16) + q) / 2) = g := fun q hq => by omega
    have g1 : g / 2 ^ m = i := by rw [← hg, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.add_zero]
    have g2 : g % 2 ^ m = a := by rw [← hg, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
    show (wordOut m s0 d half x w (g / 16) (2 * (g % 16)), wordOut m s0 d half x w (g / 16) (2 * (g % 16) + 1)) = _
    unfold wordOut
    dsimp only
    rw [if_pos (by omega), if_neg (by omega), e 1 (by decide), show 16 * (g / 16) + 2 * (g % 16) / 2 = g from e 0 (by decide), g1, g2]
  funext i j
  have st : ∀ i k, k < 2 ^ m → stagesOf m (s0 + d) d' false (wordOut m s0 d half x w) w i k = stagesOf m s0 (d + d') half x w i k := fun i k hk => by
    unfold stagesOf
    rw [stages_congr _ _ _ (s0 + d) (fun a ha => mid i a ha) d' h (fun _ _ _ _ _ => rfl) k hk]
    exact stages_stages _ _ _ _ s0 _ d d' k
  show (let z := stagesOf m (s0 + d) d' false (wordOut m s0 d half x w) w ((16 * i + j / 2) / 2 ^ m) ((16 * i + j / 2) % 2 ^ m); if j % 2 = 0 then z.1 else z.2) = _
  rw [st _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  rfl

/-- The words of the three passes of 128 points, one behind the other: a transform. -/
theorem fft128 (x w : Nat → Nat → Word) : wordOut 7 5 2 false (wordOut 7 3 2 false (wordOut 7 0 3 true x w) w) w = result 7 x w := by
  rw [wordOut_wordOut 7 0 3 2 true x w (by decide), wordOut_wordOut 7 0 5 2 true x w (by decide)]
  exact all_stages 7 x w
/-- The words of the four passes of 256 points. -/
theorem fft256 (x w : Nat → Nat → Word) : wordOut 8 6 2 false (wordOut 8 4 2 false (wordOut 8 2 2 false (wordOut 8 0 2 true x w) w) w) w = result 8 x w := by
  rw [wordOut_wordOut 8 0 2 2 true x w (by decide), wordOut_wordOut 8 0 4 2 true x w (by decide), wordOut_wordOut 8 0 6 2 true x w (by decide)]
  exact all_stages 8 x w
end Vspa.Backend.Fft
