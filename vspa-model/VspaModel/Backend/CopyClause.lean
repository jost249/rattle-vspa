/-
The contract of `pf_copy_sx` in the words of a Rattle clause (docs/PROOFS.md, "The copy kernel's two texts").

`copyKernel` (`Proofs/Kernel.lean`) speaks of half-word addresses and single words. A Rattle clause speaks of lines and of byte
addresses. `CopyReq` and `copyLines` are the clause's text in Lean, line by line as it stands in Rattle:

    requires { 0 < n }
    requires { n ≤ 65536 }
    requires { x % 128 = 0 }                             -- the addresses, in bytes
    requires { y % 128 = 0 }
    requires { x + 128 * (n + 5) ≤ y ∨ y + 128 * n ≤ x } -- the routine loads five lines of X past the n it copies
    ensures  { y.new ≡ copy_lines n x.now y.old }

`copyReq_iff`: the five premises are `copyKernel.pre`, no more and no less. `copy_clause`: `copyKernel.post` gives the last line, and
that no half-word outside the first `n` lines of Y changes.
-/
import VspaModel.Backend.KernelSem

namespace Vspa.Backend
open Vspa.Proofs

/-- The clause's premises. `y`, `x`: byte addresses. -/
structure CopyReq (y x n : Word) : Prop where
  pos : 0 < n.toNat
  bound : n.toNat ≤ 65536
  x_line : x.toNat % 128 = 0
  y_line : y.toNat % 128 = 0
  apart : x.toNat + 128 * (n.toNat + 5) ≤ y.toNat ∨ y.toNat + 128 * n.toNat ≤ x.toNat

/-- **The clause's premises are the kernel's.** -/
theorem copyReq_iff (y x n : Word) : CopyReq y x n ↔ copyPreB [y, x, n] := by
  have hx := x.isLt
  have hy := y.isLt
  have ex : (x >>> 1).toNat = x.toNat / 2 := toNat_shr1 x
  have ey : (y >>> 1).toNat = y.toNat / 2 := toNat_shr1 y
  show _ ↔ CpPre (x >>> 1) (y >>> 1) n.toNat ∧ y.toNat % 2 = 0 ∧ x.toNat % 2 = 0
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, by omega, by omega, by omega, by omega, by omega, h2⟩, by omega, by omega⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩
    exact ⟨h1, h7, by omega, by omega, by omega⟩

/-- `copy_lines` of the clause (`antt/src/Vspa/Kernels.antt`), equation by equation. -/
def copyLines : Nat → List (List Word) → List (List Word) → List (List Word)
  | 0, _, ys => ys
  | _ + 1, _, [] => []
  | _ + 1, [], y :: ys => y :: ys
  | n + 1, x :: xs, _ :: ys => x.map copyWord :: copyLines n xs ys

/-- Line `l` of the array of lines at byte address `p`. -/
def lineAt (m : Nat → Half) (p : Word) (l : Nat) : List Word :=
  (List.range 32).map fun g => readWord m (p.toNat / 2 + 2 * (32 * l + g))

/-- The array `[[u32; 32]; N]` at byte address `p`. -/
def linesAt (m : Nat → Half) (p : Word) (N : Nat) : List (List Word) := (List.range N).map (lineAt m p)

theorem copyLines_get : ∀ (n : Nat) (xs ys : List (List Word)) (l : Nat), n ≤ xs.length →
    (copyLines n xs ys)[l]? = if l < n then ys[l]?.bind fun _ => xs[l]?.map (List.map copyWord) else ys[l]?
  | 0, _, _, _, _ => by simp [copyLines]
  | n + 1, [], _, _, h => absurd h (by simp)
  | _ + 1, _ :: _, [], _, _ => by simp [copyLines]
  | n + 1, _ :: xs, _ :: ys, l, h => by
    cases l with
    | zero => simp [copyLines]
    | succ l =>
      simp only [copyLines, List.getElem?_cons_succ, Nat.add_lt_add_iff_right]
      exact copyLines_get n xs ys l (by simpa using h)

/-- From words to lines: `m'` has the copied words in the first `n` lines at `p` and is `m` elsewhere. -/
theorem copyLines_of (m m' : Nat → Half) (p q : Word) (hp : p.toNat / 2 % 2 = 0) (n N M : Nat) (hM : n ≤ M)
    (hr : ∀ g, g < 32 * n → readWord m' (p.toNat / 2 + 2 * g) = copyWord (readWord m (q.toNat / 2 + 2 * g)))
    (ho : ∀ a, a < p.toNat / 2 ∨ p.toNat / 2 + 64 * n ≤ a → m' a = m a) :
    linesAt m' p N = copyLines n (linesAt m q M) (linesAt m p N) := by
  refine List.ext_getElem? fun l => ?_
  rw [copyLines_get _ _ _ _ (by simpa [linesAt] using hM)]
  by_cases hl : l < N
  · have hN : ∀ mm, (linesAt mm p N)[l]? = some (lineAt mm p l) := fun mm => by simp [linesAt, hl]
    rw [hN, hN]
    by_cases hln : l < n
    · have hx : (linesAt m q M)[l]? = some (lineAt m q l) := by simp [linesAt, Nat.lt_of_lt_of_le hln hM]
      rw [if_pos hln, hx]
      simp only [Option.bind_some, Option.map_some, lineAt, List.map_map, Option.some.injEq]
      refine List.map_congr_left fun g hg => ?_
      have := List.mem_range.mp hg
      exact hr _ (by omega)
    · rw [if_neg hln]
      simp only [lineAt, Option.some.injEq]
      refine List.map_congr_left fun g hg => ?_
      unfold readWord
      dsimp only
      have hlt := List.mem_range.mp hg
      generalize ha : p.toNat / 2 + 2 * (32 * l + g) - (p.toNat / 2 + 2 * (32 * l + g)) % 2 = a
      rw [ho a (by omega), ho (a + 1) (by omega)]
  · have hN : ∀ mm, (linesAt mm p N)[l]? = none := fun mm => by simp [linesAt, Nat.not_lt.mp hl]
    rw [hN, hN]; split <;> rfl

/-- A word that `applyWrites_words` wrote. -/
theorem readWord_words (m : Nat → Half) (y : Nat) (hy : y % 2 = 0) (v : Nat → Word) (N g : Nat) (hg : g < N) :
    readWord (fun h => if y ≤ h ∧ h < y + 2 * N then
      (if h % 2 = 0 then (v ((h - y) / 2)).extractLsb' 0 16 else (v ((h - y) / 2)).extractLsb' 16 16) else m h) (y + 2 * g) = v g := by
  unfold readWord
  have e : y + 2 * g - (y + 2 * g) % 2 = y + 2 * g := by omega
  simp only [e]
  rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega),
    show (y + 2 * g + 1 - y) / 2 = g by omega, show (y + 2 * g - y) / 2 = g by omega]
  generalize v g = w
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c : i < 16 <;> simp [c]
  rw [decide_eq_true (by omega), Bool.true_and, show 16 + (i - 16) = i by omega]

theorem words_spec (m : Nat → Half) (y : Nat) (hy : y % 2 = 0) (v : Nat → Word) (N : Nat) :
    (∀ g, g < N → readWord (Mir.applyWrites m ((List.range N).flatMap fun g => Mir.wordWrites (y + 2 * g) (v g))) (y + 2 * g) = v g) ∧
    ∀ a, a < y ∨ y + 2 * N ≤ a → Mir.applyWrites m ((List.range N).flatMap fun g => Mir.wordWrites (y + 2 * g) (v g)) a = m a := by
  rw [applyWrites_words m y hy v N]
  exact ⟨readWord_words m y hy v N, fun a ha => if_neg (by omega)⟩

/-- **`copyKernel`'s postcondition as the clause says it**, for an array of `N ≥ n` lines at `y` and one of `M ≥ n` at `x`: Y is
`copy_lines n` of the old X and the old Y, and no half-word outside Y's first `n` lines changes. `Mir.copy.sem` is what the
translation proof takes for the call (`copy_sem_ok` ties it to `copyKernel.post`). -/
theorem copy_clause (m : Nat → Half) (y x n : Word) (h : CopyReq y x n) (N M : Nat) (hM : n.toNat ≤ M) :
    let m' := Mir.applyWrites m (Mir.copy.sem [y, x, n] m).2
    linesAt m' y N = copyLines n.toNat (linesAt m x M) (linesAt m y N) ∧
      ∀ a, a < y.toNat / 2 ∨ y.toNat / 2 + 64 * n.toNat ≤ a → m' a = m a := by
  have hy2 : y.toNat / 2 % 2 = 0 := by have := h.y_line; omega
  obtain ⟨hr, ho⟩ := words_spec m (y.toNat / 2) hy2 (fun g => copyWord (readWord m (x.toNat / 2 + 2 * g))) (32 * n.toNat)
  have e : (Mir.copy.sem [y, x, n] m).2 = (List.range (32 * n.toNat)).flatMap fun g =>
      Mir.wordWrites (y.toNat / 2 + 2 * g) (copyWord (readWord m (x.toNat / 2 + 2 * g))) := rfl
  rw [e]
  have ho' := fun a (ha : a < y.toNat / 2 ∨ y.toNat / 2 + 64 * n.toNat ≤ a) => ho a (by omega)
  exact ⟨copyLines_of m _ y x hy2 n.toNat N M hM hr ho', ho'⟩

end Vspa.Backend
