/-
Parameters from the 7th on (docs/TRANSLATION.md). The caller stores stack argument `j` at
half `sp₁ − 2(j+1)`, where `sp₁` is its `sp` after `pushSp`; the callee's prologue moves `sp` up
by the frame size, and `Fn.code`'s `copies` move each such word into the slot of local `6 + j`
(`stackParam`). Proved here: those copies, as one command (`copiesCmd`), write
`copiesMem`: slot `6 + j` gets the stack word `j`, and nothing else changes.
-/
import VspaModel.Backend.TranslationProofs
import VspaModel.Backend.ControlProofs

namespace Vspa.Backend.Mir

open Vspa.Backend

/-- The copies of `Fn.code` as one command. -/
def copiesCmd (fr : Frame) : Nat → Cmd
  | 0 => .skip
  | k + 1 => .seq (copiesCmd fr k) (setLocal (6 + k) (stackParam fr k))

theorem copies_code (fr : Frame) : ∀ k, (List.range k).flatMap (fun j =>
    cmdCode (setLocal (6 + j) (stackParam fr j))) = cmdCode (copiesCmd fr k)
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, copies_code fr k]
    simp [copiesCmd, cmdCode]

/-- The half of stack argument `j`, below a frame of `size` halves whose top is `sp`. -/
def stackH (sp : Word) (size j : Nat) : Nat := sp.toNat - size - 2 * (j + 1)

/-- Memory after the first `k` copies. -/
def copiesMem (mm : Nat → Half) (sp : Word) (size : Nat) : Nat → Nat → Half
  | 0 => mm
  | k + 1 => writeWord (copiesMem mm sp size k) (slotH sp (6 + k)) (readWord mm (stackH sp size k))

/-- The copies leave every half below the frame alone. -/
theorem copiesMem_below (mm : Nat → Half) (sp : Word) (n : Nat) (h : Nat)
    (hh : h + 2 * (n + 2) + 2 ≤ sp.toNat) : ∀ k, (k = 0 ∨ 6 + k ≤ n + 1) →
    copiesMem mm sp (2 * (n + 3)) k h = mm h
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [copiesMem]
    rw [writeWord_other _ _ _ _ (by simp only [slotH]; omega)]
    exact copiesMem_below mm sp n h hh k (by omega)

/-- The copies leave every half outside the slots `6 … 6+k−1` alone. -/
theorem copiesMem_only (mm : Nat → Half) (sp : Word) (size : Nat) (h : Nat) :
    ∀ k, (∀ i, 6 ≤ i → i < 6 + k → h - h % 2 ≠ slotH sp i - slotH sp i % 2) →
    copiesMem mm sp size k h = mm h
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [copiesMem]
    rw [writeWord_other _ _ _ _ (hk (6 + k) (by omega) (by omega))]
    exact copiesMem_only mm sp size h k (fun i h1 h2 => hk i h1 (by omega))

theorem stackParam_eval (fr : Frame) (sp : Word) (mm : Nat → Half) (j : Nat)
    (h1 : 2 * sp.toNat < 2 ^ 32) (h2 : 2 * fr.size + 4 * (j + 1) ≤ 2 * sp.toNat) :
    (stackParam fr j).eval sp mm = some (readWord mm (stackH sp fr.size j)) := by
  have hs : (sp <<< 1).toNat = 2 * sp.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have ho : (BitVec.ofNat 32 (2 * fr.size + 4 * (j + 1))).toNat = 2 * fr.size + 4 * (j + 1) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsub : ((sp <<< 1) - BitVec.ofNat 32 (2 * fr.size + 4 * (j + 1))).toNat =
      2 * sp.toNat - (2 * fr.size + 4 * (j + 1)) := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hs, ho]; omega), hs, ho]
  simp only [stackParam, Expr.eval, Option.map_some, loadValue, hsub, stackH]
  congr 2
  omega

/-- **The copies.** In a frame of `n` locals (`size = 2(n+3)`) whose top is `sp`, with the stack
words below it, the first `k` copies write `copiesMem`. -/
theorem copies_eval (fr : Frame) (sp : Word) (n : Nat) (hsz : fr.size = 2 * (n + 3))
    (hf : Fits sp n) (mm : Nat → Half) :
    ∀ k, (k = 0 ∨ 6 + k ≤ n + 1) → 2 * fr.size + 4 * k ≤ 2 * sp.toNat →
    (copiesCmd fr k).eval sp mm = some (copiesMem mm sp fr.size k)
  | 0, _, _ => rfl
  | k + 1, hk, hsp => by
    simp only [copiesCmd, Cmd.eval]
    rw [copies_eval fr sp n hsz hf mm k (by omega) (by omega)]
    simp only [Option.bind_some]
    have hv : (stackParam fr k).eval sp (copiesMem mm sp fr.size k) =
        some (readWord mm (stackH sp fr.size k)) := by
      rw [stackParam_eval fr sp _ k hf.lt (by omega)]
      congr 1
      simp only [readWord]
      rw [hsz] at hsp ⊢
      rw [copiesMem_below mm sp n _ (by simp only [stackH]; omega) k (by omega),
        copiesMem_below mm sp n _ (by simp only [stackH]; omega) k (by omega)]
    rw [setLocal_eval hf _ (6 + k) (by omega) _ _ hv]
    rfl

/-- Reading slot `i` after the copies. -/
theorem copiesMem_slot (mm : Nat → Half) (sp : Word) (n : Nat) (hf : Fits sp n) :
    ∀ k, (k = 0 ∨ 6 + k ≤ n + 1) → 2 * (2 * (n + 3)) + 4 * k ≤ 2 * sp.toNat → ∀ i, i ≤ n →
    readWord (copiesMem mm sp (2 * (n + 3)) k) (slotH sp i) =
      if 6 ≤ i ∧ i < 6 + k then readWord mm (stackH sp (2 * (n + 3)) (i - 6))
      else readWord mm (slotH sp i)
  | 0, _, _, i, _ => by simp only [copiesMem]; rw [if_neg (by omega)]
  | k + 1, hk, hsp, i, hi => by
    simp only [copiesMem]
    by_cases he : i = 6 + k
    · subst he
      rw [readWord_writeWord]
      simp [show 6 + k - 6 = k by omega]
    · have hl := hf.le
      rw [readWord_writeWord_ne _ _ _ _ (by simp only [slotH]; omega),
        copiesMem_slot mm sp n hf k (by omega) (by omega) i hi]
      by_cases h6 : 6 ≤ i ∧ i < 6 + k
      · rw [if_pos h6, if_pos ⟨h6.1, by omega⟩]
      · rw [if_neg h6, if_neg (by omega)]

theorem copiesCmd_need (fr : Frame) : ∀ k, (copiesCmd fr k).need ≤ 5
  | 0 => by simp [copiesCmd, Cmd.need]
  | k + 1 => by
    have := copiesCmd_need fr k
    simp only [copiesCmd, Cmd.need, setLocal, stackParam, Expr.need]
    omega

/-- **The copies on the machine.** From a quiet state at their first op, in a frame of `n`
locals whose top is `sp`, the copies run to their end and write `copiesMem`; `sp`, the return
stack and the registers from `g5` on are kept. -/
theorem copies_run (prog : Array Op) (fr : Frame) (n k p : Nat) (hsz : fr.size = 2 * (n + 3))
    (hP : Placed prog p (cmdCode (copiesCmd fr k))) (s : St) (hpc : s.pc = p) (hq : s.Quiet)
    (hj : s.jump = none) (ht : s.trap = false) (hsk : SpOk s.sp) (hf : Fits s.sp n)
    (hk : k = 0 ∨ 6 + k ≤ n + 1) (hsp : 2 * fr.size + 4 * k ≤ 2 * s.sp.toNat) :
    ∃ j t, (∀ f, Backend.run prog (j + f) s = Backend.run prog f t) ∧
      t.mem = copiesMem s.mem s.sp fr.size k ∧ t.pc = p + (cmdCode (copiesCmd fr k)).length ∧
      Kept 5 s t := by
  obtain ⟨j, t, hrun, hm, hpct, hK⟩ := ctl_ok prog s.sp hsk 1 (.cmd (copiesCmd fr k)) p [] s
    (.done (copiesMem s.mem s.sp fr.size k)) (by have := copiesCmd_need fr k; simp only [Ctl.need]; omega)
    hP hpc rfl hq hj ht
    (by simp [Ctl.eval, copies_eval fr s.sp n hsz hf s.mem k hk hsp]) trivial
  exact ⟨j, t, hrun, hm, by rw [hpct]; rfl, hK.mono (copiesCmd_need fr k)⟩


/-! ### The caller's side: `stackMem` of operand arguments -/

/-- The stack arguments of a call, operands of the caller's frame, stored by `stackMem` from word
`j` on: each word gets its operand's value, the memory below `sp` and from word `j` up stays as
it was. `sp` is even, so every word is a whole aligned pair at or above `sp`. -/
theorem stackMem_ops {sp : Word} {n N : Nat} {e : Nat → Word} (hf : Fits sp n)
    (hev : sp.toNat % 2 = 0) :
    ∀ (as : List Operand) (j : Nat) (mm : Nat → Half), Holds sp n e mm →
      as.all (·.ok n) = true → j + as.length ≤ N →
      ∃ ms, stackMem sp N (as.map Operand.expr) j mm = some ms ∧
        (∀ h, (h < sp.toNat ∨ sp.toNat + (2 * N - 2 * j) ≤ h) → ms h = mm h) ∧
        (∀ i (hi : i < as.length),
          readWord ms (sp.toNat + (2 * N - 2 * (j + i + 1))) = as[i].val e) := by
  intro as
  induction as with
  | nil => intro j mm _ _ _; exact ⟨mm, rfl, fun _ _ => rfl, fun i hi => absurd hi (by simp)⟩
  | cons a as ih =>
    intro j mm hh hok hlen
    simp only [List.all_cons, Bool.and_eq_true] at hok
    simp only [List.length_cons] at hlen
    have hv := Operand.expr_eval hf hh a hok.1
    let X := sp.toNat + (2 * N - 2 * (j + 1))
    have hXe : X % 2 = 0 := by simp only [X]; omega
    let mm1 := writeWord mm X (a.val e)
    have hfl := hf.le
    have hh1 : Holds sp n e mm1 := by
      intro i hi
      rw [readWord_writeWord_ne _ _ _ _ (by simp only [X, slotH]; omega)]
      exact hh i hi
    obtain ⟨ms, hms, hkeep, hread⟩ := ih (j + 1) mm1 hh1 hok.2 (by omega)
    refine ⟨ms, ?_, ?_, ?_⟩
    · simp only [List.map_cons, stackMem, hv]
      exact hms
    · intro h hh'
      rw [hkeep h (by omega)]
      exact writeWord_other _ _ _ _ (by simp only [X]; omega)
    · intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_zero]
        have hc : readWord ms X = readWord mm1 X := by
          simp only [readWord]
          rw [hkeep (X - X % 2 + 1) (by simp only [X]; omega),
            hkeep (X - X % 2) (by simp only [X]; omega)]
        exact hc.trans (readWord_writeWord _ _ _)
      | succ i =>
        simp only [List.getElem_cons_succ]
        have := hread i (by simp at hi; omega)
        rw [show j + (i + 1) + 1 = j + 1 + i + 1 by omega]
        exact this

end Vspa.Backend.Mir
