/-
What `execG` and `execU` say of a called function with a stack array, on two small programs: one that writes its array before it reads it has a
result, one that reads it first has none. For the first, one run of `execU` is enough.
-/
import VspaModel.Backend.ExecU

namespace Vspa.Backend.Mir.CalleeArrays
open Vspa.Backend

/-- `let a = [x]; a[0]`: local 2 is the array, local 1 its address. -/
def good : Fn := ⟨"f", 1, 4, [.assign 1 (.addrOf 2), .store .bits32 (.loc 1) (.loc 0), .assign 3 (.load .bits32 (.loc 1)), .ret (.loc 3)]⟩
/-- The same without the write. -/
def bad : Fn := ⟨"f", 1, 4, [.assign 1 (.addrOf 2), .assign 3 (.load .bits32 (.loc 1)), .ret (.loc 3)]⟩

def nothing : Nat → Bool := fun _ => false

theorem arr_good : plus nothing (good.arrAt (calleeTop 4096 4 0)) = fun h => decide (h = 2054 ∨ h = 2055) := by
  funext h
  have : good.arrAt (calleeTop 4096 4 0) h = true ↔ h = 2054 ∨ h = 2055 := by
    rw [Fn.arrAt_iff]
    constructor
    · rintro ⟨-, -, l, hl, h1, h2⟩
      have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by simp only [good] at hl; omega
      rcases this with rfl | rfl | rfl | rfl
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · simp only [calleeTop] at h2; omega
      · exact absurd h1 (by decide)
    · intro h1
      exact ⟨by decide, by omega, 2, by decide, by decide, by simp only [calleeTop]; omega⟩
  by_cases hh : h = 2054 ∨ h = 2055
  · simp only [plus, nothing, Bool.false_or, this.mpr hh, hh, decide_true]
  · simp only [plus, nothing, Bool.false_or, hh, decide_false]
    exact Bool.eq_false_iff.mpr fun h => hh (this.mp h)

theorem a1 (e : Nat → Word) : setL e 1 4108#32 1 = 4108#32 := by simp [setL]
theorem a2 (e : Nat → Word) : setL e 1 4108#32 0 = e 0 := by simp [setL]
theorem a3 (e : Nat → Word) (v : Word) : setL (setL e 1 4108#32) 3 v 3 = v := by simp [setL]

/-- **Written, then read.** The caller may read nothing and its guard is empty: it need not know the array. -/
theorem good_run (m : Nat → Half) (x : Word) : ∃ m' R', execU nothing nothing [good] 7 4096 [.call 0 (.fn "f") [.const x]] (fun _ => 0#32) m =
    some (.done, setL (fun _ => 0#32) 0 x, m', R') := by
  have hr : loadValue (writeWord m 2054 x) .bits32 4108#32 = x := by
    show readWord (writeWord m 2054 x) 2054 = x
    simp only [readWord, writeWord, updMem]
    simp
    bv_decide
  have g : wordOk (fun h => decide (h = 2054 ∨ h = 2055)) 2054 = true := by decide
  let e0 : Nat → Word := fun i => if h : i < [Operand.const x].length then [Operand.const x][i].val (fun _ => 0#32) else 0#32
  have hx : e0 0 = x := rfl
  have body : ∀ R, execU (plus nothing (good.arrAt (calleeTop 4096 4 0))) R [good] 6 (calleeTop 4096 4 0) good.body e0 m =
      some (.ret x, setL (setL e0 1 4108#32) 3 x, writeWord m 2054 x, withStore R .bits32 4108) := fun R => by
    rw [arr_good]
    show execU _ _ _ 6 _ [.assign 1 (.addrOf 2), .store .bits32 (.loc 1) (.loc 0), .assign 3 (.load .bits32 (.loc 1)), .ret (.loc 3)] e0 m = _
    simp only [execU, Rvalue.readOk, Rvalue.evalG, Rvalue.eval, show frameAddr (calleeTop 4096 4 0) 2 = 4108#32 from by decide, Operand.val, storeOk,
      a1, a2, hx, show (4108#32).toNat = 4108 from by decide, show 4108 / 2 = 2054 from by decide, g, if_true, storeEffect, hr, a3,
      show (bytesAt .bits32 4108).all (withStore R .bits32 4108) = true from by simp [bytesAt, withStore]]
  let R := without nothing nothing (good.arrAt (calleeTop 4096 4 0))
  refine ⟨writeWord m 2054 x, inGuard nothing (withStore R .bits32 4108), ?_⟩
  show (match execU (plus nothing (good.arrAt (calleeTop 4096 4 0))) R [good] 6 (calleeTop 4096 4 0) good.body e0 m with
    | some (.ret v, _, m', R') => execU nothing (inGuard nothing R') [good] 6 4096 [] (setL (fun _ => 0#32) 0 v) m'
    | some (.abort, _, m', R') => some (.abort, (fun _ => 0#32), m', inGuard nothing R')
    | _ => none) = _
  rw [body]
  simp only [execU]

theorem good_call (m : Nat → Half) (x : Word) : ∃ m', execG nothing [good] 7 4096 [.call 0 (.fn "f") [.const x]] (fun _ => 0#32) m =
    some (.done, setL (fun _ => 0#32) 0 x, m') := by
  obtain ⟨m', R', h⟩ := good_run m x
  exact ⟨m', execU_execG _ _ _ _ _ _ _ _ _ _ _ h⟩

theorem bad_body {G : Nat → Bool} {P : Program} (e : Nat → Word) (f : Nat) (m : Nat → Half) (x : Res × (Nat → Word) × (Nat → Half))
    (h : execG G P f (calleeTop 4096 4 0) bad.body e m = some x) : x.1 = .ret (readWord m 2054) := by
  have h := execG_add 3 _ _ _ _ _ _ h
  replace h : execG G P (f + 2 + 1) _ [.assign 1 (.addrOf 2), .assign 3 (.load .bits32 (.loc 1)), .ret (.loc 3)] e m = some x := h
  simp only [execG, Rvalue.evalG, Rvalue.eval, show frameAddr (calleeTop 4096 4 0) 2 = 4108#32 from by decide, Operand.val, a1] at h
  split at h
  · next hv =>
    simp only [a3, Option.some.injEq] at h
    split at hv
    · rw [← h, ← Option.some.inj hv]; rfl
    · simp at hv
  · simp at h

/-- **Read without a write: no result.** The run from `m` alone has one; another content of the array gives another. -/
theorem bad_call (m : Nat → Half) (f : Nat) (x : Word) (r : Res × (Nat → Word) × (Nat → Half)) :
    execG nothing [bad] f 4096 [.call 0 (.fn "f") [.const x]] (fun _ => 0#32) m ≠ some r := by
  intro h
  cases f with
  | zero => simp [execG] at h
  | succ f =>
  replace h : (match called (Stmt.takesAddrL bad.body) nothing (execG (plus nothing (bad.arrAt (calleeTop 4096 4 0))) [bad] f
      (calleeTop 4096 4 0) bad.body (fun i => if h : i < [Operand.const x].length then [Operand.const x][i].val (fun _ => 0#32) else 0#32)) m with
    | some (.ret v, _, m') => execG nothing [bad] f 4096 [] (setL (fun _ => 0#32) 0 v) m'
    | some (.abort, _, m') => some (.abort, (fun _ => 0#32), m')
    | _ => none) = some r := h
  cases hc : called (Stmt.takesAddrL bad.body) nothing (execG (plus nothing (bad.arrAt (calleeTop 4096 4 0))) [bad] f
      (calleeTop 4096 4 0) bad.body (fun i => if h : i < [Operand.const x].length then [Operand.const x][i].val (fun _ => 0#32) else 0#32)) m with
  | none => rw [hc] at h; simp at h
  | some y =>
    obtain ⟨h1, h2⟩ := called_some.mp hc
    obtain ⟨e1, m1, h3, -⟩ := h2 rfl (fun h => if h = 2054 then ~~~ m 2054 else m h) fun h hh => by
      rw [if_neg]; rcases hh with hh | hh
      · cases hh
      · omega
    have := (bad_body _ _ _ _ h1).symm.trans (bad_body _ _ _ (y.1, e1, m1) h3)
    simp only [Res.ret.injEq, readWord] at this
    simp at this
    revert this
    generalize m 2054 = a
    generalize m 2055 = b
    bv_decide

end Vspa.Backend.Mir.CalleeArrays
