/-
`SourceGives` (Pack/SourceTwin.lean) is a premise that no Lean proof of a real program discharges. This file shows that its form can be met: for a small `main` that answers
status 2 and leaves the message alone, it is proved here with Lean's own `execG`, for every message, every routine, every guard and every place of the stack that `ImageHas` allows.
And that it says something: with a contract that asks for status 1 it is false for the same program.
Run by `make entry`.
-/
import VspaModel.Pack.SourceTwin

namespace Vspa.Backend.SourceForm
open Mir

def place : EntryCalls.Place := ⟨4096, 8, 4104⟩

def main (c : Mir.Foreign) : Fn :=
  { name := "main", params := 0, locals := 3, body := [.assign 1 (.load .bits32 (.const 4096#32)), .call 2 (.foreign c) [.const 4104#32, .loc 1, .const 2#32, .const 0#32], .ret (.const 0#32)] }
def small (c : Mir.Foreign) : Program := [main c]

theorem call_plain {G : Nat → Bool} {P : Program} {f top : Nat} {name : String} {fn : Fn} {v : Word} {e e2 : Nat → Word} {m m2 : Nat → Half}
    (hf : P.find? (·.name == name) = some fn) (ha : Stmt.takesAddrL fn.body = false)
    (h : execG G P (f + 1) (calleeTop top fn.locals 0) fn.body (fun _ => 0#32) m = some (.ret v, e2, m2)) :
    execG G P (f + 2) top [.call 0 (.fn name) []] e m = some (.done, setL e 0 v, m2) := by
  have h0 : (fun i => if h : i < ([] : List Operand).length then ([] : List Operand)[i].val e else 0#32) = fun _ => 0#32 := by
    funext i; exact dif_neg (Nat.not_lt_zero _)
  rw [execG]
  simp only [hf, execG_plain ha]
  rw [h0]
  simp only [List.length_nil, Nat.zero_sub, h]
  rfl

/-- The run, for any state of the form `ImageHas`. -/
theorem small_runs {words : List Nat} {c : Mir.Foreign} {G : Nat → Bool} {top lo hi : Nat} {m : Nat → Half} (h : ImageHas words place 24 c G top m lo hi) (e : Nat → Word) :
    execG G (small c) 4 top [.call 0 (.fn "main") []] e m =
      some (.done, setL e 0 0#32, applyWrites m (c.sem [4104#32, readWord m 2048, 2#32, 0#32] m).2) := by
  have g0 := h.allowed 0 (by decide)
  have g1 := h.allowed 1 (by decide)
  have hp := h.may (readWord m 2048) 2#32 m
  have hr := h.reads (readWord m 2048) 2#32
  have hw : (c.sem [4104#32, readWord m 2048, 2#32, 0#32] m).2.all (fun w => G w.1) = true := List.all_eq_true.mpr (h.writes (readWord m 2048) 2#32 m)
  have w0 : wordOk G 2048 = true := by
    simp only [place] at g0 g1
    simp only [wordOk, Bool.and_eq_true]
    exact ⟨g0, g1⟩
  have hf : (small c).find? (·.name == "main") = some (main c) := rfl
  have hc : (c.sem [4104#32, readWord m 2048, 2#32, 0#32] m).2.all (fun w => G w.1) = true ∧ c.pre [4104#32, readWord m 2048, 2#32, 0#32] m ∧
      ∀ x, c.reads [4104#32, readWord m 2048, 2#32, 0#32] x → G x = true := ⟨hw, hp, fun x hx => absurd hx (hr x)⟩
  have hb : ∀ T, ∃ e2, execG G (small c) 3 T (main c).body (fun _ => 0#32) m = some (.ret 0#32, e2, applyWrites m (c.sem [4104#32, readWord m 2048, 2#32, 0#32] m).2) := fun T => by
    have s1 : execG G (small c) 3 T (main c).body (fun _ => 0#32) m =
        execG G (small c) 2 T [.call 2 (.foreign c) [.const 4104#32, .loc 1, .const 2#32, .const 0#32], .ret (.const 0#32)] (setL (fun _ => 0#32) 1 (readWord m 2048)) m := by
      show (match (if wordOk G 2048 then some (readWord m 2048) else none) with | some v => execG _ _ _ _ _ (setL _ 1 v) _ | none => none) = _
      rw [w0]; rfl
    rw [s1, execG_foreign]
    exact ⟨_, (if_pos hc).trans rfl⟩
  obtain ⟨e2, hb⟩ := hb (calleeTop top 3 0)
  exact call_plain (fn := main c) hf rfl hb

theorem small_gives : SourceGives small "main" place 24 fun message _ status sent => status = 2#32 ∧ sent = message :=
  fun _ _ _ _ m _ _ h e => ⟨4, 2#32, m, _, h.message, ⟨rfl, rfl⟩, small_runs h e⟩

/-- With another status in the contract it is false. -/
theorem small_not : ¬ SourceGives small "main" place 24 fun _ _ status _ => status = 1#32 := fun h => by
  have hi : ImageHas (halfBytes (fun _ => 0#16) 2048 4) place 24 Mir.complete (fun _ => true) (2 * 4096) (fun _ => 0#16) (2 * 4096) (2 * 8192) :=
    imageHas_of_wake (q := place) (lim := 8192) (base := 4096) (s := 4096) (C := fun _ => true) (by decide) rfl (by decide) rfl (by decide) (by decide) (by decide)
      (fun x hx => by have hx : 2048 ≤ x ∧ x < 2048 + 4 := of_decide_eq_true hx; omega) _ (like_complete _) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨n, status, after, sent, -, rfl, hx⟩ := h _ _ _ _ _ _ _ hi (fun _ => 0#32)
  have a := execG_add 4 _ _ _ _ _ _ hx
  have b := execG_add n _ _ _ _ _ _ (small_runs hi fun _ => 0#32)
  rw [Nat.add_comm 4 n] at b
  have e := congrArg (fun r => readWord r.2.2 2054) (Option.some.inj (a.symm.trans b))
  have r1 := (complete_reply (q := place) (by decide) after (readWord (fun _ => 0#16) 2048) 1#32 0#32).2.1
  have r2 := (complete_reply (q := place) (by decide) (fun _ => 0#16) (readWord (fun _ => 0#16) 2048) 2#32 0#32).2.1
  exact absurd (r1.symm.trans (e.trans r2)) (by decide)

/-- info: 'Vspa.Backend.SourceForm.small_gives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms small_gives
/-- info: 'Vspa.Backend.SourceForm.small_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms small_not

end Vspa.Backend.SourceForm
