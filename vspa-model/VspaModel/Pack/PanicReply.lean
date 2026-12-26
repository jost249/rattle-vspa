/-
`rattle_panic` of a program that gets a message from the M4 (docs/BACKEND.md): the reply is status 3 and then
`answer`, so that the M4 waits for no longer than usual and can tell this from "invalid request" (2). A program with a verdict never gets here.

The number of the request is read from the first word of the message, since `rattle_panic` has no arguments. The program may have written that
word. Then `answer` is no number that the M4 waits for, and the M4 finds out by its time limit, as if the program hung.
-/
import VspaModel.Pack.ProgPanic
import VspaModel.Backend.EntryCalls

namespace Vspa.Pack.ProgPacked
open Vspa.Backend Vspa.Backend.Mir Vspa.Backend.EntryCalls

/-- The half-word addresses of the message and of the reply. -/
def msgAt (p : Place) : Word := BitVec.ofNat 32 (p.message / 2)
def repAt (p : Place) : Word := BitVec.ofNat 32 (p.reply / 2)

def panicReply (p : Place) : List Op :=
  [.mvi (wr 0) (msgAt p), .toA 0 (wr 0), .ld (wr 1) 0 0, .mvi (wr 0) (repAt p), .toA 0 (wr 0), .mvi (wr 2) 3#32,
   .st 0 2 (wr 2), .st 0 4 (wr 1), .rts, .nop, .nop]

/-- Memory after its first store, and after both. The addresses are those of `St.addr`. -/
def panicMem (p : Place) (m : Nat → Half) : Nat → (Nat → Half)
  | 0 => m
  | 1 => writeWord m (((repAt p).toNat + 2) % 2 ^ 31) 3#32
  | _ + 2 => writeWord (writeWord m (((repAt p).toNat + 2) % 2 ^ 31) 3#32) (((repAt p).toNat + 4) % 2 ^ 31)
    (readWord m (((msgAt p).toNat + 0) % 2 ^ 31))

/-- The effect: the two words of the reply, and the registers it uses. -/
def panicEff (p : Place) (s : Backend.St) : Backend.St :=
  { s with g := upd (upd (upd (upd s.g (wr 0) (msgAt p)) (wr 0) (repAt p)) (wr 1) (readWord s.mem (((msgAt p).toNat + 0) % 2 ^ 31))) (wr 2) 3#32,
           a := upd (upd s.a 0 (msgAt p)) 0 (repAt p),
           mem := panicMem p s.mem 2 }

theorem run0_snoc (prog : Array Op) : ∀ (n : Nat) (s : Backend.St), run0 prog (n + 1) s = run0 prog 1 (run0 prog n s)
  | 0, _ => rfl
  | n + 1, s => by
    by_cases ht : s.trap = true
    · have h : ∀ k, run0 prog k s = s := fun k => by cases k <;> simp [run0, ht]
      rw [h, h, h]
    · cases hp : prog[s.pc]? with
      | none =>
        have h : ∀ k, run0 prog k s = s := fun k => by cases k <;> simp [run0, ht, hp]
        rw [h, h, h]
      | some op =>
        have h : ∀ k, run0 prog (k + 1) s = run0 prog k (run0 prog 1 s) := fun k => by simp [run0, ht, hp]
        rw [h (n + 1), h n, run0_snoc prog n]

seal writeWord readWord in
/-- **The routine op by op**: `status` is written before `answer`, and after all eleven ops control is at the return address. -/
theorem panicReply_run (p : Place) (s : Backend.St) (hq : s.Quiet) (hpc : s.pc = 0) (hj : s.jump = none) (ht : s.trap = false)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest) :
    (∀ k, k ≤ 11 → (run0 (panicReply p).toArray k s).mem = panicMem p s.mem (k - 6)) ∧
    run0 (panicReply p).toArray 11 s = { panicEff p s with pc := ret, rs := rest } := by
  obtain ⟨hp, hf⟩ := hq
  obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap, lc⟩ := s
  simp only at hp hf hpc hj ht hrs; subst hp hf hpc hj ht hrs
  unfold panicEff panicReply panicMem
  generalize repAt p = R
  generalize msgAt p = M
  let P : Array Op := [.mvi (wr 0) M, .toA 0 (wr 0), .ld (wr 1) 0 0, .mvi (wr 0) R, .toA 0 (wr 0), .mvi (wr 2) 3#32,
    .st 0 2 (wr 2), .st 0 4 (wr 1), .rts, .nop, .nop].toArray
  let g1 := upd g (wr 0) M
  let g4 := upd g1 (wr 0) R
  let v := readWord mem ((M.toNat + 0) % 2 ^ 31)
  let g6 := upd (upd g4 (wr 1) v) (wr 2) 3#32
  let a2 := upd a 0 M
  let a5 := upd a2 0 R
  let m7 := writeWord mem ((R.toNat + 2) % 2 ^ 31) 3#32
  let m8 := writeWord m7 ((R.toNat + 4) % 2 ^ 31) v
  let S := fun g a mem pending pc jump rs => (⟨g, a, mem, flags, none, pending, pc, jump, sp, rs, false, lc⟩ : Backend.St)
  have h1 : run0 P 1 (S g a mem [] 0 none (ret :: rest)) = S g1 a mem [] 1 none (ret :: rest) := rfl
  have h2 : run0 P 2 (S g a mem [] 0 none (ret :: rest)) = S g1 a2 mem [] 2 none (ret :: rest) := by rw [run0_snoc, h1]; rfl
  have h3 : run0 P 3 (S g a mem [] 0 none (ret :: rest)) = S g1 a2 mem [(wr 1, v, 3)] 3 none (ret :: rest) := by rw [run0_snoc, h2]; rfl
  have h4 : run0 P 4 (S g a mem [] 0 none (ret :: rest)) = S g4 a2 mem [(wr 1, v, 2)] 4 none (ret :: rest) := by rw [run0_snoc, h3]; rfl
  have h5 : run0 P 5 (S g a mem [] 0 none (ret :: rest)) = S g4 a5 mem [(wr 1, v, 1)] 5 none (ret :: rest) := by rw [run0_snoc, h4]; rfl
  have h6 : run0 P 6 (S g a mem [] 0 none (ret :: rest)) = S g6 a5 mem [] 6 none (ret :: rest) := by rw [run0_snoc, h5]; rfl
  have h7 : run0 P 7 (S g a mem [] 0 none (ret :: rest)) = S g6 a5 m7 [] 7 none (ret :: rest) := by rw [run0_snoc, h6]; rfl
  have h8 : run0 P 8 (S g a mem [] 0 none (ret :: rest)) = S g6 a5 m8 [] 8 none (ret :: rest) := by rw [run0_snoc, h7]; rfl
  have h9 : run0 P 9 (S g a mem [] 0 none (ret :: rest)) = S g6 a5 m8 [] 9 (some (2, ret)) rest := by rw [run0_snoc, h8]; rfl
  have h10 : run0 P 10 (S g a mem [] 0 none (ret :: rest)) = S g6 a5 m8 [] 10 (some (1, ret)) rest := by rw [run0_snoc, h9]; rfl
  have h11 : run0 P 11 (S g a mem [] 0 none (ret :: rest)) = S g6 a5 m8 [] ret none rest := by rw [run0_snoc, h10]; rfl
  refine ⟨fun k hk => ?_, h11⟩
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · rfl
  · exact congrArg (·.mem) h1
  · exact congrArg (·.mem) h2
  · exact congrArg (·.mem) h3
  · exact congrArg (·.mem) h4
  · exact congrArg (·.mem) h5
  · exact congrArg (·.mem) h6
  · exact congrArg (·.mem) h7
  · exact congrArg (·.mem) h8
  · exact congrArg (·.mem) h9
  · exact congrArg (·.mem) h10
  · exact congrArg (·.mem) h11

/-- The variables of `rattle_panic`: `status` and `answer`. -/
def panicVars (p : Place) (x : Nat) : Prop :=
  (((repAt p).toNat + 2) % 2 ^ 31 ≤ x + 1 ∧ x ≤ ((repAt p).toNat + 2) % 2 ^ 31 + 1) ∨
    (((repAt p).toNat + 4) % 2 ^ 31 ≤ x + 1 ∧ x ≤ ((repAt p).toNat + 4) % 2 ^ 31 + 1)

/-- **It keeps what `PanicC` asks**, without stack of its own. -/
theorem panicReply_ok (p : Place) : PanicC (panicEff p) (panicVars p) 0 := by
  refine ⟨fun _ h => h, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun s j hj => ?_, fun s x _ hv => ?_⟩
  · have ne : ∀ n : Fin 3, j ≠ wr n.val := fun n h => by
      have := congrArg Fin.val h
      revert this; revert hj; revert n; revert j; decide
    show upd (upd (upd (upd s.g _ _) _ _) _ _) _ _ j = _
    simp only [upd]
    rw [if_neg (show j ≠ wr 2 from ne ⟨2, by decide⟩), if_neg (show j ≠ wr 1 from ne ⟨1, by decide⟩), if_neg (show j ≠ wr 0 from ne ⟨0, by decide⟩),
      if_neg (show j ≠ wr 0 from ne ⟨0, by decide⟩)]
  · unfold panicVars at hv
    show writeWord (writeWord s.mem _ _) _ _ x = _
    rw [writeWord_other _ _ _ _ (by omega), writeWord_other _ _ _ _ (by omega)]

theorem panicReply_pc (p : Place) (s : Backend.St) (pc : Nat) : panicEff p { s with pc := pc } = { panicEff p s with pc := pc } := rfl

/-- The routine as text, one op in a bundle. -/
def panicText (p : Place) : List String :=
  ["    .section .text", s!"    .global _{panicSym}", s!"    .type _{panicSym}, @function", s!"_{panicSym}:"] ++
  (panicReply p).map (fun op => s!"    {op.text fun _ => ""};") ++ [s!"    .size _{panicSym}, .-_{panicSym}"]

end Vspa.Pack.ProgPacked
