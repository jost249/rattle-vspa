/-
The second instance of docs/TRANSLATION.md: `vspa_kernels::copy_word`, which calls
`copy_half` twice, compiled by the backend from the front end's MIR, computes `copyWord` on the
machine.

```rattle
fn copy_word(w: u32) -> u32
    ensures { result ≡ specs.copy_word w }
{
    copy_half(w & 0xFFFF) | (copy_half(w >> 16) << 16)
}
```

`copyWordFn` is `FromRattle`'s translation of the function's `vspa2` MIR (tested like
`copyHalfFn`, `tests/translation/DumpFn.lean … check`). The two `>>`/`<<` by 16 are `strict`:
the MIR checks `16 < 32` and panics otherwise; those checks are in the code and never taken.
Proved:
- `copyHalf_indep`: `copy_half`'s result does not depend on its locals' starting values (the
  premise `Indep` of a callee);
- `copyWord_exec`: `Mir.exec` of the body, calls included, returns `flushW` of local 0;
- `copyWord_call_ok`: the compiled program (both functions placed as the driver compiles them),
  called with the soft linkage, returns `copyWord g0` in `g0` (`fn_soft_ok`, `TranslationStmts`),
  the Lean twin of `specs.copy_word`.
-/
import VspaModel.Backend.TranslationStmts
import VspaModel.Backend.TranslationCopyHalf
import VspaModel.Proofs.CopyWord

variable [Vspa.Backend.Outs]

namespace Vspa.Backend.Mir

open Vspa.Backend

/-- The program: `copy_word` and its callee. -/
def copyProg : Program := [copyHalfFn, copyWordFn]

/-- The functions that are called, with their arity. -/
def copyAr : String → Option Nat := fun n => if n = "copy_half" then some 1 else none

/-! ## `copy_half` as a callee -/

omit [Vspa.Backend.Outs] in
/-- Whatever the fuel, `copy_half`'s end and memory depend on local 0 only. -/
theorem copyHalf_dep (Gd : Nat → Bool) (P : Program) (top : Nat) (m : Nat → Half) :
    ∀ f (e e' : Nat → Word), e' 0 = e 0 →
      (execG Gd P f top copyHalfFn.body e m).map (fun x => (x.1, x.2.2)) =
        (execG Gd P f top copyHalfFn.body e' m).map (fun x => (x.1, x.2.2)) := by
  intro f e e' h0
  rcases f with _|_|_|_|_|_|_|_|_|_|_|_|_|_|f <;>
    by_cases hz : e 0 = 32768#32 <;>
    simp [execG, copyHalfFn, Rvalue.evalG, Rvalue.eval, Operand.val, setL, apply, bit, canApplyB, h0, hz]

omit [Vspa.Backend.Outs] in
theorem copyHalf_indep (Gd : Nat → Bool) (P : Program) : Indep Gd P copyHalfFn := by
  intro f top e e' m r e1 m1 hx hag
  have h := copyHalf_dep Gd P top m f e e' (hag 0 (by decide))
  rw [hx] at h
  cases h' : execG Gd P f top copyHalfFn.body e' m with
  | none => rw [h'] at h; simp at h
  | some x =>
    obtain ⟨r', e1', m1'⟩ := x
    rw [h'] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨e1', rfl⟩

/-! ## The MIR -/

/-- `copy_word` on words, as the MIR computes it. -/
def flushW (w : Word) : Word := flush32 (w &&& 0xFFFF#32) ||| (flush32 (w >>> 16) <<< 16)

omit [Vspa.Backend.Outs] in
theorem copyWord_exec (top : Nat) (e : Nat → Word) (m : Nat → Half) :
    ∃ e', execG (fun _ => false) copyProg 60 top copyWordFn.body e m = some (.ret (flushW (e 0)), e', m) := by
  by_cases h1 : e 0 &&& 65535#32 = 32768#32 <;> by_cases h2 : e 0 >>> 16 = 32768#32 <;>
  simp [execG, copyProg, copyWordFn, copyHalfFn, Rvalue.evalG, Rvalue.eval, Operand.val, setL, apply, bit,
    canApplyB, flushW, flush32, h1, h2, Stmt.takesAddrL, Stmt.takesAddr, called_false, plus_arrAt]

omit [Vspa.Backend.Outs] in
/-- `flushW` is `copyWord`, the Lean twin of `specs.copy_word`. -/
theorem flushW_eq (w : Word) : flushW w = Vspa.Proofs.copyWord w := by
  have hlo : (w &&& 0xFFFF#32).toNat < 2 ^ 16 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hhi : (w >>> 16).toNat < 2 ^ 16 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := w.isLt; omega
  have hset : (w &&& 0xFFFF#32).setWidth 16 = w.setWidth 16 := by bv_decide
  unfold flushW Vspa.Proofs.copyWord
  rw [copyHalf_spec _ hlo, copyHalf_spec _ hhi, hset]

/-! ## The machine -/

/-- The static need of `copy_word`'s program (docs/BACKEND.md): `copy_half`'s frame, and
`copy_word`'s frame plus `copy_half`'s need. -/
def copyNeed (n : String) : Nat := if n = "copy_word" then 104 + 48 else 48

omit [Vspa.Backend.Outs] in
theorem copyLayout (prog : Array Op) (fnAt : String → Nat) (panicAt : Nat) (lim : Word) (ovf : Nat)
    (chk : String → Bool)
    (hH : Placed prog (fnAt "copy_half") (copyHalfFn.code .soft fnAt (fnAt "copy_half") panicAt lim ovf (chk "copy_half")))
    (hW : Placed prog (fnAt "copy_word") (copyWordFn.code .soft fnAt (fnAt "copy_word") panicAt lim ovf (chk "copy_word")))
    (hsmall : prog.size < 2 ^ 32) (hlim : 104 + 48 ≤ lim.toNat)
    (hchk : chk "copy_word" = true → chk "copy_half" = true) :
    Layout copyProg prog fnAt panicAt copyAr (fun _ => false) lim ovf chk copyNeed 0 where
  placed := by
    intro g hg; simp only [copyProg, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact hH
    · exact hW
  ok := by
    intro g hg; simp only [copyProg, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> rfl
  params := by
    intro g hg; simp only [copyProg, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> decide
  arity := by
    intro g hg p hp; simp only [copyProg, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · simp [copyAr, copyHalfFn] at hp; simp [copyHalfFn, hp]
    · simp [copyAr, copyWordFn] at hp
  needAt := by
    intro g hg; simp only [copyProg, List.mem_cons, List.not_mem_nil, or_false] at hg
    have hh : Stmt.callsOfL copyHalfFn.body = [] := by decide
    have hw : (Stmt.callsOfL copyWordFn.body).all (· == (some "copy_half", 0)) = true := by decide
    rw [List.all_eq_true] at hw
    rcases hg with rfl | rfl
    · exact ⟨fun _ n a h => by rw [hh] at h; simp at h, fun _ => by decide,
        fun _ c a h => by rw [hh] at h; simp at h⟩
    · refine ⟨fun hc n a h => ?_, fun _ => by decide, fun _ c a h => ?_⟩
      · have := hw _ h; simp at this; rw [this.1]; exact hchk hc
      · have := hw _ h; simp at this; obtain ⟨rfl, rfl⟩ := this
        simp only [calleeNeed, copyNeed]; split <;> decide
  fits := by
    intro g hg; simp only [copyProg, List.mem_cons, List.not_mem_nil, or_false] at hg
    have hh : copyHalfFn.maxA = 0 := by decide
    have hw : copyWordFn.maxA = 0 := by decide
    rcases hg with rfl | rfl
    · rw [hh]; show 48 ≤ _; omega
    · rw [hw]; show 104 ≤ _; omega
  stack := fun _ h => Bool.noConfusion h
  indep := by
    intro g hg ha; simp only [copyProg, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact copyHalf_indep _ _
    · simp [copyAr, copyWordFn] at ha
  data := by
    intro g hg h; simp only [copyProg, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> exact absurd rfl h
  small := hsmall

/-- **`copy_word` on the machine.** Both functions placed as the driver compiles them, the soft
call `mv g7, c+4; jmp copy_word; nop; nop` at `c`, a quiet state with the argument in `g0` and
room for the two frames: the run comes back to `c + 4` with `copyWord g0` in `g0`. Memory below
`sp` is unchanged; `sp`, the return stack, `g8`–`g11` and `a12`–`a19` are
kept. Or, with checked frames (`chk`), the run reaches the overflow panic `ovf` (`OvfRun`). -/
theorem copyWord_call_ok {ks : List (String × (St → St))} (prog : Array Op) (fnAt : String → Nat) (panicAt c : Nat) (lim : Word) (ovf : Nat)
    (chk : String → Bool)
    (hH : Placed prog (fnAt "copy_half") (copyHalfFn.code .soft fnAt (fnAt "copy_half") panicAt lim ovf (chk "copy_half")))
    (hW : Placed prog (fnAt "copy_word") (copyWordFn.code .soft fnAt (fnAt "copy_word") panicAt lim ovf (chk "copy_word")))
    (hsmall : prog.size < 2 ^ 32)
    (hC : Placed prog c (callOps .soft c (fnAt "copy_word"))) (hc4 : c + 4 < 2 ^ 32)
    (s : St) (hc : s.pc = c) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hchk : chk "copy_word" = true → chk "copy_half" = true)
    (hst : Room lim s.sp (104 + 48)) (hsb : spMax ≤ s.sp.toNat)
    (hev : s.sp.toNat % 2 = 0) :
    OvfRun prog ks ovf s ∨ ∃ t, Steps prog ks s t ∧
      t.pc = c + 4 ∧ t.rs = s.rs ∧ t.sp = s.sp ∧
      t.g (wr 0) = Vspa.Proofs.copyWord (s.g (wr 0)) ∧
      (∀ h, h < s.sp.toNat → t.mem h = s.mem h) ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ (∀ x : A, 12 ≤ x.val → t.a x = s.a x) ∧
      t.Quiet ∧ t.jump = none ∧ t.trap = false := by
  have L := copyLayout prog fnAt panicAt lim ovf chk hH hW hsmall (by have := hst.1; omega) hchk
  obtain ⟨e', hx⟩ := copyWord_exec 0 (fun i => if i < copyWordFn.params then s.g (wr i) else
    readWord s.mem (slotH (s.sp + BitVec.ofNat 32 copyWordFn.frame.size) i)) (fun _ => 0#16)
  rcases fn_soft_ok L (ForeignsOk.of_nil (by intro f hf; simp [copyProg] at hf; rcases hf with rfl | rfl <;> rfl)) copyWordFn (by simp [copyProg]) c hC hc4 s hc hq hj ht 60 0 (fun _ => 0#16) _ e'
      (fun _ => 0#16) ⟨by have := hst.1; omega, hst.2⟩ (fun _ => by simpa [copyNeed, copyWordFn] using hst)
      (fun _ h => absurd h (by simp)) (Nat.zero_le _) hsb hev (by simp [copyWordFn])
      (by rw [argLocals_le6 _ _ _ _ _ (by decide)]; exact hx) with
    hO | ⟨t, hrun, hpc, hrs, hsp, hv, hlow, hg, ha, hqt, hjt, htt, _⟩
  · exact Or.inl hO
  refine Or.inr ⟨t, hrun, hpc, hrs, hsp, ?_, fun h hh => hlow h hh rfl, hg, ha, hqt, hjt, htt⟩
  rw [hv, ← flushW_eq]
  rfl

end Vspa.Backend.Mir
