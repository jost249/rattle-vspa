/-
Prototype of docs/TRANSLATION.md: `vspa_kernels::copy_half`, compiled by the backend from the
front end's MIR, computes `cpHalf` on the machine.

```rattle
fn copy_half(h: u32) -> u32
    requires { h < 2 ^ 16 }
    ensures { result ≡ specs.cp_half h }
{
    if h == 0x8000 { 0 } else { h }
}
```

`copyHalfFn` is the driver's MIR that `FromRattle` makes of the function's `vspa2` MIR
(`tests/translation/DumpFn.lean` prints it). That the literal equals the translation is TESTED,
not proved: it is the seam of option A (docs/TRANSLATION.md). Everything after it is proved:
- `copyHalf_exec`: `Mir.exec` of the body returns `flush` of the argument, for any starting
  values of the other locals (the compiled code does not clear them);
- `copyHalf_call_ok`: the compiled function, called with the soft linkage, comes back with that
  value in `g0` (from `fn_call_soft_ok`, `TranslationProofs.lean`);
- `copyHalf_spec`: for `h < 2¹⁶`, that value is `cpHalf` (the Lean twin of the AnTT
  `specs.cp_half`, mirror-tested on all 65,536 half-words), so the compiled code meets the
  contract that Rattle proved of the source.
-/
import VspaModel.Backend.TranslationProofs
import VspaModel.Backend.TranslationLiterals
import VspaModel.Proofs.CopyWord

namespace Vspa.Backend.Mir

open Vspa.Backend

/-- Its `Ctl` (`Fn.toCtl`). -/
def copyHalfCtl : Ctl :=
  match copyHalfFn.toCtl with
  | some c => c
  | none => .cmd .skip

theorem copyHalf_toCtl : copyHalfFn.toCtl = some copyHalfCtl := rfl

theorem copyHalf_okL : Stmt.okL copyHalfFn.locals 0 copyHalfFn.body = true := rfl

theorem copyHalf_leaf : copyHalfFn.frame.leaf = true := rfl

theorem copyHalf_need : copyHalfCtl.need ≤ 7 := by decide

/-- `−0` flushed to `+0`, on a word. -/
def flush32 (x : Word) : Word := if x = 0x8000#32 then 0#32 else x

/-- **The MIR.** From any locals, the body returns `flush32` of local 0 and leaves memory alone.
(Only local 0, the parameter, is read before it is written.) -/
theorem copyHalf_exec (prog : Program) (top : Nat) (e : Nat → Word) (m : Nat → Half) :
    ∃ e', exec prog 40 top copyHalfFn.body e m = some (.ret (flush32 (e 0)), e', m) := by
  by_cases hx : e 0 = 0x8000#32 <;>
    simp [exec, copyHalfFn, Rvalue.eval, Operand.val, setL, apply, bit, canApplyB, flush32, hx]

/-- **The compiled function.** `copy_half` placed at `F` as the driver compiles it, called with
`mv g7, c+4; jmp F; nop; nop` at `c` from a quiet state with the argument in `g0`: the run
comes back to `c + 4` with `flush32 g0` in `g0`. Memory changes only in the callee's frame
slots; `sp`, the return stack, `g8`–`g11` and the address registers but `a10` are kept. -/
theorem copyHalf_call_ok (prog : Array Op) (F c : Nat) (fnAt : String → Nat) (panicAt : Nat)
    (lim : Word) (ovf : Nat) (ck : Bool)
    (hF : Placed prog F (copyHalfFn.code .soft fnAt F panicAt lim ovf ck))
    (hC : Placed prog c (callOps .soft c F)) (hc4 : c + 4 < 2 ^ 32)
    (s : St) (hc : s.pc = c) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hfit : Fits (s.sp + BitVec.ofNat 32 copyHalfFn.frame.size) copyHalfFn.locals)
    (hchk : (lim - BitVec.ofNat 32 copyHalfFn.frame.size).ult s.sp = false)
    (hlim : copyHalfFn.frame.size ≤ lim.toNat ∧ lim.toNat < 2 ^ 19) (hbase : spMax ≤ s.sp.toNat) :
    ∃ k t, (∀ fu, Backend.run prog (k + fu) s = Backend.run prog fu t) ∧
      t.pc = c + 4 ∧ t.rs = s.rs ∧ t.sp = s.sp ∧ t.g (wr 0) = flush32 (s.g (wr 0)) ∧
      Only (s.sp + BitVec.ofNat 32 copyHalfFn.frame.size) copyHalfFn.locals s.mem t.mem ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ (∀ x, x ≠ ta → t.a x = s.a x) ∧
      t.Quiet ∧ t.jump = none ∧ t.trap = false := by
  obtain ⟨e', hx⟩ := copyHalf_exec [] 0 (fun i => if i < copyHalfFn.params then s.g (wr i) else
    readWord s.mem (slotH (s.sp + BitVec.ofNat 32 copyHalfFn.frame.size) i)) (fun _ => 0#16)
  have h0 : (if 0 < copyHalfFn.params then s.g (wr 0) else
      readWord s.mem (slotH (s.sp + BitVec.ofNat 32 copyHalfFn.frame.size) 0)) = s.g (wr 0) := rfl
  rw [h0] at hx
  exact fn_call_soft_ok prog F c copyHalfFn fnAt panicAt copyHalfCtl (by decide) (by decide)
    copyHalf_okL copyHalf_toCtl copyHalf_leaf copyHalf_need lim ovf ck hF hC hc4 s hc hq hj ht hfit
    hchk hlim hbase
    [] 40 0 (fun _ => 0#16) _ e' _ hx

/-- **The contract.** For a half-word argument, `flush32` is `cpHalf`, the Lean twin of
`specs.cp_half`: the compiled code computes what `copy_half`'s `ensures` says. -/
theorem copyHalf_spec (h : Word) (hh : h.toNat < 2 ^ 16) :
    flush32 h = (Vspa.Proofs.cpHalf (h.setWidth 16)).setWidth 32 := by
  rw [Vspa.Proofs.cpHalf_eq]
  unfold flush32 Vspa.Proofs.flush0
  by_cases e : h = 0x8000#32
  · subst e; decide
  · have e16 : h.setWidth 16 ≠ 0x8000#16 := by
      intro h16
      apply e
      apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat h16
      simp [BitVec.toNat_setWidth] at this
      simp; omega
    rw [if_neg e, if_neg e16]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]; omega

end Vspa.Backend.Mir
