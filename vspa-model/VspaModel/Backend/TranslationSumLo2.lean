/-
The third instance of docs/TRANSLATION.md: `vspa_kernels::sum_lo2_indexed`, a loop with a
32-bit load and its checks, compiled by the backend from the front end's MIR, computes
`sumLo2Spec` of the line on the machine: the function the hand kernel `pf_sum_lo2_sx` computes
(`callSumLo2_ok`).

```rattle
pub fn sum_lo2_indexed(line: &[u32; 32]) -> u32
    ensures { result ≡ specs.sum_lo2 line.now }
{
    let mut acc: u32 = 0;
    let mut i: usize = 0;
    while i < 32 {
        acc += line[i] & 0x7FFF;
        i += 1;
    }
    acc + acc
}
```

`sumLo2Fn` is `FromRattle`'s translation of the function's `vspa2` MIR (tested like
`copyHalfFn`, `tests/translation/DumpFn.lean … check`). The bounds checks of `line[i]` and the
overflow checks of `+=` and `acc + acc` are in the code and never taken. Proved:
- `iter_ok`: one round of the loop body, `i < 32`;
- `loop_ok`: the loop from round `i` to its end;
- `sumLo2_exec`: `execG` of the body returns `sumLo2Spec` of the 32 words at the line;
- `sumLo2_call_ok`: the compiled function, called with the soft linkage and a line below the
  stack, returns that in `g0` (`fn_soft_ok`).
-/
import VspaModel.Backend.TranslationStmts
import VspaModel.Backend.TranslationLiterals
import VspaModel.Proofs.SumLo2

variable [Vspa.Backend.Outs]

namespace Vspa.Backend.Mir

open Vspa.Backend
open Vspa.Proofs (sumLo2Spec)

/-! ## Words -/

/-- Word `j` of the line at byte address `p`, as the MIR loads it. -/
def lineW (m : Nat → Half) (p : Word) (j : Nat) : Word :=
  loadValue m .bits32 (p + BitVec.ofNat 32 j <<< 2)

/-- The accumulator after `i` rounds. -/
def accOf (w : Nat → Word) (i : Nat) : Word :=
  (List.range i).foldl (fun acc j => acc + (w j &&& 0x7FFF#32)) 0#32

omit [Vspa.Backend.Outs] in
theorem accOf_succ (w : Nat → Word) (i : Nat) :
    accOf w (i + 1) = accOf w i + (w i &&& 0x7FFF#32) := by
  simp [accOf, List.range_succ, List.foldl_append]

omit [Vspa.Backend.Outs] in
theorem low15_le (x : Word) : (x &&& 0x7FFF#32).toNat ≤ 32767 := by
  rw [BitVec.toNat_and]
  exact Nat.le_trans Nat.and_le_right (by decide)

omit [Vspa.Backend.Outs] in
theorem accOf_le (w : Nat → Word) : ∀ i, i ≤ 32 → (accOf w i).toNat ≤ i * 32767 := by
  intro i
  induction i with
  | zero => intro _; simp [accOf]
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := low15_le (w i)
    rw [accOf_succ, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.succ_mul]; omega

omit [Vspa.Backend.Outs] in
theorem accOf_congr (w w' : Nat → Word) : ∀ i, (∀ j, j < i → w j = w' j) → accOf w i = accOf w' i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro h
    rw [accOf_succ, accOf_succ, ih (fun j hj => h j (by omega)), h i (by omega)]

omit [Vspa.Backend.Outs] in
theorem add_ult_false (a b : Word) (h : a.toNat + b.toNat < 2 ^ 32) : (a + b).ult a = false := by
  simp only [BitVec.ult, BitVec.toNat_add, Nat.mod_eq_of_lt h, decide_eq_false_iff_not]
  omega

omit [Vspa.Backend.Outs] in
theorem addr_toNat (p : Word) (j : Nat) (hj : j < 32) (hp : p.toNat + 128 < 2 ^ 32) :
    (p + BitVec.ofNat 32 j <<< 2).toNat = p.toNat + 4 * j := by
  have hs : (BitVec.ofNat 32 j <<< 2).toNat = 4 * j := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := j) (by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_add, hs, Nat.mod_eq_of_lt (by omega)]

omit [Vspa.Backend.Outs] in
theorem ofNat_ult32 (i : Nat) (hi : i < 2 ^ 32) : (BitVec.ofNat 32 i).ult 32#32 = decide (i < 32) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

omit [Vspa.Backend.Outs] in
theorem sumLo2Spec_acc (w : Nat → Word) : sumLo2Spec w = accOf w 32 + accOf w 32 := rfl

/-! ## The loop -/

omit [Vspa.Backend.Outs] in
theorem round_ok (G : Nat → Bool) (P : Program) (top : Nat) (e : Nat → Word) (m : Nat → Half)
    (hi : (e 62).ult 32#32 = true)
    (hR : wordOk G ((e 59 + e 62 <<< 2).toNat / 2) = true)
    (hov : (e 60 + (loadValue m .bits32 (e 59 + e 62 <<< 2) &&& 32767#32)).ult (e 60) = false)
    (hinc : (e 62 + 1#32).ult (e 62) = false) :
    ∃ e', execG G P 60 top sumRound e m = some (.exit 1, e', m) ∧ e' 62 = e 62 + 1#32 ∧
      e' 59 = e 59 ∧ e' 60 = e 60 + (loadValue m .bits32 (e 59 + e 62 <<< 2) &&& 32767#32) := by
  have h : execG G P 60 top sumRound e m = execG G P 60 top sumRound e m := rfl
  conv at h => rhs; simp [execG, sumRound, Rvalue.evalG, Rvalue.eval, Operand.val, setL, apply, bit,
    canApplyB, hi, hR, hov, hinc, -BitVec.toNat_add, -BitVec.toNat_shiftLeft]
  exact ⟨_, h, by simp [setL], by simp [setL], by simp [setL]⟩

omit [Vspa.Backend.Outs] in
theorem round_end (G : Nat → Bool) (P : Program) (top : Nat) (e : Nat → Word) (m : Nat → Half)
    (hi : (e 62).ult 32#32 = false) :
    ∃ e', execG G P 60 top sumRound e m = some (.exit 0, e', m) ∧ e' 60 = e 60 := by
  have h : execG G P 60 top sumRound e m = execG G P 60 top sumRound e m := rfl
  conv at h => rhs; simp [execG, sumRound, Rvalue.evalG, Rvalue.eval, Operand.val, setL, apply, bit,
    canApplyB, hi]
  exact ⟨_, h, by simp [setL]⟩

omit [Vspa.Backend.Outs] in
theorem body_round (G : Nat → Bool) (P : Program) (top : Nat) (e : Nat → Word) (m : Nat → Half)
    (hi : (e 62).ult 32#32 = true)
    (hR : wordOk G ((e 59 + e 62 <<< 2).toNat / 2) = true)
    (hov : (e 60 + (loadValue m .bits32 (e 59 + e 62 <<< 2) &&& 32767#32)).ult (e 60) = false)
    (hinc : (e 62 + 1#32).ult (e 62) = false) :
    ∃ e', execG G P 63 top sumBody e m = some (.done, e', m) ∧ e' 62 = e 62 + 1#32 ∧
      e' 59 = e 59 ∧ e' 60 = e 60 + (loadValue m .bits32 (e 59 + e 62 <<< 2) &&& 32767#32) := by
  obtain ⟨e', h, h62, h59, h60⟩ := round_ok G P top e m hi hR hov hinc
  have h' := execG_add 1 _ _ _ _ _ _ h
  exact ⟨e', by simp [sumBody, execG, h'], h62, h59, h60⟩

omit [Vspa.Backend.Outs] in
theorem body_end (G : Nat → Bool) (P : Program) (top : Nat) (e : Nat → Word) (m : Nat → Half)
    (hi : (e 62).ult 32#32 = false) :
    ∃ e', execG G P 63 top sumBody e m = some (.exit 1, e', m) ∧ e' 60 = e 60 := by
  obtain ⟨e', h, h60⟩ := round_end G P top e m hi
  have h' := execG_add 1 _ _ _ _ _ _ h
  have hb : execG G P 63 top sumBody e m = execG G P 63 top sumBody e m := rfl
  conv at hb => rhs; simp [sumBody, execG, h', Rvalue.evalG, Rvalue.eval, Operand.val]
  exact ⟨_, hb, by simp [setL, h60]⟩

omit [Vspa.Backend.Outs] in
/-- The loop from round `i = 32 - n` on, the line at `p` in the guard. -/
theorem loop_ok (G : Nat → Bool) (P : Program) (top : Nat) (m : Nat → Half) (p : Word)
    (hfoot : ∀ j, j < 32 → wordOk G ((p + BitVec.ofNat 32 j <<< 2).toNat / 2) = true)
    (hp : p.toNat + 128 < 2 ^ 32) :
    ∀ n i (e : Nat → Word), i + n = 32 → e 62 = BitVec.ofNat 32 i → e 59 = p →
      e 60 = accOf (lineW m p) i →
      ∃ e', execG G P (64 + n) top [.loop sumBody] e m = some (.exit 0, e', m) ∧
        e' 60 = accOf (lineW m p) 32 := by
  intro n
  induction n with
  | zero =>
    intro i e hin h62 h59 h60
    have hi : i = 32 := by omega
    subst hi
    obtain ⟨e', hb, h60'⟩ := body_end G P top e m (by rw [h62]; rfl)
    exact ⟨e', execG_loop_exit1 hb, by rw [h60', h60]⟩
  | succ n ih =>
    intro i e hin h62 h59 h60
    have hi32 : i < 32 := by omega
    have hacc := accOf_le (lineW m p) i (by omega)
    obtain ⟨e1, hb, h62', h59', h60'⟩ := body_round G P top e m
      (by rw [h62, ofNat_ult32 i (by omega)]; simp [hi32])
      (by rw [h59, h62]; exact hfoot i hi32)
      (by
        apply add_ult_false
        have := low15_le (loadValue m .bits32 (e 59 + e 62 <<< 2))
        rw [h60]; omega)
      (by
        apply add_ult_false
        rw [h62, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega)
    have hb' := execG_add (n + 1) _ _ _ _ _ _ hb
    rw [show 63 + (n + 1) = 64 + n by omega] at hb'
    obtain ⟨e', hl, hacc'⟩ := ih (i + 1) e1 (by omega)
      (by rw [h62', h62]; simp [BitVec.ofNat_add])
      (by rw [h59', h59])
      (by rw [h60', h60, accOf_succ, h59, h62]; rfl)
    refine ⟨e', ?_, hacc'⟩
    rw [show 64 + (n + 1) = (64 + n) + 1 by omega, execG_loop_done hb']
    exact hl

/-! ## The function in MIR -/

omit [Vspa.Backend.Outs] in
theorem pre_ok (G : Nat → Bool) (P : Program) (top : Nat) (e : Nat → Word) (m : Nat → Half) :
    ∃ e1, execG G P 20 top sumPre e m = some (.done, e1, m) ∧ e1 62 = 0#32 ∧ e1 59 = e 0 ∧
      e1 60 = 0#32 := by
  have h : execG G P 20 top sumPre e m = execG G P 20 top sumPre e m := rfl
  conv at h => rhs; simp [execG, sumPre, Rvalue.evalG, Rvalue.eval, Operand.val, setL]
  exact ⟨_, h, by simp [setL], by simp [setL], by simp [setL]⟩

omit [Vspa.Backend.Outs] in
theorem post_ok (G : Nat → Bool) (P : Program) (top : Nat) (e : Nat → Word) (m : Nat → Half)
    (hov : (e 60 + e 60).ult (e 60) = false) :
    ∃ e1, execG G P 20 top sumPost e m = some (.done, e1, m) ∧ e1 1 = e 60 + e 60 := by
  have h : execG G P 20 top sumPost e m = execG G P 20 top sumPost e m := rfl
  conv at h => rhs; simp [execG, sumPost, Rvalue.evalG, Rvalue.eval, Operand.val, setL, apply, bit,
    canApplyB, hov]
  exact ⟨_, h, by simp [setL]⟩

omit [Vspa.Backend.Outs] in
/-- **`sum_lo2_indexed` in MIR.** With the line's 32 words at byte address `e 0` in the guard, the body
returns `sumLo2Spec` of its 32 words and leaves memory as it is. -/
theorem sumLo2_exec (G : Nat → Bool) (P : Program) (top : Nat) (e : Nat → Word) (m : Nat → Half)
    (hG : ∀ j, j < 32 → wordOk G (elemH (e 0) j) = true) (hp : (e 0).toNat + 128 < 2 ^ 32) :
    ∃ e', execG G P 119 top sumLo2Fn.body e m =
      some (.ret (sumLo2Spec (fun i => readWord m ((e 0).toNat / 2 + 2 * i))), e', m) := by
  have hfoot : ∀ j, j < 32 → wordOk G ((e 0 + BitVec.ofNat 32 j <<< 2).toNat / 2) = true := hG
  obtain ⟨e1, hpre, h62, h59, h60⟩ := pre_ok G P top e m
  obtain ⟨e2, hl, hacc⟩ := loop_ok G P top m (e 0) hfoot hp 32 0 e1 rfl h62 h59 (by rw [h60]; rfl)
  have hA := accOf_le (lineW m (e 0)) 32 (Nat.le_refl _)
  obtain ⟨e3, hpost, h1⟩ := post_ok G P top e2 m
    (by apply add_ult_false; rw [hacc]; omega)
  have hpost' := execG_add 76 _ _ _ _ _ _ hpost
  rw [show 20 + 76 = 96 from rfl] at hpost'
  rw [show 64 + 32 = 96 from rfl] at hl
  have hB := execG_append (G := G) (P := P) (top := top) 97 20 _ _ _ _ _ hpre
    (by rw [show (97 : Nat) = 96 + 1 from rfl, execG_block_exit0 hl]; exact hpost')
  rw [show 20 + 97 = 117 from rfl] at hB
  have hB' := execG_add 1 _ _ _ _ _ _ hB
  refine ⟨e3, ?_⟩
  have hbody : sumLo2Fn.body = [.block (sumPre ++ .block [.loop sumBody] :: sumPost), .ret (.loc 1)] :=
    rfl
  have hw : accOf (lineW m (e 0)) 32 = accOf (fun i => readWord m ((e 0).toNat / 2 + 2 * i)) 32 :=
    accOf_congr _ _ 32 (fun j hj => by
      simp only [lineW, loadValue]; rw [addr_toNat _ j hj hp]; congr 1; omega)
  rw [hbody, show (119 : Nat) = 117 + 1 + 1 from rfl, execG_block_done hB', execG_ret,
    sumLo2Spec_acc, ← hw, ← hacc, ← h1]
  rfl

/-! ## The machine -/

omit [Vspa.Backend.Outs] in
theorem sumLo2Layout (prog : Array Op) (fnAt : String → Nat) (panicAt : Nat) (Gd : Nat → Bool)
    (lim : Word) (ovf : Nat) (chk : String → Bool)
    (hF : Placed prog (fnAt "sum_lo2_indexed")
      (sumLo2Fn.code .soft fnAt (fnAt "sum_lo2_indexed") panicAt lim ovf (chk "sum_lo2_indexed")))
    (hsmall : prog.size < 2 ^ 32) (hlim : 184 ≤ lim.toNat)
    (lo : Nat) (hGd : ∀ h, Gd h = true → h < lo ∨ lim.toNat ≤ h) :
    Layout [sumLo2Fn] prog fnAt panicAt (fun _ => none) Gd lim ovf chk (fun _ => 184) lo where
  placed := by
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg; exact hF
  ok := by
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg; rfl
  params := by
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg; decide
  arity := by intro g _ p hp; simp at hp
  needAt := by
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    have hc : Stmt.callsOfL sumLo2Fn.body = [] := by decide
    exact ⟨fun _ n a h => by rw [hc] at h; simp at h, fun _ => by decide,
      fun _ c a h => by rw [hc] at h; simp at h⟩
  fits := by
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    have hm : sumLo2Fn.maxA = 0 := by decide
    rw [hm]; exact hlim
  stack := hGd
  indep := by intro g _ ha; simp at ha
  data := by
    intro g hg h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg; exact absurd rfl h
  small := hsmall

/-- **`sum_lo2_indexed` on the machine.** The function placed as the driver compiles it, the soft
call `mv g7, c+4; jmp sum_lo2_indexed; nop; nop` at `c`, a quiet state with the line's byte
address `q` in `g0`, the line below the stack (`q / 2 + 64 ≤ sp`, in half-words) and room for
the frame: the run comes back to `c + 4` with `sumLo2Spec` of the line's 32 words in `g0`, the
value `callSumLo2_ok` gives for the hand kernel. Memory below `sp` is unchanged; `sp`, the
return stack, `g8`–`g11` and `a12`–`a19` are kept. Or, if the function
checks its frame (`chk`), the run reaches the overflow panic `ovf` (`OvfRun`). -/
theorem sumLo2_call_ok {ks : List (String × (St → St))} (prog : Array Op) (fnAt : String → Nat) (panicAt c : Nat) (lim : Word) (ovf : Nat)
    (chk : String → Bool)
    (hF : Placed prog (fnAt "sum_lo2_indexed")
      (sumLo2Fn.code .soft fnAt (fnAt "sum_lo2_indexed") panicAt lim ovf (chk "sum_lo2_indexed")))
    (hsmall : prog.size < 2 ^ 32)
    (hC : Placed prog c (callOps .soft c (fnAt "sum_lo2_indexed"))) (hc4 : c + 4 < 2 ^ 32)
    (s : St) (hc : s.pc = c) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hline : (s.g (wr 0)).toNat / 2 + 64 ≤ s.sp.toNat)
    (hst : Room lim s.sp 184) (hsb : spMax ≤ s.sp.toNat)
    (hev : s.sp.toNat % 2 = 0) :
    OvfRun prog ks ovf s ∨ ∃ t, Steps prog ks s t ∧
      t.pc = c + 4 ∧ t.rs = s.rs ∧ t.sp = s.sp ∧
      t.g (wr 0) = sumLo2Spec (fun i => readWord s.mem ((s.g (wr 0)).toNat / 2 + 2 * i)) ∧
      (∀ h, h < s.sp.toNat → t.mem h = s.mem h) ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ (∀ x : A, 12 ≤ x.val → t.a x = s.a x) ∧
      t.Quiet ∧ t.jump = none ∧ t.trap = false := by
  let Gd : Nat → Bool := fun h => decide (h < s.sp.toNat)
  have L := sumLo2Layout prog fnAt panicAt Gd lim ovf chk hF hsmall (by have := hst.1; omega)
    s.sp.toNat (fun h hh => Or.inl (by simpa [Gd] using hh))
  let e0 : Nat → Word := fun i => if i < sumLo2Fn.params then s.g (wr i) else
    readWord s.mem (slotH (s.sp + BitVec.ofNat 32 sumLo2Fn.frame.size) i)
  have h0 : e0 0 = s.g (wr 0) := rfl
  have hp : (e0 0).toNat + 128 < 2 ^ 32 := by rw [h0]; have := hst.1; have := hst.2; omega
  obtain ⟨e', hx⟩ := sumLo2_exec Gd [sumLo2Fn] 0 e0 s.mem (fun j hj => by
      rw [elemH_eq _ j (by omega)]
      simp only [wordOk, Gd, Bool.and_eq_true, decide_eq_true_eq]; rw [h0] at hp ⊢; omega) hp
  rw [h0] at hx
  rcases fn_soft_ok L (ForeignsOk.of_nil (by intro f hf; simp at hf; subst hf; rfl)) sumLo2Fn (by simp) c hC hc4 s hc hq hj ht 119 0 s.mem _ e' s.mem
      ⟨by have := hst.1; omega, hst.2⟩ (fun _ => hst)
      (fun _ _ => rfl) (Nat.le_refl _) hsb hev (by simp [sumLo2Fn])
      (by rw [argLocals_le6 _ _ _ _ _ (by decide)]; exact hx) with
    hO | ⟨t, hrun, hpc, hrs, hsp, hv, hlow, hg, ha, hqt, hjt, htt, hmG⟩
  · exact Or.inl hO
  refine Or.inr ⟨t, hrun, hpc, hrs, hsp, hv, fun h hh => ?_, hg, ha, hqt, hjt, htt⟩
  cases hgd : Gd h
  · exact hlow h hh hgd
  · exact hmG h hgd

end Vspa.Backend.Mir
