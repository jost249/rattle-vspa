/-
`sum_lo2_ab` (vspa_kernels' `milestone_kernels`): a stack array filled by a loop, then passed to
`sum_lo2_indexed` (docs/TRANSLATION.md, the stepping stone before `frame`), on `execG`.

First `sum_lo2_indexed`'s MIR lemmas again, on `execG`: its load reads through the guard.
-/
import VspaModel.Backend.TranslationMem
import VspaModel.Backend.TranslationSumLo2

variable [Vspa.Backend.Outs]

namespace Vspa.Backend.Mir

open Vspa.Backend
open Vspa.Proofs (sumLo2Spec)

/-! ## The MIR -/

def abProg : Program := [sumLo2Fn, wrappingMulFn, wrappingAddFn, sumLo2AbFn]

omit [Vspa.Backend.Outs] in
theorem abProg_mul : abProg.find? (·.name == "wrapping_mul") = some wrappingMulFn := rfl
omit [Vspa.Backend.Outs] in
theorem abProg_add : abProg.find? (·.name == "wrapping_add") = some wrappingAddFn := rfl
omit [Vspa.Backend.Outs] in
theorem abProg_sum : abProg.find? (·.name == "sum_lo2_indexed") = some sumLo2Fn := rfl

omit [Vspa.Backend.Outs] in
theorem abRound_ok (G : Nat → Bool) (top : Nat) (e : Nat → Word) (m : Nat → Half) (k : Nat)
    (hk : k < 32) (he : e 145 = BitVec.ofNat 32 k)
    (hS : storeOk G .bits32 (e 8 + BitVec.ofNat 32 k <<< 2) = true) :
    ∃ e', execG G abProg 80 top abRound e m =
      some (.exit 1, e', writeWord m (elemH (e 8) k) (e 74 ^^^ e 73 * BitVec.ofNat 32 k)) ∧
      e' 145 = BitVec.ofNat 32 (k + 1) ∧ e' 8 = e 8 ∧ e' 74 = e 74 ∧ e' 73 = e 73 := by
  have hlt : (BitVec.ofNat 32 k).ult 32#32 = true := by
    rw [ofNat_ult32 k (by omega)]; simp [hk]
  have h : execG G abProg 80 top abRound e m = execG G abProg 80 top abRound e m := rfl
  conv at h => rhs; simp [execG, abRound, Rvalue.evalG, Rvalue.eval, Operand.val, setL, apply, bit,
    canApplyB, he, hlt, hS, storeEffect, abProg_mul, abProg_add, wrappingMulFn, wrappingAddFn,
    -BitVec.toNat_add, -BitVec.toNat_shiftLeft]
  refine ⟨_, h, ?_, ?_, ?_, ?_⟩ <;> simp [setL, BitVec.ofNat_add]

omit [Vspa.Backend.Outs] in
theorem abRound_end (G : Nat → Bool) (top : Nat) (e : Nat → Word) (m : Nat → Half)
    (he : e 145 = 32#32) :
    ∃ e', execG G abProg 80 top abRound e m = some (.exit 0, e', m) ∧ e' 8 = e 8 := by
  have hlt : (32#32 : Word).ult 32#32 = false := by decide
  have h : execG G abProg 80 top abRound e m = execG G abProg 80 top abRound e m := rfl
  conv at h => rhs; simp [execG, abRound, Rvalue.evalG, Rvalue.eval, Operand.val, setL, apply, bit,
    canApplyB, he, hlt]
  exact ⟨_, h, by simp [setL]⟩

omit [Vspa.Backend.Outs] in
theorem abBody_round (G : Nat → Bool) (top : Nat) (e : Nat → Word) (m : Nat → Half) (k : Nat)
    (hk : k < 32) (he : e 145 = BitVec.ofNat 32 k)
    (hS : storeOk G .bits32 (e 8 + BitVec.ofNat 32 k <<< 2) = true) :
    ∃ e', execG G abProg 83 top abBody e m =
      some (.done, e', writeWord m (elemH (e 8) k) (e 74 ^^^ e 73 * BitVec.ofNat 32 k)) ∧
      e' 145 = BitVec.ofNat 32 (k + 1) ∧ e' 8 = e 8 ∧ e' 74 = e 74 ∧ e' 73 = e 73 := by
  obtain ⟨e', h, h1, h2, h3, h4⟩ := abRound_ok G top e m k hk he hS
  have h' := execG_add 1 _ _ _ _ _ _ h
  exact ⟨e', by simp [abBody, execG, h'], h1, h2, h3, h4⟩

omit [Vspa.Backend.Outs] in
theorem abBody_end (G : Nat → Bool) (top : Nat) (e : Nat → Word) (m : Nat → Half)
    (he : e 145 = 32#32) :
    ∃ e', execG G abProg 83 top abBody e m = some (.exit 1, e', m) ∧ e' 8 = e 8 := by
  obtain ⟨e', h, h8⟩ := abRound_end G top e m he
  have h' := execG_add 1 _ _ _ _ _ _ h
  have hb : execG G abProg 83 top abBody e m = execG G abProg 83 top abBody e m := rfl
  conv at hb => rhs; simp [abBody, execG, h', Rvalue.evalG, Rvalue.eval, Operand.val]
  exact ⟨_, hb, by simp [setL, h8]⟩

omit [Vspa.Backend.Outs] in
/-- The value loop from round `k` on. -/
theorem abLoop_ok (G : Nat → Bool) (top : Nat) :
    ∀ r k (e : Nat → Word) (m : Nat → Half), k + r = 32 → e 145 = BitVec.ofNat 32 k →
      (∀ j, k ≤ j → j < 32 → storeOk G .bits32 (e 8 + BitVec.ofNat 32 j <<< 2) = true) →
      ∃ e', execG G abProg (84 + r) top [.loop abBody] e m =
        some (.exit 0, e',
          storeLoop (elemH (e 8)) (fun j _ => e 74 ^^^ e 73 * BitVec.ofNat 32 j) m k r) ∧
        e' 8 = e 8 := by
  intro r
  induction r with
  | zero =>
    intro k e m hkr he _
    have hk : k = 32 := by omega
    subst hk
    obtain ⟨e', hb, h8⟩ := abBody_end G top e m he
    exact ⟨e', execG_loop_exit1 hb, h8⟩
  | succ r ih =>
    intro k e m hkr he hS
    obtain ⟨e1, hb, h1, h8, h74, h73⟩ := abBody_round G top e m k (by omega) he
      (hS k (Nat.le_refl _) (by omega))
    obtain ⟨e', hl, h8'⟩ := ih (k + 1) e1 _ (by omega) h1
      (fun j h1 h2 => by rw [h8]; exact hS j (by omega) h2)
    refine ⟨e', ?_, h8'.trans h8⟩
    have hb' := execG_add (r + 1) _ _ _ _ _ _ hb
    rw [show 83 + (r + 1) = 84 + r from by omega] at hb'
    rw [show 84 + (r + 1) = (84 + r) + 1 from by omega, execG_loop_done hb', hl, h8, h74, h73]
    rfl

/-- The stack array `line` (local 137 on), aligned to 128 bytes. -/
def abL (top : Nat) : Word := (frameAddr top 137 + 124#32) &&& 4294967168#32

omit [Vspa.Backend.Outs] in
theorem abPre_ok (G : Nat → Bool) (top : Nat) (e : Nat → Word) (m : Nat → Half) :
    ∃ e1, execG G abProg 13 top abPre e m = some (.done, e1, m) ∧ e1 8 = abL top ∧
      e1 143 = abL top ∧ e1 142 = 0#32 ∧ e1 138 = 0#32 ∧ e1 74 = e 0 ∧ e1 73 = e 1 := by
  have h : execG G abProg 13 top abPre e m = execG G abProg 13 top abPre e m := rfl
  conv at h => rhs; simp [execG, abPre, Rvalue.evalG, Rvalue.eval, Operand.val, setL, apply,
    canApplyB]
  exact ⟨_, h, by simp [setL, abL], by simp [setL, abL], by simp [setL], by simp [setL],
    by simp [setL], by simp [setL]⟩

omit [Vspa.Backend.Outs] in
theorem abMid_ok (G : Nat → Bool) (top : Nat) (e : Nat → Word) (m : Nat → Half) :
    ∃ e1, execG G abProg 8 top abMid e m = some (.done, e1, m) ∧ e1 145 = 0#32 ∧
      ∀ j, j ≠ 10 → j ≠ 146 → j ≠ 13 → j ≠ 145 → e1 j = e j := by
  have h : execG G abProg 8 top abMid e m = execG G abProg 8 top abMid e m := rfl
  conv at h => rhs; simp [execG, abMid, Rvalue.evalG, Rvalue.eval, Operand.val, setL]
  exact ⟨_, h, by simp [setL], fun j h1 h2 h3 h4 => by simp [setL, h1, h2, h3, h4]⟩

omit [Vspa.Backend.Outs] in
/-- A call of a program function, its callee's run given. -/
theorem execG_call {G : Nat → Bool} {P : Program} {f top l : Nat} {name : String}
    {args : List Operand} {rest : List Stmt} {e e2 : Nat → Word} {m m2 : Nat → Half} {fn : Fn}
    {v : Word} (hf : P.find? (·.name == name) = some fn) (ha : Stmt.takesAddrL fn.body = false)
    (hc : execG G P f (calleeTop top fn.locals (args.length - 6)) fn.body
      (fun i => if h : i < args.length then args[i].val e else 0#32) m = some (.ret v, e2, m2)) :
    execG G P (f + 1) top (.call l (.fn name) args :: rest) e m =
      execG G P f top rest (setL e l v) m2 := by
  simp only [execG, hf, execG_plain ha, hc]

def abPost7 : List Stmt := [
  .assign 147 (.use (.loc 14)),
  .assign 59 (.use (.loc 8)),
  .assign 164 (.use (.loc 59)),
  .assign 65 (.use (.loc 164)),
  .assign 61 (.use (.loc 65)),
  .assign 163 (.use (.loc 61)),
  .assign 63 (.use (.loc 163))]

omit [Vspa.Backend.Outs] in
theorem abPost_ok (G : Nat → Bool) (top : Nat) (e : Nat → Word) (m : Nat → Half)
    (hG : ∀ j, j < 32 → wordOk G (elemH (e 8) j) = true) (hp : (e 8).toNat + 128 < 2 ^ 32) :
    ∃ e', Runs G abProg top abPost e m
      (.done, e', m) ∧ e' 2 = sumLo2Spec (fun i => readWord m ((e 8).toNat / 2 + 2 * i)) := by
  have hsplit : abPost = abPost7 ++
      (.call 64 (.fn "sum_lo2_indexed") [(.loc 63)] :: [.assign 2 (.use (.loc 64))]) := rfl
  have h7 : execG G abProg 8 top abPost7 e m = execG G abProg 8 top abPost7 e m := rfl
  conv at h7 => rhs; simp [execG, abPost7, Rvalue.evalG, Rvalue.eval, Operand.val, setL]
  obtain ⟨e1, h7, h63⟩ : ∃ e1 : Nat → Word,
      execG G abProg 8 top abPost7 e m = some (.done, e1, m) ∧ e1 63 = e 8 :=
    ⟨_, h7, by simp [setL]⟩
  let e0 : Nat → Word := fun i => if h : i < [Operand.loc 63].length then [Operand.loc 63][i].val e1
    else 0#32
  have h0 : e0 0 = e 8 := by simp [e0, Operand.val, h63]
  obtain ⟨e2, hc⟩ := sumLo2_exec G abProg (calleeTop top sumLo2Fn.locals (1 - 6)) e0 m
    (fun j hj => by rw [h0]; exact hG j hj) (by rw [h0]; exact hp)
  rw [h0] at hc
  refine ⟨setL (setL e1 64 (sumLo2Spec (fun i => readWord m ((e 8).toNat / 2 + 2 * i)))) 2
    (sumLo2Spec (fun i => readWord m ((e 8).toNat / 2 + 2 * i))), ?_, by simp [setL]⟩
  rw [hsplit]
  refine Runs.append (Runs.of h7) (Runs.call abProg_sum rfl (Runs.of hc) (Runs.of (f := 2) ?_))
  simp [execG, Rvalue.evalG, Rvalue.eval, Operand.val]
  simp [setL]

omit [Vspa.Backend.Outs] in
theorem foldl_congr_mem {w w' : Nat → Word} :
    ∀ (l : List Nat) (acc : Word), (∀ i ∈ l, w i = w' i) →
      l.foldl (fun acc i => acc + (w i &&& 0x7FFF#32)) acc =
        l.foldl (fun acc i => acc + (w' i &&& 0x7FFF#32)) acc := by
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons x xs ih =>
    intro acc h
    simp only [List.foldl]
    rw [h x (List.mem_cons_self ..)]
    exact ih _ (fun i hi => h i (List.mem_cons_of_mem _ hi))

omit [Vspa.Backend.Outs] in
/-- `sum_lo2` reads only words `0 .. 31`. -/
theorem sumLo2Spec_congr (w w' : Nat → Word) (h : ∀ i, i < 32 → w i = w' i) :
    sumLo2Spec w = sumLo2Spec w' := by
  simp only [sumLo2Spec]
  rw [foldl_congr_mem (List.range 32) 0 (fun i hi => h i (List.mem_range.mp hi))]

omit [Vspa.Backend.Outs] in
theorem abL_mod4 (top : Nat) : (abL top).toNat % 4 = 0 := by
  simp only [abL, BitVec.toNat_and]
  rw [show (4 : Nat) = 2 ^ 2 from rfl, Nat.and_mod_two_pow]
  simp

omit [Vspa.Backend.Outs] in
/-- The value line read back. -/
theorem abLine (L : Word) (hL : L.toNat % 4 = 0) (hw : L.toNat + 128 < 2 ^ 32) (a b : Word)
    (m : Nat → Half) (i : Nat) (hi : i < 32) :
    readWord (storeLoop (elemH L) (fun j _ => a ^^^ b * BitVec.ofNat 32 j) m 0 32)
      (L.toNat / 2 + 2 * i) = a ^^^ b * BitVec.ofNat 32 i := by
  rw [storeLoop_elemH L _ 32 0 m (by omega)]
  exact storeLoop_word (L.toNat / 2) (by omega) _ 32 0 m i (Nat.zero_le _) (by omega)

omit [Vspa.Backend.Outs] in
/-- **`sum_lo2_ab` in MIR.** With `line` inside the guard and not wrapping, the function returns
`sum_lo2` of the line `a ^ b·i`. -/
theorem sumLo2Ab_exec (G : Nat → Bool) (top : Nat) (e : Nat → Word) (m : Nat → Half)
    (hG : ∀ j, j < 32 → wordOk G (elemH (abL top) j) = true)
    (hw : (abL top).toNat + 128 < 2 ^ 32) :
    ∃ e' m', Runs G abProg top sumLo2AbFn.body e m
      (.ret (sumLo2Spec (fun i => e 0 ^^^ e 1 * BitVec.ofNat 32 i)), e', m') := by
  obtain ⟨e1, hpre, h8, h143, h142, h138, h74, h73⟩ := abPre_ok G top e m
  obtain ⟨e2, hf, hfr⟩ := fill_loop (G := G) (P := abProg) (top := top) (i := 138) (c := 139)
    (t := 140) (a := 141) (base := 143) (v := 142) (N := 32#32) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) 32 0 e1 m rfl (by rw [h138])
    (fun j _ hj => by rw [h143]; exact hG j hj)
  have q8 : e2 8 = abL top := by rw [hfr 8 (by decide) (by decide) (by decide) (by decide), h8]
  have q74 : e2 74 = e 0 := by
    rw [hfr 74 (by decide) (by decide) (by decide) (by decide), h74]
  have q73 : e2 73 = e 1 := by
    rw [hfr 73 (by decide) (by decide) (by decide) (by decide), h73]
  obtain ⟨e4, hmid, h145, hmr⟩ := abMid_ok G top e2
    (storeLoop (elemH (e1 143)) (fun _ _ => e1 142) m 0 32)
  have s8 : e4 8 = abL top := by
    rw [hmr 8 (by decide) (by decide) (by decide) (by decide), q8]
  have s74 : e4 74 = e 0 := by
    rw [hmr 74 (by decide) (by decide) (by decide) (by decide), q74]
  have s73 : e4 73 = e 1 := by
    rw [hmr 73 (by decide) (by decide) (by decide) (by decide), q73]
  obtain ⟨e5, hv, t8⟩ := abLoop_ok G top 32 0 e4
    (storeLoop (elemH (e1 143)) (fun _ _ => e1 142) m 0 32) rfl (by rw [h145])
    (fun j _ hj => by rw [s8]; exact hG j hj)
  rw [s8, s74, s73] at hv
  rw [s8] at t8
  obtain ⟨e6, hpost, h2⟩ := abPost_ok G top e5 _ (fun j hj => by rw [t8]; exact hG j hj)
    (by rw [t8]; exact hw)
  rw [t8] at h2
  have hline : ∀ m3 : Nat → Half, sumLo2Spec (fun i => readWord (storeLoop (elemH (abL top))
      (fun j _ => e 0 ^^^ e 1 * BitVec.ofNat 32 j) m3 0 32) ((abL top).toNat / 2 + 2 * i)) =
      sumLo2Spec (fun i => e 0 ^^^ e 1 * BitVec.ofNat 32 i) := fun m3 =>
    sumLo2Spec_congr _ _ (fun i hi => abLine _ (abL_mod4 top) hw _ _ m3 i hi)
  have hbig := Runs.append (Runs.of hpre) (Runs.block0 (Runs.of hf)
      (Runs.append (Runs.of hmid) (Runs.block0 (Runs.of hv) hpost)))
  have hbig' : Runs G abProg top
      (abPre ++ [.block [.loop (fillBody 138 139 140 141 143 142 32#32)]]
        ++ abMid ++ [.block [.loop abBody]] ++ abPost) e m (.done, e6, storeLoop (elemH (abL top))
          (fun j _ => e 0 ^^^ e 1 * BitVec.ofNat 32 j)
          (storeLoop (elemH (e1 143)) (fun _ _ => e1 142) m 0 32) 0 32) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact hbig
  have := Runs.blockDone (rest := [.ret (.loc 2)]) hbig' Runs.ret
  simp only [Operand.val, h2, hline] at this
  exact ⟨e6, _, this⟩

end Vspa.Backend.Mir
