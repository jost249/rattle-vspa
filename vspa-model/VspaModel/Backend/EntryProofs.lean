/-
SPDX-License-Identifier: Apache-2.0
-/
import VspaModel.Backend.ControlProofs
import VspaModel.Backend.Driver
import VspaModel.Backend.TranslationStmts
import VspaModel.Backend.PanicRun

/-!
# The C entry stub's stack check (docs/BACKEND.md)

`cEntryPanic` saves `g8` above the caller's `sp`, rounds `sp` up to a line (`alignSp`), then
checks the program's static stack need: `g6 := sp + need; cmp g6, lim; jmp.hi ovf`.
`entry_check`: after these fourteen ops the stub either goes on with `Room lim sp need` (the
premise the translation's proofs take) or is at `ovf`, the panic, for any `need` and any `lim`
that is a DMEM address. The one premise on the numbers is that `sp + need` (plus the push and
the rounding) stays below `2³²`, as `sp` is a DMEM address and `need` a stack's size. An earlier
stub compared `sp` with `lim − need`, which wraps when `need` exceeds `lim`; the check then never
fired. That premise-free form would make this theorem false.

`entry_ok` (soft linkage) chains the rest: the stack arguments (`entryStackArgs`: Rattle
parameters from the 7th on stored above `sp`, C's own stack integers read from `g8`), the
register moves (`entryRegs`: C argument `i` into
`g_i`, pointers doubled into byte addresses, downwards so that no source is overwritten), the
call of the Rattle function with `fn_soft_ok` (the statement proofs' function theorem, whose
premises `Room lim sp 0` and the need come from the check), and the exit (`sp` back from `g8`,
`g8` reloaded from its push, `rts`). Its three outcomes: the check fails (the run is at the
stub's `ovf`), a checked callee's check fails (`OvfRun`), or the stub returns to C with the
function's result in `g0`, `sp` and `g8`–`g11` as C left them, memory below `sp` outside the
guarded heap untouched.
-/

variable [Vspa.Backend.Outs]

namespace Vspa.Backend

open Mir (cEntryPanic g8 alignSp alignUp_mod Room cArgIntoE entryStackArgs)

/-- The stub's `sp` after `alignSp`: the caller's `sp`, plus the push of `g8`, rounded up to a
line. -/
def entrySp (sp : Word) : Word := ((sp + 2#32 + 63#32) >>> 6) <<< 6

/-- The stub's straight-line head: the push, the rounding and the comparison. -/
def entryHead (lim : Word) (need : Nat) : List Op :=
  [Op.addSp 2, .stSp 2 g8, .fromSp g8] ++ alignSp ++
    [Op.alui .add 6 6 (BitVec.ofNat 32 need), .cmpLim 6 limitSym lim 0, .nop]

omit [Vspa.Backend.Outs] in
theorem cEntryPanic_head (l : Link) (at_ target : Nat) (ks : List CArg) (lim : Word)
    (need ovf : Nat) : ∃ rest, cEntryPanic l at_ target ks lim need ovf =
      entryHead lim need ++ [.jmpc .hi ovf, .nop, .nop] ++ rest := by
  refine ⟨(cEntryPanic l at_ target ks lim need ovf).drop 14, ?_⟩
  have h : (cEntryPanic l at_ target ks lim need ovf).take 14 =
      entryHead lim need ++ [.jmpc .hi ovf, .nop, .nop] := by
    simp [cEntryPanic, entryHead, alignSp]
  rw [← h, List.take_append_drop]

omit [Vspa.Backend.Outs] in
/-- `entrySp` without wrapping: between `sp + 2` and `sp + 65`, a multiple of 64. -/
theorem entrySp_toNat (sp : Word) (h : sp.toNat + 65 < 2 ^ 32) :
    (entrySp sp).toNat = (sp.toNat + 65) / 64 * 64 := by
  unfold entrySp
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h1 : (sp.toNat + 2 % 2 ^ 32) % 2 ^ 32 = sp.toNat + 2 := by
    rw [Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 32)]; exact Nat.mod_eq_of_lt (by omega)
  rw [h1]
  have h2 : (sp.toNat + 2 + 63 % 2 ^ 32) % 2 ^ 32 = sp.toNat + 65 := by
    rw [Nat.mod_eq_of_lt (by decide : 63 < 2 ^ 32)]; exact Nat.mod_eq_of_lt (by omega)
  rw [h2]
  have : (sp.toNat + 65) / 2 ^ 6 * 2 ^ 6 ≤ sp.toNat + 65 := Nat.div_mul_le_self _ _
  exact Nat.mod_eq_of_lt (by omega)

omit [Vspa.Backend.Outs] in
theorem upd_eq {n : Nat} (f : Fin n → Word) (i : Fin n) (v : Word) : upd f i v i = v := by
  simp [upd]

omit [Vspa.Backend.Outs] in
theorem upd_upd {n : Nat} (f : Fin n → Word) (i : Fin n) (v w : Word) :
    upd (upd f i v) i w = upd f i w := by
  funext j; simp only [upd]; split <;> rfl

omit [Vspa.Backend.Outs] in
theorem upd_ne {n : Nat} (f : Fin n → Word) (i j : Fin n) (v : Word) (h : j ≠ i) :
    upd f i v j = f j := by
  simp [upd, h]

/-- The state after the stub's head (`entryHead`). -/
def entryState (lim : Word) (need : Nat) (s : St) : St :=
  { s with g := upd (upd s.g g8 (s.sp + 2#32)) 6 (entrySp s.sp + BitVec.ofNat 32 need),
           mem := writeWord s.mem ((s.sp + 2#32).toNat - 2) (s.g g8),
           sp := entrySp s.sp,
           flags := (entrySp s.sp + BitVec.ofNat 32 need, lim - BitVec.ofNat 32 0) }

omit [Vspa.Backend.Outs] in
theorem entryHead_run (lim : Word) (need : Nat) (s : St) (hq : s.Quiet) (hsp : s.sp.toNat + 65 < 2 ^ 19) :
    runOps (entryHead lim need) s = entryState lim need s := by
  have hc1 : cutSp (s.sp + 2#32) = s.sp + 2#32 := cutSp_of (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hc2 : cutSp (((s.sp + 2#32 + 63#32) >>> 6) <<< 6) = ((s.sp + 2#32 + 63#32) >>> 6) <<< 6 := cutSp_of (by
    have := entrySp_toNat s.sp (by omega); unfold entrySp at this; omega)
  obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap⟩ := s
  obtain ⟨hp, hf⟩ := hq
  simp only at hp hf; subst hp hf
  simp only [entryHead, alignSp, List.cons_append, List.nil_append, runOps, step, exec, age,
    St.write, Alu.latency, Alu.eval, upd_eq, upd_upd, List.filter_nil, List.map_nil,
    List.foldl_nil, entryState, entrySp, if_true, Nat.le_refl] at hc1 hc2 ⊢
  simp [hc1, hc2]

omit [Vspa.Backend.Outs] in
/-- **The entry check.** From a quiet state at the stub, its first fourteen ops leave `sp` at
`entrySp` (a line address at least two above the caller's `sp`), and go on to the argument
moves exactly when `Room lim sp need` holds, else to `ovf`. -/
theorem entry_check (prog : Array Op) (l : Link) (at_ target : Nat) (ks : List CArg) (lim : Word)
    (need ovf : Nat) (hP : Placed prog at_ (cEntryPanic l at_ target ks lim need ovf))
    (s : St) (hpc : s.pc = at_) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hsp : s.sp.toNat + 65 < 2 ^ 19) (hnd : need ≤ 2 ^ 30) (hl : lim.toNat < 2 ^ 19) :
    ∃ t : St, (∀ k, run prog (14 + k) s = run prog k t) ∧
      t.sp = entrySp s.sp ∧ t.sp.toNat % 64 = 0 ∧ s.sp.toNat + 2 ≤ t.sp.toNat ∧
      t.g g8 = s.sp + 2#32 ∧ t.mem = writeWord s.mem ((s.sp + 2#32).toNat - 2) (s.g g8) ∧
      t.rs = s.rs ∧ t.Quiet ∧ t.jump = none ∧ t.trap = false ∧
      (∀ j : G, j ≠ g8 → j ≠ 6 → t.g j = s.g j) ∧ t.a = s.a ∧
      (Room lim t.sp need → t.pc = at_ + 14) ∧ (¬ Room lim t.sp need → t.pc = ovf) := by
  obtain ⟨rest, hsplit⟩ := cEntryPanic_head l at_ target ks lim need ovf
  rw [hsplit] at hP
  have hP2 := hP.left
  have hP1 := hP2.left
  have hstr : ∀ op ∈ entryHead lim need, op.straight := by
    simp [entryHead, alignSp, Op.straight]
  have hlen : (entryHead lim need).length = 11 := by simp [entryHead, alignSp]
  have hpre := run_seg prog (entryHead lim need) at_ hP1 hstr s hpc hj ht
  rw [entryHead_run lim need s hq hsp, hlen] at hpre
  let X := entryState lim need s
  have hXq : X.Quiet := hq
  have hPr := hP2.right
  have hJ0 : prog[at_ + 11]? = some (.jmpc .hi ovf) := by
    have := hPr 0 (by simp); rw [hlen] at this; simpa using this
  have hJ1 : prog[at_ + 11 + 1]? = some .nop := by
    have := hPr 1 (by simp); rw [hlen] at this; simpa [Nat.add_assoc] using this
  have hJ2 : prog[at_ + 11 + 2]? = some .nop := by
    have := hPr 2 (by simp); rw [hlen] at this; simpa [Nat.add_assoc] using this
  have hjc := fun k => run_jmpc prog { X with pc := at_ + 11 } (at_ + 11) .hi ovf k
    rfl hJ0 hJ1 hJ2 hXq hj ht
  -- the numbers: no wrap anywhere
  have he : (entrySp s.sp).toNat = (s.sp.toNat + 65) / 64 * 64 := entrySp_toNat s.sp (by omega)
  have he1 : s.sp.toNat + 2 ≤ (entrySp s.sp).toNat := by
    rw [he]; have := Nat.lt_div_mul_add (a := s.sp.toNat + 65) (b := 64) (by decide); omega
  have he2 : (entrySp s.sp).toNat ≤ s.sp.toNat + 65 := by rw [he]; exact Nat.div_mul_le_self _ _
  have hg6 : (entrySp s.sp + BitVec.ofNat 32 need).toNat = (entrySp s.sp).toNat + need := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := need) (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  have hhi : Cond.holds .hi (entrySp s.sp + BitVec.ofNat 32 need) (lim - BitVec.ofNat 32 0) =
      decide (lim.toNat < (entrySp s.sp).toNat + need) := by
    rw [show lim - BitVec.ofNat 32 0 = lim by simp]
    simp [Cond.holds, BitVec.ult, hg6]
  refine ⟨{ X with pc := if Cond.on .hi X.flags.1 X.flags.2 then ovf else at_ + 11 + 3 },
    fun k => ?_, rfl, ?_, he1, ?_, rfl, rfl, hq, hj, ht, fun j h8 h6 => ?_, rfl, fun hr => ?_,
    fun hr => ?_⟩
  · rw [show 14 + k = 11 + (k + 3) by omega, hpre, hjc k]
  · show (entrySp s.sp).toNat % 64 = 0
    exact alignUp_mod (s.sp + 2#32)
  · show upd (upd s.g g8 (s.sp + 2#32)) 6 (entrySp s.sp + BitVec.ofNat 32 need) g8 = _
    rw [upd_ne _ _ _ _ (by decide), upd_eq]
  · show upd (upd s.g g8 (s.sp + 2#32)) 6 (entrySp s.sp + BitVec.ofNat 32 need) j = _
    rw [upd_ne _ _ _ _ h6, upd_ne _ _ _ _ h8]
  · have : ¬ (lim.toNat < (entrySp s.sp).toNat + need) := by
      have h := hr.1; simp only [X, entryState] at h; omega
    show (if Cond.holds .hi (entrySp s.sp + BitVec.ofNat 32 need) (lim - BitVec.ofNat 32 0)
      then ovf else at_ + 11 + 3) = at_ + 14
    rw [hhi]; simp [this]
  · have : lim.toNat < (entrySp s.sp).toNat + need := by
      apply Nat.lt_of_not_le; intro hc; exact hr ⟨hc, hl⟩
    show (if Cond.holds .hi (entrySp s.sp + BitVec.ofNat 32 need) (lim - BitVec.ofNat 32 0)
      then ovf else at_ + 11 + 3) = ovf
    rw [hhi]; simp [this]

/-! ## The rest of the stub: argument moves, the call, the return -/

/-- The Rattle value of C argument `i` of `ks`, from the C registers `g` and `a`: an integer as
it is, a pointer (a half-word address) doubled into a byte address. -/
def cArgVal (ks : List CArg) (g : G → Word) (a : A → Word) (i : Nat) : Word :=
  match cSlot ks i with
  | (true, k) => g (wr k)
  | (false, k) => Alu.eval .sl (a ⟨k % 20, Nat.mod_lt _ (by decide)⟩) 1#32

/-- The stub's argument moves (`regs` in `cEntryPanic`). -/
def entryRegs (ks : List CArg) : List Op :=
  ((List.range (min ks.length 6)).reverse).flatMap fun i => cArgInto ks i (wr i)

/-- The stub's straight-line exit: `sp` back from `g8`, `g8` reloaded from its push, the pop. -/
def entryBackA : List Op :=
  [Op.toSp g8, .nop, .ldSp g8 2, .nop, .nop, .nop, .subSp 2]

/-- The stub's exit, used twice (after the call and as the panic exit). -/
def entryBack : List Op := entryBackA ++ [.rts, .nop, .nop]

/-- The memory after the stub's push of `g8`. -/
def stubMem (s : St) : Nat → Half := writeWord s.mem ((s.sp + 2#32).toNat - 2) (s.g g8)

/-- The stub between its check and its call: the stack arguments, the register arguments, the
move of `sp` over the stack arguments. -/
def entryPre (ks : List CArg) : List Op :=
  entryStackArgs ks ++ entryRegs ks ++ pushSp (2 * (ks.length - 6))

omit [Vspa.Backend.Outs] in
theorem cEntryPanic_eq (at_ target : Nat) (ks : List CArg) (lim : Word) (need ovf : Nat) :
    cEntryPanic .soft at_ target ks lim need ovf =
      entryHead lim need ++ [.jmpc .hi ovf, .nop, .nop] ++ entryPre ks ++
        callOps .soft (at_ + 14 + (entryPre ks).length) target ++ entryBack ++ entryBack := by
  simp only [cEntryPanic, entryHead, alignSp, entryPre, entryRegs, entryBack, entryBackA,
    List.append_assoc, List.cons_append, List.nil_append, List.length_cons, List.length_append]
  rw [show ∀ x : Nat, at_ + (x + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) =
    at_ + 14 + x from fun x => by omega]

omit [Vspa.Backend.Outs] in
theorem cSlot_le (ks : List CArg) (i : Nat) : (cSlot ks i).2 ≤ i := by
  unfold cSlot
  split <;> exact Nat.le_trans (List.length_filter_le _ _) (List.length_take_le _ _)

omit [Vspa.Backend.Outs] in
theorem upd_self {n : Nat} (f : Fin n → Word) (i : Fin n) : upd f i (f i) = f := by
  funext j; unfold upd; split <;> simp_all

omit [Vspa.Backend.Outs] in
/-- One argument move, from a quiet state. -/
theorem cArgInto_run (ks : List CArg) (i : Nat) (hi : i < 6) (t : St) (hq : t.Quiet) :
    runOps (cArgInto ks i (wr i)) t = { t with g := upd t.g (wr i) (cArgVal ks t.g t.a i) } := by
  have hk := cSlot_le ks i
  obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap⟩ := t
  obtain ⟨hp, hf⟩ := hq
  simp only at hp hf; subst hp hf
  unfold cArgInto cArgVal
  rcases h : cSlot ks i with ⟨b, k⟩
  rw [h] at hk
  simp only at hk
  cases b with
  | true =>
    simp only [if_pos (show k < 6 by omega)]
    split
    · next he => simp only [runOps]; rw [he, upd_self]
    · simp [runOps, step, exec, age, St.write]
  | false => simp [runOps, step, exec, age, St.write, Alu.latency, upd_eq, upd_upd]

/-- The registers after the moves of the arguments `is`, in that order. -/
def regsG (ks : List CArg) (a : A → Word) : List Nat → (G → Word) → (G → Word)
  | [], g => g
  | i :: is, g => regsG ks a is (upd g (wr i) (cArgVal ks g a i))

omit [Vspa.Backend.Outs] in
theorem regs_run (ks : List CArg) (is : List Nat) (his : ∀ i ∈ is, i < 6) (t : St) (hq : t.Quiet) :
    runOps (is.flatMap fun i => cArgInto ks i (wr i)) t = { t with g := regsG ks t.a is t.g } := by
  induction is generalizing t with
  | nil => simp [runOps, regsG]
  | cons i is ih =>
    rw [List.flatMap_cons, runOps_append, cArgInto_run ks i (his i List.mem_cons_self) t hq]
    exact ih (fun j hj => his j (List.mem_cons_of_mem _ hj)) _ ⟨hq.1, hq.2⟩

omit [Vspa.Backend.Outs] in
theorem cArgVal_upd (ks : List CArg) (g : G → Word) (a : A → Word) (n : Nat) (v : Word) (i : Nat)
    (hi : i < n) (hn : n < 12) : cArgVal ks (upd g (wr n) v) a i = cArgVal ks g a i := by
  have hk := cSlot_le ks i
  unfold cArgVal
  rcases h : cSlot ks i with ⟨b, k⟩
  rw [h] at hk
  simp only at hk
  cases b with
  | true =>
    apply upd_ne
    intro he
    have := congrArg Fin.val he
    rw [wr_val k (by omega), wr_val n hn] at this
    omega
  | false => rfl

omit [Vspa.Backend.Outs] in
theorem cArgVal_congr (ks : List CArg) (g g' : G → Word) (a : A → Word) (i : Nat) (hi : i < 6)
    (h : ∀ k, k < 6 → g (wr k) = g' (wr k)) : cArgVal ks g a i = cArgVal ks g' a i := by
  have hk := cSlot_le ks i
  unfold cArgVal
  rcases hc : cSlot ks i with ⟨b, k⟩
  rw [hc] at hk
  simp only at hk
  cases b with
  | true => exact h k (by omega)
  | false => rfl

omit [Vspa.Backend.Outs] in
/-- The same if only the arguments of `q` are moved. -/
theorem regsG_some (ks : List CArg) (a : A → Word) (q : Nat → Bool) : ∀ n : Nat, n ≤ 6 → ∀ (g : G → Word) (j : G),
    regsG ks a ((List.range n).reverse.filter q) g j = if j.val < n ∧ q j.val = true then cArgVal ks g a j.val else g j := by
  intro n
  induction n with
  | zero => intro _ g j; simp [regsG]
  | succ n ih =>
    intro hn g j
    have hwn : (wr n).val = n := wr_val n (by omega)
    rw [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.filter_append]
    cases hq : q n with
    | false =>
      rw [List.filter_cons_of_neg (by rw [hq]; exact Bool.false_ne_true), List.filter_nil, List.nil_append, ih (by omega)]
      by_cases hj : j.val < n
      · simp only [hj, show j.val < n + 1 by omega]
      · by_cases h : j.val = n
        · rw [if_neg (by omega), if_neg (by rw [h, hq]; simp)]
        · rw [if_neg (by omega), if_neg (by omega)]
    | true =>
      rw [List.filter_cons_of_pos hq, List.filter_nil, List.cons_append, List.nil_append, regsG, ih (by omega)]
      by_cases hj : j.val < n
      · simp only [hj, show j.val < n + 1 by omega, true_and]
        split
        · exact cArgVal_upd ks g a n _ j.val hj (by omega)
        · exact upd_ne _ _ _ _ (fun h => by rw [h, hwn] at hj; omega)
      · by_cases h : j.val = n
        · have hjw : j = wr n := Fin.ext (by rw [h, hwn])
          rw [if_neg (by omega), if_pos ⟨by omega, by rw [h, hq]⟩, h, hjw, upd_eq]
        · rw [if_neg (by omega), if_neg (by omega)]
          exact upd_ne _ _ _ _ (fun he => h (by rw [he, hwn]))

omit [Vspa.Backend.Outs] in
/-- The moves of the arguments `n − 1, …, 0` (downwards: no source is overwritten before it is
read) leave argument `i` in `g_i`, every other register as it was. -/
theorem regsG_spec (ks : List CArg) (a : A → Word) : ∀ n : Nat, n ≤ 6 → ∀ (g : G → Word) (j : G),
    regsG ks a ((List.range n).reverse) g j = if j.val < n then cArgVal ks g a j.val else g j := by
  intro n
  induction n with
  | zero => intro _ g j; simp [regsG]
  | succ n ih =>
    intro hn g j
    simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, regsG]
    rw [ih (by omega)]
    have hwn : (wr n).val = n := wr_val n (by omega)
    by_cases hj : j.val < n
    · rw [if_pos hj, if_pos (by omega)]
      exact cArgVal_upd ks g a n _ j.val hj (by omega)
    · rw [if_neg hj]
      by_cases he : j = wr n
      · subst he; rw [if_pos (by omega), upd_eq, hwn]
      · have hne : j.val ≠ n := fun h' => he (Fin.ext (by rw [h', hwn]))
        rw [upd_ne _ _ _ _ he, if_neg (by omega)]

omit [Vspa.Backend.Outs] in
theorem entryBackA_run (t : St) (hq : t.Quiet) (h1 : (t.g g8).toNat < 2 ^ 19)
    (h2 : (t.g g8 - BitVec.ofNat 32 2).toNat < 2 ^ 19) :
    runOps entryBackA t = { t with
      sp := t.g g8 - BitVec.ofNat 32 2
      g := upd t.g g8 (readWord t.mem ((t.g g8).toNat - 2)) } := by
  obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap⟩ := t
  obtain ⟨hp, hf⟩ := hq
  simp only at hp hf h1 h2; subst hp hf
  simp [entryBackA, runOps, step, exec, age, St.write, cutSp_of h1, cutSp_of h2]

omit [Vspa.Backend.Outs] in
theorem placed_at {prog : Array Op} {a b : Nat} {ops : List Op} (h : Placed prog a ops) (e : a = b) :
    Placed prog b ops := e ▸ h

omit [Vspa.Backend.Outs] in
theorem writeWord_below (m : Nat → Half) (x h : Nat) (v : Word) (hh : h < x - x % 2) :
    writeWord m x v h = m h := by
  simp only [writeWord, updMem]
  rw [if_neg (by omega), if_neg (by omega)]

omit [Vspa.Backend.Outs] in
theorem sp_add2 (sp : Word) (h : sp.toNat + 2 < 2 ^ 32) : (sp + 2#32).toNat = sp.toNat + 2 := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by simpa using h)

/-! ## Stack arguments (the 7th C argument on) -/

/-- The Rattle value of C argument `i` of `ks` at the stub's entry `s`: an integer from `g_k`,
from the 7th integer on from the caller's `[sp − 2(k−5)]`; a pointer from `a_k`, doubled. -/
def cArgValS (ks : List CArg) (s : St) (i : Nat) : Word :=
  match cSlot ks i with
  | (true, k) => if k < 6 then s.g (wr k) else readWord s.mem (s.sp.toNat - 2 * (k - 5))
  | (false, k) => Alu.eval .sl (s.a ⟨k % 20, Nat.mod_lt _ (by decide)⟩) 1#32

omit [Vspa.Backend.Outs] in
theorem cArgValS_lt6 (ks : List CArg) (s : St) (i : Nat) (hi : i < 6) :
    cArgValS ks s i = cArgVal ks s.g s.a i := by
  have hk := cSlot_le ks i
  unfold cArgValS cArgVal
  rcases h : cSlot ks i with ⟨b, k⟩
  rw [h] at hk
  simp only at hk
  cases b with
  | true => simp only [if_pos (show k < 6 by omega)]
  | false => rfl

/-- The stores of the stack arguments `js` (of `n`), from the line `base` up. -/
def argWrites (ks : List CArg) (s : St) (base n : Nat) (js : List Nat) (m : Nat → Half) :
    Nat → Half :=
  js.foldl (fun m j => writeWord m (base + (2 * n - 2 * (j + 1))) (cArgValS ks s (6 + j))) m

/-- The memory the Rattle function is entered with: the push of `g8`, then the stack
arguments above the stub's `sp`. -/
def entryArgMem (ks : List CArg) (s : St) : Nat → Half :=
  argWrites ks s (entrySp s.sp).toNat (ks.length - 6) (List.range (ks.length - 6)) (stubMem s)

omit [Vspa.Backend.Outs] in
theorem argWrites_other (ks : List CArg) (s : St) (base n : Nat) (hb : base % 2 = 0) :
    ∀ (js : List Nat) (m : Nat → Half) (h : Nat), (∀ j ∈ js, j < n) →
      (h < base ∨ base + 2 * n ≤ h) → argWrites ks s base n js m h = m h := by
  intro js
  induction js with
  | nil => intro m h _ _; rfl
  | cons j js ih =>
    intro m h hjs hh
    have hj := hjs j List.mem_cons_self
    show argWrites ks s base n js _ h = _
    rw [ih _ h (fun j' hj' => hjs j' (List.mem_cons_of_mem _ hj')) hh]
    exact Mir.writeWord_other _ _ _ _ (by omega)

omit [Vspa.Backend.Outs] in
theorem readWord_eqOn (m m' : Nat → Half) (h : Nat) (h0 : m (h - h % 2) = m' (h - h % 2))
    (h1 : m (h - h % 2 + 1) = m' (h - h % 2 + 1)) : readWord m h = readWord m' h := by
  simp only [readWord]; rw [h0, h1]

omit [Vspa.Backend.Outs] in
theorem g6_ne_wr (k : Nat) (hk : k < 6) : wr k ≠ (6 : G) := by
  intro he; have := congrArg Fin.val he; rw [wr_val k (by omega)] at this; change k = 6 at this; omega

omit [Vspa.Backend.Outs] in
theorem wr_ne_g8 (k : Nat) (hk : k < 6) : wr k ≠ g8 := by
  intro he; have := congrArg Fin.val he; rw [wr_val k (by omega)] at this; change k = 8 at this; omega

omit [Vspa.Backend.Outs] in
/-- One stack argument: fetched into `g6`, stored at `[sp + off]`. What the state must agree
on with the stub's entry `s`: `g0`–`g5`, `a0`–`a5`, `g8` (the caller's `sp + 2`) and memory
below the caller's `sp`. -/
theorem stackArg_run (ks : List CArg) (s t : St) (i off : Nat) (hi : 6 ≤ i) (hiL : i < ks.length)
    (hptr : (cSlot ks i).1 = false → (cSlot ks i).2 < 6) (hcs : 2 * ks.length ≤ s.sp.toNat)
    (hev : s.sp.toNat % 2 = 0) (hsp : s.sp.toNat < 2 ^ 31)
    (hq : t.Quiet) (hg : ∀ k, k < 6 → t.g (wr k) = s.g (wr k)) (h8 : t.g g8 = s.sp + 2#32)
    (ha : ∀ x : A, x.val < 6 → t.a x = s.a x) (hm : ∀ h, h < s.sp.toNat → t.mem h = s.mem h) :
    ∃ g' a', (∀ j : G, j ≠ 6 → g' j = t.g j) ∧ (∀ x : A, x ≠ ta → a' x = t.a x) ∧
      runOps (cArgIntoE ks i 6 ++ [.stSpUp off 6]) t =
        { t with g := g', a := a', mem := writeWord t.mem (t.sp.toNat + off) (cArgValS ks s i) } := by
  have hk := cSlot_le ks i
  obtain ⟨tg, tA, mem, flags, flagsP, pending, pc, jump, sp, rs, trap⟩ := t
  obtain ⟨hp, hf⟩ := hq
  simp only at hp hf hg h8 ha hm ⊢; subst hp hf
  unfold cArgIntoE cArgValS
  rcases h : cSlot ks i with ⟨b, k⟩
  rw [h] at hk hptr
  simp only at hk hptr
  cases b with
  | true =>
    by_cases hk6 : k < 6
    · simp only [if_pos hk6, if_neg (g6_ne_wr k hk6)]
      refine ⟨upd tg 6 (tg (wr k)), tA, fun j hj => upd_ne _ _ _ _ hj, fun _ _ => rfl, ?_⟩
      simp [runOps, step, exec, age, St.write, upd_eq, hg k hk6]
    · simp only [if_neg hk6]
      have hk6' : 6 ≤ k := by omega
      have hadr : (s.sp + 2#32 - BitVec.ofNat 32 (2 * (k - 4))).toNat = s.sp.toNat - 2 * (k - 5) := by
        rw [BitVec.toNat_sub_of_le]
        · rw [sp_add2 s.sp (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [BitVec.le_def, sp_add2 s.sp (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hread : readWord mem (s.sp.toNat - 2 * (k - 5)) = readWord s.mem (s.sp.toNat - 2 * (k - 5)) :=
        readWord_eqOn _ _ _ (hm _ (by omega)) (hm _ (by omega))
      refine ⟨upd tg 6 (readWord mem (s.sp.toNat - 2 * (k - 5))),
        upd tA ta (tg g8 - BitVec.ofNat 32 (2 * (k - 4))), fun j hj => upd_ne _ _ _ _ hj,
        fun x hx => upd_ne _ _ _ _ hx, ?_⟩
      have hmod : (s.sp.toNat - 2 * (k - 5)) % 2147483648 = s.sp.toNat - 2 * (k - 5) := Nat.mod_eq_of_lt (by omega)
      simp [runOps, step, exec, age, St.write, St.addr, Alu.latency, Alu.eval, upd_eq, upd_upd, h8,
        hadr, hmod, hread]
  | false =>
    have hk6 := hptr rfl
    refine ⟨upd tg 6 (Alu.eval .sl (tA ⟨k % 20, Nat.mod_lt _ (by decide)⟩) 1#32), tA,
      fun j hj => upd_ne _ _ _ _ hj, fun _ _ => rfl, ?_⟩
    have hak : tA ⟨k % 20, Nat.mod_lt _ (by decide)⟩ = s.a ⟨k % 20, Nat.mod_lt _ (by decide)⟩ :=
      ha _ (by show k % 20 < 6; omega)
    simp [runOps, step, exec, age, St.write, Alu.latency, upd_eq, upd_upd, hak]

omit [Vspa.Backend.Outs] in
/-- All stack arguments `js` (of `n`), from `sp = base`. -/
theorem stackArgs_run (ks : List CArg) (s : St) (n base : Nat) (hn : n = ks.length - 6)
    (hptr : ∀ i, i < ks.length → (cSlot ks i).1 = false → (cSlot ks i).2 < 6)
    (hcs : 2 * ks.length ≤ s.sp.toNat) (hev : s.sp.toNat % 2 = 0) (hsp : s.sp.toNat < 2 ^ 31)
    (hb : base % 2 = 0) (hbs : s.sp.toNat + 2 ≤ base) :
    ∀ (js : List Nat) (t : St), (∀ j ∈ js, j < n) → t.Quiet → t.sp.toNat = base →
      (∀ k, k < 6 → t.g (wr k) = s.g (wr k)) → t.g g8 = s.sp + 2#32 →
      (∀ x : A, x.val < 6 → t.a x = s.a x) → (∀ h, h < s.sp.toNat → t.mem h = s.mem h) →
    ∃ g' a', (∀ j : G, j ≠ 6 → g' j = t.g j) ∧ (∀ x : A, x ≠ ta → a' x = t.a x) ∧
      runOps (js.flatMap fun j => cArgIntoE ks (6 + j) 6 ++ [.stSpUp (2 * n - 2 * (j + 1)) 6]) t =
        { t with g := g', a := a', mem := argWrites ks s base n js t.mem } := by
  intro js
  induction js with
  | nil => intro t _ _ _ _ _ _ _; exact ⟨t.g, t.a, fun _ _ => rfl, fun _ _ => rfl, by simp [runOps, argWrites]⟩
  | cons j js ih =>
    intro t hjs hq hsb hg h8 ha hm
    have hj := hjs j List.mem_cons_self
    obtain ⟨g1, a1, hg1, ha1, hr1⟩ := stackArg_run ks s t (6 + j) (2 * n - 2 * (j + 1)) (by omega)
      (by omega) (hptr _ (by omega)) hcs hev hsp hq hg h8 ha hm
    let t1 : St := { t with
      g := g1
      a := a1
      mem := writeWord t.mem (t.sp.toNat + (2 * n - 2 * (j + 1))) (cArgValS ks s (6 + j)) }
    have hm1 : ∀ h, h < s.sp.toNat → t1.mem h = s.mem h := by
      intro h hh
      show writeWord _ _ _ h = _
      rw [Mir.writeWord_other _ _ _ _ (by omega)]; exact hm h hh
    obtain ⟨g2, a2, hg2, ha2, hr2⟩ := ih t1 (fun j' hj' => hjs j' (List.mem_cons_of_mem _ hj'))
      ⟨hq.1, hq.2⟩ hsb
      (fun k hk => by show g1 (wr k) = _; rw [hg1 _ (g6_ne_wr k hk)]; exact hg k hk)
      (by show g1 g8 = _; rw [hg1 _ (by decide)]; exact h8)
      (fun x hx => by show a1 x = _; rw [ha1 x (by intro he; subst he; exact absurd hx (by decide))]; exact ha x hx)
      hm1
    refine ⟨g2, a2, fun j' hj' => by rw [hg2 j' hj']; exact hg1 j' hj',
      fun x hx => by rw [ha2 x hx]; exact ha1 x hx, ?_⟩
    rw [List.flatMap_cons, runOps_append, hr1]
    show runOps _ t1 = _
    rw [hr2]
    simp only [t1, hsb]
    rfl

omit [Vspa.Backend.Outs] in
theorem cArgVal_congrA (ks : List CArg) (g : G → Word) (a a' : A → Word) (i : Nat) (hi : i < 6)
    (h : ∀ x : A, x.val < 6 → a x = a' x) : cArgVal ks g a i = cArgVal ks g a' i := by
  have hk := cSlot_le ks i
  unfold cArgVal
  rcases hc : cSlot ks i with ⟨b, k⟩
  rw [hc] at hk
  simp only at hk
  cases b with
  | true => rfl
  | false => simp only; rw [h _ (by show k % 20 < 6; omega)]

end Vspa.Backend

namespace Vspa.Backend.Mir

open Vspa.Backend

omit [Vspa.Backend.Outs] in
/-- What `argWrites` stores for argument `6 + j` stays there. -/
theorem argWrites_read (ks : List CArg) (s : St) (base n : Nat) (hb : base % 2 = 0) :
    ∀ (js : List Nat) (m : Nat → Half), js.Nodup → (∀ j ∈ js, j < n) →
      (∀ j, j < n → j ∉ js → readWord (argWrites ks s base n js m) (base + (2 * n - 2 * (j + 1))) =
        readWord m (base + (2 * n - 2 * (j + 1)))) ∧
      ∀ j ∈ js, readWord (argWrites ks s base n js m) (base + (2 * n - 2 * (j + 1))) =
        cArgValS ks s (6 + j) := by
  intro js
  induction js with
  | nil => intro m _ _; exact ⟨fun _ _ _ => rfl, fun _ h => absurd h List.not_mem_nil⟩
  | cons i js ih =>
    intro m hnd hlt
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨h1, h2⟩ := ih (writeWord m (base + (2 * n - 2 * (i + 1))) (cArgValS ks s (6 + i))) hnd'.2
      (fun j hj => hlt j (List.mem_cons_of_mem _ hj))
    have hi := hlt i List.mem_cons_self
    refine ⟨fun j hj hn => ?_, fun j hj => ?_⟩
    · have hne : j ≠ i := fun h => hn (h ▸ List.mem_cons_self)
      have := h1 j hj (fun h => hn (List.mem_cons_of_mem _ h))
      refine Eq.trans this ?_
      rw [readWord_writeWord_ne _ _ _ _ (by omega)]
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact (h1 j hi hnd'.1).trans (readWord_writeWord _ _ _)
      · exact h2 j hj

/-- **The stub from its check on**: from the state `t` behind a check that found room, `g8` two above C's `sp`,
C's `g8` in the word at C's `sp`, and C's arguments still where C put them. Used by every form of the stub.
With `o.full` a panic of the function is covered: what the panic exit needs is then as at `t`. -/
theorem entry_restP {P : Program} {prog : Array Op}
    {Gd Go : Nat → Bool} {lim : Word} {o : Pan}
    {chk : String → Bool} {need : String → Nat} {kern : List (String × (St → St))}
    {F : Nat} {g : Fn} {E : St → Nat → (Nat → Word) → Prop} {fuel : Nat}
    (hhi : o.full → lim.toNat ≤ o.hi)
    (hFn : FnRunA P prog kern chk need o Gd Go lim F g E fuel)
    (hsub : ∀ h, Go h = true → Gd h = true)
    (p0 : Nat) (ks : List CArg) (hRp : Placed prog p0 (entryPre ks))
    (hCp : Placed prog (p0 + (entryPre ks).length) (callOps .soft (p0 + (entryPre ks).length) F))
    (hBp : Placed prog (p0 + (entryPre ks).length + 4) entryBack)
    (hpar : g.params ≤ ks.length)
    (hptr : ∀ i, i < ks.length → (cSlot ks i).1 = false → (cSlot ks i).2 < 6)
    (hc4 : p0 + (entryPre ks).length + 4 < 2 ^ 32)
    (s : St) (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest)
    (hev0 : s.sp.toNat % 2 = 0) (hcs : 2 * ks.length ≤ s.sp.toNat)
    (hl : lim.toNat < 2 ^ 19) (hsb : spMax ≤ s.sp.toNat)
    (t : St) (hpc : t.pc = p0) (htq : t.Quiet) (htj : t.jump = none) (htt : t.trap = false)
    (ht64 : t.sp.toNat % 64 = 0) (htge : s.sp.toNat + 2 ≤ t.sp.toNat) (htg8 : t.g g8 = s.sp + 2#32)
    (htrs : t.rs = s.rs) (htg : ∀ j : G, j ≠ g8 → j ≠ 6 → t.g j = s.g j) (hta : t.a = s.a)
    (hmemB : ∀ h, h < s.sp.toNat → t.mem h = s.mem h) (hsave : readWord t.mem s.sp.toNat = s.g g8)
    (hR : Room lim t.sp (need g.name + 2 * (ks.length - 6)))
    (top : Nat) (e : Nat → Word) (m : Nat → Half) (r : Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ h, Gd h = true → t.mem h = m h)
    (hGd : ∀ h, Gd h = true → h < s.sp.toNat ∨ t.sp.toNat + 2 * (ks.length - 6) ≤ h)
    (hE : ∀ u : St, u.sp = t.sp + BitVec.ofNat 32 (2 * (ks.length - 6)) →
      u.mem = argWrites ks s t.sp.toNat (ks.length - 6) (List.range (ks.length - 6)) t.mem →
      (∀ i, i < min ks.length 6 → u.g (wr i) = cArgValS ks s i) → E u top e)
    (hx : execG Gd P fuel top g.body e m = some (r, e1, m1))
    (hr : r = .abort ∨ ∃ v, r = .ret v) (hna : r = .abort → o.full) (hH : o.Hid Go lim s.sp.toNat) :
    PanRun prog kern Go (o.at t.sp.toNat) t ∨
    ∃ T, StepsIn ((o.at s.sp.toNat).In Go) o.hid prog kern t T ∧ T.pc = ret ∧ T.rs = rest ∧ T.sp = s.sp ∧
      endVal r T ∧ (∀ j : G, 8 ≤ j.val → T.g j = s.g j) ∧
      (∀ h, (o.at s.sp.toNat).Kept h → Go h = false → T.mem h = t.mem h) ∧ T.jump = none ∧ T.trap = false ∧
      (∀ h, Gd h = true → T.mem h = m1 h) := by
  have hRl0 := hR.1
  have hsp2 : (s.sp + 2#32).toNat = s.sp.toNat + 2 := sp_add2 s.sp (by omega)
  -- the stack arguments
  obtain ⟨gS, aS, hgS, haS, hrS⟩ := stackArgs_run ks s (ks.length - 6) t.sp.toNat rfl hptr hcs hev0
    (by omega) (by omega) (by omega) (List.range (ks.length - 6)) t (fun j hj => by simpa using hj)
    htq rfl
    (fun k hk => htg _ (wr_ne_g8 k hk) (g6_ne_wr k hk))
    htg8 (fun x _ => by rw [hta]) hmemB
  let n := min ks.length 6
  have hn6 : n ≤ 6 := Nat.min_le_right _ _
  let t2 : St := { t with
    g := gS
    a := aS
    mem := argWrites ks s t.sp.toNat (ks.length - 6) (List.range (ks.length - 6)) t.mem }
  have hregs : runOps (entryRegs ks) t2 = { t2 with g := regsG ks aS (List.range n).reverse gS } :=
    regs_run ks _ (fun i hi => by simp at hi; omega) t2 ⟨htq.1, htq.2⟩
  have hpush := pushSp_run (2 * (ks.length - 6)) { t2 with g := regsG ks aS (List.range n).reverse gS } ⟨htq.1, htq.2⟩ (by
    show (t.sp + _).toNat < _; have := hR.1; have := hR.2; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hstr : ∀ op ∈ entryPre ks, op.straight := by
    intro op hop
    simp only [entryPre, entryStackArgs, entryRegs, List.mem_append, List.mem_flatMap] at hop
    rcases hop with (⟨j, -, hop⟩ | ⟨i, -, hop⟩) | hop
    · rcases hop with hop | hop
      · unfold cArgIntoE at hop
        split at hop
        · split at hop
          · split at hop
            · simp at hop
            · simp at hop; subst hop; simp [Op.straight]
          · simp at hop; rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Op.straight]
        · simp at hop; rcases hop with rfl | rfl <;> simp [Op.straight]
      · simp at hop; subst hop; simp [Op.straight]
    · unfold cArgInto at hop
      split at hop
      · split at hop
        · split at hop
          · simp at hop
          · simp at hop; subst hop; simp [Op.straight]
        · simp at hop; rcases hop with rfl | rfl | rfl | rfl <;> simp [Op.straight]
      · simp at hop; rcases hop with rfl | rfl <;> simp [Op.straight]
    · unfold pushSp at hop; split at hop
      · simp at hop
      · simp at hop; subst hop; simp [Op.straight]
  have hseg := run_seg prog (entryPre ks) p0 hRp hstr t hpc htj htt
  let c := p0 + (entryPre ks).length
  let u : St := { t2 with
    g := regsG ks aS (List.range n).reverse gS
    sp := t.sp + BitVec.ofNat 32 (2 * (ks.length - 6))
    pc := c }
  have hpre : runOps (entryPre ks) t = { u with pc := t.pc } := by
    have hrS' : runOps (entryStackArgs ks) t = { t with
        g := gS
        a := aS
        mem := argWrites ks s t.sp.toNat (ks.length - 6) (List.range (ks.length - 6)) t.mem } := hrS
    simp only [entryPre, runOps_append]
    rw [hrS']
    show runOps (pushSp (2 * (ks.length - 6))) (runOps (entryRegs ks) t2) = _
    rw [hregs, hpush]
  rw [hpre] at hseg
  have hu : StepsIn ((o.at t.sp.toNat).In Go) o.hid prog kern t u := by
    have h1 : Puts ((o.at t.sp.toNat).In Go) (entryStackArgs ks) t := spPuts_mem _ t fun op h => by
      simp only [entryStackArgs, List.mem_flatMap, List.mem_range] at h
      obtain ⟨j, hj, h⟩ := h
      rcases List.mem_append.mp h with h | h
      · have : op.straight ∧ op.movesSp = false ∧ op.stores = false := by
          unfold cArgIntoE at h
          split at h
          · split at h
            · split at h
              · cases h
              · cases List.mem_singleton.mp h; exact ⟨rfl, rfl, rfl⟩
            · simp at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
          · simp at h; rcases h with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
        exact ⟨this.1, this.2.1, fun h => by rw [this.2.2] at h; cases h⟩
      · cases List.mem_singleton.mp h
        exact ⟨rfl, rfl, fun _ => ⟨_, _, .inr ⟨rfl, fun x he q w => by
          have := hhi q; rcases w with w | ⟨-, w⟩
          · have : x < t.sp.toNat := w; omega
          · have : o.hi ≤ x := w; omega⟩⟩⟩
    have h2 : noPut (entryRegs ks) = true := noPut_of fun op h => by
      simp only [entryRegs, List.mem_flatMap] at h
      obtain ⟨i, -, h⟩ := h
      unfold cArgInto at h
      split at h
      · split at h
        · split at h
          · cases h
          · cases List.mem_singleton.mp h; rfl
        · simp at h; rcases h with rfl | rfl | rfl | rfl <;> rfl
      · simp at h; rcases h with rfl | rfl <;> rfl
    have h3 : Puts ((o.at t.sp.toNat).In Go) (entryPre ks) t :=
      (h1.append (.no h2)).append (.no (by unfold pushSp; split <;> rfl))
    have := StepsIn.seg (H := o.hid) (ks := kern) hRp hstr hpc htj htt fun k _ => h3 k
    rw [hpre] at this; exact this
  have hug : ∀ j : G, u.g j = if j.val < n then cArgValS ks s j.val else gS j := by
    intro j
    show regsG ks aS (List.range n).reverse gS j = _
    rw [regsG_spec ks aS n hn6 gS j]
    split
    · next hj6 =>
      rw [cArgValS_lt6 _ _ _ (by omega)]
      rw [cArgVal_congr ks gS t.g aS _ (by omega) (fun k hk => hgS _ (g6_ne_wr k hk))]
      rw [cArgVal_congrA _ _ _ t.a _ (by omega) (fun x hx => haS x (by
        intro he; subst he; exact absurd hx (by decide)))]
      rw [hta]; apply cArgVal_congr _ _ _ _ _ (by omega)
      intro k hk
      apply htg
      · intro he; have := congrArg Fin.val he; rw [wr_val k (by omega)] at this
        simp [g8] at this; omega
      · exact g6_ne_wr k hk
    · rfl
  have hspN : (t.sp + BitVec.ofNat 32 (2 * (ks.length - 6))).toNat = t.sp.toNat + (2 * (ks.length - 6)) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := (2 * (ks.length - 6))) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hmemU : u.mem = argWrites ks s t.sp.toNat (ks.length - 6) (List.range (ks.length - 6)) t.mem := rfl
  have hRl := hR.1
  have hC : Placed prog c (callOps .soft c F) := hCp
  have huGd : ∀ h, Gd h = true → u.mem h = m h := by
    intro h hh
    rw [hmemU, ← hAg h hh]
    exact argWrites_other _ _ _ _ (by omega) _ _ _ (fun j hj => by simpa using hj)
      ((hGd h hh).imp (fun h => by omega) id)
  rcases hFn.called c hC hc4 u rfl ⟨htq.1, htq.2⟩ htj htt top e m r e1 m1
      ⟨by show (t.sp + BitVec.ofNat 32 (2 * (ks.length - 6))).toNat + 0 ≤ _; omega, hR.2⟩
      (fun _ => ⟨by show (t.sp + BitVec.ofNat 32 (2 * (ks.length - 6))).toNat + _ ≤ _; omega, hR.2⟩)
      huGd
      (by show spMax ≤ (t.sp + BitVec.ofNat 32 (2 * (ks.length - 6))).toNat; omega)
      (by show (t.sp + BitVec.ofNat 32 (2 * (ks.length - 6))).toNat % 2 = 0; omega)
      (by show 2 * (g.params - 6) ≤ (t.sp + BitVec.ofNat 32 (2 * (ks.length - 6))).toNat; omega)
      (hE _ rfl hmemU (fun i hi => by
        have hne : wr i ≠ linkReg := by
          intro h; have := congrArg Fin.val h; simp [wr, linkReg] at this; omega
        show upd u.g linkReg _ (wr i) = _
        rw [upd_ne _ _ _ _ hne, hug, wr_val i (by omega), if_pos (by omega)])) hx hr hna
      (hH.up (by show s.sp.toNat ≤ (t.sp + BitVec.ofNat 32 (2 * (ks.length - 6))).toNat; omega)) with
    hO | ⟨T, hrunT, hpcT, hrsT, hspT, hv0, hmT, hgT, haT, hqT, hjT, htT, hm1⟩
  · refine Or.inl (PanRun.preS hu (fun w => ⟨rfl, fun j hj => ?_, fun h hh _ => ?_⟩)
      (PanRun.low (by show t.sp.toNat ≤ (t.sp + BitVec.ofNat 32 (2 * (ks.length - 6))).toNat; omega) hO))
    · have h8 := o.free8 j hj
      rw [hug, if_neg (by omega)]
      exact hgS j (by intro h6; subst h6; exact absurd h8 (by decide))
    · rw [hmemU]
      exact argWrites_other _ _ _ _ (by omega) _ _ _ (fun j hj => by simpa using hj)
        (hh.2.imp id fun q => by have := hhi q.1; have : o.hi ≤ h := q.2; omega)
  right
  -- the exit: `entryBackA`, then `rts`
  have hBA := hBp.left
  have hBR := hBp.right
  have hstrA : ∀ op ∈ entryBackA, op.straight := by simp [entryBackA, Op.straight]
  have hTpc : T.pc = p0 + (entryPre ks).length + 4 := by rw [hpcT]
  have hsegB := StepsIn.seg0 (R := (o.at s.sp.toNat).In Go) (H := o.hid) (ks := kern) hBA hstrA hTpc hjT htT rfl
  have hTg8 : T.g g8 = s.sp + 2#32 := by
    rw [hgT g8 (by decide), hug, if_neg (by change ¬ (8 < n); omega), hgS g8 (by decide), htg8]
  rw [entryBackA_run T hqT (by rw [hTg8, hsp2]; omega) (by rw [hTg8, BitVec.add_sub_cancel]; omega)] at hsegB
  have hGs : ∀ h, s.sp.toNat ≤ h → h < s.sp.toNat + 2 → Go h = false := fun h h1 h2 => by
    cases hg : Go h
    · rfl
    · exact absurd (hGd h (hsub h hg)) (by omega)
  have huLow : ∀ h, h < s.sp.toNat + 2 → u.mem h = t.mem h := by
    intro h hh
    rw [hmemU]
    exact argWrites_other _ _ _ _ (by omega) _ _ _ (fun j hj => by simpa using hj) (Or.inl (by omega))
  have huspN : u.sp.toNat = t.sp.toNat + (2 * (ks.length - 6)) := hspN
  have hTmem : ∀ h, s.sp.toNat ≤ h → h < s.sp.toNat + 2 → T.mem h = t.mem h := by
    intro h hh0 hh
    rw [hmT h ⟨fun m q => by have := (hH m h q).1; omega, .inl (by show h < u.sp.toNat; omega)⟩ (hGs h hh0 hh)]
    exact huLow h hh
  have hread : readWord T.mem ((T.g g8).toNat - 2) = s.g g8 := by
    rw [hTg8, hsp2, show s.sp.toNat + 2 - 2 = s.sp.toNat by omega]
    have : readWord T.mem s.sp.toNat = readWord t.mem s.sp.toNat := by
      simp only [readWord]
      rw [hTmem _ (by omega) (by omega), hTmem _ (by omega) (by omega)]
    rw [this, hsave]
  let W : St := { T with
    sp := T.g g8 - BitVec.ofNat 32 2
    g := upd T.g g8 (readWord T.mem ((T.g g8).toNat - 2))
    pc := p0 + (entryPre ks).length + 4 + entryBackA.length }
  have hWq : W.Quiet := ⟨hqT.1, hqT.2⟩
  have hR0 : prog[W.pc]? = some .rts := by
    have := hBR 0 (by simp); simpa [W] using this
  have hR1 : prog[W.pc + 1]? = some .nop := by
    have := hBR 1 (by simp); simpa [W, Nat.add_assoc] using this
  have hR2 : prog[W.pc + 2]? = some .nop := by
    have := hBR 2 (by simp); simpa [W, Nat.add_assoc] using this
  have hWrs : W.rs = ret :: rest := by
    show T.rs = _; rw [hrsT]; show t.rs = _; rw [htrs, hrs]
  have hrts := fun f => run_rts prog W W.pc ret f rest rfl hR0 hR1 hR2 hWq hjT htT hWrs
  refine ⟨{ W with pc := ret, rs := rest },
    (hu.mono (Pan.In.low (o := o) (by omega))).trans ((hrunT.mono (Pan.In.low (o := o) (by omega))).trans
      (hsegB.trans (.rts3 rfl hR0 hR1 hR2 hjT htT hWrs hrts))), rfl, rfl, ?_, ?_, ?_, ?_, hjT, htT, fun h hg => hm1 h hg⟩
  · show T.g g8 - BitVec.ofNat 32 2 = s.sp
    rw [hTg8]; exact BitVec.add_sub_cancel _ _
  · obtain ⟨v, rfl⟩ := hr.resolve_left fun h => by subst h; exact hv0
    show upd T.g g8 (readWord T.mem ((T.g g8).toNat - 2)) (wr 0) = v
    rw [upd_ne _ _ _ _ (by decide)]; exact hv0
  · intro j hj8
    show upd T.g g8 (readWord T.mem ((T.g g8).toNat - 2)) j = s.g j
    by_cases he : j = g8
    · subst he; rw [upd_eq, hread]
    · rw [upd_ne _ _ _ _ he, hgT j hj8, hug, if_neg (by omega),
        hgS j (by intro h6; subst h6; exact absurd hj8 (by decide))]
      apply htg j he
      intro h6; subst h6; exact absurd hj8 (by decide)
  · intro h hh hg
    show T.mem h = t.mem h
    rw [hmT h (hh.low (o := o) (by omega)) hg, hmemU]
    exact argWrites_other _ _ _ _ (by omega) _ _ _ (fun j hj => by simpa using hj)
      (hh.2.imp (fun q => by have : h < s.sp.toNat := q; omega) fun q => by have := hhi q.1; have : o.hi ≤ h := q.2; omega)

/-- `entry_restP` for a function that meets only `FnRun`. -/
theorem entry_rest {P : Program} {prog : Array Op}
    {Gd : Nat → Bool} {lim : Word} {ovf : Nat}
    {chk : String → Bool} {need : String → Nat} {kern : List (String × (St → St))}
    {F : Nat} {g : Fn} {E : St → Nat → (Nat → Word) → Prop} {fuel : Nat}
    (hFn : FnRun P prog kern chk need ovf Gd lim F g E fuel)
    (p0 : Nat) (ks : List CArg) (hRp : Placed prog p0 (entryPre ks))
    (hCp : Placed prog (p0 + (entryPre ks).length) (callOps .soft (p0 + (entryPre ks).length) F))
    (hBp : Placed prog (p0 + (entryPre ks).length + 4) entryBack)
    (hpar : g.params ≤ ks.length)
    (hptr : ∀ i, i < ks.length → (cSlot ks i).1 = false → (cSlot ks i).2 < 6)
    (hc4 : p0 + (entryPre ks).length + 4 < 2 ^ 32)
    (s : St) (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest)
    (hev0 : s.sp.toNat % 2 = 0) (hcs : 2 * ks.length ≤ s.sp.toNat)
    (hl : lim.toNat < 2 ^ 19) (hsb : spMax ≤ s.sp.toNat)
    (t : St) (hpc : t.pc = p0) (htq : t.Quiet) (htj : t.jump = none) (htt : t.trap = false)
    (ht64 : t.sp.toNat % 64 = 0) (htge : s.sp.toNat + 2 ≤ t.sp.toNat) (htg8 : t.g g8 = s.sp + 2#32)
    (htrs : t.rs = s.rs) (htg : ∀ j : G, j ≠ g8 → j ≠ 6 → t.g j = s.g j) (hta : t.a = s.a)
    (hmemB : ∀ h, h < s.sp.toNat → t.mem h = s.mem h) (hsave : readWord t.mem s.sp.toNat = s.g g8)
    (hR : Room lim t.sp (need g.name + 2 * (ks.length - 6)))
    (top : Nat) (e : Nat → Word) (m : Nat → Half) (v : Word) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ h, Gd h = true → t.mem h = m h)
    (hGd : ∀ h, Gd h = true → h < s.sp.toNat ∨ t.sp.toNat + 2 * (ks.length - 6) ≤ h)
    (hE : ∀ u : St, u.sp = t.sp + BitVec.ofNat 32 (2 * (ks.length - 6)) →
      u.mem = argWrites ks s t.sp.toNat (ks.length - 6) (List.range (ks.length - 6)) t.mem →
      (∀ i, i < min ks.length 6 → u.g (wr i) = cArgValS ks s i) → E u top e)
    (hx : execG Gd P fuel top g.body e m = some (.ret v, e1, m1)) :
    OvfRun prog kern ovf t ∨
    ∃ T, Steps prog kern t T ∧ T.pc = ret ∧ T.rs = rest ∧ T.sp = s.sp ∧
      T.g (wr 0) = v ∧ (∀ j : G, 8 ≤ j.val → T.g j = s.g j) ∧
      (∀ h, h < s.sp.toNat → Gd h = false → T.mem h = s.mem h) ∧ T.jump = none ∧ T.trap = false ∧
      (∀ h, Gd h = true → T.mem h = m1 h) := by
  rcases entry_restP (o := Pan.only ovf) (fun h => h.elim) hFn.toP (fun _ h => h) p0 ks hRp hCp hBp hpar hptr hc4 s ret rest hrs hev0 hcs hl hsb t hpc htq htj
      htt ht64 htge htg8 htrs htg hta hmemB hsave hR top e m (.ret v) e1 m1 hAg hGd hE hx (.inr ⟨v, rfl⟩) (fun h => Res.noConfusion h) (fun _ _ h => h.elim) with
    h | ⟨T, a1, a2, a3, a4, a5, a6, a7, a8⟩
  · exact .inl h.toOvf
  · exact .inr ⟨T, a1.any, a2, a3, a4, a5, a6, fun h hh hg => (a7 h ⟨fun _ => id, .inl hh⟩ hg).trans (hmemB h hh), a8⟩

/-- **The whole C entry stub, for a function that meets `FnRun`** by whatever compiler path. As `entry_ok`,
which is the case of `Fn.code`. `E` is what the function's `FnRun` asks of its entry; `hE` shows it from
the arguments C passed. The guarded region may hold words of the function's own frame. -/
theorem entry_fn_ok {P : Program} {prog : Array Op}
    {Gd : Nat → Bool} {lim : Word} {ovf : Nat}
    {chk : String → Bool} {need : String → Nat} {kern : List (String × (St → St))}
    {F : Nat} {g : Fn} {E : St → Nat → (Nat → Word) → Prop} {fuel : Nat}
    (hFn : FnRun P prog kern chk need ovf Gd lim F g E fuel)
    (at_ o : Nat) (ks : List CArg)
    (hP : Placed prog at_ (cEntryPanic .soft at_ F ks lim
      (need g.name + 2 * (ks.length - 6)) o))
    (hpar : g.params ≤ ks.length)
    (hptr : ∀ i, i < ks.length → (cSlot ks i).1 = false → (cSlot ks i).2 < 6)
    (hc4 : at_ + 14 + (entryPre ks).length + 4 < 2 ^ 32)
    (s : St) (hpc : s.pc = at_) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest)
    (hsp : s.sp.toNat + 65 < 2 ^ 19) (hnd : need g.name + 2 * (ks.length - 6) ≤ 2 ^ 30)
    (hev0 : s.sp.toNat % 2 = 0) (hcs : 2 * ks.length ≤ s.sp.toNat)
    (hl : lim.toNat < 2 ^ 19) (hsb : spMax ≤ s.sp.toNat)
    (top : Nat) (e : Nat → Word) (m : Nat → Half) (v : Word) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ h, Gd h = true → s.mem h = m h)
    (hGd : Room lim (entrySp s.sp) (need g.name + 2 * (ks.length - 6)) → ∀ h, Gd h = true →
      h < s.sp.toNat ∨ (entrySp s.sp).toNat + 2 * (ks.length - 6) ≤ h)
    (hE : Room lim (entrySp s.sp) (need g.name + 2 * (ks.length - 6)) → ∀ u : St,
      u.sp = entrySp s.sp + BitVec.ofNat 32 (2 * (ks.length - 6)) → u.mem = entryArgMem ks s →
      (∀ i, i < min ks.length 6 → u.g (wr i) = cArgValS ks s i) → E u top e)
    (hx : execG Gd P fuel top g.body e m = some (.ret v, e1, m1)) :
    (∃ t, Steps prog kern s t ∧ t.pc = o ∧ t.jump = none ∧
      t.trap = false ∧ ¬ Room lim (entrySp s.sp) (need g.name + 2 * (ks.length - 6))) ∨
    OvfRun prog kern ovf s ∨
    ∃ t, Steps prog kern s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧
      t.g (wr 0) = v ∧ (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧
      (∀ h, h < s.sp.toNat → Gd h = false → t.mem h = s.mem h) ∧ t.jump = none ∧ t.trap = false ∧
      (∀ h, Gd h = true → t.mem h = m1 h) := by
  have hP' := hP
  rw [cEntryPanic_eq] at hP'
  have hl14 : (entryHead lim (need g.name + (2 * (ks.length - 6))) ++ [Op.jmpc .hi o, .nop, .nop]).length = 14 := by
    simp [entryHead, alignSp]
  have hRp := hP'.left.left.left.right
  have hCp := hP'.left.left.right
  have hBp := hP'.left.right
  simp only [List.length_append, hl14] at hRp hCp hBp
  obtain ⟨t, hrun, htsp, ht64, htge, htg8, htmem, htrs, htq, htj, htt, htg, hta, hroomPc, hnoPc⟩ :=
    entry_check prog .soft at_ F ks lim (need g.name + (2 * (ks.length - 6))) o hP s hpc hq hj ht hsp hnd hl
  by_cases hR : Room lim t.sp (need g.name + (2 * (ks.length - 6)))
  case neg => left; exact ⟨t, Steps.ofRun 14 hrun, hnoPc hR, htj, htt, by rw [← htsp]; exact hR⟩
  right
  have hsp2 : (s.sp + 2#32).toNat = s.sp.toNat + 2 := sp_add2 s.sp (by omega)
  have hmemB : ∀ h, h < s.sp.toNat → stubMem s h = s.mem h := by
    intro h hh
    apply writeWord_below
    rw [hsp2]; omega
  have hmemG : ∀ h, h < s.sp.toNat ∨ s.sp.toNat + 2 ≤ h → t.mem h = s.mem h := fun h hh => by
    rw [htmem]
    rcases hh with hh | hh
    · exact hmemB h hh
    · exact Mir.writeWord_other _ _ _ _ (by rw [hsp2]; omega)
  have hR' : Room lim (entrySp s.sp) (need g.name + 2 * (ks.length - 6)) := by rw [← htsp]; exact hR
  have hG' := hGd hR'
  rw [← htsp] at hG'
  rcases entry_rest hFn (at_ + 14) ks (placed_at hRp (by omega)) (placed_at hCp (by omega))
      (placed_at hBp (by simp [callOps]; omega)) hpar hptr hc4 s ret rest hrs hev0 hcs hl hsb t (hroomPc hR) htq htj htt ht64
      htge htg8 htrs htg hta (fun h hh => hmemG h (.inl hh))
      (by rw [htmem, show (s.sp + 2#32).toNat - 2 = s.sp.toNat by omega, readWord_writeWord]) hR top e m v e1 m1
      (fun h hh => by rw [← hAg h hh]; exact hmemG h ((hG' h hh).imp id fun h => by omega)) hG'
      (fun u h1 h2 h3 => hE hR' u (by rw [h1, htsp]) (by rw [h2, htmem, htsp]; rfl) h3) hx with hO | ⟨T, hT, h⟩
  · exact Or.inl (OvfRun.pre hrun hO)
  · exact Or.inr ⟨T, Steps.pre _ hrun hT, h⟩

/-- **The whole C entry stub, soft linkage** (docs/BACKEND.md). C calls the stub at `at_`
(its return address on top of the return stack) with the arguments `ks`: integers in `g0`…`g5`
and from the 7th on on C's stack, pointers in `a0`…`a5` (`cArgValS`). The stub's `need` is
`g`'s need plus the `2n` half-words of the `n = |ks| − 6` Rattle stack arguments, which it
stores above its `sp` (`entryArgMem`). Either the entry check fails (`¬ Room`: the run is at the
stub's `ovf`, the panic), or a checked callee's check fails (`OvfRun`), or, if `Mir.exec` runs
`g`'s body from the C arguments to `ret v`, the stub returns to C with `v` in `g0`, `sp` and
`g8`–`g11` as C left them, memory below `sp` outside the guarded heap untouched, and the
guarded heap as `Mir.exec` left it. The stub's own word (the push of `g8`) is at the caller's
`sp`, which must be even (C's `sp` moves in words) and above C's stack arguments. -/
theorem entry_ok {P : Program} {prog : Array Op} {fnAt : String → Nat} {panicAt : Nat}
    {ar : String → Option Nat} {Gd : Nat → Bool} {lim : Word} {ovf : Nat}
    {chk : String → Bool} {need : String → Nat} {lo : Nat} {kern : List (String × (St → St))}
    (L : Layout P prog fnAt panicAt ar Gd lim ovf chk need lo) (hFP : ForeignsOk kern P) (g : Fn) (hgP : g ∈ P)
    (at_ o : Nat) (ks : List CArg)
    (hP : Placed prog at_ (cEntryPanic .soft at_ (fnAt g.name) ks lim
      (need g.name + 2 * (ks.length - 6)) o))
    (hpar : g.params ≤ ks.length)
    (hptr : ∀ i, i < ks.length → (cSlot ks i).1 = false → (cSlot ks i).2 < 6)
    (hc4 : at_ + 14 + (entryPre ks).length + 4 < 2 ^ 32)
    (s : St) (hpc : s.pc = at_) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest)
    (hsp : s.sp.toNat + 65 < 2 ^ 19) (hnd : need g.name + 2 * (ks.length - 6) ≤ 2 ^ 30)
    (hev0 : s.sp.toNat % 2 = 0) (hcs : 2 * ks.length ≤ s.sp.toNat)
    (hl : lim.toNat < 2 ^ 19) (hsb : spMax ≤ s.sp.toNat)
    (fuel top : Nat) (m : Nat → Half) (v : Word) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ h, Gd h = true → s.mem h = m h) (hlo : lo ≤ s.sp.toNat)
    (hx : execG Gd P fuel top g.body (argLocals (fun j => cArgValS ks s j.val) (entryArgMem ks s)
      (entrySp s.sp + BitVec.ofNat 32 (2 * (ks.length - 6)) + BitVec.ofNat 32 g.frame.size)
      g.frame.size g.params) m = some (.ret v, e1, m1)) :
    (∃ t, Steps prog kern s t ∧ t.pc = o ∧ t.jump = none ∧
      t.trap = false ∧ ¬ Room lim (entrySp s.sp) (need g.name + 2 * (ks.length - 6))) ∨
    OvfRun prog kern ovf s ∨
    ∃ t, Steps prog kern s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧
      t.g (wr 0) = v ∧ (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧
      (∀ h, h < s.sp.toNat → Gd h = false → t.mem h = s.mem h) ∧ t.jump = none ∧ t.trap = false ∧
      (∀ h, Gd h = true → t.mem h = m1 h) := by
  refine entry_fn_ok (code_run (stmts_ok (ks := kern) L hFP hl fuel) hl g (L.code hFP g hgP)) at_ o ks hP hpar hptr hc4
    s hpc hq hj ht ret rest hrs hsp hnd hev0 hcs hl hsb top _ m v e1 m1 hAg
    (fun hR h hh => ?_) (fun hR u husp humem hug => ⟨fun h hh => ?_, ?_⟩) hx
  · have h1 := hR.1; have h3 := entrySp_toNat s.sp (by omega); have := L.stack h hh; omega
  · have h1 := hR.1
    have h2 : u.sp.toNat = (entrySp s.sp).toNat + 2 * (ks.length - 6) := by
      rw [husp, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 * (ks.length - 6)) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have h3 := entrySp_toNat s.sp (by omega)
    have := L.stack h hh; omega
  · rw [humem, husp]
    funext i
    simp only [argLocals]
    split
    · split
      · next hi hi6 => rw [hug i (by omega), wr_val i (by omega)]
      · rfl
    · rfl

end Vspa.Backend.Mir
