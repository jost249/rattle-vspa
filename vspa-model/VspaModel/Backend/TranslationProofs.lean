/-
The driver's translation of MIR into `Ctl` (`Stmt.toCtl`, `Backend/Driver.lean`) against the MIR
interpreter (`Mir.exec`), for statements that compute in locals only: docs/TRANSLATION.md,
layer 2, the fragment of phase P1/P2 without memory accesses and calls.

Every local lives in the frame: local `i` is the word at half-word `sp − 2(i + 2)` (`slotH`), where
`sp` is the frame's top. `Holds sp n e mm` says that the frame in memory `mm` holds the locals
`e` below `n`; `n` itself is the result slot (`Fn.locals`). The theorem `toCtl_ok`: if `Mir.exec`
runs a statement list to an end `r` with locals `e'`, then the list's `Ctl` runs (for some fuel)
from any memory that holds `e` to a memory that holds `e'`, changes nothing but frame slots, and
ends as `r` says (`Match`): normally, by an exit to the translated depth, or (for a `ret v`) by
the exit to the function's outer block with `v` in the result slot.
-/
import VspaModel.Backend.Driver
import VspaModel.Backend.ControlProofs

namespace Vspa.Backend.Mir

open Vspa.Backend

/-! ## The fragment -/

def Operand.ok (n : Nat) : Operand → Bool
  | .loc i => decide (i < n)
  | .const _ => true

/-- Rvalues that read locals only. -/
def Rvalue.ok (n : Nat) : Rvalue → Bool
  | .use o => o.ok n
  | .unary _ o => o.ok n
  | .binary _ a b => a.ok n && b.ok n
  | .load .. | .elem .. | .elemH .. => false
  | .addrOf _ => false

mutual
/-- Statements over locals below `n`, inside `k` blocks or loops: no memory access, no call, no
abort, and every `exit` stays inside. -/
def Stmt.ok (n k : Nat) : Stmt → Bool
  | .assign l rv => decide (l < n) && rv.ok n
  | .cond o a b => o.ok n && Stmt.okL n k a && Stmt.okL n k b
  | .block b => Stmt.okL n (k + 1) b
  | .loop b => Stmt.okL n (k + 1) b
  | .exit d => decide (d < k)
  | .ret o => o.ok n
  | .store .. => false
  | .call .. => false
  | .abort => false
def Stmt.okL (n k : Nat) : List Stmt → Bool
  | [] => true
  | s :: r => Stmt.ok n k s && Stmt.okL n k r
end

/-! ## Frame slots -/

/-- The half-word where local `i`'s word starts, below the frame's top `sp`. -/
def slotH (sp : Word) (i : Nat) : Nat := sp.toNat - 2 * (i + 2)

/-- The frame of `sp` holds the locals `e` below `n`. -/
def Holds (sp : Word) (n : Nat) (e : Nat → Word) (mm : Nat → Half) : Prop :=
  ∀ i, i < n → readWord mm (slotH sp i) = e i

/-- `mm'` differs from `mm` only in the words of slots `0 … n`. -/
def Only (sp : Word) (n : Nat) (mm mm' : Nat → Half) : Prop :=
  ∀ h, (∀ i, i ≤ n → h - h % 2 ≠ slotH sp i - slotH sp i % 2) → mm' h = mm h

/-- The frame fits: `2·sp` is a byte address and the slots `0 … n` lie above 0. -/
structure Fits (sp : Word) (n : Nat) : Prop where
  lt : 2 * sp.toNat < 2 ^ 32
  le : 4 * (n + 2) ≤ 2 * sp.toNat

theorem frame_half (sp : Word) (i : Nat) (h1 : 2 * sp.toNat < 2 ^ 32)
    (h2 : 4 * (i + 2) ≤ 2 * sp.toNat) :
    ((sp <<< 1) - BitVec.ofNat 32 (slot i)).toNat / 2 = slotH sp i := by
  have hs : (sp <<< 1).toNat = 2 * sp.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have ho : (BitVec.ofNat 32 (slot i)).toNat = 4 * (i + 2) := by
    simp only [BitVec.toNat_ofNat, slot]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub, hs, ho, slotH]
  have : (2 ^ 32 - 4 * (i + 2) + 2 * sp.toNat) % 2 ^ 32 = 2 * sp.toNat - 4 * (i + 2) := by
    rw [show 2 ^ 32 - 4 * (i + 2) + 2 * sp.toNat = (2 * sp.toNat - 4 * (i + 2)) + 2 ^ 32 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [this]; omega

theorem readWord_writeWord_ne (m : Nat → Half) (h h' : Nat) (v : Word)
    (hne : h - h % 2 ≠ h' - h' % 2) : readWord (writeWord m h v) h' = readWord m h' := by
  simp only [readWord, writeWord, updMem]
  have a1 : ¬ (h' - h' % 2 + 1 = h - h % 2 + 1) := by omega
  have a2 : ¬ (h' - h' % 2 + 1 = h - h % 2) := by omega
  have a3 : ¬ (h' - h' % 2 = h - h % 2 + 1) := by omega
  have a4 : ¬ (h' - h' % 2 = h - h % 2) := by omega
  simp only [a1, a2, a3, a4, if_false]

theorem writeWord_other (m : Nat → Half) (h h' : Nat) (v : Word)
    (hne : h' - h' % 2 ≠ h - h % 2) : writeWord m h v h' = m h' := by
  simp only [writeWord, updMem]
  have a1 : ¬ (h' = h - h % 2 + 1) := by omega
  have a2 : ¬ (h' = h - h % 2) := by omega
  simp only [a1, a2, if_false]

theorem slot_ne (sp : Word) (i j : Nat) (hij : i ≠ j) (hi : 4 * (i + 2) ≤ 2 * sp.toNat)
    (hj : 4 * (j + 2) ≤ 2 * sp.toNat) :
    slotH sp i - slotH sp i % 2 ≠ slotH sp j - slotH sp j % 2 := by
  simp only [slotH]; omega

/-! ## Words over locals -/

theorem frame_eval (sp : Word) (mm : Nat → Half) (i : Nat) :
    (Expr.frame (slot i)).eval sp mm = some ((sp <<< 1) - BitVec.ofNat 32 (slot i)) := rfl

theorem Operand.expr_eval {sp : Word} {n : Nat} {e : Nat → Word} {mm : Nat → Half}
    (hf : Fits sp n) (hh : Holds sp n e mm) (o : Operand) (ho : o.ok n = true) :
    o.expr.eval sp mm = some (o.val e) := by
  cases o with
  | loc i =>
    simp only [Operand.ok, decide_eq_true_eq] at ho
    simp only [Operand.expr, Expr.eval, Option.map_some, loadValue, Operand.val]
    rw [frame_half sp i hf.lt (by have := hf.le; omega)]
    exact congrArg some (hh i ho)
  | const v => rfl

theorem Rvalue.expr_eval {sp : Word} {n : Nat} {e : Nat → Word} {mm : Nat → Half}
    (hf : Fits sp n) (hh : Holds sp n e mm) (m : Nat → Half) (top : Nat) (rv : Rvalue)
    (hr : rv.ok n = true) : rv.expr.eval sp mm = rv.eval e m top := by
  cases rv with
  | use o => exact Operand.expr_eval hf hh o hr
  | unary op o =>
    simp only [Rvalue.expr, Expr.eval, Operand.expr_eval hf hh o hr, Option.map_some, Rvalue.eval]
  | binary op a b =>
    simp only [Rvalue.ok, Bool.and_eq_true] at hr
    simp only [Rvalue.expr, Expr.eval, Operand.expr_eval hf hh a hr.1,
      Operand.expr_eval hf hh b hr.2, Rvalue.eval]
    rfl
  | load w p => simp [Rvalue.ok] at hr
  | elem b i => simp [Rvalue.ok] at hr
  | elemH x b i => simp [Rvalue.ok] at hr
  | addrOf l => simp [Rvalue.ok] at hr

/-- Storing local `l < n` (or the result slot `l = n`): the memory after, and what it keeps. -/
theorem setLocal_eval {sp : Word} {n : Nat} (hf : Fits sp n) (mm : Nat → Half) (l : Nat)
    (hl : l ≤ n) (x : Expr) (v : Word) (hx : x.eval sp mm = some v) :
    (setLocal l x).eval sp mm = some (writeWord mm (slotH sp l) v) := by
  have h := frame_half sp l hf.lt (by have := hf.le; omega)
  unfold setLocal
  simp only [Cmd.eval, frame_eval, hx]
  show some (writeWord mm (((sp <<< 1) - BitVec.ofNat 32 (slot l)).toNat / 2) v) = _
  rw [h]

theorem Holds.set {sp : Word} {n : Nat} {e : Nat → Word} {mm : Nat → Half} (hf : Fits sp n)
    (hh : Holds sp n e mm) (l : Nat) (hl : l < n) (v : Word) :
    Holds sp n (setL e l v) (writeWord mm (slotH sp l) v) := by
  intro i hi
  by_cases hil : i = l
  · subst hil; simp only [setL, if_true]; exact readWord_writeWord _ _ _
  · simp only [setL, hil, if_false]
    rw [readWord_writeWord_ne _ _ _ _ (slot_ne sp l i (Ne.symm hil) (by have := hf.le; omega)
      (by have := hf.le; omega))]
    exact hh i hi

/-- Writing the result slot keeps the locals. -/
theorem Holds.setRet {sp : Word} {n : Nat} {e : Nat → Word} {mm : Nat → Half} (hf : Fits sp n)
    (hh : Holds sp n e mm) (v : Word) : Holds sp n e (writeWord mm (slotH sp n) v) := by
  intro i hi
  rw [readWord_writeWord_ne _ _ _ _ (slot_ne sp n i (by omega) (by have := hf.le; omega)
    (by have := hf.le; omega))]
  exact hh i hi

theorem Only.refl (sp : Word) (n : Nat) (mm : Nat → Half) : Only sp n mm mm := fun _ _ => rfl

theorem Only.trans {sp : Word} {n : Nat} {a b c : Nat → Half} (h1 : Only sp n a b)
    (h2 : Only sp n b c) : Only sp n a c := fun h hh => (h2 h hh).trans (h1 h hh)

theorem Only.write (sp : Word) (n : Nat) (mm : Nat → Half) (l : Nat) (hl : l ≤ n) (v : Word) :
    Only sp n mm (writeWord mm (slotH sp l) v) := fun h hh =>
  writeWord_other mm _ h v (hh l hl)

/-! ## `Ctl.eval` and its fuel -/

theorem Ctl.eval_mono (sp : Word) :
    ∀ (k : Nat) (c : Ctl) (m : Nat → Half) (o : Out) (k' : Nat),
      c.eval sp k m = some o → k ≤ k' → c.eval sp k' m = some o := by
  intro k
  induction k with
  | zero => intro c m o k' h; simp [Ctl.eval] at h
  | succ k ih =>
    intro c m o k' h hk
    obtain ⟨k', rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
    have hk' : k ≤ k' := by omega
    cases c with
    | cmd c => simpa [Ctl.eval] using h
    | seq a b =>
      simp only [Ctl.eval] at h ⊢
      cases ha : a.eval sp k m with
      | none => rw [ha] at h; simp at h
      | some oa =>
        rw [ha] at h
        rw [ih a m oa k' ha hk']
        cases oa with
        | done m' => exact ih b m' o k' h hk'
        | exit d m' => exact h
    | branch t a b =>
      simp only [Ctl.eval] at h ⊢
      cases ht : t.eval sp m with
      | none => rw [ht] at h; simp at h
      | some v =>
        rw [ht] at h; simp only at h ⊢
        split at h
        · rw [if_pos ‹_›]; exact ih a m o k' h hk'
        · rw [if_neg ‹_›]; exact ih b m o k' h hk'
    | block b =>
      simp only [Ctl.eval] at h ⊢
      cases hb : b.eval sp k m with
      | none => rw [hb] at h; simp at h
      | some ob => rw [hb] at h; rw [ih b m ob k' hb hk']; exact h
    | loop b =>
      simp only [Ctl.eval] at h ⊢
      cases hb : b.eval sp k m with
      | none => rw [hb] at h; simp at h
      | some ob =>
        rw [hb] at h; rw [ih b m ob k' hb hk']
        cases ob with
        | done m' => exact ih (.loop b) m' o k' h hk'
        | exit d m' => cases d <;> simpa using h
    | exit d => simpa [Ctl.eval] using h

/-! ## The simulation -/

/-- How the `Ctl` of a statement list ends, given how MIR's run ends: `env` maps MIR's exit
indices to `Ctl`'s, `rd` is the depth of the function's outer block (where `ret` goes), `n` the
result slot. -/
def Match (sp : Word) (n : Nat) (env : List Nat) (rd : Nat) : Res → Out → Prop
  | .done, o => ∃ m, o = .done m
  | .exit d, o => d < env.length ∧ ∃ m, o = .exit (env.getD d 0) m
  | .ret v, o => (∃ m, o = .exit rd m) ∧ readWord o.mem (slotH sp n) = v
  | .abort, _ => False

theorem Stmt.toCtlL_cons (ret : Nat) (env : List Nat) (rd : Nat) (s : Stmt) (r : List Stmt) :
    Stmt.toCtlL ret env rd (s :: r) =
      (Stmt.toCtl ret env rd s).bind fun cs => (Stmt.toCtlL ret env rd r).bind fun cr =>
        some (.seq cs cr) := by
  simp only [Stmt.toCtlL]; rfl

/-- What a run gives: the claim for one statement list. -/
def Sim (prog : Program) (top : Nat) (sp : Word) (n : Nat) (f : Nat) : Prop :=
  ∀ (ss : List Stmt) (k : Nat) (e : Nat → Word) (m : Nat → Half) (r : Res) (e' : Nat → Word)
    (m' : Nat → Half) (env : List Nat) (rd : Nat) (c : Ctl) (mm : Nat → Half),
    exec prog f top ss e m = some (r, e', m') → Stmt.okL n k ss = true → env.length = k →
    Stmt.toCtlL n env rd ss = some c → Holds sp n e mm →
    ∃ j out, c.eval sp j mm = some out ∧ Holds sp n e' out.mem ∧ Only sp n mm out.mem ∧
      m' = m ∧ Match sp n env rd r out

theorem getD_map_add (env : List Nat) (d a : Nat) (h : d < env.length) :
    (env.map (· + a)).getD d 0 = env.getD d 0 + a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]

/-! Steps of `Ctl.eval`, one construct at a time. -/

theorem seq_done {sp : Word} {a b : Ctl} {j : Nat} {m m' : Nat → Half} {o : Out}
    (ha : a.eval sp j m = some (.done m')) (hb : b.eval sp j m' = some o) :
    (Ctl.seq a b).eval sp (j + 1) m = some o := by simp [Ctl.eval, ha, hb]

theorem seq_exit {sp : Word} {a b : Ctl} {j d : Nat} {m m' : Nat → Half}
    (ha : a.eval sp j m = some (.exit d m')) :
    (Ctl.seq a b).eval sp (j + 1) m = some (.exit d m') := by simp [Ctl.eval, ha]

theorem block_done {sp : Word} {b : Ctl} {j : Nat} {m m' : Nat → Half}
    (hb : b.eval sp j m = some (.done m')) : (Ctl.block b).eval sp (j + 1) m = some (.done m') := by
  simp [Ctl.eval, hb]

theorem block_exit0 {sp : Word} {b : Ctl} {j : Nat} {m m' : Nat → Half}
    (hb : b.eval sp j m = some (.exit 0 m')) : (Ctl.block b).eval sp (j + 1) m = some (.done m') := by
  simp [Ctl.eval, hb]

theorem block_exitS {sp : Word} {b : Ctl} {j d : Nat} {m m' : Nat → Half}
    (hb : b.eval sp j m = some (.exit (d + 1) m')) :
    (Ctl.block b).eval sp (j + 1) m = some (.exit d m') := by
  simp [Ctl.eval, hb]

theorem loop_done {sp : Word} {b : Ctl} {j : Nat} {m m' : Nat → Half}
    (hb : b.eval sp j m = some (.done m')) :
    (Ctl.loop b).eval sp (j + 1) m = (Ctl.loop b).eval sp j m' := by
  simp [Ctl.eval, hb]

theorem loop_exitS {sp : Word} {b : Ctl} {j d : Nat} {m m' : Nat → Half}
    (hb : b.eval sp j m = some (.exit (d + 1) m')) :
    (Ctl.loop b).eval sp (j + 1) m = some (.exit d m') := by
  simp [Ctl.eval, hb]

theorem branch_eval {sp : Word} {t : Expr} {a b : Ctl} {j : Nat} {m : Nat → Half} {v : Word}
    (ht : t.eval sp m = some v) :
    (Ctl.branch t a b).eval sp (j + 1) m = if v ≠ 0#32 then a.eval sp j m else b.eval sp j m := by
  simp [Ctl.eval, ht]

/-- A loop that went round once: if its body (in its block) ends normally from `mm`, the loop's
statement list runs from `mm` as it runs from where the body left memory. -/
theorem loop_round (sp : Word) (cb cr : Ctl) (mm mm1 : Nat → Half) (a j : Nat) (o : Out)
    (hb : (Ctl.block cb).eval sp a mm = some (.done mm1))
    (hr : (Ctl.seq (.loop (.block cb)) cr).eval sp j mm1 = some o) :
    ∃ j', (Ctl.seq (.loop (.block cb)) cr).eval sp j' mm = some o := by
  obtain ⟨jj, rfl⟩ : ∃ jj, j = jj + 1 := ⟨j - 1, by cases j <;> simp_all [Ctl.eval]⟩
  refine ⟨a + jj + 2, ?_⟩
  have hb' : (Ctl.block cb).eval sp (a + jj) mm = some (.done mm1) :=
    Ctl.eval_mono sp a _ mm _ _ hb (by omega)
  have hloop := loop_done (b := Ctl.block cb) hb'
  cases hl : (Ctl.loop (.block cb)).eval sp jj mm1 with
  | none => simp [Ctl.eval, hl] at hr
  | some ol =>
    have hl' : (Ctl.loop (.block cb)).eval sp (a + jj + 1) mm = some ol := by
      rw [hloop]; exact Ctl.eval_mono sp jj _ mm1 ol (a + jj) hl (by omega)
    cases ol with
    | done m2 =>
      have hcr : cr.eval sp jj m2 = some o := by simpa [Ctl.eval, hl] using hr
      exact seq_done hl' (Ctl.eval_mono sp jj cr m2 o _ hcr (by omega))
    | exit d m2 =>
      have : o = .exit d m2 := by simp [Ctl.eval, hl] at hr; exact hr.symm
      subst this; exact seq_exit hl'

/-- **The translation of the fragment.** For every fuel, a statement list that `Mir.exec` runs to
an end is simulated by its `Ctl` (`Sim`). -/
theorem toCtl_ok (prog : Program) (top : Nat) (sp : Word) (n : Nat) (hf : Fits sp n) :
    ∀ f, Sim prog top sp n f := by
  intro f
  induction f with
  | zero => intro ss k e m r e' m' env rd c mm h; simp [exec] at h
  | succ f ih =>
  intro ss k e m r e' m' env rd c mm hx hok hlen hc hh
  cases ss with
  | nil =>
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    simp only [Stmt.toCtlL, Option.some.injEq] at hc; subst hc
    exact ⟨1, .done mm, rfl, hh, Only.refl sp n mm, rfl, ⟨mm, rfl⟩⟩
  | cons s rest =>
    simp only [Stmt.okL, Bool.and_eq_true] at hok
    obtain ⟨hs, hrest⟩ := hok
    rw [Stmt.toCtlL_cons] at hc
    cases hcr : Stmt.toCtlL n env rd rest with
    | none => simp [hcr] at hc
    | some cr =>
    simp only [hcr, Option.bind_some] at hc
    cases s with
    | store w p v => simp [Stmt.ok] at hs
    | call l g args => simp [Stmt.ok] at hs
    | abort => simp [Stmt.ok] at hs
    | assign l rv =>
      simp only [Stmt.ok, Bool.and_eq_true, decide_eq_true_eq] at hs
      simp [Stmt.toCtl] at hc; subst hc
      simp only [exec] at hx
      cases hv : rv.eval e m top with
      | none => rw [hv] at hx; simp at hx
      | some v =>
      rw [hv] at hx; simp only at hx
      have hx1 := Rvalue.expr_eval hf hh m top rv hs.2
      rw [hv] at hx1
      have hset := setLocal_eval hf mm l (by omega) _ v hx1
      obtain ⟨j, out, hj, hH, hO, hm, hM⟩ :=
        ih rest k _ m r e' m' env rd cr _ hx hrest hlen hcr (Holds.set hf hh l hs.1 v)
      refine ⟨j + 2, out, ?_, hH, Only.trans (Only.write sp n mm l (by omega) v) hO, hm, hM⟩
      simp only [Ctl.eval, hset, Option.map_some]
      exact Ctl.eval_mono sp j cr _ out _ hj (by omega)
    | exit d =>
      simp only [Stmt.ok, decide_eq_true_eq] at hs
      simp [Stmt.toCtl] at hc; subst hc
      simp only [exec, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      exact ⟨2, .exit (env.getD d 0) mm, rfl, hh, Only.refl sp n mm, rfl, by omega, mm, rfl⟩
    | ret o =>
      simp only [Stmt.ok] at hs
      simp [Stmt.toCtl] at hc; subst hc
      simp only [exec, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      have hset := setLocal_eval hf mm n (Nat.le_refl n) _ _ (Operand.expr_eval hf hh o hs)
      refine ⟨3, .exit rd (writeWord mm (slotH sp n) (o.val e)), ?_, Holds.setRet hf hh _,
        Only.write sp n mm n (Nat.le_refl n) _, rfl, ⟨_, rfl⟩, readWord_writeWord _ _ _⟩
      simp [Ctl.eval, hset]
    | cond o a b =>
      simp only [Stmt.ok, Bool.and_eq_true] at hs
      obtain ⟨⟨ho, ha⟩, hb⟩ := hs
      cases hca : Stmt.toCtlL n env rd a with
      | none => simp [Stmt.toCtl, hca] at hc
      | some ca =>
      cases hcb : Stmt.toCtlL n env rd b with
      | none => simp [Stmt.toCtl, hca, hcb] at hc
      | some cb =>
      simp [Stmt.toCtl, hca, hcb] at hc; subst hc
      have ht := Operand.expr_eval hf hh o ho
      dsimp only [exec] at hx
      generalize hbs : (if o.val e ≠ 0#32 then a else b) = bs at hx
      have hbs_ok : Stmt.okL n k bs = true := by rw [← hbs]; split <;> assumption
      have hcbs : Stmt.toCtlL n env rd bs = some (if o.val e ≠ 0#32 then ca else cb) := by
        rw [← hbs]; split <;> assumption
      cases h1 : exec prog f top bs e m with
      | none => rw [h1] at hx; simp at hx
      | some res =>
      obtain ⟨r1, e1, m1⟩ := res
      rw [h1] at hx
      obtain ⟨j1, out1, hj1, hH1, hO1, hm1, hM1⟩ :=
        ih bs k e m r1 e1 m1 env rd _ mm h1 hbs_ok hlen hcbs hh
      have hbr : ∀ J, j1 ≤ J → (Ctl.branch o.expr ca cb).eval sp (J + 1) mm = some out1 := by
        intro J hJ
        rw [branch_eval ht]
        have := Ctl.eval_mono sp j1 _ mm out1 J hj1 hJ
        split
        · rw [if_pos ‹_›] at this; exact this
        · rw [if_neg ‹_›] at this; exact this
      cases r1 with
      | abort => exact absurd hM1 (by simp [Match])
      | done =>
        obtain ⟨mo, rfl⟩ := hM1
        simp only at hx
        obtain ⟨j2, out, hj2, hH, hO, hm, hM⟩ :=
          ih rest k e1 m1 r e' m' env rd cr mo hx hrest hlen hcr hH1
        exact ⟨j1 + j2 + 2, out, seq_done (hbr (j1 + j2) (by omega))
          (Ctl.eval_mono sp j2 cr mo out _ hj2 (by omega)), hH, Only.trans hO1 hO, hm.trans hm1, hM⟩
      | exit d =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        obtain ⟨hd, mo, rfl⟩ := hM1
        exact ⟨j1 + 2, _, seq_exit (hbr j1 (by omega)), hH1, hO1, hm1, hd, mo, rfl⟩
      | ret v =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        obtain ⟨⟨mo, rfl⟩, hv⟩ := hM1
        exact ⟨j1 + 2, _, seq_exit (hbr j1 (by omega)), hH1, hO1, hm1, ⟨mo, rfl⟩, hv⟩
    | block b =>
      simp only [Stmt.ok] at hs
      cases hcb : Stmt.toCtlL n (0 :: env.map (· + 1)) (rd + 1) b with
      | none => simp [Stmt.toCtl, hcb] at hc
      | some cb =>
      simp [Stmt.toCtl, hcb] at hc; subst hc
      dsimp only [exec] at hx
      cases h1 : exec prog f top b e m with
      | none => rw [h1] at hx; simp at hx
      | some res =>
      obtain ⟨r1, e1, m1⟩ := res
      rw [h1] at hx
      obtain ⟨j1, out1, hj1, hH1, hO1, hm1, hM1⟩ :=
        ih b (k + 1) e m r1 e1 m1 _ (rd + 1) cb mm h1 hs (by simp [hlen]) hcb hh
      -- the block ends normally at `mo`: go on with the rest
      have cont : ∀ mo, (Ctl.block cb).eval sp (j1 + 1) mm = some (.done mo) → out1.mem = mo →
          exec prog f top rest e1 m1 = some (r, e', m') →
          ∃ j out, (Ctl.seq (.block cb) cr).eval sp j mm = some out ∧ Holds sp n e' out.mem ∧
            Only sp n mm out.mem ∧ m' = m ∧ Match sp n env rd r out := by
        intro mo hbd hmo hx'
        obtain ⟨j2, out, hj2, hH, hO, hm, hM⟩ :=
          ih rest k e1 m1 r e' m' env rd cr mo hx' hrest hlen hcr (hmo ▸ hH1)
        exact ⟨j1 + j2 + 2, out,
          seq_done (Ctl.eval_mono sp (j1 + 1) _ mm _ (j1 + j2 + 1) hbd (by omega))
            (Ctl.eval_mono sp j2 cr mo out _ hj2 (by omega)),
          hH, Only.trans (hmo ▸ hO1) hO, hm.trans hm1, hM⟩
      cases r1 with
      | abort => exact absurd hM1 (by simp [Match])
      | done =>
        obtain ⟨mo, rfl⟩ := hM1
        simp only at hx
        exact cont mo (block_done hj1) rfl hx
      | exit d =>
        obtain ⟨hd, mo, rfl⟩ := hM1
        cases d with
        | zero => simp only at hx; exact cont mo (block_exit0 hj1) rfl hx
        | succ d =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl, rfl⟩ := hx
          have hd' : d < env.length := by simp at hd; omega
          have hg : (0 :: env.map (· + 1)).getD (d + 1) 0 = env.getD d 0 + 1 := by
            simp only [List.getD_cons_succ]; exact getD_map_add env d 1 hd'
          rw [hg] at hj1
          exact ⟨j1 + 2, _, seq_exit (block_exitS hj1), hH1, hO1, hm1, hd', mo, rfl⟩
      | ret v =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        obtain ⟨⟨mo, rfl⟩, hv⟩ := hM1
        exact ⟨j1 + 2, _, seq_exit (block_exitS hj1), hH1, hO1, hm1, ⟨mo, rfl⟩, hv⟩
    | loop b =>
      simp only [Stmt.ok] at hs
      cases hcb : Stmt.toCtlL n (0 :: env.map (· + 2)) (rd + 2) b with
      | none => simp [Stmt.toCtl, hcb] at hc
      | some cb =>
      simp [Stmt.toCtl, hcb] at hc; subst hc
      have hcl : Stmt.toCtlL n env rd (.loop b :: rest) = some (.seq (.loop (.block cb)) cr) := by
        rw [Stmt.toCtlL_cons]; simp [Stmt.toCtl, hcb, hcr]
      have hokl : Stmt.okL n k (.loop b :: rest) = true := by simp [Stmt.okL, Stmt.ok, hs, hrest]
      dsimp only [exec] at hx
      cases h1 : exec prog f top b e m with
      | none => rw [h1] at hx; simp at hx
      | some res =>
      obtain ⟨r1, e1, m1⟩ := res
      rw [h1] at hx
      obtain ⟨j1, out1, hj1, hH1, hO1, hm1, hM1⟩ :=
        ih b (k + 1) e m r1 e1 m1 _ (rd + 2) cb mm h1 hs (by simp [hlen]) hcb hh
      -- once round, then the loop's list again (at smaller fuel)
      have again : ∀ mo, (Ctl.block cb).eval sp (j1 + 1) mm = some (.done mo) → out1.mem = mo →
          exec prog f top (.loop b :: rest) e1 m1 = some (r, e', m') →
          ∃ j out, (Ctl.seq (.loop (.block cb)) cr).eval sp j mm = some out ∧
            Holds sp n e' out.mem ∧ Only sp n mm out.mem ∧ m' = m ∧ Match sp n env rd r out := by
        intro mo hround hmo hx'
        obtain ⟨j2, out, hj2, hH, hO, hm, hM⟩ :=
          ih (.loop b :: rest) k e1 m1 r e' m' env rd _ mo hx' hokl hlen hcl (hmo ▸ hH1)
        obtain ⟨j', hj'⟩ := loop_round sp cb cr mm mo (j1 + 1) j2 out hround hj2
        exact ⟨j', out, hj', hH, Only.trans (hmo ▸ hO1) hO, hm.trans hm1, hM⟩
      cases r1 with
      | abort => exact absurd hM1 (by simp [Match])
      | done =>
        obtain ⟨mo, rfl⟩ := hM1
        simp only at hx
        exact again mo (block_done hj1) rfl hx
      | exit d =>
        obtain ⟨hd, mo, rfl⟩ := hM1
        cases d with
        | zero => simp only at hx; exact again mo (block_exit0 hj1) rfl hx
        | succ d =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl, rfl⟩ := hx
          have hd' : d < env.length := by simp at hd; omega
          have hg : (0 :: env.map (· + 2)).getD (d + 1) 0 = env.getD d 0 + 1 + 1 := by
            simp only [List.getD_cons_succ]; rw [getD_map_add env d 2 hd']
          rw [hg] at hj1
          exact ⟨j1 + 3, _, seq_exit (loop_exitS (block_exitS hj1)), hH1, hO1, hm1, hd', mo, rfl⟩
      | ret v =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        obtain ⟨⟨mo, rfl⟩, hv⟩ := hM1
        exact ⟨j1 + 3, _, seq_exit (loop_exitS (block_exitS hj1)), hH1, hO1, hm1, ⟨mo, rfl⟩, hv⟩

/-- **A call-free function of the fragment.** If its body returns `v`, the body's `Ctl` (the
function's outer block) ends normally from any memory whose frame holds the locals, with `v` in
the result slot and only frame slots changed. -/
theorem fn_ctl_ok (prog : Program) (fn : Fn) (top : Nat) (sp : Word) (hf : Fits sp fn.locals)
    (fuel : Nat) (e : Nat → Word) (m : Nat → Half) (v : Word) (e' : Nat → Word) (m' : Nat → Half)
    (hx : exec prog fuel top fn.body e m = some (.ret v, e', m'))
    (hok : Stmt.okL fn.locals 0 fn.body = true) (c : Ctl) (hc : fn.toCtl = some c)
    (mm : Nat → Half) (hh : Holds sp fn.locals e mm) :
    ∃ j m1, c.eval sp j mm = some (.done m1) ∧ readWord m1 (slotH sp fn.locals) = v ∧
      Only sp fn.locals mm m1 := by
  cases hb : Stmt.toCtlL fn.locals [] 0 fn.body with
  | none => simp [Fn.toCtl, hb] at hc
  | some cb =>
  simp [Fn.toCtl, hb] at hc; subst hc
  obtain ⟨j, out, hj, _, hO, _, hM⟩ :=
    toCtl_ok prog top sp fn.locals hf fuel fn.body 0 e m (.ret v) e' m' [] 0 cb mm hx hok rfl hb hh
  obtain ⟨⟨mo, rfl⟩, hv⟩ := hM
  exact ⟨j + 1, mo, by simp [Ctl.eval, hj], hv, hO⟩

/-! ## The driver's code is `ctlFunction` of the translation (layer 1)

`Stmt.code` (the driver) and `ctlCode` of `Stmt.toCtl` give the same ops, when the exit targets
correspond: the driver's `exits` (MIR's exit indices) are `Ctl`'s `cexits` at the remapped
indices `env`, and `Ctl`'s exit `rd` is the driver's `retAt`. -/

/-- The driver's exit targets seen through `env`. -/
def ExitsAgree (exits cexits env : List Nat) : Prop :=
  ∀ d, d < exits.length → cexits.getD (env.getD d 0) 0 = exits.getD d 0

theorem ExitsAgree.block {exits cexits env : List Nat} (h : ExitsAgree exits cexits env)
    (hl : env.length = exits.length) (x : Nat) :
    ExitsAgree (x :: exits) (x :: cexits) (0 :: env.map (· + 1)) := by
  intro d hd
  cases d with
  | zero => rfl
  | succ d =>
    have hd' : d < exits.length := by simp at hd; omega
    simp only [List.getD_cons_succ]
    rw [getD_map_add env d 1 (by omega)]
    simpa [List.getD_cons_succ] using h d hd'

theorem ExitsAgree.loop {exits cexits env : List Nat} (h : ExitsAgree exits cexits env)
    (hl : env.length = exits.length) (x y : Nat) :
    ExitsAgree (x :: exits) (x :: y :: cexits) (0 :: env.map (· + 2)) := by
  intro d hd
  cases d with
  | zero => rfl
  | succ d =>
    have hd' : d < exits.length := by simp at hd; omega
    simp only [List.getD_cons_succ]
    rw [getD_map_add env d 2 (by omega)]
    simpa [List.getD_cons_succ] using h d hd'

mutual
theorem Stmt.code_eq (c : Ctx) (n : Nat) (s : Stmt) : ∀ (k : Nat) (at_ : Nat)
    (exits cexits env : List Nat) (rd : Nat) (cs : Ctl),
    Stmt.ok n k s = true → exits.length = k → env.length = k → ExitsAgree exits cexits env →
    cexits.getD rd 0 = c.retAt → c.retSlot = n → Stmt.toCtl n env rd s = some cs →
    Stmt.code c at_ exits s = ctlCode at_ cexits cs := by
  intro k at_ exits cexits env rd cs hok hk hl hx hrd hn hc
  match s with
  | .assign l rv =>
    simp [Stmt.toCtl] at hc; subst hc; rfl
  | .store w p v =>
    simp [Stmt.toCtl] at hc; subst hc; rfl
  | .call .. => simp [Stmt.toCtl] at hc
  | .abort => simp [Stmt.toCtl] at hc
  | .exit d =>
    simp [Stmt.toCtl] at hc; subst hc
    simp only [Stmt.ok, decide_eq_true_eq] at hok
    show [Op.jmp (exits.getD d 0), .nop, .nop] = [Op.jmp (cexits.getD (env.getD d 0) 0), .nop, .nop]
    rw [hx d (by omega)]
  | .ret o =>
    simp [Stmt.toCtl] at hc; subst hc
    show cmdCode (setLocal c.retSlot o.expr) ++ [Op.jmp c.retAt, .nop, .nop] =
      cmdCode (setLocal n o.expr) ++ [Op.jmp (cexits.getD rd 0), .nop, .nop]
    rw [hn, hrd]
  | .cond o a b =>
    simp only [Stmt.ok, Bool.and_eq_true] at hok
    cases hca : Stmt.toCtlL n env rd a with
    | none => simp [Stmt.toCtl, hca] at hc
    | some ca =>
    cases hcb : Stmt.toCtlL n env rd b with
    | none => simp [Stmt.toCtl, hca, hcb] at hc
    | some cb =>
    simp [Stmt.toCtl, hca, hcb] at hc; subst hc
    have ea := fun at' => Stmt.codeL_eq c n a k at' exits cexits env rd ca hok.1.2 hk hl hx hrd hn hca
    have eb := fun at' => Stmt.codeL_eq c n b k at' exits cexits env rd cb hok.2 hk hl hx hrd hn hcb
    simp only [Stmt.code, ctlCode, ea, eb, ctlCode_length]
  | .block b =>
    simp only [Stmt.ok] at hok
    cases hcb : Stmt.toCtlL n (0 :: env.map (· + 1)) (rd + 1) b with
    | none => simp [Stmt.toCtl, hcb] at hc
    | some cb =>
    simp [Stmt.toCtl, hcb] at hc; subst hc
    have e := fun at' x => Stmt.codeL_eq c n b (k + 1) at' (x :: exits) (x :: cexits)
      (0 :: env.map (· + 1)) (rd + 1) cb hok (by simp [hk]) (by simp [hl])
      (hx.block (by omega) x) (by simpa using hrd) hn hcb
    simp only [Stmt.code, ctlCode]
    rw [e at_ 0, ctlCode_length, e at_ (at_ + cb.len)]
  | .loop b =>
    simp only [Stmt.ok] at hok
    cases hcb : Stmt.toCtlL n (0 :: env.map (· + 2)) (rd + 2) b with
    | none => simp [Stmt.toCtl, hcb] at hc
    | some cb =>
    simp [Stmt.toCtl, hcb] at hc; subst hc
    have e := fun at' x y => Stmt.codeL_eq c n b (k + 1) at' (x :: exits) (x :: y :: cexits)
      (0 :: env.map (· + 2)) (rd + 2) cb hok (by simp [hk]) (by simp [hl])
      (hx.loop (by omega) x y) (by simpa using hrd) hn hcb
    simp only [Stmt.code, ctlCode, Ctl.len]
    rw [e at_ 0 0, ctlCode_length, e at_ (at_ + cb.len) (at_ + cb.len + 3)]
theorem Stmt.codeL_eq (c : Ctx) (n : Nat) (ss : List Stmt) : ∀ (k : Nat) (at_ : Nat)
    (exits cexits env : List Nat) (rd : Nat) (cs : Ctl),
    Stmt.okL n k ss = true → exits.length = k → env.length = k → ExitsAgree exits cexits env →
    cexits.getD rd 0 = c.retAt → c.retSlot = n → Stmt.toCtlL n env rd ss = some cs →
    Stmt.codeL c at_ exits ss = ctlCode at_ cexits cs := by
  intro k at_ exits cexits env rd cs hok hk hl hx hrd hn hc
  match ss with
  | [] => simp only [Stmt.toCtlL, Option.some.injEq] at hc; subst hc; rfl
  | s :: r =>
    simp only [Stmt.okL, Bool.and_eq_true] at hok
    rw [Stmt.toCtlL_cons] at hc
    cases h1 : Stmt.toCtl n env rd s with
    | none => simp [h1] at hc
    | some c1 =>
    cases h2 : Stmt.toCtlL n env rd r with
    | none => simp [h1, h2] at hc
    | some c2 =>
    simp only [h1, h2, Option.bind_some, Option.some.injEq] at hc; subst hc
    have e1 := Stmt.code_eq c n s k at_ exits cexits env rd c1 hok.1 hk hl hx hrd hn h1
    simp only [Stmt.codeL, ctlCode, e1, ctlCode_length,
      Stmt.codeL_eq c n r k _ exits cexits env rd c2 hok.2 hk hl hx hrd hn h2]
end

/-- **Layer 1.** The driver's code of a function of the fragment with at most six parameters is
`checkedFunction` of its translation (the stack check, then `ctlFunction`), with the result slot
as the result. -/
theorem Fn.code_eq (l : Link) (fnAt : String → Nat) (f : Fn) (at_ panicAt : Nat) (lim : Word)
    (ovf : Nat) (ck : Bool) (c : Ctl)
    (hp : f.params ≤ 6) (hok : Stmt.okL f.locals 0 f.body = true) (hc : f.toCtl = some c) :
    f.code l fnAt at_ panicAt lim ovf ck =
      checkedFunction l f.frame at_ lim ovf c (Operand.loc f.locals).expr ck f.maxA := by
  cases hb : Stmt.toCtlL f.locals [] 0 f.body with
  | none => simp [Fn.toCtl, hb] at hc
  | some cb =>
  simp [Fn.toCtl, hb] at hc; subst hc
  have hx : ExitsAgree [] [] [] := fun d hd => by simp at hd
  have e : ∀ (ctx : Ctx) (at' : Nat), ctx.retSlot = f.locals →
      Stmt.codeL ctx at' [] f.body = ctlCode at' [ctx.retAt] cb := fun ctx at' hn =>
    Stmt.codeL_eq ctx f.locals f.body 0 at' [] [ctx.retAt] [] 0 cb hok rfl rfl
      (fun d hd => by simp at hd) rfl hn hb
  have hcopies : (List.range (f.params - 6)).flatMap (fun j =>
      cmdCode (setLocal (6 + j) (stackParam f.frame j))) = [] := by
    rw [show f.params - 6 = 0 by omega]; rfl
  simp only [Fn.code, hcopies, List.append_nil, checkedFunction, ctlFunction, ctlCode,
    List.append_assoc]
  rw [e _ _ rfl, e _ _ rfl, ctlCode_length]

/-! ## A call of a function of the fragment, on the machine -/

/-- The parameters the prologue stores: slot `i < p` holds `g i`, the others what they held. -/
theorem paramMem_slot (m : Nat → Half) (sp : Word) (g : G → Word) (n : Nat) (hf : Fits sp n) :
    ∀ p, p ≤ n → ∀ i, i ≤ n →
      readWord (paramMem m sp g p) (slotH sp i) = if i < p then g (wr i) else readWord m (slotH sp i) := by
  intro p
  induction p with
  | zero => intro _ i _; simp [paramMem]
  | succ p ih =>
    intro hp i hi
    simp only [paramMem]
    have hsl : sp.toNat - 2 * (p + 2) = slotH sp p := rfl
    rw [hsl]
    by_cases hip : i = p
    · subst hip; rw [readWord_writeWord]; simp
    · rw [readWord_writeWord_ne _ _ _ _ (slot_ne sp p i (Ne.symm hip) (by have := hf.le; omega)
        (by have := hf.le; omega)), ih (by omega) i hi]
      by_cases h : i < p
      · simp [h, show i < p + 1 by omega]
      · simp [h, show ¬ i < p + 1 by omega]

theorem paramMem_only (m : Nat → Half) (sp : Word) (g : G → Word) (n : Nat) :
    ∀ p, p ≤ n → Only sp n m (paramMem m sp g p) := by
  intro p
  induction p with
  | zero => intro _; exact Only.refl sp n m
  | succ p ih =>
    intro hp
    exact Only.trans (ih (by omega)) (Only.write sp n _ p (by omega) _)

/-- **A call of a function of the fragment.** `f` (at most six parameters, a leaf, in the
fragment) is placed at `F` as the driver compiles it, stack check included, and `mv g7, c+4; jmp F; nop; nop` at `c`.
Its locals start as the arguments `g0`… and, above them, whatever its frame holds (`e0`). If
`Mir.exec` runs its body from `e0` to `ret v`, the machine run from a quiet state at `c` comes back
to `c + 4` with `v` in `g0`; memory differs from the caller's only in the callee's frame slots,
and `sp`, the return stack, `g8`–`g11` and the address registers but `a10` are as before. -/
theorem fn_call_soft_ok (prog : Array Op) (F c : Nat) (f : Fn) (fnAt : String → Nat)
    (panicAt : Nat) (cb : Ctl) (hp : f.params ≤ 6) (hpl : f.params ≤ f.locals)
    (hok : Stmt.okL f.locals 0 f.body = true) (hcb : f.toCtl = some cb) (hleaf : f.frame.leaf = true)
    (hneed : cb.need ≤ 7)
    (lim : Word) (ovf : Nat) (ck : Bool)
    (hF : Placed prog F (f.code .soft fnAt F panicAt lim ovf ck)) (hC : Placed prog c (callOps .soft c F))
    (hc4 : c + 4 < 2 ^ 32)
    (s : St) (hc : s.pc = c) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hfit : Fits (s.sp + BitVec.ofNat 32 f.frame.size) f.locals)
    (hchk : (lim - BitVec.ofNat 32 (f.frame.size + f.maxA)).ult s.sp = false)
    (hlim : f.frame.size + f.maxA ≤ lim.toNat ∧ lim.toNat < 2 ^ 19) (hbase : spMax ≤ s.sp.toNat)
    (mprog : Program) (fuel top : Nat) (m : Nat → Half) (v : Word) (e' : Nat → Word)
    (m' : Nat → Half)
    (hx : exec mprog fuel top f.body
      (fun i => if i < f.params then s.g (wr i) else
        readWord s.mem (slotH (s.sp + BitVec.ofNat 32 f.frame.size) i)) m = some (.ret v, e', m')) :
    ∃ k t, (∀ fu, Backend.run prog (k + fu) s = Backend.run prog fu t) ∧
      t.pc = c + 4 ∧ t.rs = s.rs ∧ t.sp = s.sp ∧ t.g (wr 0) = v ∧
      Only (s.sp + BitVec.ofNat 32 f.frame.size) f.locals s.mem t.mem ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ (∀ x, x ≠ ta → t.a x = s.a x) ∧
      t.Quiet ∧ t.jump = none ∧ t.trap = false := by
  let spF := s.sp + BitVec.ofNat 32 f.frame.size
  let g' := upd s.g linkReg (BitVec.ofNat 32 (c + 4))
  have hsave : savesLink .soft f.frame = false := by simp [savesLink, hleaf]
  have hparams : f.frame.params = f.params := by simp [Fn.frame]; omega
  let mm0 := entryMem false s.mem spF g' f.params
  have hmm0 : entryMem (savesLink .soft f.frame) s.mem spF g' f.frame.params = mm0 := by
    rw [hsave, hparams]
  -- the frame holds the starting locals
  have hh : Holds spF f.locals (fun i => if i < f.params then s.g (wr i) else
      readWord s.mem (slotH spF i)) mm0 := by
    intro i hi
    show readWord (paramMem s.mem spF g' f.params) (slotH spF i) = _
    rw [paramMem_slot s.mem spF g' f.locals hfit f.params hpl i (by omega)]
    by_cases h : i < f.params
    · have : wr i ≠ linkReg := by
        intro e; have := congrArg Fin.val e; simp [wr, linkReg] at this; omega
      simp [h, g', upd, this]
    · simp [h]
  obtain ⟨j, m1, hje, hv, hO⟩ :=
    fn_ctl_ok mprog f top spF hfit fuel _ m v e' m' hx hok cb hcb mm0 hh
  have hres : (Operand.loc f.locals).expr.eval spF m1 = some v := by
    simp only [Operand.expr, Expr.eval, Option.map_some, loadValue]
    rw [frame_half spF f.locals hfit.lt (by have := hfit.le; omega)]
    exact congrArg some hv
  have hcode := Fn.code_eq .soft fnAt f F panicAt lim ovf ck cb hp hok hcb
  rw [hcode] at hF
  obtain ⟨k, t, hrun, hpc, hrs, hsp, hm, hv0, hg, ha, hqt, hjt, htt⟩ :=
    call_ctl_checked_soft_ok prog F c f.frame lim ovf ck cb (Operand.loc f.locals).expr j (by omega)
      (by simp [Operand.expr, Expr.need]) (Nat.min_le_right _ _)
      (fun _ => ⟨hneed, by simp [Operand.expr, Expr.need]⟩) hF hC hc4 s hc hq hj ht hchk hlim hbase
      m1 v (by rw [hmm0]; exact hje)
      (fun h => by rw [hleaf] at h; cases h) hres
  refine ⟨k, t, hrun, hpc, hrs, hsp, hv0, ?_, hg, ha, hqt, hjt, htt⟩
  rw [hm]
  exact Only.trans (paramMem_only s.mem spF g' f.locals f.params hpl) hO

end Vspa.Backend.Mir
