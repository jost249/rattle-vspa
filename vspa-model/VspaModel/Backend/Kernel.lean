/-
Rattle code calling a proved kernel (docs/BACKEND.md).

A vector kernel is a leaf `asm fn` that the backend calls with `jsr` (`callC`, args per §4.1).
The scalar model (`Scalar.lean`) does not run it: `jsrExt` stops the run. What the call does is
given by the kernel's contract, a `KernelSpec` proved on the machine model
(`VspaModel/Proofs/Kernel.lean`). This file is the bridge:

* `St.kview`: the caller's view of a scalar state (the `a`/`g` registers by index, DMEM by word:
  word `w` is the two half-words `2w`, `2w+1`), and `Stands m s`: the machine state `m` at the
  kernel's entry shows exactly that view;
* `St.afterKernel`: the scalar state after the return, built from the kernel's final view;
* `kernel_step`: for every kernel that meets its spec (`k.Holds`), the call from a quiet scalar
  state returns (`run … = .ok t`), `post` holds between the two views, every register outside the
  clobber lists (so `g8`–`g11`, `a12`–`a19`) is kept, and `sp`, the return stack and the
  control state are as at the call. The machine model has no `sp` and no return stack (no machine
  instruction reads or writes them), so keeping them is the stated effect of the step;
  memory is whatever `post` says (for `pf_sum_lo2_sx`: unchanged);
* `sumLo2_step` / `callSumLo2_ok`: the first callee, `pf_sum_lo2_sx`, at the scalar level, and a
  whole Rattle call `home = pf_sum_lo2_sx(e)` from argument to stored result.

`sumLo2Eff` is the same effect as a function, for the Lean runs of the ISS test
(`Backend/Test.lean`); `sumLo2Eff_ok` ties it to the contract.
-/
import VspaModel.Backend.CommandsProofs
import VspaModel.Proofs.Kernel
import Std.Tactic.BVDecide

namespace Vspa.Backend

open Vspa.Proofs

/-! ## Views -/

/-- What a kernel sees of a scalar state: `a0`–`a19`, `g0`–`g11` (0 above), DMEM by word. -/
def St.kview (s : St) : View where
  a i := if h : i < 20 then s.a ⟨i, h⟩ else 0#32
  g i := if h : i < 12 then s.g ⟨i, h⟩ else 0#32
  mem w := readWord s.mem (2 * w)
  memU _ := false

/-- The machine state `m` at a kernel's entry stands for the scalar state `s`: registers and
memory agree. The scalar model has no unknown words, so the machine's unknown flags are free;
a kernel sees them through `{ s.kview with memU := m.view.memU }`. -/
def Stands (m : Vspa.Machine.St) (s : St) : Prop := { m.view with memU := fun _ => false } = s.kview

/-- Half-word memory from word memory (low half at the even address). -/
def halves (mem : Nat → Word) : Nat → Half := fun h =>
  if h % 2 = 0 then (mem (h / 2)).extractLsb' 0 16 else (mem (h / 2)).extractLsb' 16 16

theorem lo_append (x y : BitVec 16) : (x ++ y).extractLsb' 0 16 = y := by bv_decide
theorem hi_append (x y : BitVec 16) : (x ++ y).extractLsb' 16 16 = x := by bv_decide
theorem append_halves (x : BitVec 32) : x.extractLsb' 16 16 ++ x.extractLsb' 0 16 = x := by bv_decide

theorem readWord_halves (mem : Nat → Word) (w : Nat) : readWord (halves mem) (2 * w) = mem w := by
  have h1 : 2 * w - 2 * w % 2 = 2 * w := by omega
  have h2 : (2 * w + 1) % 2 = 1 := by omega
  have h3 : (2 * w + 1) / 2 = w := by omega
  have h4 : 2 * w % 2 = 0 := by omega
  have h5 : 2 * w / 2 = w := by omega
  unfold readWord
  rw [h1]
  simp only [halves, h2, h3, h4, h5, if_true, show ¬ (1 = 0) by omega, if_false]
  exact append_halves _

theorem halves_readWord (m : Nat → Half) : halves (fun w => readWord m (2 * w)) = m := by
  funext h
  simp only [halves, readWord]
  have e : 2 * (h / 2) - 2 * (h / 2) % 2 = 2 * (h / 2) := by omega
  rw [e]
  split
  · rw [lo_append]; congr 1; omega
  · rw [hi_append]; congr 1; omega

/-- The scalar state after the kernel returns with the view `w`: registers and DMEM from `w`,
the flags `fl` (a kernel may compare: the caller must not rely on them), nothing in flight;
`sp`, the return stack and the control state (`pc`, `jump`, `trap`) as at the call. -/
def St.afterKernel (s : St) (w : View) (fl : Word × FlagY) : St :=
  { s with a := fun i => w.a i.val, g := fun i => w.g i.val, mem := halves w.mem,
           flags := fl, flagsP := none, pending := [] }

/-! ## The step -/

/-- **A kernel call at the scalar level.** For a kernel that meets its spec, from a machine state
that stands for the scalar state `s` and meets `pre`: the kernel returns, `post` holds, and the
scalar state after it keeps every register outside the clobber lists (in particular the
callee-saved `g8`–`g11`, `a12`–`a19`), `sp`, the return stack and the control state. -/
theorem kernel_step (k : KernelSpec) (hk : k.Holds) (p : Vspa.Machine.MProg)
    (hp : (p.code, p.labels, p.loopEnd) = (k.code, k.labels, k.loopEnd))
    (s : St) (m : Vspa.Machine.St) (hm : Fresh m) (hidle : k.idle = true → AuReady m)
    (hs : Stands m s) (hpre : k.pre { s.kview with memU := m.view.memU }) :
    ∃ t, Vspa.Machine.run p k.entry m = .ok t ∧ k.post { s.kview with memU := m.view.memU } t.view ∧
      ∀ fl : Word × FlagY,
        (s.afterKernel t.view fl).kview.mem = t.view.mem ∧
        (∀ i : A, (s.afterKernel t.view fl).a i = t.view.a i.val) ∧
        (∀ i : G, (s.afterKernel t.view fl).g i = t.view.g i.val) ∧
        (∀ i : A, i.val ∉ k.clobA → (s.afterKernel t.view fl).a i = s.a i) ∧
        (∀ i : G, i.val ∉ k.clobG → (s.afterKernel t.view fl).g i = s.g i) ∧
        (∀ i : A, 12 ≤ i.val → (s.afterKernel t.view fl).a i = s.a i) ∧
        (∀ i : G, 8 ≤ i.val → (s.afterKernel t.view fl).g i = s.g i) ∧
        (s.afterKernel t.view fl).sp = s.sp ∧ (s.afterKernel t.view fl).rs = s.rs ∧
        Keeps s (s.afterKernel t.view fl) ∧ (s.afterKernel t.view fl).Quiet := by
  have e : m.view = { s.kview with memU := m.view.memU } := by rw [← hs]
  have hsa : m.view.a = s.kview.a := by unfold Stands at hs; have h := congrArg View.a hs; exact h
  have hsg : m.view.g = s.kview.g := by unfold Stands at hs; have h := congrArg View.g hs; exact h
  obtain ⟨t, hrun, hpost, ha, hg, -⟩ := hk p hp m hm hidle (by rw [e]; exact hpre)
  rw [e] at hpost
  obtain ⟨hka, hkg⟩ := KernelSpec.keeps ha hg
  have hc := k.clob_ok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  have keepA : ∀ i : A, i.val ∉ k.clobA → t.view.a i.val = s.a i := by
    intro i hi
    rw [hka i.val i.isLt hi, hsa]
    simp [St.kview, i.isLt]
  have keepG : ∀ i : G, i.val ∉ k.clobG → t.view.g i.val = s.g i := by
    intro i hi
    rw [hkg i.val i.isLt hi, hsg]
    simp [St.kview, i.isLt]
  refine ⟨t, hrun, hpost, fun fl => ⟨?_, fun _ => rfl, fun _ => rfl, keepA, keepG,
    fun i hi => keepA i ?_, fun i hi => keepG i ?_, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩⟩
  · funext w; exact readWord_halves _ _
  · intro hm'; have := hc.1 _ hm'; omega
  · intro hm'; have := hc.2 _ hm'; omega

/-! ## `pf_sum_lo2_sx` -/

/-- **`pf_sum_lo2_sx` at the scalar level.** With `a0` an even half-word address: `g0` gets the
spec over the 32 words from `a0`, memory is unchanged, only `a0` and `g0 g1 g3 g4 g6` change. -/
theorem sumLo2_step (p : Vspa.Machine.MProg)
    (hp : (p.code, p.labels, p.loopEnd) =
      (sumLo2Kernel.code, sumLo2Kernel.labels, sumLo2Kernel.loopEnd))
    (s : St) (m : Vspa.Machine.St) (hm : Fresh m) (hs : Stands m s)
    (ha : (s.a 0).toNat % 2 = 0) (hb : (s.a 0).toNat + 64 ≤ 2 ^ 32) :
    ∃ t, Vspa.Machine.run p sumLo2Kernel.entry m = .ok t ∧ ∀ fl : Word × FlagY,
      (s.afterKernel t.view fl).g 0 =
        sumLo2Spec (fun i => readWord s.mem ((s.a 0).toNat + 2 * i)) ∧
      (s.afterKernel t.view fl).mem = s.mem ∧
      (∀ i : A, i ≠ 0 → (s.afterKernel t.view fl).a i = s.a i) ∧
      (∀ i : G, i.val ∉ sumLo2ClobG → (s.afterKernel t.view fl).g i = s.g i) ∧
      (s.afterKernel t.view fl).sp = s.sp ∧ (s.afterKernel t.view fl).rs = s.rs ∧
      Keeps s (s.afterKernel t.view fl) ∧ (s.afterKernel t.view fl).Quiet := by
  have ha0 : s.kview.a 0 = s.a 0 := by simp [St.kview]
  obtain ⟨t, hrun, ⟨hg0, hmem, -⟩, hstep⟩ :=
    kernel_step sumLo2Kernel sumLo2Kernel_holds p hp s m hm (fun h => absurd h (by decide)) hs
      (by show (s.kview.a 0).toNat % 2 = 0 ∧ (s.kview.a 0).toNat + 64 ≤ 2 ^ 32
          rw [ha0]; exact ⟨ha, hb⟩)
  dsimp only at hg0 hmem
  refine ⟨t, hrun, fun fl => ?_⟩
  obtain ⟨_, _, hgk, haK, hgK, _, _, hsp, hrs, hkeep, hq⟩ := hstep fl
  refine ⟨?_, ?_, fun i hi => haK i ?_, hgK, hsp, hrs, hkeep, hq⟩
  · rw [hgk 0]
    show t.view.g 0 = _
    rw [hg0, ha0]
    apply congrArg sumLo2Spec; funext i
    show readWord s.mem (2 * ((s.a 0).toNat / 2 + i)) = _
    exact congrArg _ (by omega)
  · show halves t.view.mem = s.mem
    rw [hmem]; exact halves_readWord s.mem
  · intro h; exact hi (Fin.ext (List.mem_singleton.mp h))

/-! ## The call construct -/

/-- The symbol `callC` takes (the assembler adds the `_`). -/
def kernelSym (k : KernelSpec) : String := String.ofList (k.entry.toList.drop 1)

/-- **Rattle → kernel**: `home = k(args)`, a `jsr` to the kernel's `asm fn` with the arguments
per §4.1 (pointers as Rattle byte addresses, converted to half-word addresses in `a0`…). It is
the C call (`callC`): a kernel is a C-callable leaf that keeps the callee-saved registers. -/
def callKernel (k : KernelSpec) (args : List (CArg × Expr)) (home : Expr) : List Op :=
  callC (kernelSym k) args home

/-- The code before the `jsr` of a one-pointer call. -/
def kpre (e : Expr) : List Op := into e 0 ++ [.alui .sr (wr 0) (wr 0) 1#32, .toA 0 (wr 0)]

/-- The code after the `jsr` and its two delay slots: the result into `home`. -/
def kpost (home : Expr) : List Op :=
  into home 1 ++ selStore .bits32 (wr 1) (wr 0) (wr 2) (wr 3) (wr 4) ta

theorem callKernel_ptr (k : KernelSpec) (e home : Expr) :
    callKernel k [(.ptr, e)] home = kpre e ++ [.jsrExt (kernelSym k), .nop, .nop] ++ kpost home := by
  simp [callKernel, callC, kpre, kpost, passStack, passArgs, pushSp, popSp,
    show (CArg.ptr == CArg.int) = false from rfl, show (CArg.ptr == CArg.ptr) = true from rfl]

theorem kpre_ok (e : Expr) (he : e.need ≤ 8) (s : St) (hq : s.Quiet) (hok : SpOk s.sp) (q : Word)
    (hv : e.eval s.sp s.mem = some q) :
    (runOps (kpre e) s).a 0 = q >>> 1 ∧ (runOps (kpre e) s).Quiet ∧
      (runOps (kpre e) s).mem = s.mem ∧ (runOps (kpre e) s).sp = s.sp ∧ Keeps s (runOps (kpre e) s) ∧
      (∀ j : G, 8 ≤ j.val → (runOps (kpre e) s).g j = s.g j) ∧
      (∀ x : A, x ≠ 0 → x ≠ ta → (runOps (kpre e) s).a x = s.a x) := by
  obtain ⟨hv0, hq0⟩ := into_ok e 0 (by omega) s hq hok q hv
  obtain ⟨hfg, hfm, hfsp, hfa, hfk⟩ := into_frame e 0 (by omega) s hq
  generalize hs1 : runOps (into e 0) s = s1 at hv0 hq0 hfg hfm hfsp hfa hfk
  obtain ⟨hp, hf⟩ := hq0
  have hrun : runOps (kpre e) s =
      { s1 with g := upd s1.g (wr 0) (s1.g (wr 0) >>> 1), a := upd s1.a 0 (s1.g (wr 0) >>> 1) } := by
    simp only [kpre, runOps_append, hs1]
    simp [runOps, step, exec, age, St.write, upd, hp, hf, Alu.eval, Alu.latency]
  rw [hrun]
  refine ⟨by simp [upd, hv0], ⟨hp, hf⟩, hfm, hfsp, ⟨hfk.rs, hfk.pc, hfk.jump, hfk.trap, hfk.lc⟩,
    fun j hj => ?_, fun x h0 hx => ?_⟩
  · have hne : j ≠ wr 0 := by intro h; subst h; simp [wr] at hj
    simp only [upd, if_neg hne]
    exact hfg j (Or.inr (by omega))
  · simp only [upd, if_neg h0]; exact hfa x hx

theorem kpost_ok (home : Expr) (hh : home.need ≤ 7) (s : St) (hq : s.Quiet) (hok : SpOk s.sp)
    (d : Word)
    (hd : home.eval s.sp s.mem = some d) :
    (runOps (kpost home) s).mem = storeEffect s.mem .bits32 d (s.g (wr 0)) ∧
      (runOps (kpost home) s).Quiet ∧ (runOps (kpost home) s).sp = s.sp ∧
      Keeps s (runOps (kpost home) s) ∧
      (∀ j : G, 8 ≤ j.val → (runOps (kpost home) s).g j = s.g j) ∧
      (∀ x : A, x ≠ ta → (runOps (kpost home) s).a x = s.a x) := by
  obtain ⟨hv1, hq1⟩ := into_ok home 1 (by omega) s hq hok d hd
  obtain ⟨hfg, hfm, hfsp, hfa, hfk⟩ := into_frame home 1 (by omega) s hq
  generalize hs1 : runOps (into home 1) s = s1 at hv1 hq1 hfg hfm hfsp hfa hfk
  have h0 : s1.g (wr 0) = s.g (wr 0) := hfg (wr 0) (Or.inl (by simp [wr]))
  have hin := selStore_in .bits32 (wr 1) (wr 0) (wr 2) (wr 3) (wr 4) ta
  have hstr : ∀ op ∈ selStore .bits32 (wr 1) (wr 0) (wr 2) (wr 3) (wr 4) ta, op.straight :=
    fun op hop => (hin op hop).1
  simp only [kpost, runOps_append, hs1]
  refine ⟨?_, selStore_quiet _ _ _ _ _ _ _ _ hq1, ?_, hfk.trans (runOps_keeps _ _ hstr),
    fun j hj => ?_, fun x hx => ?_⟩
  · show (runOps (selStore .bits32 (wr 1) (wr 0) (wr 2) (wr 2) (wr 2) ta) s1).mem = _
    rw [store32_ok _ _ _ _ _ hq1 (wr_ne 2 0 (by omega) (by omega) (by omega)), hv1, h0, hfm]
    rfl
  · rw [runOps_sp _ _ (fun op hop => ⟨(hin op hop).1, (hin op hop).2.1⟩), hfsp]
  · rw [runOps_g _ _ _ (fun op hop => ⟨(hin op hop).1, fun hd' => ?_⟩) (quiet_nopend hq1 j)]
    · exact hfg j (Or.inr (by omega))
    · rcases (hin op hop).2.2.2 j hd' with h | h | h <;> subst h <;> revert hj <;> decide
  · rw [runOps_a _ _ _ (fun op hop => ⟨(hin op hop).1, fun hd' => hx ((hin op hop).2.2.1 x hd')⟩)]
    exact hfa x hx

/-- **`home = pf_sum_lo2_sx(e)` from Rattle.** `e` is a word-aligned byte address (`q`), `home`
the byte address `d` of the result. The code before the `jsr` leaves `a0 = q/2` (half-words) and
nothing in flight; for every program holding the kernel's text and every machine state that
stands for that scalar state, the kernel returns, and the code after the call stores at `d` the
spec over the 32 words from `q`. Memory is otherwise as before; `sp`, the return stack and the
callee-saved `g8`–`g11`, `a12`–`a19` are kept. -/
theorem callSumLo2_ok (e home : Expr) (he : e.need ≤ 8) (hh : home.need ≤ 7)
    (s : St) (hq : s.Quiet) (hok : SpOk s.sp) (q d : Word) (hv : e.eval s.sp s.mem = some q)
    (hal : q.toNat % 4 = 0)
    (hd : home.eval s.sp s.mem = some d) :
    (runOps (kpre e) s).a 0 = q >>> 1 ∧ (runOps (kpre e) s).Quiet ∧
    ∀ p : Vspa.Machine.MProg,
      (p.code, p.labels, p.loopEnd) = (sumLo2Kernel.code, sumLo2Kernel.labels, sumLo2Kernel.loopEnd) →
    ∀ m : Vspa.Machine.St, Fresh m → Stands m (runOps (kpre e) s) →
    ∃ t, Vspa.Machine.run p sumLo2Kernel.entry m = .ok t ∧ ∀ fl : Word × FlagY,
      (runOps (kpost home) ((runOps (kpre e) s).afterKernel t.view fl)).mem =
        storeEffect s.mem .bits32 d (sumLo2Spec (fun i => readWord s.mem (q.toNat / 2 + 2 * i))) ∧
      (runOps (kpost home) ((runOps (kpre e) s).afterKernel t.view fl)).sp = s.sp ∧
      (runOps (kpost home) ((runOps (kpre e) s).afterKernel t.view fl)).rs = s.rs ∧
      (runOps (kpost home) ((runOps (kpre e) s).afterKernel t.view fl)).Quiet ∧
      (∀ j : G, 8 ≤ j.val →
        (runOps (kpost home) ((runOps (kpre e) s).afterKernel t.view fl)).g j = s.g j) ∧
      (∀ x : A, 12 ≤ x.val →
        (runOps (kpost home) ((runOps (kpre e) s).afterKernel t.view fl)).a x = s.a x) := by
  obtain ⟨ha0, hq1, hm1, hsp1, hk1, hg1, haa1⟩ := kpre_ok e he s hq hok q hv
  generalize hs1 : runOps (kpre e) s = s1 at ha0 hq1 hm1 hsp1 hk1 hg1 haa1
  refine ⟨ha0, hq1, fun p hp m hm hs => ?_⟩
  have hq2 : (q >>> 1).toNat = q.toNat / 2 := by simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlt := q.isLt
  obtain ⟨t, hrun, hstep⟩ := sumLo2_step p hp s1 m hm hs
    (by rw [ha0, hq2]; omega) (by rw [ha0, hq2]; omega)
  refine ⟨t, hrun, fun fl => ?_⟩
  obtain ⟨hg0, hmem, haK, hgK, hsp, hrs, hkeep, hq2'⟩ := hstep fl
  generalize hs2 : s1.afterKernel t.view fl = s2 at hg0 hmem haK hgK hsp hrs hkeep hq2'
  have hd2 : home.eval s2.sp s2.mem = some d := by rw [hsp, hmem, hsp1, hm1]; exact hd
  obtain ⟨pm, pq, psp, pk, pg, pa⟩ := kpost_ok home hh s2 hq2'
    (by rw [hsp, hsp1]; exact hok) d hd2
  refine ⟨?_, psp.trans (hsp.trans hsp1), pk.rs.trans (hrs.trans hk1.rs), pq, fun j hj => ?_,
    fun x hx => ?_⟩
  · rw [pm, hmem, hm1]
    apply congrArg (storeEffect s.mem .bits32 d)
    show s2.g 0 = _
    rw [hg0, ha0, hm1, hq2]
  · rw [pg j hj, hgK j (by simp [sumLo2ClobG]; omega), hg1 j hj]
  · have h0 : x ≠ 0 := by intro h; subst h; simp at hx
    have hta : x ≠ ta := by intro h; subst h; revert hx; decide
    rw [pa x hta, haK x h0, haa1 x h0 hta]

/-! ## The effect as a function, for the Lean runs -/

/-- What a clobbered register holds in the Lean runs: code that read one after the call would
disagree with the ISS. -/
def poison : Word := 0xDEADBEEF#32

/-- `pf_sum_lo2_sx` as a function on scalar states: `g0` the spec over the 32 words from `a0`,
the other clobbered registers and the flags poisoned, everything else kept. -/
def sumLo2Eff (s : St) : St :=
  { s with
    g := fun i => if i.val = 0 then sumLo2Spec (fun j => readWord s.mem ((s.a 0).toNat + 2 * j))
                  else if i.val ∈ sumLo2ClobG then poison else s.g i,
    a := fun i => if i.val = 0 then poison else s.a i,
    flags := (poison, poison) }

/-- `sumLo2Eff` agrees with the contract on everything the contract fixes: `g0`, memory, the
kept registers, `sp`, the return stack and the control state. -/
theorem sumLo2Eff_ok (p : Vspa.Machine.MProg)
    (hp : (p.code, p.labels, p.loopEnd) =
      (sumLo2Kernel.code, sumLo2Kernel.labels, sumLo2Kernel.loopEnd))
    (s : St) (m : Vspa.Machine.St) (hm : Fresh m) (hs : Stands m s)
    (ha : (s.a 0).toNat % 2 = 0) (hb : (s.a 0).toNat + 64 ≤ 2 ^ 32) :
    ∃ t, Vspa.Machine.run p sumLo2Kernel.entry m = .ok t ∧ ∀ fl : Word × FlagY,
      (sumLo2Eff s).g 0 = (s.afterKernel t.view fl).g 0 ∧
      (sumLo2Eff s).mem = (s.afterKernel t.view fl).mem ∧
      (∀ i : G, i.val ∉ sumLo2ClobG → (sumLo2Eff s).g i = (s.afterKernel t.view fl).g i) ∧
      (∀ i : A, i ≠ 0 → (sumLo2Eff s).a i = (s.afterKernel t.view fl).a i) ∧
      (sumLo2Eff s).sp = (s.afterKernel t.view fl).sp ∧
      (sumLo2Eff s).rs = (s.afterKernel t.view fl).rs ∧
      Keeps (s.afterKernel t.view fl) (sumLo2Eff s) := by
  obtain ⟨t, hrun, hstep⟩ := sumLo2_step p hp s m hm hs ha hb
  refine ⟨t, hrun, fun fl => ?_⟩
  obtain ⟨hg0, hmem, haK, hgK, hsp, hrs, hkeep, _⟩ := hstep fl
  refine ⟨by rw [hg0]; rfl, hmem.symm, fun i hi => ?_, fun i hi => ?_, hsp.symm, hrs.symm,
    ⟨hrs, hkeep.pc, hkeep.jump, hkeep.trap, hkeep.lc⟩⟩
  · rw [hgK i hi]
    have h0 : i ≠ 0 := by intro h; apply hi; rw [h]; decide
    simp [sumLo2Eff, h0, hi]
  · rw [haK i hi]
    simp [sumLo2Eff, hi]

end Vspa.Backend
