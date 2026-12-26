/-
Two more examples of a project's own kernels with the theorems on the whole machine (docs/OWN_KERNELS.md), both in one program.

- `own_look(p)`: the meaning of OwnLook.lean, with another text, in which the table's address is a number (`fixed`). It returns a word and stores nothing. Its
  contract is proved here, by running the 15 bundles.
- `own_copy(y, x, n)`: `pf_copy_sx` under another name. It needs the arithmetic units at rest and stores as many lines as the argument says, which the check finds.
  Its contract is the one of this repository.
-/
import VspaModel.Pack.OwnFull
import VspaModel.Pack.KernelOut
import VspaModel.Proofs.LineText
import OwnLook

namespace MachLook
open Vspa Vspa.Machine Vspa.Proofs
open Vspa.Backend (EndsReady Argued FullKernel OwnKernel)
open OwnLook (tab tabAt)

/-! ## `own_look` -/

/-- `cbv` writes an added zero as `ofFin 0`. -/
@[cbv_eval] theorem add_ofFin_zero (x : Word) (h : 0 < 2 ^ 32) : BitVec.add x (BitVec.ofFin ⟨0, h⟩) = x := by
  show x + 0#32 = x
  exact BitVec.add_zero x

/-- mach_look.sx, decoded. `make prog` compares the two. -/
def lookCode : Array (List Instr) := #[
  [.ldScalar ⟨false, 0⟩ ⟨true, 0⟩ (.units 0)], [.nop], [.nop], [.nop],
  [.add ⟨false, 0⟩ (.reg ⟨false, 0⟩) (.reg ⟨false, 0⟩) false],
  [.add ⟨false, 0⟩ (.reg ⟨false, 0⟩) (.imm 0x800) false], [.nop],
  [.mv ⟨true, 1⟩ (.reg ⟨false, 0⟩)],
  [.ldScalar ⟨false, 0⟩ ⟨true, 1⟩ (.units 0)], [.nop], [.nop], [.nop],
  [.rts], [.nop], [.nop]]

/-- `own_look` at the call interface, in half-word addresses. -/
def lookKernel : KernelSpec where
  code := lookCode
  labels := [("_own_look", 0)]
  loopEnd := []
  entry := "_own_look"
  nA := 1
  nG := 0
  clobA := [1]
  clobG := [0]
  pre v := (v.a 0).toNat % 2 = 0 ∧ (v.mem ((v.a 0).toNat / 2)).toNat < 4 ∧ ∀ i, i < 4 → v.mem (tabAt / 4 + i) = tab.getD i 0#32
  post v w := w.g 0 = tab.getD (v.mem ((v.a 0).toNat / 2)).toNat 0#32 ∧ w.mem = v.mem
  args_ok := by decide
  clob_ok := by decide
  pre_args := fun v w ha _ hm _ h => by rw [← ha 0 (by decide), ← hm]; exact h

attribute [local cbv_opaque] lineWs lineUs
attribute [local cbv_eval] memLine_atoms

set_option maxRecDepth 100000 in
/-- **The run**, with all that the contract and the next kernel need of the state at the end. The snapshot lists and the arithmetic units' records are written out. -/
theorem look_run (p : MProg) (hp : (p.code, p.labels, p.loopEnd) = (lookCode, [("_own_look", 0)], [])) (s : St) (hs : Fresh s)
    (l0 l1 l2 : List Snap) (hsn : s.snaps = #[l0, l1, l2]) (ops : List OpRes) (hops : s.ops = ops) (k : Option OpKind)
    (hk : (ops = [] ∧ k = none) ∨ ∃ o r, ops = o :: r ∧ k = some o.kind) (h : lookKernel.pre s.view) :
    ∃ t, run p "_own_look" s = .ok t ∧ t.g[0]! = tab.getD (s.memWord ((s.a[0]!).toNat / 2)).toNat 0#32 ∧ t.dmem = s.dmem ∧
      kept [1] 20 t.a = kept [1] 20 s.a ∧ kept [0] 12 t.g = kept [0] 12 s.g ∧ t.sload = [] ∧
      t.loops = [] ∧ t.jump = none ∧ t.inflight = [] ∧ t.a.size = 20 ∧ t.g.size = 12 ∧
      t.vra = s.vra ∧ t.vraU = s.vraU ∧ t.mode = s.mode ∧ t.sprec = s.sprec ∧ t.ops.head?.map (·.kind) = k ∧ t.snaps.size = 3 := by
  obtain ⟨file, bundles, code, labels, loopEnd⟩ := p
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl, rfl⟩ := hp
  obtain ⟨h1, h2, h3⟩ := h
  suffices h : (run ⟨file, bundles, lookCode, _, _⟩ "_own_look" s).map
      (fun t : St => (t.g[0]!, t.dmem, kept [1] 20 t.a, kept [0] 12 t.g, t.sload, t.loops, t.jump, t.inflight, t.a.size, t.g.size, t.vra, t.vraU, t.mode, t.sprec,
        t.ops.head?.map (·.kind), t.snaps.size)) =
      .ok (tab.getD (s.memWord ((s.a[0]!).toNat / 2)).toNat 0#32, s.dmem, kept [1] 20 s.a, kept [0] 12 s.g, [], [], none, [], 20, 12, s.vra, s.vraU, s.mode, s.sprec, k, 3) by
    obtain ⟨t, h1, h2⟩ := Except.exists_of_map h
    simp only [Prod.mk.injEq] at h2
    exact ⟨t, h1, h2⟩
  change (s.a[0]!).toNat % 2 = 0 at h1
  change (s.dmem.getD ((s.a[0]!).toNat / 2) 0#32).toNat < 4 at h2
  change ∀ i, i < 4 → s.dmem.getD (tabAt / 4 + i) 0#32 = tab.getD i 0#32 at h3
  show _ = Except.ok (tab.getD (s.dmem.getD ((s.a[0]!).toNat / 2) 0#32).toNat 0#32, _)
  rw [run_eq _ _ _ 0 (by rfl), hs.eq]
  generalize hA : s.a[0]! = A at h1 h2 ⊢
  simp only [freshSt]
  rw [hA, hsn, hops]
  generalize s.dmem = D at h2 h3 ⊢
  have h1' : Nat.mod A.toNat 2 = 0 := h1
  -- the index, and the word of the table that it names
  generalize hx : D.getD (A.toNat / 2) 0#32 = x at h2 ⊢
  have hx' : D.getD (Nat.div A.toNat 2) 0#32 = x := hx
  have e : (BitVec.add (BitVec.add x x) (BitVec.ofFin ⟨2048, by decide⟩)).toNat = 2048 + 2 * x.toNat := by
    show (x + x + 2048#32).toNat = _
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ho : Nat.mod (2048 + 2 * x.toNat) 2 = 0 := by show (2048 + 2 * x.toNat) % 2 = 0; omega
  have hw : D.getD (Nat.div (Nat.add 2048 (Nat.mul 2 x.toNat)) 2) 0#32 = tab.getD x.toNat 0#32 := by
    rw [← h3 _ h2]; congr 1; show (2048 + 2 * x.toNat) / 2 = _; simp only [tabAt]; omega
  rcases hk with ⟨rfl, rfl⟩ | ⟨o, r, rfl, rfl⟩
  all_goals
    conv => lhs; cbv
    simp only [h1', hx', e, ho]
    conv => lhs; cbv
    simp only [hw]
    subst hA
    rfl

theorem opKind (l : List OpRes) : (l = [] ∧ l.head?.map (·.kind) = none) ∨ ∃ o r, l = o :: r ∧ l.head?.map (·.kind) = some o.kind := by
  cases l with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons o r => exact .inr ⟨o, r, rfl, rfl⟩

theorem look_holds : lookKernel.Holds := by
  intro p hp s hs _ hpre
  obtain ⟨t, hr, h0, hd, ha, hg, hl, -⟩ := look_run p hp s hs _ _ _ (Array.eq_lit3 _ hs.snaps_size) _ rfl _ (opKind s.ops) hpre
  refine ⟨t, hr, ⟨h0, ?_⟩, ha, hg, hl, fun h => absurd h (by decide)⟩
  funext w
  show t.dmem.getD w 0#32 = s.dmem.getD w 0#32
  rw [hd]

/-- It touches no arithmetic unit, so the next kernel finds them as this one did. -/
theorem look_rest : EndsReady lookKernel := fun p hp s t hs ha hpre h => by
  obtain ⟨t', h', -, -, -, -, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    look_run p hp s hs _ _ _ (Array.eq_lit3 _ hs.snaps_size) _ rfl _ (opKind s.ops) hpre
  obtain rfl : t = t' := by injection h.symm.trans h'
  refine ⟨⟨h4, h5, h11, rfl, h2, h1, hl, h3, (Vspa.Backend.run_fault h :), by show t.vra.size = 256; rw [h6]; exact hs.vra_size,
    by show t.vraU.size = 512; rw [h7]; exact hs.vraU_size⟩, ?_, by rw [h8]; exact ha.mode_size, by rw [h8]; exact ha.sign1, by rw [h8]; exact ha.sign2,
    by rw [h9]; exact ha.sprec_size⟩
  cases ho : t.ops with
  | nil => exact .inl rfl
  | cons o r =>
    rw [ho] at h10
    rcases ha.ops with e | ⟨o', r', e, k⟩ <;> rw [e] at h10 <;> simp at h10
    exact .inr ⟨o, r, rfl, h10.trans k⟩

section
open Vspa.Backend Vspa.Backend.Mir

theorem toNat_half (p : Word) : (p >>> 1).toNat = p.toNat / 2 := by simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem look_even : ∀ vals m, OwnLook.look.pre vals m → ∀ q ∈ kindVals .ptr OwnLook.look.kinds vals, q.toNat % 2 = 0 := by
  intro vals m h q hq
  cases vals with
  | nil => cases hq
  | cons p r =>
    obtain rfl : q = p := List.mem_singleton.mp hq
    have h : q.toNat % 4 = 0 := h.1
    omega

theorem look_pre : ∀ vals u U, Argued OwnLook.look vals u → lookKernel.pre { u.kview with memU := U } := by
  intro vals u U h
  match vals, h.len with
  | [p], _ =>
    have hr : ArgRegs [p] [] u := h.regs
    have e0 : (u.a 0).toNat = p.toNat / 2 := by rw [hr.1 0 (by simp) 0 rfl]; exact toNat_half p
    obtain ⟨h1, h2, h3⟩ : p.toNat % 4 = 0 ∧ (readWord u.mem (p.toNat / 2)).toNat < 4 ∧ ∀ i, i < 4 → readWord u.mem (tabAt / 2 + 2 * i) = tab.getD i 0#32 := h.pre
    show (u.a 0).toNat % 2 = 0 ∧ (readWord u.mem (2 * ((u.a 0).toNat / 2))).toNat < 4 ∧ ∀ i, i < 4 → readWord u.mem (2 * (tabAt / 4 + i)) = tab.getD i 0#32
    refine ⟨by omega, by rw [show 2 * ((u.a 0).toNat / 2) = p.toNat / 2 by omega]; exact h2, fun i hi => ?_⟩
    rw [← h3 i hi]; congr 1; simp only [tabAt]; omega

theorem look_post : ∀ vals u U w, Argued OwnLook.look vals u → lookKernel.post { u.kview with memU := U } w →
    (∀ i, w.mem i = readWord (applyWrites u.mem (OwnLook.look.sem vals u.mem).2) (2 * i)) ∧ (OwnLook.look.result = true → w.g 0 = (OwnLook.look.sem vals u.mem).1) := by
  intro vals u U w h hp
  match vals, h.len with
  | [p], _ =>
    have hr : ArgRegs [p] [] u := h.regs
    have e0 : (u.a 0).toNat = p.toNat / 2 := by rw [hr.1 0 (by simp) 0 rfl]; exact toNat_half p
    have h1 : p.toNat % 4 = 0 := h.pre.1
    refine ⟨fun i => congrFun hp.2 i, fun _ => hp.1.trans ?_⟩
    show tab.getD (readWord u.mem (2 * ((u.a 0).toNat / 2))).toNat 0#32 = tab.getD (readWord u.mem (p.toNat / 2)).toNat 0#32
    rw [show 2 * ((u.a 0).toNat / 2) = p.toNat / 2 by omega]

def lookPlan : Walk.Plan := plan_of% ({ file := "", bundles := #[], code := lookKernel.code, labels := lookKernel.labels, loopEnd := lookKernel.loopEnd } : MProg) 0

def look : FullKernel where
  g := OwnLook.look
  spec := lookKernel
  source := include_str "mach_look.sx"
  conds := OwnLook.conds
  covers := OwnLook.covers
  fixed := [{ sym := "_own_tab", addr := tabAt, words := tab }]
  sym := by decide
  holds := look_holds
  rest := look_rest
  reads := OwnLook.look_reads
  even := look_even
  few := by decide
  fits := look_pre
  does := look_post
  modes := .inl (by decide +kernel)
  stores := stores_nothing 0 (by decide) (by decide +kernel)
  steps := steps_checked lookPlan [] 0 (by decide) (by decide +kernel) fun _ _ _ _ => ⟨Nat.one_pos, fun _ h => nomatch h⟩

/-! ## `own_copy` -/

/-- A run looks at the names only to find the entry. -/
theorem runFuel_names (p : MProg) (L : List (String × Nat)) : ∀ n s, runFuel { p with labels := L } n s = runFuel p n s
  | 0, _ => rfl
  | n + 1, s => by
    unfold runFuel
    rw [show step { p with labels := L } s = step p s from rfl]
    cases h : step p s with
    | error _ => rfl
    | ok t => split <;> first | rfl | exact runFuel_names p L n t

def ownCopy : KernelSpec := { copyKernel with labels := [("_own_copy", 55)], entry := "_own_copy" }

theorem copy_run (p : MProg) (hp : (p.code, p.labels, p.loopEnd) = (ownCopy.code, ownCopy.labels, ownCopy.loopEnd)) (s : Machine.St) :
    run p "_own_copy" s = run { p with labels := copyKernel.labels } "_pf_copy_sx" s := by
  obtain ⟨file, bundles, code, labels, loopEnd⟩ := p
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl, rfl⟩ := hp
  exact (runFuel_names _ copyKernel.labels _ _).symm

theorem copy_text (p : MProg) (hp : (p.code, p.labels, p.loopEnd) = (ownCopy.code, ownCopy.labels, ownCopy.loopEnd)) :
    (({ p with labels := copyKernel.labels } : MProg).code, copyKernel.labels, p.loopEnd) = (copyKernel.code, copyKernel.labels, copyKernel.loopEnd) := by
  simp only [Prod.mk.injEq] at hp ⊢
  exact ⟨hp.1, trivial, hp.2.2⟩

theorem copy_holds : ownCopy.Holds := by
  intro p hp s hs hi hpre
  show ∃ t, run p "_own_copy" s = _ ∧ _
  rw [copy_run p hp s]
  exact copyKernel_holds _ (copy_text p hp) s hs hi hpre

def copyG : Mir.Foreign := { Mir.copy with sym := "own_copy" }

theorem copy_even : ∀ vals m, copyG.pre vals m → ∀ q ∈ kindVals .ptr copyG.kinds vals, q.toNat % 2 = 0 := by
  intro vals m h q hq
  match vals with
  | [] => cases hq
  | [y] => obtain rfl : q = y := List.mem_singleton.mp hq
           exact h.2.1
  | [y, x] | y :: x :: _ :: _ =>
    have hq : q ∈ [y, x] := hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.2.1
    · obtain rfl := List.mem_singleton.mp hq
      exact h.2.2

theorem copy_pre : ∀ vals u U, Argued copyG vals u → ownCopy.pre { u.kview with memU := U } := by
  intro vals u U h
  match vals, h.len with
  | [y, x, n], _ =>
    have hr : ArgRegs [y, x] [n] u := h.regs
    show CpPre (u.a 1) (u.a 0) (u.g 0).toNat
    rw [hr.1 0 (by simp) 0 rfl, hr.1 1 (by simp) 1 rfl, show u.g 0 = n from hr.2 0 (by simp)]
    exact h.pre.1

theorem copy_post : ∀ vals u U w, Argued copyG vals u → ownCopy.post { u.kview with memU := U } w →
    (∀ i, w.mem i = readWord (applyWrites u.mem (copyG.sem vals u.mem).2) (2 * i)) ∧ (copyG.result = true → w.g 0 = (copyG.sem vals u.mem).1) := by
  intro vals u U w h hp
  match vals, h.len with
  | [y, x, n], _ =>
    have hr : ArgRegs [y, x] [n] u := h.regs
    refine ⟨fun i => ?_, fun h => absurd h (by decide)⟩
    show w.mem i = readWord (applyWrites u.mem (Mir.copy.sem [y, x, n] u.mem).2) (2 * i)
    rw [← copy_sem_ok u y x n (hr.1 0 (by simp) 0 rfl) (hr.1 1 (by simp) 1 rfl) (hr.2 0 (by simp)) h.pre]
    show _ = readWord (halves (copyMemW u)) (2 * i)
    rw [readWord_halves]
    obtain ⟨h1, h2, -⟩ := hp
    change ∀ g, g < 32 * (u.g 0).toNat → w.mem ((u.a 0).toNat / 2 + g) = copyWord (readWord u.mem (2 * ((u.a 1).toNat / 2 + g))) at h1
    change ∀ x, (x < (u.a 0).toNat / 2 ∨ (u.a 0).toNat / 2 + 32 * (u.g 0).toNat ≤ x) → w.mem x = readWord u.mem (2 * x) at h2
    unfold copyMemW
    split
    · have := h1 (i - (u.a 0).toNat / 2) (by omega)
      rwa [show (u.a 0).toNat / 2 + (i - (u.a 0).toNat / 2) = i by omega] at this
    · exact h2 i (by omega)

/-- `n` lines from the first argument on. -/
def copyAreas : List Walk.Area := [⟨rA 0, true, 0, 1⟩]

def copyText : MProg := { file := "", bundles := #[], code := ownCopy.code, labels := ownCopy.labels, loopEnd := ownCopy.loopEnd }
def copyPlan : Walk.Plan := plan_of% copyText 55

/-- The same with the pointer of the loads, for the check of the steps. -/
def copyWay : Walk.Plan := line_plan_of% copyText 55

theorem copy_areas : ∀ vals u, Argued copyG vals u → 0 < countOf copyPlan u ∧ ∀ a ∈ copyAreas, AreaOk a u (countOf copyPlan u) (copyG.sem vals u.mem).2 := by
  intro vals u h
  match vals, h.len with
  | [y, z, n], _ =>
    have hr : ArgRegs [y, z] [n] u := h.regs
    have hc : CpPre (u.a 1) (u.a 0) (u.g 0).toNat := by
      rw [hr.1 0 (by simp) 0 rfl, hr.1 1 (by simp) 1 rfl, show u.g 0 = n from hr.2 0 (by simp)]; exact h.pre.1
    letI : Own := Own.none
    have hO := copy_outIn [y, z, n] rfl u.mem h.pre u rfl hr
    have ec : countOf copyPlan u = (u.g 0).toNat := rfl
    have ea : argOf u (rA 0) = u.a 0 := rfl
    have h1 := hc.y_align
    have h2 := hc.y_range
    refine ⟨by rw [ec]; exact hc.n_pos, fun a ha => ?_⟩
    obtain rfl := List.mem_singleton.mp ha
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · show (argOf u (rA 0)).toNat % 64 = 0; rw [ea]; exact h1
    · show (argOf u (rA 0)).toNat + 64 * (0 + 1 * _) < _; rw [ea, ec]; omega
    · have hi : i < 32 * (0 + 1 * countOf copyPlan u) := hi
      rw [ec] at hi
      show WordIn _ ((argOf u (rA 0)).toNat / 2 + i)
      rw [ea]
      exact ⟨hO (2 * ((u.a 0).toNat / 2 + i)) (show linesH (u.a 0) (u.g 0).toNat _ by unfold linesH; omega),
        hO (2 * ((u.a 0).toNat / 2 + i) + 1) (show linesH (u.a 0) (u.g 0).toNat _ by unfold linesH; omega)⟩

def copy : FullKernel where
  g := copyG
  spec := ownCopy
  source := (include_str "../../runtime/pf_copy_sx.sx").replace "pf_copy_sx" "own_copy"
  sym := by decide
  holds := copy_holds
  rest := rest_of_spec copy_holds rfl
  reads := ⟨copy_semReads.pre, copy_semReads.sem⟩
  even := copy_even
  few := by decide
  fits := copy_pre
  does := copy_post
  modes := .inl (by decide +kernel)
  stores := stores_checked copyPlan copyAreas 55 (by decide) (by decide +kernel) copy_areas
  steps := steps_checked copyWay [⟨rA 0, 0, 64⟩, ⟨rA 1, 384, 64⟩] 55 (by decide) (by decide +kernel) fun vals u h hI => by
    match vals, h.len with
    | [y, z, n], _ =>
      have hr : ArgRegs [y, z] [n] u := h.regs
      have np : 0 < n.toNat := h.pre.1.n_pos
      have hn : u.g 0 = n := hr.2 0 (by simp)
      letI : Own := Own.none
      have hO := lines_end (y := u.a 0) (n := n.toNat) np fun x hx => out_inMem (g := Mir.copy) copy_outIn (vals := [y, z, n]) rfl h.pre ⟨hI.reads, hI.writes⟩ rfl hr x
        (show linesH (u.a 0) (u.g 0).toNat x by rw [hn]; exact hx)
      have hX : z.toNat / 2 + 64 * n.toNat - 1 < Target.dataHalves := hI.reads _ (show z.toNat / 2 ≤ _ ∧ _ < z.toNat / 2 + 64 * n.toNat from ⟨by omega, by omega⟩)
      have hD : Target.dataHalves = 0x4000 := rfl
      have e1 : (u.a 1).toNat = z.toNat / 2 := by rw [hr.1 1 (by simp) 1 rfl]; exact toNat_half z
      have ec : countOf copyWay u = n.toNat := congrArg BitVec.toNat hn
      rw [ec, show 2 ^ Target.addrBits = 0x80000 from rfl]
      refine ⟨np, fun a ha => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · show (u.a 0).toNat + _ < _; dsimp only; omega
      · show (u.a 1).toNat + _ < _; dsimp only; omega

/-- The list for `make prog KERNELS=MachLook:MachLook.kernels`. -/
def kernels : List FullKernel := [look, copy]

/-- One of the two is missing: refused. -/
def copyOnly : List FullKernel := [copy]

/-- `own_look` is here the kernel of OwnLook.lean, whose proof is about no text: the program gets no theorem on the whole machine, though `own_copy` could. -/
def mixed : List OwnKernel := OwnLook.kernels ++ [copy.toOwn]

end
end MachLook
#print axioms MachLook.look
#print axioms MachLook.copy
