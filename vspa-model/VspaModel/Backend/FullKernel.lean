/-
A project's own proved kernel on the whole-program machine (docs/OWN_KERNELS.md, "The theorems on the whole machine").

A `FullKernel` is a routine whose proof runs its text on `Machine/Step.lean`, as the proofs of our six kernels do (`KernelSpec.Holds`). With a list of them (`Own`) the
theorems on `Machine/Full.lean` hold for the programs that call them. `Ker.own` (KernelMachine.lean) is the kernel at a place of that list; everything the proofs
need of it is a field here, or follows from the fields.

The caller's side is `g : Mir.Foreign`, as for an `OwnKernel`: meaning, precondition, what is read. The registers at the entry fix the arguments (`valsAt`), as pointers
are even.
-/
import VspaModel.Backend.TranslationStmts
import VspaModel.Backend.KernelPremises
import VspaModel.Proofs.Chain
import VspaModel.Proofs.OwnStores
import VspaModel.Proofs.AddrSteps
import VspaModel.Proofs.FftModes
import VspaModel.Machine.Full

namespace Vspa.Backend
open Vspa.Proofs Mir

abbrev KSt := Vspa.Machine.St

/-- The arguments that a call has put in the registers of `u`: the `i`-th pointer (a byte address) and the `j`-th integer first. -/
def valsAt (u : St) : List CArg → Nat → Nat → List Word
  | [], _, _ => []
  | .ptr :: ks, i, j => ((if h : i < 20 then u.a ⟨i, h⟩ else 0#32) <<< 1) :: valsAt u ks (i + 1) j
  | .int :: ks, i, j => u.g (wr j) :: valsAt u ks i (j + 1)

theorem valsAt_len (u : St) : ∀ (ks : List CArg) (i j : Nat), (valsAt u ks i j).length = ks.length
  | [], _, _ => rfl
  | .ptr :: ks, i, j => congrArg (· + 1) (valsAt_len u ks (i + 1) j)
  | .int :: ks, i, j => congrArg (· + 1) (valsAt_len u ks i (j + 1))

theorem shl_shr {p : Word} (h : p.toNat % 2 = 0) : (p >>> 1) <<< 1 = p := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := p.isLt
  rw [Nat.mod_eq_of_lt] <;> omega

/-- The registers of a call say what its arguments were. -/
theorem valsAt_eq {u : St} : ∀ (ks : List CArg) (vals : List Word) (i j : Nat), vals.length = ks.length → i + ks.length ≤ 20 →
    (∀ p ∈ kindVals .ptr ks vals, p.toNat % 2 = 0) →
    (∀ n (h : n < (kindVals .ptr ks vals).length) (x : A), x.val = i + n → u.a x = (kindVals .ptr ks vals)[n] >>> 1) →
    (∀ n (h : n < (kindVals .int ks vals).length), u.g (wr (j + n)) = (kindVals .int ks vals)[n]) → valsAt u ks i j = vals
  | [], [], _, _, _, _, _, _, _ => rfl
  | .ptr :: ks, v :: vs, i, j, hl, hi, he, ha, hg => by
    have ep : kindVals .ptr (.ptr :: ks) (v :: vs) = v :: kindVals .ptr ks vs := rfl
    have ei : kindVals .int (.ptr :: ks) (v :: vs) = kindVals .int ks vs := rfl
    rw [ep] at he ha; rw [ei] at hg
    have h20 : i < 20 := by have : i + (ks.length + 1) ≤ 20 := hi; omega
    have h0 : u.a ⟨i, h20⟩ = v >>> 1 := ha 0 (Nat.zero_lt_succ _) ⟨i, h20⟩ rfl
    show (if h : i < 20 then u.a ⟨i, h⟩ else 0#32) <<< 1 :: _ = _
    rw [dif_pos h20, h0, shl_shr (he v (List.mem_cons_self ..))]
    refine congrArg (v :: ·) (valsAt_eq ks vs (i + 1) j (Nat.succ.inj hl) (by have : i + (ks.length + 1) ≤ 20 := hi; omega)
      (fun p hp => he p (List.mem_cons_of_mem _ hp)) (fun n hn x hx => ?_) hg)
    exact ha (n + 1) (Nat.succ_lt_succ hn) x (by omega)
  | .int :: ks, v :: vs, i, j, hl, hi, he, ha, hg => by
    have ep : kindVals .ptr (.int :: ks) (v :: vs) = kindVals .ptr ks vs := rfl
    have ei : kindVals .int (.int :: ks) (v :: vs) = v :: kindVals .int ks vs := rfl
    rw [ep] at he ha; rw [ei] at hg
    have h0 : u.g (wr j) = v := hg 0 (Nat.zero_lt_succ _)
    show u.g (wr j) :: _ = _
    rw [h0]
    refine congrArg (v :: ·) (valsAt_eq ks vs i (j + 1) (Nat.succ.inj hl) (by have : i + (ks.length + 1) ≤ 20 := hi; omega) he ha fun n hn => ?_)
    rw [show j + 1 + n = j + (n + 1) by omega]; exact hg (n + 1) (Nat.succ_lt_succ hn)

/-- The words that the writes `ws` fill: both halves are written. -/
def WordIn (ws : List (Nat × Half)) (w : Nat) : Prop := (∃ q ∈ ws, q.1 = 2 * w) ∧ ∃ q ∈ ws, q.1 = 2 * w + 1

/-- **The call as the kernel sees it**: the arguments are in the registers of `u`, and the precondition holds. -/
structure Argued (g : Mir.Foreign) (vals : List Word) (u : St) : Prop where
  len : vals.length = g.kinds.length
  regs : ArgRegs (kindVals .ptr g.kinds vals) (kindVals .int g.kinds vals) u
  pre : g.pre vals u.mem

/-- What the machine state `s` at the entry has in common with the scalar state `u`. -/
structure SeenAs (s : KSt) (u : St) : Prop where
  a : ∀ i : A, s.a[i.val]! = u.a i
  g : ∀ i : G, s.g[i.val]! = u.g i

/-- The end of a run is a state from which another kernel may start. -/
def EndsReady (k : KernelSpec) : Prop := ∀ p : Vspa.Machine.MProg, (p.code, p.labels, p.loopEnd) = (k.code, k.labels, k.loopEnd) →
  ∀ m t, Fresh m → AuReady m → k.pre m.view → Vspa.Machine.run p k.entry m = .ok t → Fresh { t with halted := false } ∧ AuReady t

theorem runFuel_fault (p : Vspa.Machine.MProg) : ∀ (n : Nat) (s t : KSt), Vspa.Machine.runFuel p n s = .ok t → t.fault = none
  | 0, _, _, h => by cases h
  | n + 1, s, t, h => by
    unfold Vspa.Machine.runFuel at h
    split at h
    · split at h
      · next hf => cases h; exact hf
      · cases h
    · cases hs : Vspa.Machine.step p s with
      | error _ => rw [hs] at h; cases h
      | ok u => rw [hs] at h; exact runFuel_fault p n u t h

theorem run_fault {p : Vspa.Machine.MProg} {e : String} {s t : KSt} (h : Vspa.Machine.run p e s = .ok t) : t.fault = none := by
  unfold Vspa.Machine.run at h
  split at h
  · exact runFuel_fault p _ _ _ h
  · cases h

/-- For a kernel that uses the AU it is part of the contract, if the spec says `rest`. -/
theorem rest_of_spec {k : KernelSpec} (h : k.Holds) (hr : k.rest = true) : EndsReady k := fun p hp m t hf ha hpre ht => by
  obtain ⟨t', h', -, -, -, hsl, h6⟩ := h p hp m hf (fun _ => ha) hpre
  have e : t = t' := by injection ht.symm.trans h'
  subst e
  exact ⟨(h6 hr).fresh (run_fault ht) hsl, (h6 hr).ready⟩

/-- A place that a kernel knows from the linker and not from its arguments. -/
structure Fixed where
  /-- The linker's symbol, as the text of the kernel has it. -/
  sym : String
  /-- Its byte address. The contract speaks of this address, so the image has to have the symbol there. -/
  addr : Nat
  /-- The words that have to lie there when the kernel is called (a table), or none if the contract asks for no contents. -/
  words : List Word := []

/-- **A project's own kernel, proved on `Machine/Step.lean`.** -/
structure FullKernel where
  /-- The meaning for the caller. -/
  g : Mir.Foreign
  /-- The text (`code`, `labels`, `loopEnd`, `entry`), the contract in the registers, and the registers it may change. -/
  spec : KernelSpec
  /-- The assembler source, for the comparison with `spec` and with a linked image. -/
  source : String
  /-- The places in memory that the text has as numbers, a table for instance. A linked image is compared with them. That the words are there at the call is for `g.pre` to say. -/
  fixed : List Fixed := []
  sym : kernelSym spec = g.sym
  /-- A run from any such state returns, and the contract holds. -/
  holds : spec.Holds
  /-- It leaves the machine as the next kernel needs it: no loop, nothing in flight, the AU state one that a routine may start from (`rest_of_spec`). -/
  rest : EndsReady spec
  reads : g.SemReads
  /-- Pointers are even wherever the precondition holds. -/
  even : ∀ vals m, g.pre vals m → ∀ p ∈ kindVals .ptr g.kinds vals, p.toNat % 2 = 0
  few : g.kinds.length ≤ 12
  /-- The precondition for the caller gives that of the contract, whatever words are unknown. -/
  fits : ∀ vals u unk, Argued g vals u → spec.pre { u.kview with memU := unk }
  /-- The contract gives the meaning: memory, and the result if there is one. -/
  does : ∀ vals u unk w, Argued g vals u → spec.post { u.kview with memU := unk } w →
    (∀ i, w.mem i = readWord (applyWrites u.mem (g.sem vals u.mem).2) (2 * i)) ∧ (g.result = true → w.g 0 = (g.sem vals u.mem).1)
  /-- No bundle sets a control register that the scalar code relies on. Or, for a text with the FFT switches of control register 15: the machine knows every op that runs with one of them on, and
  both are off at the return. `modes_given` gives it for the texts that the check takes. -/
  modes : Vspa.Machine.Modes.keeps spec.code = true ∨ ∀ (p : Vspa.Machine.MProg) (s : KSt) (e : Nat) vals u, spec.labels.lookup spec.entry = some e → Entered p spec.code spec.loopEnd e s →
    SeenAs s u → Argued g vals u → Vspa.Machine.Full.modesOk s = true → s.mode.size = 3 → Vspa.Machine.Walk.FftModes p s
  /-- **Every bundle stores only where the meaning writes.** `stores_checked` gives it for the texts that the check takes. -/
  stores : ∀ (p : Vspa.Machine.MProg) (s : KSt) (e : Nat) vals u, spec.labels.lookup spec.entry = some e → Entered p spec.code spec.loopEnd e s →
    SeenAs s u → Argued g vals u → Vspa.Machine.StoresIn p (WordIn (g.sem vals u.mem).2) s
  /-- **Every address that a step leaves in a register fits the chip's registers**, for a call that touches the data memory only (docs/MACHINE.md, "Bits of an address"). A caller has
  nothing to prove for it: every call from a program is such a one. `steps_checked` gives it for the texts that the check takes. -/
  steps : ∀ (p : Vspa.Machine.MProg) (s : KSt) (e : Nat) vals u, spec.labels.lookup spec.entry = some e → Entered p spec.code spec.loopEnd e s →
    SeenAs s u → Argued g vals u → g.InMem vals u.mem → Vspa.Machine.StepsFit Target.addrBits p s
  /-- `g.pre`, taken apart, as in `OwnKernel`. -/
  conds : List Mir.CallCond := Mir.wholePre g
  covers : ∀ vals m, (∀ c ∈ conds, c.form.holds vals m) → g.pre vals m := by exact fun _ _ h => h _ (List.mem_singleton_self _)

namespace FullKernel

def vals (k : FullKernel) (u : St) : List Word := valsAt u k.g.kinds 0 0

/-- The arguments of a call are those the registers say. -/
theorem vals_eq (k : FullKernel) {vs : List Word} {u : St} (h : Argued k.g vs u) : k.vals u = vs :=
  valsAt_eq _ _ 0 0 h.len (by have := k.few; omega) (k.even vs u.mem h.pre) (fun n hn x hx => h.regs.1 n hn x (by omega))
    fun n hn => by rw [Nat.zero_add]; exact h.regs.2 n hn

def pre (k : FullKernel) (u : St) : Prop := Argued k.g (k.vals u) u

theorem pre_of (k : FullKernel) {vs : List Word} {u : St} (h : Argued k.g vs u) : k.pre u := by
  unfold pre; rw [k.vals_eq h]; exact h

/-- The effect on the scalar state: memory and result as the meaning says. -/
def eff (k : FullKernel) (u : St) : St :=
  { u with mem := applyWrites u.mem (k.g.sem (k.vals u) u.mem).2
           g := if k.g.result then upd u.g 0 (k.g.sem (k.vals u) u.mem).1 else u.g }

/-- The output, in half-words: the words that the meaning writes. -/
def out (k : FullKernel) (u : St) (x : Nat) : Prop := WordIn (k.g.sem (k.vals u) u.mem).2 (x / 2)

theorem vals_regs (k : FullKernel) {u v : St} (ha : u.a = v.a) (hg : u.g = v.g) : k.vals u = k.vals v := by
  unfold vals
  suffices ∀ ks i j, valsAt u ks i j = valsAt v ks i j from this _ 0 0
  intro ks
  induction ks with
  | nil => exact fun _ _ => rfl
  | cons c ks ih => intro i j; cases c <;> simp only [valsAt, ha, hg, ih]

theorem out_regs (k : FullKernel) {u v : St} (ha : u.a = v.a) (hg : u.g = v.g) (hm : u.mem = v.mem) (x : Nat) (h : k.out u x) : k.out v x := by
  unfold out at h ⊢; rw [k.vals_regs ha hg, hm] at h; exact h

/-- The entry's `pc` does not matter. -/
theorem at_pc (k : FullKernel) (u : St) (p : Nat) : (k.pre u → k.pre { u with pc := p }) ∧ (k.eff { u with pc := p }).mem = (k.eff u).mem ∧
    (k.eff { u with pc := p }).g = (k.eff u).g := by
  have e : k.vals { u with pc := p } = k.vals u := k.vals_regs rfl rfl
  refine ⟨fun h => ?_, ?_, ?_⟩
  · unfold pre at h ⊢; rw [e]; exact ⟨h.len, h.regs, h.pre⟩
  · unfold eff; rw [e]
  · unfold eff; rw [e]

/-- The output lies where the meaning writes. -/
theorem out_in (k : FullKernel) {vs : List Word} {u : St} (h : Argued k.g vs u) {x : Nat} (hx : k.out u x) : ∃ w ∈ (k.g.sem vs u.mem).2, w.1 = x := by
  unfold out at hx; rw [k.vals_eq h] at hx
  by_cases e : x % 2 = 0
  · obtain ⟨⟨q, hq, h1⟩, -⟩ := hx; exact ⟨q, hq, by omega⟩
  · obtain ⟨-, q, hq, h1⟩ := hx; exact ⟨q, hq, by omega⟩

/-- **The run**, from a machine state that stands for `u`: it returns, the scalar state after it is as `eff` says in memory, result and the registers that C keeps, and
the machine is ready for the next routine. -/
theorem run (k : FullKernel) (p : Vspa.Machine.MProg) (hp : (p.code, p.labels, p.loopEnd) = (k.spec.code, k.spec.labels, k.spec.loopEnd)) (u : St) (m : KSt)
    (hf : Fresh m) (hr : AuReady m) (hs : Stands m u) (h : k.pre u) :
    ∃ t, Vspa.Machine.run p k.spec.entry m = .ok t ∧ ∀ fl, (k.eff u).mem = (u.afterKernel t.view fl).mem ∧
      (k.g.result = true → (k.eff u).g 0 = (u.afterKernel t.view fl).g 0) ∧
      (∀ i : G, 8 ≤ i.val → (k.eff u).g i = (u.afterKernel t.view fl).g i) ∧ (∀ i : A, 12 ≤ i.val → (k.eff u).a i = (u.afterKernel t.view fl).a i) := by
  have e : m.view = { u.kview with memU := m.view.memU } := by rw [← hs]
  obtain ⟨t, h1, h2, h3, h4, -, -⟩ := k.holds p hp m hf (fun _ => hr) (by rw [e]; exact k.fits _ _ _ h)
  obtain ⟨sA, sG⟩ := KernelSpec.callee_saved h3 h4
  rw [e] at h2
  obtain ⟨d1, d2⟩ := k.does _ _ _ _ h h2
  refine ⟨t, h1, fun fl => ⟨?_, fun hr => ?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  · show applyWrites u.mem _ = halves t.view.mem
    rw [show t.view.mem = fun i => readWord (applyWrites u.mem (k.g.sem (k.vals u) u.mem).2) (2 * i) from funext d1]
    funext x
    unfold halves readWord
    have e1 : 2 * (x / 2) - 2 * (x / 2) % 2 = 2 * (x / 2) := by omega
    simp only [e1]
    split
    · next hx => rw [lo_append]; congr 1; omega
    · next hx => rw [hi_append]; congr 1; omega
  · show (if k.g.result then upd u.g 0 _ else u.g) 0 = t.view.g 0
    rw [if_pos hr, d2 hr]; exact if_pos rfl
  · have h8 : i.val ∈ calleeSavedG := by have := i.isLt; simp only [calleeSavedG, List.mem_cons, List.not_mem_nil, or_false]; omega
    show (if k.g.result then upd u.g 0 _ else u.g) i = t.view.g i.val
    rw [sG i.val h8, e]
    have hu : u.kview.g i.val = u.g i := dif_pos i.isLt
    rw [show ({ u.kview with memU := m.view.memU } : View).g i.val = u.g i from hu]
    split
    · exact if_neg (by intro h; rw [h] at hi; exact absurd hi (by decide))
    · rfl
  · have h8 : i.val ∈ calleeSavedA := by have := i.isLt; simp only [calleeSavedA, List.mem_cons, List.not_mem_nil, or_false]; omega
    show u.a i = t.view.a i.val
    rw [sA i.val h8, e]
    exact (dif_pos i.isLt : u.kview.a i.val = u.a i).symm

/-- **A call**, from the state at the `jsr`. -/
theorem call_eff (k : FullKernel) {vs : List Word} {s u : St} (hu : CallPre s u) (h : Argued k.g vs u) :
    CallEff k.g vs s (k.eff (kentry u)) ∧ (k.eff (kentry u)).jump = none ∧ (k.eff (kentry u)).trap = false := by
  rw [kentry_eq u hu.quiet]
  have e : k.vals { u with trap := false, jump := none } = vs := k.vals_eq ⟨h.len, h.regs, h.pre⟩
  refine ⟨⟨hu.quiet, hu.sp, hu.keeps.rs, ?_, fun hr => ?_, fun j hj => ?_, fun x hx => hu.a10 x (by omega) (a12_ne_ta x hx)⟩, rfl, rfl⟩
  · show applyWrites u.mem (k.g.sem (k.vals _) u.mem).2 = _
    rw [e, hu.mem]
  · show (if k.g.result then upd u.g 0 (k.g.sem (k.vals _) u.mem).1 else u.g) 0 = _
    rw [if_pos hr, e, hu.mem]; exact if_pos rfl
  · show (if k.g.result then upd u.g 0 _ else u.g) j = _
    rw [← hu.g8 j hj]
    split
    · exact if_neg (by intro h; rw [h] at hj; exact absurd hj (by decide))
    · rfl

end FullKernel

/-! ## The stores by the check -/

section
open Vspa.Machine.Walk

/-- A register of the call. -/
def argOf (u : St) (r : Vspa.Machine.Reg) : Word := if r.isA then u.kview.a r.n else u.kview.g r.n

/-- The count that the check counts with: the register's value at the call, or 1. -/
def countOf (q : Plan) (u : St) : Nat := match q.count with | some r => (argOf u r).toNat | none => 1

/-- An area, seen from the caller: it starts at a unit, ends in the address space, and the meaning writes every word of it. -/
structure AreaOk (a : Area) (u : St) (m : Nat) (ws : List (Nat × Half)) : Prop where
  align : (argOf u a.ptr).toNat % a.unit = 0
  range : (argOf u a.ptr).toNat + a.unit * (a.n + a.k * m) < 2 ^ 32
  words : ∀ i, i < a.unit / 2 * (a.n + a.k * m) → WordIn ws ((argOf u a.ptr).toNat / 2 + i)

theorem seen_reg {s : KSt} {u : St} (h : SeenAs s u) (ha : s.a.size = 20) (hg : s.g.size = 12) (r : Vspa.Machine.Reg) : s.reg r = argOf u r := by
  unfold Vspa.Machine.St.reg argOf St.kview
  dsimp only
  split
  · split
    · next h20 => exact h.a ⟨r.n, h20⟩
    · next h20 => exact getElem!_neg _ _ (by rw [ha]; exact h20)
  · split
    · next h12 => exact h.g ⟨r.n, h12⟩
    · next h12 => exact getElem!_neg _ _ (by rw [hg]; exact h12)

/-- **The field `stores` of a text that passes the check.** The project says for each area that it lies where the meaning writes; that is arithmetic about the arguments. -/
theorem stores_checked {g : Mir.Foreign} {k : KernelSpec} (q : Plan) (as : List Area) (e : Nat) (he : k.labels.lookup k.entry = some e)
    (hk : okAreas k.code k.loopEnd q e as = true)
    (H : ∀ vals u, Argued g vals u → 0 < countOf q u ∧ ∀ a ∈ as, AreaOk a u (countOf q u) (g.sem vals u.mem).2)
    (p : Vspa.Machine.MProg) (s : KSt) (e' : Nat) (vals : List Word) (u : St) (he' : k.labels.lookup k.entry = some e') (hE : Entered p k.code k.loopEnd e' s)
    (hs : SeenAs s u) (h : Argued g vals u) : Vspa.Machine.StoresIn p (WordIn (g.sem vals u.mem).2) s := by
  obtain rfl : e = e' := Option.some.inj (he.symm.trans he')
  obtain ⟨h0, hA⟩ := H vals u h
  have reg := seen_reg hs hE.a_size hE.g_size
  have em : q.m s = countOf q u := by
    unfold Plan.m countOf
    cases q.count with
    | none => rfl
    | some r => exact congrArg BitVec.toNat (reg r)
  refine areas_ok hE hk (by rw [em]; exact h0) (fun a ha => ?_) fun a ha w hw => ?_
  · rw [em]; exact ⟨by rw [reg]; exact (hA a ha).align, by rw [reg]; exact (hA a ha).range⟩
  · obtain ⟨w1, w2⟩ := hw
    rw [reg] at w1 w2; rw [em] at w2
    have := (hA a ha).words (w - (argOf u a.ptr).toNat / 2) (by omega)
    rwa [show (argOf u a.ptr).toNat / 2 + (w - (argOf u a.ptr).toNat / 2) = w by omega] at this

/-- The same for a text without any store. -/
theorem stores_nothing {g : Mir.Foreign} {k : KernelSpec} (e : Nat) (he : k.labels.lookup k.entry = some e) (hk : okNone k.code e = true)
    (p : Vspa.Machine.MProg) (s : KSt) (e' : Nat) (vals : List Word) (u : St) (he' : k.labels.lookup k.entry = some e') (hE : Entered p k.code k.loopEnd e' s)
    (_ : SeenAs s u) (_ : Argued g vals u) : Vspa.Machine.StoresIn p (WordIn (g.sem vals u.mem).2) s := by
  obtain rfl : e = e' := Option.some.inj (he.symm.trans he')
  exact none_in hE hk _

/-- **The field `steps` of a text that passes the check** `okSteps`: every step stays within one of the reaches `as`. The project says that each reach has room, and may use that
the call touches the data memory only; `lines_room` closes that for a buffer of lines. -/
theorem steps_checked {g : Mir.Foreign} {k : KernelSpec} (q : Plan) (as : List Reach) (e : Nat) (he : k.labels.lookup k.entry = some e)
    (hk : okSteps k.code k.loopEnd q e as = true)
    (H : ∀ vals u, Argued g vals u → g.InMem vals u.mem → 0 < countOf q u ∧ ∀ a ∈ as, (argOf u a.ptr).toNat + (a.h + a.k * countOf q u) < 2 ^ Target.addrBits)
    (p : Vspa.Machine.MProg) (s : KSt) (e' : Nat) (vals : List Word) (u : St) (he' : k.labels.lookup k.entry = some e') (hE : Entered p k.code k.loopEnd e' s)
    (hs : SeenAs s u) (h : Argued g vals u) (hI : g.InMem vals u.mem) : Vspa.Machine.StepsFit Target.addrBits p s := by
  obtain rfl : e = e' := Option.some.inj (he.symm.trans he')
  obtain ⟨h0, hA⟩ := H vals u h hI
  have reg := seen_reg hs hE.a_size hE.g_size
  have em : q.m s = countOf q u := by
    unfold Plan.m countOf
    cases q.count with
    | none => rfl
    | some r => exact congrArg BitVec.toNat (reg r)
  refine steps_ok hE hk (by decide) (by rw [em]; exact h0) fun a ha => ?_
  unfold Reach.Room
  rw [em, reg]; exact hA a ha

/-- **The control registers in every call**, from the check of the text. -/
theorem modes_given {g : Mir.Foreign} {k : KernelSpec} (q : Plan) (e : Nat) (he : k.labels.lookup k.entry = some e) (hk : Vspa.Machine.Walk.okModes k.code k.loopEnd q e = true)
    (H : ∀ vals u, Argued g vals u → 0 < countOf q u) (p : Vspa.Machine.MProg) (s : KSt) (e' : Nat) (vals : List Word) (u : St) (he' : k.labels.lookup k.entry = some e')
    (hE : Entered p k.code k.loopEnd e' s) (hs : SeenAs s u) (h : Argued g vals u) (hm : Vspa.Machine.Full.modesOk s = true) (h3 : s.mode.size = 3) : Vspa.Machine.Walk.FftModes p s := by
  obtain rfl : e = e' := Option.some.inj (he.symm.trans he')
  have reg := seen_reg hs hE.a_size hE.g_size
  have em : q.m s = countOf q u := by
    unfold Plan.m countOf
    cases q.count with
    | none => rfl
    | some r => exact congrArg BitVec.toNat (reg r)
  unfold Vspa.Machine.Full.modesOk at hm
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at hm
  exact Vspa.Machine.Walk.modes_checked hE hk (by rw [em]; exact H vals u h) h3 hm.1.1 hm.1.2 hm.2

/-- `N` consecutive words from `y` on, written with `wordWrites`, are words that are written. -/
theorem wordIn_run (y N : Nat) (hy : y % 2 = 0) (f : Nat → Word) (i : Nat) (hi : i < N) :
    WordIn ((List.range N).flatMap fun j => wordWrites (y + 2 * j) (f j)) (y / 2 + i) := by
  have e : y + 2 * i - (y + 2 * i) % 2 = 2 * (y / 2 + i) := by omega
  have h : ∀ q ∈ wordWrites (y + 2 * i) (f i), q ∈ (List.range N).flatMap fun j => wordWrites (y + 2 * j) (f j) :=
    fun q hq => List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hq⟩
  exact ⟨⟨_, h _ (List.mem_cons_self ..), e⟩, ⟨_, h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), congrArg (· + 1) e⟩⟩

end

/-! ## The list of a project -/

/-- **The own kernels of a project.** The theorems on the whole machine have it as an argument. The names are different, and none is taken. -/
class Own where
  list : List FullKernel
  names : (list.map (·.g.sym)).Nodup
  free : (list.map (·.g.sym)).all (fun n => !takenNames.contains n) = true

/-- A program that calls none. -/
@[reducible] def Own.none : Own := ⟨[], List.nodup_nil, rfl⟩

/-- Their outputs, for `outAt`. -/
instance Own.outs [O : Own] : Outs where
  names := O.list.map (·.g.sym)
  out n u x := ∃ k ∈ O.list, k.g.sym = n ∧ k.out u x
  free := O.free
  regs := fun ha hg hm x ⟨k, hk, hn, h⟩ => ⟨k, hk, hn, k.out_regs ha hg hm x h⟩

theorem Own.inj [O : Own] {i j : Fin O.list.length} (h : O.list[i].g.sym = O.list[j].g.sym) : i = j := by
  have := (List.getElem_inj (h₀ := by rw [List.length_map]; exact i.isLt) (h₁ := by rw [List.length_map]; exact j.isLt) O.names).mp
    (by simpa using h : (O.list.map (·.g.sym))[i.val]'_ = (O.list.map (·.g.sym))[j.val]'_)
  exact Fin.ext this

theorem Own.outAt [O : Own] (i : Fin O.list.length) (u : St) (x : Nat) : Vspa.Backend.outAt O.list[i].g.sym u x ↔ O.list[i].out u x := by
  refine (outAt_own (List.mem_map.mpr ⟨_, List.getElem_mem i.isLt, rfl⟩) u x).trans ?_
  constructor
  · rintro ⟨k, hk, hn, h⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
    have : (⟨j, hj⟩ : Fin O.list.length) = i := Own.inj hn
    rw [← this]; exact h
  · exact fun h => ⟨_, List.getElem_mem i.isLt, rfl, h⟩

end Vspa.Backend
