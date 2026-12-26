/-
A project's own proved kernels (docs/OWN_KERNELS.md): C routines that Rattle code calls and whose proof is in another Lean project.

An `OwnKernel` says what the routine means (`Mir.Foreign`: arguments, precondition, reads, result and writes) and carries a proof that its
run does that. The run is the project's own (`Runs`, on any machine the project has), so nothing here says that the chip does it: for a program
that calls such a routine there is a theorem up to the packed code, with the routine as one step, and none on `Machine/Full.lean`.

- `OwnKernel.eff`: the effect of the call is the state in which that run ends.
- `OwnKernel.fok`: this is an effect as the translation proof wants it (`FOk`).
- `OwnKernel.ksOk`: and as the packing's proof wants it (`KsOk`).
- `okFor`: what has to hold of the names in a list, by evaluation.
-/
import VspaModel.Pack.EntryKernels
import VspaModel.Backend.KernelPremises

variable [Vspa.Backend.Outs]

namespace Vspa.Backend
open Mir Vspa.Pack.BlockRun Vspa.Pack.ProgPacked

/-- The routine's arguments `vals` are in the registers of `u`, and its precondition holds. -/
structure CalledWith (g : Mir.Foreign) (vals : List Word) (u : St) : Prop where
  len : vals.length = g.kinds.length
  quiet : u.Quiet
  jump : u.jump = none
  trap : u.trap = false
  regs : ArgRegs (kindVals .ptr g.kinds vals) (kindVals .int g.kinds vals) u
  pre : g.pre vals u.mem

structure OwnKernel where
  /-- What the routine means for its caller. -/
  g : Mir.Foreign
  /-- The routine's run, from the state at its first op to the one at its return (`pc` does not matter in either). -/
  Runs : St → St → Prop
  /-- Precondition and meaning read only `g.reads`. -/
  reads : g.SemReads
  /-- There is one end at most. -/
  det : ∀ u t t', Runs u t → Runs u t' → t = t'
  /-- **The contract**: called as `g` wants it, the routine returns, and result, memory and the registers that C keeps are as `g` says. -/
  contract : ∀ vals u, CalledWith g vals u → ∃ t, Runs u t ∧ CallEff g vals u t
  /-- The places the kernel knows from the linker. -/
  fixed : List Fixed := []
  /-- The assembler source of the routine, for the comparison with a linked image. -/
  source : String := ""
  /-- `g.pre`, taken apart: each condition with a name. `make prog` proves those it can compute, the others become premises of the theorem under these names. -/
  conds : List CallCond := wholePre g
  covers : ∀ vals m, (∀ c ∈ conds, c.form.holds vals m) → g.pre vals m := by exact fun _ _ h => h _ (List.mem_singleton_self _)

namespace OwnKernel

/-- The state at the first op, whatever the call's address. -/
def start (u : St) : St := { u with pc := 0 }

open Classical in
/-- **The effect of a call**: the state in which the routine's run ends. (Without such a run the state stays; no theorem uses that.) -/
noncomputable def eff (k : OwnKernel) (u : St) : St :=
  if h : ∃ t, k.Runs (start u) t ∧ t.Quiet ∧ t.rs = u.rs then { h.choose with pc := u.pc, jump := u.jump, trap := u.trap } else u

omit [Vspa.Backend.Outs] in
theorem eff_run (k : OwnKernel) {u t : St} (h : k.Runs (start u) t) (hq : t.Quiet) (hr : t.rs = u.rs) :
    k.eff u = { t with pc := u.pc, jump := u.jump, trap := u.trap } := by
  have hx : ∃ t, k.Runs (start u) t ∧ t.Quiet ∧ t.rs = u.rs := ⟨t, h, hq, hr⟩
  unfold eff
  rw [dif_pos hx, k.det _ _ _ hx.choose_spec.1 h]

omit [Vspa.Backend.Outs] in
theorem eff_ctl (k : OwnKernel) (s : St) : (∀ pc, k.eff { s with pc := pc } = { k.eff s with pc := pc }) ∧ (s.Quiet → (k.eff s).Quiet) ∧
    (k.eff s).jump = s.jump ∧ (k.eff s).trap = s.trap ∧ (k.eff s).rs = s.rs := by
  by_cases hx : ∃ t, k.Runs (start s) t ∧ t.Quiet ∧ t.rs = s.rs
  · obtain ⟨t, h, hq, hr⟩ := hx
    refine ⟨fun pc => ?_, ?_⟩
    · rw [k.eff_run h hq hr, k.eff_run (u := { s with pc := pc }) h hq hr]
    · rw [k.eff_run h hq hr]; exact ⟨fun _ => hq, rfl, rfl, hr⟩
  · have e : k.eff s = s := by unfold eff; rw [dif_neg hx]
    have e' : ∀ pc, k.eff { s with pc := pc } = { s with pc := pc } := fun pc => by
      unfold eff; exact dif_neg hx
    rw [e]; exact ⟨e', id, rfl, rfl, rfl⟩

omit [Vspa.Backend.Outs] in
theorem effOk (k : OwnKernel) {vals : List Word} {s : St} (hl : vals.length = k.g.kinds.length) (hp : k.g.pre vals s.mem) :
    EffOk k.g k.eff vals (kindVals .ptr k.g.kinds vals) (kindVals .int k.g.kinds vals) s := by
  intro u hu har
  obtain ⟨t, hr, hc⟩ := k.contract vals (start (kentry u)) (by
    rw [kentry_eq u hu.quiet]
    exact ⟨hl, hu.quiet, rfl, rfl, har, by show k.g.pre vals u.mem; rw [hu.mem]; exact hp⟩)
  rw [k.eff_run hr hc.quiet hc.rs]
  rw [kentry_eq u hu.quiet] at hc ⊢
  refine ⟨⟨hc.quiet, hc.sp.trans hu.sp, hc.rs.trans hu.keeps.rs, ?_, fun h => ?_, fun j hj => (hc.g8 j hj).trans (hu.g8 j hj),
    fun x hx => (hc.a12 x hx).trans (hu.a10 x (by omega) (a12_ne_ta x hx))⟩, rfl, rfl⟩
  · have := hc.mem; rw [show (start { u with trap := false, jump := none }).mem = s.mem from hu.mem] at this; exact this
  · have := hc.res h; rw [show (start { u with trap := false, jump := none }).mem = s.mem from hu.mem] at this; exact this

/-! ## A list of them -/

/-- What each routine of the list asks for: its own `pre`. -/
def pres (L : List OwnKernel) : Asks := fun s =>
  match L.find? (fun k => k.g.sym == s) with
  | some k => k.g.pre
  | none => fun _ _ => True

def syms (L : List OwnKernel) : List String := L.map (·.g.sym)

/-- The conditions of all routines of the list. -/
def allConds (L : List OwnKernel) : List (String × CallCond) := L.flatMap fun k => k.conds.map fun c => (k.g.sym, c)

omit [Vspa.Backend.Outs] in
theorem pres_of (L : List OwnKernel) (s : String) (vals : List Word) (m : Nat → Half) (h : Asks.all (allConds L) s vals m) : pres L s vals m := by
  unfold pres
  cases hk : L.find? (fun k => k.g.sym == s) with
  | some k =>
    have hs : k.g.sym = s := eq_of_beq (List.find?_some (p := fun k : OwnKernel => k.g.sym == s) hk)
    exact k.covers vals m fun c hc => h (k.g.sym, c) (List.mem_flatMap.mpr ⟨k, List.mem_of_find?_eq_some hk, List.mem_map.mpr ⟨c, hc, rfl⟩⟩) hs.symm
  | none => trivial

/-- The effects of the routines in `L`, beside those of `base`. -/
noncomputable def ks (L : List OwnKernel) (base : List (String × (St → St))) : List (String × (St → St)) :=
  L.map (fun k => (k.g.sym, k.eff)) ++ base

/-- The names in `L` are different, and none of them is taken: not by `names` (the routines proved here) and not by the platform's two. None is a kernel's with an
output of its own (`outAt`), so nothing is claimed of what an own kernel stores on the way. -/
def okFor (L : List OwnKernel) (names : List String) : Bool :=
  match L with
  | [] => true
  | k :: r => !names.contains k.g.sym && ((noKer k.g.sym && !Outs.names.contains k.g.sym) && (k.g.sym != panicSym && (k.g.sym != completeSym && okFor r (k.g.sym :: names))))

/-- The `i`-th routine of the list. -/
def nth (L : List OwnKernel) (i : Nat) : Mir.Foreign :=
  match L, i with
  | [], _ => { sym := "", kinds := [], sem := fun _ _ => (0#32, []) }
  | k :: _, 0 => k.g
  | _ :: r, i + 1 => nth r i

theorem okFor_names : ∀ {L : List OwnKernel} {ns : List String}, okFor L ns = true →
    ∀ k ∈ L, k.g.sym ∉ ns ∧ k.g.sym ≠ panicSym ∧ k.g.sym ≠ completeSym
  | k :: r, ns, h, x, hx => by
    simp only [okFor, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at h
    obtain ⟨h1, -, h2, h3, h4⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨fun hm => (by rw [List.contains_iff_mem.mpr hm] at h1; cases h1), h2, h3⟩
    · obtain ⟨a, b⟩ := okFor_names h4 x hx
      exact ⟨fun hm => a (List.mem_cons_of_mem _ hm), b⟩

theorem lookup_own : ∀ {L : List OwnKernel} {ns : List String} (base : List (String × (St → St))), okFor L ns = true → ∀ i, i < L.length →
    ∃ k ∈ L, nth L i = k.g ∧ (ks L base).lookup k.g.sym = some k.eff
  | k :: _, _, _, _, 0, _ => ⟨k, List.mem_cons_self .., rfl, by simp [ks]⟩
  | k :: r, ns, base, h, i + 1, hi => by
    simp only [okFor, Bool.and_eq_true] at h
    obtain ⟨x, hx, e1, e2⟩ := lookup_own base h.2.2.2.2 i (Nat.lt_of_succ_lt_succ hi)
    refine ⟨x, List.mem_cons_of_mem _ hx, e1, ?_⟩
    have hne : x.g.sym ≠ k.g.sym := fun e => (okFor_names h.2.2.2.2 x hx).1 (e ▸ List.mem_cons_self ..)
    show ((k.g.sym, k.eff) :: ks r base).lookup x.g.sym = _
    rw [List.lookup_cons, beq_false_of_ne hne]; exact e2

omit [Vspa.Backend.Outs] in
theorem lookup_base : ∀ {L : List OwnKernel} {base : List (String × (St → St))} {n : String}, (∀ k ∈ L, k.g.sym ≠ n) →
    (ks L base).lookup n = base.lookup n
  | [], _, _, _ => rfl
  | k :: r, base, n, h => by
    show ((k.g.sym, k.eff) :: ks r base).lookup n = _
    rw [List.lookup_cons, beq_false_of_ne (h k (List.mem_cons_self ..)).symm]
    exact lookup_base fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem okFor_no : ∀ {L : List OwnKernel} {ns : List String}, okFor L ns = true → ∀ k ∈ L, noKer k.g.sym = true ∧ k.g.sym ∉ Outs.names
  | k :: r, ns, h, x, hx => by
    simp only [okFor, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h.2.1.1, fun q => by rw [List.contains_iff_mem.mpr q] at h; exact absurd h.2.1.2 (by decide)⟩
    · exact okFor_no h.2.2.2.2 x hx

/-- **A routine of the list is one as the translation proof wants it.** -/
theorem fok {L : List OwnKernel} {ns : List String} (base : List (String × (St → St))) (h : okFor L ns = true) (i : Nat) (hi : i < L.length) :
    FOk (ks L base) (nth L i) := by
  obtain ⟨k, hm, e, hk⟩ := lookup_own base h i hi
  rw [e]
  exact ⟨⟨k.reads, fun _ _ _ _ u _ _ x q => (outAt_no (okFor_no h k hm).1 (okFor_no h k hm).2 u x q).elim⟩, fun vals hl s hp _ => ⟨k.eff, hk, k.effOk hl hp⟩⟩

/-- The routines proved here stay so beside the list. -/
theorem fok_base {L : List OwnKernel} {ns : List String} {base : List (String × (St → St))} (h : okFor L ns = true) {g : Mir.Foreign}
    (hg : g.sym ∈ ns ∨ g.sym = completeSym) (hF : FOk base g) : FOk (ks L base) g := by
  refine ⟨hF.1, fun vals hl s hp hI => ?_⟩
  obtain ⟨eff, he, hE⟩ := hF.2 vals hl s hp hI
  refine ⟨eff, ?_, hE⟩
  rw [lookup_base fun k hk e => ?_]; · exact he
  obtain ⟨a, -, b⟩ := okFor_names h k hk
  exact hg.elim (fun hg => a (e ▸ hg)) fun hg => b (e.trans hg)

omit [Vspa.Backend.Outs] in
theorem ksOk {base : List (String × (St → St))} (hb : KsOk base) : ∀ L : List OwnKernel, KsOk (ks L base)
  | [] => hb
  | k :: r => by
    intro name eff h s
    have h : ((k.g.sym, k.eff) :: ks r base).lookup name = some eff := h
    rw [List.lookup_cons] at h
    split at h
    · cases h; exact k.eff_ctl s
    · exact ksOk hb r name eff h s

theorem no_panic {L : List OwnKernel} {ns : List String} {base : List (String × (St → St))} (h : okFor L ns = true)
    (hb : base.lookup panicSym = none) : (ks L base).lookup panicSym = none := by
  rw [lookup_base fun k hk => (okFor_names h k hk).2.1]; exact hb

end OwnKernel


omit [Vspa.Backend.Outs] in
theorem knownNames_eq : knownKernels.map (·.1) = knownNames := rfl

end Vspa.Backend
