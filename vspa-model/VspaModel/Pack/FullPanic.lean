/-
A panic on the whole-program machine (docs/PROOFS.md, "The kernels in the run").

`full_machine` (`FullRun.lean`) speaks of runs that call kernels only. Here the text may also call `rattle_panic`,
which is one more segment of the program: the three ops of `panicCode` (`ProgPanic.lean`), run by `Full.step` like
everything else. It returns, and the program goes back to C on its panic exit. So no run of a program with homes
leaves the text any more. A program with an entry of its own has two such routines (`FullWake.lean`), so the theorem is for a list of them (`Aux`).

The proof is that of `full_machine` with one more kind of call (`Call`), whose outcome is fixed.
-/
import VspaModel.Pack.FullCheck
import VspaModel.Pack.ProgMem

variable [Vspa.Backend.Own]

namespace Vspa.Pack.FullRun
open Vspa.Backend Vspa.Backend.FullStep Vspa.Proofs Vspa.Pack.BlockRun Vspa.Pack.ScalarSim Vspa.Pack.BlockEnd
  Vspa.Pack.ScalarSound Vspa.Pack.PackedMachine Vspa.Pack.ProgPacked
open Vspa.Machine.Full (SOp Tgt halfAt)
open Vspa.Pack.MemRun Vspa.Pack.MemOrder
open Vspa.Machine (Instr)
open Vspa.Backend.Mir (panicSym noHid)

/-- `rattle_panic` as a segment, `g_panicked` at the half-word `x`. -/
def panicSeg (x : Nat) : Vspa.Machine.Full.Seg where
  p := { file := "rattle_panic", bundles := #[], code := #[[.rts], [], []], labels := [("_rattle_panic", 0)], loopEnd := [] }
  ext := #[[], [.stAbs x (.imm 1)], []]

variable {T : Txt}

/-- **`rattle_panic` runs and returns**, and does what `panicSet` says. -/
theorem panic_ok {pb : PProg} {I : Image} (M : Img T pb I) {base : List Nat} {F : FSt} {u : Backend.St} {i x : Nat}
    (hx : x % 2 = 0) (h : Entry (T := T) (panicSeg x) 0 base F u i) (hf : u.flagsP = none) (hj : u.jump = none) (ht : u.trap = false) :
    ∃ F', Through T.P (fun X => (halfAt X.m = u.mem ∨ halfAt X.m = (panicSet x u).mem) ∧ X.seg = F.seg) F F' ∧ At T base F' { panicSet x u with pc := retP pb u.pc } (i + 3) ∧
      Idle base F' { panicSet x u with pc := retP pb u.pc } := by
  have hret : retP pb u.pc = T.ad (i + 3) := by
    have hlt := h.lt
    unfold retP
    rw [h.upc, M.next i (by omega), M.next (i + 1) (by omega), M.next (i + 2) (by omega)]
  have hage : ∀ s : Backend.St, s.pending = [] → s.flagsP = none → age s = s := by
    intro s h1 h2; obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap, lc⟩ := s
    simp only at h1 h2; subst h1 h2; rfl
  have hau := hage u h.pend hf
  -- the `rts`
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := after_ctl true F
  obtain ⟨m1, c1⟩ := idle_match h.data h.core true ((F.odd.map (· + 1)).filter (· < 3)) F.m.g
  rw [hau] at m1
  have g1 : Goes T.P F (after true F) := by
    refine ⟨h.halted, h.out, ?_⟩
    rw [step_eq T.P F (panicSeg x) [] true h.seg (by rw [h.pc]; rfl) (by rw [h.pc]; rfl) h.core.loops h.core.modes (fun _ => h.mjump) ?_]
    · show Vspa.Machine.Full.control F (after true F) = _
      have mh : (after true F).m.halted = false := by show (idle true F.m).halted = false; rw [idle_halted, h.mjump]
      unfold Vspa.Machine.Full.control; rw [h.jump]; simp only [mh]; rfl
    · unfold Vspa.Machine.Full.jumpClash; rw [h.jump, h.mjump]; rfl
  generalize hF1 : after true F = F1 at *
  have m1 : Match u F1 := by rw [← hF1]; exact m1
  have c1 : Core F1.m := by rw [← hF1]; exact c1
  have p1 : F1.m.pc = 1 := by
    rw [← hF1]; show (idle true F.m).pc = 1; rw [idle_pc _ _ (by rw [h.mjump]; intro x h; cases h), h.pc]
  have j1 : F1.m.jump = some (1, none) := by rw [← hF1]; rfl
  have o1 : F1.odd = [] := by rw [← hF1]; show (F.odd.map (· + 1)).filter (· < 3) = []; rw [h.odd]; rfl
  -- the store in its delay bundle
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := after_ctl false F1
  obtain ⟨m2, c2⟩ := idle_match m1 c1 false ((F1.odd.map (· + 1)).filter (· < 3)) F1.m.g
  rw [hau] at m2
  obtain ⟨F2, hF2⟩ : ∃ F2, F2 = { after false F1 with m := Vspa.Machine.Full.store (after false F1).m x false 1#32 } := ⟨_, rfl⟩
  have g2 : Goes T.P F1 F2 := by
    refine ⟨a6.trans h.halted, a5.trans h.out, ?_⟩
    rw [step_eq T.P F1 (panicSeg x) [.stAbs x (.imm 1)] false (by rw [a1]; exact h.seg) (by rw [p1]; rfl) (by rw [p1]; rfl)
      c1.loops c1.modes (fun h => nomatch h) rfl]
    have : Vspa.Machine.Full.exec T.P F1 (after false F1) (.stAbs x (.imm 1)) = .ok F2 := by
      show (if x % 2 = 0 then (pure _ : Vspa.Machine.M FSt) else _) = _
      rw [if_pos hx, hF2]; rfl
    rw [List.foldlM_cons, this]
    show Vspa.Machine.Full.control F1 F2 = .ok F2
    have mh : F2.m.halted = false := by rw [hF2]; show (idle false F1.m).halted = false; rw [idle_halted, j1]; rfl
    unfold Vspa.Machine.Full.control; rw [a4, h.jump]; simp only [mh]; rfl
  have m2 : Match (panicSet x u) F2 := by
    rw [hF2]
    exact ⟨Regs.storeW m2.regs x 1#32, m2.pend, m2.flying, m2.sp, m2.flags, m2.flagsP⟩
  have c2 : Core F2.m := by
    rw [hF2]
    exact c2.frame ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ c2.a_size c2.g_size
  have p2 : F2.m.pc = 2 := by
    rw [hF2]; show (idle false F1.m).pc = 2; rw [idle_pc _ _ (by rw [j1]; intro x h; cases h), p1]
  have j2 : F2.m.jump = some (0, none) := by rw [hF2]; show (idle false F1.m).jump = _; rw [idle_jump, j1]; rfl
  have e2 : F2.seg = F1.seg ∧ F2.rs = F1.rs ∧ F2.below = F1.below ∧ F2.jump = F1.jump ∧ F2.out = F1.out ∧ F2.halted = F1.halted := by
    rw [hF2]; exact ⟨b1, b2, b3, b4, b5, b6⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e2
  have hau2 : age (panicSet x u) = panicSet x u := hage _ h.pend hf
  -- the last bundle, and the return
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := after_ctl false F2
  obtain ⟨m3, c3⟩ := idle_match m2 c2 false ((F2.odd.map (· + 1)).filter (· < 3)) F2.m.g
  rw [hau2] at m3
  obtain ⟨F3, hF3⟩ : ∃ F3, F3 = { after false F2 with seg := 0, rs := [], m := { idle false F2.m with pc := i + 3, halted := false } } := ⟨_, rfl⟩
  have g3 : Goes T.P F2 F3 := by
    refine ⟨e6.trans (a6.trans h.halted), e5.trans (a5.trans h.out), ?_⟩
    rw [step_eq T.P F2 (panicSeg x) [] false (by rw [e1, a1]; exact h.seg) (by rw [p2]; rfl) (by rw [p2]; rfl)
      c2.loops c2.modes (fun h => nomatch h) rfl]
    show Vspa.Machine.Full.control F2 (after false F2) = _
    have mh : (after false F2).m.halted = true := by show (idle false F2.m).halted = true; rw [idle_halted, j2]; rfl
    have hrs : (after false F2).rs = [(0, i + 3)] := d2.trans (e2.trans (a2.trans h.rs))
    have hl : (after false F2).m.loops = [] := c3.loops
    unfold Vspa.Machine.Full.control Vspa.Machine.Full.goto
    rw [e4, a4, h.jump]
    simp only [mh, hrs, if_true, hl, hF3]; rfl
  refine ⟨F3, .step ⟨.inl h.data.half, rfl⟩ g1 (.step ⟨.inl m1.half, a1⟩ g2 (.step ⟨.inr m2.half, e1.trans a1⟩ g3 (.refl _))), ?_, ?_⟩
  · rw [hF3]
    exact {
      lt := h.lt, seg := rfl, pc := rfl, spc := hret, trap := ht
      data := m3.ctl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      core := (c3.pc _ _).nl
      out := d5.trans (e5.trans (a5.trans h.out)), halted := d6.trans (e6.trans (a6.trans h.halted)), mhalted := rfl
      below := d3.trans (e3.trans (a3.trans h.below)), rs := rfl
      among := fun y hy => by
        have : y ∈ u.pending := hy
        rw [h.pend] at this; cases this
      early := fun r hr => absurd hr (h.noReg r) }
  · rw [hF3]
    exact ⟨hj, d4.trans (e4.trans (a4.trans h.jump)), by show (idle false F2.m).jump = none; rw [idle_jump, j2]; rfl, h.urs, h.ulc, c3.loops⟩

/-! ## Routines beside the program -/

/-- A scalar routine that is a segment of its own: its symbol, its text, what it does to the scalar state, and what
holds of the machine before each of its bundles, `u` being the scalar state at its entry. -/
structure Aux where
  sym : String
  sg : Vspa.Machine.Full.Seg
  eff : Backend.St → Backend.St
  way : Backend.St → FSt → Prop

/-- **The routine runs and returns, and does what `eff` says**, from every text that calls it. It stays in its own segment. -/
structure AuxOk (a : Aux) : Prop where
  ker : ∀ k : Ker, k.sym ≠ a.sym
  pc : ∀ (s : Backend.St) (x : Nat), a.eff { s with pc := x } = { a.eff s with pc := x }
  keeps : ∀ s : Backend.St, (a.eff s).pending = s.pending ∧ (a.eff s).flagsP = s.flagsP ∧ (a.eff s).jump = s.jump ∧ (a.eff s).trap = s.trap ∧
    (a.eff s).rs = s.rs
  run : ∀ {T : Txt} {pb : PProg} {I : Image}, Img T pb I → ∀ {base : List Nat} {F : FSt} {u : Backend.St} {i : Nat},
    Entry (T := T) a.sg 0 base F u i → u.flagsP = none → u.jump = none → u.trap = false →
    ∃ F', Through T.P (fun X => a.way u X ∧ X.seg = F.seg) F F' ∧ At T base F' { a.eff u with pc := retP pb u.pc } (i + 3) ∧ Idle base F' { a.eff u with pc := retP pb u.pc }

/-- All of a program's, with one text for a symbol. -/
structure AuxsOk (L : List Aux) : Prop where
  ok : ∀ a ∈ L, AuxOk a
  inj : ∀ a ∈ L, ∀ b ∈ L, a.sym = b.sym → a = b

/-- The routines' effects before the kernels'. -/
def auxKs (L : List Aux) (K : List (String × (Backend.St → Backend.St))) : List (String × (Backend.St → Backend.St)) :=
  (L.map fun a => (a.sym, a.eff)) ++ K

/-- `rattle_panic` of a program called from C, `g_panicked` at `x`. -/
def panicAux (x : Nat) : Aux := ⟨panicSym, panicSeg x, panicSet x, fun u X => halfAt X.m = u.mem ∨ halfAt X.m = (panicSet x u).mem⟩

theorem panicAux_ok {x : Nat} (hx : x % 2 = 0) : AuxOk (panicAux x) :=
  ⟨sym_ne, fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun M _ _ _ _ h => panic_ok M hx h⟩

theorem panicAux_all {x : Nat} (hx : x % 2 = 0) : AuxsOk [panicAux x] :=
  ⟨fun a ha => by rw [List.mem_singleton.mp ha]; exact panicAux_ok hx,
    fun a ha b hb _ => by rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]⟩

/-! ## The calls of a program -/

/-- What a program calls: a kernel, or a scalar routine. -/
abbrev Call (L : List Aux) := Ker ⊕ { a : Aux // a ∈ L }

variable {L : List Aux}

def Call.sym : Call L → String
  | .inl k => k.sym
  | .inr a => a.1.sym

theorem Call.sym_inj (hL : AuxsOk L) : ∀ {c d : Call L}, Call.sym c = Call.sym d → c = d
  | .inl _, .inl _, h => congrArg Sum.inl (Ker.sym_inj h)
  | .inl k, .inr a, h => absurd h ((hL.ok a.1 a.2).ker k)
  | .inr a, .inl k, h => absurd h.symm ((hL.ok a.1 a.2).ker k)
  | .inr a, .inr b, h => congrArg Sum.inr (Subtype.ext (hL.inj a.1 a.2 b.1 b.2 h))

/-- What the MIR's contract, or the routine, makes of the state at the call. -/
def Call.eff : Call L → Backend.St → Backend.St
  | .inl k => k.eff
  | .inr a => a.1.eff

/-- The premises of a call: a kernel's contract; for a scalar routine, that no compare is under way. -/
def PreC : Call L × Backend.St → Prop
  | (.inl k, u) => CallPreM (k, u)
  | (.inr _, u) => u.flagsP = none ∧ u.jump = none ∧ u.trap = false

/-- The outcomes: those of a kernel's contract, and the one of a scalar routine. -/
def OkC (pb : PProg) : Call L × Backend.St → Backend.St → Prop
  | (.inl k, u), y => CallOkP pb (k, u) y
  | (.inr a, u), y => y = { a.1.eff u with pc := retP pb u.pc }

/-- The next call from `s` is `c`, and `W` holds of memory up to there. -/
def CallsC (W : (Nat → Half) → Prop) (pb : PProg) (s : Backend.St) (c : Call L × Backend.St) : Prop :=
  ∃ j, AtJsr pb (iter pb j s) (Call.sym c.1) ∧ kentryP (iter pb j s) = c.2 ∧ ∀ k, k ≤ j → W (iter pb k s).mem

/-- `StopsP`, and `W` holds of memory up to there. -/
def StopsW (W : (Nat → Half) → Prop) (pb : PProg) (s t : Backend.St) : Prop :=
  ∃ j, iter pb j s = t ∧ StoppedP pb t ∧ ∀ k, k ≤ j → W (iter pb k s).mem

/-- The next call from `s` is `c`; up to there memory outside `R` stays as it is at `s`, and over the call memory outside `R` and what is hidden for the routine (`Q`). A kernel's output lies in the two. -/
def CallsR (R : Nat → Prop) (Q : String → Nat → Prop) (pb : PProg) (s : Backend.St) (c : Call L × Backend.St) : Prop :=
  CallsC (SameOut R s.mem) pb s c ∧ HopOk (fun x => R x ∨ Q (Call.sym c.1) x) (outAt (Call.sym c.1) c.2) c.2.mem (Call.eff c.1 c.2).mem

variable {W : (Nat → Half) → Prop}

omit [Vspa.Backend.Own] in
theorem AtJsr.stuck {pb : PProg} {s : Backend.St} {n : String} (h : AtJsr pb s n) (k : Nat) : (iter pb (k + 1) s).trap = true := by
  obtain ⟨b, hb, hc⟩ := h.call
  have h1 : (stepB { s with jump := none } b).trap = true := by rw [← stepB_nops, hc]; rfl
  have adv : ∀ x : Backend.St, (advanceP pb.next x).trap = x.trap := by
    intro x; unfold advanceP; split <;> rfl
  have h2 : (oneP pb s).trap = true := by
    unfold oneP
    rw [if_neg (by simp [h.trap]), hb]
    show (advanceP pb.next _).trap = true
    rw [adv, h.jump]; exact h1
  rw [iter, iter_trapped h2]; exact h2

omit [Vspa.Backend.Own] in
theorem callsC_first {pb : PProg} {s : Backend.St} {i j : Nat} {n : String} (h : AtJsr pb (iter pb i s) n)
    (hj : (iter pb j s).trap = false) : j ≤ i := by
  rcases Nat.lt_or_ge i j with h' | h'
  · have := h.stuck (j - i - 1)
    rw [← iter_add, show i + (j - i - 1 + 1) = j by omega, hj] at this; cases this
  · exact h'

theorem callsC_det (hL : AuxsOk L) (pb : PProg) (s : Backend.St) (c c' : Call L × Backend.St) (h : CallsC W pb s c) (h' : CallsC W pb s c') : c = c' := by
  obtain ⟨i, a1, a2, -⟩ := h
  obtain ⟨j, b1, b2, -⟩ := h'
  obtain rfl := Nat.le_antisymm (callsC_first b1 a1.trap) (callsC_first a1 b1.trap)
  obtain ⟨b, hb, hc⟩ := a1.call
  obtain ⟨b', hb', hc'⟩ := b1.call
  rw [hb] at hb'; cases hb'
  rw [hc] at hc'
  have hk : Call.sym c.1 = Call.sym c'.1 := by injection hc' with h; injection h
  exact Prod.ext (Call.sym_inj hL hk) (a2.symm.trans b2)

theorem stopsP_callsC (pb : PProg) (s t : Backend.St) (c : Call L × Backend.St) (h : StopsW W pb s t) : ¬ CallsC W pb s c := by
  obtain ⟨i, rfl, ⟨a2, a3⟩, -⟩ := h
  rintro ⟨j, b1, -, -⟩
  have hij := callsC_first b1 a2
  have hf : oneP pb (iter pb i s) = iter pb i s := by simp [oneP, a2, a3]
  have e : iter pb j s = iter pb i s := by
    rw [show j = i + (j - i) by omega, iter_add, iter_fix hf]
  obtain ⟨b, hb, -⟩ := b1.call
  rw [e, a3] at hb; cases hb

/-! ## A compare is seen after one bundle -/

/-- No compare is under way for longer than the next bundle. -/
def Win (s : Backend.St) : Prop := ∀ x y w, s.flagsP = some (x, y, w) → w ≤ 1

omit [Vspa.Backend.Own] in
theorem Win.of_none {s : Backend.St} (h : s.flagsP = none) : Win s := fun _ _ _ e => by rw [h] at e; cases e

omit [Vspa.Backend.Own] in
theorem Win.age {s : Backend.St} (h : Win s) : (age s).flagsP = none := by
  unfold Vspa.Backend.age
  cases hf : s.flagsP with
  | none => rfl
  | some p =>
    obtain ⟨x, y, w⟩ := p
    have := h x y w hf
    dsimp only; rw [if_pos this]

omit [Vspa.Backend.Own] in
theorem write_flagsP (t : Backend.St) (d : G) (v : Word) (n : Nat) : (t.write d v n).flagsP = t.flagsP := by
  unfold Backend.St.write; split <;> rfl

omit [Vspa.Backend.Own] in
theorem exec_win (s u : Backend.St) (op : Op) (h : Win u) : Win (exec s u op) := by
  have hc : ∀ (x : Word) (y : FlagY) (v : Backend.St), v.flagsP = some (x, y, 1) → Win v := fun x y v e a b w e' => by
    rw [e] at e'; cases e'; exact Nat.le_refl 1
  have hs : ∀ v : Backend.St, v.flagsP = u.flagsP → Win v := fun v e a b w e' => h a b w (e ▸ e')
  cases op <;> first
    | exact hs _ rfl
    | exact hc _ _ _ rfl
    | exact hs _ (write_flagsP _ _ _ _)
    | (unfold exec; dsimp only; split <;> first | exact hs _ rfl | exact hs _ (write_flagsP _ _ _ _))
    | (unfold exec; dsimp only; split <;> (try split) <;> first | exact hs _ rfl | exact hs _ (write_flagsP _ _ _ _))

omit [Vspa.Backend.Own] in
theorem oneP_win {pb : PProg} {s : Backend.St} (h : Win s) : Win (oneP pb s) := by
  have adv : ∀ x : Backend.St, Win x → Win (advanceP pb.next x) := by
    intro x hx; unfold advanceP; split <;> exact hx
  have fold : ∀ (b : List Op) (s u : Backend.St), Win u → Win (b.foldl (exec s) u) := by
    intro b s; induction b with
    | nil => exact fun _ h => h
    | cons o b ih => exact fun u h => ih _ (exec_win s u o h)
  unfold oneP
  split
  · exact h
  · split
    · exact h
    · refine adv _ ?_
      have hB := fun b : List Op => fold b { s with jump := none } (age { s with jump := none }) (Win.of_none (Win.age (s := { s with jump := none }) h))
      split <;> exact hB _

/-! ## Runs over both kinds of calls -/

omit [Vspa.Backend.Own] in
theorem lookup_panic (L : List (String × (Backend.St → Backend.St))) (K : Backend.St → Backend.St) (name : String) :
    ((panicSym, K) :: L).lookup name = if name = panicSym then some K else L.lookup name := by
  rw [List.lookup_cons]
  by_cases h : name = panicSym
  · rw [if_pos h, h, beq_self_eq_true]
  · rw [if_neg h, beq_false_of_ne h]

omit [Vspa.Backend.Own] in
theorem auxKs_mem {K : List (String × (Backend.St → Backend.St))} : ∀ {L : List Aux} {name : String} {eff : Backend.St → Backend.St},
    (auxKs L K).lookup name = some eff → (∃ a ∈ L, a.sym = name ∧ a.eff = eff) ∨ K.lookup name = some eff
  | [], _, _, h => .inr h
  | a :: L, name, eff, h => by
    have h : ((a.sym, a.eff) :: auxKs L K).lookup name = some eff := h
    rw [List.lookup_cons] at h
    split at h
    · next hn => cases h; exact .inl ⟨a, List.mem_cons_self .., (eq_of_beq hn).symm, rfl⟩
    · exact (auxKs_mem h).imp (fun ⟨b, hb, h⟩ => ⟨b, List.mem_cons_of_mem _ hb, h⟩) id

theorem StepsP.toRunsC {pb : PProg} (hL : AuxsOk L) {e : Call L × Backend.St → Backend.St} (he : ∀ c, PreC c → OkC pb c (e c))
    {R : Nat → Prop} {Q : String → Nat → Prop} {S : Backend.St → Prop} (hS : SafeP R Q pb (auxKs L (ksOf fun c => e (.inl c.1, c.2))) S)
    {s t : Backend.St} (h : StepsP pb (auxKs L (ksOf fun c => e (.inl c.1, c.2))) s t)
    (hs : StoppedP pb t) (hw : Win s) (h0 : S s) :
    Oracle.Runs (CallsR R Q pb) (fun s t => StopsW (SameOut R s.mem) pb s t) PreC e s t := by
  have cons : ∀ {s : Backend.St} {i : Nat}, SameOut R s.mem (oneP pb s).mem → (∀ k, k ≤ i → SameOut R (oneP pb s).mem (iter pb k (oneP pb s)).mem) →
      ∀ k, k ≤ i + 1 → SameOut R s.mem (iter pb k s).mem :=
    fun h h' k hk => match k, hk with
    | 0, _ => .refl _
    | k + 1, hk => h.trans (h' k (by omega))
  induction h with
  | refl s => exact .done ⟨0, rfl, hs, fun k hk => by
      obtain rfl : k = 0 := by omega
      exact .refl _⟩
  | @step s t rest ih =>
    have hnc : ∀ name, ¬ CallAt pb s name := by
      intro name hc
      have A : AtJsr pb s name := ⟨(hS.call s name h0 hc).1, hS.trap s h0, hc.1, hc.2⟩
      have := StepsP.trapped rest (A.stuck 0)
      rw [hs.1] at this; cases this
    obtain ⟨g0, g1⟩ := hS.one s h0 hnc
    cases ih hs (oneP_win hw) g0 with
    | done h => obtain ⟨i, a1, a2, a3⟩ := h; exact .done ⟨i + 1, a1, a2, cons g1 a3⟩
    | call h hp rest => obtain ⟨⟨i, a1, a2, a3⟩, a4⟩ := h; exact .call ⟨⟨i + 1, a1, a2, cons g1 a3⟩, a4⟩ hp rest
  | @call s t b name eff htr hj hb hc hd hk hrest ih =>
    obtain ⟨-, eff', q1, g0, g1⟩ := hS.call s name h0 ⟨hj, b, hb, hc⟩
    rw [hk] at q1; cases q1
    have z : ∀ k, k ≤ 0 → SameOut R s.mem (iter pb k s).mem := fun k hk => by
      obtain rfl : k = 0 := by omega
      exact .refl _
    rcases auxKs_mem hk with ⟨a, ha, rfl, rfl⟩ | hk
    · have hf : (kentryP s).flagsP = none := (Win.of_none (Win.of_none hw.age).age).age
      have hp : PreC ((.inr ⟨a, ha⟩ : Call L), kentryP s) := ⟨hf, hj, htr⟩
      refine .call (c := ((.inr ⟨a, ha⟩ : Call L), kentryP s)) ⟨⟨0, ⟨hd, htr, hj, b, hb, by exact hc⟩, rfl, z⟩, g1⟩ hp ?_
      have E : e (.inr ⟨a, ha⟩, kentryP s) = hopP pb.next a.eff s := he _ hp
      rw [E]; exact ih hs (Win.of_none (((hL.ok a ha).keeps _).2.1.trans hf)) g0
    · obtain ⟨k, rfl, rfl⟩ := ksOf_mem _ _ _ hk
      by_cases hp : CallPreM (k, kentryP s)
      · have O : CallOkP pb (k, kentryP s) (e (.inl k, kentryP s)) := he (.inl k, kentryP s) hp
        have E : hopP pb.next (Backend.effOf (fun c => e (.inl c.1, c.2)) k) s = e (.inl k, kentryP s) := by
          show { Backend.effOf (fun c => e (.inl c.1, c.2)) k (kentryP s) with pc := retP pb s.pc } = _
          rw [show Backend.effOf (fun c => e (.inl c.1, c.2)) k (kentryP s) = e (.inl k, kentryP s) from if_pos hp]
          have := O.pc
          rw [show (k, kentryP s).2.pc = s.pc from rfl] at this
          rw [← this]
        refine .call (c := ((.inl k : Call L), kentryP s)) ⟨⟨0, ⟨hd, htr, hj, b, hb, by exact hc⟩, rfl, z⟩, by
          rw [E] at g1; exact O.ok.mem ▸ g1⟩ hp ?_
        rw [← E]; exact ih hs (by rw [E]; exact Win.of_none O.ok.quiet.2) g0
      · exfalso
        have E : hopP pb.next (Backend.effOf (fun c => e (.inl c.1, c.2)) k) s = { kentryP s with trap := true, pc := retP pb s.pc } := by
          show { Backend.effOf (fun c => e (.inl c.1, c.2)) k (kentryP s) with pc := retP pb s.pc } = _
          rw [show Backend.effOf (fun c => e (.inl c.1, c.2)) k (kentryP s) = { kentryP s with trap := true } from if_neg hp]
        rw [E] at hrest
        have := StepsP.trapped hrest rfl
        rw [hs.1] at this; cases this

theorem ksAt_aux {φ : Nat → Nat} {K K' : List (String × (Backend.St → Backend.St))} (h : KsAt φ K K') :
    ∀ {L : List Aux}, (∀ a ∈ L, AuxOk a) → KsAt φ (auxKs L K) (auxKs L K')
  | [], _ => h
  | a :: L, hL => by
    intro name eff hk
    have ih := ksAt_aux h fun b hb => hL b (List.mem_cons_of_mem _ hb)
    have hk : ((a.sym, a.eff) :: auxKs L K).lookup name = some eff := hk
    show (∃ eff', ((a.sym, a.eff) :: auxKs L K').lookup name = some eff' ∧ _) ∧ _
    rw [List.lookup_cons] at hk ⊢
    split at hk
    · next hn =>
      cases hk
      have A := hL a (List.mem_cons_self ..)
      refine ⟨⟨_, rfl, fun s x => by rw [A.pc]⟩, fun s hq hj _ => ?_⟩
      obtain ⟨k1, k2, k3, -, k5⟩ := A.keeps s
      exact ⟨⟨k1.trans hq.1, k2.trans hq.2⟩, k3.trans hj, k5⟩
    · exact ih name eff hk

/-- Every call of a scalar routine in the text goes to its segment. -/
def Linked (T : Txt) (L : List Aux) : Prop := ∀ i, i < T.n → ∀ a ∈ L, T.bun i = [.jsrExt a.sym] →
  ∃ ks, T.sg.p.code[i]? = some [] ∧ T.sg.ext[i]?.getD [] = [.jsr (.loc ks 0)] ∧ T.P.segs[ks]? = some a.sg ∧
    T.bun (i + 1) = [] ∧ T.bun (i + 2) = [] ∧ i + 3 < T.n ∧ ∀ r, T.bun (i + 3) ≠ [.jmpR r]

/-- **Where the machine is before a bundle, and what is known of memory there**: in the program's own text, where `W` holds of memory; in a kernel,
between its entry `E` and its return `B`, where `W` holds of memory too (`ker_stores`); or in a scalar routine that was entered at `E`, where `W` holds of memory at the entry
and `way` says the rest. -/
inductive Vis (T : Txt) (I : Image) (L : List Aux) (base : List Nat) (W : (Nat → Half) → Prop) (X : FSt) : Prop
  | own (h : Own W X)
  | ker (k : Ker) (u : Backend.St) (i : Nat) (E B : FSt) (entry : EntryK (T := T) I base E k u i) (pre : CallPreM (k, u)) (mem : W (halfAt E.m))
      (here : W (halfAt X.m)) (from_ : Reach T.P E X) (to : Reach T.P X B) (back : B.seg = 0) (inside : InKer T.P (I.prog k) E X)
  | aux (a : Aux) (ha : a ∈ L) (u : Backend.St) (i : Nat) (E : FSt) (entry : Entry (T := T) a.sg 0 base E u i)
      (pre : u.flagsP = none ∧ u.jump = none ∧ u.trap = false) (mem : W (halfAt E.m)) (way : a.way u X) (seg : X.seg = E.seg)

/-- What is kept of the machine when a scalar routine has returned. -/
structure Again (below : Nat) (F : FSt) : Prop where
  halted : F.halted = false
  below : F.below = below
  flagsP : F.flagsP = none

/-- **A run from call to call.** From `F`, and then from the return of each scalar routine, up to the entry of the next or to the end, memory outside `R` stays as it is at the
beginning of that stretch: `V` holds of every state, for memories that differ in `R` only. A call changes memory by the routine's effect, and in `R` and `Q` only.
So what is in `Q` and not in `R` is written by a routine of `L` or not at all. `o` puts the program's machine into a larger one. -/
inductive Legs (P : Vspa.Machine.Full.Prog) (V : ((Nat → Half) → Prop) → FSt → Prop) (o : FSt → FSt) (T : Txt) (L : List Aux) (base : List Nat) (R : Nat → Prop)
    (Q : String → Nat → Prop) : FSt → FSt → Prop
  | last {F X : FSt} (h : Through P (V (SameOut R (halfAt F.m))) F X) (mem : SameOut R (halfAt F.m) (halfAt X.m)) : Legs P V o T L base R Q F X
  | call {F E B X : FSt} (a : Aux) (ha : a ∈ L) (u : Backend.St) (i : Nat) (h : Through P (V (SameOut R (halfAt F.m))) F (o E))
      (mem : SameOut R (halfAt F.m) (halfAt (o E).m)) (entry : Entry (T := T) a.sg 0 base E u i) (pre : u.flagsP = none ∧ u.jump = none ∧ u.trap = false)
      (way : Through P (fun X => ∃ Y, (a.way u Y ∧ Y.seg = E.seg) ∧ X = o Y) (o E) (o B)) (done : halfAt (o B).m = (a.eff u).mem)
      (only : SameOut (fun x => R x ∨ Q a.sym x) (halfAt (o E).m) (halfAt (o B).m)) (again : Again base.length B)
      (rest : Legs P V o T L base R Q (o B) X) : Legs P V o T L base R Q F X

theorem Vis.mono {T : Txt} {I : Image} {L L' : List Aux} {base : List Nat} {W W' : (Nat → Half) → Prop} {X : FSt} (h : Vis T I L base W X)
    (hW : ∀ m, W m → W' m) (hL : ∀ a ∈ L, a ∈ L') : Vis T I L' base W' X := by
  cases h with
  | own h => exact .own ⟨h.1, hW _ h.2⟩
  | ker k u i E B h1 h2 h3 h h4 h5 h6 h7 => exact .ker k u i E B h1 h2 (hW _ h3) (hW _ h) h4 h5 h6 h7
  | aux a ha u i E h1 h2 h3 h4 h5 => exact .aux a (hL a ha) u i E h1 h2 (hW _ h3) h4 h5

/-- Outside the scalar routines `W` holds of memory, in the kernels too. -/
theorem Vis.mem {T : Txt} {I : Image} {base : List Nat} {W : (Nat → Half) → Prop} {X : FSt} (h : Vis T I [] base W X) : W (halfAt X.m) := by
  cases h with
  | own h => exact h.2
  | ker _ _ _ _ _ _ _ _ h => exact h
  | aux _ ha => cases ha

section
variable {P : Vspa.Machine.Full.Prog} {V : ((Nat → Half) → Prop) → FSt → Prop} {o : FSt → FSt} {base : List Nat} {R : Nat → Prop} {Q : String → Nat → Prop}

omit [Vspa.Backend.Own] in
/-- Bundles that write in `R` only, before the run. -/
theorem Legs.pre (hV : ∀ {W W' : (Nat → Half) → Prop} {X}, (∀ m, W m → W' m) → V W X → V W' X) {F F1 X : FSt} (h : Through P (V (SameOut R (halfAt F.m))) F F1)
    (hm : SameOut R (halfAt F.m) (halfAt F1.m)) (g : Legs P V o T L base R Q F1 X) : Legs P V o T L base R Q F X := by
  cases g with
  | last h' m' => exact .last (h.trans (h'.mono fun X q => hV (fun m q => hm.trans q) q)) (hm.trans m')
  | call a ha u i h' m' e p w d y ag r => exact .call a ha u i (h.trans (h'.mono fun X q => hV (fun m q => hm.trans q) q)) (hm.trans m') e p w d y ag r

omit [Vspa.Backend.Own] in
/-- Bundles that write in `R` only, behind the run. -/
theorem Legs.post (hV : ∀ {W W' : (Nat → Half) → Prop} {X}, (∀ m, W m → W' m) → V W X → V W' X) {F X X1 : FSt} (g : Legs P V o T L base R Q F X)
    (h : Through P (V (SameOut R (halfAt X.m))) X X1) (hm : SameOut R (halfAt X.m) (halfAt X1.m)) : Legs P V o T L base R Q F X1 := by
  induction g with
  | last h' m' => exact .last (h'.trans (h.mono fun X q => hV (fun m q => m'.trans q) q)) (m'.trans hm)
  | call a ha u i h' m' e p w d y ag _ ih => exact .call a ha u i h' m' e p w d y ag (ih h hm)
end

/-- **From every effect to the text, the scalar routines included**: `full_machine` for a text whose calls of them are linked, with every state on
the way, call by call (`Legs`). `Q` is what a scalar routine may write although the original's `StepsIn` does not say so of the program: then the text's own bundles do not write there. -/
theorem full_legs {prog : Array Op} {pb : PProg} (segs : (a : Nat) → Option (Seg prog pb a))
    (hP : POk prog pb segs) (hout : ∀ x, prog[x]? = none → pb.bundle x = none) (hM : ∀ a g, segs a = some g → MemOk g) (I : Image) (M : Img T pb I)
    (hL : AuxsOk L) (hK : Linked T L)
    (s : Backend.St) (F : FSt) (ret : Nat) (rest : List Nat) (i : Nat) (h0 : At T (ret :: rest) F s i)
    (w0 : Idle (ret :: rest) F s) (hb : Bd prog segs s.pc) (hq : s.Quiet) (hrs : ∀ x ∈ ret :: rest, Bd prog segs x)
    (hret : pb.bundle ret = none) (hd : (ret :: rest).length < 16) (Post : Backend.St → Prop)
    (hpost : ∀ t, Post t → t.rs = rest) {R : Nat → Prop} {Q : String → Nat → Prop} (hQ : ∀ (k : Ker) x, ¬ Q k.sym x)
    (H : ∀ e : Ker × Backend.St → Backend.St, (∀ c, CallPreM c → CallOk c.1 c.2 (e c)) →
      ∃ t, StepsIn R Q prog (auxKs L (ksOf e)) s t ∧ Stopped prog t ∧ Post t) :
    ∃ t F', Legs T.P (Vis T I [] (ret :: rest)) id T L (ret :: rest) R Q F F' ∧ Fin ret rest F' t ∧ Post t := by
  classical
  obtain ⟨φ, hφ⟩ := hP.sites
  let V : Backend.St → FSt → Prop := fun y => Vis T I [] (ret :: rest) (SameOut R y.mem)
  let EntryC : Call L × Backend.St → FSt → Prop := fun c F => ∃ i, match c.1 with
    | .inl k => EntryK (T := T) I (ret :: rest) F k c.2 i
    | .inr a => Entry (T := T) a.1.sg 0 (ret :: rest) F c.2 i
  let Way : Call L × Backend.St → FSt → FSt → Prop := fun c F F' => match c.1 with
    | .inl k => Through T.P (Vis T I [] (ret :: rest) (SameOut (fun x => R x ∨ outAt k.sym c.2 x) c.2.mem)) F F'
    | .inr a => Through T.P (fun X => a.1.way c.2 X ∧ X.seg = F.seg) F F'
  let adv : Backend.St → FSt → FSt := fun y F =>
    if h : ∃ F' c, CallsR R Q pb y c ∧ Through T.P (V y) F F' ∧ EntryC c F' then h.choose else F
  let real : Call L × Backend.St → FSt → Backend.St × FSt := fun c F =>
    if h : ∃ (y : Backend.St × FSt), Way c F y.2 ∧ Keeps T (ret :: rest) y.1 y.2 ∧ OkC pb c y.1 then h.choose
    else ({ c.2 with trap := true }, F)
  have entM : ∀ {c F}, EntryC c F → halfAt F.m = c.2.mem := by
    rintro ⟨c | a, u⟩ F ⟨i, h⟩
    · obtain ⟨_, _, q⟩ := h; exact q.data.half
    · exact h.data.half
  have reach : ∀ y F c, Keeps T (ret :: rest) y F → CallsR R Q pb y c → ∃ F', Through T.P (V y) F F' ∧ EntryC c F' := by
    rintro y F ⟨c, u⟩ hk ⟨⟨j, h1, h2, h3⟩, -⟩
    have h2 : kentryP (iter pb j y) = u := h2
    rcases hk with ht | ⟨i, ha, hw⟩
    · have := h1.trap; rw [iter_trapped ht, ht] at this; cases this
    · obtain ⟨F1, r1, f | ⟨i', a', w'⟩⟩ := run_ok M hret j F y i ha (.inl (.inl hw)) (.inl ⟨_, h1⟩) h3
      · exfalso
        obtain ⟨b, hb, -⟩ := h1.call
        rw [f.pc, hret] at hb; cases hb
      · have hF1 : SameOut R y.mem (halfAt F1.m) := by rw [a'.data.half]; exact h3 j (Nat.le_refl _)
        have r1 : Through T.P (V y) F F1 := r1.mono fun X h => .own h
        have r2V : ∀ {F2 : FSt}, Through T.P (fun X => X.seg = 0 ∧ halfAt X.m = halfAt F1.m) F1 F2 → Through T.P (V y) F1 F2 :=
          fun r => r.mono fun X h => .own ⟨h.1, by rw [h.2]; exact hF1⟩
        cases c with
        | inl k =>
          obtain ⟨F2, r2, e2⟩ := call_ok M a' w' (k := k) ⟨h1.room, h1.trap, h1.jump, h1.call⟩
          exact ⟨F2, r1.trans (r2V r2), i', by rw [← h2]; exact e2⟩
        | inr a =>
          have hbn : T.bun i' = [.jsrExt a.1.sym] := by
            obtain ⟨b, hb, hf⟩ := h1.call
            obtain ⟨b', hb', hf'⟩ := M.at_ i' a'.lt
            rw [a'.spc, hb'] at hb; cases hb
            exact hf'.symm.trans hf
          obtain ⟨ks, l1, l2, l3, l4, l5, l6, l7⟩ := hK i' a'.lt a.1 a.2 hbn
          have hct := M.ctl a'.lt hbn
          obtain ⟨F2, r2, e2⟩ := jsr_ok M a' w' h1.room hct l1 l2 l3 l4 l5 l6 l7
          exact ⟨F2, r1.trans (r2V r2), i', by rw [← h2]; exact e2⟩
  have hadv' : ∀ y F c, Keeps T (ret :: rest) y F → CallsR R Q pb y c → Through T.P (V y) F (adv y F) ∧ EntryC c (adv y F) := by
    intro y F c hk hc
    obtain ⟨F', h1, h2⟩ := reach y F c hk hc
    have hex : ∃ F' c, CallsR R Q pb y c ∧ Through T.P (V y) F F' ∧ EntryC c F' := ⟨F', c, hc, h1, h2⟩
    have e : adv y F = hex.choose := dif_pos hex
    obtain ⟨c', k1, k2, k3⟩ := hex.choose_spec
    rw [e, callsC_det hL pb y c c' hc.1 k1.1]; exact ⟨k2, k3⟩
  have hreal' : ∀ c F, EntryC c F → PreC c → Way c F (real c F).2 ∧ Keeps T (ret :: rest) (real c F).1 (real c F).2 ∧
      OkC pb c (real c F).1 := by
    rintro ⟨c, u⟩ F he hp
    have hm := entM he
    obtain ⟨i, he⟩ := he
    have hex : ∃ (y : Backend.St × FSt), Way (c, u) F y.2 ∧ Keeps T (ret :: rest) y.1 y.2 ∧ OkC pb (c, u) y.1 := by
      cases c with
      | inl k =>
        obtain ⟨F', y, h1, h2, h3, h4⟩ := back_ok M he hp
        exact ⟨(y, F'), h1.betweenV.mono fun X h => .ker k u i F F' he hp (.of_eq hm) (by rw [← hm]; exact h.1.1.mono fun _ => .inr) h.2.1 h.2.2 h2.seg h.1.2, .inr ⟨_, h2, h3⟩, h4⟩
      | inr a =>
        obtain ⟨F', h1, h2, h3⟩ := (hL.ok a.1 a.2).run M he hp.1 hp.2.1 hp.2.2
        exact ⟨(_, F'), h1, .inr ⟨_, h2, h3⟩, rfl⟩
    have e : real (c, u) F = hex.choose := dif_pos hex
    rw [e]; exact hex.choose_spec
  obtain ⟨t, hJ, hPt⟩ := Oracle.joint_of_all (Pre := PreC) (fun s c c' h h' => callsC_det hL pb s c c' h.1 h'.1) (fun s t c h h' => stopsP_callsC pb s t c h h'.1)
    (OkC pb) (Keeps T (ret :: rest)) EntryC
    (fun c => match c.1 with
      | .inl k => { k.eff c.2 with pc := retP pb c.2.pc }
      | .inr a => { a.1.eff c.2 with pc := retP pb c.2.pc })
    (fun ⟨c, u⟩ hc => by
      cases c with
      | inl k => exact ⟨k.eff_ok u hc, rfl⟩
      | inr a => rfl)
    adv real (fun y F c hk hc => (hadv' y F c hk hc).2)
    (fun c F he => by
      by_cases hex : ∃ (y : Backend.St × FSt), Way c F y.2 ∧ Keeps T (ret :: rest) y.1 y.2 ∧ OkC pb c y.1
      · rw [show real c F = hex.choose from dif_pos hex]; exact hex.choose_spec.2.1
      · rw [show real c F = ({ c.2 with trap := true }, F) from dif_neg hex]; exact .inl rfl)
    (fun c F he hp => (hreal' c F he hp).2.2)
    (fun t => StoppedP pb t ∧ Post t) s F (.inr ⟨i, h0, w0⟩)
    (fun e he => by
      have he' : ∀ c : Ker × Backend.St, CallPreM c → CallOkP pb c (e (.inl c.1, c.2)) := fun c hc => he (.inl c.1, c.2) hc
      obtain ⟨t, h1, h2, h3⟩ := H (effAt φ fun c => e (.inl c.1, c.2)) (effAt_ok he')
      have hs : StoppedP pb t := ⟨h2.1, hout _ h2.2⟩
      obtain ⟨G, HG, hG⟩ := h1.safe h2.1 h2.2
      have SP := safe_packed hP hout hM hφ (ksAt_aux (effAt_at φ he') hL.ok) HG
      have hr := packed_steps_at segs hP hφ (ksAt_aux (effAt_at φ he') hL.ok) h1.any hb hq w0.sj h0.trap (by rw [w0.rs]; exact hrs)
        (fun _ _ _ => by rw [w0.rs]; exact hd) (.inl h2.2) h2.1
      exact ⟨t, StepsP.toRunsC hL he SP hr hs (Win.of_none hq.2)
        (Bdy.on hP hout ⟨hG, hb, hq, w0.sj, h0.trap, by rw [w0.rs]; exact hrs, fun _ _ _ => by rw [w0.rs]; exact hd⟩), hs, h3⟩)
  have conv : ∀ y F t, Oracle.Joint (CallsR R Q pb) (fun s t => StopsW (SameOut R s.mem) pb s t) PreC adv real y F t → Keeps T (ret :: rest) y F →
      t.rs = rest → ∃ F', Legs T.P (Vis T I [] (ret :: rest)) id T L (ret :: rest) R Q F F' ∧ Fin ret rest F' t := by
    intro y F t h
    induction h with
    | @done y F t h =>
      intro hk hr
      obtain ⟨j, h1, h2, h3⟩ := h
      rcases hk with ht | ⟨i, ha, hw⟩
      · have := h2.1; rw [← h1, iter_trapped ht, ht] at this; cases this
      · obtain ⟨F1, r1, f | ⟨i', a', -⟩⟩ := run_ok M hret j F y i ha (.inl (.inl hw))
          (.inr ⟨by rw [h1]; exact h2, by rw [h1, hr]; intro e; have := congrArg List.length e; simp at this⟩) h3
        · have hF : halfAt F.m = y.mem := ha.data.half
          refine ⟨F1, .last (r1.mono fun X h => .own (hF ▸ h)) ?_, h1 ▸ f⟩
          rw [hF, f.data.half]; exact h3 j (Nat.le_refl _)
        · exfalso
          obtain ⟨b, hb, -⟩ := M.at_ i' a'.lt
          have := h2.2; rw [← h1, a'.spc, hb] at this; cases this
    | @call y F c t h hp _ ih =>
      intro hk hr
      obtain ⟨r1, e1⟩ := hadv' y F c hk h
      obtain ⟨r2, k2, k3⟩ := hreal' c _ e1 hp
      obtain ⟨F', r3, f⟩ := ih k2 hr
      have hF : halfAt F.m = y.mem := by
        rcases hk with ht | ⟨i, ha, -⟩
        · obtain ⟨⟨j, h1, -⟩, -⟩ := h
          have := h1.trap; rw [iter_trapped ht, ht] at this; cases this
        · exact ha.data.half
      obtain ⟨⟨j, -, j2, j3⟩, only⟩ := h
      have hE : SameOut R (halfAt F.m) (halfAt (adv y F).m) := by
        rw [entM e1, hF, ← j2]; exact j3 j (Nat.le_refl _)
      have hEm := entM e1
      have r1 : Through T.P (Vis T I [] (ret :: rest) (SameOut R (halfAt F.m))) F (adv y F) := by rw [hF]; exact r1
      generalize adv y F = E at *
      generalize real c E = z at *
      obtain ⟨z, B⟩ := z
      obtain ⟨c, u⟩ := c
      have hB : ∀ {y : Backend.St}, y.trap = false → Keeps T (ret :: rest) y B → halfAt B.m = y.mem := by
        rintro y ht (h | ⟨i, h, -⟩)
        · rw [ht] at h; cases h
        · exact h.data.half
      cases c with
      | inl k =>
        have k3 : CallOkP pb (k, u) z := k3
        have hBm : halfAt B.m = (k.eff u).mem := (hB (y := z) k3.ok.trap k2).trans k3.ok.mem
        have only' := only
        have only : SameOut R (halfAt E.m) (halfAt B.m) := by
          rw [hBm, hEm]; exact only.same.mono fun x h => h.elim id fun h => (hQ k x h).elim
        have r2 : Through T.P (V u) E B := (show Through T.P (Vis T I [] (ret :: rest) (SameOut (fun x => R x ∨ outAt k.sym u x) u.mem)) E B from r2).mono fun X v =>
          v.mono (fun _ h => h.mono fun x h => h.elim id fun h => (only'.out x h).elim id fun h => (hQ k x h).elim) fun _ h => h
        exact ⟨F', .pre (fun h v => v.mono h fun _ h => h) (r1.trans (r2.mono fun X v => v.mono (fun m h => hE.trans (hEm ▸ h)) fun _ h => h)) (hE.trans only) r3, f⟩
      | inr a =>
        have k3 : z = { a.1.eff u with pc := retP pb u.pc } := k3
        obtain ⟨i, e1⟩ := e1
        obtain ⟨-, p2, -, p4, -⟩ := (hL.ok a.1 a.2).keeps u
        have ht : z.trap = false := by rw [k3]; exact p4.trans hp.2.2
        have hBm : halfAt B.m = (a.1.eff u).mem := (hB ht k2).trans (by rw [k3])
        have ag : Again (ret :: rest).length B := by
          rcases k2 with h | ⟨i, h, -⟩
          · rw [ht] at h; cases h
          · exact ⟨h.halted, h.below, h.data.flagsP.trans (by rw [k3]; exact p2.trans hp.1)⟩
        exact ⟨F', .call (E := E) (B := B) a.1 a.2 u i r1 hE e1 hp (Through.mono r2 fun X h => ⟨X, h, rfl⟩) hBm (by
          show SameOut _ (halfAt E.m) (halfAt B.m)
          rw [hBm, hEm]; exact only.same) ag r3, f⟩
  obtain ⟨F', h1, h2⟩ := conv s F t hJ (.inr ⟨i, h0, w0⟩) (hpost t hPt.2)
  exact ⟨t, F', h1, h2, hPt.2⟩

/-- A run from call to call as one run, for one region. -/
theorem Legs.through {P : Vspa.Machine.Full.Prog} {I : Image} {base : List Nat} {R : Nat → Prop} {Q : String → Nat → Prop} (hQ : ∀ a ∈ L, ∀ x, Q a.sym x → R x)
    {F X : FSt} (h : Legs P (Vis T I [] base) id T L base R Q F X) : ∀ m, SameOut R m (halfAt F.m) → Through P (Vis T I L base (SameOut R m)) F X := by
  induction h with
  | last h => exact fun m q => h.mono fun X v => v.mono (fun _ => q.trans) fun _ h => nomatch h
  | @call F E B X a ha u i h m' e p w d y ag _ ih =>
    intro m q
    have q1 := q.trans m'
    refine (h.mono fun X v => v.mono (fun _ => q.trans) fun _ h => nomatch h).trans ((w.mono fun X ⟨Y, ⟨v, vs⟩, e'⟩ => ?_).trans
      (ih m (q1.trans (y.mono fun x h => h.elim id (hQ a ha x)))))
    subst e'; exact .aux a ha u i E e p q1 v vs

/-- `full_legs` with one region for the whole run: if the original writes in `R` only, for every choice of the effects, then memory outside `R` is that of the start before
every bundle of the text and at every call. -/
theorem full_machineL {prog : Array Op} {pb : PProg} (segs : (a : Nat) → Option (Seg prog pb a))
    (hP : POk prog pb segs) (hout : ∀ x, prog[x]? = none → pb.bundle x = none) (hM : ∀ a g, segs a = some g → MemOk g) (I : Image) (M : Img T pb I)
    (hL : AuxsOk L) (hK : Linked T L)
    (s : Backend.St) (F : FSt) (ret : Nat) (rest : List Nat) (i : Nat) (h0 : At T (ret :: rest) F s i)
    (w0 : Idle (ret :: rest) F s) (hb : Bd prog segs s.pc) (hq : s.Quiet) (hrs : ∀ x ∈ ret :: rest, Bd prog segs x)
    (hret : pb.bundle ret = none) (hd : (ret :: rest).length < 16) (Post : Backend.St → Prop)
    (hpost : ∀ t, Post t → t.rs = rest) {R : Nat → Prop}
    (H : ∀ e : Ker × Backend.St → Backend.St, (∀ c, CallPreM c → CallOk c.1 c.2 (e c)) →
      ∃ t, StepsIn R noHid prog (auxKs L (ksOf e)) s t ∧ Stopped prog t ∧ Post t) :
    ∃ t F', Through T.P (Vis T I L (ret :: rest) (SameOut R s.mem)) F F' ∧ Fin ret rest F' t ∧ Post t := by
  obtain ⟨t, F', h1, h2, h3⟩ := full_legs segs hP hout hM I M hL hK s F ret rest i h0 w0 hb hq hrs hret hd Post hpost (fun _ _ => id) H
  exact ⟨t, F', h1.through (fun _ _ _ h => h.elim) _ (.of_eq h0.data.half), h2, h3⟩

/-! ## The text -/

/-- Two empty rows, and one behind them that is no `jmp gR`. -/
def backB : List Row → Bool
  | r1 :: r2 :: r3 :: _ => r1.2.isEmpty && r2.2.isEmpty && (match r3.2 with | [.jmpR _] => false | _ => true)
  | _ => false

omit [Vspa.Backend.Own] in
theorem backB_ok {l : List Row} (h : backB l = true) : ∃ a1 a2 a3 b, l[0]? = some (a1, []) ∧ l[1]? = some (a2, []) ∧
    l[2]? = some (a3, b) ∧ ∀ r, b ≠ [.jmpR r] := by
  match l, h with
  | (a1, b1) :: (a2, b2) :: (a3, b) :: l, h =>
    simp only [backB, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    exact ⟨a1, a2, a3, b, rfl, rfl, rfl, fun r hr => by subst hr; cases h⟩

/-- Every call of the scalar routine `syms[j]` goes to the segment `m + j`, has two empty delay bundles, and no `jmp gR`
stands where it returns to. -/
def linkB (m : Nat) (syms : List String) : List Row → List (List Instr) → List (List SOp) → Bool
  | [], _, _ => true
  | r :: l, c :: cs, x :: xs =>
    (match r.2 with
      | [.jsrExt n] => syms.zipIdx.all fun (y, j) => !decide (n = y) || (c.isEmpty && decide (x = [.jsr (.loc (m + j) 0)]) && backB l)
      | _ => true) && linkB m syms l cs xs
  | _, _, _ => false

/-- **The text `sg` is the packed program `pb`, and its calls of the scalar routines `syms` go to the segments behind the kernels'.** -/
def textOkL (pb : PProg) (N : Nat) (ks : List Ker) (syms : List String) (sg : Vspa.Machine.Full.Seg) : Bool :=
  textOk pb N ks sg && linkB (ks.length + 1) syms (flat pb N) sg.p.code.toList sg.ext.toList

/-- The same for a program called from C, whose panics go to `panicSeg`. -/
def textOkP (pb : PProg) (N : Nat) (ks : List Ker) (sg : Vspa.Machine.Full.Seg) : Bool := textOkL pb N ks [panicSym] sg

omit [Vspa.Backend.Own] in
theorem linkB_at {m : Nat} {syms : List String} {y : String} {j : Nat} (hy : syms[j]? = some y) :
    ∀ (l : List Row) (cs : List (List Instr)) (xs : List (List SOp)), linkB m syms l cs xs = true →
    ∀ (i : Nat) (a : Nat), l[i]? = some (a, [.jsrExt y]) →
    cs[i]? = some [] ∧ xs[i]? = some [.jsr (.loc (m + j) 0)] ∧ ∃ a1 a2 a3 b, l[i + 1]? = some (a1, []) ∧ l[i + 2]? = some (a2, []) ∧
      l[i + 3]? = some (a3, b) ∧ ∀ r, b ≠ [.jmpR r]
  | [], _, _, _, i, r, h => by simp at h
  | r0 :: l, [], _, h, _, _, _ => by cases h
  | r0 :: l, _ :: _, [], h, _, _, _ => by cases h
  | r0 :: l, c :: cs, x :: xs, h, i, a, hi => by
    rw [linkB, Bool.and_eq_true] at h
    cases i with
    | zero =>
      have e : r0 = (a, [.jsrExt y]) := by simpa using hi
      subst e
      have h' := List.all_eq_true.mp h.1 (y, j) (List.mk_mem_zipIdx_iff_getElem?.mpr hy)
      have h' : (!decide (y = y) || (c.isEmpty && decide (x = [.jsr (.loc (m + j) 0)]) && backB l)) = true := h'
      rw [decide_eq_true rfl, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h'
      obtain ⟨⟨h1, h2⟩, h3⟩ := h'
      subst h1 h2
      exact ⟨rfl, rfl, backB_ok h3⟩
    | succ i => exact linkB_at hy l cs xs h.2 i a (by simpa using hi)

/-- `more`: further segments that the text does not call (the wake-up stub). -/
theorem textOkL_linked {pb : PProg} {N : Nat} {ks : List Ker} {sg : Vspa.Machine.Full.Seg} {L : List Aux}
    (h : textOkL pb N ks (L.map (·.sym)) sg = true) (I : Image) (more : List Vspa.Machine.Full.Seg) :
    Linked (txtOf pb N sg I ks (L.map (·.sg) ++ more)) L := by
  intro i hi A hA hb
  have h := (Bool.and_eq_true _ _ ▸ h : _ ∧ _).2
  have hi : i < (flat pb N).length := hi
  obtain ⟨r, hr⟩ : ∃ r, (flat pb N)[i]? = some r := ⟨_, List.getElem?_eq_getElem hi⟩
  have bunE : ∀ {i : Nat} {r : Row}, (flat pb N)[i]? = some r → (txtOf pb N sg I ks (L.map (·.sg) ++ more)).bun i = r.2 := fun h => by
    unfold txtOf; simp only [h]; rfl
  rw [bunE hr] at hb
  obtain ⟨a, o⟩ := r
  have hb : o = [.jsrExt A.sym] := hb
  subst hb
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hA
  obtain ⟨h1, h2, a1, a2, a3, b, h3, h4, h5, h6⟩ := linkB_at (j := j) (by rw [List.getElem?_map, hj]; rfl) _ _ _ h i a hr
  refine ⟨ks.length + 1 + j, ?_, ?_, ?_, bunE h3, bunE h4, (List.getElem?_eq_some_iff.mp h5).1, fun r => by rw [bunE h5]; exact h6 r⟩
  · show sg.p.code[i]? = _; rw [← Array.getElem?_toList]; exact h1
  · show sg.ext[i]?.getD [] = _; rw [← Array.getElem?_toList, h2]; rfl
  · show (sg :: _)[ks.length + 1 + j]? = _
    rw [show ks.length + 1 + j = (ks.length + j) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp hj).1), List.getElem?_map, hj]
    rfl

/-- **`full_run` with scalar routines**: the original may also call those of `L`, with their effects. Every state on
the way is known as `Vis` says. -/
theorem full_runL {prog : Array Op} {pb : PProg} (segs : (a : Nat) → Option (Seg prog pb a))
    (hP : POk prog pb segs) {N : Nat} (hsz : prog.size = N) (hout : ∀ x, prog[x]? = none → pb.bundle x = none)
    (hM : ∀ a g, segs a = some g → MemOk g) {ks : List Ker} {sg : Vspa.Machine.Full.Seg} {L : List Aux} (hL : AuxsOk L) (hT : textOkL pb N ks (L.map (·.sym)) sg = true) (I : Image)
    (more : List Vspa.Machine.Full.Seg)
    (F : FSt) (h : Called F) (hb : Bd prog segs 0) (Post : Backend.St → Prop) {R : Nat → Prop}
    (H : ∀ e : Ker × Backend.St → Backend.St, (∀ c, CallPreM c → CallOk c.1 c.2 (e c)) →
      ∃ t, StepsIn R noHid prog (auxKs L (ksOf e)) (scalarOf N F) t ∧ Stopped prog t ∧ t.rs = (scalarOf N F).rs.tail ∧ Post t)
    {name : String} (hn : sg.p.labels.lookup name = some 0) :
    ∃ F' t n, (∀ fuel, n ≤ fuel → Vspa.Machine.Full.run (progOf sg I ks (L.map (·.sg) ++ more)) name F fuel = .ok F') ∧
      Through (progOf sg I ks (L.map (·.sg) ++ more)) (Vis (txtOf pb N sg I ks (L.map (·.sg) ++ more)) I L (N :: List.replicate (F.below - 1) N)
        (SameOut R (halfAt F.m))) { F with seg := 0, m := { F.m with pc := 0 } } F' ∧
      Fin N (List.replicate (F.below - 1) N) F' t ∧ Post t := by
  have hN : ∀ x, N ≤ x → pb.bundle x = none := fun x hx => hout x (Array.getElem?_eq_none (by omega))
  have hT' := (Bool.and_eq_true _ _ ▸ hT : _ ∧ _).1
  refine run_from hT' I (L.map (·.sg) ++ more) F h Post hn fun hbase a0 w0 => ?_
  have hmem : ∀ x ∈ N :: List.replicate (F.below - 1) N, x = N := by
    intro x hx; rcases List.mem_cons.mp hx with e | e
    · exact e
    · exact List.eq_of_mem_replicate e
  obtain ⟨t, F', r, f, p⟩ := full_machineL segs hP hout hM I (textOk_img hT' hN I (L.map (·.sg) ++ more)) hL (textOkL_linked hT I more) (scalarOf N F) _ N
    (List.replicate (F.below - 1) N) 0 a0 w0 hb
    ⟨rfl, rfl⟩ (fun x hx => by rw [hmem x hx]; exact .inl (Array.getElem?_eq_none (by omega))) (hN N (Nat.le_refl _))
    (by have := h.below; have := h.depth; simp; omega)
    (fun t => t.rs = List.replicate (F.below - 1) N ∧ Post t) (fun t h => h.1)
    (fun e he => by have := H e he; rw [hbase] at this; exact this)
  exact ⟨t, F', by rw [(scalarOf_match h N).half]; exact r, f, p.2⟩

/-- **`full_run` with the panic**: the original may also call `rattle_panic`, with the effect `panicSet x`. -/
theorem full_runP {prog : Array Op} {pb : PProg} (segs : (a : Nat) → Option (Seg prog pb a))
    (hP : POk prog pb segs) {N : Nat} (hsz : prog.size = N) (hout : ∀ x, prog[x]? = none → pb.bundle x = none)
    (hM : ∀ a g, segs a = some g → MemOk g) {ks : List Ker} {sg : Vspa.Machine.Full.Seg} (hT : textOkP pb N ks sg = true) (I : Image) {x : Nat} (hx : x % 2 = 0)
    (F : FSt) (h : Called F) (hb : Bd prog segs 0) (Post : Backend.St → Prop) {R : Nat → Prop}
    (H : ∀ e : Ker × Backend.St → Backend.St, (∀ c, CallPreM c → CallOk c.1 c.2 (e c)) →
      ∃ t, StepsIn R noHid prog ((panicSym, panicSet x) :: ksOf e) (scalarOf N F) t ∧ Stopped prog t ∧ t.rs = (scalarOf N F).rs.tail ∧ Post t)
    {name : String} (hn : sg.p.labels.lookup name = some 0) :
    ∃ F' t n, (∀ fuel, n ≤ fuel → Vspa.Machine.Full.run (progOf sg I ks [panicSeg x]) name F fuel = .ok F') ∧
      Through (progOf sg I ks [panicSeg x]) (Vis (txtOf pb N sg I ks [panicSeg x]) I [panicAux x] (N :: List.replicate (F.below - 1) N)
        (SameOut R (halfAt F.m))) { F with seg := 0, m := { F.m with pc := 0 } } F' ∧
      F'.halted = true ∧ F'.out = none ∧ Match t F' ∧ Core F'.m ∧ Post t := by
  obtain ⟨F', t, n, h1, r, f, h2⟩ := full_runL (L := [panicAux x]) segs hP hsz hout hM (panicAux_all hx) hT I [] F h hb Post H hn
  exact ⟨F', t, n, h1, r, f.halted, f.out, f.data, f.core, h2⟩

end Vspa.Pack.FullRun
