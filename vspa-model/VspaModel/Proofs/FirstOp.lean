/-
A text whose first bundle takes a count from a register, `add g1, g1, -12`, and the text with the count's value there, `add g1, 16, -12`. From a state in which the register has that value the
two run alike. So what is proved of the second text for each value holds of the first one (Backend/CountKernel.lean), and a check that wants numbers as the counts of inner loops can read the second.
-/
import VspaModel.Proofs.Addr
import VspaModel.Proofs.AddrCheck
import VspaModel.Machine.AddrBits

namespace Vspa.Machine

/-- Loops and jump are left alone. -/
structure Ctl (t t' : St) : Prop where
  loops : t'.loops = t.loops
  jump : t'.jump = t.jump

theorem Ctl.trans {a b c : St} (h : Ctl a b) (k : Ctl b c) : Ctl a c := ⟨k.1.trans h.1, k.2.trans h.2⟩
theorem Calm.ctl {t t' : St} (h : Calm t t') : Ctl t t' := ⟨h.loops, h.jump⟩

theorem Ctl.foldlM {α : Type} (f : St → α → M St) (hf : ∀ t x t', f t x = .ok t' → Ctl t t') : ∀ (l : List α) (t t' : St), l.foldlM f t = .ok t' → Ctl t t'
  | [], t, t', h => by cases h; exact ⟨rfl, rfl⟩
  | x :: l, t, t', h => by
    rw [List.foldlM_cons] at h
    cases hx : f t x with
    | error e => rw [hx] at h; cases h
    | ok u => rw [hx] at h; exact (hf t x u hx).trans (foldlM f hf l u t' h)

theorem ctl_check (t : St) (b : Bool) (m : String) : Ctl t (t.check b m) := by
  unfold St.check; split <;> first | exact ⟨rfl, rfl⟩ | (split <;> exact ⟨rfl, rfl⟩)

theorem ctl_line (t : St) (a : Nat) (ws : Array Word) (us : Array Bool) : Ctl t (t.setMemLine a ws us) := by
  unfold St.setMemLine
  dsimp only
  generalize List.range lineWords = l
  induction l generalizing t with
  | nil => exact ⟨rfl, rfl⟩
  | cons x l ih => rw [List.foldl_cons]; have k := ih { t with dmem := t.dmem.insert (a / lineHalves * lineWords + x) ws[x]!, dmemU := if us[x]! then t.dmemU.insert (a / lineHalves * lineWords + x) else t.dmemU.erase (a / lineHalves * lineWords + x) }; exact ⟨k.1, k.2⟩

theorem ctl_mem (c : Ctx) (t : St) (i : Instr) (t' : St) (h : phaseMem c t i = .ok t') : Ctl t t' := by
  cases i
  case ldScalar d r pm => exact (calm_mem c t _ t' rfl h).ctl
  case ldV r pm => exact (calm_mem c t _ t' rfl h).ctl
  case stV r pm => cases h; exact (ctl_line _ _ _ _).trans (calm_setReg _ _ _).ctl
  case stW r pm isBr =>
    unfold phaseMem at h
    cases isBr with
    | false =>
      cases h
      have k := fun b m => ctl_check t b m
      refine ⟨(calm_setReg _ _ _).loops.trans ?_, (calm_setReg _ _ _).jump.trans ?_⟩
      · exact (k ((c.s0.reg r).toNat % 2 != 0) s!"pc {c.pc}: st.w at an odd halfword address").loops
      · exact (k ((c.s0.reg r).toNat % 2 != 0) s!"pc {c.pc}: st.w at an odd halfword address").jump
    | true =>
      cases hb : c.s0.br[r.n]? with
      | none => simp only [hb, if_true] at h; cases h
      | some x =>
        obtain ⟨cd, prev⟩ := x
        simp only [hb, if_true] at h
        cases h
        have k := fun b m => ctl_check { t with br := t.br.insert r.n (cd, brAddr cd (c.s0.reg r).toNat) } b m
        refine ⟨(calm_setReg _ _ _).loops.trans ?_, (calm_setReg _ _ _).jump.trans ?_⟩
        · exact (k (prev % 2 != 0) s!"pc {c.pc}: st.w at an odd halfword address").loops
        · exact (k (prev % 2 != 0) s!"pc {c.pc}: st.w at an odd halfword address").jump
  all_goals (cases h; exact ⟨rfl, rfl⟩)

theorem ctl_path (p : MProg) (pc : Nat) (ins : List Instr) (s t : St) (h : dataPath p pc ins s = .ok t) : Ctl s t := by
  obtain ⟨v1, h1, h⟩ := Modes.bind_ok h
  obtain ⟨v2, h2, h⟩ := Modes.bind_ok h
  obtain ⟨v3, h3, h⟩ := Modes.bind_ok h
  obtain ⟨v4, h4, h⟩ := Modes.bind_ok h
  obtain ⟨v5, h5, h⟩ := Modes.bind_ok h
  obtain ⟨v6, h6, h⟩ := Modes.bind_ok h
  obtain ⟨v7, h7, h⟩ := Modes.bind_ok h
  have a : Same s v4 := (((Same.foldlM _ (fun t x t' => same_mode _ t x t') _ _ _ h1).trans (Same.foldlM _ (fun t x t' => same_rd _ t x t') _ _ _ h2)).trans
    (Same.foldlM _ (fun t x t' => same_au _ t x t') _ _ _ h3)).trans (Same.foldlM _ (fun t x t' => same_vra _ _ t x t') _ _ _ h4)
  have b := Ctl.foldlM _ (fun t x t' => ctl_mem _ t x t') _ _ _ h5
  have c := Ctl.foldlM _ (fun t x t' h => (calm_scalar _ t x t' h).ctl) _ _ _ h6
  have d := Ctl.foldlM _ (fun t x t' h => (calm_nco _ _ t x t' h).ctl) _ _ _ h7
  have e : ∃ rag, t = { v7 with rag := rag } := by
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; exact ⟨_, rfl⟩)
  obtain ⟨rag, rfl⟩ := e
  exact ((a.calm.ctl.trans b).trans (c.trans d)).trans ⟨rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- A bundle at `lo` or behind it leads to `lo` or behind it, whatever its ops are; `lb` says that a loop that it opens starts there too. -/
theorem step_from (p : MProg) (lo : Nat) (s : St) (hs : From lo s) : Ends (From lo) (step p s) := by
  unfold step
  dsimp only
  cases hins : p.code[s.pc]? with
  | none => exact ends_throw _ _
  | some ins =>
  dsimp only
  have a0 : Ctl s (landNco (landData s)) := ⟨rfl, rfl⟩
  have h1 (t : St) (h : (Pure.pure (landNco (landData s)) : M St) = .ok t) (l : List Instr) : Ctl s (landScalar l t) := by
    have h := Except.ok.inj h; subst h; exact a0.trans (calm_land _ _).ctl
  have h2 (t : St) (h : dataPath p s.pc ins (landNco (landData s)) = .ok t) (l : List Instr) : Ctl s (landScalar l t) :=
    (a0.trans (ctl_path p s.pc ins _ t h)).trans (calm_land _ _).ctl
  generalize ins.any (fun | .fnop => true | _ => false) = nop
  generalize ins.any (fun | .loopBegin => true | _ => false) = lb
  generalize ins.any (fun | .rts => true | _ => false) = rt
  have leaf : ∀ (v : St) (L : List Frame) (j : Option (Nat × Option Nat)) (h : Bool), Ctl s v → (∀ f ∈ L, lo ≤ f.start) → (∀ x ∈ j, x.2 = none) →
      From lo (age { v with pc := (popLoops s.pc L).2.getD (s.pc + 1), k := s.k + 1, loops := (popLoops s.pc L).1, jump := j, halted := h, vHist := s.vHist.push s.vPrec }) := by
    intro v L j h K hL hj
    obtain ⟨a, b⟩ := from_pop lo s.pc L hL
    refine ⟨?_, a, hj⟩
    show lo ≤ (popLoops s.pc L).2.getD (s.pc + 1)
    cases hb : (popLoops s.pc L).2 with
    | none => exact Nat.le_succ_of_le hs.pc
    | some x => exact b x hb
  split
  · exact ends_bind fun _ h => by cases h
  have jmp : ∀ (v : St) (n : Nat) (o : Option Nat), Ctl s v → v.jump = some (n, o) → o = none := fun v n o K h => hs.jump (n, o) (K.jump ▸ h)
  have lps : ∀ (v : St), Ctl s v → ∀ f ∈ v.loops, lo ≤ f.start := fun v K f hf => hs.loops f (K.loops ▸ hf)
  cases nop <;> cases lb <;> cases rt <;> simp only [if_true, if_false, Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and]
  all_goals
    refine ends_bind fun v hv => ?_
    first | have K := h1 v hv [] | have K := h2 v hv ins
    generalize landScalar _ v = u at K ⊢
    have J := jmp u
    have Q := lps u K
    repeat' first
      | exact ends_throw _ _
      | (refine ends_bind fun _ h => ?_; cases h; done)
      | (rename_i hj; cases J _ _ K hj; done)
      | (refine ends_pure (leaf u u.loops _ _ K Q ?_))
      | (refine ends_pure (leaf u (_ :: u.loops) _ _ K (List.forall_mem_cons.mpr ⟨hs.pc, Q⟩) ?_))
      | split
    all_goals first
      | (intro x hx; cases hx; done)
      | (intro x hx; cases hx; rfl)
      | (intro x hx; exact hs.jump x (K.jump ▸ hx))
      | (rename_i hj; intro x hx; cases hx; exact J _ _ K hj)

/-- The first bundle of a text that takes a count from `r`, with `x` for the register. -/
def takes (r : Reg) (c : Int) (x : Src) : List Instr := [.add r x (.imm c) false]

/-- The same text with `v` in place of `r` in the bundle `e`. -/
def withCount (p : MProg) (e : Nat) (r : Reg) (c : Int) (v : Nat) : MProg := { p with code := p.code.setIfInBounds e (takes r c (.imm v)) }

/-- `set.creg 15` looks at the next bundle for an `rd` or a `wr` (`fftEarly`). There is none in the changed one, before or after. -/
theorem withCount_early {p : MProg} {e : Nat} {r : Reg} {c : Int} {v : Nat} (hc : p.code[e]? = some (takes r c (.reg r))) (pc : Nat) (s0 sm : St) :
    fftEarly ⟨withCount p e r c v, pc, s0, sm⟩ = fftEarly ⟨p, pc, s0, sm⟩ := by
  have h : ∀ (f : Instr → Bool), (∀ x, (takes r c x).any f = false) → ∀ b : Nat, ((withCount p e r c v).code[b]?.getD []).any f = (p.code[b]?.getD []).any f := by
    intro f hf b
    unfold withCount
    dsimp only
    by_cases hb : e = b
    · subst hb
      rw [Array.getElem?_setIfInBounds, if_pos rfl, if_pos (Array.getElem?_eq_some_iff.mp hc).1, hc]; exact (hf _).trans (hf _).symm
    · rw [Array.getElem?_setIfInBounds, if_neg hb]
  exact congrArg (s0.jump.isSome || ·) (congrArg (List.any _) (funext fun b => h _ (fun _ => rfl) b))

theorem withCount_scalar {p : MProg} {e : Nat} {r : Reg} {c : Int} {v : Nat} (hc : p.code[e]? = some (takes r c (.reg r))) (pc : Nat) (s0 sm : St) :
    phaseScalar ⟨withCount p e r c v, pc, s0, sm⟩ = phaseScalar ⟨p, pc, s0, sm⟩ := by
  funext t i
  cases i
  case setCreg n x => unfold phaseScalar; rw [withCount_early hc]; rfl
  all_goals rfl

theorem withCount_path {p : MProg} {e : Nat} {r : Reg} {c : Int} {v : Nat} (hc : p.code[e]? = some (takes r c (.reg r))) (pc : Nat) (l : List Instr) (s : St) :
    dataPath (withCount p e r c v) pc l s = dataPath p pc l s := by
  unfold dataPath
  dsimp only
  simp only [withCount_scalar hc]
  rfl

theorem withCount_other (p : MProg) (e : Nat) (r : Reg) (c : Int) (v : Nat) (s : St) (h : s.pc ≠ e) (hp : p.code[e]? = some (takes r c (.reg r))) : step (withCount p e r c v) s = step p s := by
  have hc : (withCount p e r c v).code[s.pc]? = p.code[s.pc]? := by
    unfold withCount; dsimp only; rw [Array.getElem?_setIfInBounds, if_neg (Ne.symm h)]
  unfold step
  dsimp only
  simp only [hc, withCount_path hp]
  rfl

theorem withCount_first (p : MProg) (e : Nat) (r : Reg) (c : Int) (v : Nat) (s : St) (h : s.pc = e) (hc : p.code[e]? = some (takes r c (.reg r))) (hv : s.reg r = BitVec.ofNat 32 v) :
    step (withCount p e r c v) s = step p s := by
  have h1 : (withCount p e r c v).code[s.pc]? = some (takes r c (.imm v)) := by
    unfold withCount; dsimp only
    rw [Array.getElem?_setIfInBounds, if_pos h.symm, if_pos (Array.getElem?_eq_some_iff.mp hc).1]
  have h2 : (landNco (landData s)).src (.imm (v : Int)) = (landNco (landData s)).src (.reg r) := by
    show BitVec.ofInt 32 v = (landNco (landData s)).reg r
    rw [landed_reg, hv]; exact BitVec.ofInt_natCast ..
  unfold step
  dsimp only
  rw [h1, h, hc]
  unfold dataPath
  simp only [takes, List.foldlM_cons, List.foldlM_nil, phaseScalar, h2]
  rfl

/-- A state at the entry `e`: nothing on its way. -/
structure AtEntry (e : Nat) (s : St) : Prop where
  pc : s.pc = e
  loops : s.loops = []
  jump : s.jump = none
  sload : s.sload = []

section
variable {p : MProg} {e : Nat} {r : Reg} {c : Int} {v : Nat} {s : St}

/-- After the first bundle, the run never comes back to it. -/
theorem first_from (hc : p.code[e]? = some (takes r c (.reg r))) (hs : AtEntry e s) {t : St} (h : step p s = .ok t) : From (e + 1) t := by
  have hi : p.code[s.pc]?.getD [] = takes r c (.reg r) := by rw [hs.pc, hc]; rfl
  obtain ⟨h1, -, -⟩ := step_slim p s t (by rw [hi]; rfl) hs.sload h
  have key : ∀ u : St, u.loops = [] → u.jump = none → let w := slimNext p s.pc (takes r c (.reg r)) u; w.pc = s.pc + 1 ∧ w.loops = [] ∧ w.jump = none := by
    intro u a b
    unfold slimNext takes
    simp only [a, b, List.any_cons, List.any_nil, Bool.or_false, Bool.false_and, Bool.false_eq_true, if_false, Bool.and_false]
    first | exact ⟨rfl, rfl, trivial⟩ | exact ⟨rfl, rfl, rfl⟩
  have kr : ∀ (u : St) (r : Reg) (x : Word), (u.setReg r x).loops = u.loops ∧ (u.setReg r x).jump = u.jump := fun u r x => ⟨(calm_setReg u r x).loops, (calm_setReg u r x).jump⟩
  unfold slimStep at h1
  dsimp only at h1
  rw [show (slim s).pc = s.pc from rfl, hi] at h1
  obtain ⟨k1, k2, k3⟩ := key (if (takes r c (.reg r)).any (fun | .fnop => true | _ => false) then slim s else slimPath (takes r c (.reg r)) (slim s))
    (by split <;> first | exact hs.loops | exact (kr _ _ _).1.trans hs.loops) (by split <;> first | exact hs.jump | exact (kr _ _ _).2.trans hs.jump)
  have k1 : t.pc = s.pc + 1 := (congrArg St.pc h1).trans k1
  have k2 : t.loops = [] := (congrArg St.loops h1).trans k2
  have k3 : t.jump = none := (congrArg St.jump h1).trans k3
  exact ⟨by rw [k1, hs.pc]; exact Nat.le_refl _, (by rw [k2]; intro _ h; cases h), (by rw [k3]; intro _ h; cases h)⟩

/-- The states of the run: the first one, or one behind the first bundle. -/
def Past (e : Nat) (s X : St) : Prop := X = s ∨ From (e + 1) X

variable (hc : p.code[e]? = some (takes r c (.reg r))) (hs : AtEntry e s) (hv : s.reg r = BitVec.ofNat 32 v)
include hc hs hv

theorem step_same {X : St} (h : Past e s X) : step (withCount p e r c v) X = step p X := by
  rcases h with rfl | h
  · exact withCount_first p e r c v X hs.pc hc hv
  · exact withCount_other p e r c v X (by have := h.pc; omega) hc

omit hv in
theorem past_step {X Y : St} (h : Past e s X) (hy : step p X = .ok Y) : Past e s Y := by
  rcases h with rfl | h
  · exact .inr (first_from hc hs hy)
  · exact .inr (step_from p (e + 1) X h Y hy)

theorem runFuel_same : ∀ (n : Nat) (X : St), Past e s X → runFuel (withCount p e r c v) n X = runFuel p n X
  | 0, _, _ => rfl
  | n + 1, X, h => by
    unfold runFuel
    rw [step_same hc hs hv h]
    cases hy : step p X with
    | error _ => rfl
    | ok Y => rw [show ((Except.ok Y : M St) >>= runFuel (withCount p e r c v) n) = runFuel (withCount p e r c v) n Y from rfl, runFuel_same n Y (past_step hc hs h hy)]; rfl

theorem stores_same {R : Nat → Prop} (h : StoresIn (withCount p e r c v) R s) : StoresIn p R s := by
  obtain ⟨I, h0, h1⟩ := h
  refine ⟨fun X => I X ∧ Past e s X, ⟨h0, .inl rfl⟩, fun X ⟨a, b⟩ => ⟨(h1 X a).1, fun Y hy => ?_⟩⟩
  obtain ⟨k1, k2⟩ := (h1 X a).2 Y ((step_same hc hs hv b).trans hy)
  exact ⟨k1, k2.imp id fun k => ⟨k, past_step hc hs b hy⟩⟩

theorem fit_same {n : Nat} (h : StepsFit n (withCount p e r c v) s) : StepsFit n p s := by
  have key : ∀ X, Bundles p s X → Bundles (withCount p e r c v) s X ∧ Past e s X := fun X hX => by
    induction hX with
    | refl => exact ⟨.refl, .inl rfl⟩
    | tail _ e' hu ih => exact ⟨.tail ih.1 ((step_same hc hs hv ih.2).trans e') hu, past_step hc hs ih.2 e'⟩
  intro X hX ins hins
  obtain ⟨k1, k2⟩ := key X hX
  rcases k2 with rfl | k2
  · rw [hs.pc, hc] at hins
    cases hins
    intro i hi r' v' h'
    simp only [takes, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi; cases h'
  · refine h X k1 ins ?_
    have : X.pc ≠ e := by have := k2.pc; omega
    unfold withCount; dsimp only
    rw [Array.getElem?_setIfInBounds, if_neg (Ne.symm this)]; exact hins

end

theorem run_same {p : MProg} {e : Nat} {r : Reg} {c : Int} {v : Nat} {s : St} (hc : p.code[e]? = some (takes r c (.reg r))) (hl : s.loops = []) (hj : s.jump = none) (hd : s.sload = [])
    (hv : s.reg r = BitVec.ofNat 32 v) (l : String) (he : p.labels.lookup l = some e) : run (withCount p e r c v) l s = run p l s := by
  unfold run
  rw [show (withCount p e r c v).labels = p.labels from rfl, he]
  exact runFuel_same (s := { s with pc := e }) hc ⟨rfl, hl, hj, hd⟩ hv _ _ (.inl rfl)

end Vspa.Machine
