/-
Where a routine stores (docs/PROOFS.md, "Inside a kernel").

The addresses of a routine's stores depend on the scalar registers and on the control state only, not on the vector data. `slim s` is that part of a state. `slimStep`
is a bundle on it, and `step_slim` says that the machine's `step` agrees with it if the bundle has scalar ops of the simple kinds only (`plain`). `step_dmem`: a bundle
changes memory at the addresses of its stores and nowhere else.
-/
import VspaModel.Proofs.Kernel
import VspaModel.Machine.Modes

namespace Vspa.Machine

/-- The part of a state on which addresses depend: scalar registers and control. -/
def slim (s : St) : St :=
  { a := s.a, g := s.g, br := s.br, loops := s.loops, loopCnt := s.loopCnt, pc := s.pc, jump := s.jump, halted := s.halted }

theorem slim_reg (s : St) (r : Reg) : (slim s).reg r = s.reg r := rfl
theorem slim_src (s : St) (x : Src) : (slim s).src x = s.src x := by cases x <;> rfl
theorem slim_postMod (s : St) (b : Word) (m : PostMod) : postMod (slim s) b m = postMod s b m := by cases m <;> rfl
theorem slim_setReg (s : St) (r : Reg) (v : Word) : slim (s.setReg r v) = (slim s).setReg r v := by
  unfold St.setReg; split <;> rfl

/-- No scalar op whose result comes later or from outside: no scalar load, division, IP register or phase read. -/
def plain : Instr → Bool
  | .ldScalar .. | .ipWr .. | .ipRd .. | .divmod .. | .ncoSwap _ | .ncoRead _ | .unsupported _ => false
  | _ => true

/-- `plain`, and scalar loads into the registers `D`. -/
def simple (D : List Reg) : Instr → Bool
  | .ldScalar d _ _ => decide (d.n < 100) && D.contains d
  | i => plain i

/-- The register of an entry of `St.sload`. -/
def lateReg (dn : Nat) : Reg := if dn ≥ 100 then ⟨false, dn - 100⟩ else ⟨true, dn⟩

/-- Every load on its way goes to a register of `D`. -/
def Late (D : List Reg) (s : St) : Prop := ∀ x ∈ s.sload, D.contains (lateReg x.2.1) = true

/-- Some registers written. -/
def puts (ws : List (Reg × Word)) (s : St) : St := ws.foldl (fun u x => u.setReg x.1 x.2) s

theorem Late.same {D : List Reg} {s t : St} (h : Late D s) (e : t.sload = s.sload) : Late D t := by unfold Late; rw [e]; exact h

/-- `phaseMem` on the slim state. -/
def slimMem (c : St) (t : St) : Instr → St
  | .stV r pm | .ldV r pm | .ldScalar _ r pm => t.setReg r (postMod c (c.reg r) pm)
  | .stW r pm isBr =>
    (if isBr then match c.br[r.n]? with
      | some (cd, _) => { t with br := t.br.insert r.n (cd, brAddr cd (c.reg r).toNat) }
      | none => t
    else t).setReg r (postMod c (c.reg r) pm)
  | _ => t

/-- `phaseScalar` on the slim state. -/
def slimScalar (c : St) (t : St) : Instr → St
  | .mv d x => t.setReg d (c.src x)
  | .add d x y sub => t.setReg d (if sub then c.src x - c.src y else c.src x + c.src y)
  | .logic op d x y => t.setReg d (match op with | .and => c.src x &&& c.src y | .or => c.src x ||| c.src y | .xor => c.src x ^^^ c.src y)
  | .setBr r cd => { t with br := t.br.insert r.n (cd, brAddr cd (c.reg r).toNat) }
  | .setLoop x => { t with loopCnt := some (c.src x).toNat }
  | _ => t

/-- What a phase leaves alone: `slim`, memory and the scalar loads on their way. -/
structure Same (t t' : St) : Prop where
  slim : slim t' = slim t
  dmem : t'.dmem = t.dmem
  sload : t'.sload = t.sload

theorem Same.rfl {t : St} : Same t t := ⟨Eq.refl _, Eq.refl _, Eq.refl _⟩
theorem Same.trans {a b c : St} (h : Same a b) (k : Same b c) : Same a c := ⟨k.1.trans h.1, k.2.trans h.2, k.3.trans h.3⟩

theorem Same.foldl {α : Type} (f : St → α → St) (hf : ∀ t x, Same t (f t x)) : ∀ (l : List α) (t : St), Same t (l.foldl f t)
  | [], _ => .rfl
  | x :: l, t => (hf t x).trans (foldl f hf l (f t x))

theorem Same.foldlM {α : Type} (f : St → α → M St) (hf : ∀ t x t', f t x = .ok t' → Same t t') : ∀ (l : List α) (t t' : St), l.foldlM f t = .ok t' → Same t t'
  | [], t, t', h => by cases h; exact .rfl
  | x :: l, t, t', h => by
    rw [List.foldlM_cons] at h
    cases hx : f t x with
    | error e => rw [hx] at h; cases h
    | ok u => rw [hx] at h; exact (hf t x u hx).trans (foldlM f hf l u t' h)

theorem same_word (t : St) (r w : Nat) (x : Word) (u : Bool) : Same t (t.setVraWord r w x u) := ⟨rfl, rfl, rfl⟩
theorem same_half (t : St) (r w : Nat) (x : BitVec 16) (u : Bool) : Same t (t.setVraHalf r w x u) := ⟨rfl, rfl, rfl⟩

theorem same_words (t : St) (n r : Nat) (x : Nat → Word) (u : Nat → Bool) : Same t ((List.range n).foldl (fun t i => t.setVraWord r i (x i) (u i)) t) :=
  Same.foldl _ (fun t i => same_word t r i (x i) (u i)) _ _
theorem same_halves (t : St) (n r : Nat) (h : Nat → Nat) (x : Nat → BitVec 16) (u : Nat → Bool) :
    Same t ((List.range n).foldl (fun t i => t.setVraHalf r (h i) (x i) (u i)) t) :=
  Same.foldl _ (fun t i => same_half t r (h i) (x i) (u i)) _ _
theorem same_notes (t : St) (n : Array String) : Same t { t with notes := n } := ⟨rfl, rfl, rfl⟩

/-- Every result of `x` is `Same` as `t`. -/
def Leaves (t : St) (x : M St) : Prop := ∀ t', x = .ok t' → Same t t'

theorem leaves_pure {t u : St} (h : Same t u) : Leaves t (pure u) := fun _ e => by cases e; exact h
theorem leaves_throw (t : St) (e : String) : Leaves t (throw e) := fun _ h => by cases h
theorem leaves_err {t : St} (c : Ctx) (m : String) : Leaves t (c.err m) := leaves_throw _ _
theorem leaves_bind {α : Type} {t : St} (x : M α) {f : α → M St} (h : ∀ a, Leaves t (f a)) : Leaves t (x >>= f) := fun t' e => by
  cases x with
  | error _ => cases e
  | ok a => exact h a t' e
theorem leaves_ite {t : St} {c : Prop} [Decidable c] {x y : M St} (hx : Leaves t x) (hy : Leaves t y) : Leaves t (if c then x else y) := by
  split
  · exact hx
  · exact hy

theorem same_smode (t : St) (its : List String) (t' : St) (h : applySmode t its = .ok t') : Same t t' := by
  revert t'
  show Leaves t _
  unfold applySmode
  refine leaves_bind _ fun r => ?_
  dsimp only
  repeat' first
    | exact leaves_throw _ _
    | exact leaves_pure ⟨rfl, rfl, rfl⟩
    | refine leaves_ite ?_ ?_
    | refine leaves_bind _ fun _ => ?_

theorem same_mode (c : Ctx) (t : St) (i : Instr) (t' : St) (h : phaseMode c t i = .ok t') : Same t t' := by
  unfold phaseMode at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · split at h
    · rename_i x hx; cases h; exact same_smode _ _ _ hx
    · cases h
  · cases h; exact .rfl

theorem same_rd (c : Ctx) (t : St) (i : Instr) (t' : St) (h : phaseRd c t i = .ok t') : Same t t' := by
  unfold phaseRd at h
  split at h
  · dsimp only at h
    split at h
    · split at h <;> cases h <;> exact ⟨rfl, rfl, rfl⟩
    · cases h
  · cases h; exact .rfl

theorem same_au (c : Ctx) (t : St) (i : Instr) (t' : St) (h : phaseAU c t i = .ok t') : Same t t' := by
  have err : ∀ m : String, (c.err m : M St) ≠ .ok t' := fun _ h => by cases h
  have key : ∀ x : M (OpRes × Array String), (match x with
      | .ok (o, notes) => (pure { t with ops := (o :: t.ops).take 8, notes := t.notes ++ notes } : M St)
      | .error e => c.err e) = .ok t' → Same t t' := by
    intro x h
    cases x with
    | error e => exact absurd h (err e)
    | ok q => have h := Except.ok.inj h; subst h; exact ⟨rfl, rfl, rfl⟩
  cases i
  case rmad | cmad | clrAU => exact key (auOp c.sm _ c.pc) h
  case rmac | cmac | mads | maf => exact key (auAccOp c.sm _ c.pc) h
  all_goals (have h := Except.ok.inj h; subst h; exact .rfl)

theorem same_wr (t : St) (ops : List OpRes) (md : WrMode) (r pc : Nat) (t' : St) (h : doWr t ops md r pc = .ok t') : Same t t' := by
  revert t'
  show Leaves t _
  unfold doWr
  split
  · split
    · exact leaves_ite (leaves_throw _ _) (leaves_pure (same_words t _ r _ _))
    · exact leaves_ite (leaves_throw _ _) (leaves_pure (same_halves t _ r _ _ _))
    · exact leaves_ite (leaves_throw _ _) (leaves_pure (same_words t _ r _ _))
    · exact leaves_throw _ _
    · exact leaves_throw _ _
  · exact leaves_pure ((same_notes t _).trans (same_words _ _ r _ _))

theorem same_fft (t : St) (ops : List OpRes) (line : Bool) (n r q pc : Nat) (t' : St) (h : doWrFft t ops line n r q pc = .ok t') : Same t t' := by
  revert t'
  show Leaves t _
  unfold doWrFft
  split
  · dsimp only
    refine leaves_ite (leaves_throw _ _) (leaves_ite (leaves_throw _ _) (leaves_pure (Same.foldl _ (fun t j => ?_) _ _)))
    split
    · exact same_word t _ _ _ _
    · exact same_half t _ _ _ _
  · exact leaves_throw _ _

theorem same_hl (t : St) (ops : List OpRes) (r q pc : Nat) (t' : St) (h : doWrHl t ops r q pc = .ok t') : Same t t' := by
  revert t'
  show Leaves t _
  unfold doWrHl
  split
  · split
    · exact leaves_pure (same_words t _ r _ _)
    · exact leaves_pure (same_halves t _ r _ _ _)
  · exact leaves_pure ((same_notes t _).trans (same_words _ _ r _ _))

theorem same_ld (t : St) (l : Landing) (md : LdMode) (r : Nat) : Same t (commitLd t l md r) := by
  cases md
  · exact same_words t _ r _ _
  · exact same_halves t _ r _ _ _
  · exact same_halves t _ r _ _ _
  · exact (same_halves t _ r _ _ _).trans (same_halves _ _ _ _ _ _)
  · exact (same_halves t _ r _ _ _).trans (same_halves _ _ _ _ _ _)

theorem same_fill (t : St) (r : Nat) (w : Word) : Same t (fillLine t r w) := by
  unfold fillLine; exact same_words t _ r (fun _ => w) (fun _ => false)
theorem same_ror (s t : St) : Same t (rorR0R1 s t) := by
  unfold rorR0R1; exact Same.foldl _ (fun t i => same_half t _ _ _ _) _ _

theorem same_ror2 (s t : St) : Same t (rorR2R3 s t) := by
  unfold rorR2R3; exact Same.foldl _ (fun t i => same_half t _ _ _ _) _ _

theorem same_vra (c : Ctx) (ins : List Instr) (t : St) (i : Instr) (t' : St) (h : phaseVra c ins t i = .ok t') : Same t t' := by
  have key : ∀ x : M St, (∀ u, x = .ok u → Same t u) → (match x with | .ok x => (pure x : M St) | .error e => c.err e) = .ok t' → Same t t' := by
    intro x hx h
    cases x with
    | error e => cases h
    | ok u => have h := Except.ok.inj h; exact h ▸ hx u rfl
  cases i
  case wr md =>
    cases md
    case hlinecplx => exact key _ (same_hl _ _ _ _ _) h
    case fft => exact key _ (same_fft _ _ _ _ _ _ _) h
    all_goals exact key _ (same_wr _ _ _ _ _) h
  case ldR md r =>
    clear key
    unfold phaseVra at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · have h := Except.ok.inj h; subst h; exact same_ld _ _ _ _
    · have h := Except.ok.inj h; subst h
      refine Same.trans ?_ (same_notes _ _)
      split
      · exact (same_ld _ _ _ _).trans (same_ld _ _ _ _)
      · exact same_ld _ _ _ _
  case wrFn =>
    clear key
    revert t'
    show Leaves t _
    unfold phaseVra
    dsimp only
    refine leaves_ite (leaves_err c _) (leaves_pure ?_)
    have a := same_words t lineWords (c.s0.rag[pV]!.ptr / lineHalves % 8) (fun _ => 0#32) (fun _ => true)
    generalize (List.range lineWords).foldl _ t = u at a ⊢
    exact a.trans ⟨rfl, rfl, rfl⟩
  case fillW x => have h := Except.ok.inj h; exact h ▸ same_fill _ _ _
  case mvWrV x =>
    clear key
    revert t'
    show Leaves t _
    unfold phaseVra
    dsimp only
    exact leaves_ite (leaves_err c _) (leaves_pure (same_word _ _ _ _ _))
  case ror =>
    clear key
    unfold phaseVra at h
    try dsimp only at h
    split at h
    · cases h
    · have h := Except.ok.inj h; subst h; exact .rfl
  all_goals (have h := Except.ok.inj h; subst h; exact .rfl)

theorem same_nco {D : List Reg} (c : Ctx) (ins : List Instr) (t : St) (i : Instr) (hi : simple D i = true) (t' : St) (h : phaseNco c ins t i = .ok t') : Same t t' := by
  cases i <;> first | (cases hi; done) | (cases h; exact ⟨rfl, rfl, rfl⟩)

/-! ## The stores -/

/-- The word addresses that a store writes, from the registers before the bundle. -/
def storesAt (c : St) (w : Nat) : Instr → Prop
  | .stV r _ => (c.reg r).toNat / 64 * 32 ≤ w ∧ w < (c.reg r).toNat / 64 * 32 + 32
  | .stW r _ isBr => if isBr then (∀ x, c.br[r.n]? = some x → w = x.2 / 2) else w = (c.reg r).toNat / 2
  | _ => False

/-- One word of a line store. -/
def putWord (b : Nat) (ws : Array Word) (us : Array Bool) (t : St) (i : Nat) : St :=
  { t with dmem := t.dmem.insert (b + i) ws[i]!, dmemU := if us[i]! then t.dmemU.insert (b + i) else t.dmemU.erase (b + i) }

theorem putWords (b : Nat) (ws : Array Word) (us : Array Bool) : ∀ (l : List Nat) (t : St), (∀ i ∈ l, i < 32) →
    slim (l.foldl (putWord b ws us) t) = slim t ∧ (l.foldl (putWord b ws us) t).sload = t.sload ∧
      ∀ w, ¬ (b ≤ w ∧ w < b + 32) → (l.foldl (putWord b ws us) t).dmem.getD w 0#32 = t.dmem.getD w 0#32
  | [], _, _ => ⟨rfl, rfl, fun _ _ => rfl⟩
  | i :: l, t, hl => by
    obtain ⟨h1, h2, h3⟩ := putWords b ws us l (putWord b ws us t i) fun j hj => hl j (.tail _ hj)
    refine ⟨h1, h2, fun w hw => (h3 w hw).trans ?_⟩
    have := hl i (.head _)
    show (t.dmem.insert (b + i) ws[i]!).getD w 0#32 = _
    rw [Std.HashMap.getD_insert, if_neg]
    rw [beq_iff_eq]; omega

theorem line_dmem (t : St) (ha : Nat) (ws : Array Word) (us : Array Bool) :
    slim (t.setMemLine ha ws us) = slim t ∧ (t.setMemLine ha ws us).sload = t.sload ∧
      ∀ w, ¬ (ha / 64 * 32 ≤ w ∧ w < ha / 64 * 32 + 32) → (t.setMemLine ha ws us).dmem.getD w 0#32 = t.dmem.getD w 0#32 :=
  putWords (ha / 64 * 32) ws us _ t fun _ hi => List.mem_range.mp hi

/-- One op of the memory phase. -/
theorem ld_one {D : List Reg} (t u : St) (hu : slim u = slim t ∧ u.sload = t.sload ∧ u.dmem = t.dmem) (dn : Nat) (v : Word) (hd : D.contains (lateReg dn) = true)
    (r : Reg) (p : Word) (L : List Landing) :
    let t' := { u with sload := u.sload ++ [(3, dn, v)], inflight := L }.setReg r p
    slim t' = (slim t).setReg r p ∧ (Late D t → Late D t') ∧ t'.dmem = t.dmem := by
  have hset : ∀ (t : St), (t.setReg r p).dmem = t.dmem ∧ (t.setReg r p).sload = t.sload := fun t => by
    unfold St.setReg; split <;> exact ⟨rfl, rfl⟩
  refine ⟨?_, fun k x hx => ?_, (hset _).1.trans hu.2.2⟩
  · rw [slim_setReg, ← hu.1]; rfl
  · rw [(hset _).2] at hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [hu.2.1] at hx; exact k x hx
    · obtain rfl := List.mem_singleton.mp hx; exact hd

theorem mem_one {D : List Reg} (c : Ctx) (t : St) (i : Instr) (hi : simple D i = true) (t' : St) (h : phaseMem c t i = .ok t') :
    slim t' = slimMem (slim c.s0) (slim t) i ∧ (Late D t → Late D t') ∧
      ∀ w, ¬ storesAt (slim c.s0) w i → t'.dmem.getD w 0#32 = t.dmem.getD w 0#32 := by
  have hset : ∀ (t : St) (r : Reg) (v : Word), (t.setReg r v).dmem = t.dmem ∧ (t.setReg r v).sload = t.sload := fun t r v => by
    unfold St.setReg; split <;> exact ⟨rfl, rfl⟩
  cases i
  case stV r pm =>
    cases h
    obtain ⟨h1, h2, h3⟩ := line_dmem t (c.s0.reg r).toNat ((List.range lineWords).toArray.map fun j => c.s0.vraWord (c.s0.rag[pSt]!.ptr % 8) j)
      ((List.range lineWords).toArray.map fun j => c.s0.vraWordU (c.s0.rag[pSt]!.ptr % 8) j)
    refine ⟨?_, fun k => k.same ((hset _ _ _).2.trans h2), fun w hw => ?_⟩
    · rw [slim_setReg, h1]; show _ = (slim t).setReg r _; rw [slim_postMod]; rfl
    · rw [(hset _ _ _).1]; exact h3 w hw
  case ldV r pm =>
    cases h
    refine ⟨?_, fun k => k.same (hset _ _ _).2, fun w _ => by rw [(hset _ _ _).1]⟩
    rw [slim_setReg]; show _ = (slim t).setReg r _; rw [slim_postMod]; rfl
  case ldScalar d r pm =>
    simp only [simple, Bool.and_eq_true, decide_eq_true_eq] at hi
    have hc : ∀ (t : St) (b : Bool) (m : String), slim (t.check b m) = slim t ∧ (t.check b m).sload = t.sload ∧ (t.check b m).dmem = t.dmem := fun t b m => by
      unfold St.check; split <;> first | exact ⟨rfl, rfl, rfl⟩ | (split <;> exact ⟨rfl, rfl, rfl⟩)
    have hn : ∀ (t : St) (b : Bool) (m : String), slim (t.noteIf b m) = slim t ∧ (t.noteIf b m).sload = t.sload ∧ (t.noteIf b m).dmem = t.dmem := fun t b m => by
      unfold St.noteIf; split <;> exact ⟨rfl, rfl, rfl⟩
    have hd : lateReg (if d.isA then d.n else 100 + d.n) = d := by
      obtain ⟨a, n⟩ := d
      have : n < 100 := hi.1
      unfold lateReg
      cases a
      · simp only [Bool.false_eq_true, if_false]; rw [if_pos (by omega)]; simp
      · simp only [if_true]; rw [if_neg (by omega)]
    cases h
    have F := fun b m b' m' v L => ld_one (D := D) t ((t.check b m).noteIf b' m')
      ⟨(hn _ _ _).1.trans (hc _ _ _).1, (hn _ _ _).2.1.trans (hc _ _ _).2.1, (hn _ _ _).2.2.trans (hc _ _ _).2.2⟩
      (if d.isA then d.n else 100 + d.n) v (hd.symm ▸ hi.2) r (postMod c.s0 (c.s0.reg r) pm) L
    refine ⟨(F _ _ _ _ _ _).1.trans ?_, (F _ _ _ _ _ _).2.1, fun w _ => congrArg (fun M => Std.HashMap.getD M w 0#32) (F _ _ _ _ _ _).2.2⟩
    show _ = (slim t).setReg r _
    rw [slim_postMod]; rfl
  case stW r pm isBr =>
    have ins : ∀ (d : Std.HashMap Nat Word) (a w : Nat) (v : Word), w ≠ a → (d.insert a v).getD w 0#32 = d.getD w 0#32 := fun d a w v hw => by
      rw [Std.HashMap.getD_insert, if_neg]; rw [beq_iff_eq]; exact fun e => hw e.symm
    unfold phaseMem at h
    cases isBr with
    | false =>
      cases h
      refine ⟨?_, fun k => k.same (hset _ _ _).2, fun w hw => ?_⟩
      · rw [slim_setReg]; show _ = (slim t).setReg r _; rw [slim_postMod]; rfl
      · rw [(hset _ _ _).1]; exact ins _ _ _ _ hw
    | true =>
      cases hb : c.s0.br[r.n]? with
      | none => simp only [hb, if_true] at h; cases h
      | some x =>
        obtain ⟨cd, prev⟩ := x
        simp only [hb, if_true] at h
        cases h
        refine ⟨?_, fun k => k.same (hset _ _ _).2, fun w hw => ?_⟩
        · have hb' : (slim c.s0).br[r.n]? = some (cd, prev) := hb
          rw [slim_setReg]
          show _ = St.setReg (if true = true then _ else _) r _
          rw [if_pos rfl, hb', slim_postMod]; rfl
        · rw [(hset _ _ _).1]
          refine ins _ _ _ _ fun e => hw ?_
          show if true = true then ∀ x, (slim c.s0).br[r.n]? = some x → w = x.2 / 2 else w = ((slim c.s0).reg r).toNat / 2
          rw [if_pos rfl]
          intro x hx
          have hb' : (slim c.s0).br[r.n]? = some (cd, prev) := hb
          rw [hb'] at hx; cases hx; exact e
  all_goals first | (cases hi; done) | (cases h; exact ⟨rfl, id, fun _ _ => rfl⟩)

theorem scalar_one {D : List Reg} (c : Ctx) (t : St) (i : Instr) (hi : simple D i = true) (t' : St) (h : phaseScalar c t i = .ok t') :
    slim t' = slimScalar (slim c.s0) (slim t) i ∧ t'.sload = t.sload ∧ t'.dmem = t.dmem := by
  have hset : ∀ (t : St) (r : Reg) (v : Word), (t.setReg r v).sload = t.sload ∧ (t.setReg r v).dmem = t.dmem := fun t r v => by
    unfold St.setReg; split <;> exact ⟨rfl, rfl⟩
  cases i
  case mv d x => cases h; exact ⟨by rw [slim_setReg, ← slim_src]; rfl, hset _ _ _⟩
  case add d x y sub => cases h; exact ⟨by rw [slim_setReg, ← slim_src, ← slim_src]; rfl, hset _ _ _⟩
  case logic op d x y => cases h; exact ⟨by rw [slim_setReg, ← slim_src, ← slim_src]; rfl, hset _ _ _⟩
  case setCreg n v =>
    first | (cases hi; done) | skip
    unfold phaseScalar at h
    split at h
    · cases h
    · cases h; exact ⟨rfl, rfl, rfl⟩
  case setLoop x => cases h; exact ⟨by show _ = { slim t with loopCnt := some ((slim c.s0).src x).toNat }; rw [slim_src]; rfl, rfl, rfl⟩
  case ror =>
    unfold phaseScalar at h
    split at h
    · split at h
      · cases h
      · have h := Except.ok.inj h; subst h
        have := same_ror2 c.s0 t
        exact ⟨this.1, this.3, this.2⟩
    · have h := Except.ok.inj h; subst h
      have := same_ror c.s0 t
      exact ⟨this.1, this.3, this.2⟩
  all_goals first | (cases hi; done) | (cases h; exact ⟨rfl, rfl, rfl⟩)

theorem mem_all {D : List Reg} (c : Ctx) : ∀ (l : List Instr) (t t' : St), l.all (simple D) = true → l.foldlM (phaseMem c) t = .ok t' →
    slim t' = l.foldl (slimMem (slim c.s0)) (slim t) ∧ (Late D t → Late D t') ∧
      ∀ w, (∀ i ∈ l, ¬ storesAt (slim c.s0) w i) → t'.dmem.getD w 0#32 = t.dmem.getD w 0#32
  | [], t, t', _, h => by cases h; exact ⟨rfl, id, fun _ _ => rfl⟩
  | i :: l, t, t', hp, h => by
    rw [List.all_cons, Bool.and_eq_true] at hp
    rw [List.foldlM_cons] at h
    cases hx : phaseMem c t i with
    | error e => rw [hx] at h; cases h
    | ok u =>
      rw [hx] at h
      obtain ⟨a1, a2, a3⟩ := mem_one c t i hp.1 u hx
      obtain ⟨b1, b2, b3⟩ := mem_all c l u t' hp.2 h
      exact ⟨by rw [b1, a1]; rfl, fun k => b2 (a2 k), fun w hw => (b3 w fun j hj => hw j (.tail _ hj)).trans (a3 w (hw i (.head _)))⟩

theorem scalar_all {D : List Reg} (c : Ctx) : ∀ (l : List Instr) (t t' : St), l.all (simple D) = true → l.foldlM (phaseScalar c) t = .ok t' →
    slim t' = l.foldl (slimScalar (slim c.s0)) (slim t) ∧ t'.sload = t.sload ∧ t'.dmem = t.dmem
  | [], t, t', _, h => by cases h; exact ⟨rfl, rfl, rfl⟩
  | i :: l, t, t', hp, h => by
    rw [List.all_cons, Bool.and_eq_true] at hp
    rw [List.foldlM_cons] at h
    cases hx : phaseScalar c t i with
    | error e => rw [hx] at h; cases h
    | ok u =>
      rw [hx] at h
      obtain ⟨a1, a2, a3⟩ := scalar_one c t i hp.1 u hx
      obtain ⟨b1, b2, b3⟩ := scalar_all c l u t' hp.2 h
      exact ⟨by rw [b1, a1]; rfl, b2.trans a2, b3.trans a3⟩

theorem nco_all {D : List Reg} (c : Ctx) (ins : List Instr) : ∀ (l : List Instr) (t t' : St), l.all (simple D) = true → l.foldlM (phaseNco c ins) t = .ok t' → Same t t'
  | [], t, t', _, h => by cases h; exact .rfl
  | i :: l, t, t', hp, h => by
    rw [List.all_cons, Bool.and_eq_true] at hp
    rw [List.foldlM_cons] at h
    cases hx : phaseNco c ins t i with
    | error e => rw [hx] at h; cases h
    | ok u => rw [hx] at h; exact (same_nco c ins t i hp.1 u hx).trans (nco_all c ins l u t' hp.2 h)

/-- The data path of a bundle, on the slim state. -/
def slimPath (ins : List Instr) (c : St) : St := ins.foldl (slimScalar c) (ins.foldl (slimMem c) c)

theorem path_slim {D : List Reg} (p : MProg) (pc : Nat) (ins : List Instr) (s t : St) (hp : ins.all (simple D) = true) (h : dataPath p pc ins s = .ok t) :
    slim t = slimPath ins (slim s) ∧ (Late D s → Late D t) ∧
      ∀ w, (∀ i ∈ ins, ¬ storesAt (slim s) w i) → t.dmem.getD w 0#32 = s.dmem.getD w 0#32 := by
  unfold dataPath at h
  simp only [bind, Except.bind] at h
  split at h; · cases h
  rename_i v1 h1
  split at h; · cases h
  rename_i v2 h2
  split at h; · cases h
  rename_i v3 h3
  split at h; · cases h
  rename_i v4 h4
  split at h; · cases h
  rename_i v5 h5
  split at h; · cases h
  rename_i v6 h6
  split at h; · cases h
  rename_i v7 h7
  have a : Same s v4 := (((Same.foldlM _ (fun t x t' => same_mode _ t x t') _ _ _ h1).trans (Same.foldlM _ (fun t x t' => same_rd _ t x t') _ _ _ h2)).trans
    (Same.foldlM _ (fun t x t' => same_au _ t x t') _ _ _ h3)).trans (Same.foldlM _ (fun t x t' => same_vra _ _ t x t') _ _ _ h4)
  obtain ⟨b1, b2, b3⟩ := mem_all _ _ _ _ hp h5
  obtain ⟨c1, c2, c3⟩ := scalar_all _ _ _ _ hp h6
  have d := nco_all _ _ _ _ _ hp h7
  have e : ∃ rag, t = { v7 with rag := rag } := by
    simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; exact ⟨_, rfl⟩)
  obtain ⟨rag, rfl⟩ := e
  refine ⟨?_, fun k => (b2 (k.same a.3)).same (d.3.trans c2), fun w hw => ?_⟩
  · show slim v7 = _
    rw [d.1, c1, b1, a.1]; rfl
  · show v7.dmem.getD w 0#32 = _
    rw [d.2, c3, b3 w hw, a.2]

/-! ## A bundle -/

/-- The control part of a bundle at `pc`, on the slim state after its data path. -/
def slimNext (p : MProg) (pc : Nat) (ins : List Instr) (t : St) : St :=
  let loops0 := if ins.any (fun | .loopBegin => true | _ => false) && (match t.loops.head? with | some f => f.start != pc | none => true) then
      (⟨pc, (p.loopEnd.lookup pc).getD 0, if t.loopCnt.getD 0 == 0 then 65536 else t.loopCnt.getD 0⟩ : Frame) :: t.loops
    else t.loops
  let r := popLoops pc loops0
  { t with
    loops := r.1
    pc := match t.jump with
      | some (0, some x) => x
      | _ => r.2.getD (pc + 1)
    jump := if (!ins.any fun | .fnop => true | _ => false) && ins.any (fun | .rts => true | _ => false) then some (1, none) else
      match t.jump with
      | some (n + 1, x) => some (n, x)
      | _ => none
    halted := match t.jump with
      | some (0, none) => true
      | _ => false }

/-- A bundle on the slim state. -/
def slimStep (p : MProg) (s : St) : St :=
  let ins := p.code[s.pc]?.getD []
  slimNext p s.pc ins (if ins.any (fun | .fnop => true | _ => false) then s else slimPath ins s)

/-- The loads that land in a bundle write registers of `D`, and nothing else happens. -/
theorem land_puts {D : List Reg} (ins : List Instr) (t : St) (h : Late D t) :
    ∃ ws, (∀ x ∈ ws, D.contains x.1 = true) ∧ slim (landScalar ins t) = puts ws (slim t) ∧ Late D (landScalar ins t) ∧ (landScalar ins t).dmem = t.dmem := by
  unfold landScalar
  dsimp only
  have key : ∀ (l : List (Nat × Nat × Word)) (u : St), (∀ x ∈ l, D.contains (lateReg x.2.1) = true) → Late D u →
      ∃ ws, (∀ x ∈ ws, D.contains x.1 = true) ∧
        let v := l.foldl (fun t (x : Nat × Nat × Word) => if (ins.filterMap Instr.directWrite?).contains (lateReg x.2.1) then t else t.setReg (lateReg x.2.1) x.2.2) u
        slim v = puts ws (slim u) ∧ Late D v ∧ v.dmem = u.dmem := by
    intro l
    induction l with
    | nil => exact fun u _ hu => ⟨[], (fun _ h => nomatch h), rfl, hu, rfl⟩
    | cons x l ih =>
      intro u hl hu
      have e1 : ∀ (r : Reg) (v : Word), (u.setReg r v).sload = u.sload ∧ (u.setReg r v).dmem = u.dmem := fun r v => by
        unfold St.setReg; split <;> exact ⟨rfl, rfl⟩
      rw [List.foldl_cons]
      by_cases hc : (ins.filterMap Instr.directWrite?).contains (lateReg x.2.1) = true
      · rw [if_pos hc]; exact ih u (fun y hy => hl y (.tail _ hy)) hu
      · rw [if_neg hc]
        obtain ⟨ws, h1, h2, h3, h4⟩ := ih (u.setReg (lateReg x.2.1) x.2.2) (fun y hy => hl y (.tail _ hy)) (hu.same (e1 _ _).1)
        refine ⟨(lateReg x.2.1, x.2.2) :: ws, fun y hy => ?_, by rw [h2, slim_setReg]; rfl, h3, h4.trans (e1 _ _).2⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hl x (.head _)
        · exact h1 y hy
  rw [List.partition_eq_filter_filter]
  exact key _ { t with sload := _ } (fun x hx => h x (List.mem_filter.mp hx).1) fun x hx => h x (List.mem_filter.mp hx).1

/-- What holds of every result of `x`. -/
def Ends (P : St → Prop) (x : M St) : Prop := ∀ t, x = .ok t → P t

theorem ends_pure {P : St → Prop} {u : St} (h : P u) : Ends P (pure u) := fun _ e => by cases e; exact h
theorem ends_throw (P : St → Prop) (e : String) : Ends P (throw e) := fun _ h => by cases h
theorem ends_bind {α : Type} {P : St → Prop} {x : M α} {f : α → M St} (h : ∀ a, x = .ok a → Ends P (f a)) : Ends P (x >>= f) := fun t e => by
  cases x with
  | error _ => cases e
  | ok a => exact h a rfl t e

/-- What `step_slim` says of the result `t`. -/
def Moved (D : List Reg) (p : MProg) (ins : List Instr) (s t : St) : Prop :=
  (∃ ws, (∀ x ∈ ws, D.contains x.1 = true) ∧
    slim t = slimNext p s.pc ins (puts ws (if ins.any (fun | .fnop => true | _ => false) then slim s else slimPath ins (slim s)))) ∧ Late D t ∧
    ∀ w, (∀ i ∈ ins, ¬ storesAt (slim s) w i) → t.dmem.getD w 0#32 = s.dmem.getD w 0#32

theorem slim_age {D : List Reg} (t : St) (pc k : Nat) (l : List Frame) (j : Option (Nat × Option Nat)) (h : Bool) (v : VHist) (hs : Late D t) :
    slim (age { t with pc := pc, k := k, loops := l, jump := j, halted := h, vHist := v }) =
      { slim t with pc := pc, loops := l, jump := j, halted := h } ∧
    Late D (age { t with pc := pc, k := k, loops := l, jump := j, halted := h, vHist := v }) ∧
    (age { t with pc := pc, k := k, loops := l, jump := j, halted := h, vHist := v }).dmem = t.dmem :=
  ⟨rfl, fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hs y hy, rfl⟩

set_option maxHeartbeats 4000000 in
theorem step_moved {D : List Reg} (p : MProg) (s : St) (ins : List Instr) (hins : p.code[s.pc]? = some ins) (hp : ins.all (simple D) = true) (hs : Late D s) :
    Ends (Moved D p ins s) (step p s) := by
  unfold step
  dsimp only
  rw [hins]
  dsimp only
  have h1 (t : St) (hf : ins.any (fun | .fnop => true | _ => false) = true) (h : (Pure.pure (landNco (landData s)) : M St) = .ok t) :
      slim t = (if ins.any (fun | .fnop => true | _ => false) then slim s else slimPath ins (slim s)) ∧ Late D t ∧
        ∀ w, (∀ i ∈ ins, ¬ storesAt (slim s) w i) → t.dmem.getD w 0#32 = s.dmem.getD w 0#32 := by
    cases h; rw [if_pos hf]; exact ⟨rfl, hs, fun _ _ => rfl⟩
  have h2 (t : St) (hf : ins.any (fun | .fnop => true | _ => false) = false) (h : dataPath p s.pc ins (landNco (landData s)) = .ok t) :
      slim t = (if ins.any (fun | .fnop => true | _ => false) then slim s else slimPath ins (slim s)) ∧ Late D t ∧
        ∀ w, (∀ i ∈ ins, ¬ storesAt (slim s) w i) → t.dmem.getD w 0#32 = s.dmem.getD w 0#32 := by
    rw [hf, if_neg Bool.false_ne_true]
    obtain ⟨a, b, c⟩ := path_slim p s.pc ins _ t hp h
    exact ⟨a, b hs, c⟩
  have h3 (l : List Instr) (t : St) (K : slim t = (if ins.any (fun | .fnop => true | _ => false) then slim s else slimPath ins (slim s)) ∧ Late D t ∧
        ∀ w, (∀ i ∈ ins, ¬ storesAt (slim s) w i) → t.dmem.getD w 0#32 = s.dmem.getD w 0#32) :
      (∃ ws, (∀ x ∈ ws, D.contains x.1 = true) ∧
          slim (landScalar l t) = puts ws (if ins.any (fun | .fnop => true | _ => false) then slim s else slimPath ins (slim s))) ∧ Late D (landScalar l t) ∧
        ∀ w, (∀ i ∈ ins, ¬ storesAt (slim s) w i) → (landScalar l t).dmem.getD w 0#32 = s.dmem.getD w 0#32 := by
    obtain ⟨ws, w1, w2, w3, w4⟩ := land_puts l t K.2.1
    exact ⟨⟨ws, w1, by rw [w2, K.1]⟩, w3, fun w hw => by rw [w4]; exact K.2.2 w hw⟩
  -- the control part, for a state `v` after the data path
  have leaf : ∀ (v : St) (pc : Nat) (l : List Frame) (j : Option (Nat × Option Nat)) (h : Bool),
      ((∃ ws, (∀ x ∈ ws, D.contains x.1 = true) ∧
          slim v = puts ws (if ins.any (fun | .fnop => true | _ => false) then slim s else slimPath ins (slim s))) ∧ Late D v ∧
        ∀ w, (∀ i ∈ ins, ¬ storesAt (slim s) w i) → v.dmem.getD w 0#32 = s.dmem.getD w 0#32) →
      { slim v with pc := pc, loops := l, jump := j, halted := h } = slimNext p s.pc ins (slim v) →
      Moved D p ins s (age { v with pc := pc, k := s.k + 1, loops := l, jump := j, halted := h, vHist := s.vHist.push s.vPrec }) := by
    intro v pc l j h K e
    obtain ⟨a, b, c⟩ := slim_age v pc (s.k + 1) l j h (s.vHist.push s.vPrec) K.2.1
    refine ⟨?_, b, fun w hw => ?_⟩
    · obtain ⟨ws, w1, w2⟩ := K.1
      exact ⟨ws, w1, by rw [a, e, w2]⟩
    · rw [c]; exact K.2.2 w hw
  split
  · rename_i u hu
    have := List.all_eq_true.mp hp _ (List.mem_of_find?_eq_some hu)
    cases this
  cases hn : ins.any (fun | .fnop => true | _ => false) <;> cases hb : ins.any (fun | .loopBegin => true | _ => false) <;>
    cases hr : ins.any (fun | .rts => true | _ => false)
  all_goals
    simp only [if_true, if_false, Bool.false_eq_true, Bool.not_false, Bool.true_and]
    refine ends_bind fun v hv => ?_
    first
      | (have K := h3 [] v (h1 v hn hv); generalize landScalar [] v = v at K ⊢)
      | (have K := h3 ins v (h2 v hn hv); generalize landScalar ins v = v at K ⊢)
    repeat' first
      | exact ends_throw _ _
      | (refine ends_pure (leaf _ _ _ _ _ K ?_)
         clear leaf h1 h2 h3 K hins hp hs hv
         unfold slimNext
         have e1 : (slim v).loops = v.loops := rfl
         have e2 : (slim v).jump = v.jump := rfl
         have e3 : (slim v).loopCnt = v.loopCnt := rfl
         simp only [hn, hb, hr, e1, e2, e3]
         clear hn hb hr e1 e2 e3
         simp_all)
      | (refine ends_bind fun _ h => ?_; cases h; done)
      | split

/-- **A bundle of simple scalar ops and loads into `D`**: its slim part comes from the slim part, up to registers of `D`, and memory changes at the addresses of
its stores only. -/
theorem step_late {D : List Reg} (p : MProg) (s t : St) (hp : (p.code[s.pc]?.getD []).all (simple D) = true) (hs : Late D s) (h : step p s = .ok t) :
    (∃ ws, (∀ x ∈ ws, D.contains x.1 = true) ∧ slim t = slimNext p s.pc (p.code[s.pc]?.getD [])
      (puts ws (if (p.code[s.pc]?.getD []).any (fun | .fnop => true | _ => false) then slim s else slimPath (p.code[s.pc]?.getD []) (slim s)))) ∧ Late D t ∧
      ∀ w, (∀ i ∈ p.code[s.pc]?.getD [], ¬ storesAt (slim s) w i) → t.dmem.getD w 0#32 = s.dmem.getD w 0#32 := by
  cases hins : p.code[s.pc]? with
  | none => unfold step at h; dsimp only at h; rw [hins] at h; cases h
  | some ins =>
    have hpi : ins.all (simple D) = true := by rw [hins] at hp; exact hp
    exact step_moved p s ins hins hpi hs t h

theorem simple_nil (i : Instr) (h : plain i = true) : simple [] i = true := by cases i <;> first | exact h | cases h

/-- **A bundle of simple scalar ops**: its slim part comes from the slim part, and memory changes at the addresses of its stores only. -/
theorem step_slim (p : MProg) (s t : St) (hp : (p.code[s.pc]?.getD []).all plain = true) (hs : s.sload = []) (h : step p s = .ok t) :
    slim t = slimStep p (slim s) ∧ t.sload = [] ∧
      ∀ w, (∀ i ∈ p.code[s.pc]?.getD [], ¬ storesAt (slim s) w i) → t.dmem.getD w 0#32 = s.dmem.getD w 0#32 := by
  obtain ⟨⟨ws, a1, a2⟩, b, c⟩ := step_late (D := []) p s t (List.all_eq_true.mpr fun i hi => simple_nil i (List.all_eq_true.mp hp i hi))
    (fun x hx => by rw [hs] at hx; cases hx) h
  refine ⟨?_, ?_, c⟩
  · cases ws with
    | nil => exact a2
    | cons x _ => cases a1 x (.head _)
  · cases hl : t.sload with
    | nil => rfl
    | cons x _ => cases b x (by rw [hl]; exact .head _)

/-! ## A text without stores -/

/-- Memory and the control state are left alone. -/
structure Calm (t t' : St) : Prop where
  dmem : t'.dmem = t.dmem
  loops : t'.loops = t.loops
  jump : t'.jump = t.jump

theorem Calm.rfl {t : St} : Calm t t := ⟨Eq.refl _, Eq.refl _, Eq.refl _⟩
theorem Calm.trans {a b c : St} (h : Calm a b) (k : Calm b c) : Calm a c := ⟨k.1.trans h.1, k.2.trans h.2, k.3.trans h.3⟩
theorem Same.calm {t t' : St} (h : Same t t') : Calm t t' := ⟨h.dmem, (congrArg St.loops h.slim : (Machine.slim t').loops = (Machine.slim t).loops), (congrArg St.jump h.slim : (Machine.slim t').jump = (Machine.slim t).jump)⟩
theorem calm_setReg (t : St) (r : Reg) (v : Word) : Calm t (t.setReg r v) := by unfold St.setReg; split <;> exact ⟨rfl, rfl, rfl⟩

theorem Calm.put {t u : St} (h : Calm t u) (r : Reg) (v : Word) : Calm t (u.setReg r v) := h.trans (calm_setReg u r v)

theorem Calm.foldl {α : Type} (f : St → α → St) (hf : ∀ t x, Calm t (f t x)) : ∀ (l : List α) (t : St), Calm t (l.foldl f t)
  | [], _ => .rfl
  | x :: l, t => (hf t x).trans (foldl f hf l (f t x))

theorem Calm.foldlM {α : Type} (P : α → Bool) (f : St → α → M St) (hf : ∀ t x t', P x = true → f t x = .ok t' → Calm t t') :
    ∀ (l : List α) (t t' : St), l.all P = true → l.foldlM f t = .ok t' → Calm t t'
  | [], t, t', _, h => by cases h; exact .rfl
  | x :: l, t, t', hp, h => by
    rw [List.all_cons, Bool.and_eq_true] at hp
    rw [List.foldlM_cons] at h
    cases hx : f t x with
    | error e => rw [hx] at h; cases h
    | ok u => rw [hx] at h; exact (hf t x u hp.1 hx).trans (foldlM P f hf l u t' hp.2 h)

def noStore : Instr → Bool
  | .stV .. | .stW .. => false
  | _ => true

theorem calm_mem (c : Ctx) (t : St) (i : Instr) (t' : St) (hi : noStore i = true) (h : phaseMem c t i = .ok t') : Calm t t' := by
  cases i
  case ldScalar d r pm => cases h; (refine Calm.put ?_ _ _; exact ⟨rfl, rfl, rfl⟩)
  case ldV r pm => cases h; (refine Calm.put ?_ _ _; exact ⟨rfl, rfl, rfl⟩)
  all_goals first | (cases hi; done) | (cases h; exact .rfl)

theorem calm_ipRead (c : Ctx) (t : St) (d : Reg) (ix m : Src) : Calm t (ipReadOp c t d ix m) := by
  unfold ipReadOp
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl⟩
    · (refine Calm.put ?_ _ _; exact ⟨rfl, rfl, rfl⟩)

theorem calm_scalar (c : Ctx) (t : St) (i : Instr) (t' : St) (h : phaseScalar c t i = .ok t') : Calm t t' := by
  cases i
  case mv | add | logic => cases h; exact calm_setReg _ _ _
  case ipRd d ix m => cases h; exact calm_ipRead _ _ _ _ _
  case setCreg n v =>
    unfold phaseScalar at h
    split at h
    · cases h
    · cases h; exact ⟨rfl, rfl, rfl⟩
  case ror =>
    unfold phaseScalar at h
    split at h
    · split at h
      · cases h
      · have h := Except.ok.inj h; subst h; exact (same_ror2 c.s0 t).calm
    · have h := Except.ok.inj h; subst h; exact (same_ror c.s0 t).calm
  all_goals (cases h; exact ⟨rfl, rfl, rfl⟩)

theorem calm_nco (c : Ctx) (ins : List Instr) (t : St) (i : Instr) (t' : St) (h : phaseNco c ins t i = .ok t') : Calm t t' := by
  cases i
  case ncoSwap r =>
    cases h
    have k := calm_setReg (t.noteIf (ncoLookOdd c.s0 ins) s!"pc {c.pc}: phase read beside an nco 1 bundle after a phase write (not measured)") r (ncoLook c.s0 ins)
    exact ⟨k.1, k.2, k.3⟩
  case ncoRead r => cases h; (refine Calm.put ?_ _ _; exact ⟨rfl, rfl, rfl⟩)
  all_goals (cases h; exact ⟨rfl, rfl, rfl⟩)

theorem calm_land (ins : List Instr) (t : St) : Calm t (landScalar ins t) := by
  unfold landScalar
  dsimp only
  refine Calm.trans (b := { t with sload := (t.sload.partition (·.1 == 0)).2 }) ⟨rfl, rfl, rfl⟩ (Calm.foldl _ (fun u x => ?_) _ _)
  repeat' split
  all_goals first | exact .rfl | exact calm_setReg _ _ _

theorem calm_path (p : MProg) (pc : Nat) (ins : List Instr) (s t : St) (hp : ins.all noStore = true) (h : dataPath p pc ins s = .ok t) : Calm s t := by
  have all : ins.all (fun _ => true) = true := List.all_eq_true.mpr fun _ _ => rfl
  obtain ⟨v1, h1, h⟩ := Modes.bind_ok h
  obtain ⟨v2, h2, h⟩ := Modes.bind_ok h
  obtain ⟨v3, h3, h⟩ := Modes.bind_ok h
  obtain ⟨v4, h4, h⟩ := Modes.bind_ok h
  obtain ⟨v5, h5, h⟩ := Modes.bind_ok h
  obtain ⟨v6, h6, h⟩ := Modes.bind_ok h
  obtain ⟨v7, h7, h⟩ := Modes.bind_ok h
  have a : Same s v4 := (((Same.foldlM _ (fun t x t' => same_mode _ t x t') _ _ _ h1).trans (Same.foldlM _ (fun t x t' => same_rd _ t x t') _ _ _ h2)).trans
    (Same.foldlM _ (fun t x t' => same_au _ t x t') _ _ _ h3)).trans (Same.foldlM _ (fun t x t' => same_vra _ _ t x t') _ _ _ h4)
  have b := Calm.foldlM noStore _ (fun t x t' => calm_mem _ t x t') _ _ _ hp h5
  have c := Calm.foldlM (fun _ => true) _ (fun t x t' _ => calm_scalar _ t x t') _ _ _ all h6
  have d := Calm.foldlM (fun _ => true) _ (fun t x t' _ => calm_nco _ _ t x t') _ _ _ all h7
  have e : ∃ rag, t = { v7 with rag := rag } := by
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; exact ⟨_, rfl⟩)
  obtain ⟨rag, rfl⟩ := e
  exact ((a.calm.trans b).trans (c.trans d)).trans ⟨rfl, rfl, rfl⟩

/-- The control state never leads to a bundle before `lo`, and to a return only. -/
structure From (lo : Nat) (s : St) : Prop where
  pc : lo ≤ s.pc
  loops : ∀ f ∈ s.loops, lo ≤ f.start
  jump : ∀ x ∈ s.jump, x.2 = none

theorem from_pop (lo pc : Nat) : ∀ (L : List Frame), (∀ f ∈ L, lo ≤ f.start) → (∀ f ∈ (popLoops pc L).1, lo ≤ f.start) ∧ ∀ x ∈ (popLoops pc L).2, lo ≤ x
  | [], _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | f :: L, h => by
    unfold popLoops
    split
    · split
      · refine ⟨fun g hg => ?_, fun x hx => by cases hx; exact h f (.head _)⟩
        cases hg with
        | head => exact h f (.head _)
        | tail _ hg => exact h g (.tail _ hg)
      · exact from_pop lo pc L fun g hg => h g (.tail _ hg)
    · exact ⟨h, fun _ h => nomatch h⟩

set_option maxHeartbeats 4000000 in
theorem step_calm (p : MProg) (lo : Nat) (s : St) (ins : List Instr) (hins : p.code[s.pc]? = some ins) (hp : ins.all noStore = true) (hs : From lo s) :
    Ends (fun t => t.dmem = s.dmem ∧ From lo t) (step p s) := by
  unfold step
  dsimp only
  rw [hins]
  dsimp only
  have a0 : Calm s (landNco (landData s)) := ⟨rfl, rfl, rfl⟩
  have h1 (t : St) (h : (Pure.pure (landNco (landData s)) : M St) = .ok t) (l : List Instr) : Calm s (landScalar l t) := by
    have h := Except.ok.inj h; subst h; exact a0.trans (calm_land _ _)
  have h2 (t : St) (h : dataPath p s.pc ins (landNco (landData s)) = .ok t) (l : List Instr) : Calm s (landScalar l t) :=
    (a0.trans (calm_path p s.pc ins _ t hp h)).trans (calm_land _ _)
  generalize ins.any (fun | .fnop => true | _ => false) = nop
  generalize ins.any (fun | .loopBegin => true | _ => false) = lb
  generalize ins.any (fun | .rts => true | _ => false) = rt
  -- the control part, from a state `v` after the data path
  have leaf : ∀ (v : St) (L : List Frame) (j : Option (Nat × Option Nat)) (h : Bool), Calm s v → (∀ f ∈ L, lo ≤ f.start) → (∀ x ∈ j, x.2 = none) →
      (fun (t : St) => t.dmem = s.dmem ∧ From lo t)
        (age { v with pc := (popLoops s.pc L).2.getD (s.pc + 1), k := s.k + 1, loops := (popLoops s.pc L).1, jump := j, halted := h, vHist := s.vHist.push s.vPrec }) := by
    intro v L j h K hL hj
    obtain ⟨a, b⟩ := from_pop lo s.pc L hL
    refine ⟨K.dmem, ?_, a, hj⟩
    show lo ≤ (popLoops s.pc L).2.getD (s.pc + 1)
    cases hb : (popLoops s.pc L).2 with
    | none => exact Nat.le_succ_of_le hs.pc
    | some x => exact b x hb
  split
  · exact ends_bind fun _ h => by cases h
  have jmp : ∀ (v : St) (n : Nat) (o : Option Nat), Calm s v → v.jump = some (n, o) → o = none := fun v n o K h => hs.jump (n, o) (K.jump ▸ h)
  have lps : ∀ (v : St), Calm s v → ∀ f ∈ v.loops, lo ≤ f.start := fun v K f hf => hs.loops f (K.loops ▸ hf)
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

end Vspa.Machine
