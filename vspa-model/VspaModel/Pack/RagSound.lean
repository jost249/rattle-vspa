/-
The address generators inside one bundle: `Machine.ragUpdate` against the packer's timed model
(toolchain layer T2, docs/PACK.md).

The timed model (Pack/Visibility.lean) says: every write of a resource computes its value from
the state before the bundle, and between writes of one resource with the same visibility the one
latest in program order (`ord`) wins. Pack/Deps.lean splits each address generator into four
resources, one per field of `Machine.Rag` (pointer, increment, range 1, range 2), and gives every
op a `phase`: 0 for ops that post-modify a pointer, 1 for `clr.VRA`, 2 for the sets. Measure.lean
orders the ops of one bundle by bundle, then phase, then slot (`ordAt`).

`ragUpdate_field` proves that this is what `Machine.ragUpdate` does. Each field of each generator
ends as the value of its last writer in the order "phase, then position in the bundle", that
writer's value depends only on the generators before the bundle (`val`), and a field with no
writer keeps its value. `writes_iff_deps` (a check, `DepsCheck`) ties `Writes` to the resources
`Deps.effRaw` names.

The reads: every op reads the generators as they were before the bundle (`Machine.Run`:
`c.s0.rag`), `fill.w` and `mv.w [rV]` included (🧪 ISS 2026-12-22, tests/machine/vspa/vptr.sx;
the machine used to give `fill.w` an rV set in its own bundle, after an earlier measurement).

Two bundles are outside the timed model, because the ISS and silicon differ there (2026-12-22,
docs/MACHINE.md): `fill.w` / `mv.w [rV]` beside a `set.VRAptr` of another port (`Machine.vCancel`; on
the ISS rV loses its post-increment, on the chip it steps), and beside a `set.VRAincr rV`
(`Machine.vIncr`; the ISS steps by the new increment, the chip by the old one). The machine stops in
both; `ragUpdate_field` assumes neither, the packer must not form one (Deps), and `vspa-check`
reports them in a hand-written kernel (T17-vptr-cancel, T17-vincr-same).

`clr.VRA` beside `set.VRAincr` is a third: `ragUpdate` lets the set stand, as the chip does (✅ one board, 2026-12-25); on the ISS the increment is 0
afterwards (🧪 2026-12-25, `tests/full/diff_two.py`; `set.VRAptr` stands on both). The machine stops at it (`Machine.clrIncr`), so what
`ragUpdate_field` says about that bundle is about no run. The packer forms none from two bundles (`Deps.chainCons`); T17-clr-incr reports it.
-/
import VspaModel.Machine.Run
import VspaModel.Pack.Deps

namespace Vspa.Pack.RagSound

open Vspa.Machine Vspa.Pack

/-- The op's place among the writes of its bundle in `ragUpdate`. -/
def phase : Instr → Nat
  | .clrVRA => 1
  | .setPtr .. | .setIncr .. | .setRange .. => 2
  | _ => 0

/-- The fields of an address generator (the timed model's resources `ptr`, `incr`, `rng 1`,
`rng 2`). -/
inductive Fld where
  | ptr | incr | rng1 | rng2
  deriving DecidableEq, Repr

/-- A field's value. -/
def get : Fld → Rag → Int × Int
  | .ptr, r => (r.ptr, 0)
  | .incr, r => (r.incr, 0)
  | .rng1, r => (r.start1, r.wrap1)
  | .rng2, r => (r.start2, r.wrap2)

/-- Does the op write field `f` of generator `q`? -/
def Writes (i : Instr) (f : Fld) (q : Nat) : Bool :=
  match i with
  | .clrVRA => decide (q < 5)
  | .setPtr p _ => f == .ptr && p == q
  | .setIncr p _ => f == .incr && p == q
  | .setRange 1 p _ _ => f == .rng1 && p == q
  | .setRange _ p _ _ => f == .rng2 && p == q
  | i => f == .ptr && touches [i] q

/-- The value it writes there: from the generators before the bundle (`rag0`) only. -/
def val (rag0 : Array Rag) (i : Instr) (f : Fld) (q : Nat) : Int × Int :=
  match i with
  | .clrVRA => get f {}
  | .setPtr p v => (((v % 2 ^ ragBits p : Nat) : Int), 0)
  | .setIncr _ v => (v, 0)
  | .setRange _ _ a b => (a, b)
  | _ => (((rag0[q]!.step (ragBits q)).ptr : Nat), 0)

/-- The ops of a bundle in the timed model's order: phase, then position. -/
def byPhase (ins : List Instr) : List Instr :=
  ins.filter (phase · == 0) ++ ins.filter (phase · == 1) ++ ins.filter (phase · == 2)

/-- The value of field `f` of generator `q` after the writes `ws` (in order) on `a`. -/
def lastVal (rag0 : Array Rag) (a : Rag) (ws : List Instr) (f : Fld) (q : Nat) : Int × Int :=
  match ws.getLast? with
  | some i => val rag0 i f q
  | none => get f a

/-! ## Arrays -/

theorem get_set! (a : Array Rag) (p q : Nat) (v : Rag) (hq : q < a.size) :
    (a.set! p v)[q]! = if p = q then v else a[q]! := by
  have hq' : q < (a.setIfInBounds p v).size := by simp [hq]
  simp only [Array.set!]
  rw [getElem!_pos (a.setIfInBounds p v) q hq', getElem!_pos a q hq, Array.getElem_setIfInBounds hq]

theorem size_set! (a : Array Rag) (p : Nat) (v : Rag) : (a.set! p v).size = a.size := by
  simp [Array.set!]

/-! ## A fold whose steps each write some fields -/

/-- The last writer wins: a fold whose step keeps the size and either writes `val` or keeps the
field. -/
theorem fold_field (rag0 : Array Rag) (g : Array Rag → Instr → Array Rag) (f : Fld) (q : Nat)
    (W : Instr → Bool)
    (hsize : ∀ a i, (g a i).size = a.size)
    (hstep : ∀ a i, q < a.size →
      get f (g a i)[q]! = if W i then val rag0 i f q else get f a[q]!) :
    ∀ (l : List Instr) (a : Array Rag), q < a.size →
      get f (l.foldl g a)[q]! = lastVal rag0 a[q]! (l.filter W) f q := by
  intro l
  induction l with
  | nil => intro a _; simp [lastVal]
  | cons i l ih =>
    intro a hq
    rw [List.foldl_cons, ih (g a i) (by rw [hsize]; exact hq), List.filter_cons]
    unfold lastVal
    cases hl : (l.filter W).getLast? with
    | some j =>
      have : l.filter W ≠ [] := by intro h; simp [h] at hl
      by_cases hw : W i = true
      · simp only [hw, if_true, List.getLast?_cons, hl, Option.getD_some]
      · simp only [hw, Bool.false_eq_true, if_false, hl]
    | none =>
      have hnil : l.filter W = [] := List.getLast?_eq_none_iff.mp hl
      rw [hstep a i hq]
      by_cases hw : W i = true
      · simp [hw, hnil]
      · simp [hw, hnil]

theorem lastVal_append (rag0 : Array Rag) (a : Rag) (l1 l2 : List Instr) (f : Fld) (q : Nat) :
    lastVal rag0 a (l1 ++ l2) f q =
      match l2.getLast? with
      | some i => val rag0 i f q
      | none => lastVal rag0 a l1 f q := by
  unfold lastVal
  cases h2 : l2.getLast? with
  | some i => rw [List.getLast?_append, h2]; rfl
  | none => rw [List.getLast?_eq_none_iff.mp h2, List.append_nil]

/-! ## The three stages of `ragUpdate` -/

/-- Stage 0: post-modify every generator an op of the bundle uses (`stepsAt`). -/
def stage0 (rag0 : Array Rag) (ins : List Instr) : Array Rag :=
  (List.range 5).foldl (fun rag port =>
    if stepsAt ins port then rag.set! port (stepPort ins port rag[port]!) else rag) rag0

/-- Stage 1: `clr.VRA`. -/
def stage1 (ins : List Instr) (rag : Array Rag) : Array Rag :=
  if ins.any (fun | .clrVRA => true | _ => false) then Array.replicate 5 {} else rag

/-- Stage 2: one set. -/
def setStep (rag : Array Rag) (i : Instr) : Array Rag :=
  match i with
  | .setPtr port v => rag.set! port { rag[port]! with ptr := v % 2 ^ ragBits port }
  | .setIncr port v => rag.set! port { rag[port]! with incr := v }
  | .setRange 1 port a b => rag.set! port { rag[port]! with start1 := a, wrap1 := b }
  | .setRange _ port a b => rag.set! port { rag[port]! with start2 := a, wrap2 := b }
  | _ => rag

theorem ragUpdate_stages (rag0 : Array Rag) (ins : List Instr) :
    ragUpdate rag0 ins = ins.foldl setStep (stage1 ins (stage0 rag0 ins)) := rfl

/-! ### Stage 0 -/

theorem stage0_go (ins : List Instr) (q : Nat) :
    ∀ (ps : List Nat) (a : Array Rag), ps.Nodup → q < a.size →
      (ps.foldl (fun rag port =>
        if stepsAt ins port then rag.set! port (stepPort ins port rag[port]!) else rag) a).size
        = a.size ∧
      (ps.foldl (fun rag port =>
        if stepsAt ins port then rag.set! port (stepPort ins port rag[port]!) else rag) a)[q]!
        = if q ∈ ps ∧ stepsAt ins q then stepPort ins q a[q]! else a[q]! := by
  intro ps
  induction ps with
  | nil => intro a _ _; simp
  | cons p ps ih =>
    intro a hnd hq
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    have hsz : (if stepsAt ins p then a.set! p (stepPort ins p a[p]!) else a).size = a.size := by
      split <;> simp
    obtain ⟨ih1, ih2⟩ := ih _ hnd.2 (by rw [hsz]; exact hq)
    refine ⟨by rw [ih1, hsz], ?_⟩
    rw [ih2]
    by_cases hqp : q = p
    · subst hqp
      have : q ∉ ps := hnd.1
      by_cases ht : stepsAt ins q = true
      · rw [if_pos ht, get_set! _ _ _ _ hq]; simp [ht, this]
      · simp [ht, this]
    · have hg : (if stepsAt ins p then a.set! p (stepPort ins p a[p]!) else a)[q]! = a[q]! := by
        split
        · rw [get_set! _ _ _ _ hq, if_neg (Ne.symm hqp)]
        · rfl
      rw [hg]
      simp [hqp]

theorem get_step (f : Fld) (r : Rag) (b : Nat) :
    get f (r.step b) = if f = .ptr then (((r.step b).ptr : Int), (0 : Int)) else get f r := by
  cases f <;> simp [get, Rag.step]

theorem stepPort_none (ins : List Instr) (q : Nat) (r : Rag) (hv : vIncr ins = none) :
    stepPort ins q r = r.step (ragBits q) := by
  simp [stepPort, hv]

theorem stage0_field (rag0 : Array Rag) (h5 : rag0.size = 5) (ins : List Instr) (f : Fld)
    (q : Nat) (hq : q < 5) (hv : vIncr ins = none) :
    (stage0 rag0 ins).size = 5 ∧
    get f (stage0 rag0 ins)[q]! =
      if f = .ptr ∧ stepsAt ins q then (((rag0[q]!.step (ragBits q)).ptr : Int), (0 : Int))
      else get f rag0[q]! := by
  obtain ⟨h1, h2⟩ := stage0_go ins q (List.range 5) rag0 List.nodup_range (by omega)
  refine ⟨by rw [stage0, h1, h5], ?_⟩
  rw [stage0, h2]
  have hm : q ∈ List.range 5 := List.mem_range.mpr hq
  by_cases ht : stepsAt ins q = true
  · simp only [hm, ht, and_self, if_true, stepPort_none ins q _ hv, get_step]
    by_cases hf : f = .ptr <;> simp [hf]
  · simp [ht]

/-! ### Phase 0: the ops that post-modify -/

theorem stepsAt_of_not_cancel (ins : List Instr) (q : Nat) (hc : vCancel ins = false) :
    stepsAt ins q = touches ins q := by
  simp [stepsAt, hc]

theorem touches_iff (ins : List Instr) (q : Nat) :
    touches ins q = true ↔ ∃ i ∈ ins, touches [i] q = true := by
  simp [touches]

theorem phase_of_touches (i : Instr) (q : Nat) (h : touches [i] q = true) : phase i = 0 := by
  cases i <;> simp_all [touches, phase]

theorem writes_of_phase0 (i : Instr) (f : Fld) (q : Nat) (h : phase i = 0) :
    Writes i f q = (f == .ptr && touches [i] q) := by
  cases i <;> simp_all [phase, Writes]

theorem val_of_phase0 (rag0 : Array Rag) (i : Instr) (f : Fld) (q : Nat) (h : phase i = 0) :
    val rag0 i f q = (((rag0[q]!.step (ragBits q)).ptr : Int), (0 : Int)) := by
  cases i <;> simp_all [phase, val]

theorem stage0_last (rag0 : Array Rag) (ins : List Instr) (f : Fld) (q : Nat) :
    lastVal rag0 rag0[q]! ((ins.filter (phase · == 0)).filter (Writes · f q)) f q =
      if f = .ptr ∧ touches ins q then (((rag0[q]!.step (ragBits q)).ptr : Int), (0 : Int))
      else get f rag0[q]! := by
  unfold lastVal
  cases h : ((ins.filter (phase · == 0)).filter (Writes · f q)).getLast? with
  | some j =>
    have hj := List.mem_of_getLast? h
    simp only [List.mem_filter, beq_iff_eq] at hj
    obtain ⟨⟨hjin, hj0⟩, hjw⟩ := hj
    rw [writes_of_phase0 j f q hj0] at hjw
    simp only [Bool.and_eq_true, beq_iff_eq] at hjw
    obtain ⟨hf, htj⟩ := hjw
    subst hf
    have ht : touches ins q = true := (touches_iff ins q).mpr ⟨j, hjin, htj⟩
    simp only [ht, and_self, if_true]
    exact val_of_phase0 rag0 j .ptr q hj0
  | none =>
    have hnil := List.getLast?_eq_none_iff.mp h
    have hn : ¬(f = .ptr ∧ touches ins q = true) := by
      rintro ⟨hf, ht⟩
      obtain ⟨i, hin, hti⟩ := (touches_iff ins q).mp ht
      have h0 := phase_of_touches i q hti
      have : i ∈ (ins.filter (phase · == 0)).filter (Writes · f q) := by
        simp only [List.mem_filter, beq_iff_eq]
        exact ⟨⟨hin, h0⟩, by rw [writes_of_phase0 i f q h0, hf, hti]; rfl⟩
      rw [hnil] at this
      exact List.not_mem_nil this
    rw [if_neg hn]

/-! ### Phase 1: `clr.VRA` -/

theorem stage1_field (rag0 rag : Array Rag) (h5 : rag.size = 5) (ins : List Instr) (f : Fld)
    (q : Nat) (hq : q < 5) :
    (stage1 ins rag).size = 5 ∧
    get f (stage1 ins rag)[q]! =
      lastVal rag0 rag[q]! ((ins.filter (phase · == 1)).filter (Writes · f q)) f q := by
  have hmem : ∀ i ∈ (ins.filter (phase · == 1)).filter (Writes · f q), i = .clrVRA := by
    intro i hi
    simp only [List.mem_filter, beq_iff_eq] at hi
    have := hi.1.2
    cases i <;> simp_all [phase]
  unfold stage1 lastVal
  by_cases hc : (ins.any fun | .clrVRA => true | _ => false) = true
  · have hcin : Instr.clrVRA ∈ ins := by
      obtain ⟨i, hi, hci⟩ := List.any_eq_true.mp hc
      cases i <;> simp_all
    have hin : Instr.clrVRA ∈ (ins.filter (phase · == 1)).filter (Writes · f q) := by
      simp [hcin, phase, Writes, hq]
    cases hl : ((ins.filter (phase · == 1)).filter (Writes · f q)).getLast? with
    | none => rw [List.getLast?_eq_none_iff.mp hl] at hin; exact absurd hin List.not_mem_nil
    | some j =>
      rw [hmem j (List.mem_of_getLast? hl)]
      have hq' : q < (Array.replicate 5 ({} : Rag)).size := by simp [hq]
      simp only [hc, if_true, val]
      refine ⟨by simp, ?_⟩
      rw [getElem!_pos (Array.replicate 5 ({} : Rag)) q hq', Array.getElem_replicate]
  · have hnil : (ins.filter (phase · == 1)).filter (Writes · f q) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i hi
      have := hmem i hi
      subst this
      simp only [List.mem_filter] at hi
      apply hc
      exact List.any_eq_true.mpr ⟨_, hi.1.1, rfl⟩
    simp only [hc, Bool.false_eq_true, if_false, hnil, List.getLast?_nil, h5, and_self]

/-! ### Phase 2: the sets -/

theorem size_setStep (a : Array Rag) (i : Instr) : (setStep a i).size = a.size := by
  unfold setStep; split <;> simp

theorem setStep_field (rag0 a : Array Rag) (i : Instr) (f : Fld) (q : Nat) (hq : q < a.size) :
    get f (setStep a i)[q]! =
      if (Writes i f q && phase i == 2) then val rag0 i f q else get f a[q]! := by
  cases i
  case setPtr p v =>
    simp only [setStep, get_set! _ _ _ _ hq]
    by_cases h : p = q <;> cases f <;> simp [h, get, Writes, val, phase]
  case setIncr p v =>
    simp only [setStep, get_set! _ _ _ _ hq]
    by_cases h : p = q <;> cases f <;> simp [h, get, Writes, val, phase]
  case setRange n p x y =>
    rcases n with _ | _ | n <;> simp only [setStep, get_set! _ _ _ _ hq] <;>
      by_cases h : p = q <;> cases f <;> simp [h, get, Writes, val, phase]
  all_goals simp [setStep, phase, Writes]

/-! ## The theorem -/

/-- **Intra-bundle priority.** After `ragUpdate`, each field of each address generator holds the
value of its last writer in the timed model's order (phase, then position: `byPhase`), computed
from the generators before the bundle; a field without a writer keeps its value. Outside
`vCancel` bundles (rV's post-increment lost) and `vIncr` bundles (rV stepped by an increment set
in the bundle); see the header. -/
theorem ragUpdate_field (rag0 : Array Rag) (h5 : rag0.size = 5) (ins : List Instr) (f : Fld)
    (q : Nat) (hq : q < 5) (hc : vCancel ins = false) (hv : vIncr ins = none) :
    get f (ragUpdate rag0 ins)[q]! =
      lastVal rag0 rag0[q]! ((byPhase ins).filter (Writes · f q)) f q := by
  obtain ⟨s0sz, s0f⟩ := stage0_field rag0 h5 ins f q hq hv
  obtain ⟨s1sz, s1f⟩ := stage1_field rag0 (stage0 rag0 ins) s0sz ins f q hq
  rw [ragUpdate_stages,
    fold_field rag0 setStep f q (fun i => Writes i f q && phase i == 2) size_setStep
      (fun a i h => setStep_field rag0 a i f q h) ins _ (by rw [s1sz]; exact hq)]
  unfold byPhase
  rw [List.filter_append, List.filter_append, lastVal_append, lastVal_append, List.filter_filter]
  unfold lastVal
  split
  · rfl
  · rw [s1f]
    unfold lastVal
    split
    · rfl
    · rw [s0f, stepsAt_of_not_cancel ins q hc, ← stage0_last]; rfl

/-! ## The text link (a check) -/

/-- The timed model's resource for field `f` of generator `q`. -/
def resOf (f : Fld) (q : Nat) : Res :=
  match f with
  | .ptr => .ptr q | .incr => .incr q | .rng1 => .rng 1 q | .rng2 => .rng 2 q

/-- `Deps.effRaw` against the machine for one op of the text: if `Machine.decode` reads it as an
op that changes the address generators, `effRaw` must write exactly the fields `Writes` names,
with latency 1, give the op its `phase`, and let every op that post-modifies a generator read
all four fields of it (`Rag.step` reads them). `none`: agrees, or not such an op. -/
def ragCheck (ins : Vspa.SxInsn) : Option String := Id.run do
  let i := decode ins
  let ports := List.range 5
  let tch := ports.filter (touches [i] ·)
  if phase i == 0 && tch.isEmpty then return none
  let txt := ins.mnemonic ++ " " ++ ", ".intercalate ins.operands
  let e := effRaw ins
  if !e.covered then return some s!"`{txt}` is outside the dependence model"
  if e.phase != phase i then return some s!"`{txt}`: phase {e.phase} in the model, {phase i} on the machine"
  for q in ports do
    for f in [Fld.ptr, .incr, .rng1, .rng2] do
      let w := e.writes.find? (·.1 == resOf f q)
      if Writes i f q then
        match w with
        | some (_, 1) => pure ()
        | some (_, L) => return some s!"`{txt}`: {repr (resOf f q)} latency {L}, the machine 1"
        | none => return some s!"`{txt}`: write of {repr (resOf f q)} missing"
      else if w.isSome then return some s!"`{txt}`: the model writes {repr (resOf f q)}, the machine does not"
  for q in tch do
    for r in ragFields q do
      if !(e.reads.any (·.1 == r)) then return some s!"`{txt}`: read of {repr r} missing"
  return none

end Vspa.Pack.RagSound
