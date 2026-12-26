/-
A check that finds how far a routine steps its address registers (docs/MACHINE.md, "Bits of an address").

`AddrCheck.lean` follows registers through a text. Here the same walk lists what the loads and stores leave in their address registers: the value that a step WRITES, also the
last one, behind the end of a buffer. `Span` says how far from the entry value of a pointer that may be. `okSteps` is evaluated for a text and says no if a step has a value the
walk does not know or one below the pointer, and `steps_ok` is the theorem: with room for each span below `2 ^ n`, every step of the run fits (`StepsFit`), so the routine runs the same
on a machine that keeps `n` bits.
-/
import VspaModel.Proofs.OwnStores
import VspaModel.Machine.AddrBits

namespace Vspa.Machine.Walk

/-- A written address, the count of its loop, and whether a round of it is done. -/
abbrev Written := Lin × Option Cnt × Bool

def stepOf (n : Node) : Instr → Option (Option Written)
  | .stV r pm | .ldV r pm | .ldScalar _ r pm | .stW r pm _ =>
    if r.isA && !pm.rests then some ((linPost n.regs (getR n.regs r) pm).map fun l => (l, n.loop.map (fun x => x.2.2), n.late)) else none
  | _ => none

/-- What the steps write. `none`: a value that is not known. -/
def stepsOf (p : MProg) (ns : List Node) : List (Option Written) :=
  (ns.flatMap fun n => ((p.code[n.pc]?).getD []).filterMap (stepOf n)).eraseDups

/-- The steps from the pointer that is in `ptr` at the entry stay within `h + k * m` half-words of it, with `m` the value of the count register. -/
structure Reach where
  ptr : Reg
  h : Nat
  k : Nat
  deriving DecidableEq, Repr

/-- The written address is not below the pointer, and not above the reach. -/
def Reach.fits (a : Reach) : Written → Bool
  | (l, N, late) => l.base == some a.ptr && (posB l.a l.b l.s N late && posB (a.h - l.a) (a.k - l.b) (-l.s) N late)

/-- There is room for the reach below `2 ^ n`. -/
def Reach.Room (a : Reach) (n : Nat) (s : St) (m : Nat) : Prop := (s.reg a.ptr).toNat + (a.h + a.k * m) < 2 ^ n

theorem reach_ok {a : Reach} {l : Lin} {N : Option Cnt} {late : Bool} (h : a.fits (l, N, late) = true) {n : Nat} (hn : n ≤ 32) {s : St} {m d : Nat} (hr : a.Room n s m)
    (hm : 0 < m) (hd : InRound m N late d) : (l.val (slim s) m d).toNat < 2 ^ n := by
  obtain ⟨base, A, B, S⟩ := l
  unfold Reach.fits at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hb, p1, p2⟩ := h
  obtain rfl : base = some a.ptr := eq_of_beq hb
  have q1 := posB_ok p1 hm hd
  have q2 := posB_ok p2 hm hd
  have e2 : (a.h : Int) - A + (a.k - B) * m + -S * d = (a.h + a.k * m) - (A + B * m + S * d) := by
    rw [Int.sub_mul, Int.neg_mul]; omega
  rw [e2] at q2
  generalize hv : A + B * m + S * d = v at q1 q2
  obtain ⟨v, rfl⟩ := Int.eq_ofNat_of_zero_le q1
  have hlen : ((a.h : Int) + a.k * m) = ((a.h + a.k * m : Nat) : Int) := by push_cast; rfl
  rw [hlen] at q2
  unfold Reach.Room at hr
  have hp : 2 ^ n ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hn
  have val : ((⟨some a.ptr, A, B, S⟩ : Lin).val (slim s) m d).toNat = (s.reg a.ptr).toNat + v := by
    unfold Lin.val
    dsimp only
    rw [hv, BitVec.ofInt_natCast, BitVec.toNat_add, BitVec.toNat_ofNat, slim_reg]
    omega
  rw [val]; omega

theorem stepped_slim (c : St) (i : Instr) : stepped (slim c) i = stepped c i := by
  cases i <;> try rfl
  all_goals simp only [stepped, slim_reg, slim_postMod]

/-- The steps of the bundle at a node write addresses of the list. -/
theorem steps_in {E : St} {m d n : Nat} {nd : Node} {c : St} {p : MProg} {ns : List Node} (h : Holds E m nd d (slim c)) (hn : nd ∈ ns)
    (hS : ∀ f ∈ stepsOf p ns, ∃ l N late, f = some (l, N, late) ∧ ∀ d, InRound m N late d → (l.val E m d).toNat < 2 ^ n) : Fit n p c := by
  intro ins hins i hi r v e ha
  have hpc : c.pc = nd.pc := h.pc
  rw [hpc] at hins
  have key : ∀ f, stepOf nd i = some f → f ∈ stepsOf p ns := fun f hf =>
    List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨nd, hn, List.mem_filterMap.mpr ⟨i, by rw [hins]; exact hi, hf⟩⟩)
  have known : ∀ (r : Reg) (pm : PostMod), r.isA = true → stepOf nd i = some ((linPost nd.regs (getR nd.regs r) pm).map fun l => (l, nd.loop.map (fun x => x.2.2), nd.late)) →
      (postMod c (c.reg r) pm).toNat < 2 ^ n := fun r pm _ hf => by
    obtain ⟨l, N, late, e, hall⟩ := hS _ (key _ hf)
    cases hg : linPost nd.regs (getR nd.regs r) pm with
    | none => rw [hg] at e; cases e
    | some l' =>
      rw [hg] at e
      cases e
      have hv := linPost_val h.regs r pm _ hg
      rw [slim_reg, slim_postMod] at hv
      rw [hv]
      refine hall d ⟨?_, h.late⟩
      obtain ⟨_, this⟩ := h.loop.outer
      cases hl : nd.loop with
      | none => rw [hl] at this; exact this.1
      | some x => rw [hl] at this; exact this.1
  cases i
  case stV r' pm =>
    cases hp : pm.rests with
    | true => simp only [stepped, hp, cond_true] at e; cases e
    | false =>
      simp only [stepped, hp, cond_false] at e; cases e
      exact known _ pm ha (by unfold stepOf; dsimp only; rw [if_pos (by rw [ha, hp]; rfl)])
  case ldV r' pm =>
    cases hp : pm.rests with
    | true => simp only [stepped, hp, cond_true] at e; cases e
    | false =>
      simp only [stepped, hp, cond_false] at e; cases e
      exact known _ pm ha (by unfold stepOf; dsimp only; rw [if_pos (by rw [ha, hp]; rfl)])
  case ldScalar _ r' pm =>
    cases hp : pm.rests with
    | true => simp only [stepped, hp, cond_true] at e; cases e
    | false =>
      simp only [stepped, hp, cond_false] at e; cases e
      exact known _ pm ha (by unfold stepOf; dsimp only; rw [if_pos (by rw [ha, hp]; rfl)])
  case stW r' pm _ =>
    cases hp : pm.rests with
    | true => simp only [stepped, hp, cond_true] at e; cases e
    | false =>
      simp only [stepped, hp, cond_false] at e; cases e
      exact known _ pm ha (by unfold stepOf; dsimp only; rw [if_pos (by rw [ha, hp]; rfl)])
  all_goals cases e

/-- **What is evaluated for a text**: every way through it is followed, and every step lies in one of the reaches. -/
def okSteps (code : Array (List Instr)) (le : List (Nat × Nat)) (q : Plan) (pc : Nat) (as : List Reach) : Bool :=
  let ns := Vspa.Proofs.nodesOf code le q pc
  ns.contains (start q pc) && (closed (Vspa.Proofs.bareProg code le) q ns &&
    (stepsOf (Vspa.Proofs.bareProg code le) ns).all fun f => match f with | some f => as.any (·.fits f) | none => false)

open Vspa.Proofs in
/-- **The steps of a text that passes fit `n` bits**, at every bundle of the run, if there is room for its reaches. -/
theorem steps_ok {p : MProg} {code : Array (List Instr)} {le : List (Nat × Nat)} {q : Plan} {pc n : Nat} {s : St} {as : List Reach}
    (h : Entered p code le pc s) (hk : okSteps code le q pc as = true) (hn : n ≤ 32) (h0 : 0 < q.m s) (hr : ∀ a ∈ as, a.Room n s (q.m s)) : StepsFit n p s := by
  unfold okSteps at hk
  rw [Bool.and_eq_true, Bool.and_eq_true] at hk
  obtain ⟨h2, h3, h4⟩ := hk
  have e1 : closed p q (nodesOf code le q pc) = true := by rw [(walk_bare p q _).1, h.code, h.loopEnd]; exact h3
  have e2 : stepsOf p (nodesOf code le q pc) = stepsOf (bareProg code le) (nodesOf code le q pc) := by unfold stepsOf; rw [h.code]; rfl
  obtain ⟨I, i0, hI⟩ := nodes_of_walk p q (nodesOf code le q pc) s h.a_size h.g_size h.halted h.jump h.loops h.sload (by rw [h.pc]; exact h2) e1 h0
  refine .of I i0 fun X hX => ⟨?_, (hI X hX).2⟩
  obtain ⟨nd, hnd, d, hh⟩ := (hI X hX).1
  refine steps_in hh hnd ?_
  rw [e2]
  intro f hm
  have := List.all_eq_true.mp h4 f hm
  cases f with
  | none => cases this
  | some f =>
    obtain ⟨a, ha, hfit⟩ := List.any_eq_true.mp this
    obtain ⟨l, N, late⟩ := f
    exact ⟨l, N, late, rfl, fun d hd => reach_ok hfit hn (hr a ha) h0 hd⟩

end Vspa.Machine.Walk
