/-
A line kernel with a second count (docs/PROOFS.md, "Line kernels"): `void f(out, in0, in1, …, n, t)`, for every `t` from `lo` to `hi`, a filter with `t` taps for instance. The rounds `n` are in
`g0`, `t` is in `g1`, and the first bundle is `add g1, back`, so that `g1` can be the count of the inner loops.

The check of the lines wants inner loops with a number. So it runs once for each `t`, on the text with `t` in place of `g1` in the first bundle (`withCount`): that gives a `LineKernel` for each `t`,
and these texts and the real one run alike when `g1` is `t` at the call (Proofs/FirstOp.lean). The text that a program calls is the one with the register.
-/
import VspaModel.Backend.LineKernel
import VspaModel.Proofs.FirstOp

namespace Vspa.Backend
open Vspa.Proofs Mir
open Vspa.Machine (MProg Reg withCount takes)
open Vspa.Machine.Lines (Shape Buf Env)

/-- What an author gives. -/
structure CountKernel where
  source : String
  prog : MProg
  entry : String
  pc : Nat
  /-- The counts that the kernel takes. -/
  lo : Nat
  hi : Nat
  /-- The number in the first bundle. -/
  back : Int
  /-- The shape for every count, except for what a line is (`want`). So the number of lines that are read and written depends on the rounds only. -/
  frame : Shape
  /-- Word `j` of line `i` of the output, for the count `t`. -/
  el : Nat → Env → Nat → Nat → Word
  label : prog.labels.lookup entry = some pc
  first : prog.code[pc]? = some (takes ⟨false, 1⟩ back (.reg ⟨false, 1⟩))
  modes : Vspa.Machine.Modes.keeps prog.code = true
  range : lo ≤ hi ∧ hi < 2 ^ 32
  /-- The kernel for one count, with the runs of the checks. -/
  line : ∀ t, lo ≤ t → t ≤ hi → LineKernel
  text : ∀ t h h', (line t h h').prog = withCount prog pc ⟨false, 1⟩ back t
  place : ∀ t h h', (line t h h').entry = entry ∧ (line t h h').pc = pc
  shapes : ∀ t h h', ∃ w, (line t h h').shape = { frame with want := w }
  means : ∀ t h h', (line t h h').el = el t

namespace CountKernel
variable (k : CountKernel)

/-- The inputs. -/
def nb : Nat := k.frame.bufs.length

/-- The number of rounds, and the count: the last two arguments. -/
def rounds (args : List Word) : Nat := argN args (k.nb + 1)
def taps (args : List Word) : Nat := argN args (k.nb + 2)

theorem small : k.nb ≤ 5 ∧ (∀ r ∈ k.frame.clob, if r.isA then r.n < 12 else r.n < 8) := by
  have h := (k.line k.lo (Nat.le_refl _) k.range.1).small'
  obtain ⟨w, e⟩ := k.shapes k.lo (Nat.le_refl _) k.range.1
  unfold LineKernel.nb at h
  rw [e] at h
  exact ⟨h.1, h.2.1⟩

/-! ## The contract in the registers -/

/-- `LineKernel.Pre`, from the frame. -/
structure Pre (a : Nat → Word) (n : Nat) : Prop where
  pos : 0 < n
  le : n ≤ 65536
  out : (a 0).toNat % 64 = 0 ∧ (a 0).toNat + 64 * k.frame.lines n ≤ 2 ^ 32
  bufs : ∀ b bf, k.frame.bufs[b]? = some bf → (a (b + 1)).toNat % 64 = 0 ∧ (a (b + 1)).toNat + 64 * bf.lines k.frame n ≤ 2 ^ 32 ∧
    ((bf.over = true ∧ bf.fixed = false ∧ a (b + 1) = a 0) ∨ (a (b + 1)).toNat + 64 * bf.lines k.frame n ≤ (a 0).toNat ∨
      (a 0).toNat + 64 * k.frame.lines n ≤ (a (b + 1)).toNat)

theorem pre_iff (t : Nat) (h : k.lo ≤ t) (h' : t ≤ k.hi) (a : Nat → Word) (n : Nat) : k.Pre a n ↔ (k.line t h h').Pre a n := by
  obtain ⟨w, e⟩ := k.shapes t h h'
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, by rw [e]; exact h3, by rw [e]; exact h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rw [e] at h3 h4
    exact ⟨h1, h2, h3, h4⟩

def spec : KernelSpec where
  code := k.prog.code
  labels := k.prog.labels
  loopEnd := k.prog.loopEnd
  entry := k.entry
  nA := k.nb + 1
  nG := 2
  clobA := (k.frame.clob.filter (·.isA)).map (·.n)
  clobG := (k.frame.clob.filter (!·.isA)).map (·.n)
  pre v := k.Pre v.a (v.g 0).toNat ∧ k.lo ≤ (v.g 1).toNat ∧ (v.g 1).toNat ≤ k.hi
  post v w :=
    (∀ g, g < 32 * k.frame.lines (v.g 0).toNat →
      w.mem ((v.a 0).toNat / 2 + g) = k.el (v.g 1).toNat (LineKernel.lineEnv v.a v.mem) (k.frame.at (v.g 0).toNat (g / 32)) (g % 32)) ∧
    ∀ x, (x < (v.a 0).toNat / 2 ∨ (v.a 0).toNat / 2 + 32 * k.frame.lines (v.g 0).toNat ≤ x) → w.mem x = v.mem x
  args_ok := ⟨Nat.succ_le_succ k.small.1, by decide⟩
  clob_ok := by
    have h := k.small.2
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_map, List.mem_filter]
    constructor
    · rintro _ ⟨r, ⟨hr, e⟩, rfl⟩; have := h r hr; rwa [if_pos e] at this
    · rintro _ ⟨r, ⟨hr, e⟩, rfl⟩; have := h r hr; rwa [if_neg (by simpa using e)] at this
  pre_args := fun v w ha hg _ _ h => by
    have e0 := ha 0 (Nat.succ_pos _)
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
    rw [hg 1 (by decide)] at h5
    rw [hg 0 (by decide)] at h1 h2 h3 h4
    rw [e0] at h3
    refine ⟨⟨h1, h2, h3, fun b bf hb => ?_⟩, h5⟩
    have := h4 b bf hb
    rw [e0, ha (b + 1) (Nat.succ_lt_succ (List.getElem?_eq_some_iff.mp hb).1)] at this
    exact this
  idle := true
  rest := true

theorem holds : k.spec.Holds := by
  intro p hp s hs hau hpre
  obtain ⟨h1, h2, h3⟩ := hpre
  have h2 : k.lo ≤ (s.g[1]!).toNat := h2
  have h3 : (s.g[1]!).toNat ≤ k.hi := h3
  obtain ⟨w, e⟩ := k.shapes _ h2 h3
  have hc : p.code = k.prog.code := congrArg (·.1) hp
  have hl : p.labels = k.prog.labels := congrArg (·.2.1) hp
  have hE : p.loopEnd = k.prog.loopEnd := congrArg (·.2.2) hp
  obtain ⟨t, t1, t2, t3, t4, t5, t6⟩ := (k.line _ h2 h3).holds (withCount p k.pc ⟨false, 1⟩ k.back (s.g[1]!).toNat)
    (by
      show _ = ((k.line _ h2 h3).prog.code, (k.line _ h2 h3).prog.labels, (k.line _ h2 h3).prog.loopEnd)
      rw [k.text]; unfold withCount; dsimp only; rw [hc, hl, hE])
    s hs hau ((k.pre_iff _ h2 h3 _ _).mp h1)
  have hr := Vspa.Machine.run_same (p := p) (r := ⟨false, 1⟩) (c := k.back) (v := (s.g[1]!).toNat) (by rw [hc]; exact k.first) hs.loops hs.jump hs.sload
    (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]; rfl)) k.entry (by rw [hl]; exact k.label)
  have t1 : Vspa.Machine.run (withCount p k.pc ⟨false, 1⟩ k.back (s.g[1]!).toNat) (k.line _ h2 h3).entry s = .ok t := t1
  rw [(k.place _ h2 h3).1] at t1
  refine ⟨t, hr.symm.trans t1, ?_, ?_, ?_, t5, t6⟩
  · unfold LineKernel.spec at t2
    dsimp only at t2
    rw [e, k.means _ h2 h3] at t2
    exact t2
  · unfold LineKernel.spec at t3
    dsimp only at t3
    rw [e] at t3; exact t3
  · unfold LineKernel.spec at t4
    dsimp only at t4
    rw [e] at t4; exact t4

/-! ## The meaning for the caller -/

/-- What input `b` asks for, as in `LineKernel.bufConds`. -/
def bufConds (b : Nat) : List CallCond := match k.frame.bufs[b]? with
  | none => []
  | some bf =>
    let same := bf.over && !bf.fixed
    let r := if bf.fixed then 0 else 128 * k.frame.unit
    [{ name := s!"line{b + 1}", says := s!"input {b} starts at a line", form := .argMul (b + 1) 128 },
     { name := s!"apart{b + 1}", says := s!"input {b}, with the {bf.ahead} lines that are read ahead, and the output have no byte in common{if same then ", or start at one address" else ""}",
       form := .apartBy same (k.nb + 1) (b + 1) (128 * bf.ahead) r 0 (128 * k.frame.rest) (128 * k.frame.outU) }]

/-- The conditions for the rounds and the buffers. -/
def lineConds : List CallCond :=
  { name := "count", says := "there is a round, and not more than 65536", form := .argIn (k.nb + 1) 1 65536 } ::
  { name := "line0", says := "the output starts at a line", form := .argMul 0 128 } :: (List.range k.nb).flatMap k.bufConds

def conds : List CallCond := k.lineConds ++ [{ name := "taps", says := s!"the second count is from {k.lo} to {k.hi}", form := .argIn (k.nb + 2) k.lo k.hi }]

def g : Mir.Foreign where
  sym := kernelSym k.spec
  kinds := List.replicate (k.nb + 1) .ptr ++ [.int, .int]
  pre args m := ∀ c ∈ k.conds, c.form.holds args m
  reads args h := ∃ b bf, k.frame.bufs[b]? = some bf ∧ argN args (b + 1) / 2 ≤ h ∧ h < argN args (b + 1) / 2 + 64 * bf.lines k.frame (k.rounds args)
  result := false
  sem args m := (0#32, (List.range (32 * k.frame.lines (k.rounds args))).flatMap fun g =>
    wordWrites (argN args 0 / 2 + 2 * g) (k.el (k.taps args) (LineKernel.callEnv args m) (k.frame.at (k.rounds args) (g / 32)) (g % 32)))

section
variable {k} {t : Nat} (h : k.lo ≤ t) (h' : t ≤ k.hi)

theorem nb_eq : (k.line t h h').nb = k.nb := by obtain ⟨w, e⟩ := k.shapes t h h'; unfold LineKernel.nb nb; rw [e]

theorem pre_eq (args : List Word) (m : Nat → Half) : k.g.pre args m ↔ (k.line t h h').g.pre args m ∧ k.lo ≤ k.taps args ∧ k.taps args ≤ k.hi := by
  obtain ⟨w, e⟩ := k.shapes t h h'
  have ec : (k.line t h h').conds = k.lineConds := by
    unfold LineKernel.conds LineKernel.bufConds LineKernel.nb; rw [e]; rfl
  show (∀ c ∈ k.conds, _) ↔ (∀ c ∈ (k.line t h h').conds, _) ∧ _
  rw [ec]
  unfold conds
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · exact fun H => ⟨fun c hc => H c (.inl hc), H _ (.inr rfl)⟩
  · rintro ⟨H, H'⟩ c (hc | rfl)
    · exact H c hc
    · exact H'

theorem sem_eq (args : List Word) (m : Nat → Half) (ht : k.taps args = t) : k.g.sem args m = (k.line t h h').g.sem args m := by
  obtain ⟨w, e⟩ := k.shapes t h h'
  unfold LineKernel.g LineKernel.rounds LineKernel.nb
  dsimp only
  rw [e, k.means t h h', ← ht]
  rfl

theorem reads_eq (args : List Word) (x : Nat) : k.g.reads args x ↔ (k.line t h h').g.reads args x := by
  obtain ⟨w, e⟩ := k.shapes t h h'
  unfold LineKernel.g LineKernel.rounds LineKernel.nb
  dsimp only
  rw [e]
  rfl

end

end CountKernel

/-! ## One argument more than the kernel looks at -/

namespace LineKernel
variable (k : LineKernel) {vals : List Word}

theorem argN_take (n i : Nat) (h : i < n) : argN (vals.take n) i = argN vals i := by
  unfold argN; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

theorem sem_take (m : Nat → Half) : k.g.sem (vals.take (k.nb + 2)) m = k.g.sem vals m := by
  have er : k.rounds (vals.take (k.nb + 2)) = k.rounds vals := argN_take _ _ (by omega)
  show ((0#32 : Word), _) = (0#32, _)
  rw [er, argN_take _ _ (by omega)]
  refine congrArg _ (flatMap_same fun g hg => congrArg _ (k.sees (k.rounds vals) _ _ (fun b bf i w hb _ _ => ?_) _ _ ?_ (Nat.mod_lt _ (by decide))))
  · have hlt : b < k.nb := (List.getElem?_eq_some_iff.mp hb).1
    unfold callEnv; rw [argN_take _ _ (by omega)]
  · rw [List.mem_range] at hg; omega

theorem reads_take (x : Nat) : k.g.reads (vals.take (k.nb + 2)) x → k.g.reads vals x := by
  rintro ⟨b, bf, hb, h1, h2⟩
  have hlt : b < k.nb := (List.getElem?_eq_some_iff.mp hb).1
  have er : k.rounds (vals.take (k.nb + 2)) = k.rounds vals := argN_take _ _ (by omega)
  rw [argN_take _ _ (by omega)] at h1 h2
  rw [er] at h2
  exact ⟨b, bf, hb, h1, h2⟩

theorem pre_take (m : Nat → Half) (h : k.g.pre vals m) : k.g.pre (vals.take (k.nb + 2)) m := by
  intro c hc
  have h := h c hc
  revert hc h
  unfold conds bufConds
  simp only [List.mem_cons, List.mem_flatMap]
  rintro (rfl | rfl | ⟨b, hb, hc⟩) h
  · show _ ≤ argN _ _ ∧ argN _ _ ≤ _; rw [argN_take _ _ (by omega)]; exact h
  · show argN _ _ % _ = _; rw [argN_take _ _ (by omega)]; exact h
  · have hb := List.mem_range.mp hb
    split at hc
    · cases hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · show argN _ _ % _ = _; rw [argN_take _ _ (by omega)]; exact h
      · dsimp only [CallForm.holds] at h ⊢
        rw [argN_take _ _ (by omega), argN_take _ _ (by omega), argN_take _ _ (by omega)]; exact h

theorem ptrVals2 : ∀ (n : Nat) (vals : List Word), vals.length = n + 2 →
    kindVals .ptr (List.replicate n .ptr ++ [.int, .int]) vals = vals.take n ∧ kindVals .int (List.replicate n .ptr ++ [.int, .int]) vals = [vals.getD n 0#32, vals.getD (n + 1) 0#32]
  | 0, [v, w], _ => ⟨rfl, rfl⟩
  | n + 1, v :: vs, h => by
    obtain ⟨h1, h2⟩ := ptrVals2 n vs (Nat.succ.inj h)
    refine ⟨?_, h2⟩
    show v :: kindVals .ptr (List.replicate n .ptr ++ [.int, .int]) vs = _
    rw [h1]; rfl

theorem ptr_same : ∀ (n : Nat) (vals : List Word), kindVals .ptr (List.replicate n .ptr ++ [.int, .int]) vals = kindVals .ptr (List.replicate n .ptr ++ [.int]) vals
  | 0, [] | 0, [_] | 0, _ :: _ :: _ => rfl
  | _ + 1, [] => rfl
  | n + 1, v :: vs => congrArg (v :: ·) (ptr_same n vs)

end LineKernel

namespace CountKernel
variable (k : CountKernel)

/-- A call of the kernel is one of the kernel for its count, with an argument more. -/
theorem argued {vals : List Word} {u : St} (h : Argued k.g vals u) : ∃ (h1 : k.lo ≤ k.taps vals) (h2 : k.taps vals ≤ k.hi),
    Argued (k.line _ h1 h2).g (vals.take (k.nb + 2)) u ∧ u.g 1 = BitVec.ofNat 32 (k.taps vals) := by
  have hr : k.lo ≤ k.taps vals ∧ k.taps vals ≤ k.hi := h.pre _ (List.mem_append_right _ (List.mem_singleton_self _))
  have en := nb_eq (k := k) hr.1 hr.2
  have hl : vals.length = k.nb + 1 + 2 := by rw [h.len]; simp [g]
  obtain ⟨e1, e2⟩ := LineKernel.ptrVals2 (k.nb + 1) vals hl
  obtain ⟨e3, e4⟩ := LineKernel.ptrVals (k.nb + 1) (vals.take (k.nb + 2)) (by rw [List.length_take]; omega)
  have hR : ArgRegs (kindVals .ptr (List.replicate (k.nb + 1) .ptr ++ [.int, .int]) vals) (kindVals .int (List.replicate (k.nb + 1) .ptr ++ [.int, .int]) vals) u := h.regs
  rw [e1, e2] at hR
  refine ⟨hr.1, hr.2, ⟨?_, ?_, ?_⟩, ?_⟩
  · show _ = (List.replicate ((k.line _ hr.1 hr.2).nb + 1) CArg.ptr ++ [CArg.int]).length
    rw [en, List.length_take]; simp; omega
  · show ArgRegs (kindVals .ptr (List.replicate ((k.line _ hr.1 hr.2).nb + 1) .ptr ++ [.int]) _) (kindVals .int (List.replicate ((k.line _ hr.1 hr.2).nb + 1) .ptr ++ [.int]) _) u
    rw [en, e3, e4, List.take_take, Nat.min_eq_left (by omega)]
    refine ⟨hR.1, fun i hi => ?_⟩
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    refine (hR.2 0 (Nat.zero_lt_succ _)).trans ?_
    show vals.getD _ _ = (vals.take _).getD _ _
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
  · rw [← en]; exact LineKernel.pre_take _ _ ((pre_eq hr.1 hr.2 vals u.mem).mp h.pre).1
  · refine (hR.2 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).trans (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (vals.getD (k.nb + 2) 0#32).isLt).symm

/-- The texts of the two at the entry. -/
theorem entered {p : MProg} {s : KSt} {u : St} {t : Nat} (h1 : k.lo ≤ t) (h2 : t ≤ k.hi) (hE : Entered p k.prog.code k.prog.loopEnd k.pc s) (hs : SeenAs s u) (hg : u.g 1 = BitVec.ofNat 32 t) :
    Entered (withCount p k.pc ⟨false, 1⟩ k.back t) (k.line t h1 h2).spec.code (k.line t h1 h2).spec.loopEnd k.pc s ∧
      p.code[k.pc]? = some (takes ⟨false, 1⟩ k.back (.reg ⟨false, 1⟩)) ∧ Vspa.Machine.AtEntry k.pc s ∧ s.reg ⟨false, 1⟩ = BitVec.ofNat 32 t := by
  refine ⟨⟨?_, ?_, hE.a_size, hE.g_size, hE.halted, hE.jump, hE.loops, hE.sload, hE.pc⟩, by rw [hE.code]; exact k.first, ⟨hE.pc, hE.loops, hE.jump, hE.sload⟩, (hs.g 1).trans hg⟩
  · show _ = (k.line t h1 h2).prog.code; rw [k.text]; unfold withCount; dsimp only; rw [hE.code]
  · show _ = (k.line t h1 h2).prog.loopEnd; rw [k.text]; exact hE.loopEnd

theorem looked {t : Nat} (h1 : k.lo ≤ t) (h2 : t ≤ k.hi) : (k.line t h1 h2).spec.labels.lookup (k.line t h1 h2).spec.entry = some k.pc := by
  show (k.line t h1 h2).prog.labels.lookup (k.line t h1 h2).entry = _
  rw [(k.line t h1 h2).label, (k.place t h1 h2).2]

theorem sem_line {vals : List Word} (h1 : k.lo ≤ k.taps vals) (h2 : k.taps vals ≤ k.hi) (m : Nat → Half) :
    (k.line _ h1 h2).g.sem (vals.take (k.nb + 2)) m = k.g.sem vals m := by
  rw [sem_eq h1 h2 vals m rfl, ← nb_eq h1 h2]; exact LineKernel.sem_take _ m

/-- **The kernel, as a program's theorem takes it.** -/
def full : FullKernel where
  g := k.g
  spec := k.spec
  source := k.source
  sym := rfl
  holds := k.holds
  rest := rest_of_spec k.holds rfl
  reads := ⟨fun args m m' h hp => by
      have hr : k.lo ≤ k.taps args ∧ k.taps args ≤ k.hi := hp _ (List.mem_append_right _ (List.mem_singleton_self _))
      have H := (pre_eq hr.1 hr.2 args m).mp hp
      exact (pre_eq hr.1 hr.2 args m').mpr ⟨(k.line _ hr.1 hr.2).full.reads.pre args m m' (fun x hx => h x ((reads_eq hr.1 hr.2 args x).mpr hx)) H.1, hr⟩,
    fun args m m' hp h => by
      have hr : k.lo ≤ k.taps args ∧ k.taps args ≤ k.hi := hp _ (List.mem_append_right _ (List.mem_singleton_self _))
      rw [sem_eq hr.1 hr.2 args m rfl, sem_eq hr.1 hr.2 args m' rfl]
      exact (k.line _ hr.1 hr.2).full.reads.sem args m m' ((pre_eq hr.1 hr.2 args m).mp hp).1 fun x hx => h x ((reads_eq hr.1 hr.2 args x).mpr hx)⟩
  even := fun vals m hp p h => by
    have hr : k.lo ≤ k.taps vals ∧ k.taps vals ≤ k.hi := hp _ (List.mem_append_right _ (List.mem_singleton_self _))
    refine (k.line _ hr.1 hr.2).full.even vals m ((pre_eq hr.1 hr.2 vals m).mp hp).1 p ?_
    show p ∈ kindVals .ptr (List.replicate ((k.line _ hr.1 hr.2).nb + 1) .ptr ++ [.int]) vals
    rw [nb_eq, ← LineKernel.ptr_same]; exact h
  few := by
    have := k.small.1
    simp only [g, List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
  fits := fun vals u unk h => by
    obtain ⟨h1, h2, h3, h4⟩ := k.argued h
    have e : (({ u.kview with memU := unk } : View).g 1).toNat = k.taps vals := by
      show (u.g 1).toNat = _
      rw [h4, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h2 k.range.2)
    exact ⟨(k.pre_iff _ h1 h2 _ _).mpr ((k.line _ h1 h2).full_pre h3), by rw [e]; exact h1, by rw [e]; exact h2⟩
  does := fun vals u unk w h hw => by
    obtain ⟨h1, h2, h3, h4⟩ := k.argued h
    have e : (({ u.kview with memU := unk } : View).g 1).toNat = k.taps vals := by
      show (u.g 1).toNat = _
      rw [h4, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h2 k.range.2)
    obtain ⟨sh, es⟩ := k.shapes _ h1 h2
    have H := (k.line _ h1 h2).full.does _ u unk w h3 (by
      show (k.line _ h1 h2).spec.post _ _
      unfold LineKernel.spec
      dsimp only
      rw [es, k.means _ h1 h2]
      have hw : k.spec.post { u.kview with memU := unk } w := hw
      unfold spec at hw
      dsimp only at hw
      rw [show (u.kview.g 1).toNat = k.taps vals from e] at hw
      exact hw)
    refine ⟨fun i => ?_, fun h => nomatch h⟩
    have H := H.1 i
    rw [show (k.line _ h1 h2).full.g = (k.line _ h1 h2).g from rfl, k.sem_line h1 h2] at H
    exact H
  modes := .inl k.modes
  conds := k.conds
  covers := fun _ _ h => h
  stores := fun p s e vals u he hE hs h => by
    obtain rfl : k.pc = e := Option.some.inj (k.label.symm.trans he)
    obtain ⟨h1, h2, h3, h4⟩ := k.argued h
    obtain ⟨e1, e2, e3, e4⟩ := k.entered h1 h2 hE hs h4
    have H := (k.line _ h1 h2).full.stores _ s k.pc _ u (k.looked h1 h2) e1 hs h3
    rw [show (k.line _ h1 h2).full.g = (k.line _ h1 h2).g from rfl, k.sem_line h1 h2] at H
    exact Vspa.Machine.stores_same e2 e3 e4 H
  steps := fun p s e vals u he hE hs h hI => by
    obtain rfl : k.pc = e := Option.some.inj (k.label.symm.trans he)
    obtain ⟨h1, h2, h3, h4⟩ := k.argued h
    obtain ⟨e1, e2, e3, e4⟩ := k.entered h1 h2 hE hs h4
    refine Vspa.Machine.fit_same e2 e3 e4 ((k.line _ h1 h2).full.steps _ s k.pc _ u (k.looked h1 h2) e1 hs h3 ⟨fun x hx => ?_, fun w hw => ?_⟩)
    · exact hI.reads x ((reads_eq h1 h2 vals x).mpr (LineKernel.reads_take _ x (by rw [nb_eq h1 h2]; exact hx)))
    · rw [show (k.line _ h1 h2).full.g = (k.line _ h1 h2).g from rfl, k.sem_line h1 h2] at hw
      exact hI.writes w hw

end CountKernel
end Vspa.Backend
