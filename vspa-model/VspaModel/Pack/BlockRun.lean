/-
Packed programs run like the original, block by block (docs/PACK.md, gaps P2, P3 and P4 of the
list "From the unpacked theorem to the packed image").

- **The packed program** (`PProg`) is a partial map from the *original* op indices to bundles: each
  block starts at its original index `a`, its bundles sit at `a`, `a + 1`, …, and `next` says where
  control goes after a bundle that does not jump (`+ 1` inside a block; the original index after the
  block at its end). So labels, jump targets and return addresses are the original indices, in both
  programs, and whole states can be compared, frames with stored return addresses included.
  `ofArr` is the original program in this form, one op per bundle.
- **A block** (`Seg`) is straight-line code (`B`), either falling through or ending in a jump or
  kernel call `c` with its two delay ops. Writes may be in flight at the jump and land in its
  delay slots. The conditions are decidable per block: the positions keep the view, all writes land
  by the end, in the packed block and in the original (which is why the original is quiet at every
  block start: gap P2), and `c` reads what it read.
- `packed_steps`: a run of the original (`Steps`) from a block start to a block start, or to where
  the program ends, is a run of the packed program (`StepsP`) between **the same states**. A register
  jump cannot reach the middle of a block, because `Backend.run` checks its target (`badJump`).
  `packed_steps_at` is the same with an effect list for each program: `Pack/PackedMachine.lean` uses
  it to put the kernels' own runs in place of the effects.

**The named seam (P3): code addresses are indices.** The model's code address is an op index of the
original. The real image has other addresses: the packed one's, in the ISS's unit. They are data
only in `g7` and in the word of a frame that holds the return address (`mvLabel`, `stSp`, `ldSp`,
`jmpR`). Those frame words lie outside the guarded region `Gd` (`Layout.stack`), and no op but
`jmpR` uses the value, so no result depends on them. This is argued here, not proved.
-/
import VspaModel.Pack.BlockEnd
import VspaModel.Pack.PackedRun
import VspaModel.Backend.Steps

variable [Vspa.Backend.Outs]

namespace Vspa.Pack.BlockRun
open Vspa.Backend Vspa.Pack.Timed Vspa.Pack.ScalarSound Vspa.Pack.ScalarSim Vspa.Pack.BlockEnd

/-! ## The machine -/

/-- A program in bundles; `next` is the index after a bundle that does not jump. -/
structure PProg where
  bundle : Nat → Option (List Op)
  next : Nat → Nat

/-- Where control goes after the bundle at `s.pc` (`advance`, with `next`). -/
def advanceP (nx : Nat → Nat) (s : Backend.St) : Backend.St :=
  match s.jump with
  | some (1, tgt) => { s with pc := tgt, jump := none }
  | some (k + 1, tgt) => { s with pc := nx s.pc, jump := some (k, tgt) }
  | _ => { s with pc := nx s.pc, jump := none }

/-- One bundle (one round of `PackedRun.runBun`). -/
def oneP (pb : PProg) (s : Backend.St) : Backend.St :=
  if s.trap then s else
  match pb.bundle s.pc with
  | none => s
  | some b =>
    let t := stepB { s with jump := none } b
    advanceP pb.next (match s.jump with
      | some j => { t with jump := some j }
      | none => t)

/-- The original program: one op per bundle. -/
def ofArr (prog : Array Op) : PProg := ⟨fun i => prog[i]?.map ([·]), (· + 1)⟩

def iter (pb : PProg) : Nat → Backend.St → Backend.St
  | 0, s => s
  | n + 1, s => iter pb n (oneP pb s)

omit [Vspa.Backend.Outs] in
theorem iter_add (pb : PProg) : ∀ m n s, iter pb (m + n) s = iter pb n (iter pb m s)
  | 0, n, s => by simp [iter]
  | m + 1, n, s => by rw [show m + 1 + n = (m + n) + 1 by omega]; exact iter_add pb m n _

omit [Vspa.Backend.Outs] in
theorem iter_succ (pb : PProg) (n : Nat) (s : Backend.St) :
    iter pb (n + 1) s = oneP pb (iter pb n s) := iter_add pb n 1 s

omit [Vspa.Backend.Outs] in
theorem iter_fix {pb : PProg} {s : Backend.St} (h : oneP pb s = s) : ∀ n, iter pb n s = s
  | 0 => rfl
  | n + 1 => by rw [iter, h]; exact iter_fix h n

omit [Vspa.Backend.Outs] in
/-- `Backend.run0` is `iter` on `ofArr`. -/
theorem run0_eq_iter (prog : Array Op) : ∀ n s, Backend.run0 prog n s = iter (ofArr prog) n s
  | 0, _ => rfl
  | n + 1, s => by
    rw [iter]
    by_cases ht : s.trap = true
    · have h1 : oneP (ofArr prog) s = s := by simp [oneP, ht]
      rw [h1, iter_fix h1]; simp [Backend.run0, ht]
    · cases ho : prog[s.pc]? with
      | none =>
        have h1 : oneP (ofArr prog) s = s := by simp [oneP, ht, ofArr, ho]
        rw [h1, iter_fix h1]; simp [Backend.run0, ht, ho]
      | some op =>
        rw [← run0_eq_iter prog n]
        simp only [Backend.run0, ht, ho, oneP, ofArr, Option.map_some]
        rfl

omit [Vspa.Backend.Outs] in
/-- `PackedRun.runBun` is `iter`, for a program whose blocks follow each other. -/
theorem runBun_eq_iter (prog : Array (List Op)) : ∀ n s,
    PackedRun.runBun prog n s = iter ⟨fun i => prog[i]?, (· + 1)⟩ n s
  | 0, _ => rfl
  | n + 1, s => by
    rw [iter]
    by_cases ht : s.trap = true
    · have h1 : oneP ⟨fun i => prog[i]?, (· + 1)⟩ s = s := by simp [oneP, ht]
      rw [h1, iter_fix h1]; simp [PackedRun.runBun, ht]
    · cases ho : prog[s.pc]? with
      | none =>
        have h1 : oneP ⟨fun i => prog[i]?, (· + 1)⟩ s = s := by simp [oneP, ht, ho]
        rw [h1, iter_fix h1]; simp [PackedRun.runBun, ht, ho]
      | some b =>
        rw [← runBun_eq_iter prog n]
        simp only [PackedRun.runBun, ht, ho, oneP]
        rfl

/-- The state after a kernel call at `s` (`hopState`, `runKB`): the call bundle and its two delay
bundles, then the kernel's effect, then control after them. -/
def hopP (nx : Nat → Nat) (eff : Backend.St → Backend.St) (s : Backend.St) : Backend.St :=
  { eff (runOps [.nop, .nop] (age s)) with pc := nx (nx (nx s.pc)) }

/-- Runs of a packed program over calls of known kernels (`Backend.Steps`, `runKB`). A call needs a free entry of the
hardware return stack, which has 16 (`hd`), as `jsr L` does in `Backend.exec`. -/
inductive StepsP (pb : PProg) (ks : List (String × (Backend.St → Backend.St))) :
    Backend.St → Backend.St → Prop
  | refl (s : Backend.St) : StepsP pb ks s s
  | step {s t : Backend.St} (rest : StepsP pb ks (oneP pb s) t) : StepsP pb ks s t
  | call {s t : Backend.St} {b : List Op} {name : String} {eff : Backend.St → Backend.St}
      (htr : s.trap = false) (hj : s.jump = none) (hb : pb.bundle s.pc = some b)
      (hc : b.filter notNop = [.jsrExt name]) (hd : s.rs.length < 16) (hk : ks.lookup name = some eff)
      (rest : StepsP pb ks (hopP pb.next eff s) t) : StepsP pb ks s t

omit [Vspa.Backend.Outs] in
theorem StepsP.iter {pb : PProg} {ks : List (String × (Backend.St → Backend.St))} {t : Backend.St} :
    ∀ n {s : Backend.St}, StepsP pb ks (iter pb n s) t → StepsP pb ks s t
  | 0, _, h => h
  | n + 1, _, h => .step (StepsP.iter n h)

/-! ## Data and control -/

/-- `s` with other control fields. -/
def setC (s : Backend.St) (pc : Nat) (jump : Option (Nat × Nat)) (rs : List Nat) (trap : Bool) (lc : Nat) :
    Backend.St := { s with pc, jump, rs, trap, lc }

omit [Vspa.Backend.Outs] in
theorem write_setC (t : Backend.St) (d : G) (v : Word) (l : Nat) (pc j rs tr lc) :
    (setC t pc j rs tr lc).write d v l = setC (t.write d v l) pc j rs tr lc := by
  unfold Backend.St.write; split <;> rfl

omit [Vspa.Backend.Outs] in
theorem exec_setC (s t : Backend.St) (op : Op) (h : straight op = true) (pc j rs tr lc) :
    exec (setC s pc j rs tr lc) (setC t pc j rs tr lc) op = setC (exec s t op) pc j rs tr lc := by
  cases op
  case mvc c d r =>
    by_cases hc : c.on s.flags.1 s.flags.2 = true
    · simp only [exec, show (setC s pc j rs tr lc).flags = s.flags from rfl, hc, if_true]
      exact write_setC _ _ _ _ _ _ _ _ _
    · simp only [exec, show (setC s pc j rs tr lc).flags = s.flags from rfl, hc, Bool.false_eq_true, if_false]
  case mvci c d n =>
    by_cases hc : c.on s.flags.1 s.flags.2 = true
    · simp only [exec, show (setC s pc j rs tr lc).flags = s.flags from rfl, hc, if_true]
      exact write_setC _ _ _ _ _ _ _ _ _
    · simp only [exec, show (setC s pc j rs tr lc).flags = s.flags from rfl, hc, Bool.false_eq_true, if_false]
  case aluc c o d x y =>
    by_cases hc : c.on s.flags.1 s.flags.2 = true
    · simp only [exec, show (setC s pc j rs tr lc).flags = s.flags from rfl, hc, if_true]
      exact write_setC _ _ _ _ _ _ _ _ _
    · simp only [exec, show (setC s pc j rs tr lc).flags = s.flags from rfl, hc, Bool.false_eq_true, if_false]
  case aluci c o d x n =>
    by_cases hc : c.on s.flags.1 s.flags.2 = true
    · simp only [exec, show (setC s pc j rs tr lc).flags = s.flags from rfl, hc, if_true]
      exact write_setC _ _ _ _ _ _ _ _ _
    · simp only [exec, show (setC s pc j rs tr lc).flags = s.flags from rfl, hc, Bool.false_eq_true, if_false]
  all_goals first
    | exact write_setC _ _ _ _ _ _ _ _ _
    | rfl
    | (simp only [exec, write_setC]; rfl)
    | (simp only [straight] at h; exact absurd h (by decide))

omit [Vspa.Backend.Outs] in
theorem stepB_setC (s : Backend.St) (b : List Op) (h : ∀ op ∈ b, straight op = true) (pc j rs tr lc) :
    stepB (setC s pc j rs tr lc) b = setC (stepB s b) pc j rs tr lc := by
  have : ∀ (b : List Op) (t : Backend.St), (∀ op ∈ b, straight op = true) →
      b.foldl (exec (setC s pc j rs tr lc)) (setC t pc j rs tr lc) = setC (b.foldl (exec s) t) pc j rs tr lc := by
    intro b
    induction b with
    | nil => intro t _; rfl
    | cons op b ih =>
      intro t h
      rw [List.foldl_cons, exec_setC _ _ _ (h op (by simp)), ih _ (fun o ho => h o (by simp [ho]))]
      rfl
  exact this b (age s) h

omit [Vspa.Backend.Outs] in
theorem setC_setC (s : Backend.St) (pc j rs tr lc pc' j' rs' tr' lc') :
    setC (setC s pc j rs tr lc) pc' j' rs' tr' lc' = setC s pc' j' rs' tr' lc' := rfl

/-- What a control op does: the next index and return stack, or a stop (`rts` on an empty return
stack; the calls, which are not control ops here). -/
def ctlAfter (c : Op) (s : Backend.St) (rs : List Nat) (fall : Nat) : Option (Nat × List Nat) :=
  match c with
  | .jmp t => some (t, rs)
  | .jmpc cd t => some (if cd.on s.flags.1 s.flags.2 then t else fall, rs)
  | .jmpR r => some ((s.g r).toNat, rs)
  | .rts => match rs with
    | r :: rest => some (r, rest)
    | [] => none
  | _ => none

/-- What a control op reads. -/
def cRds : Op → List R
  | .jmpc _ _ => [.flags]
  | .jmpR r | .setLoop r => [.g r]
  | _ => []

omit [Vspa.Backend.Outs] in
theorem ctlAfter_congr (c : Op) (s t : Backend.St) (rs : List Nat) (fall : Nat)
    (h : ∀ r ∈ cRds c, ScalarSound.get r s = ScalarSound.get r t) :
    ctlAfter c s rs fall = ctlAfter c t rs fall := by
  cases c <;> try rfl
  · simp only [ctlAfter]; rw [Val.fl.inj (h .flags (by simp [cRds]))]
  · simp only [ctlAfter]; rw [Val.w.inj (h (.g _) (by simp [cRds]))]

/-- What a loop op does at the end of its bundle: the loop counter after it and the next index, or a trap. -/
def lpAfter (c : Op) (s : Backend.St) (lc fall : Nat) : Option (Nat × Nat) :=
  match c with
  | .setLoop r => if 0 < (s.g r).toNat ∧ (s.g r).toNat ≤ 65536 then some ((s.g r).toNat, fall) else none
  | .loopEnd t => if lc = 0 then none else if lc = 1 then some (0, fall) else some (lc - 1, t)
  | _ => none

def isLp : Op → Bool
  | .setLoop _ | .loopEnd _ => true
  | _ => false

omit [Vspa.Backend.Outs] in
theorem lpAfter_congr (c : Op) (s t : Backend.St) (lc fall : Nat)
    (h : ∀ r ∈ cRds c, ScalarSound.get r s = ScalarSound.get r t) : lpAfter c s lc fall = lpAfter c t lc fall := by
  cases c <;> try rfl
  simp only [lpAfter]; rw [Val.w.inj (h (.g _) (by simp [cRds]))]

/-! ## One block, for either program -/

/-- The bundles of a block, up to `nop`s: `m` bundles at `addr 0`, `addr 1`, … that hold the ops of
`xs` at positions `p`. -/
structure At (pb : PProg) (addr : Nat → Nat) (p : Nat → Nat) (xs : List Op) (k : Nat) : Prop where
  bundle : ∃ b, pb.bundle (addr k) = some b ∧ b.filter notNop = (bun p xs k).filter notNop
  next : pb.next (addr k) = addr (k + 1)

section
variable {pb : PProg} {addr : Nat → Nat} {p : Nat → Nat} {xs : List Op}

omit [Vspa.Backend.Outs] in
theorem oneP_at (hst : ∀ op ∈ xs, straight op = true) {k : Nat} (h : At pb addr p xs k)
    (d : Backend.St) (rs : List Nat) (lc : Nat) :
    oneP pb (setC d (addr k) none rs false lc) = setC (stepB d (bun p xs k)) (addr (k + 1)) none rs false lc ∧
    (∀ tgt, oneP pb (setC d (addr k) (some (2, tgt)) rs false lc) =
      setC (stepB d (bun p xs k)) (addr (k + 1)) (some (1, tgt)) rs false lc) ∧
    (∀ tgt, oneP pb (setC d (addr k) (some (1, tgt)) rs false lc) =
      setC (stepB d (bun p xs k)) tgt none rs false lc) := by
  obtain ⟨⟨b, hb, hf⟩, hn⟩ := h
  have hs : ∀ d : Backend.St, stepB d b = stepB d (bun p xs k) := fun d => by
    rw [← stepB_nops d b, hf, stepB_nops]
  have hstep : stepB (setC d (addr k) none rs false lc) b =
      setC (stepB d (bun p xs k)) (addr k) none rs false lc := by
    rw [hs, stepB_setC _ _ (fun op h => hst op (mem_bun h))]
  refine ⟨?_, fun tgt => ?_, fun tgt => ?_⟩ <;> unfold oneP <;>
    rw [if_neg (by simp [setC]), show (setC d (addr k) _ rs false lc).pc = addr k from rfl, hb]
  · show advanceP pb.next (stepB (setC d (addr k) none rs false lc) b) = _
    rw [hstep]; simp only [setC, advanceP, hn]
  · show advanceP pb.next { stepB (setC d (addr k) none rs false lc) b with jump := some (2, tgt) } = _
    rw [hstep]; simp only [setC, advanceP, hn]
  · show advanceP pb.next { stepB (setC d (addr k) none rs false lc) b with jump := some (1, tgt) } = _
    rw [hstep]; simp only [setC, advanceP]

omit [Vspa.Backend.Outs] in
/-- Straight-line bundles. -/
theorem iter_straight (hst : ∀ op ∈ xs, straight op = true) (s : Backend.St) (hpc : s.pc = addr 0)
    (hj : s.jump = none) (ht : s.trap = false) : ∀ k, (∀ i, i < k → At pb addr p xs i) →
    iter pb k s = setC (runBuns p xs k s) (addr k) none s.rs false s.lc
  | 0, _ => by cases s; simp_all [iter, setC, runBuns]
  | k + 1, h => by
    rw [iter_succ, iter_straight hst s hpc hj ht k (fun i hi => h i (by omega)), runBuns_succ]
    exact (oneP_at hst (h k (by omega)) _ _ _).1

omit [Vspa.Backend.Outs] in
/-- The jump bundle. -/
theorem oneP_ctl {c : Op} {k : Nat} {b : List Op} (hb : pb.bundle (addr k) = some b)
    (hc : b.filter notNop = [c]) (hn : pb.next (addr k) = addr (k + 1))
    (d : Backend.St) (rs : List Nat) (lc : Nat) (tgt : Nat) (rs' : List Nat)
    (h : ctlAfter c d rs (addr (k + 3)) = some (tgt, rs')) :
    oneP pb (setC d (addr k) none rs false lc) = setC (age d) (addr (k + 1)) (some (2, tgt)) rs' false lc ∨
    (oneP pb (setC d (addr k) none rs false lc) = setC (age d) (addr (k + 1)) none rs' false lc ∧
      tgt = addr (k + 3)) := by
  have hs : oneP pb (setC d (addr k) none rs false lc) =
      advanceP pb.next (exec (setC d (addr k) none rs false lc) (setC (age d) (addr k) none rs false lc) c) := by
    unfold oneP
    rw [if_neg (by simp [setC]), show (setC d (addr k) none rs false lc).pc = addr k from rfl, hb]
    show advanceP pb.next (stepB (setC d (addr k) none rs false lc) b) = _
    rw [← stepB_nops, hc]; rfl
  rw [hs]
  cases c <;> simp only [ctlAfter, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  case jmp t =>
    obtain ⟨rfl, rfl⟩ := h
    left; simp only [exec, advanceP, setC, hn]
  case jmpc cd t =>
    obtain ⟨h, rfl⟩ := h
    by_cases hh : cd.on d.flags.1 d.flags.2 = true
    · left
      rw [if_pos hh] at h; subst h
      simp only [exec, setC, hh, if_true, advanceP, hn]
    · right
      rw [if_neg hh] at h
      refine ⟨?_, h.symm⟩
      simp only [exec, setC, hh, advanceP, hn, Bool.false_eq_true, if_false]
  case jmpR r =>
    obtain ⟨rfl, rfl⟩ := h
    left; simp only [exec, advanceP, setC, hn]
  case rts =>
    cases rs with
    | nil => simp at h
    | cons r rest =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      left; simp only [exec, advanceP, setC, hn]

omit [Vspa.Backend.Outs] in
/-- A block that ends in a jump at bundle `kc`, its two delay bundles included. -/
theorem iter_ctl (hst : ∀ op ∈ xs, straight op = true) (s : Backend.St) (hpc : s.pc = addr 0)
    (hj : s.jump = none) (ht : s.trap = false) (kc : Nat) (hB : ∀ i, i < kc → At pb addr p xs i)
    {c : Op} {b : List Op} (hb : pb.bundle (addr kc) = some b)
    (hc : b.filter notNop = [c]) (hn : pb.next (addr kc) = addr (kc + 1))
    (hx : (bun p xs kc).filter notNop = [])
    (h1 : At pb addr p xs (kc + 1)) (h2 : At pb addr p xs (kc + 2))
    (tgt : Nat) (rs' : List Nat)
    (h : ctlAfter c (runBuns p xs kc s) s.rs (addr (kc + 3)) = some (tgt, rs')) :
    iter pb (kc + 3) s = setC (runBuns p xs (kc + 3) s) tgt none rs' false s.lc ∧
    (iter pb (kc + 1) s).pc = addr (kc + 1) ∧ (iter pb (kc + 2) s).pc = addr (kc + 2) := by
  have h0 := iter_straight hst s hpc hj ht kc hB
  have hage : runBuns p xs (kc + 1) s = age (runBuns p xs kc s) := by
    rw [runBuns_succ, ← stepB_nops, hx]; rfl
  have e3 : iter pb (kc + 3) s = oneP pb (oneP pb (oneP pb (iter pb kc s))) := by
    rw [iter_succ, iter_succ, iter_succ]
  have r3 : runBuns p xs (kc + 3) s =
      stepB (stepB (runBuns p xs (kc + 1) s) (bun p xs (kc + 1))) (bun p xs (kc + 2)) := by
    rw [runBuns_succ, runBuns_succ]
  rw [e3, r3, iter_succ pb (kc + 1), iter_succ pb kc, h0]
  rcases oneP_ctl hb hc hn _ _ _ _ _ h with e | ⟨e, rfl⟩
  · rw [e, ← hage, (oneP_at hst h1 _ _ _).2.1, (oneP_at hst h2 _ _ _).2.2]
    exact ⟨rfl, rfl, rfl⟩
  · rw [e, ← hage, (oneP_at hst h1 _ _ _).1, (oneP_at hst h2 _ _ _).1]
    exact ⟨rfl, rfl, rfl⟩

omit [Vspa.Backend.Outs] in
/-- A bundle that ends in a loop op, beside the block's own ops. -/
theorem oneP_lp (hst : ∀ op ∈ xs, straight op = true) {c : Op} {k : Nat} {b : List Op} (hb : pb.bundle (addr k) = some b)
    (hc : b.filter notNop = (bun p xs k).filter notNop ++ [c]) (hn : pb.next (addr k) = addr (k + 1)) (hl : isLp c = true)
    (d : Backend.St) (rs : List Nat) (lc : Nat) :
    oneP pb (setC d (addr k) none rs false lc) = match lpAfter c d lc (addr (k + 1)) with
      | some (lc', tgt) => setC (stepB d (bun p xs k)) tgt none rs false lc'
      | none => setC (stepB d (bun p xs k)) (addr (k + 1)) none rs true lc := by
  have hs : stepB (setC d (addr k) none rs false lc) b =
      exec (setC d (addr k) none rs false lc) (setC (stepB d (bun p xs k)) (addr k) none rs false lc) c := by
    rw [← stepB_nops, hc]
    unfold stepB
    rw [List.foldl_append]
    show exec _ (stepB (setC d (addr k) none rs false lc) ((bun p xs k).filter notNop)) c = _
    rw [stepB_nops, stepB_setC _ _ (fun op h => hst op (mem_bun h))]
    rfl
  have h1 : oneP pb (setC d (addr k) none rs false lc) =
      advanceP pb.next (exec (setC d (addr k) none rs false lc) (setC (stepB d (bun p xs k)) (addr k) none rs false lc) c) := by
    rw [← hs]; unfold oneP
    rw [if_neg (by simp [setC]), show (setC d (addr k) none rs false lc).pc = addr k from rfl, hb]
    rfl
  rw [h1]
  cases c <;> simp only [isLp, Bool.false_eq_true] at hl
  case setLoop r =>
    by_cases h : 0 < (d.g r).toNat ∧ (d.g r).toNat ≤ 65536
    · simp only [lpAfter, exec, setC, h, and_self, if_true, advanceP, hn]
    · simp only [lpAfter, exec, setC, h, if_false, advanceP, hn]
  case loopEnd t =>
    by_cases h : lc = 0
    · simp only [lpAfter, exec, setC, h, if_true, advanceP, hn]
    · by_cases h1 : lc = 1
      · simp only [lpAfter, exec, setC, h1, if_true, advanceP, hn, Nat.one_ne_zero, if_false]
      · simp only [lpAfter, exec, setC, h, h1, if_false, advanceP]

omit [Vspa.Backend.Outs] in
/-- A block that ends in a loop op at bundle `k`. -/
theorem iter_lp (hst : ∀ op ∈ xs, straight op = true) (s : Backend.St) (hpc : s.pc = addr 0)
    (hj : s.jump = none) (ht : s.trap = false) (k : Nat) (hB : ∀ i, i < k → At pb addr p xs i)
    {c : Op} {b : List Op} (hb : pb.bundle (addr k) = some b)
    (hc : b.filter notNop = (bun p xs k).filter notNop ++ [c]) (hn : pb.next (addr k) = addr (k + 1)) (hl : isLp c = true) :
    iter pb (k + 1) s = match lpAfter c (runBuns p xs k s) s.lc (addr (k + 1)) with
      | some (lc', tgt) => setC (runBuns p xs (k + 1) s) tgt none s.rs false lc'
      | none => setC (runBuns p xs (k + 1) s) (addr (k + 1)) none s.rs true s.lc := by
  rw [iter_succ, iter_straight hst s hpc hj ht k hB, oneP_lp hst hb hc hn hl, runBuns_succ]

end

/-! ## Blocks -/

/-- How a block ends. -/
inductive Tail where
  | fall
  /-- A jump (`jmp`, `jmpc`, `jmpR`, `rts`) and its delay ops. -/
  | ctl (c d1 d2 : Op)
  /-- A kernel call; its delay ops are `nop`s. -/
  | call (name : String)
  /-- An op of a hardware loop (`setLoop`, `loopEnd`), in the block's last bundle. -/
  | lp (c : Op)

/-- The block's ops as they are in the program. -/
def Tail.ops : Tail → List Op
  | .fall => []
  | .ctl c d1 d2 => [c, d1, d2]
  | .call name => [.jsrExt name, .nop, .nop]
  | .lp c => [c]

/-- The same for the data: the jump is a `nop`. -/
def Tail.data : Tail → List Op
  | .fall => []
  | .ctl _ d1 d2 => [.nop, d1, d2]
  | .call _ => [.nop, .nop, .nop]
  | .lp _ => [.nop]

/-- What the jump or loop op reads. -/
def Tail.crds : Tail → List R
  | .ctl c _ _ | .lp c => cRds c
  | _ => []

/-- The jump, call or loop op is in this bundle from the block's end. -/
def Tail.back : Tail → Nat
  | .fall => 0
  | .ctl _ _ _ | .call _ => 3
  | .lp _ => 1

/-- The same jump or call, perhaps with other ops in a jump's two slots. -/
def Tail.like : Tail → Tail → Prop
  | .fall, .fall => True
  | .ctl c _ _, .ctl c' _ _ => c' = c
  | .call n, .call n' => n' = n
  | .lp c, .lp c' => c' = c
  | _, _ => False

omit [Vspa.Backend.Outs] in
theorem Tail.like_data {t t' : Tail} (h : t.like t') : t'.data.length = t.data.length := by
  cases t <;> cases t' <;> first | exact h.elim | rfl

omit [Vspa.Backend.Outs] in
theorem Tail.like_call {t t' : Tail} {name : String} (h : t.like t') (ht : t = .call name) : t' = t := by
  subst ht
  cases t' with
  | call n => exact congrArg Tail.call h
  | _ => exact h.elim

omit [Vspa.Backend.Outs] in
theorem Tail.like_refl (t : Tail) : t.like t := by cases t <;> first | trivial | rfl

def isCtl : Op → Bool
  | .jmp _ | .jmpc _ _ | .jmpR _ | .rts => true
  | _ => false

def tailOk : Tail → Bool
  | .ctl c _ _ => isCtl c
  | .lp c => isLp c
  | _ => true

/-- A block of the original at index `a` and its packed form in `pb`. `B` is what the program has, `B'`,
as long, what is packed: the same ops, or those of a pass that keeps the block's effect (Pack/Reorder.lean); `tail'` may have other ops in the slots.
`pos` is the bundle of each op, `n` the number of bundles. -/
structure Seg (prog : Array Op) (pb : PProg) (a : Nat) where
  B : List Op
  B' : List Op
  tail : Tail
  tail' : Tail
  pos : Nat → Nat
  n : Nat

variable {prog : Array Op} {pb : PProg} {a : Nat}

def Seg.xs (g : Seg prog pb a) : List Op := g.B ++ g.tail.data
/-- What is packed. -/
def Seg.ys (g : Seg prog pb a) : List Op := g.B' ++ g.tail'.data

/-- The number of ops. -/
def Seg.len (g : Seg prog pb a) : Nat := (g.B ++ g.tail.ops).length

/-- The packed block's indices, the index after it last. -/
def Seg.addr (g : Seg prog pb a) (k : Nat) : Nat := if k < g.n then a + k else a + g.len

/-- What makes `g` a correct packing of the block (each condition decidable for a given block). -/
structure Seg.Ok (g : Seg prog pb a) : Prop where
  /-- The original's ops. -/
  orig : ∀ i, i < g.len → prog[a + i]? = (g.B ++ g.tail.ops)[i]?
  pos_len : 0 < g.len
  straightO : ∀ op ∈ g.xs, straight op = true
  straight : ∀ op ∈ g.ys, straight op = true
  len' : g.B'.length = g.B.length
  tails : g.tail.like g.tail'
  /-- What is packed has the effect of the original, and the jump reads the same. -/
  same : ∀ s : Backend.St, s.Quiet → runOps g.ys s = runOps g.xs s ∧
    ∀ r ∈ g.tail.crds, get r (runOps g.B' s) = get r (runOps g.B s)
  mono : ∀ i j, i ≤ j → g.pos i ≤ g.pos j
  /-- Reads see the same writes, writes come in the same order. -/
  view : SameView sem g.ys (fun i => i) g.pos
  /-- Every write lands by the block's end: packed, and one op per bundle (P2). -/
  lands : Lands g.pos g.ys g.n
  landsO : Lands (fun i => i) g.ys g.ys.length
  within : ∀ j, j < g.ys.length → g.pos j < g.n
  /-- The packed bundles. -/
  next : ∀ k, k < g.n → pb.next (g.addr k) = g.addr (k + 1)
  bundle : ∀ k, k < g.n → k + g.tail.back ≠ g.n →
    ∃ b, pb.bundle (g.addr k) = some b ∧ b.filter notNop = (bun g.pos g.ys k).filter notNop
  /-- The jump or call is alone in the third bundle from the end, the delay ops follow. -/
  ctlAt : ∀ c d1 d2, g.tail.ops = [c, d1, d2] → 3 ≤ g.n ∧ (∀ j, j < g.B.length → g.pos j + 3 < g.n) ∧
    (∀ j, g.B.length ≤ j → g.n ≤ g.pos j + 3) ∧
    (∃ b, pb.bundle (g.addr (g.n - 3)) = some b ∧ b.filter notNop = [c]) ∧
    (bun g.pos g.ys (g.n - 3)).filter notNop = []
  /-- A loop op is in the last bundle, after the ops that are there. -/
  lpAt : ∀ c, g.tail = .lp c → (∀ j, g.B.length ≤ j → g.n ≤ g.pos j + 1) ∧
    ∃ b, pb.bundle (g.addr (g.n - 1)) = some b ∧ b.filter notNop = (bun g.pos g.ys (g.n - 1)).filter notNop ++ [c]
  tailOk : tailOk g.tail = true
  /-- The jump or loop op reads what it read. -/
  ctlRead : ∀ r ∈ g.tail.crds, ∀ j op L, g.ys[j]? = some op → (r, L) ∈ wrs op → j < g.B.length →
      (j + L ≤ g.B.length ↔ g.pos j + L + g.tail.back ≤ g.n)

/-- The effects of the kernels: they do not use the code address, leave the control fields alone
and leave nothing in flight. -/
def KsOk (ks : List (String × (Backend.St → Backend.St))) : Prop :=
  ∀ name eff, ks.lookup name = some eff → ∀ (s : Backend.St),
    (∀ pc, eff { s with pc := pc } = { eff s with pc := pc }) ∧ (s.Quiet → (eff s).Quiet) ∧
    (eff s).jump = s.jump ∧ (eff s).trap = s.trap ∧ (eff s).rs = s.rs

/-- The effects `ks` of the original's calls and `ks'` of the packed program's calls agree at the
call sites. An effect may depend on the whole state at the call, `pc` included (the kernels' own
runs: `Backend/KernelMachine.lean`), and a call has another `pc` in the packed program: `φ` gives
it from the original's. An effect may end in a trap (a call whose premises fail); otherwise it leaves
control alone and nothing in flight. -/
def KsAt (φ : Nat → Nat) (ks ks' : List (String × (Backend.St → Backend.St))) : Prop :=
  ∀ name eff, ks.lookup name = some eff →
    (∃ eff', ks'.lookup name = some eff' ∧ ∀ (s : Backend.St) (x : Nat),
      { eff' { s with pc := φ s.pc } with pc := x } = { eff s with pc := x }) ∧
    ∀ (s : Backend.St), s.Quiet → s.jump = none → (eff s).trap = false →
      (eff s).Quiet ∧ (eff s).jump = none ∧ (eff s).rs = s.rs

omit [Vspa.Backend.Outs] in
/-- Effects that do not look at `pc` agree with themselves. -/
theorem KsOk.at {ks : List (String × (Backend.St → Backend.St))} (h : KsOk ks) (φ : Nat → Nat) :
    KsAt φ ks ks := fun name eff hk =>
  ⟨⟨eff, hk, fun s x => by rw [(h name eff hk s).1]⟩, fun s hq hj _ =>
    let H := (h name eff hk s).2; ⟨H.1 hq, H.2.1.trans hj, H.2.2.2⟩⟩

/-! ### The original's side of a block -/

section
variable (g : Seg prog pb a) (hg : g.Ok)
include hg

omit [Vspa.Backend.Outs] in
theorem xs_len : g.xs.length = g.len := by
  unfold Seg.xs Seg.len; cases g.tail <;> simp [Tail.data, Tail.ops]

omit [Vspa.Backend.Outs] in
theorem ys_len : g.ys.length = g.len := by
  unfold Seg.ys Seg.len; rw [List.length_append, hg.len', Tail.like_data hg.tails]; cases g.tail <;> simp [Tail.data, Tail.ops]

omit [Vspa.Backend.Outs] in
/-- Op `i` of the original as a bundle. -/
theorem orig_at (i : Nat) (hi : i < g.len) (hne : g.tail.ops ≠ [] → i ≠ g.B.length) :
    At (ofArr prog) (a + ·) (fun i => i) g.xs i := by
  have hx : ∃ op, (g.B ++ g.tail.ops)[i]? = some op ∧ g.xs[i]? = some op := by
    by_cases hB : i < g.B.length
    · refine ⟨g.B[i], ?_, ?_⟩
      · rw [List.getElem?_append_left hB]; simp
      · unfold Seg.xs; rw [List.getElem?_append_left hB]; simp
    · have hi' : i < (g.B ++ g.tail.ops).length := hi
      unfold Seg.xs
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      rw [List.length_append] at hi'
      revert hne hi'
      generalize hm : i - g.B.length = m
      cases g.tail with
      | fall => intro _ h; simp [Tail.ops] at h; omega
      | ctl c d1 d2 =>
        intro hne h
        have := hne (by simp [Tail.ops])
        match m, hm with
        | 0, _ => omega
        | 1, _ => exact ⟨d1, rfl, rfl⟩
        | 2, _ => exact ⟨d2, rfl, rfl⟩
        | m + 3, _ => simp [Tail.ops] at h; omega
      | call name =>
        intro hne h
        have := hne (by simp [Tail.ops])
        match m, hm with
        | 0, _ => omega
        | 1, _ => exact ⟨.nop, rfl, rfl⟩
        | 2, _ => exact ⟨.nop, rfl, rfl⟩
        | m + 3, _ => simp [Tail.ops] at h; omega
      | lp c =>
        intro hne h
        have := hne (by simp [Tail.ops])
        simp [Tail.ops] at h; omega
  obtain ⟨op, h1, h2⟩ := hx
  refine ⟨⟨[op], ?_, ?_⟩, by simp [ofArr]; omega⟩
  · simp only [ofArr]; rw [hg.orig i hi, h1]; rfl
  · congr 1
    rw [bun_id g.xs i, h2]; rfl

omit [Vspa.Backend.Outs] in
omit hg in
/-- The original before op `i` of a block. -/
theorem runBuns_id_take (xs : List Op) (i : Nat) (hi : i ≤ xs.length) (s : Backend.St) :
    runBuns (fun i => i) xs i s = runOps (xs.take i) s := by
  have h := runBuns_id s (xs.take i)
  rw [List.length_take, Nat.min_eq_left hi] at h
  rw [← h]
  refine runBuns_congr _ _ _ _ _ fun k hk => ?_
  rw [bun_id, bun_id, List.getElem?_take_of_lt hk]

omit [Vspa.Backend.Outs] in
/-- The original ends the block quiet (P2: `landsO` is checked, not read off the statement
proofs). -/
theorem orig_quiet (s : Backend.St) (hq : s.Quiet) : (runOps g.xs s).Quiet := by
  have h := (runBuns_end (fun i => i) s hq (fun _ _ h => h) g.ys hg.straight
    (noRMW_id g.pos _ hg.view) g.ys.length (fun j hj => hj) hg.landsO).1
  rwa [runBuns_id, (hg.same s hq).1] at h

omit [Vspa.Backend.Outs] in
/-- The data of the packed block at its end. -/
theorem pack_data (s : Backend.St) (hq : s.Quiet) :
    runBuns g.pos g.ys g.n s = runOps g.xs s := by
  rw [← (hg.same s hq).1]
  exact block_eq g.pos s hq g.ys hg.straight hg.mono hg.view g.n hg.within hg.lands
    (by rw [(hg.same s hq).1]; exact orig_quiet g hg s hq)

omit [Vspa.Backend.Outs] in
theorem n_pos : 0 < g.n := by
  have := hg.within 0 (by rw [ys_len g hg]; exact hg.pos_len); omega

omit [Vspa.Backend.Outs] in
theorem addr_zero : g.addr 0 = a := by simp [Seg.addr, n_pos g hg]

omit [Vspa.Backend.Outs] in
omit hg in
theorem addr_n : g.addr g.n = a + g.len := by simp [Seg.addr]

omit [Vspa.Backend.Outs] in
/-- What the jump of the block does is the same in both programs. -/
theorem ctl_same (s : Backend.St) (hq : s.Quiet) (c d1 d2 : Op) (ht : g.tail = .ctl c d1 d2)
    (fall : Nat) :
    ctlAfter c (runBuns g.pos g.ys (g.n - 3) s) s.rs fall =
      ctlAfter c (runBuns (fun i => i) g.xs g.B.length s) s.rs fall := by
  obtain ⟨h3, hlo, hhi, -, -⟩ := hg.ctlAt c d1 d2 (by rw [ht]; rfl)
  have hBl : g.B.length ≤ g.xs.length := by unfold Seg.xs; simp
  have hBl' : g.B.length ≤ g.ys.length := by unfold Seg.ys; rw [← hg.len']; simp
  refine ctlAfter_congr _ _ _ _ _ fun r hr => ?_
  rw [runBuns_id_take _ _ hBl, show g.xs.take g.B.length = g.B by unfold Seg.xs; simp,
    ← (hg.same s hq).2 r (by rw [ht]; exact hr), show g.B' = g.ys.take g.B.length by unfold Seg.ys; rw [← hg.len']; simp]
  refine block_obs g.pos s hq g.ys hg.straight hg.mono hg.view (g.n - 3) g.B.length hBl'
    (fun j hj => by have := hlo j hj; omega) (fun j hj => by have := hhi j hj; omega) r
    (fun j op L hj hw hjB => ?_)
  have := hg.ctlRead r (by rw [ht]; exact hr) j op L hj hw hjB
  rw [show g.tail.back = 3 by rw [ht]; rfl] at this
  omega

omit [Vspa.Backend.Outs] in
/-- What the loop op of the block does is the same in both programs. -/
theorem lp_same (s : Backend.St) (hq : s.Quiet) (c : Op) (ht : g.tail = .lp c) (lc fall : Nat) :
    lpAfter c (runBuns g.pos g.ys (g.n - 1) s) lc fall =
      lpAfter c (runBuns (fun i => i) g.xs g.B.length s) lc fall := by
  obtain ⟨hhi, -⟩ := hg.lpAt c ht
  have hBl : g.B.length ≤ g.xs.length := by unfold Seg.xs; simp
  have hBl' : g.B.length ≤ g.ys.length := by unfold Seg.ys; rw [← hg.len']; simp
  refine lpAfter_congr _ _ _ _ _ fun r hr => ?_
  rw [runBuns_id_take _ _ hBl, show g.xs.take g.B.length = g.B by unfold Seg.xs; simp,
    ← (hg.same s hq).2 r (by rw [ht]; exact hr), show g.B' = g.ys.take g.B.length by unfold Seg.ys; rw [← hg.len']; simp]
  refine block_obs g.pos s hq g.ys hg.straight hg.mono hg.view (g.n - 1) g.B.length hBl'
    (fun j hj => by have := hg.within j (by omega); omega) (fun j hj => by have := hhi j hj; omega) r
    (fun j op L hj hw hjB => ?_)
  have := hg.ctlRead r (by rw [ht]; exact hr) j op L hj hw hjB
  rw [show g.tail.back = 1 by rw [ht]; rfl] at this
  have := n_pos g hg
  omega

omit [Vspa.Backend.Outs] in
/-- The packed block up to its jump or call. -/
theorem pack_head (s : Backend.St) (hpc : s.pc = a) (hj : s.jump = none) (ht : s.trap = false)
    (m : Nat) (hm : m + g.tail.back ≤ g.n) :
    iter pb m s = setC (runBuns g.pos g.ys m s) (g.addr m) none s.rs false s.lc :=
  iter_straight hg.straight s (by rw [hpc, addr_zero g hg]) hj ht m fun i hi =>
    ⟨hg.bundle i (by omega) (by omega), hg.next i (by omega)⟩

omit [Vspa.Backend.Outs] in
/-- The original's block up to its jump or call. -/
theorem orig_head (s : Backend.St) (hpc : s.pc = a) (hj : s.jump = none) (ht : s.trap = false)
    (m : Nat) (hm : m ≤ g.len) (hT : g.tail.ops ≠ [] → m ≤ g.B.length) :
    iter (ofArr prog) m s = setC (runBuns (fun i => i) g.xs m s) (a + m) none s.rs false s.lc :=
  iter_straight (addr := (a + ·)) hg.straightO s (by simp [hpc]) hj ht m fun i hi =>
    orig_at g hg i (by omega) (fun h => by have := hT h; omega)

omit [Vspa.Backend.Outs] in
/-- **A block that falls through or jumps**, in both programs: the same state after it, in the
original with `pc` inside the block until then; or an `rts` with nothing on the return stack. -/
theorem seg_run (s : Backend.St) (hpc : s.pc = a) (hq : s.Quiet) (hj : s.jump = none)
    (ht : s.trap = false) (hcall : ∀ name, g.tail ≠ .call name) :
    (∃ u, iter (ofArr prog) g.len s = u ∧ iter pb g.n s = u ∧ u.Quiet ∧ u.jump = none ∧
      u.trap = false ∧ (∀ k, k < g.len → (iter (ofArr prog) k s).pc = a + k) ∧
      (∀ k, k < g.len → (iter (ofArr prog) k s).trap = false) ∧
      (g.tail = .fall ∧ u.pc = a + g.len ∧ u.rs = s.rs ∨ (∃ c d1 d2, g.tail = .ctl c d1 d2 ∧
        ctlAfter c (iter (ofArr prog) g.B.length s) s.rs (a + g.len) = some (u.pc, u.rs)) ∨ ∃ c lc', g.tail = .lp c ∧
        lpAfter c (iter (ofArr prog) g.B.length s) s.lc (a + g.len) = some (lc', u.pc) ∧ u.rs = s.rs)) ∨
    (∃ c rest, g.tail.ops = c :: rest ∧ (∀ name, c ≠ .jsrExt name) ∧ (iter (ofArr prog) (g.B.length + 1) s).trap = true ∧
      (iter (ofArr prog) (g.B.length + 1) s).pc = a + g.B.length + 1 ∧
      ∀ k, k ≤ g.B.length → (iter (ofArr prog) k s).pc = a + k ∧
        (iter (ofArr prog) k s).trap = false) := by
  have hD := pack_data g hg s hq
  have hQ := orig_quiet g hg s hq
  have hxl := xs_len g hg
  cases htl : g.tail with
  | call name => exact absurd htl (hcall name)
  | fall =>
    left
    have hT : ¬ g.tail.ops ≠ [] := by rw [htl]; simp [Tail.ops]
    refine ⟨setC (runOps g.xs s) (a + g.len) none s.rs false s.lc, ?_, ?_, hQ, rfl, rfl, ?_, ?_, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · rw [orig_head g hg s hpc hj ht _ (Nat.le_refl _) (fun h => absurd h hT), ← hxl, runBuns_id]
    · rw [pack_head g hg s hpc hj ht g.n (by rw [htl]; exact Nat.le_refl _), hD, addr_n]
    · intro k hk; rw [orig_head g hg s hpc hj ht k (by omega) (fun h => absurd h hT)]; rfl
    · intro k hk; rw [orig_head g hg s hpc hj ht k (by omega) (fun h => absurd h hT)]; rfl
  | ctl c d1 d2 =>
    have hops : g.tail.ops = [c, d1, d2] := by rw [htl]; rfl
    have hne : g.tail.ops ≠ [] := by rw [hops]; simp
    have hlen : g.len = g.B.length + 3 := by unfold Seg.len; rw [hops]; simp
    obtain ⟨h3, hlo, hhi, ⟨b, hb, hbc⟩, hx⟩ := hg.ctlAt c d1 d2 hops
    have hctl : isCtl c = true := by have := hg.tailOk; rw [htl] at this; exact this
    have hbk : g.tail.back = 3 := by rw [htl]; rfl
    have hsame := ctl_same g hg s hq c d1 d2 htl (a + g.len)
    have hhead : ∀ k, k ≤ g.B.length → (iter (ofArr prog) k s).pc = a + k ∧
        (iter (ofArr prog) k s).trap = false := by
      intro k hk; rw [orig_head g hg s hpc hj ht k (by omega) (fun _ => hk)]; exact ⟨rfl, rfl⟩
    have hoB := orig_head g hg s hpc hj ht g.B.length (by omega) (fun _ => Nat.le_refl _)
    have hc0 : (ofArr prog).bundle (a + g.B.length) = some [c] := by
      simp only [ofArr]; rw [hg.orig _ (by omega), hops, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hcn : [c].filter notNop = [c] := by cases c <;> first | rfl | simp [isCtl] at hctl
    have hctlF : ctlAfter c (iter (ofArr prog) g.B.length s) s.rs (a + g.len) =
        ctlAfter c (runBuns (fun i => i) g.xs g.B.length s) s.rs (a + g.len) := by
      rw [hoB]; exact ctlAfter_congr _ _ _ _ _ (fun r _ => by cases r <;> rfl)
    cases hca : ctlAfter c (runBuns (fun i => i) g.xs g.B.length s) s.rs (a + g.len) with
    | some v =>
      obtain ⟨tgt, rs'⟩ := v
      left
      obtain ⟨o1, o2, o3⟩ := iter_ctl (addr := (a + ·)) hg.straightO s (by simp [hpc]) hj ht g.B.length
        (fun i hi => orig_at g hg i (by omega) (fun _ => by omega)) hc0 hcn (by simp [ofArr]; omega)
        (by rw [bun_id]; unfold Seg.xs; rw [htl]; simp [Tail.data, notNop])
        (orig_at g hg _ (by omega) (fun _ => by omega)) (orig_at g hg _ (by omega) (fun _ => by omega))
        tgt rs' (by rw [← hca, hlen])
      obtain ⟨q1, -, -⟩ := iter_ctl (addr := g.addr) (p := g.pos) hg.straight s (by rw [hpc, addr_zero g hg]) hj ht (g.n - 3)
        (fun i hi => ⟨hg.bundle i (by omega) (by omega), hg.next i (by omega)⟩) hb hbc
        (hg.next _ (by omega)) hx
        ⟨hg.bundle _ (by omega) (by omega), hg.next _ (by omega)⟩
        ⟨hg.bundle _ (by omega) (by omega), hg.next _ (by omega)⟩
        tgt rs' (by rw [show g.n - 3 + 3 = g.n by omega, addr_n, hsame, hca])
      rw [show g.n - 3 + 3 = g.n by omega, hD] at q1
      rw [← hlen, ← hxl, runBuns_id, hxl] at o1
      refine ⟨setC (runOps g.xs s) tgt none rs' false s.lc, o1, q1, hQ, rfl, rfl, ?_, ?_,
        Or.inr (Or.inl ⟨c, d1, d2, rfl, by rw [hctlF, hca]; rfl⟩)⟩
      · intro k hk
        rcases Nat.lt_trichotomy k (g.B.length + 1) with h | h | h
        · exact (hhead k (by omega)).1
        · subst h; exact o2
        · obtain rfl : k = g.B.length + 2 := by omega
          exact o3
      · intro k hk
        by_cases h : k ≤ g.B.length
        · exact (hhead k h).2
        · -- a trapped state would stay trapped
          cases hh : (iter (ofArr prog) k s).trap with
          | false => rfl
          | true =>
            have hf : oneP (ofArr prog) (iter (ofArr prog) k s) = iter (ofArr prog) k s := by
              simp [oneP, hh]
            have := iter_add (ofArr prog) k (g.len - k) s
            rw [iter_fix hf, show k + (g.len - k) = g.len by omega, o1] at this
            rw [← this] at hh; cases hh
    | none =>
      right
      have hrts : c = .rts ∧ s.rs = [] := by
        cases c <;> simp [isCtl] at hctl <;> simp [ctlAfter] at hca
        cases hrs : s.rs with
        | nil => exact ⟨rfl, rfl⟩
        | cons r rest => rw [hrs] at hca; simp at hca
      obtain ⟨rfl, hrs⟩ := hrts
      have h1 : iter (ofArr prog) (g.B.length + 1) s =
          setC (age (runBuns (fun i => i) g.xs g.B.length s)) (a + g.B.length + 1) none [] true s.lc := by
        rw [iter_succ, hoB, hrs]
        simp only [oneP, setC, hc0, Bool.false_eq_true, if_false]
        rfl
      exact ⟨.rts, [d1, d2], rfl, (by intro _ h; cases h), by rw [h1]; rfl, by rw [h1]; rfl, hhead⟩
  | lp c =>
    have hops : g.tail.ops = [c] := by rw [htl]; rfl
    have hbk : g.tail.back = 1 := by rw [htl]; rfl
    have hlen : g.len = g.B.length + 1 := by unfold Seg.len; rw [hops]; simp
    have hl : isLp c = true := by have := hg.tailOk; rw [htl] at this; exact this
    have h0 := n_pos g hg
    obtain ⟨-, b, hb, hbc⟩ := hg.lpAt c htl
    have hsame := lp_same g hg s hq c htl s.lc (a + g.len)
    have hhead : ∀ k, k ≤ g.B.length → (iter (ofArr prog) k s).pc = a + k ∧
        (iter (ofArr prog) k s).trap = false := by
      intro k hk; rw [orig_head g hg s hpc hj ht k (by omega) (fun _ => hk)]; exact ⟨rfl, rfl⟩
    have hoB := orig_head g hg s hpc hj ht g.B.length (by omega) (fun _ => Nat.le_refl _)
    have hc0 : (ofArr prog).bundle (a + g.B.length) = some [c] := by
      simp only [ofArr]; rw [hg.orig _ (by omega), hops, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hcn : [c].filter notNop = [c] := by cases c <;> first | rfl | simp [isLp] at hl
    have hF : lpAfter c (iter (ofArr prog) g.B.length s) s.lc (a + g.len) =
        lpAfter c (runBuns (fun i => i) g.xs g.B.length s) s.lc (a + g.len) := by
      rw [hoB]; exact lpAfter_congr _ _ _ _ _ (fun r _ => by cases r <;> rfl)
    have o1 := iter_lp (addr := (a + ·)) (p := fun i => i) hg.straightO s (by simp [hpc]) hj ht g.B.length
      (fun i hi => orig_at g hg i (by omega) (fun _ => by omega)) hc0
      (by rw [hcn, bun_id]; unfold Seg.xs; rw [htl]; simp [Tail.data, notNop]) (by simp [ofArr]; omega) hl
    have q1 := iter_lp (addr := g.addr) (p := g.pos) hg.straight s (by rw [hpc, addr_zero g hg]) hj ht (g.n - 1)
      (fun i hi => ⟨hg.bundle i (by omega) (by omega), hg.next i (by omega)⟩) hb hbc (hg.next _ (by omega)) hl
    rw [show g.n - 1 + 1 = g.n by omega, addr_n, hsame, hD] at q1
    rw [show a + (g.B.length + 1) = a + g.len by omega, ← hlen, ← hxl, runBuns_id, hxl] at o1
    cases hca : lpAfter c (runBuns (fun i => i) g.xs g.B.length s) s.lc (a + g.len) with
    | some v =>
      obtain ⟨lc', tgt⟩ := v
      rw [hca] at o1 q1
      exact .inl ⟨setC (runOps g.xs s) tgt none s.rs false lc', o1, q1, hQ, rfl, rfl,
        fun k hk => (hhead k (by omega)).1, fun k hk => (hhead k (by omega)).2,
        Or.inr (Or.inr ⟨c, lc', rfl, by rw [hF, hca]; rfl, rfl⟩)⟩
    | none =>
      rw [hca] at o1
      rw [hlen] at o1
      exact .inr ⟨c, [], rfl, fun _ h => (by subst h; cases hl), by rw [o1]; rfl, by rw [o1, ← hlen, hlen]; rfl, hhead⟩

omit [Vspa.Backend.Outs] in
/-- **A block that calls a kernel**: the original traps at the call, and the hop over the kernel's
effect gives the same state in both programs. -/
theorem seg_call (s : Backend.St) (hpc : s.pc = a) (hq : s.Quiet) (hj : s.jump = none)
    (ht : s.trap = false) (hd : s.rs.length < 16) (name : String) (htl : g.tail = .call name)
    {φ : Nat → Nat} (hφ : φ (a + g.B.length + 1) = g.addr (g.n - 3))
    {ks ks' : List (String × (Backend.St → Backend.St))} (hks : KsAt φ ks ks')
    {eff : Backend.St → Backend.St} (hk : ks.lookup name = some eff)
    (hut : (hopState eff (iter (ofArr prog) (g.B.length + 1) s)).trap = false) :
    let x := iter (ofArr prog) (g.B.length + 1) s
    let u := hopState eff x
    x.trap = true ∧ x.pc = a + g.B.length + 1 ∧ prog[x.pc - 1]? = some (.jsrExt name) ∧
    (∀ k, k ≤ g.B.length → (iter (ofArr prog) k s).pc = a + k ∧ (iter (ofArr prog) k s).trap = false) ∧
    u.Quiet ∧ u.jump = none ∧ u.trap = false ∧ u.pc = a + g.len ∧ u.rs = s.rs ∧
    ∀ t, StepsP pb ks' u t → StepsP pb ks' s t := by
  intro x u
  have hD := pack_data g hg s hq
  have hQ := orig_quiet g hg s hq
  have hxl := xs_len g hg
  have hops : g.tail.ops = [.jsrExt name, .nop, .nop] := by rw [htl]; rfl
  have hne : g.tail.ops ≠ [] := by rw [hops]; simp
  have hlen : g.len = g.B.length + 3 := by unfold Seg.len; rw [hops]; simp
  obtain ⟨h3, hlo, hhi, ⟨b, hb, hbc⟩, hx⟩ := hg.ctlAt _ _ _ hops
  have hbk : g.tail.back = 3 := by rw [htl]; rfl
  have hoB := orig_head g hg s hpc hj ht g.B.length (by omega) (fun _ => Nat.le_refl _)
  have hp0 : prog[a + g.B.length]? = some (.jsrExt name) := by
    rw [hg.orig _ (by omega), hops, List.getElem?_append_right (Nat.le_refl _)]; simp
  have hc0 : (ofArr prog).bundle (a + g.B.length) = some [.jsrExt name] := by simp [ofArr, hp0]
  have h1 : x = setC (age (runBuns (fun i => i) g.xs g.B.length s)) (a + g.B.length + 1) none s.rs true s.lc := by
    show iter _ _ _ = _
    rw [iter_succ, hoB]
    simp only [oneP, setC, hc0, Bool.false_eq_true, if_false]
    rfl
  -- the last three bundles hold only `nop`s
  have hnop : ∀ C : List Op, C.length = g.B.length → ∀ j op, g.B.length ≤ j →
      (C ++ g.tail.data)[j]? = some op → op = .nop := by
    intro C hC j op hj h
    rw [List.getElem?_append_right (by omega), htl] at h
    have := List.mem_of_getElem? h
    simpa [Tail.data] using this
  have hage : ∀ C : List Op, C.length = g.B.length → ∀ (p : Nat → Nat) k, (∀ j, j < g.B.length → p j ≠ k) →
      ∀ d : Backend.St, stepB d (bun p (C ++ g.tail.data) k) = age d := by
    intro C hC p k hk d
    have : (bun p (C ++ g.tail.data) k).filter notNop = [] := by
      rw [List.filter_eq_nil_iff]
      intro op hop
      obtain ⟨⟨op', j⟩, hz, rfl⟩ := List.mem_map.mp hop
      obtain ⟨hz1, hz2⟩ := List.mem_filter.mp hz
      have hj : g.B.length ≤ j := by
        rcases Nat.lt_or_ge j g.B.length with h | h
        · exact absurd (of_decide_eq_true hz2) (hk j h)
        · exact h
      have := hnop C hC j op' hj (List.mk_mem_zipIdx_iff_getElem?.mp hz1)
      subst this; simp [notNop]
    rw [← stepB_nops, this]; rfl
  have hO3 : age (age (age (runBuns (fun i => i) g.xs g.B.length s))) = runOps g.xs s := by
    rw [← runBuns_id, hxl, hlen, runBuns_succ, runBuns_succ, runBuns_succ,
      show g.xs = g.B ++ g.tail.data from rfl, hage _ rfl _ _ (fun j hj => by omega),
      hage _ rfl _ _ (fun j hj => by omega), hage _ rfl _ _ (fun j hj => by omega)]
  have hP3 : age (age (age (runBuns g.pos g.ys (g.n - 3) s))) = runOps g.xs s := by
    rw [← hD]
    conv => rhs; rw [show g.n = g.n - 3 + 1 + 1 + 1 by omega]
    rw [runBuns_succ, runBuns_succ, runBuns_succ, show g.ys = g.B' ++ g.tail.data by unfold Seg.ys; rw [Tail.like_call hg.tails htl],
      hage _ hg.len' _ _ (fun j hj => by have := hlo j hj; omega),
      hage _ hg.len' _ _ (fun j hj => by have := hlo j hj; omega),
      hage _ hg.len' _ _ (fun j hj => by have := hlo j hj; omega)]
  obtain ⟨⟨eff', hk', hat⟩, hkeep⟩ := hks name eff hk
  have hu : u = { eff (setC (runOps g.xs s) (a + g.B.length + 1) none s.rs false s.lc) with
      pc := a + g.len } := by
    show hopState eff x = _
    rw [h1]
    unfold hopState
    rw [show runOps [.nop, .nop] { setC (age (runBuns (fun i => i) g.xs g.B.length s))
        (a + g.B.length + 1) none s.rs true s.lc with trap := false, jump := none } =
        setC (age (age (age (runBuns (fun i => i) g.xs g.B.length s)))) (a + g.B.length + 1) none s.rs false s.lc
        from rfl, hO3]
    show { eff _ with pc := a + g.B.length + 1 + 2 } = _
    rw [hlen]; rfl
  have hut : u.trap = false := hut
  have hjt := hkeep (setC (runOps g.xs s) (a + g.B.length + 1) none s.rs false s.lc) hQ rfl (by rw [hu] at hut; exact hut)
  refine ⟨by rw [h1]; rfl, by rw [h1]; rfl, ?_, ?_, ?_, ?_, hut, by rw [hu], by rw [hu]; exact hjt.2.2, ?_⟩
  · rw [h1]; exact hp0
  · intro k hk; rw [orig_head g hg s hpc hj ht k (by omega) (fun _ => hk)]; exact ⟨rfl, rfl⟩
  · rw [hu]; exact hjt.1
  · rw [hu]; exact hjt.2.1
  · intro t hrun
    refine StepsP.iter (g.n - 3) ?_
    rw [pack_head g hg s hpc hj ht (g.n - 3) (by omega)]
    refine .call rfl rfl hb hbc hd hk' ?_
    have : hopP pb.next eff' (setC (runBuns g.pos g.ys (g.n - 3) s) (g.addr (g.n - 3)) none s.rs false s.lc) = u := by
      rw [hu]
      unfold hopP
      rw [show runOps [.nop, .nop] (age (setC (runBuns g.pos g.ys (g.n - 3) s) (g.addr (g.n - 3)) none s.rs false s.lc)) =
          setC (age (age (age (runBuns g.pos g.ys (g.n - 3) s)))) (g.addr (g.n - 3)) none s.rs false s.lc from rfl,
        hP3]
      show { eff' _ with pc := pb.next (pb.next (pb.next (g.addr (g.n - 3)))) } = _
      rw [hg.next _ (by omega), hg.next _ (by omega), hg.next _ (by omega),
        show g.n - 3 + 1 + 1 + 1 = g.n by omega, addr_n, ← hφ]
      exact hat (setC (runOps g.xs s) (a + g.B.length + 1) none s.rs false s.lc) (a + g.len)
    rw [this]; exact hrun

end

/-! ## Runs of the original, counted

`Backend.run` stops at a register jump into the program to no return address (`badJump`). A run of
it that does not trap is a run of the machine without the check (`run_eq_run0`), and every
register jump on it is a checked one: `Chain` keeps that. -/

/-- If the op at `s` is a register jump, it goes to a return address or out of the program. -/
def OkAt (prog : Array Op) (s : Backend.St) : Prop :=
  s.trap = false → ∀ r, prog[s.pc]? = some (.jmpR r) → retOk prog (s.g r).toNat = true

inductive Chain (prog : Array Op) (ks : List (String × (Backend.St → Backend.St))) :
    Nat → Backend.St → Backend.St → Prop
  | refl (s : Backend.St) : Chain prog ks 0 s s
  | one {n : Nat} {s t : Backend.St} (hok : OkAt prog s) (h : Chain prog ks n (oneP (ofArr prog) s) t) :
      Chain prog ks (n + 1) s t
  | hop {n : Nat} {s t : Backend.St} {name : String} {eff : Backend.St → Backend.St}
      (htr : s.trap = true) (hop : prog[s.pc - 1]? = some (.jsrExt name))
      (hk : ks.lookup name = some eff) (h : Chain prog ks n (hopState eff s) t) :
      Chain prog ks (n + 1) s t

variable {ks : List (String × (Backend.St → Backend.St))}

omit [Vspa.Backend.Outs] in
theorem Chain.iter {t : Backend.St} : ∀ j {n : Nat} {s : Backend.St},
    (∀ i, i < j → OkAt prog (iter (ofArr prog) i s)) →
    Chain prog ks n (iter (ofArr prog) j s) t → ∃ n, Chain prog ks n s t
  | 0, n, _, _, h => ⟨n, h⟩
  | j + 1, _, s, hok, h => by
    obtain ⟨n, h⟩ := Chain.iter j (s := oneP (ofArr prog) s) (fun i hi => hok (i + 1) (by omega)) h
    exact ⟨n + 1, .one (hok 0 (by omega)) h⟩

omit [Vspa.Backend.Outs] in
/-- Every register jump on a run that does not stop at a `badJump` is a checked one. -/
theorem run_okAt (prog : Array Op) : ∀ (j : Nat) (s : Backend.St),
    ¬ ((Backend.run prog j s).trap = true ∧ (Backend.run prog j s).pc = prog.size + 1) →
    ∀ i, i < j → OkAt prog (BlockRun.iter (ofArr prog) i s)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | j + 1, s, h, i, hi => by
    by_cases ht : s.trap = true
    · rw [iter_fix (by simp [oneP, ht])]
      intro h'; rw [ht] at h'; cases h'
    · cases ho : prog[s.pc]? with
      | none =>
        rw [iter_fix (by simp [oneP, ht, ofArr, ho])]
        intro _ r hr; rw [ho] at hr; cases hr
      | some op =>
        by_cases hb : badJump prog s op = true
        · exfalso; apply h
          have : Backend.run prog (j + 1) s = stopped prog s := by
            rw [Backend.run]; simp only [ht, Bool.false_eq_true, if_false, ho, hb, if_true]
          rw [this]; exact ⟨rfl, rfl⟩
        · have hstep : Backend.run prog (j + 1) s = Backend.run prog j (oneP (ofArr prog) s) := by
            rw [Backend.run]
            simp only [ht, Bool.false_eq_true, if_false, ho, hb, oneP, ofArr, Option.map_some]
            rfl
          cases i with
          | zero =>
            intro _ r hr
            have hr : prog[s.pc]? = some (.jmpR r) := hr
            rw [ho] at hr; obtain rfl := Option.some.inj hr
            show retOk prog (s.g r).toNat = true
            simpa using hb
          | succ i =>
            exact run_okAt prog j (oneP (ofArr prog) s) (by rw [← hstep]; exact h) i (by omega)

omit [Vspa.Backend.Outs] in
/-- After a stop at a `badJump` nothing moves. -/
theorem Chain.stopped {t : Backend.St} : ∀ {N : Nat} {u : Backend.St}, Chain prog ks N u t →
    u.trap = true → u.pc = prog.size + 1 → t = u := by
  intro N
  induction N with
  | zero => intro u h _ _; cases h; rfl
  | succ n ih =>
    intro u h ht hpc
    cases h with
    | one _ h =>
      rw [show oneP (ofArr prog) u = u by simp [oneP, ht]] at h
      exact ih h ht hpc
    | hop _ hop _ _ => rw [hpc] at hop; simp at hop

/-- **From `Steps` to the machine without the check**: a run that ends untrapped is a chain of
steps of `run0`'s machine and hops, with every register jump checked. -/
theorem Chain.ofSteps {s t : Backend.St} (h : Steps prog ks s t) (ht : t.trap = false) :
    ∃ n, Chain prog ks n s t := by
  induction h with
  | refl s => exact ⟨0, .refl s⟩
  | @run s u t j hj _ _ ih =>
    obtain ⟨n, ih⟩ := ih ht
    have h0 : Backend.run prog j s = u := hj 0
    have hns : ¬ ((Backend.run prog j s).trap = true ∧ (Backend.run prog j s).pc = prog.size + 1) := by
      rw [h0]; rintro ⟨h1, h2⟩
      rw [ih.stopped h1 h2, h1] at ht; cases ht
    have h1 := run_eq_run0 prog j s hns
    rw [h0, run0_eq_iter] at h1
    exact Chain.iter j (n := n) (run_okAt prog j s hns) (by rw [← h1]; exact ih)
  | hop htr hop hk _ _ ih =>
    obtain ⟨n, ih⟩ := ih ht
    exact ⟨n + 1, .hop htr hop hk ih⟩

omit [Vspa.Backend.Outs] in
/-- A chain that is longer than `k` steps passes the check at step `k`. -/
theorem Chain.okAt {t : Backend.St} : ∀ k {N : Nat} {s : Backend.St}, Chain prog ks N s t → k < N →
    (∀ i, i ≤ k → (BlockRun.iter (ofArr prog) i s).trap = false) →
    OkAt prog (BlockRun.iter (ofArr prog) k s) := by
  intro k
  induction k with
  | zero =>
    intro N s h hk htr
    cases h with
    | refl => exact absurd hk (Nat.not_lt_zero _)
    | one hok _ => exact hok
    | hop ht _ _ _ => have := htr 0 (Nat.le_refl _); rw [BlockRun.iter, ht] at this; cases this
  | succ k ih =>
    intro N s h hk htr
    cases h with
    | refl => exact absurd hk (Nat.not_lt_zero _)
    | one _ h => exact ih h (by omega) (fun i hi => htr (i + 1) (by omega))
    | hop ht _ _ _ => have := htr 0 (Nat.zero_le _); rw [BlockRun.iter, ht] at this; cases this

omit [Vspa.Backend.Outs] in
/-- While nothing traps, a chain is the machine's run. -/
theorem Chain.drop {t : Backend.St} : ∀ k {N : Nat} {s : Backend.St}, Chain prog ks N s t →
    (∀ i, i < k → (BlockRun.iter (ofArr prog) i s).trap = false) →
    (N < k ∧ t = BlockRun.iter (ofArr prog) N s) ∨
      (k ≤ N ∧ Chain prog ks (N - k) (BlockRun.iter (ofArr prog) k s) t)
  | 0, _, _, h, _ => Or.inr ⟨Nat.zero_le _, h⟩
  | k + 1, _, s, h, htr => by
    cases h with
    | refl => exact Or.inl ⟨by omega, rfl⟩
    | hop ht _ _ _ => have := htr 0 (by omega); rw [BlockRun.iter, ht] at this; cases this
    | @one n _ _ _ h =>
      rcases Chain.drop k h (fun i hi => htr (i + 1) (by omega)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, h2⟩
      · exact Or.inr ⟨by omega, by rw [show n + 1 - (k + 1) = n - k by omega]; exact h2⟩

omit [Vspa.Backend.Outs] in
/-- From a trap, a chain to a state without one goes over a known kernel. -/
theorem Chain.trapped {t : Backend.St} (ht : t.trap = false) : ∀ {N : Nat} {x : Backend.St},
    Chain prog ks N x t → x.trap = true → ∃ M name eff, M < N ∧ prog[x.pc - 1]? = some (.jsrExt name) ∧
      ks.lookup name = some eff ∧ Chain prog ks M (hopState eff x) t := by
  intro N
  induction N with
  | zero => intro x h hx; cases h; rw [hx] at ht; cases ht
  | succ n ih =>
    intro x h hx
    cases h with
    | hop _ hop hk h => exact ⟨n, _, _, by omega, hop, hk, h⟩
    | one _ h =>
      rw [show oneP (ofArr prog) x = x by simp [oneP, hx]] at h
      obtain ⟨M, name, eff, h1, h2⟩ := ih h hx
      exact ⟨M, name, eff, by omega, h2⟩

/-! ## Programs -/

/-- A block start, or outside the program. -/
def Bd (prog : Array Op) (segs : (a : Nat) → Option (Seg prog pb a)) (x : Nat) : Prop :=
  prog[x]? = none ∨ (segs x).isSome = true

/-- The blocks cover the program: control goes from block to block, and every label whose address
the program loads starts a block (`rts` apart, whose targets are the premise of `packed_steps`). -/
structure POk (prog : Array Op) (pb : PProg) (segs : (a : Nat) → Option (Seg prog pb a)) : Prop where
  ok : ∀ a g, segs a = some g → g.Ok
  mid : ∀ a g, segs a = some g → ∀ k, 0 < k → k < g.len → segs (a + k) = none
  fall : ∀ a g, segs a = some g → Bd prog segs (a + g.len)
  jump : ∀ a g, segs a = some g → ∀ c d1 d2 t, g.tail = .ctl c d1 d2 →
    (c = .jmp t ∨ ∃ cd, c = .jmpc cd t) → Bd prog segs t
  loop : ∀ a g, segs a = some g → ∀ t, g.tail = .lp (.loopEnd t) → Bd prog segs t
  label : ∀ (i : Nat) d t, prog[i]? = some (Op.mvLabel d t) → Bd prog segs t

omit [Vspa.Backend.Outs] in
/-- A checked register jump goes to a block start or out of the program. -/
theorem POk.ret {segs : (a : Nat) → Option (Seg prog pb a)} (hP : POk prog pb segs) {x : Nat}
    (h : retOk prog x = true) : Bd prog segs x := by
  unfold retOk at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl (Array.getElem?_eq_none (of_decide_eq_true h))
  · rw [Bool.and_eq_true] at h
    replace h := h.2
    split at h
    · rename_i d t ho
      obtain rfl := eq_of_beq h
      exact hP.label _ _ _ ho
    · cases h

/-- `φ` takes the `pc` at every call of the original (after the call op) to the call's bundle in the
packed program. -/
def Sites (segs : (a : Nat) → Option (Seg prog pb a)) (φ : Nat → Nat) : Prop :=
  ∀ a g name, segs a = some g → g.tail = .call name → φ (a + g.B.length + 1) = g.addr (g.n - 3)

omit [Vspa.Backend.Outs] in
/-- Blocks do not overlap, so there is such a map. -/
theorem POk.sites {segs : (a : Nat) → Option (Seg prog pb a)} (hP : POk prog pb segs) :
    ∃ φ, Sites segs φ := by
  classical
  let Q : Nat → Nat → Prop := fun x y => ∃ a g name, segs a = some g ∧ g.tail = .call name ∧
    x = a + g.B.length + 1 ∧ y = g.addr (g.n - 3)
  have hlen : ∀ {a : Nat} (g : Seg prog pb a) name, g.tail = .call name → g.len = g.B.length + 3 := by
    intro a g name h; unfold Seg.len; rw [h]; simp [Tail.ops]
  have one : ∀ a g name a' g' name', segs a = some g → g.tail = .call name → segs a' = some g' →
      g'.tail = .call name' → a + g.B.length + 1 = a' + g'.B.length + 1 → a ≤ a' := by
    intro a g name a' g' name' h1 h2 h3 h4 he
    rcases Nat.lt_or_ge a' a with h | h
    · have := hP.mid a' g' h3 (a - a') (by omega) (by rw [hlen g' _ h4]; omega)
      rw [show a' + (a - a') = a by omega, h1] at this; cases this
    · exact h
  refine ⟨fun x => if h : ∃ y, Q x y then h.choose else 0, fun a g name h1 h2 => ?_⟩
  have hex : ∃ y, Q (a + g.B.length + 1) y := ⟨_, a, g, name, h1, h2, rfl, rfl⟩
  simp only [dif_pos hex]
  obtain ⟨a', g', name', h3, h4, h5, h6⟩ := hex.choose_spec
  obtain rfl : a = a' := Nat.le_antisymm (one _ _ _ _ _ _ h1 h2 h3 h4 h5) (one _ _ _ _ _ _ h3 h4 h1 h2 h5.symm)
  rw [h1] at h3; cases h3
  exact h6

/-- **The packed program runs like the original**, with the effects `ks'` of its own calls. `prog` in blocks (`POk`), packed into `pb`. A
run of the original over the kernels' effects from a quiet state at a block start to a state `t`
at a block start or outside the program is a run of the packed program from the same state to the
same `t`. If the program calls anything, an entry of the return stack is free at the start (`hd`; no block has a `jsr` to the program's own
functions, so the calls inside find the same). The return addresses on the return stack are block starts or outside the program; `jmp gR`
needs no premise, for `Backend.run` checks it. -/
theorem packed_steps_at (segs : (a : Nat) → Option (Seg prog pb a)) (hP : POk prog pb segs) {φ : Nat → Nat}
    (hφ : Sites segs φ) {ks' : List (String × (Backend.St → Backend.St))} (hks : KsAt φ ks ks')
    {s t : Backend.St} (h : Steps prog ks s t) (hb : Bd prog segs s.pc) (hq : s.Quiet)
    (hj : s.jump = none) (ht : s.trap = false) (hrs : ∀ x ∈ s.rs, Bd prog segs x)
    (hd : ∀ (i : Nat) (n : String), prog[i]? = some (Op.jsrExt n) → s.rs.length < 16) (hbt : Bd prog segs t.pc) (htt : t.trap = false) : StepsP pb ks' s t := by
  obtain ⟨N, hN⟩ := Chain.ofSteps h htt
  clear h
  have h := hN
  clear hN
  induction N using Nat.strongRecOn generalizing s with
  | _ N ih =>
  rcases hb with hb | hb
  · -- outside the program: the run stays
    have hf : oneP (ofArr prog) s = s := by simp [oneP, ht, ofArr, hb]
    rcases Chain.drop (N + 1) h (fun i _ => by rw [iter_fix hf]; exact ht) with ⟨-, h2⟩ | ⟨h1, -⟩
    · rw [iter_fix hf] at h2; subst h2; exact .refl _
    · omega
  obtain ⟨g, hs⟩ := Option.isSome_iff_exists.mp hb
  have hg := hP.ok _ g hs
  -- `t` is not inside the block
  have hmid : ∀ k, 0 < k → k < g.len → t.pc ≠ s.pc + k := by
    intro k h0 hk he
    rcases hbt with h1 | h1
    · rw [he, hg.orig k hk, List.getElem?_eq_none_iff] at h1
      have : g.len = (g.B ++ g.tail.ops).length := rfl
      omega
    · rw [he, hP.mid _ g hs k h0 hk] at h1; cases h1
  have hzero : N = 0 → StepsP pb ks' s t := by
    intro h0; subst h0; cases h; exact .refl _
  by_cases hcall : ∃ name, g.tail = .call name
  · obtain ⟨name, htl⟩ := hcall
    have hlen : g.len = g.B.length + 3 := by unfold Seg.len; rw [htl]; simp [Tail.ops]
    have hhead : ∀ k, k ≤ g.B.length → (iter (ofArr prog) k s).pc = s.pc + k ∧
        (iter (ofArr prog) k s).trap = false := by
      intro k hk
      rw [orig_head g hg s rfl hj ht k (by omega) (fun _ => hk)]; exact ⟨rfl, rfl⟩
    rcases Chain.drop (g.B.length + 1) h (fun i hi => (hhead i (by omega)).2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases Nat.eq_zero_or_pos N with h0 | h0
      · exact hzero h0
      · exact absurd (by rw [h2]; exact (hhead N (by omega)).1) (hmid N h0 (by omega))
    · -- the trap at the call
      have hxt : (iter (ofArr prog) (g.B.length + 1) s).trap = true ∧
          (iter (ofArr prog) (g.B.length + 1) s).pc = s.pc + g.B.length + 1 ∧
          prog[s.pc + g.B.length]? = some (.jsrExt name) := by
        have hp0 : prog[s.pc + g.B.length]? = some (.jsrExt name) := by
          rw [hg.orig _ (by omega), htl, List.getElem?_append_right (Nat.le_refl _)]; simp [Tail.ops]
        rw [iter_succ, orig_head g hg s rfl hj ht _ (by omega) (fun _ => Nat.le_refl _)]
        simp only [oneP, setC, ofArr, hp0, Option.map_some, Bool.false_eq_true, if_false]
        exact ⟨rfl, rfl, trivial⟩
      obtain ⟨M, name', eff, hM, hn', hk, hch⟩ := Chain.trapped htt h2 hxt.1
      rw [hxt.2.1, show s.pc + g.B.length + 1 - 1 = s.pc + g.B.length by omega, hxt.2.2] at hn'
      simp only [Option.some.injEq, Op.jsrExt.injEq] at hn'
      subst hn'
      -- an effect that ends in a trap: no call stands before its return address, so the run would
      -- not go on
      have hut : (hopState eff (iter (ofArr prog) (g.B.length + 1) s)).trap = false := by
        by_cases hu : (hopState eff (iter (ofArr prog) (g.B.length + 1) s)).trap = true
        · exfalso
          obtain ⟨_, _, _, -, hn, -⟩ := Chain.trapped htt hch hu
          have hp : (hopState eff (iter (ofArr prog) (g.B.length + 1) s)).pc = s.pc + (g.B.length + 2) + 1 := by
            show (iter (ofArr prog) (g.B.length + 1) s).pc + 2 = _
            rw [hxt.2.1]; omega
          rw [hp, Nat.add_sub_cancel, hg.orig _ (by omega), htl, List.getElem?_append_right (by omega)] at hn
          simp [Tail.ops] at hn
        · simpa using hu
      obtain ⟨-, -, -, -, c5, c6, c7, c8, crs, c9⟩ := seg_call g hg s rfl hq hj ht (hd _ _ hxt.2.2) name htl (hφ _ g name hs htl) hks hk hut
      exact c9 t (ih M (by omega) (by rw [c8]; exact hP.fall _ g hs) c5 c6 c7 (by rw [crs]; exact hrs) (by rw [crs]; exact hd) hch)
  · rcases seg_run g hg s rfl hq hj ht (fun name hn => hcall ⟨name, hn⟩) with
      ⟨u, o1, q1, uq, uj, ut, hpcs, htrs, hend⟩ | ⟨c, rest, htl, hnc, x1, x2, hhead⟩
    · have hN' := h
      rcases Chain.drop g.len h htrs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases Nat.eq_zero_or_pos N with h0 | h0
        · exact hzero h0
        · exact absurd (by rw [h2]; exact hpcs N h1) (hmid N h0 h1)
      · rw [o1] at h2
        have hpos := hg.pos_len
        have next : Bd prog segs u.pc → (∀ x ∈ u.rs, Bd prog segs x) → u.rs.length ≤ s.rs.length → StepsP pb ks' s t :=
          fun hbu hru hl => StepsP.iter g.n (by
            rw [q1]; exact ih _ (by omega) hbu uq uj ut hru (fun i n h => Nat.lt_of_le_of_lt hl (hd i n h)) h2)
        rcases hend with ⟨-, he, hr⟩ | ⟨c, d1, d2, htl, hca⟩ | ⟨c, lc', htl, hca, hr⟩
        · exact next (by rw [he]; exact hP.fall _ g hs) (by rw [hr]; exact hrs) (by rw [hr]; exact Nat.le_refl _)
        · have hlen : g.len = g.B.length + 3 := by unfold Seg.len; rw [htl]; simp [Tail.ops]
          have hoB := orig_head g hg s rfl hj ht g.B.length (by omega) (fun _ => Nat.le_refl _)
          have hp0 : prog[(iter (ofArr prog) g.B.length s).pc]? = some c := by
            rw [hoB]
            show prog[s.pc + g.B.length]? = _
            rw [hg.orig _ (by omega), htl, List.getElem?_append_right (Nat.le_refl _)]; simp [Tail.ops]
          have hok := Chain.okAt g.B.length hN' (by omega) (fun i hi => htrs i (by omega))
            (htrs _ (by omega))
          cases c <;> simp only [ctlAfter, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hca
          case jmp x =>
            exact next (hca.1 ▸ hP.jump _ g hs _ d1 d2 x htl (Or.inl rfl)) (hca.2 ▸ hrs) (hca.2 ▸ Nat.le_refl _)
          case jmpc cd x =>
            refine next ?_ (hca.2 ▸ hrs) (hca.2 ▸ Nat.le_refl _)
            rw [← hca.1]
            split
            · exact hP.jump _ g hs _ d1 d2 x htl (Or.inr ⟨cd, rfl⟩)
            · exact hP.fall _ g hs
          case jmpR r => exact next (hca.1 ▸ hP.ret (hok r hp0)) (hca.2 ▸ hrs) (hca.2 ▸ Nat.le_refl _)
          case rts =>
            cases hr : s.rs with
            | nil => rw [hr] at hca; cases hca
            | cons x rest =>
              rw [hr] at hca hrs
              simp only [Option.some.injEq, Prod.mk.injEq] at hca
              exact next (hca.1 ▸ hrs x (by simp)) (hca.2 ▸ fun y hy => hrs y (by simp [hy]))
                (by rw [hr, ← hca.2]; exact Nat.le_succ _)
        · refine next ?_ (by rw [hr]; exact hrs) (by rw [hr]; exact Nat.le_refl _)
          cases c <;> simp only [lpAfter, reduceCtorEq] at hca
          case setLoop r =>
            split at hca
            · simp only [Option.some.injEq, Prod.mk.injEq] at hca
              rw [← hca.2]; exact hP.fall _ g hs
            · cases hca
          case loopEnd t =>
            split at hca
            · cases hca
            · split at hca <;> simp only [Option.some.injEq, Prod.mk.injEq] at hca <;> rw [← hca.2]
              · exact hP.fall _ g hs
              · exact hP.loop _ g hs t htl
    · -- `rts` with an empty return stack, or a loop op without its count: the machine stops there
      have hlen : g.B.length + 1 ≤ g.len := by unfold Seg.len; rw [htl]; simp
      rcases Chain.drop (g.B.length + 1) h (fun i hi => (hhead i (by omega)).2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases Nat.eq_zero_or_pos N with h0 | h0
        · exact hzero h0
        · exact absurd (by rw [h2]; exact (hhead N (by omega)).1) (hmid N h0 (by omega))
      · obtain ⟨M, name', eff, -, hn', -⟩ := Chain.trapped htt h2 x1
        rw [x2, show s.pc + g.B.length + 1 - 1 = s.pc + g.B.length by omega, hg.orig _ (by omega), htl,
          List.getElem?_append_right (Nat.le_refl _)] at hn'
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hn'
        exact (hnc _ hn').elim

/-- `packed_steps_at` for effects that do not look at `pc`: the same ones in both programs. -/
theorem packed_steps (segs : (a : Nat) → Option (Seg prog pb a)) (hP : POk prog pb segs) (hks : KsOk ks)
    {s t : Backend.St} (h : Steps prog ks s t) (hb : Bd prog segs s.pc) (hq : s.Quiet)
    (hj : s.jump = none) (ht : s.trap = false) (hrs : ∀ x ∈ s.rs, Bd prog segs x)
    (hd : ∀ (i : Nat) (n : String), prog[i]? = some (Op.jsrExt n) → s.rs.length < 16) (hbt : Bd prog segs t.pc) (htt : t.trap = false) : StepsP pb ks s t := by
  obtain ⟨φ, hφ⟩ := hP.sites
  exact packed_steps_at segs hP hφ (hks.at φ) h hb hq hj ht hrs hd hbt htt

/-! ## The known kernels -/

omit [Vspa.Backend.Outs] in
theorem knownKernels_ok : KsOk knownKernels := by
  intro name eff h s
  simp only [knownKernels, List.lookup] at h
  repeat' split at h
  all_goals cases h
  all_goals exact ⟨fun _ => rfl, fun h => h, rfl, rfl, rfl⟩

end Vspa.Pack.BlockRun
