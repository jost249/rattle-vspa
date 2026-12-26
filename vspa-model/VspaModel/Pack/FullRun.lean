/-
The packed program and its kernels on one machine (`Machine/Full.lean`; docs/PROOFS.md, "The kernels in
the run").

`packed_machine` (`PackedMachine.lean`) speaks of a joint run of two machines: the scalar one, and the
kernels' with a rule (`tickB`) for what a scalar bundle does to it. Here the program is one text with its
kernels' texts, and the run is `Full.step`, bundle by bundle: scalar code, the call through the return
stack, the kernel, the return.

- `Img` says that the text (`Full.Prog`) is the packed program (`PProg`): each bundle's decoded ops are
  the ops the proofs speak of (`FullStep.okX`), jumps go to the bundles with these addresses, and three
  things the scalar machine does not know hold: `jmp gR` finds `gR` unchanged by the bundle before it, no
  `mpy` lands with a `div` in one register, a kernel's call has two empty delay bundles. All of it is
  decidable (`FullCheck.lean`).
- `At` is the match of the two states between two bundles.
- `full_machine`: what is proved of the original for every choice of the kernels' effects that meets their
  contracts holds for the run of the text.
-/
import VspaModel.Backend.FullLoop
import VspaModel.Pack.PackedMachine
import VspaModel.Pack.KernelOut
import VspaModel.Machine.AddrBits

variable [Vspa.Backend.Own]

namespace Vspa.Pack.FullRun
open Vspa.Backend Vspa.Backend.FullStep Vspa.Proofs Vspa.Pack.BlockRun Vspa.Pack.ScalarSim Vspa.Pack.BlockEnd
  Vspa.Pack.ScalarSound Vspa.Pack.PackedMachine
open Vspa.Machine.Full (SOp Tgt modesOk halfAt)
open Vspa.Machine (Instr)

/-! ## What a bundle writes -/

/-- The register an op writes for the next bundle. -/
def directOf : Op → List G
  | .mv d _ | .mvi d _ | .not d _ | .mvc _ d _ | .mvci _ d _ | .aluc _ _ d _ _ | .aluci _ _ d _ _ | .fromA d _ | .fromSp d | .mvLabel d _ | .mvSym d _ _ => [d]
  | .alu o d _ _ | .alui o d _ _ | .aluT o d _ => if o.latency = 0 then [d] else []
  | _ => []

/-- The writes in flight, a bundle later. -/
def agePd (pd : List (G × Nat)) : List (G × Nat) := (pd.filter fun x => decide (1 < x.2)).map fun x => (x.1, x.2 - 1)

/-- The writes in flight after a bundle. -/
def aft (pd : List (G × Nat)) (b : List Op) : List (G × Nat) := agePd pd ++ b.flatMap lateOf

/-- The registers that change with a bundle. -/
def wrOf (pd : List (G × Nat)) (b : List Op) : List G :=
  b.flatMap directOf ++ (pd.filter fun x => decide (x.2 ≤ 1)).map (·.1)

omit [Vspa.Backend.Own] in
theorem age_among {s : Backend.St} {pd : List (G × Nat)} (h : Among s.pending pd) : Among (age s).pending (agePd pd) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hy
  exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨h y h1, h2⟩, rfl⟩

omit [Vspa.Backend.Own] in
theorem land_keep (r : G) : ∀ (l : List (G × Word × Nat)) (f : G → Word), (∀ x ∈ l, x.1 ≠ r) →
    l.foldl (fun g (r, v, _) => upd g r v) f r = f r
  | [], _, _ => rfl
  | x :: l, f, h => by
    rw [List.foldl_cons, land_keep r l _ (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    exact if_neg fun e => h x (List.mem_cons_self ..) e.symm

omit [Vspa.Backend.Own] in
theorem exec_keep (s u : Backend.St) (op : Op) (r : G) (h : r ∉ directOf op) : (exec s u op).g r = u.g r := by
  have w0 : ∀ (d : G) (v : Word), r ≠ d → (u.write d v 0).g r = u.g r := fun d v hn => if_neg hn
  have wl : ∀ (d : G) (v : Word) (n : Nat), n ≠ 0 → (u.write d v n).g r = u.g r := by
    intro d v n hn; unfold St.write; rw [if_neg hn]
  have alu : ∀ (o : Alu) (d : G) (v : Word), (r ∉ if o.latency = 0 then [d] else []) →
      (u.write d v o.latency).g r = u.g r := by
    intro o d v hn
    by_cases e : o.latency = 0
    · rw [if_pos e] at hn; rw [e]; exact w0 d v (by simpa using hn)
    · exact wl d v _ e
  cases op with
  | alu o d => exact alu o d _ h
  | alui o d => exact alu o d _ h
  | aluT o d => exact alu o d _ h
  | mvc c d x => simp only [exec]; split <;> first | exact w0 _ _ (by simpa [directOf] using h) | rfl
  | mvci c d x => simp only [exec]; split <;> first | exact w0 _ _ (by simpa [directOf] using h) | rfl
  | aluc c o d x y => simp only [exec]; split <;> first | exact w0 _ _ (by simpa [directOf] using h) | rfl
  | aluci c o d x x => simp only [exec]; split <;> first | exact w0 _ _ (by simpa [directOf] using h) | rfl
  | jmpc c d => simp only [exec]; split <;> rfl
  | jsr d => simp only [exec]; split <;> rfl
  | rts => simp only [exec]; split <;> rfl
  | setLoop x => simp only [exec]; split <;> rfl
  | loopEnd d => simp only [exec]; repeat' split
                 all_goals rfl
  | _ => first
    | rfl
    | exact w0 _ _ (by simpa [directOf] using h)
    | exact wl _ _ 3 (by omega)

omit [Vspa.Backend.Own] in
/-- A register that a bundle does not write keeps its value. -/
theorem bundle_keep {s : Backend.St} {b : List Op} {pd : List (G × Nat)} (h : Among s.pending pd) {r : G}
    (hr : r ∉ wrOf pd b) : (b.foldl (exec s) (age s)).g r = s.g r := by
  unfold wrOf at hr
  rw [List.mem_append, not_or] at hr
  have h1 : ∀ (b : List Op) (u : Backend.St), r ∉ b.flatMap directOf → (b.foldl (exec s) u).g r = u.g r := by
    intro b
    induction b with
    | nil => intro u _; rfl
    | cons op b ih =>
      intro u hn
      rw [List.flatMap_cons, List.mem_append, not_or] at hn
      rw [List.foldl_cons, ih _ hn.2]; exact exec_keep s u op r hn.1
  rw [h1 b _ hr.1]
  refine land_keep r _ _ fun x hx e => hr.2 ?_
  obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
  exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨h x hx1, hx2⟩, e⟩

/-! ## The text is the packed program -/

/-- A text with its bundles as the proofs see them. -/
structure Txt where
  P : Vspa.Machine.Full.Prog
  sg : Vspa.Machine.Full.Seg
  /-- The number of bundles. -/
  n : Nat
  /-- The address of each in the packed program, and behind the last. -/
  ad : Nat → Nat
  /-- The ops of each, without `nop`s. -/
  bun : Nat → List Op
  /-- The register writes that may be in flight before it. -/
  pd : Nat → List (G × Nat)

variable (T : Txt)

/-- A bundle without a jump. -/
structure Txt.Plain (i : Nat) : Prop where
  lt : i < T.n
  straight : ∀ op ∈ T.bun i, straight op = true
  code : T.sg.p.code[i]? = some []
  ops : matchL (T.bun i) (T.sg.ext[i]?.getD []) = true
  clash : clashFree (agePd (T.pd i)) (T.bun i) = true
  /-- A `jmp gR` in the next bundle reads `gR` a bundle early. -/
  early : ∀ r, i + 1 < T.n → T.bun (i + 1) = [.jmpR r] → r ∉ wrOf (T.pd i) (T.bun i)

/-- A jump at `i` may go to `j`: a `jmp gR` there reads `gR` a bundle early. -/
def Txt.To (i j : Nat) : Prop := ∀ r, T.bun j = [.jmpR r] → r ∉ wrOf (T.pd (i + 2)) (T.bun (i + 2))

/-- The decoded jump of the bundle `i`. -/
inductive Txt.Jump (I : Image) (i : Nat) : Op → Prop
  | jmp {t j : Nat} (hj : j < T.n) (ha : T.ad j = t) (hc : T.sg.p.code[i]? = some [])
      (hx : T.sg.ext[i]?.getD [] = [.jmp none (.loc 0 j)]) (to : T.To i j) : Txt.Jump I i (.jmp t)
  | jmpc {c : Cond} {t j : Nat} (hj : j < T.n) (ha : T.ad j = t) (hc : T.sg.p.code[i]? = some [])
      (hx : T.sg.ext[i]?.getD [] = [.jmp (some c) (.loc 0 j)]) (to : T.To i j) : Txt.Jump I i (.jmpc c t)
  | jmpR {r : G} (hc : T.sg.p.code[i]? = some []) (hx : T.sg.ext[i]?.getD [] = [.jmpR (gR r)])
      (to : ∀ j, j < T.n → T.To i j) : Txt.Jump I i (.jmpR r)
  | rts (hc : T.sg.p.code[i]? = some [.rts]) (hx : T.sg.ext[i]?.getD [] = []) : Txt.Jump I i .rts
  | call {k : Ker} {ks e : Nat} (hc : T.sg.p.code[i]? = some []) (hx : T.sg.ext[i]?.getD [] = [.jsr (.loc ks e)])
      (hk : T.P.segs[ks]? = some (Vspa.Machine.Full.kernelSeg (I.prog k)))
      (he : (I.prog k).labels.lookup k.spec.entry = some e) (h1 : T.bun (i + 1) = []) (h2 : T.bun (i + 2) = [])
      (h3 : i + 3 < T.n) (hr : ∀ r, T.bun (i + 3) ≠ [.jmpR r]) : Txt.Jump I i (.jsrExt k.sym)
  /-- A call of another routine. No run that the theorems speak of gets there. -/
  | other {n : String} (hn : ∀ k : Ker, n ≠ k.sym) : Txt.Jump I i (.jsrExt n)

/-- A bundle with a jump, and its delay bundles. -/
structure Txt.Ctl (I : Image) (i : Nat) (c : Op) : Prop where
  bun : T.bun i = [c]
  d1 : T.Plain (i + 1)
  d2 : T.Plain (i + 2)
  /-- All writes land in the delay bundles. -/
  lands : aft (T.pd (i + 2)) (T.bun (i + 2)) = []
  jump : T.Jump I i c

/-- The bundle `i` of a hardware loop from `b` to `e`. `bs`: its ops but for the mark of the loop's end, which is the jump back
of the scalar machine. -/
structure Txt.InBody (b e i : Nat) (bs : List Op) : Prop where
  bun : T.bun i = bs ++ if i = e then [.loopEnd (T.ad b)] else []
  straight : ∀ op ∈ bs, straight op = true
  code : T.sg.p.code[i]? = some (marks (i == b) (i == e))
  ops : matchL bs (T.sg.ext[i]?.getD []) = true
  clash : clashFree (agePd (T.pd i)) bs = true
  early : ∀ r, i + 1 < T.n → T.bun (i + 1) = [.jmpR r] → r ∉ wrOf (T.pd i) bs

/-- A hardware loop of the text, its first and its last bundle. -/
structure Txt.Loop (b e : Nat) : Prop where
  look : T.sg.p.loopEnd.lookup b = some e
  le : b ≤ e
  lt : e < T.n
  body : ∀ i, b ≤ i → i ≤ e → ∃ bs, T.InBody b e i bs
  /-- All writes land in a round. -/
  lands : aft (T.pd e) (T.bun e) = []

/-- A `set.loop`, an empty bundle, and the loop. -/
structure Txt.Cnt (i : Nat) (r : G) : Prop where
  bun : T.bun i = [.setLoop r]
  code : T.sg.p.code[i]? = some [.setLoop (.reg (gR r))]
  ops : T.sg.ext[i]?.getD [] = []
  plain : T.Plain (i + 1)
  gap : T.bun (i + 1) = []
  loop : ∃ e, T.Loop (i + 2) e

/-- **The text `T` is the packed program `pb` with the kernels `I`.** -/
structure Img (pb : PProg) (I : Image) : Prop where
  seg : T.P.segs[0]? = some T.sg
  at_ : ∀ i, i < T.n → ∃ b, pb.bundle (T.ad i) = some b ∧ b.filter notNop = T.bun i
  only : ∀ x b, pb.bundle x = some b → ∃ i, i < T.n ∧ T.ad i = x
  out : pb.bundle (T.ad T.n) = none
  inj : ∀ i j, i < T.n → j < T.n → T.ad i = T.ad j → i = j
  next : ∀ i, i < T.n → pb.next (T.ad i) = T.ad (i + 1)
  find : ∀ i, i < T.n → T.P.find (T.ad i) = some (.loc 0 i)
  flow : ∀ i, i + 1 < T.n → ∀ x ∈ aft (T.pd i) (T.bun i), x ∈ T.pd (i + 1)
  kind : ∀ i, i < T.n → (T.Plain i ∨ ∃ c, T.Ctl I i c) ∨ (∃ r, T.Cnt i r) ∨ ∃ b e, T.Loop b e ∧ b ≤ i ∧ i ≤ e

/-! ## The match of the states between two bundles -/

/-- `s` at the text's bundle `i`, but for a jump on its way. `base`: C's return address `ret` and the
return stack below it. -/
structure At (base : List Nat) (F : FSt) (s : Backend.St) (i : Nat) : Prop where
  lt : i < T.n
  seg : F.seg = 0
  pc : F.m.pc = i
  spc : s.pc = T.ad i
  trap : s.trap = false
  data : Match s F
  core : Core (nl F.m)
  out : F.out = none
  halted : F.halted = false
  mhalted : F.m.halted = false
  below : F.below = base.length
  rs : F.rs = []
  among : Among s.pending (T.pd i)
  early : ∀ r, T.bun i = [.jmpR r] → F.gPrev[r.val]! = s.g r

/-- No jump on its way, and no hardware loop. -/
structure Idle (base : List Nat) (F : FSt) (s : Backend.St) : Prop where
  sj : s.jump = none
  fj : F.jump = none
  mj : F.m.jump = none
  rs : s.rs = base
  lc : s.lc = 0
  fl : F.m.loops = []

/-- Between a `set.loop` and its loop (`gap`), or in the loop with `s.lc` rounds to go. Before its first bundle the loop
has not begun for the kernel machine. -/
inductive InL (base : List Nat) (F : FSt) (s : Backend.St) (i : Nat) : Prop
  | gap (e : Nat) (L : T.Loop (i + 1) e) (hp : T.Plain i) (hb : T.bun i = []) (sj : s.jump = none) (fj : F.jump = none)
      (mj : F.m.jump = none) (rs : s.rs = base) (h1 : 1 ≤ s.lc) (h2 : s.lc ≤ 65536) (hl : F.m.loops = [])
      (hc : F.m.loopCnt = some s.lc)
  | body (b e : Nat) (L : T.Loop b e) (lo : b ≤ i) (hi : i ≤ e) (sj : s.jump = none) (fj : F.jump = none)
      (mj : F.m.jump = none) (rs : s.rs = base) (h1 : 1 ≤ s.lc) (h2 : s.lc ≤ 65536)
      (hl : F.m.loops = [⟨b, e, s.lc⟩] ∨ F.m.pc = b ∧ F.m.loops = [] ∧ F.m.loopCnt = some s.lc)

/-- A jump on its way, before the last (`k = 0`) or the first (`k = 1`) of its delay bundles. -/
inductive Way (I : Image) (ret : Nat) (rest : List Nat) (F : FSt) (s : Backend.St) (i : Nat) : Prop
  | jmp (k j c : Nat) (op : Op) (hk : i + k = c + 2) (h1 : k ≤ 1) (hc : T.Ctl I c op) (hj : j < T.n) (to : T.To c j)
      (sj : s.jump = some (k + 1, T.ad j)) (fj : F.jump = some (k, .loc 0 j)) (mj : F.m.jump = none)
      (rs : s.rs = ret :: rest) (lc : s.lc = 0) (fl : F.m.loops = [])
  | ret (k c : Nat) (op : Op) (hk : i + k = c + 2) (h1 : k ≤ 1) (hc : T.Ctl I c op)
      (sj : s.jump = some (k + 1, ret)) (fj : F.jump = none) (mj : F.m.jump = some (k, none))
      (rs : s.rs = rest) (lc : s.lc = 0) (fl : F.m.loops = [])

/-- The program has returned to C. -/
structure Fin (ret : Nat) (rest : List Nat) (F : FSt) (s : Backend.St) : Prop where
  halted : F.halted = true
  out : F.out = none
  data : Match s F
  core : Core F.m
  pc : s.pc = ret
  rs : s.rs = rest
  jump : s.jump = none
  trap : s.trap = false
  /-- Every write has landed. -/
  pend : s.pending = []
  fj : F.jump = none
  mj : F.m.jump = none

/-- The run has left the program other than by its return to C, or is about to (`out`); it has trapped, or will at the end of
a loop that it did not enter by its `set.loop` (`doom`). -/
inductive Lost (pb : PProg) (base : List Nat) (s : Backend.St) : Prop
  | out (trap : s.trap = false) (rs : s.rs = base) (way : (s.jump = none ∧ pb.bundle s.pc = none) ∨
      ∃ i k x, k ≤ 1 ∧ T.Plain i ∧ (k = 1 → T.Plain (i + 1)) ∧ s.pc = T.ad i ∧ s.jump = some (k + 1, x) ∧ pb.bundle x = none)
  | trap (h : s.trap = true)
  | doom (b e i : Nat) (L : T.Loop b e) (lo : b ≤ i) (hi : i ≤ e) (trap : s.trap = false) (pc : s.pc = T.ad i)
      (jump : s.jump = none) (lc : s.lc = 0)

/-! ## The scalar machine -/

variable {T}

omit [Vspa.Backend.Own] in
/-- A straight bundle leaves the control state alone. -/
theorem straight_ctl {b : List Op} (h : ∀ op ∈ b, straight op = true) (s : Backend.St) :
    (stepB s b).pc = s.pc ∧ (stepB s b).jump = s.jump ∧ (stepB s b).rs = s.rs ∧ (stepB s b).trap = s.trap ∧ (stepB s b).lc = s.lc := by
  have := stepB_setC s b h s.pc s.jump s.rs s.trap s.lc
  rw [show setC s s.pc s.jump s.rs s.trap s.lc = s from rfl] at this
  rw [this]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

omit [Vspa.Backend.Own] in
/-- `oneP` on a bundle, `nop`s aside. -/
theorem oneP_eq {pb : PProg} {s : Backend.St} {b : List Op} (ht : s.trap = false) (hb : pb.bundle s.pc = some b) :
    oneP pb s = advanceP pb.next (match s.jump with
      | some j => { stepB { s with jump := none } (b.filter notNop) with jump := some j }
      | none => stepB { s with jump := none } (b.filter notNop)) := by
  unfold oneP
  rw [if_neg (by simp [ht]), hb]
  simp only [stepB_nops]
  cases s.jump <;> rfl

omit [Vspa.Backend.Own] in
theorem adv_none {nx : Nat → Nat} {s : Backend.St} (h : s.jump = none) :
    advanceP nx s = { s with pc := nx s.pc, jump := none } := by unfold advanceP; rw [h]

omit [Vspa.Backend.Own] in
theorem adv_last {nx : Nat → Nat} {s : Backend.St} {x : Nat} (h : s.jump = some (1, x)) :
    advanceP nx s = { s with pc := x, jump := none } := by unfold advanceP; rw [h]; rfl

omit [Vspa.Backend.Own] in
theorem adv_more {nx : Nat → Nat} {s : Backend.St} {k x : Nat} (h : s.jump = some (k + 2, x)) :
    advanceP nx s = { s with pc := nx s.pc, jump := some (k + 1, x) } := by unfold advanceP; rw [h]; rfl

/-- `oneP` on a straight bundle. -/
theorem oneP_plain {pb : PProg} {I : Image} (M : Img T pb I) {s : Backend.St} {i : Nat} (h : T.Plain i)
    (ht : s.trap = false) (hpc : s.pc = T.ad i) :
    ∃ p j, oneP pb s = { stepB { s with jump := none } (T.bun i) with pc := p, jump := j } ∧
      (oneP pb s).rs = s.rs ∧ (oneP pb s).trap = false ∧ (oneP pb s).lc = s.lc ∧
      ((s.jump = none ∧ p = T.ad (i + 1) ∧ j = none) ∨ (∃ k x, s.jump = some (k + 2, x) ∧ p = T.ad (i + 1) ∧ j = some (k + 1, x)) ∨
        (∃ x, s.jump = some (1, x) ∧ p = x ∧ j = none) ∨ (∃ x, s.jump = some (0, x))) := by
  obtain ⟨b, hb, hf⟩ := M.at_ i h.lt
  rw [← hpc] at hb
  obtain ⟨c1, c2, c3, c4, c5⟩ := straight_ctl h.straight { s with jump := none }
  have hn := M.next i h.lt
  rw [oneP_eq ht hb, hf]
  rcases hj : s.jump with _ | ⟨_ | _ | k, x⟩
  · dsimp only
    rw [adv_none c2, c1]
    exact ⟨T.ad (i + 1), none, by rw [← hn, ← hpc], c3, c4.trans ht, c5, .inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨_, _, rfl, c3, c4.trans ht, c5, .inr (.inr (.inr ⟨x, rfl⟩))⟩
  · dsimp only
    rw [adv_last rfl]
    exact ⟨x, none, rfl, c3, c4.trans ht, c5, .inr (.inr (.inl ⟨x, rfl, rfl, rfl⟩))⟩
  · dsimp only
    rw [adv_more rfl]
    refine ⟨T.ad (i + 1), some (k + 1, x), ?_, c3, c4.trans ht, c5, .inr (.inl ⟨k, x, rfl, rfl, rfl⟩)⟩
    dsimp only; rw [c1, ← hn, ← hpc]

/-- `oneP` on a jump bundle. -/
theorem oneP_ctl' {pb : PProg} {I : Image} (M : Img T pb I) {s : Backend.St} {i : Nat} {c : Op} (h : T.Ctl I i c)
    (hi : i < T.n) (ht : s.trap = false) (hpc : s.pc = T.ad i) (hj : s.jump = none) :
    oneP pb s = advanceP pb.next (exec s (age s) c) := by
  obtain ⟨b, hb, hf⟩ := M.at_ i hi
  rw [← hpc] at hb
  have e : { s with jump := none } = s := by rw [← hj]
  rw [oneP_eq ht hb, hf, hj, h.bun]
  dsimp only
  rw [e]; rfl

/-- `oneP` on a bundle of a loop. -/
theorem oneP_body {pb : PProg} {I : Image} (M : Img T pb I) {s : Backend.St} {b e i : Nat} {bs : List Op} (L : T.Loop b e) (hi : i ≤ e)
    (h : T.InBody b e i bs) (ht : s.trap = false) (hpc : s.pc = T.ad i) (hj : s.jump = none) :
    oneP pb s = if i = e then
        (if s.lc = 0 then { stepB s bs with pc := T.ad (i + 1), trap := true }
         else if s.lc = 1 then { stepB s bs with pc := T.ad (i + 1), lc := 0 }
         else { stepB s bs with pc := T.ad b, lc := s.lc - 1 })
      else { stepB s bs with pc := T.ad (i + 1) } := by
  have hlt : i < T.n := Nat.lt_of_le_of_lt hi L.lt
  obtain ⟨u, hb, hf⟩ := M.at_ i hlt
  rw [← hpc] at hb
  have hn := M.next i hlt
  rw [← hpc] at hn
  have e0 : { s with jump := none } = s := by rw [← hj]
  obtain ⟨c1, c2, c3, c4, c5⟩ := straight_ctl h.straight s
  rw [oneP_eq ht hb, hf, hj, e0, h.bun]
  dsimp only
  by_cases he : i = e
  · rw [if_pos he, if_pos he]
    have : stepB s (bs ++ [.loopEnd (T.ad b)]) = exec s (stepB s bs) (.loopEnd (T.ad b)) := by
      unfold stepB; rw [List.foldl_append]; rfl
    rw [this]
    simp only [exec]
    split
    · rw [adv_none (by exact c2.trans hj)]
      dsimp only; rw [c1, hn, ← hj, ← c2]
    · split
      · rw [adv_none (by exact c2.trans hj)]
        dsimp only; rw [c1, hn, ← hj, ← c2]
      · rw [adv_last rfl]
        dsimp only; rw [← hj, ← c2]
  · rw [if_neg he, if_neg he, List.append_nil, adv_none (c2.trans hj), c1, hn, ← hj, ← c2]

theorem Lost.step {pb : PProg} {I : Image} (M : Img T pb I) {base : List Nat} {s : Backend.St} (h : Lost T pb base s) :
    Lost T pb base (oneP pb s) := by
  cases h with
  | trap h => exact .trap (by unfold oneP; rw [if_pos h]; exact h)
  | doom b e i L lo hi trap pc jump lc =>
    obtain ⟨bs, hb⟩ := L.body i lo hi
    obtain ⟨c1, c2, c3, c4, c5⟩ := straight_ctl hb.straight s
    rw [oneP_body M L hi hb trap pc jump]
    by_cases he : i = e
    · rw [if_pos he, if_pos lc]; exact .trap rfl
    · rw [if_neg he]
      exact .doom b e (i + 1) L (by omega) (by omega) (c4.trans trap) rfl (c2.trans jump) (c5.trans lc)
  | out trap rs way =>
    rcases way with ⟨h1, h2⟩ | ⟨i, k, x, hk, hp, hp', hpc, hj, hx⟩
    · have : oneP pb s = s := by unfold oneP; rw [if_neg (by simp [trap]), h2]
      rw [this]; exact .out trap rs (.inl ⟨h1, h2⟩)
    · obtain ⟨p, j, e, e1, e2, -, e3⟩ := oneP_plain M hp trap hpc
      refine .out e2 (e1.trans rs) ?_
      rw [e]
      rcases e3 with ⟨a, -⟩ | ⟨k', x', a, b, c⟩ | ⟨x', a, b, c⟩ | ⟨x', a⟩ <;> rw [hj] at a <;>
        simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at a
      · obtain ⟨a1, rfl⟩ := a
        obtain rfl : k = 1 := by omega
        obtain rfl : k' = 0 := by omega
        exact .inr ⟨i + 1, 0, x, by omega, hp' rfl, fun h => absurd h (by decide), b, c, hx⟩
      · obtain ⟨a1, rfl⟩ := a
        exact .inl ⟨c, by rw [b]; exact hx⟩
      · exact a.1.elim

/-- The packed program is at a call of the routine `nm`. -/
structure AtJsr (pb : PProg) (s : Backend.St) (nm : String) : Prop where
  room : s.rs.length < 16
  trap : s.trap = false
  jump : s.jump = none
  call : ∃ b, pb.bundle s.pc = some b ∧ b.filter notNop = [.jsrExt nm]

theorem _root_.Vspa.Pack.PackedMachine.AtCall.jsr {pb : PProg} {s : Backend.St} {k : Ker} (h : AtCall pb s k) : AtJsr pb s k.sym :=
  ⟨h.room, h.trap, h.jump, h.call⟩

/-- What the run is for: a call of a routine outside the text, or the return to C. -/
def Goal' (pb : PProg) (base : List Nat) (s : Backend.St) : Prop :=
  (∃ nm, AtJsr pb s nm) ∨ (StoppedP pb s ∧ s.rs ≠ base)

omit [Vspa.Backend.Own] in
/-- No bundle of a loop calls. -/
theorem Txt.InBody.noCall {b e i : Nat} {bs : List Op} (h : T.InBody b e i bs) (n : String) : T.bun i ≠ [.jsrExt n] := by
  intro hb
  rw [h.bun] at hb
  cases bs with
  | nil => split at hb <;> simp at hb
  | cons o l =>
    have := h.straight o (List.mem_cons_self ..)
    rw [List.cons_append] at hb
    injection hb with h1 _
    subst h1; cases this

omit [Vspa.Backend.Own] in
theorem Txt.InBody.noJmpR {b e i : Nat} {bs : List Op} (h : T.InBody b e i bs) (r : G) : T.bun i ≠ [.jmpR r] := by
  intro hb
  rw [h.bun] at hb
  cases bs with
  | nil => split at hb <;> simp at hb
  | cons o l =>
    have := h.straight o (List.mem_cons_self ..)
    rw [List.cons_append] at hb
    injection hb with h1 _
    subst h1; cases this

theorem Lost.never {pb : PProg} {I : Image} (M : Img T pb I) {base : List Nat} : ∀ (n : Nat) (s : Backend.St),
    Lost T pb base s → ¬ Goal' pb base (iter pb n s)
  | 0, s, h => by
    cases h with
    | trap h =>
      rintro (⟨k, hc⟩ | ⟨h2, -⟩)
      · have : s.trap = false := hc.trap; rw [h] at this; cases this
      · have : s.trap = false := h2.1; rw [h] at this; cases this
    | doom b e i L lo hi trap pc jump lc =>
      obtain ⟨bs, hb⟩ := L.body i lo hi
      obtain ⟨u, hu, hf⟩ := M.at_ i (Nat.lt_of_le_of_lt hi L.lt)
      rintro (⟨k, hc⟩ | ⟨h2, -⟩)
      · obtain ⟨w, hw, hx⟩ := hc.call
        have hw : pb.bundle s.pc = some w := hw
        rw [pc, hu] at hw; cases hw
        exact hb.noCall k (hf.symm.trans hx)
      · have h2 : pb.bundle s.pc = none := h2.2
        rw [pc, hu] at h2; cases h2
    | out trap rs way =>
      rintro (⟨k, hc⟩ | ⟨-, h2⟩)
      · obtain ⟨b, hb, -⟩ := hc.call
        have hb : pb.bundle s.pc = some b := hb
        rcases way with ⟨-, h2⟩ | ⟨i, k, x, -, -, -, -, hj, -⟩
        · rw [h2] at hb; cases hb
        · have : s.jump = none := hc.jump; rw [hj] at this; cases this
      · exact h2 rs
  | n + 1, s, h => by rw [iter]; exact Lost.never M n _ (h.step M)

/-! ## One bundle of the text -/

/-- `Full.step` goes on from `F` to `F'`. -/
def Goes (P : Vspa.Machine.Full.Prog) (F F' : FSt) : Prop :=
  F.halted = false ∧ F.out = none ∧ Vspa.Machine.Full.step P F = .ok F'

omit [Vspa.Backend.Own] in
theorem after_ctl (r : Bool) (F : FSt) : (after r F).seg = F.seg ∧ (after r F).rs = F.rs ∧
    (after r F).below = F.below ∧ (after r F).jump = F.jump ∧ (after r F).out = F.out ∧ (after r F).halted = F.halted ∧
    (after r F).gPrev = F.m.g := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ageFlags_ctl F
  exact ⟨h1, h2, h3, h4, h5, h6, rfl⟩

omit [Vspa.Backend.Own] in
/-- Matching is about data only. -/
theorem _root_.Vspa.Backend.FullStep.Match.ctl {s s' : Backend.St} {t t' : FSt} (h : Match s t)
    (hs : s' = { s with pc := s'.pc, jump := s'.jump, rs := s'.rs, trap := s'.trap })
    (ha : t'.m.a = t.m.a) (hg : t'.m.g = t.m.g) (hd : t'.m.dmem = t.m.dmem) (hl : t'.m.sload = t.m.sload)
    (hi : t'.m.inflight = t.m.inflight) (h1 : t'.sp = t.sp) (h2 : t'.flags = t.flags) (h3 : t'.flagsP = t.flagsP) :
    Match s' t' := by
  rw [hs]
  exact ⟨⟨by rw [ha]; exact h.regs.a_size, by rw [hg]; exact h.regs.g_size, by rw [ha]; exact h.regs.a,
    by rw [hg]; exact h.regs.g, by unfold Vspa.Machine.St.memWord; rw [hd]; exact h.regs.mem⟩,
    by rw [hl]; exact h.pend, by rw [hi]; exact h.flying, h1.trans h.sp, h2.trans h.flags, h3.trans h.flagsP⟩

omit [Vspa.Backend.Own] in
theorem _root_.Vspa.Backend.FullStep.Core.pc {m : MSt} (h : Core m) (p : Nat) (b : Bool) : Core { m with pc := p, halted := b } :=
  ⟨h.a_size, h.g_size, h.snaps_size, h.loops, h.fault, h.vra_size, h.vraU_size,
    ⟨h.ready.ops, h.ready.mode_size, h.ready.sign1, h.ready.sign2, h.ready.sprec_size⟩, h.modes⟩

/-- What a bundle without a jump of its own leaves, before the jump on its way is looked at. -/
theorem plain_ok {pb : PProg} {I : Image} (M : Img T pb I) {base : List Nat} {F : FSt} {s : Backend.St} {i : Nat}
    (h : At T base F s i) (hc : Core F.m) (hp : T.Plain i) :
    ∃ t, Vspa.Machine.Full.step T.P F = Vspa.Machine.Full.control F t ∧
      Match (stepB { s with jump := none } (T.bun i)) t ∧ Core t.m ∧ XFrame (after false F) t ∧
      Among (stepB { s with jump := none } (T.bun i)).pending (aft (T.pd i) (T.bun i)) ∧
      ∀ r, r ∉ wrOf (T.pd i) (T.bun i) → t.gPrev[r.val]! = (stepB { s with jump := none } (T.bun i)).g r := by
  have hm : Match { s with jump := none } F := h.data.ctl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨t, h1, h2, h3, h4, h5⟩ := step_straight T.P T.sg (T.bun i) _ (agePd (T.pd i)) (by rw [h.seg]; exact M.seg)
    (by rw [h.pc]; exact hp.code) rfl (by rw [h.pc]; exact hp.ops) hm hc
    (age_among (s := { s with jump := none }) h.among) hp.clash
  refine ⟨t, h1, h2, h3, h4, h5, fun r hr => ?_⟩
  rw [h4.gPrev, (after_ctl false F).2.2.2.2.2.2, h.data.regs.g r]
  exact (bundle_keep (s := { s with jump := none }) h.among hr).symm

omit [Vspa.Backend.Own] in
/-- The match after a bundle, at the bundle `j` where control goes. -/
theorem At.mk' {base : List Nat} {D s' : Backend.St} {t F' : FSt} {j : Nat} (hj : j < T.n) (hm : Match D t) (hc : Core (nl t.m))
    (ht : s'.trap = false) (e : s' = { D with pc := T.ad j, jump := s'.jump, rs := s'.rs, trap := s'.trap })
    (hh : t.m.halted = false) (ha : F'.m = { t.m with pc := j }) (h1 : F'.seg = 0) (h2 : F'.sp = t.sp) (h3 : F'.flags = t.flags)
    (h4 : F'.flagsP = t.flagsP) (h5 : F'.out = none) (h6 : F'.halted = false) (h7 : F'.below = base.length)
    (h8 : F'.rs = []) (hp : Among D.pending (T.pd j)) (hg : ∀ r, T.bun j = [.jmpR r] → F'.gPrev[r.val]! = D.g r) :
    At T base F' s' j where
  lt := hj
  seg := h1
  pc := by rw [ha]
  spc := by rw [e]
  trap := ht
  data := hm.ctl (by rw [e]) (by rw [ha]) (by rw [ha]) (by rw [ha]) (by rw [ha]) (by rw [ha]) h2 h3 h4
  core := by rw [ha]; exact hc.pc _ t.m.halted
  out := h5
  halted := h6
  mhalted := by rw [ha]; exact hh
  below := h7
  rs := h8
  among := by rw [e]; exact hp
  early := by rw [e]; exact hg

omit [Vspa.Backend.Own] in
theorem idle_pc (r : Bool) (m : MSt) (h : ∀ x, m.jump ≠ some (0, some x)) : (idle r m).pc = m.pc + 1 := by
  show (match m.jump with | some (0, some x) => x | _ => m.pc + 1) = _
  rcases hj : m.jump with _ | ⟨_ | k, _ | x⟩ <;> first | rfl | exact absurd hj (h x)

omit [Vspa.Backend.Own] in
theorem idle_jump (r : Bool) (m : MSt) : (idle r m).jump =
    if r then some (1, none) else match m.jump with | some (n + 1, x) => some (n, x) | _ => none := rfl

omit [Vspa.Backend.Own] in
theorem idle_halted (r : Bool) (m : MSt) : (idle r m).halted = match m.jump with | some (0, none) => true | _ => false := rfl

theorem not_plain_ctl {I : Image} {i : Nat} {c : Op} (h : T.Plain i) (h' : T.Ctl I i c) : False := by
  have := h.straight c (by rw [h'.bun]; exact List.mem_singleton.mpr rfl)
  cases h'.jump <;> cases this

/-- One bundle outside the loops that is no kernel's call. -/
theorem step_out {pb : PProg} {I : Image} (M : Img T pb I) {ret : Nat} {rest : List Nat}
    {F : FSt} {s : Backend.St} {i : Nat} (h : At T (ret :: rest) F s i)
    (hk : T.Plain i ∨ ∃ c, T.Ctl I i c) (w : Idle (ret :: rest) F s ∨ Way (T := T) I ret rest F s i) (hnc : ∀ n, T.bun i ≠ [.jsrExt n]) :
    Lost T pb (ret :: rest) (oneP pb s) ∨ ∃ F', Goes T.P F F' ∧
      (Fin ret rest F' (oneP pb s) ∨ ∃ i', At T (ret :: rest) F' (oneP pb s) i' ∧
        (Idle (ret :: rest) F' (oneP pb s) ∨ Way (T := T) I ret rest F' (oneP pb s) i')) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := after_ctl false F
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := after_ctl true F
  have hfl : F.m.loops = [] := by
    rcases w with w | w
    · exact w.fl
    · cases w <;> assumption
  have hlc : s.lc = 0 := by
    rcases w with w | w
    · exact w.lc
    · cases w <;> assumption
  have hco : Core F.m := by have := h.core; rwa [nl_eq hfl] at this
  rcases hk with hp | ⟨c, hc⟩
  · -- no jump of its own
    obtain ⟨t, k1, k2, k3, k4, k5, k6⟩ := plain_ok M h hco hp
    obtain ⟨p, j, e, e1, e2, e4, e3⟩ := oneP_plain M hp h.trap h.spc
    have hseg : t.seg = 0 := k4.seg.trans (a1.trans h.seg)
    have hrs : t.rs = [] := k4.rs.trans (a2.trans h.rs)
    have hbl : t.below = (ret :: rest).length := k4.below.trans (a3.trans h.below)
    have hout : t.out = none := k4.out.trans (a5.trans h.out)
    have hhal : t.halted = false := k4.halted.trans (a6.trans h.halted)
    have hjmp : t.jump = F.jump := k4.jump.trans a4
    have hmj : t.m.jump = (idle false F.m).jump := k4.m.jump
    have hmh : t.m.halted = (idle false F.m).halted := k4.m.halted
    have hmp : t.m.pc = (idle false F.m).pc := k4.m.pc
    have hlp : t.m.loops = [] := k3.loops
    rcases w with w | w
    · -- on to the next bundle
      have hj' : p = T.ad (i + 1) ∧ j = none := by
        rcases e3 with ⟨-, a, b⟩ | ⟨k, x, a, -⟩ | ⟨x, a, -⟩ | ⟨x, a⟩
        · exact ⟨a, b⟩
        all_goals rw [w.sj] at a; cases a
      obtain ⟨rfl, rfl⟩ := hj'
      by_cases hn : i + 1 < T.n
      · right
        rw [idle_halted, w.mj] at hmh
        rw [idle_jump, w.mj] at hmj
        rw [idle_pc _ _ (by rw [w.mj]; intro x h; cases h), h.pc] at hmp
        refine ⟨t, ⟨h.halted, h.out, ?_⟩, .inr ⟨i + 1, ?_, .inl ?_⟩⟩
        · rw [k1]; unfold Vspa.Machine.Full.control; rw [w.fj]; simp only [hmh]; rfl
        · refine At.mk' hn k2 k3.nl e2 (by rw [e]) hmh ?_ hseg rfl rfl rfl hout hhal hbl hrs ?_ ?_
          · rw [← hmp]
          · exact fun x hx => M.flow i hn _ (k5 x hx)
          · exact fun r hr => k6 r (hp.early r hn hr)
        · exact ⟨by rw [e], by rw [hjmp, w.fj], hmj, e1.trans w.rs, e4.trans hlc, hlp⟩
      · left
        have : i + 1 = T.n := by have := h.lt; omega
        exact .out e2 (e1.trans w.rs) (.inl ⟨by rw [e], by rw [e, this]; exact M.out⟩)
    · cases w with
      | jmp k j' c op hk hk1 hc hj' to sj fj mj rs _ _ =>
        right
        rw [idle_halted, mj] at hmh
        rw [idle_jump, mj] at hmj
        rw [idle_pc _ _ (by rw [mj]; intro x h; cases h), h.pc] at hmp
        rcases k with _ | k
        · -- control goes to the target
          obtain rfl : i = c + 2 := by omega
          have hpj : p = T.ad j' ∧ j = none := by
            rcases e3 with ⟨a, -⟩ | ⟨k, x, a, -⟩ | ⟨x, a, b, c⟩ | ⟨x, a⟩ <;> rw [sj] at a <;> cases a
            exact ⟨b, c⟩
          obtain ⟨rfl, rfl⟩ := hpj
          refine ⟨{ t with jump := none, seg := 0, m := { t.m with pc := j' } }, ⟨h.halted, h.out, ?_⟩,
            .inr ⟨j', ?_, .inl ?_⟩⟩
          · rw [k1]; unfold Vspa.Machine.Full.control Vspa.Machine.Full.goto; rw [fj]; simp only [hlp]; rfl
          · refine At.mk' hj' k2 k3.nl e2 (by rw [e]) hmh rfl rfl rfl rfl rfl hout hhal hbl hrs ?_ ?_
            · intro x hx
              have := k5 x hx
              rw [hc.lands] at this; cases this
            · exact fun r hr => k6 r (to r hr)
          · exact ⟨by rw [e], rfl, hmj, e1.trans rs, e4.trans hlc, hlp⟩
        · obtain rfl : k = 0 := by omega
          obtain rfl : i = c + 1 := by omega
          have hpj : p = T.ad (c + 1 + 1) ∧ j = some (1, T.ad j') := by
            rcases e3 with ⟨a, -⟩ | ⟨k, x, a, b, c⟩ | ⟨x, a, -⟩ | ⟨x, a⟩ <;> rw [sj] at a <;> cases a
            exact ⟨b, c⟩
          obtain ⟨rfl, rfl⟩ := hpj
          have hn : c + 1 + 1 < T.n := hc.d2.lt
          refine ⟨{ t with jump := some (0, .loc 0 j') }, ⟨h.halted, h.out, ?_⟩, .inr ⟨c + 1 + 1, ?_, .inr ?_⟩⟩
          · rw [k1]; unfold Vspa.Machine.Full.control; rw [fj]; rfl
          · refine At.mk' hn k2 k3.nl e2 (by rw [e]) hmh (by rw [← hmp]) hseg rfl rfl rfl hout hhal hbl hrs ?_ ?_
            · exact fun x hx => M.flow _ hn _ (k5 x hx)
            · exact fun r hr => k6 r (hp.early r hn hr)
          · exact .jmp 0 j' c op rfl (by omega) hc hj' to (by rw [e]) rfl hmj (e1.trans rs) (e4.trans hlc) hlp
      | ret k c op hk hk1 hc sj fj mj rs _ _ =>
        right
        rw [idle_halted, mj] at hmh
        rw [idle_jump, mj] at hmj
        rw [idle_pc _ _ (by rw [mj]; intro x h; cases h), h.pc] at hmp
        rcases k with _ | k
        · -- back to C
          have hpj : p = ret ∧ j = none := by
            rcases e3 with ⟨a, -⟩ | ⟨k, x, a, -⟩ | ⟨x, a, b, c⟩ | ⟨x, a⟩ <;> rw [sj] at a <;> cases a
            exact ⟨b, c⟩
          obtain ⟨rfl, rfl⟩ := hpj
          refine ⟨{ t with halted := true }, ⟨h.halted, h.out, ?_⟩, .inl ?_⟩
          · rw [k1]; unfold Vspa.Machine.Full.control; rw [fj]; simp only [hmh, hrs]; rfl
          · exact ⟨rfl, hout, k2.ctl (by rw [e]) rfl rfl rfl rfl rfl rfl rfl rfl, k3, by rw [e], e1.trans rs, by rw [e], e2, by
              rw [e]; rw [show i = c + 2 by omega, hc.lands] at k5; rw [show i = c + 2 by omega]; exact List.eq_nil_iff_forall_not_mem.mpr fun x hx => (nomatch k5 x hx), hjmp.trans fj, hmj⟩
        · obtain rfl : k = 0 := by omega
          obtain rfl : i = c + 1 := by omega
          have hpj : p = T.ad (c + 1 + 1) ∧ j = some (1, ret) := by
            rcases e3 with ⟨a, -⟩ | ⟨k, x, a, b, c⟩ | ⟨x, a, -⟩ | ⟨x, a⟩ <;> rw [sj] at a <;> cases a
            exact ⟨b, c⟩
          obtain ⟨rfl, rfl⟩ := hpj
          have hn : c + 1 + 1 < T.n := hc.d2.lt
          refine ⟨t, ⟨h.halted, h.out, ?_⟩, .inr ⟨c + 1 + 1, ?_, .inr ?_⟩⟩
          · rw [k1]; unfold Vspa.Machine.Full.control; rw [fj]; simp only [hmh]; rfl
          · refine At.mk' hn k2 k3.nl e2 (by rw [e]) hmh (by rw [← hmp]) hseg rfl rfl rfl hout hhal hbl hrs ?_ ?_
            · exact fun x hx => M.flow _ hn _ (k5 x hx)
            · exact fun r hr => k6 r (hp.early r hn hr)
          · exact .ret 0 c op rfl (by omega) hc (by rw [e]) (by rw [hjmp, fj]) hmj (e1.trans rs) (e4.trans hlc) hlp
  · -- a jump: none is on its way
    have w : Idle (ret :: rest) F s := by
      rcases w with w | w
      · exact w
      · exfalso
        cases w with
        | jmp k j' c' op hk hk1 hc' =>
          rcases k with _ | k
          · obtain rfl : i = c' + 2 := by omega
            exact not_plain_ctl hc'.d2 hc
          · obtain rfl : i = c' + 1 := by omega
            exact not_plain_ctl hc'.d1 hc
        | ret k c' op hk hk1 hc' =>
          rcases k with _ | k
          · obtain rfl : i = c' + 2 := by omega
            exact not_plain_ctl hc'.d2 hc
          · obtain rfl : i = c' + 1 := by omega
            exact not_plain_ctl hc'.d1 hc
    have eo := oneP_ctl' M hc h.lt h.trap h.spc w.sj
    have hn : i + 1 < T.n := hc.d1.lt
    have hnx := M.next i h.lt
    have hsg : T.P.segs[F.seg]? = some T.sg := by rw [h.seg]; exact M.seg
    have hnj : ∀ r, T.bun (i + 1) ≠ [.jmpR r] := fun r hr => by
      have := hc.d1.straight (.jmpR r) (by rw [hr]; exact List.mem_singleton.mpr rfl); cases this
    have ham : Among (age s).pending (T.pd (i + 1)) := fun x hx =>
      M.flow i hn _ (List.mem_append_left _ (age_among h.among x hx))
    have hag : (age s).pc = s.pc ∧ (age s).jump = none ∧ (age s).rs = ret :: rest ∧ (age s).trap = false :=
      ⟨rfl, w.sj, w.rs, h.trap⟩
    obtain ⟨g1, g2, g3, g4⟩ := hag
    have idm := fun r => idle_match h.data hco r ((F.odd.map (· + 1)).filter (· < 3)) F.m.g
    -- the match behind the jump's bundle
    have next : ∀ (r : Bool) (j : Option (Nat × Nat)) (rs' : List Nat) (jF : Option (Nat × Tgt)),
        At T (ret :: rest) { after r F with jump := jF }
          { age s with pc := T.ad (i + 1), jump := j, rs := rs' } (i + 1) := by
      intro r j rs' jF
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := after_ctl r F
      refine At.mk' (D := age s) (t := after r F) hn (idm r).1 (idm r).2.nl g4 rfl ?_ ?_ (c1.trans h.seg) rfl rfl rfl (c5.trans h.out)
        (c6.trans h.halted) (c3.trans h.below) (c2.trans h.rs) ham (fun r hr => absurd hr (hnj r))
      · show (idle r F.m).halted = false
        rw [idle_halted, w.mj]
      · show idle r F.m = { idle r F.m with pc := i + 1 }
        have e1 := idle_pc r F.m (by rw [w.mj]; intro x h; cases h)
        rw [h.pc] at e1
        rw [← e1]
    have ctl : ∀ (r : Bool) (jF : Option (Nat × Tgt)),
        Vspa.Machine.Full.control F { after r F with jump := jF } = .ok { after r F with jump := jF } := by
      intro r jF
      have e2 : (after r F).m.halted = false := by
        show (idle r F.m).halted = false
        rw [idle_halted, w.mj]
      unfold Vspa.Machine.Full.control; rw [w.fj]; simp only [e2]; rfl
    have jstep : ∀ (x : SOp) (jF : Option (Nat × Tgt)), T.sg.p.code[i]? = some [] → T.sg.ext[i]?.getD [] = [x] →
        Vspa.Machine.Full.exec T.P F (after false F) x = .ok { after false F with jump := jF } →
        Vspa.Machine.Full.step T.P F = .ok { after false F with jump := jF } := by
      intro x jF hc hx he
      rw [step_eq T.P F T.sg [x] false hsg (by rw [h.pc]; exact hc) (by rw [h.pc]; exact hx) hfl hco.modes (fun h => nomatch h) ?_]
      · rw [List.foldlM_cons, he]; exact ctl false jF
      · unfold Vspa.Machine.Full.jumpClash
        rw [w.fj, w.mj]
        cases hx : x.isJump <;> simp [hx]
    have mj1 : (after false F).m.jump = none := by
      show (idle false F.m).jump = none; rw [idle_jump, w.mj]; rfl
    cases hc.jump with
    | call => exact absurd hc.bun (hnc _)
    | other => exact absurd hc.bun (hnc _)
    | @jmp t j hj ha hcd hx to =>
      right
      have eo : oneP pb s = { age s with pc := T.ad (i + 1), jump := some (2, T.ad j), rs := ret :: rest } := by
        rw [eo, ← ha]
        show advanceP pb.next { age s with jump := some (3, T.ad j) } = _
        rw [adv_more rfl]; rw [← hnx, ← h.spc, ← g3]; rfl
      refine ⟨_, ⟨h.halted, h.out, jstep _ (some (1, .loc 0 j)) hcd hx rfl⟩, .inr ⟨i + 1, by rw [eo]; exact next _ _ _ _, .inr ?_⟩⟩
      rw [eo]; exact .jmp 1 j i _ rfl (by omega) hc hj to rfl rfl mj1 rfl hlc (idm false).2.loops
    | @jmpc cd t j hj ha hcd hx to =>
      right
      by_cases hh : cd.on s.flags.1 s.flags.2 = true
      · have eo : oneP pb s = { age s with pc := T.ad (i + 1), jump := some (2, T.ad j), rs := ret :: rest } := by
          rw [eo, ← ha]
          simp only [exec, hh, if_true]
          rw [adv_more rfl]; rw [← hnx, ← h.spc, ← g3]; rfl
        refine ⟨_, ⟨h.halted, h.out, jstep _ (some (1, .loc 0 j)) hcd hx ?_⟩, .inr ⟨i + 1, by rw [eo]; exact next _ _ _ _, .inr ?_⟩⟩
        · show Except.ok (if F.holds cd then { after false F with jump := some (1, .loc 0 j) } else after false F) = _
          rw [if_pos (by unfold Vspa.Machine.Full.St.holds; rw [h.data.flags]; exact hh)]
        · rw [eo]; exact .jmp 1 j i _ rfl (by omega) hc hj to rfl rfl mj1 rfl hlc (idm false).2.loops
      · have eo : oneP pb s = { age s with pc := T.ad (i + 1), jump := none, rs := ret :: rest } := by
          rw [eo]
          rw [show exec s (age s) (.jmpc cd t) = age s from if_neg hh, adv_none g2]; rw [← hnx, ← h.spc, ← g3]; rfl
        refine ⟨_, ⟨h.halted, h.out, jstep _ none hcd hx ?_⟩, .inr ⟨i + 1, by rw [eo]; exact next _ _ _ _, .inl ?_⟩⟩
        · show Except.ok (if F.holds cd then { after false F with jump := some (1, .loc 0 j) } else after false F) = _
          rw [if_neg (by unfold Vspa.Machine.Full.St.holds; rw [h.data.flags]; exact hh)]
          rw [show (none : Option (Nat × Tgt)) = (after false F).jump from (a4.trans w.fj).symm]
        · rw [eo]; exact ⟨rfl, rfl, mj1, rfl, hlc, (idm false).2.loops⟩
    | @jmpR r hcd hx to =>
      have eo : oneP pb s = { age s with pc := T.ad (i + 1), jump := some (2, (s.g r).toNat), rs := ret :: rest } := by
        rw [eo]
        show advanceP pb.next { age s with jump := some (3, (s.g r).toNat) } = _
        rw [adv_more rfl]; rw [← hnx, ← h.spc, ← g3]; rfl
      cases hb : pb.bundle (s.g r).toNat with
      | none =>
        left
        rw [eo]
        exact .out g4 rfl (.inr ⟨i + 1, 1, _, by omega, hc.d1, fun _ => hc.d2, rfl, rfl, hb⟩)
      | some b =>
        right
        obtain ⟨j, hj, ha⟩ := M.only _ _ hb
        rw [← ha] at eo
        refine ⟨_, ⟨h.halted, h.out, jstep _ (some (1, .loc 0 j)) hcd hx ?_⟩, .inr ⟨i + 1, by rw [eo]; exact next _ _ _ _, .inr ?_⟩⟩
        · unfold Vspa.Machine.Full.exec
          simp only [gR]
          rw [h.early r hc.bun, ← ha, M.find j hj]; rfl
        · rw [eo]; exact .jmp 1 j i _ rfl (by omega) hc hj (to j hj) rfl rfl mj1 rfl hlc (idm false).2.loops
    | rts hcd hx =>
      right
      have eo : oneP pb s = { age s with pc := T.ad (i + 1), jump := some (2, ret), rs := rest } := by
        rw [eo]
        simp only [exec, w.rs]
        rw [adv_more rfl, ← hnx, ← h.spc]; rfl
      have ej : ({ after true F with jump := none } : FSt) = after true F := by
        rw [show (none : Option (Nat × Tgt)) = (after true F).jump from (b4.trans w.fj).symm]
      refine ⟨{ after true F with jump := none }, ⟨h.halted, h.out, ?_⟩, .inr ⟨i + 1, by rw [eo]; exact next _ _ _ _, .inr ?_⟩⟩
      · rw [step_eq T.P F T.sg [] true hsg (by rw [h.pc]; exact hcd) (by rw [h.pc]; exact hx) hfl hco.modes (fun _ => w.mj) ?_]
        · have := ctl true none
          rw [ej] at this ⊢; exact this
        · unfold Vspa.Machine.Full.jumpClash; rw [w.fj]; simp
      · rw [eo]; exact .ret 1 i _ rfl (by omega) hc rfl rfl (by show (idle true F.m).jump = _; rfl) rfl hlc (idm true).2.loops

/-- What a run may be in the middle of. -/
abbrev Mid (T : Txt) (I : Image) (ret : Nat) (rest : List Nat) (F : FSt) (s : Backend.St) (i : Nat) : Prop :=
  (Idle (ret :: rest) F s ∨ Way (T := T) I ret rest F s i) ∨ InL T (ret :: rest) F s i

omit [Vspa.Backend.Own] in
/-- A round's worth of data is all that a match is about: the counter is not. -/
theorem _root_.Vspa.Backend.FullStep.Match.lc {s : Backend.St} {t : FSt} (h : Match s t) (n : Nat) : Match { s with lc := n } t :=
  ⟨⟨h.regs.a_size, h.regs.g_size, h.regs.a, h.regs.g, h.regs.mem⟩, ⟨h.pend.pos, h.pend.eq⟩, h.flying, h.sp, h.flags, h.flagsP⟩

omit [Vspa.Backend.Own] in
theorem control_none {F t : FSt} (hj : F.jump = none) (hh : t.m.halted = false) : Vspa.Machine.Full.control F t = .ok t := by
  unfold Vspa.Machine.Full.control; rw [hj]; simp only [hh]; rfl

omit [Vspa.Backend.Own] in
theorem idle_rest {m : MSt} (h : m.jump = none) : (idle false m).jump = none ∧ (idle false m).halted = false ∧ (idle false m).pc = m.pc + 1 :=
  ⟨by rw [idle_jump, h]; rfl, by rw [idle_halted, h], idle_pc _ _ (by rw [h]; intro x h; cases h)⟩

/-- **The bundle of a `set.loop`.** -/
theorem step_set {pb : PProg} {I : Image} (M : Img T pb I) {base : List Nat} {F : FSt} {s : Backend.St} {i : Nat} {r : G}
    (h : At T base F s i) (w : Idle base F s) (hc : T.Cnt i r) :
    Lost T pb base (oneP pb s) ∨ ∃ F', Goes T.P F F' ∧ At T base F' (oneP pb s) (i + 1) ∧ InL T base F' (oneP pb s) (i + 1) := by
  obtain ⟨e, L⟩ := hc.loop
  have hco : Core F.m := by have := h.core; rwa [nl_eq w.fl] at this
  obtain ⟨u, hb, hf⟩ := M.at_ i h.lt
  rw [← h.spc] at hb
  have hn := M.next i h.lt
  rw [← h.spc] at hn
  have e0 : { s with jump := none } = s := by rw [← w.sj]
  have eo : oneP pb s = advanceP pb.next (exec s (age s) (.setLoop r)) := by
    rw [oneP_eq h.trap hb, hf, w.sj, e0, hc.bun]; rfl
  by_cases hr : 0 < (s.g r).toNat ∧ (s.g r).toNat ≤ 65536
  · right
    have eo : oneP pb s = { age s with pc := T.ad (i + 1), jump := none, lc := (s.g r).toNat } := by
      rw [eo]; simp only [exec, if_pos hr]
      rw [adv_none (by exact w.sj)]; rw [← hn]; rfl
    obtain ⟨m1, c1⟩ := idle_match h.data hco false ((F.odd.map (· + 1)).filter (· < 3)) F.m.g
    obtain ⟨i1, i2, i3⟩ := idle_rest w.mj
    rw [h.pc] at i3
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := after_ctl false F
    have hg : F.m.reg (gR r) = s.g r := reg_g h.data.regs r
    have hst := step_cnt T.sg.p F.m (gR r) w.mj w.fl (by rw [h.pc]; exact hc.code)
    rw [hg] at hst
    have hs := step_eqM T.P F T.sg [] _ _ (by rw [h.seg]; exact M.seg) (by rw [h.pc]; exact hc.code) (by rw [h.pc]; exact hc.ops)
      hco.modes hst ⟨by unfold Vspa.Machine.Full.jumpClash; rw [w.fj]; simp, by unfold Vspa.Machine.Full.h2lClash; simp,
        by unfold Vspa.Machine.Full.halfAu; simp⟩
    refine ⟨{ after false F with m := { idle false F.m with loopCnt := some (s.g r).toNat } }, ⟨h.halted, h.out, ?_⟩, ?_, ?_⟩
    · rw [hs]; exact control_none w.fj i2
    · rw [eo]
      have hm : Match { age s with lc := (s.g r).toNat } { after false F with m := { idle false F.m with loopCnt := some (s.g r).toNat } } :=
        ⟨⟨m1.regs.a_size, m1.regs.g_size, m1.regs.a, m1.regs.g, m1.regs.mem⟩, ⟨m1.pend.pos, m1.pend.eq⟩, m1.flying, m1.sp, m1.flags, m1.flagsP⟩
      refine At.mk' (j := i + 1) hc.plain.lt hm ?_ h.trap rfl i2 ?_ (a1.trans h.seg) rfl rfl rfl (a5.trans h.out) (a6.trans h.halted)
        (a3.trans h.below) (a2.trans h.rs) ?_ ?_
      · exact ⟨c1.a_size, c1.g_size, c1.snaps_size, rfl, c1.fault, c1.vra_size, c1.vraU_size,
          ⟨c1.ready.ops, c1.ready.mode_size, c1.ready.sign1, c1.ready.sign2, c1.ready.sprec_size⟩, c1.modes⟩
      · rw [← i3]
      · exact fun x hx => M.flow i hc.plain.lt _ (List.mem_append_left _ (age_among h.among x hx))
      · intro q hq; rw [hc.gap] at hq; cases hq
    · rw [eo]
      exact .gap e L hc.plain hc.gap rfl (a4.trans w.fj) i1 w.rs hr.1 hr.2 c1.loops rfl
  · left
    rw [eo]; simp only [exec, if_neg hr]
    refine .trap ?_
    rw [adv_none (by exact w.sj)]

/-- The bundle behind it, which is empty. -/
theorem step_gap {pb : PProg} {I : Image} (M : Img T pb I) {base : List Nat} {F : FSt} {s : Backend.St} {i e : Nat}
    (h : At T base F s i) (L : T.Loop (i + 1) e) (hp : T.Plain i) (hbun : T.bun i = []) (sj : s.jump = none) (fj : F.jump = none)
    (mj : F.m.jump = none) (rs : s.rs = base) (h1 : 1 ≤ s.lc) (h2 : s.lc ≤ 65536) (hl : F.m.loops = [])
    (hcnt : F.m.loopCnt = some s.lc) :
    ∃ F', Goes T.P F F' ∧ At T base F' (oneP pb s) (i + 1) ∧ InL T base F' (oneP pb s) (i + 1) := by
  have hco : Core F.m := by have := h.core; rwa [nl_eq hl] at this
  obtain ⟨u, hb, hf⟩ := M.at_ i h.lt
  rw [← h.spc] at hb
  have hn := M.next i h.lt
  rw [← h.spc] at hn
  have e0 : { s with jump := none } = s := by rw [← sj]
  have eo : oneP pb s = { age s with pc := T.ad (i + 1), jump := none } := by
    rw [oneP_eq h.trap hb, hf, sj, e0, hbun]
    show advanceP pb.next (age s) = _
    rw [adv_none (by exact sj), ← hn]; rfl
  obtain ⟨m1, c1⟩ := idle_match h.data hco false ((F.odd.map (· + 1)).filter (· < 3)) F.m.g
  obtain ⟨i1, i2, i3⟩ := idle_rest mj
  rw [h.pc] at i3
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := after_ctl false F
  have hx : T.sg.ext[i]?.getD [] = [] := by
    have := hp.ops
    rw [hbun] at this
    cases hxs : T.sg.ext[i]?.getD [] with
    | nil => rfl
    | cons => rw [hxs] at this; cases this
  have hlt : i + 1 < T.n := Nat.lt_of_le_of_lt L.le L.lt
  obtain ⟨bs, hbs⟩ := L.body (i + 1) (Nat.le_refl _) L.le
  refine ⟨after false F, ⟨h.halted, h.out, ?_⟩, ?_, ?_⟩
  · rw [step_eq T.P F T.sg [] false (by rw [h.seg]; exact M.seg) (by rw [h.pc]; exact hp.code) (by rw [h.pc]; exact hx) hl hco.modes
      (fun h => nomatch h) (by unfold Vspa.Machine.Full.jumpClash; rw [fj]; simp)]
    exact control_none fj i2
  · rw [eo]
    refine At.mk' (D := age s) (t := after false F) (j := i + 1) hlt m1 c1.nl h.trap rfl i2 ?_ (a1.trans h.seg) rfl rfl rfl (a5.trans h.out)
      (a6.trans h.halted) (a3.trans h.below) (a2.trans h.rs) ?_ ?_
    · show idle false F.m = { idle false F.m with pc := i + 1 }
      rw [← i3]
    · exact fun x hx => M.flow i hlt _ (List.mem_append_left _ (age_among h.among x hx))
    · exact fun q hq => absurd hq (hbs.noJmpR q)
  · rw [eo]
    exact .body (i + 1) e L (Nat.le_refl _) L.le rfl (a4.trans fj) i1 rs h1 h2 (.inr ⟨i3, c1.loops, (idle_loopCnt false F.m).trans hcnt⟩)

/-- **A bundle of a loop**: on to the next one, back to the first one, or out. -/
theorem step_in {pb : PProg} {I : Image} (M : Img T pb I) {base : List Nat} {F : FSt} {s : Backend.St} {b e i : Nat}
    (h : At T base F s i) (L : T.Loop b e) (lo : b ≤ i) (hi : i ≤ e) (sj : s.jump = none) (fj : F.jump = none)
    (mj : F.m.jump = none) (rs : s.rs = base) (h1 : 1 ≤ s.lc) (h2 : s.lc ≤ 65536)
    (hl : F.m.loops = [⟨b, e, s.lc⟩] ∨ F.m.pc = b ∧ F.m.loops = [] ∧ F.m.loopCnt = some s.lc) :
    Lost T pb base (oneP pb s) ∨ ∃ F' i', Goes T.P F F' ∧ At T base F' (oneP pb s) i' ∧
      (Idle base F' (oneP pb s) ∨ InL T base F' (oneP pb s) i') := by
  obtain ⟨bs, hbs⟩ := L.body i lo hi
  have eo := oneP_body M L hi hbs h.trap h.spc sj
  obtain ⟨c1, c2, c3, c4, c5⟩ := straight_ctl hbs.straight s
  have hst := step_body T.sg.p F.m b e s.lc mj (by rw [h.pc]; exact hbs.code) L.look h1 h2 hl
  obtain ⟨t, k1, k2, k3, k4, k5⟩ := step_marked T.P T.sg bs _ _ _ (agePd (T.pd i)) _ _ (by rw [h.seg]; exact M.seg)
    (by rw [h.pc]; exact hbs.code) rfl (by rw [h.pc]; exact hbs.ops) h.data h.core fj hst (age_among h.among) hbs.clash
  obtain ⟨i1, i2, i3⟩ := idle_rest mj
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := after_ctl false F
  have hmh : t.m.halted = false := k4.m.halted.trans i2
  have hmj : t.m.jump = none := k4.m.jump.trans i1
  have hfj : t.jump = none := k4.jump.trans (a4.trans fj)
  have hmp : t.m.pc = if F.m.pc = e ∧ 1 < s.lc then b else F.m.pc + 1 := k4.m.pc
  have hlo : t.m.loops = if F.m.pc = e then (if 1 < s.lc then [⟨b, e, s.lc - 1⟩] else []) else [⟨b, e, s.lc⟩] := k4.m.loops
  have go : Goes T.P F t := ⟨h.halted, h.out, by rw [k1]; exact control_none fj hmh⟩
  have hp : ∀ x ∈ (stepB s bs).pending, (x.1, x.2.2) ∈ aft (T.pd i) (T.bun i) := by
    intro x hx
    have := k5 x hx
    rw [hbs.bun]; unfold aft
    rw [List.flatMap_append]
    rcases List.mem_append.mp this with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_left _ h)
  have hg : ∀ r, r ∉ wrOf (T.pd i) bs → t.gPrev[r.val]! = (stepB s bs).g r := by
    intro r hr
    rw [k4.gPrev]
    show (after false F).gPrev[r.val]! = _
    rw [a7, h.data.regs.g r]
    exact (bundle_keep h.among hr).symm
  -- the state at the bundle `j` where control goes
  have at' : ∀ (j n : Nat), j < T.n → t.m.pc = j → (∀ x ∈ aft (T.pd i) (T.bun i), x ∈ T.pd j) →
      (∀ r, T.bun j = [.jmpR r] → r ∉ wrOf (T.pd i) bs) → At T base t { stepB s bs with pc := T.ad j, lc := n } j := by
    intro j n hj hpc hfl hjr
    refine At.mk' (D := { stepB s bs with lc := n }) (t := t) hj (k2.lc n) k3 (c4.trans h.trap) rfl hmh ?_ (k4.seg.trans (a1.trans h.seg)) rfl rfl rfl
      (k4.out.trans (a5.trans h.out)) (k4.halted.trans (a6.trans h.halted)) (k4.below.trans (a3.trans h.below))
      (k4.rs.trans (a2.trans h.rs)) (fun x hx => hfl _ (hp x hx)) (fun r hr => hg r (hjr r hr))
    rw [← hpc]
  have hlt : i < T.n := h.lt
  rw [h.pc] at hmp hlo
  by_cases he : i = e
  · rw [if_pos he] at eo hlo
    rw [if_neg (by omega)] at eo
    by_cases hn : 1 < s.lc
    · -- back to the first bundle
      rw [if_neg (by omega)] at eo
      rw [if_pos ⟨he, hn⟩] at hmp
      rw [if_pos hn] at hlo
      obtain ⟨bs', hb'⟩ := L.body b (Nat.le_refl _) L.le
      right
      refine ⟨t, b, go, ?_, .inr ?_⟩
      · rw [eo]
        refine at' b _ (Nat.lt_of_le_of_lt L.le L.lt) hmp ?_ (fun r hr => absurd hr (hb'.noJmpR r))
        intro x hx; rw [he, L.lands] at hx; cases hx
      · rw [eo]
        exact .body b e L (Nat.le_refl _) L.le (c2.trans sj) hfj hmj (c3.trans rs) (show 1 ≤ s.lc - 1 by omega) (show s.lc - 1 ≤ 65536 by omega) (.inl hlo)
    · -- the last round
      rw [if_pos (by omega)] at eo
      rw [if_neg (by omega)] at hmp hlo
      by_cases hnx : i + 1 < T.n
      · right
        refine ⟨t, i + 1, go, ?_, .inl ?_⟩
        · rw [eo]; exact at' (i + 1) _ hnx hmp (fun x hx => M.flow i hnx x hx) (fun r hr => hbs.early r hnx hr)
        · rw [eo]; exact ⟨c2.trans sj, hfj, hmj, c3.trans rs, rfl, hlo⟩
      · left
        have : i + 1 = T.n := by omega
        rw [eo]
        exact .out (c4.trans h.trap) (c3.trans rs) (.inl ⟨c2.trans sj, by show pb.bundle (T.ad (i + 1)) = none; rw [this]; exact M.out⟩)
  · rw [if_neg he] at eo hlo
    rw [if_neg (fun h => he h.1)] at hmp
    have hnx : i + 1 < T.n := by have := L.lt; omega
    have eo : oneP pb s = { stepB s bs with pc := T.ad (i + 1), lc := s.lc } := by rw [eo, ← c5]
    right
    refine ⟨t, i + 1, go, ?_, .inr ?_⟩
    · rw [eo]; exact at' (i + 1) _ hnx hmp (fun x hx => M.flow i hnx x hx) (fun r hr => hbs.early r hnx hr)
    · rw [eo]
      exact .body b e L (by omega) (by omega) (c2.trans sj) hfj hmj (c3.trans rs) h1 h2 (.inl hlo)

/-- **One bundle that is no kernel's call.** -/
theorem step_ok {pb : PProg} {I : Image} (M : Img T pb I) {ret : Nat} {rest : List Nat}
    {F : FSt} {s : Backend.St} {i : Nat} (h : At T (ret :: rest) F s i) (w : Mid T I ret rest F s i) (hnc : ∀ n, T.bun i ≠ [.jsrExt n]) :
    Lost T pb (ret :: rest) (oneP pb s) ∨ ∃ F', Goes T.P F F' ∧
      (Fin ret rest F' (oneP pb s) ∨ ∃ i', At T (ret :: rest) F' (oneP pb s) i' ∧ Mid T I ret rest F' (oneP pb s) i') := by
  have out : (T.Plain i ∨ ∃ c, T.Ctl I i c) → (Idle (ret :: rest) F s ∨ Way (T := T) I ret rest F s i) →
      Lost T pb (ret :: rest) (oneP pb s) ∨ ∃ F', Goes T.P F F' ∧
      (Fin ret rest F' (oneP pb s) ∨ ∃ i', At T (ret :: rest) F' (oneP pb s) i' ∧ Mid T I ret rest F' (oneP pb s) i') := by
    intro hk w
    rcases step_out M h hk w hnc with l | ⟨F', g, f | ⟨i', a, w'⟩⟩
    · exact .inl l
    · exact .inr ⟨F', g, .inl f⟩
    · exact .inr ⟨F', g, .inr ⟨i', a, .inl w'⟩⟩
  rcases w with w | w
  · rcases w with w | w
    · rcases M.kind i h.lt with hk | ⟨r, hc⟩ | ⟨b, e, L, lo, hi⟩
      · exact out hk (.inl w)
      · rcases step_set M h w hc with l | ⟨F', g, a, w'⟩
        · exact .inl l
        · exact .inr ⟨F', g, .inr ⟨_, a, .inr w'⟩⟩
      · exact .inl (Lost.step M (.doom b e i L lo hi h.trap h.spc w.sj w.lc))
    · refine out (.inl ?_) (.inr w)
      cases w with
      | jmp k j' c' op hk hk1 hc' | ret k c' op hk hk1 hc' =>
        rcases k with _ | k
        · obtain rfl : i = c' + 2 := by omega
          exact hc'.d2
        · obtain rfl : i = c' + 1 := by omega
          exact hc'.d1
  · cases w with
    | gap e L hp hb sj fj mj rs h1 h2 hl hc =>
      obtain ⟨F', g, a, w'⟩ := step_gap M h L hp hb sj fj mj rs h1 h2 hl hc
      exact .inr ⟨F', g, .inr ⟨_, a, .inr w'⟩⟩
    | body b e L lo hi sj fj mj rs h1 h2 hl =>
      rcases step_in M h L lo hi sj fj mj rs h1 h2 hl with l | ⟨F', i', g, a, w' | w'⟩
      · exact .inl l
      · exact .inr ⟨F', g, .inr ⟨_, a, .inl (.inl w')⟩⟩
      · exact .inr ⟨F', g, .inr ⟨_, a, .inr w'⟩⟩

/-- A call stands in a bundle with a jump. -/
theorem Img.ctl {pb : PProg} {I : Image} (M : Img T pb I) {i : Nat} {n : String} (hi : i < T.n) (hb : T.bun i = [.jsrExt n]) :
    T.Ctl I i (.jsrExt n) := by
  rcases M.kind i hi with (hp | ⟨c, hct⟩) | ⟨r, hc⟩ | ⟨b, e, L, lo, h⟩
  · have := hp.straight (.jsrExt n) (by rw [hb]; exact List.mem_singleton.mpr rfl); cases this
  · have := hct.bun; rw [hb] at this; injection this with h _; rw [h]; exact hct
  · have := hc.bun; rw [hb] at this; cases this
  · obtain ⟨bs, hbs⟩ := L.body i lo h
    exact absurd hb (hbs.noCall n)

/-! ## Runs -/

/-- The run gets from `F` to `F'`. -/
inductive Reach (P : Vspa.Machine.Full.Prog) : FSt → FSt → Prop
  | refl (F : FSt) : Reach P F F
  | step {F F1 F' : FSt} (h : Goes P F F1) (r : Reach P F1 F') : Reach P F F'

omit [Vspa.Backend.Own] in
theorem Reach.trans {P : Vspa.Machine.Full.Prog} {A B C : FSt} (h : Reach P A B) (h' : Reach P B C) : Reach P A C := by
  induction h with
  | refl => exact h'
  | step g _ ih => exact .step g (ih h')

omit [Vspa.Backend.Own] in
theorem Reach.one {P : Vspa.Machine.Full.Prog} {A B : FSt} (h : Goes P A B) : Reach P A B := .step h (.refl _)

/-! ## Runs of which every state is known -/

/-- The run gets from `F` to `F'`, and every state on the way, `F` included and `F'` not, satisfies `V`. -/
inductive Through (P : Vspa.Machine.Full.Prog) (V : FSt → Prop) : FSt → FSt → Prop
  | refl (F : FSt) : Through P V F F
  | step {F F1 F' : FSt} (v : V F) (h : Goes P F F1) (r : Through P V F1 F') : Through P V F F'

omit [Vspa.Backend.Own] in
theorem Through.trans {P : Vspa.Machine.Full.Prog} {V : FSt → Prop} {A B C : FSt} (h : Through P V A B) (h' : Through P V B C) : Through P V A C := by
  induction h with
  | refl => exact h'
  | step v g _ ih => exact .step v g (ih h')

omit [Vspa.Backend.Own] in
theorem Through.reach {P : Vspa.Machine.Full.Prog} {V : FSt → Prop} {A B : FSt} (h : Through P V A B) : Reach P A B := by
  induction h with
  | refl => exact .refl _
  | step _ g _ ih => exact .step g ih

omit [Vspa.Backend.Own] in
/-- The machine is deterministic: a state that is reached from `A` satisfies `V`, or it comes after `B`. -/
theorem Through.all {P : Vspa.Machine.Full.Prog} {V : FSt → Prop} {A B : FSt} (h : Through P V A B) :
    ∀ {X : FSt}, Reach P A X → V X ∨ Reach P B X := by
  induction h with
  | refl => exact fun r => .inr r
  | step v g _ ih =>
    intro X r
    cases r with
    | refl => exact .inl v
    | step g' r' =>
      have e := g.2.2.symm.trans g'.2.2
      cases e; exact ih r'

omit [Vspa.Backend.Own] in
theorem Through.mono {P : Vspa.Machine.Full.Prog} {V W : FSt → Prop} {A B : FSt} (h : Through P V A B) (hw : ∀ X, V X → W X) : Through P W A B := by
  induction h with
  | refl => exact .refl _
  | step v g _ ih => exact .step (hw _ v) g ih

omit [Vspa.Backend.Own] in
/-- Every state on the way lies between the two ends. -/
theorem Reach.between {P : Vspa.Machine.Full.Prog} {A B : FSt} (h : Reach P A B) : Through P (fun X => Reach P A X ∧ Reach P X B) A B := by
  induction h with
  | refl => exact .refl _
  | step g r ih => exact .step ⟨.refl _, .step g r⟩ g (ih.mono fun X h => ⟨.step g h.1, h.2⟩)

omit [Vspa.Backend.Own] in
/-- Every state on the way lies between the two ends, and `V` holds of it. -/
theorem Through.betweenV {P : Vspa.Machine.Full.Prog} {V : FSt → Prop} {A B : FSt} (h : Through P V A B) : Through P (fun X => V X ∧ Reach P A X ∧ Reach P X B) A B := by
  induction h with
  | refl => exact .refl _
  | step v g r ih => exact .step ⟨v, .refl _, .step g r.reach⟩ g (ih.mono fun X h => ⟨h.1, .step g h.2.1, h.2.2⟩)

omit [Vspa.Backend.Own] in
theorem _root_.Vspa.Backend.FullStep.Match.half {s : Backend.St} {F : FSt} (h : Match s F) : halfAt F.m = s.mem := funext fun x => halfAt_eq h.regs x

omit [Vspa.Backend.Own] in
/-- A run that gets to a halted state is a run of `Full.runFuel`. -/
theorem Reach.fuel {P : Vspa.Machine.Full.Prog} {F F' : FSt} (h : Reach P F F') (hh : F'.halted = true)
    (hf : F'.m.fault = none) : ∃ n, ∀ k, Vspa.Machine.Full.runFuel P (n + 1 + k) F = .ok F' := by
  induction h with
  | refl F =>
    refine ⟨0, fun k => ?_⟩
    rw [show 0 + 1 + k = k + 1 by omega]
    unfold Vspa.Machine.Full.runFuel; simp only [hh, Bool.true_or, if_true, hf]; rfl
  | @step F F1 F' g _ ih =>
    obtain ⟨n, hn⟩ := ih hh hf
    refine ⟨n + 1, fun k => ?_⟩
    rw [show n + 1 + 1 + k = (n + 1 + k) + 1 by omega]
    unfold Vspa.Machine.Full.runFuel
    simp only [g.1, g.2.1, Option.isSome_none, Bool.or_false, Bool.false_eq_true, if_false, g.2.2]
    exact hn k

omit [Vspa.Backend.Own] in
theorem iter_trap {pb : PProg} {s : Backend.St} {n : Nat} (h : (iter pb n s).trap = false) : s.trap = false := by
  cases ht : s.trap with
  | false => rfl
  | true => rw [iter_trapped ht] at h; exact ht.symm.trans h |>.symm ▸ rfl

omit [Vspa.Backend.Own] in
theorem goal_trap {pb : PProg} {base : List Nat} {s : Backend.St} (h : Goal' pb base s) : s.trap = false := by
  rcases h with ⟨k, h⟩ | ⟨h, -⟩
  · exact h.trap
  · exact h.1

/-- The machine is in the program's own text, and `W` holds of memory. -/
def Own (W : (Nat → Half) → Prop) (X : FSt) : Prop := X.seg = 0 ∧ W (halfAt X.m)

/-- **The scalar code up to the next call or to the return to C.** `W` holds of memory before every bundle, if it does in the scalar run. -/
theorem run_ok {pb : PProg} {I : Image} (M : Img T pb I) {ret : Nat} {rest : List Nat} (hret : pb.bundle ret = none)
    {W : (Nat → Half) → Prop} : ∀ (n : Nat) (F : FSt) (s : Backend.St) (i : Nat), At T (ret :: rest) F s i →
      Mid T I ret rest F s i → Goal' pb (ret :: rest) (iter pb n s) → (∀ k, k ≤ n → W (iter pb k s).mem) →
      ∃ F', Through T.P (Own W) F F' ∧ (Fin ret rest F' (iter pb n s) ∨ ∃ i', At T (ret :: rest) F' (iter pb n s) i' ∧
        Idle (ret :: rest) F' (iter pb n s)) := by
  -- a bundle of a call in the text
  have call : ∀ {F : FSt} {s : Backend.St} {i : Nat} {name : String}, At T (ret :: rest) F s i →
      Mid T I ret rest F s i → T.bun i = [.jsrExt name] →
      Idle (ret :: rest) F s ∧ ∃ b, pb.bundle s.pc = some b ∧ b.filter notNop = [.jsrExt name] := by
    intro F s i name h w hb
    obtain ⟨b, h1, h2⟩ := M.at_ i h.lt
    refine ⟨?_, b, by rw [h.spc]; exact h1, h2.trans hb⟩
    have np : ¬ T.Plain i := fun hp => by
      have := hp.straight (.jsrExt name) (by rw [hb]; exact List.mem_singleton.mpr rfl); cases this
    rcases w with (w | w) | w
    · exact w
    rotate_left
    · exfalso
      cases w with
      | gap e L hp h0 => exact np hp
      | body b e L lo hi =>
        obtain ⟨bs, hbs⟩ := L.body i lo hi
        exact hbs.noCall name hb
    · exfalso
      cases w with
      | jmp k j' c' op hk hk1 hc' =>
        rcases k with _ | k
        · obtain rfl : i = c' + 2 := by omega
          exact np hc'.d2
        · obtain rfl : i = c' + 1 := by omega
          exact np hc'.d1
      | ret k c' op hk hk1 hc' =>
        rcases k with _ | k
        · obtain rfl : i = c' + 2 := by omega
          exact np hc'.d2
        · obtain rfl : i = c' + 1 := by omega
          exact np hc'.d1
  intro n
  induction n with
  | zero =>
    intro F s i h w g _
    refine ⟨F, .refl F, .inr ?_⟩
    rcases g with ⟨k, hc⟩ | ⟨⟨-, h2⟩, -⟩
    · refine ⟨i, h, ?_⟩
      obtain ⟨b, hb, hf⟩ := hc.call
      obtain ⟨b', hb', hf'⟩ := M.at_ i h.lt
      have hb : pb.bundle s.pc = some b := hb
      rw [h.spc, hb'] at hb; cases hb
      exact (call h w (hf'.symm.trans hf)).1
    · obtain ⟨b, hb, -⟩ := M.at_ i h.lt
      have h2 : pb.bundle s.pc = none := h2
      rw [h.spc, hb] at h2; cases h2
  | succ n ih =>
    intro F s i h w g hW
    have own : Own W F := ⟨h.seg, by rw [h.data.half]; exact hW 0 (Nat.zero_le _)⟩
    have hnc : ∀ name, T.bun i ≠ [.jsrExt name] := by
      intro name hb
      obtain ⟨w', b, h1, h2⟩ := call h w hb
      have ht := goal_trap g
      have h3 : (oneP pb s).trap = true := by
        rw [oneP_eq h.trap h1, h2, w'.sj]
        show (advanceP pb.next _).trap = true
        unfold advanceP; split <;> rfl
      rw [iter, iter_trapped h3] at ht; rw [h3] at ht; cases ht
    rcases step_ok M h w hnc with l | ⟨F1, g1, f | ⟨i', h', w'⟩⟩
    · exact absurd g (Lost.never M n _ l)
    · have e : iter pb n (oneP pb s) = oneP pb s := by
        have hx : ∀ x : Backend.St, x.trap = false → pb.bundle x.pc = none → oneP pb x = x := by
          intro x h1 h2; unfold oneP; rw [if_neg (by simp [h1]), h2]
        exact iter_fix (hx _ f.trap (by rw [f.pc]; exact hret)) n
      exact ⟨F1, .step own g1 (.refl _), .inl (by rw [iter, e]; exact f)⟩
    · obtain ⟨F2, r, x⟩ := ih F1 (oneP pb s) i' h' w' g fun k hk => hW (k + 1) (by omega)
      exact ⟨F2, .step own g1 r, x⟩

/-! ## A kernel -/

/-- At the bundle `e` of the segment `S` that was called at the text's bundle `i` from the scalar state `u`
(after the call's delay bundles). -/
structure Entry (S : Vspa.Machine.Full.Seg) (e : Nat) (base : List Nat) (F : FSt) (u : Backend.St) (i : Nat) : Prop where
  lt : i + 3 < T.n
  noReg : ∀ r, T.bun (i + 3) ≠ [.jmpR r]
  upc : u.pc = T.ad i
  seg : T.P.segs[F.seg]? = some S
  pc : F.m.pc = e
  data : Match u F
  core : Core F.m
  jump : F.jump = none
  mjump : F.m.jump = none
  mhalted : F.m.halted = false
  out : F.out = none
  halted : F.halted = false
  below : F.below = base.length
  rs : F.rs = [(0, i + 3)]
  odd : F.odd = []
  urs : u.rs = base
  ulc : u.lc = 0
  /-- All of the caller's writes have landed. -/
  pend : u.pending = []

/-- At the entry of the kernel `k`. -/
def EntryK (I : Image) (base : List Nat) (F : FSt) (k : Ker) (u : Backend.St) (i : Nat) : Prop :=
  ∃ e, (I.prog k).labels.lookup k.spec.entry = some e ∧ Entry (T := T) (Vspa.Machine.Full.kernelSeg (I.prog k)) e base F u i

/-- The three bundles of a call. -/
theorem jsr_ok {pb : PProg} {I : Image} (M : Img T pb I) {base : List Nat} {F : FSt} {s : Backend.St} {i : Nat} {op : Op}
    (h : At T base F s i) (w : Idle base F s) (hroom : s.rs.length < 16) (hct : T.Ctl I i op)
    {S : Vspa.Machine.Full.Seg} {ks e : Nat} (hcd : T.sg.p.code[i]? = some []) (hx : T.sg.ext[i]?.getD [] = [.jsr (.loc ks e)])
    (hk : T.P.segs[ks]? = some S) (h1 : T.bun (i + 1) = []) (h2 : T.bun (i + 2) = [])
    (h3 : i + 3 < T.n) (hr : ∀ r, T.bun (i + 3) ≠ [.jmpR r]) :
    ∃ F', Through T.P (fun X => X.seg = 0 ∧ halfAt X.m = halfAt F.m) F F' ∧ Entry (T := T) S e base F' (kentryP s) i := by
    have hco : Core F.m := by have := h.core; rwa [nl_eq w.fl] at this
    have hpend : (kentryP s).pending = [] := by
      have a0 := h.among
      have a1 : Among (age s).pending (T.pd (i + 1)) := fun x hx => M.flow i (by omega) _ (by
        have := age_among a0 x hx
        unfold aft; exact List.mem_append_left _ this)
      have a2 : Among (age (age s)).pending (T.pd (i + 2)) := fun x hx => M.flow (i + 1) (by omega) _ (by
        have := age_among a1 x hx
        unfold aft; exact List.mem_append_left _ this)
      have a3 := age_among a2
      have hl := hct.lands
      rw [h2] at hl
      have hl : agePd (T.pd (i + 2)) = [] := by unfold aft at hl; exact (List.append_eq_nil_iff.mp hl).1
      rw [hl] at a3
      exact List.eq_nil_iff_forall_not_mem.mpr fun x hx => nomatch a3 x hx
    have ext0 : ∀ j, T.Plain j → T.bun j = [] → T.sg.ext[j]?.getD [] = [] := by
      intro j hp hb
      have := hp.ops
      rw [hb] at this
      cases hxs : T.sg.ext[j]?.getD [] with
      | nil => rfl
      | cons => rw [hxs] at this; cases this
    rw [w.rs] at hroom
    have hsg : T.P.segs[0]? = some T.sg := M.seg
    -- the bundle of the call
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := after_ctl false F
    have mh0 : (after false F).m.halted = false := by
      show (idle false F.m).halted = false; rw [idle_halted, w.mj]
    have mj0 : (after false F).m.jump = none := by
      show (idle false F.m).jump = none; rw [idle_jump, w.mj]; rfl
    have mp0 : (after false F).m.pc = i + 1 := by
      show (idle false F.m).pc = i + 1
      rw [idle_pc _ _ (by rw [w.mj]; intro x h; cases h), h.pc]
    obtain ⟨F1, hF1⟩ : ∃ F1, F1 = { after false F with jump := some (1, .loc ks e), rs := (0, i + 3) :: (after false F).rs } := ⟨_, rfl⟩
    have g1 : Goes T.P F F1 := by
      refine ⟨h.halted, h.out, ?_⟩
      rw [step_eq T.P F T.sg [.jsr (.loc ks e)] false (by rw [h.seg]; exact hsg) (by rw [h.pc]; exact hcd)
        (by rw [h.pc]; exact hx) w.fl hco.modes (fun h => nomatch h) ?_]
      · have : Vspa.Machine.Full.exec T.P F (after false F) (.jsr (.loc ks e)) = .ok F1 := by
          have hlt : F.rs.length + F.below < 16 := by rw [h.rs, h.below]; simpa using hroom
          show (if F.rs.length + F.below < 16 then (Except.ok { after false F with
            jump := some (1, .loc ks e), rs := (F.seg, F.m.pc + 3) :: F.rs } : Vspa.Machine.M FSt) else _) = _
          rw [if_pos hlt, h.seg, h.pc, hF1, a2]
        rw [List.foldlM_cons, this]
        show Vspa.Machine.Full.control F F1 = .ok F1
        have mh : F1.m.halted = false := by rw [hF1]; exact mh0
        unfold Vspa.Machine.Full.control; rw [w.fj]; simp only [mh]; rfl
      · unfold Vspa.Machine.Full.jumpClash; rw [w.fj, w.mj]; rfl
    have m1 : Match (age s) F1 := by
      rw [hF1]
      exact (idle_match h.data hco false ((F.odd.map (· + 1)).filter (· < 3)) F.m.g).1.ctl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have c1 : Core F1.m := by rw [hF1]; exact (idle_match h.data hco false ((F.odd.map (· + 1)).filter (· < 3)) F.m.g).2
    have f1 : F1.seg = 0 ∧ F1.m.pc = i + 1 ∧ F1.m.jump = none ∧ F1.jump = some (1, .loc ks e) ∧ F1.halted = false ∧
        F1.out = none ∧ F1.below = base.length ∧ F1.rs = [(0, i + 3)] ∧ F1.odd = (F.odd.map (· + 1)).filter (· < 3) := by
      rw [hF1]
      exact ⟨a1.trans h.seg, mp0, mj0, rfl, a6.trans h.halted, a5.trans h.out, a3.trans h.below,
        by show (0, i + 3) :: (after false F).rs = _; rw [a2, h.rs], rfl⟩
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := f1
    -- the first delay bundle
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := after_ctl false F1
    obtain ⟨F2, hF2⟩ : ∃ F2, F2 = { after false F1 with jump := some (0, .loc ks e) } := ⟨_, rfl⟩
    have g2 : Goes T.P F1 F2 := by
      refine ⟨p5, p6, ?_⟩
      rw [step_eq T.P F1 T.sg [] false (by rw [p1]; exact hsg) (by rw [p2]; exact hct.d1.code)
        (by rw [p2]; exact ext0 _ hct.d1 h1) c1.loops c1.modes (fun h => nomatch h) rfl, hF2]
      show Vspa.Machine.Full.control F1 (after false F1) = _
      unfold Vspa.Machine.Full.control; rw [p4]; rfl
    have m2 : Match (age (age s)) F2 := by
      rw [hF2]; exact (idle_match m1 c1 false ((F1.odd.map (· + 1)).filter (· < 3)) F1.m.g).1.ctl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have c2 : Core F2.m := by rw [hF2]; exact (idle_match m1 c1 false ((F1.odd.map (· + 1)).filter (· < 3)) F1.m.g).2
    have f2 : F2.seg = 0 ∧ F2.m.pc = i + 2 ∧ F2.m.jump = none ∧ F2.jump = some (0, .loc ks e) ∧ F2.halted = false ∧
        F2.out = none ∧ F2.below = base.length ∧ F2.rs = [(0, i + 3)] ∧ F2.odd = (F1.odd.map (· + 1)).filter (· < 3) := by
      rw [hF2]
      refine ⟨a1.trans p1, ?_, ?_, rfl, a6.trans p5, a5.trans p6, a3.trans p7, a2.trans p8, rfl⟩
      · show (idle false F1.m).pc = i + 2
        rw [idle_pc _ _ (by rw [p3]; intro x h; cases h), p2]
      · show (idle false F1.m).jump = none; rw [idle_jump, p3]; rfl
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := f2
    -- the second one
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := after_ctl false F2
    have c3 := (idle_match m2 c2 false ((F2.odd.map (· + 1)).filter (· < 3)) F2.m.g)
    have mh3 : (idle false F2.m).halted = false := by rw [idle_halted, q3]
    obtain ⟨F3, hF3⟩ : ∃ F3, F3 = { after false F2 with jump := none, seg := ks, m := { idle false F2.m with pc := e } } := ⟨_, rfl⟩
    have g3 : Goes T.P F2 F3 := by
      refine ⟨q5, q6, ?_⟩
      rw [step_eq T.P F2 T.sg [] false (by rw [q1]; exact hsg) (by rw [q2]; exact hct.d2.code)
        (by rw [q2]; exact ext0 _ hct.d2 h2) c2.loops c2.modes (fun h => nomatch h) rfl, hF3]
      show Vspa.Machine.Full.control F2 (after false F2) = _
      unfold Vspa.Machine.Full.control Vspa.Machine.Full.goto; rw [q4]
      have hl : (after false F2).m.loops = [] := c3.2.loops
      simp only [hl]; rfl
    refine ⟨F3, .step ⟨h.seg, rfl⟩ g1 (.step ⟨p1, by rw [m1.half, h.data.half]; exact (age_fields _).1⟩ g2
      (.step ⟨q1, by rw [m2.half, h.data.half]; exact (age_fields _).1.trans (age_fields _).1⟩ g3 (.refl _))), ?_⟩
    rw [hF3]
    exact {
      lt := h3, noReg := hr, upc := h.spc, seg := hk, pc := rfl, pend := hpend
      data := c3.1.ctl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      core := c3.2.pc e (idle false F2.m).halted
      jump := rfl, mjump := by show (idle false F2.m).jump = none; rw [idle_jump, q3]; rfl
      mhalted := mh3, out := a5.trans q6, halted := a6.trans q5, below := a3.trans q7, rs := a2.trans q8
      odd := by
        show (F2.odd.map (· + 1)).filter (· < 3) = []
        rw [q9, p9]
        rw [List.filter_eq_nil_iff]
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hy).1
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hz).1
        simp
      urs := w.rs, ulc := w.lc }

theorem call_ok {pb : PProg} {I : Image} (M : Img T pb I) {base : List Nat} {F : FSt} {s : Backend.St} {i : Nat} {k : Ker}
    (h : At T base F s i) (w : Idle base F s) (hc : AtCall pb s k) :
    ∃ F', Through T.P (fun X => X.seg = 0 ∧ halfAt X.m = halfAt F.m) F F' ∧ EntryK (T := T) I base F' k (kentryP s) i := by
  have hb : T.bun i = [.jsrExt k.sym] := by
    obtain ⟨b, hb, hf⟩ := hc.call
    obtain ⟨b', hb', hf'⟩ := M.at_ i h.lt
    rw [h.spc, hb'] at hb; cases hb
    exact hf'.symm.trans hf
  have hct := M.ctl h.lt hb
  generalize hn : Op.jsrExt k.sym = op at hct
  have hj := hct.jump
  cases hj with
  | jmp | jmpc | jmpR | rts => cases hn
  | other hne => injection hn with hn; exact absurd hn.symm (hne k)
  | @call k' ks e hcd hx hk he h1 h2 h3 hr =>
    obtain rfl : k = k' := Ker.sym_inj (by injection hn)
    obtain ⟨F', r, x⟩ := jsr_ok M h w hc.room hct hcd hx hk h1 h2 h3 hr
    exact ⟨F', r, e, he, x⟩

omit [Vspa.Backend.Own] in
/-- A bundle without a `set.creg` 4, 22 or 15 leaves the three at 0. -/
theorem modes_step {p : Vspa.Machine.MProg} {s t : MSt} (hk : Vspa.Machine.Modes.keeps p.code = true) (h : modesOk s = true)
    (hs : Vspa.Machine.step p s = .ok t) : modesOk t = true := by
  have hall : ∀ l, p.code[s.pc]? = some l → l.all (fun i => Vspa.Machine.Modes.keepsI 4 i && Vspa.Machine.Modes.keepsI 22 i && Vspa.Machine.Modes.keepsI 15 i) = true := by
    intro l hl
    unfold Vspa.Machine.Modes.keeps at hk
    exact List.all_eq_true.mp hk l (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hl))
  have h4 := Vspa.Machine.Modes.step_creg (n := 4) (fun l hl => by
    have := hall l hl; rw [List.all_eq_true] at this ⊢; intro i hi; exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (this i hi)).1).1) t hs
  have h22 := Vspa.Machine.Modes.step_creg (n := 22) (fun l hl => by
    have := hall l hl; rw [List.all_eq_true] at this ⊢; intro i hi; exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (this i hi)).1).2) t hs
  have h15 := Vspa.Machine.Modes.step_creg (n := 15) (fun l hl => by
    have := hall l hl; rw [List.all_eq_true] at this ⊢; intro i hi; exact ((Bool.and_eq_true _ _).mp (this i hi)).2) t hs
  unfold modesOk at h ⊢; rw [h4, h22, h15]; exact h

omit [Vspa.Backend.Own] in
theorem known_keeps : [sumLo2Kernel, copyKernel, copybitsKernel, bitrevKernel, addKernel, mulKernel].all (fun k => Vspa.Machine.Modes.keeps k.code) = true := by
  decide +kernel

/-- What the whole machine asks of control registers 4, 15 and 22 while a kernel's text runs from `s`: at every bundle they are 0, or it is a bundle that `modeClash` lets through; and they are 0 at the return. -/
structure KerModes (p : Vspa.Machine.MProg) (s : MSt) : Prop where
  on_way : ∀ X, Vspa.Machine.Bundles p s X → modesOk X = true ∨ (X.cregD 4 = 0 ∧ X.cregD 22 = 0 ∧ Vspa.Machine.fftOps X (p.code[X.pc]?.getD []) = true) ∨
    ((p.code[X.pc]?.getD []).all fun | .setCreg _ _ | .nop => true | _ => false) = true
  ends : ∀ (f : Nat) (r : MSt), Vspa.Machine.runFuel p f s = .ok r → modesOk r = true

omit [Vspa.Backend.Own] in
theorem modes_all {m : MSt} (h4 : m.cregD 4 = 0) (h22 : m.cregD 22 = 0) (h15 : m.cregD 15 = 0) : modesOk m = true := by
  unfold modesOk; rw [h4, h22, h15]; rfl

omit [Vspa.Backend.Own] in
/-- A text that sets none of the three. -/
theorem keeps_modes {p : Vspa.Machine.MProg} {s : MSt} (hk : Vspa.Machine.Modes.keeps p.code = true) (h : modesOk s = true) : KerModes p s := by
  refine ⟨fun X hX => .inl ?_, fun f => ?_⟩
  · induction hX with
    | refl => exact h
    | tail _ e _ ih => exact modes_step hk ih e
  · induction f generalizing s with
    | zero => intro r hr; cases hr
    | succ f ih =>
      intro r hr
      unfold Vspa.Machine.runFuel at hr
      split at hr
      · split at hr
        · cases hr; exact h
        · cases hr
      · obtain ⟨Y, hY, hr⟩ := Vspa.Machine.Modes.bind_ok hr
        exact ih (modes_step hk h hY) r hr

omit [Vspa.Backend.Own] in
/-- A text with butterflies. -/
theorem fft_modes {p : Vspa.Machine.MProg} {s : MSt} (h : Vspa.Machine.Walk.FftModes p s) : KerModes p s := by
  refine ⟨fun X hX => ?_, fun f r hr => ?_⟩
  · obtain ⟨h4, h22, h⟩ := h.on_way X hX
    rcases h with h | h | h
    · exact .inl (modes_all h4 h22 h)
    · exact .inr (.inl ⟨h4, h22, h⟩)
    · exact .inr (.inr h)
  · obtain ⟨h4, h22, h15⟩ := h.ends f r hr
    exact modes_all h4 h22 h15

omit [Vspa.Backend.Own] in
theorem KerModes.clash {p : Vspa.Machine.MProg} {s : MSt} (h : KerModes p s) (F : FSt) (hF : Vspa.Machine.Bundles p s F.m) :
    Vspa.Machine.Full.modeClash F (p.code[F.m.pc]?.getD []) [] = false := by
  unfold Vspa.Machine.Full.modeClash
  rcases h.on_way F.m hF with h | ⟨h4, h22, h⟩ | h
  · rw [h]; rfl
  · rw [h4, h22, h]; exact Bool.and_false _
  · rw [show ([] : List Vspa.Machine.Full.SOp).isEmpty = true from rfl, Bool.true_and]
    exact Bool.and_eq_false_iff.mpr (.inl (Bool.and_eq_false_iff.mpr (.inr (congrArg (!·) h))))

/-- **Every kernel's text, from its entry**: an own kernel brings it (`FullKernel.modes`), the seven others set none of the three. -/
theorem ker_modes (I : Image) (k : Ker) (u : Backend.St) (m : MSt) (e : Nat) (he : (I.prog k).labels.lookup k.spec.entry = some e) (hpc : m.pc = e)
    (hr : Regs u m) (h : Rest m) (hp : k.pre u) (hmo : modesOk m = true) (h3 : m.mode.size = 3) : KerModes (I.prog k) m := by
  have ok := I.ok k
  simp only [Prod.mk.injEq] at ok
  obtain ⟨o1, o2, o3⟩ := ok
  have known : k.spec ∈ [sumLo2Kernel, copyKernel, copybitsKernel, bitrevKernel, addKernel, mulKernel] → KerModes (I.prog k) m := fun hm =>
    keeps_modes (by rw [o1]; exact List.all_eq_true.mp known_keeps _ hm) hmo
  cases k with
  | own i =>
    rw [o2] at he
    rcases (Own.list[i]).modes with hk | hk
    · exact keeps_modes (by rw [o1]; exact hk) hmo
    · exact fft_modes (hk _ m e _ u he ⟨o1, o3, h.a_size, h.g_size, h.halted, h.jump, h.loops, h.sload, hpc⟩ ⟨hr.a, hr.g⟩ hp hmo h3)
  | _ => exact known (by simp [Ker.spec])

omit [Vspa.Backend.Own] in
/-- **A kernel's text, bundle by bundle**: `Full.step` in its segment is `Machine.step`, and its `rts` takes
the return address. `V` is what is known of every state on the way, by an `S` that the bundles keep. -/
theorem kernel_ok {S V : MSt → Prop} (P : Vspa.Machine.Full.Prog) (p : Vspa.Machine.MProg) (a : Nat) (r : MSt) (hr : r.loops = [])
    (hk : ∀ F : FSt, S F.m → Vspa.Machine.Full.modeClash F (p.code[F.m.pc]?.getD []) [] = false)
    (hS : ∀ X, S X → V X ∧ ∀ Y, Vspa.Machine.step p X = .ok Y → Y.halted = true ∨ S Y) :
    ∀ (n : Nat) (F : FSt), P.segs[F.seg]? = some (Vspa.Machine.Full.kernelSeg p) → F.jump = none → F.m.halted = false →
      F.out = none → F.halted = false → F.rs = [(0, a)] → F.odd = [] → F.flagsP = none →
      S F.m → Vspa.Machine.runFuel p n F.m = .ok r →
      ∃ gp, Through P (fun X => V X.m ∧ X.seg = F.seg) F { F with m := { r with pc := a, halted := false }, seg := 0, rs := [], gPrev := gp }
  | 0, _, _, _, _, _, _, _, _, _, _, h => by cases h
  | n + 1, F, hs, hj, hm, ho, hh, hrs, hod, hfp, hSF, h => by
    unfold Vspa.Machine.runFuel at h
    simp only [hm, Bool.false_eq_true, if_false] at h
    cases hst : Vspa.Machine.step p F.m with
    | error e => rw [hst] at h; cases h
    | ok m1 =>
      rw [hst] at h
      have h : Vspa.Machine.runFuel p n m1 = .ok r := h
      have hfl : Vspa.Machine.Full.ageFlags F = F := by unfold Vspa.Machine.Full.ageFlags; rw [hfp]
      have e : Vspa.Machine.Full.step P F = Vspa.Machine.Full.control F { F with m := m1, gPrev := F.m.g, odd := [] } := by
        have e1 : Vspa.Machine.Full.jumpClash F ((Vspa.Machine.Full.kernelSeg p).p.code[F.m.pc]?.getD []) [] = false := by
          unfold Vspa.Machine.Full.jumpClash; rw [hj]; simp
        have e2 : Vspa.Machine.Full.h2lClash F ((Vspa.Machine.Full.kernelSeg p).p.code[F.m.pc]?.getD []) = false := by
          unfold Vspa.Machine.Full.h2lClash; rw [hod]; rfl
        have e3 : Vspa.Machine.Full.halfAu ((Vspa.Machine.Full.kernelSeg p).p.code[F.m.pc]?.getD []) [] = false := by
          unfold Vspa.Machine.Full.halfAu; simp
        have e6 : Vspa.Machine.Full.modeClash F ((Vspa.Machine.Full.kernelSeg p).p.code[F.m.pc]?.getD []) [] = false := hk F hSF
        have e4 : (Vspa.Machine.Full.kernelSeg p).ext[F.m.pc]?.getD [] = [] := rfl
        have e5 : Vspa.Machine.step (Vspa.Machine.Full.kernelSeg p).p F.m = .ok m1 := hst
        unfold Vspa.Machine.Full.step
        simp only [hs, e4, e1, e2, e3, e5, e6, Bool.false_eq_true, if_false, hfl, hod]
        rfl
      cases hh1 : m1.halted with
      | true =>
        have hr1 : r = m1 := by
          cases n with
          | zero => cases h
          | succ n =>
            unfold Vspa.Machine.runFuel at h
            simp only [hh1, if_true] at h
            cases hf : m1.fault with
            | none => rw [hf] at h; cases h; rfl
            | some => rw [hf] at h; cases h
        subst hr1
        refine ⟨F.m.g, .step ⟨(hS _ hSF).1, rfl⟩ ⟨hh, ho, ?_⟩ (.refl _)⟩
        rw [e]
        unfold Vspa.Machine.Full.control Vspa.Machine.Full.goto
        rw [hj]
        simp only [hh1, if_true, hrs, hr, hod]
        rfl
      | false =>
        have g : Goes P F { F with m := m1, gPrev := F.m.g, odd := [] } := by
          refine ⟨hh, ho, ?_⟩
          rw [e]; unfold Vspa.Machine.Full.control; rw [hj]; simp only [hh1]; rfl
        obtain ⟨gp, r2⟩ := kernel_ok P p a r hr hk hS n { F with m := m1, gPrev := F.m.g, odd := [] } hs hj hh1 ho hh hrs rfl hfp
          (((hS _ hSF).2 _ hst).resolve_left (by rw [hh1]; exact Bool.noConfusion)) h
        refine ⟨gp, .step ⟨(hS _ hSF).1, rfl⟩ g ?_⟩
        have : ({ F with m := { r with pc := a, halted := false }, seg := 0, rs := [], gPrev := gp } : FSt) =
            { ({ F with m := m1, gPrev := F.m.g, odd := [] } : FSt) with
              m := { r with pc := a, halted := false }, seg := 0, rs := [], gPrev := gp } := by
          rw [← hod]
        rw [this]; exact r2

/-- What `Inv` (`KernelMachine.lean`) asks at a kernel's entry holds there. -/
theorem EntryK.inv {I : Image} {base : List Nat} {F : FSt} {k : Ker} {u : Backend.St} {i : Nat}
    (h : EntryK (T := T) I base F k u i) (hq : u.Quiet) : Backend.Inv u F.m := by
  obtain ⟨_, _, h⟩ := h
  have hsl : F.m.sload = [] := by rw [h.data.pend.eq, hq.1]; rfl
  refine ⟨?_, ⟨h.core.a_size, h.core.g_size, h.core.snaps_size, h.mhalted, h.mjump, h.core.loops, hsl, rfl, h.core.fault,
    h.core.vra_size, h.core.vraU_size⟩, h.core.ready, h.data.flying⟩
  rw [stands_iff]
  refine ⟨fun j => ?_, fun j => ?_, h.data.regs.mem⟩
  · split
    · next hj => exact h.data.regs.a ⟨j, hj⟩
    · next hj => exact getElem!_neg _ _ (by rw [h.core.a_size]; exact hj)
  · split
    · next hj => exact h.data.regs.g ⟨j, hj⟩
    · next hj => exact getElem!_neg _ _ (by rw [h.core.g_size]; exact hj)

/-- `X` is a state of the run of the kernel's text `p` that began at `F`: no other text ran in between. -/
structure InKer (P : Vspa.Machine.Full.Prog) (p : Vspa.Machine.MProg) (F X : FSt) : Prop where
  seg : P.segs[X.seg]? = some (Vspa.Machine.Full.kernelSeg p)
  run : Vspa.Machine.Bundles p F.m X.m

/-- **A kernel's call returns**, in a state its contract allows, and the states match behind the call. On the way memory
differs from that at the entry in the kernel's output only, and the machine runs the kernel's text and nothing else. -/
theorem back_ok {pb : PProg} {I : Image} (M : Img T pb I) {base : List Nat} {F : FSt} {k : Ker} {u : Backend.St} {i : Nat}
    (h : EntryK (T := T) I base F k u i) (hp : CallPreM (k, u)) :
    ∃ F' x, Through T.P (fun X => SameOut (outAt k.sym u) (halfAt F.m) (halfAt X.m) ∧ InKer T.P (I.prog k) F X) F F' ∧ At T base F' x (i + 3) ∧ Idle base F' x ∧ CallOkP pb (k, u) x := by
  have hq : u.Quiet := hp.quiet
  have hi := h.inv hq
  obtain ⟨en, hen, h⟩ := h
  obtain ⟨r, hr, H⟩ := real_call I k u F.m hi hp
  obtain ⟨ok, inv⟩ := H u.flags
  have fr := inv.entry ok.quiet
  have hrun : Vspa.Machine.runFuel (I.prog k) 10_000_000 F.m = .ok r := by
    unfold Vspa.Machine.run at hr; rw [hen, ← h.pc] at hr; exact hr
  have rest : Rest F.m := ⟨h.core.a_size, h.core.g_size, h.mhalted, h.mjump, h.core.loops, by rw [h.data.pend.eq, hq.1]; rfl⟩
  obtain ⟨S, s0, hS⟩ := ker_stores I k u F.m en hen h.pc h.data.regs rest hp.pre
  have km := ker_modes I k u F.m en hen h.pc h.data.regs rest hp.pre h.core.modes h.core.ready.mode_size
  have hmr := km.ends _ _ hrun
  have hS' : ∀ X, S X ∧ Vspa.Machine.Bundles (I.prog k) F.m X → ((∀ w, ¬ outAt k.sym u (2 * w) → X.dmem.getD w 0#32 = F.m.dmem.getD w 0#32) ∧
      Vspa.Machine.Bundles (I.prog k) F.m X) ∧ ∀ Y, Vspa.Machine.step (I.prog k) X = .ok Y → Y.halted = true ∨ S Y ∧ Vspa.Machine.Bundles (I.prog k) F.m Y := by
    intro X ⟨hX, hb⟩
    refine ⟨⟨(hS X hX).1, hb⟩, fun Y hY => ?_⟩
    cases hh : Y.halted with
    | true => exact .inl rfl
    | false => exact .inr ⟨((hS X hX).2 Y hY).2.resolve_left (by rw [hh]; exact Bool.noConfusion), hb.tail hY hh⟩
  obtain ⟨gp, hre⟩ := kernel_ok T.P (I.prog k) (i + 3) r fr.loops (fun G hG => km.clash G hG.2) hS' _ F h.seg h.jump h.mhalted h.out h.halted h.rs h.odd
    (h.data.flagsP.trans hq.2) ⟨s0, .refl⟩ hrun
  have hret : retP pb u.pc = T.ad (i + 3) := by
    have hlt := h.lt
    unfold retP
    rw [h.upc, M.next i (by omega), M.next (i + 1) (by omega), M.next (i + 2) (by omega)]
  obtain ⟨s1, s2, s3⟩ := (stands_iff _ _).mp inv.stands
  refine ⟨_, { backSt u r u.flags with pc := retP pb u.pc }, hre.mono fun X hX => ⟨half_out hp.pre hX.1.1, by rw [hX.2]; exact h.seg, hX.1.2⟩, ?_, ⟨hp.jump, h.jump, fr.jump, h.urs, h.ulc, fr.loops⟩, ⟨ok, rfl⟩⟩
  exact {
    lt := h.lt, seg := rfl, pc := rfl, spc := hret, trap := hp.trap
    data := by
      refine ⟨⟨fr.a_size, fr.g_size, fun i => ?_, fun i => ?_, s3⟩, ⟨fun x hx => (nomatch hx), ?_⟩, ?_, h.data.sp, h.data.flags,
        h.data.flagsP.trans hq.2⟩
      · exact (s1 i.val).trans (dif_pos i.isLt)
      · exact (s2 i.val).trans (dif_pos i.isLt)
      · exact fr.sload
      · intro l hl
        have : l ∈ ({ r with halted := false } : MSt).inflight := hl
        rw [fr.inflight] at this; cases this
    core := ⟨fr.a_size, fr.g_size, fr.snaps_size, rfl, fr.fault, fr.vra_size, fr.vraU_size,
      ⟨inv.ready.ops, inv.ready.mode_size, inv.ready.sign1, inv.ready.sign2, inv.ready.sprec_size⟩, hmr⟩
    out := h.out, halted := h.halted, mhalted := rfl, below := h.below, rs := rfl
    among := fun x hx => (nomatch hx)
    early := fun r hr => absurd hr (h.noReg r) }

/-! ## The program -/

/-- What the joint run keeps: the text is at a bundle of its own without a jump on its way, or (never in a
run that ends) the scalar state is a trap. -/
def Keeps (T : Txt) (base : List Nat) (x : Backend.St) (F : FSt) : Prop :=
  x.trap = true ∨ ∃ i, At T base F x i ∧ Idle base F x

/-- **From every effect to the text.** `prog` in blocks, packed into `pb` (`POk`), both over at the same
places (`hout`); `T` is the text of `pb` with the kernels `I`; `s` and `F` match at C's call. If for every
choice of the kernels' effects that meets their contracts the original's scalar run returns to C well, the
run of the text returns to C well, and the states match. -/
theorem full_machine {prog : Array Op} {pb : PProg} (segs : (a : Nat) → Option (Seg prog pb a))
    (hP : POk prog pb segs) (hout : ∀ x, prog[x]? = none → pb.bundle x = none) (I : Image) (M : Img T pb I)
    (s : Backend.St) (F : FSt) (ret : Nat) (rest : List Nat) (i : Nat) (h0 : At T (ret :: rest) F s i)
    (w0 : Idle (ret :: rest) F s) (hb : Bd prog segs s.pc) (hq : s.Quiet) (hrs : ∀ x ∈ ret :: rest, Bd prog segs x)
    (hret : pb.bundle ret = none) (hd : (ret :: rest).length < 16) (Post : Backend.St → Prop)
    (hpost : ∀ t, Post t → t.rs = rest)
    (H : ∀ e : Ker × Backend.St → Backend.St, (∀ c, CallPreM c → CallOk c.1 c.2 (e c)) →
      ∃ t, Steps prog (ksOf e) s t ∧ Stopped prog t ∧ Post t) :
    ∃ t F', Reach T.P F F' ∧ Fin ret rest F' t ∧ Post t := by
  classical
  obtain ⟨φ, hφ⟩ := hP.sites
  have goal : ∀ {x : Backend.St} {j : Nat} {k : Ker}, AtCall pb (iter pb j x) k → Goal' pb (ret :: rest) (iter pb j x) :=
    fun h => .inl ⟨_, h.jsr⟩
  -- the text up to a kernel's entry
  let EntryC : Ker × Backend.St → FSt → Prop := fun c F => ∃ i, EntryK (T := T) I (ret :: rest) F c.1 c.2 i
  let adv : Backend.St → FSt → FSt := fun x F =>
    if h : ∃ F' c, CallsP pb x c ∧ Reach T.P F F' ∧ EntryC c F' then h.choose else F
  let real : Ker × Backend.St → FSt → Backend.St × FSt := fun c F =>
    if h : ∃ (y : Backend.St × FSt), Reach T.P F y.2 ∧ Keeps T (ret :: rest) y.1 y.2 ∧ CallOkP pb c y.1 then h.choose
    else ({ c.2 with trap := true }, F)
  have reach : ∀ x F c, Keeps T (ret :: rest) x F → CallsP pb x c → ∃ F', Reach T.P F F' ∧ EntryC c F' := by
    rintro x F c hk ⟨j, h1, h2⟩
    rcases hk with ht | ⟨i, ha, hw⟩
    · have := h1.trap; rw [iter_trapped ht, ht] at this; cases this
    · obtain ⟨F1, r1, f | ⟨i', a', w'⟩⟩ := run_ok M hret (W := fun _ => True) j F x i ha (.inl (.inl hw)) (goal h1) fun _ _ => trivial
      · exfalso
        obtain ⟨b, hb, -⟩ := h1.call
        rw [f.pc, hret] at hb; cases hb
      · obtain ⟨F2, r2, e2⟩ := call_ok M a' w' h1
        exact ⟨F2, r1.reach.trans r2.reach, i', by rw [← h2]; exact e2⟩
  have hadv' : ∀ x F c, Keeps T (ret :: rest) x F → CallsP pb x c → Reach T.P F (adv x F) ∧ EntryC c (adv x F) := by
    intro x F c hk hc
    obtain ⟨F', h1, h2⟩ := reach x F c hk hc
    have hex : ∃ F' c, CallsP pb x c ∧ Reach T.P F F' ∧ EntryC c F' := ⟨F', c, hc, h1, h2⟩
    have e : adv x F = hex.choose := dif_pos hex
    obtain ⟨c', k1, k2, k3⟩ := hex.choose_spec
    rw [e, callsP_det pb x c c' hc k1]; exact ⟨k2, k3⟩
  have hreal' : ∀ c F, EntryC c F → CallPreM c → Reach T.P F (real c F).2 ∧ Keeps T (ret :: rest) (real c F).1 (real c F).2 ∧
      CallOkP pb c (real c F).1 := by
    rintro c F ⟨i, he⟩ hp
    obtain ⟨F', x, h1, h2, h3, h4⟩ := back_ok M he hp
    have hex : ∃ (y : Backend.St × FSt), Reach T.P F y.2 ∧ Keeps T (ret :: rest) y.1 y.2 ∧ CallOkP pb c y.1 :=
      ⟨(x, F'), h1.reach, .inr ⟨_, h2, h3⟩, h4⟩
    have e : real c F = hex.choose := dif_pos hex
    rw [e]; exact hex.choose_spec
  obtain ⟨t, hJ, hPt⟩ := Oracle.joint_of_all (Pre := CallPreM) (callsP_det pb) (stopsP_callsP pb)
    (CallOkP pb) (Keeps T (ret :: rest)) EntryC
    (fun c => { c.1.eff c.2 with pc := retP pb c.2.pc }) (fun c hc => ⟨c.1.eff_ok c.2 hc, rfl⟩)
    adv real (fun x F c hk hc => (hadv' x F c hk hc).2)
    (fun c F he => by
      by_cases hex : ∃ (y : Backend.St × FSt), Reach T.P F y.2 ∧ Keeps T (ret :: rest) y.1 y.2 ∧ CallOkP pb c y.1
      · rw [show real c F = hex.choose from dif_pos hex]; exact hex.choose_spec.2.1
      · rw [show real c F = ({ c.2 with trap := true }, F) from dif_neg hex]; exact .inl rfl)
    (fun c F he hp => (hreal' c F he hp).2.2)
    (fun t => StoppedP pb t ∧ Post t) s F (.inr ⟨i, h0, w0⟩)
    (fun e he => by
      obtain ⟨t, h1, h2, h3⟩ := H (effAt φ e) (effAt_ok he)
      have hs : StoppedP pb t := ⟨h2.1, hout _ h2.2⟩
      have hr := packed_steps_at segs hP hφ (effAt_at φ he) h1 hb hq w0.sj h0.trap (by rw [w0.rs]; exact hrs)
        (fun _ _ _ => by rw [w0.rs]; exact hd) (.inl h2.2) h2.1
      exact ⟨t, StepsP.toRuns (fun c hc => (he c hc).pc) hr hs, hs, h3⟩)
  have conv : ∀ x F t, Oracle.Joint (CallsP pb) (StopsP pb) CallPreM adv real x F t → Keeps T (ret :: rest) x F →
      t.rs = rest → ∃ F', Reach T.P F F' ∧ Fin ret rest F' t := by
    intro x F t h
    induction h with
    | @done x F t h =>
      intro hk hr
      obtain ⟨j, h1, h2⟩ := h
      rcases hk with ht | ⟨i, ha, hw⟩
      · have := h2.1; rw [← h1, iter_trapped ht, ht] at this; cases this
      · obtain ⟨F1, r1, f | ⟨i', a', -⟩⟩ := run_ok M hret (W := fun _ => True) j F x i ha (.inl (.inl hw))
          (.inr ⟨by rw [h1]; exact h2, by rw [h1, hr]; intro e; have := congrArg List.length e; simp at this⟩) fun _ _ => trivial
        · rw [h1] at f; exact ⟨F1, r1.reach, f⟩
        · exfalso
          obtain ⟨b, hb, -⟩ := M.at_ i' a'.lt
          have := h2.2; rw [← h1, a'.spc, hb] at this; cases this
    | @call x F c t h hp _ ih =>
      intro hk hr
      obtain ⟨r1, e1⟩ := hadv' x F c hk h
      obtain ⟨r2, k2, -⟩ := hreal' c _ e1 hp
      obtain ⟨F', r3, f⟩ := ih k2 hr
      exact ⟨F', r1.trans (r2.trans r3), f⟩
  obtain ⟨F', h1, h2⟩ := conv s F t hJ (.inr ⟨i, h0, w0⟩) (hpost t hPt.2)
  exact ⟨t, F', h1, h2, hPt.2⟩

end Vspa.Pack.FullRun
