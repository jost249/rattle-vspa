/-
From the wake-up to the `done` on the whole-program machine (docs/PROOFS.md, "A program that gets a message"; docs/STARTUP.md).

`Prg.wake_source` (`Wake.lean`) speaks of the scalar machine: the stub from its `mv` on, and `rattle_complete`, `rattle_panic` and the kernels
as effects. Here all of them are texts that `Full.step` runs: the stub is a segment too, from `set.creg` at address 0 to its `done`.
`Prg.wake_full` starts in the state of a core that has just been reset or woken (`Awake`), and ends with the core asleep, in a state from
which the next go starts it again.
-/
import VspaModel.Pack.DataMemory
import VspaModel.Pack.FullLift
import VspaModel.Pack.FullLine
import VspaModel.Pack.FullTotal
import VspaModel.Pack.Wake
import VspaModel.Pack.EntryKernels

variable [Vspa.Backend.Own]

namespace Vspa.Pack.FullRun
open Vspa.Backend Vspa.Backend.FullStep Vspa.Proofs Vspa.Pack.BlockRun Vspa.Pack.PackedMachine Vspa.Pack.ProgPacked
open Vspa.Machine.Full (SOp Tgt modesOk halfAt)
open Vspa.Machine (Instr)

/-! ## The stub -/

/-- The stub at address 0 as a segment (`wakeText`): the program is segment 0, `base` the start of the stack in half-words. The
`mvip` clears `host_go`; the machine only logs it. -/
def stubSeg (base : Word) : Vspa.Machine.Full.Seg where
  p := { file := "stub", bundles := #[], labels := [("_start", 0)], loopEnd := []
         code := #[[.setCreg 22 0], [.setCreg 4 0], [], [.ipWr (.imm 2) (.reg ⟨false, 0⟩) (.imm 1)], [], [], [], [], [], [], [], [], []] }
  ext := #[[], [], [.mv ⟨false, 0⟩ (.imm 1)], [], [.mv ⟨false, 0⟩ (.imm base.toNat)], [.toSp (.reg ⟨false, 0⟩)], [], [.jsr (.loc 0 0)], [], [],
    [.done], [], []]

/-- The kernel machine with nothing under way: what a wake-up and a reset leave, but for the control registers. -/
structure Still (m : MSt) : Prop where
  a_size : m.a.size = 20
  g_size : m.g.size = 12
  snaps_size : m.snaps.size = 3
  loops : m.loops = []
  fault : m.fault = none
  vra_size : m.vra.size = 256
  vraU_size : m.vraU.size = 512
  ready : AuReady m
  sload : m.sload = []
  inflight : m.inflight = []
  jump : m.jump = none
  halted : m.halted = false

omit [Vspa.Backend.Own] in
/-- **A bundle that at most writes a control register or an IP register** (`u` is what its ops do) passes. -/
theorem Still.step {m : MSt} (h : Still m) (p : Vspa.Machine.MProg) {ins : List Instr} (hc : p.code[m.pc]? = some ins)
    (c : Std.HashMap Nat Nat) (lg : Array Vspa.Machine.IpAcc)
    (hd : ∀ s : MSt, s.creg = m.creg → s.ipLog = m.ipLog → s.g = m.g → s.k = m.k → s.fault = none →
      Vspa.Machine.dataPath p m.pc ins s = .ok { s with creg := c, ipLog := lg })
    (hi : ins = [] ∨ (∃ n v, ins = [.setCreg n v]) ∨ ∃ x y z, ins = [.ipWr x y z]) :
    ∃ m', Vspa.Machine.step p m = .ok m' ∧ Still m' ∧ m'.pc = m.pc + 1 ∧ m'.g = m.g ∧ m'.dmem = m.dmem ∧ m'.creg = c := by
  obtain ⟨d, n, h0⟩ := landed_eq m
  let T : MSt := { m with inflight := m.inflight.filter (fun l => !(l.due == 0)), dataReg := d, nco := n, creg := c, ipLog := lg }
  have hls : Vspa.Machine.landScalar ins T = T := by
    have e : T.sload = [] := h.sload
    unfold Vspa.Machine.landScalar
    rw [e]
    show ({ T with sload := [] } : MSt) = T
    rw [← e]
  have hT : Vspa.Machine.step p m = .ok (Vspa.Machine.age { T with
      pc := m.pc + 1, k := m.k + 1, loops := [], jump := none, halted := false, vHist := m.vHist.push m.vPrec }) := by
    have l1 : T.loops = [] := h.loops
    have l2 : T.jump = none := h.jump
    have hD : Vspa.Machine.dataPath p m.pc ins { m with inflight := m.inflight.filter (fun l => !(l.due == 0)), dataReg := d, nco := n } = .ok T :=
      hd _ rfl rfl rfl rfl h.fault
    unfold Vspa.Machine.step
    simp only [hc, h0]
    generalize T = T at hls l1 l2 hD ⊢
    rcases hi with rfl | ⟨a, b, rfl⟩ | ⟨a, b, c, rfl⟩ <;>
      simp only [List.find?_cons, List.find?_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.false_eq_true, if_false, hD, hls, bind, Except.bind,
        pure, Except.pure, l1, l2, Vspa.Machine.popLoops, Bool.not_false, Bool.and_false, Option.getD_none]
  refine ⟨_, hT, ?_, rfl, rfl, rfl, rfl⟩
  exact {
    a_size := h.a_size, g_size := h.g_size
    snaps_size := by show (m.snaps.map _).size = 3; simp [h.snaps_size]
    loops := rfl, fault := h.fault, vra_size := h.vra_size, vraU_size := h.vraU_size
    ready := ⟨by
      rcases h.ready.ops with e | ⟨o, r, e, e'⟩
      · left; show List.map _ m.ops = []; rw [e]; rfl
      · right; exact ⟨{ o with age := o.age + 1 }, _, by show List.map _ m.ops = _; rw [e, List.map_cons], e'⟩,
      h.ready.mode_size, h.ready.sign1, h.ready.sign2, h.ready.sprec_size⟩
    sload := by show List.map _ m.sload = []; rw [h.sload]; rfl
    inflight := by show List.map _ (m.inflight.filter _) = []; rw [h.inflight]; rfl
    jump := rfl, halted := rfl }

/-- The core at the start of the stub, the segment `k`: as a reset or a go leaves it. Nothing is said of the registers, `sp`, the flags,
the control registers but 15 (the stub does not write that one) and memory. -/
structure Awake (k : Nat) (F : FSt) : Prop where
  still : Still F.m
  seg : F.seg = k
  pc : F.m.pc = 0
  win : WinF F
  rs : F.rs = []
  /-- Entries of the hardware return stack below: none after a reset. -/
  below : F.below < 15
  jump : F.jump = none
  out : F.out = none
  halted : F.halted = false
  /-- The FFT switches are off: so after a reset, and a program leaves them so (`done_ok`). -/
  fft : F.m.cregD 15 = 0

omit [Vspa.Backend.Own] in
/-- After a reset. -/
theorem reset_awake {a g : Array Word} (ha : a.size = 20) (hg : g.size = 12) (dmem : Std.HashMap Nat Word) (sp : Word) (k : Nat) :
    Awake k { Vspa.Machine.Full.reset a g dmem sp with seg := k } := by
  obtain ⟨h1, h2, -, -⟩ := reset_rest ha hg dmem sp
  exact ⟨⟨ha, hg, h1.snaps_size, rfl, rfl, h1.vra_size, h1.vraU_size, h2, rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ _ _ h => (nomatch h), rfl, by
    show 0 < 15; omega, rfl, rfl, rfl, by simp [Vspa.Machine.Full.reset, Vspa.Machine.St.cregD, Std.HashMap.getD_insert]⟩

/-- The core at the next go: `done` leaves it all, and control is at address 0 again (ISS, docs/STARTUP.md). -/
def wakeUp (k : Nat) (F : FSt) : FSt := { F with out := none, seg := k, m := { F.m with pc := 0 } }

/-- Within the stub, before its bundle `j`. -/
structure InStub (k : Nat) (F0 F : FSt) (j : Nat) : Prop where
  still : Still F.m
  seg : F.seg = k
  pc : F.m.pc = j
  win : WinF F
  rs : F.rs = []
  below : F.below = F0.below
  jump : F.jump = none
  out : F.out = none
  halted : F.halted = false
  dmem : F.m.dmem = F0.m.dmem

variable {P : Vspa.Machine.Full.Prog} {base : Word} {k : Nat} {F0 F : FSt} {j : Nat}

omit [Vspa.Backend.Own] in
/-- One of its bundles without a jump: `m'` is what the kernel machine makes of it, `t` what the scalar op `x?` makes of that. -/
theorem stub_step (hk : P.segs[k]? = some (stubSeg base)) (q : InStub k F0 F j) {ins : List Instr} {xs : List SOp} (hc : (stubSeg base).p.code[j]? = some ins)
    (hx : (stubSeg base).ext[j]?.getD [] = xs) (hr : runs F ins xs = true) {m' : MSt} (hm : Vspa.Machine.step (stubSeg base).p F.m = .ok m')
    {t F' : FSt} (ht : xs.foldlM (Vspa.Machine.Full.exec P F) (mid F m') = .ok t) (he : Vspa.Machine.Full.control F t = .ok F') : Goes P F F' := by
  refine ⟨q.halted, q.out, step_of (by rw [q.seg]; exact hk) (by rw [q.pc, hc, hx]; exact hr) hm (by rw [q.pc, hx]; exact ht) he⟩

omit [Vspa.Backend.Own] in
theorem mid_ctl (F : FSt) (m : MSt) : (mid F m).seg = F.seg ∧ (mid F m).rs = F.rs ∧ (mid F m).below = F.below ∧ (mid F m).jump = F.jump ∧
    (mid F m).out = F.out ∧ (mid F m).halted = F.halted ∧ (mid F m).sp = F.sp := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ageFlags_ctl F
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  show (Vspa.Machine.Full.ageFlags F).sp = F.sp
  unfold Vspa.Machine.Full.ageFlags; split
  · split <;> rfl
  · rfl

omit [Vspa.Backend.Own] in
/-- The state behind such a bundle, `u` and `sp` being what the op changed. -/
theorem InStub.next (q : InStub k F0 F j) {m' u : MSt} (h : Still m') (hp : m'.pc = j + 1) (hd : m'.dmem = F.m.dmem) (sp : Word)
    (hu : u = m' ∨ ∃ r v, r.n < 12 ∧ r.isA = false ∧ u = m'.setReg r v) :
    InStub k F0 { mid F m' with m := u, sp := sp } (j + 1) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := mid_ctl F m'
  have w := (mid_outer F m').2.2 q.win
  have key : Still u ∧ u.pc = j + 1 ∧ u.dmem = m'.dmem := by
    rcases hu with rfl | ⟨r, v, -, hr, rfl⟩
    · exact ⟨h, hp, rfl⟩
    · have e : m'.setReg r v = { m' with g := m'.g.set! r.n v } := by unfold Vspa.Machine.St.setReg; rw [hr]; rfl
      rw [e]
      exact ⟨⟨h.a_size, by simp [h.g_size], h.snaps_size, h.loops, h.fault, h.vra_size, h.vraU_size,
        ⟨h.ready.ops, h.ready.mode_size, h.ready.sign1, h.ready.sign2, h.ready.sprec_size⟩, h.sload, h.inflight, h.jump, h.halted⟩, hp, rfl⟩
  obtain ⟨k1, k2, k3⟩ := key
  exact ⟨k1, a1.trans q.seg, k2, (fun x y w' e => by
    have e : (mid F m').flagsP = some (x, y, w') := e
    rw [w] at e; cases e), a2.trans q.rs, a3.trans q.below, a4.trans q.jump, a5.trans q.out, a6.trans q.halted, k3.trans (hd.trans q.dmem)⟩

omit [Vspa.Backend.Own] in
theorem runs_still {F : FSt} {ins : List Instr} {xs : List SOp} (h1 : F.jump = none) (h2 : F.m.jump = none)
    (h3 : ins.any (fun | .rts => true | _ => false) = false) (h4 : (xs.filter SOp.isJump).length ≤ 1)
    (h5 : ins.any (fun | .ldR md _ => md != .normal | _ => false) = false) (h6 : Vspa.Machine.Full.halfAu ins xs = false)
    (h7 : modesOk F.m = true ∨ (xs.isEmpty && ins.all fun | .setCreg _ _ | .nop => true | _ => false) = true) : runs F ins xs = true := by
  have a1 : Vspa.Machine.Full.jumpClash F ins xs = false := by
    unfold Vspa.Machine.Full.jumpClash
    simp only [h1, h2, Option.isSome_none, Bool.and_false, Bool.false_or, Bool.or_false]
    exact Bool.or_eq_false_iff.mpr ⟨Bool.and_eq_false_iff.mpr (.inr h3), decide_eq_false (by omega)⟩
  have a2 : Vspa.Machine.Full.h2lClash F ins = false := Bool.and_eq_false_iff.mpr (.inr h5)
  have a3 : Vspa.Machine.Full.modeClash F ins xs = false := by
    rcases h7 with h | h
    · exact Bool.and_eq_false_iff.mpr (.inl (Bool.and_eq_false_iff.mpr (.inl (by rw [h]; rfl))))
    · exact Bool.and_eq_false_iff.mpr (.inl (Bool.and_eq_false_iff.mpr (.inr (congrArg (!·) h))))
  simp only [runs, a1, a2, a3, h6]; rfl

omit [Vspa.Backend.Own] in
theorem setReg_other (m : MSt) (r : Vspa.Machine.Reg) (v : Word) : (m.setReg r v).creg = m.creg ∧ (m.setReg r v).halted = m.halted := by
  unfold Vspa.Machine.St.setReg; split <;> exact ⟨rfl, rfl⟩

omit [Vspa.Backend.Own] in
theorem modes_of {m : MSt} {c : Std.HashMap Nat Nat} (h15 : c.getD 15 0 = 0) (h : m.creg = (c.insert 22 0).insert 4 0) : modesOk m = true := by
  unfold modesOk Vspa.Machine.St.cregD
  rw [h]
  simp [Std.HashMap.getD_insert, h15]

omit [Vspa.Backend.Own] in
/-- **The stub up to the program's first bundle**: from a reset or a go, whatever the registers, `sp`, the flags and the control registers but 15 are. The program finds itself called
(`Called`), with `sp` at `base`, and returns to the stub's bundle 10. -/
theorem stub_ok (hk : P.segs[k]? = some (stubSeg base)) (hbs : base.toNat < 2 ^ 19) (h : Awake k F0) :
    ∃ Fc, Through P (fun X => X.m.dmem = F0.m.dmem ∧ X.seg = k) F0 (lift [(k, 10)] F0.below Fc) ∧ Called Fc ∧ WinF Fc ∧ Fc.below = F0.below + 1 ∧ Fc.sp = base ∧ Fc.m.dmem = F0.m.dmem ∧
      Fc.seg = 0 ∧ Fc.m.pc = 0 := by
  have q0 : InStub k F0 F0 0 := ⟨h.still, h.seg, h.pc, h.win, h.rs, rfl, h.jump, h.out, h.halted, rfl⟩
  -- a bundle without a scalar op, and one with an op that changes one register
  have empty : ∀ {F : FSt} {j : Nat} {ins : List Instr} {c : Std.HashMap Nat Nat} {lg : Array Vspa.Machine.IpAcc}, InStub k F0 F j →
      (stubSeg base).p.code[j]? = some ins → (stubSeg base).ext[j]?.getD [] = [] → runs F ins [] = true →
      (∀ s : MSt, s.creg = F.m.creg → s.ipLog = F.m.ipLog → s.g = F.m.g → s.k = F.m.k → s.fault = none →
        Vspa.Machine.dataPath (stubSeg base).p F.m.pc ins s = .ok { s with creg := c, ipLog := lg }) →
      (ins = [] ∨ (∃ n v, ins = [.setCreg n v]) ∨ ∃ x y z, ins = [.ipWr x y z]) →
      ∃ F', Goes P F F' ∧ InStub k F0 F' (j + 1) ∧ F'.m.creg = c ∧ F'.m.g = F.m.g ∧ F'.sp = F.sp := by
    intro F j ins c lg q hc hx hr hd hi
    obtain ⟨m', s1, s2, s3, s4, s5, s6⟩ := q.still.step (stubSeg base).p (ins := ins) (by rw [q.pc]; exact hc) c lg hd hi
    refine ⟨mid F m', stub_step hk q hc hx hr s1 (t := mid F m') rfl (control_none q.jump s2.halted), ?_, s6, s4, (mid_ctl F m').2.2.2.2.2.2⟩
    exact q.next s2 (by rw [s3, q.pc]) s5 (mid F m').sp (.inl rfl)
  have still0 : ∀ {F : FSt} {j : Nat}, InStub k F0 F j → (stubSeg base).p.code[j]? = some [] → ∃ m', Vspa.Machine.step (stubSeg base).p F.m = .ok m' ∧ Still m' ∧
      m'.pc = j + 1 ∧ m'.g = F.m.g ∧ m'.dmem = F.m.dmem ∧ m'.creg = F.m.creg := by
    intro F j q hc
    obtain ⟨m', s1, s2, s3, s4, s5, s6⟩ := q.still.step (stubSeg base).p (ins := []) (by rw [q.pc]; exact hc) F.m.creg F.m.ipLog
      (fun s e1 e2 _ _ _ => by rw [← e1, ← e2]; rfl) (.inl rfl)
    exact ⟨m', s1, s2, by rw [s3, q.pc], s4, s5, s6⟩
  -- the control registers
  obtain ⟨F1, r1, q1, c1, -, -⟩ := empty (c := F0.m.creg.insert 22 0) (lg := F0.m.ipLog) q0 (ins := [.setCreg 22 0]) rfl rfl
    (runs_still q0.jump q0.still.jump rfl (Nat.zero_le _) rfl rfl (.inr rfl)) (fun s e1 e2 _ _ _ => by rw [← e1, ← e2]; rfl) (.inr (.inl ⟨_, _, rfl⟩))
  obtain ⟨F2, r2, q2, c2, -, -⟩ := empty (c := F1.m.creg.insert 4 0) (lg := F1.m.ipLog) q1 (ins := [.setCreg 4 0]) rfl rfl
    (runs_still q1.jump q1.still.jump rfl (Nat.zero_le _) rfl rfl (.inr rfl)) (fun s e1 e2 _ _ _ => by rw [← e1, ← e2]; rfl) (.inr (.inl ⟨_, _, rfl⟩))
  rw [c1] at c2
  -- `mv g0, 1`
  obtain ⟨m3, s1, s2, s3, s4, s5, s6⟩ := still0 q2 rfl
  let F3 : FSt := { mid F2 m3 with m := m3.setReg ⟨false, 0⟩ (F2.m.src (.imm 1)) }
  have q3 : InStub k F0 F3 3 := q2.next s2 s3 s5 (mid F2 m3).sp (.inr ⟨_, _, by decide, rfl, rfl⟩)
  have r3 : Goes P F2 F3 := stub_step hk q2 rfl rfl (runs_still q2.jump q2.still.jump rfl (by first | exact Nat.zero_le 1 | exact Nat.le_refl 1) rfl rfl (.inl (modes_of h.fft c2))) s1 (t := F3) rfl
    (control_none q2.jump q3.still.halted)
  have c3 : F3.m.creg = (F0.m.creg.insert 22 0).insert 4 0 := (setReg_other _ _ _).1.trans (s6.trans c2)
  -- `mvip 2, g0, 1`
  obtain ⟨F4, r4, q4, c4, -, -⟩ := empty (c := F3.m.creg) (lg := F3.m.ipLog.push ⟨F3.m.k, F3.m.pc, 2, .wr F3.m.g[0]! (BitVec.ofInt 32 1)⟩) q3
    (ins := [.ipWr (.imm 2) (.reg ⟨false, 0⟩) (.imm 1)]) rfl rfl
    (runs_still q3.jump q3.still.jump rfl (Nat.zero_le _) rfl rfl (.inl (modes_of h.fft c3)))
    (fun s e1 e2 e3 e4 e5 => by rw [← e1, ← e2, ← e3, ← e4]; rfl) (.inr (.inr ⟨_, _, _, rfl⟩))
  have c4 := c4.trans c3
  -- `mv g0, base`
  obtain ⟨m5, s1, s2, s3, s4, s5, s6⟩ := still0 q4 rfl
  let F5 : FSt := { mid F4 m5 with m := m5.setReg ⟨false, 0⟩ (F4.m.src (.imm base.toNat)) }
  have q5 : InStub k F0 F5 5 := q4.next s2 s3 s5 (mid F4 m5).sp (.inr ⟨_, _, by decide, rfl, rfl⟩)
  have r5 : Goes P F4 F5 := stub_step hk q4 rfl rfl (runs_still q4.jump q4.still.jump rfl (by first | exact Nat.zero_le 1 | exact Nat.le_refl 1) rfl rfl (.inl (modes_of h.fft c4))) s1 (t := F5) rfl
    (control_none q4.jump q5.still.halted)
  have c5 : F5.m.creg = (F0.m.creg.insert 22 0).insert 4 0 := (setReg_other _ _ _).1.trans (s6.trans c4)
  have g5 : F5.m.g[0]! = base := by
    show (m5.g.set! 0 (F4.m.src (.imm base.toNat)))[0]! = base
    have := s2.g_size
    rw [src_imm (w := base) (by simp [immIs])]
    simp [Array.set!_eq_setIfInBounds, this]
  -- `mv sp, g0`
  obtain ⟨m6, s1, s2, s3, s4, s5, s6⟩ := still0 q5 rfl
  let F6 : FSt := { mid F5 m6 with sp := base }
  have q6 : InStub k F0 F6 6 := q5.next s2 s3 s5 base (.inl rfl)
  have r6 : Goes P F5 F6 := stub_step hk q5 rfl rfl (runs_still q5.jump q5.still.jump rfl (by first | exact Nat.zero_le 1 | exact Nat.le_refl 1) rfl rfl (.inl (modes_of h.fft c5))) s1 (t := F6)
    (by show Except.ok { mid F5 m6 with sp := Vspa.Backend.cutSp F5.m.g[0]! } = _; rw [g5, cutSp_of hbs]) (control_none q5.jump q6.still.halted)
  have c6 : F6.m.creg = (F0.m.creg.insert 22 0).insert 4 0 := s6.trans c5
  -- `nop`
  obtain ⟨F7, r7, q7, c7, -, p7⟩ := empty (c := F6.m.creg) (lg := F6.m.ipLog) q6 (ins := []) rfl rfl
    (runs_still q6.jump q6.still.jump rfl (Nat.zero_le _) rfl rfl (.inl (modes_of h.fft c6))) (fun s e1 e2 _ _ _ => by rw [← e1, ← e2]; rfl) (.inl rfl)
  have c7 := c7.trans c6
  have p7 : F7.sp = base := p7
  -- `jsr`
  obtain ⟨m8, s1, s2, s3, s4, s5, s6⟩ := still0 q7 rfl
  have q8 : InStub k F0 (mid F7 m8) 8 := q7.next s2 s3 s5 (mid F7 m8).sp (.inl rfl)
  have p8 : (mid F7 m8).sp = base := (mid_ctl F7 m8).2.2.2.2.2.2.trans p7
  let F8 : FSt := { mid F7 m8 with jump := some (1, .loc 0 0), rs := [(k, 10)] }
  have r8 : Goes P F7 F8 := stub_step hk q7 rfl rfl (runs_still q7.jump q7.still.jump rfl (by first | exact Nat.zero_le 1 | exact Nat.le_refl 1) rfl rfl (.inl (modes_of h.fft c7))) s1 (t := F8)
    (by
      have hlt : F7.rs.length + F7.below < 16 := by rw [q7.rs, q7.below]; have := h.below; simp; omega
      have e : Vspa.Machine.Full.exec P F7 (mid F7 m8) (.jsr (.loc 0 0)) = .ok F8 := by
        unfold Vspa.Machine.Full.exec
        simp only
        rw [if_pos hlt, q7.seg, q7.pc, q7.rs]; rfl
      show ([SOp.jsr (.loc 0 0)].foldlM (Vspa.Machine.Full.exec P F7) (mid F7 m8) : Vspa.Machine.M FSt) = _
      rw [List.foldlM_cons, e]; rfl) (control_none q7.jump s2.halted)
  have c8 : F8.m.creg = _ := s6.trans c7
  -- its delay bundles
  have jr : ∀ {F : FSt}, F.m.jump = none → modesOk F.m = true → runs F [] [] = true := fun {F} h1 h2 => by
    simp [runs, Vspa.Machine.Full.jumpClash, Vspa.Machine.Full.h2lClash, Vspa.Machine.Full.halfAu, Vspa.Machine.Full.modeClash, h2]
  obtain ⟨m9, s1, s2, s3, s4, s5, s6⟩ := still0 q8 rfl
  have q9 : InStub k F0 (mid (mid F7 m8) m9) 9 := q8.next s2 s3 s5 _ (.inl rfl)
  let F9 : FSt := { mid F8 m9 with jump := some (0, .loc 0 0) }
  have r9 : Goes P F8 F9 := ⟨q8.halted, q8.out, step_of (sg := stubSeg base) (by show P.segs[(mid F7 m8).seg]? = _; rw [q8.seg]; exact hk)
    (by show runs F8 ((stubSeg base).p.code[m8.pc]?.getD []) ((stubSeg base).ext[m8.pc]?.getD []) = true
        rw [show m8.pc = 8 from q8.pc]; exact jr q8.still.jump (modes_of h.fft c8)) s1 (t := mid F8 m9)
    (by show ((stubSeg base).ext[m8.pc]?.getD []).foldlM _ _ = _; rw [show m8.pc = 8 from q8.pc]; rfl) rfl⟩
  have c9 : F9.m.creg = _ := s6.trans c8
  have x9 := mid_ctl F8 m9
  obtain ⟨m10, s1, s2, s3, s4, s5, s6⟩ := still0 q9 rfl
  have x10 := mid_ctl F9 m10
  have c10 : m10.creg = _ := s6.trans c9
  let G : FSt := { mid F9 m10 with jump := none, seg := 0, m := { m10 with pc := 0 } }
  have r10 : Goes P F9 G := ⟨x9.2.2.2.2.2.1.trans q8.halted, x9.2.2.2.2.1.trans q8.out,
    step_of (sg := stubSeg base) (by show P.segs[(mid F8 m9).seg]? = _; rw [x9.1]; show P.segs[(mid F7 m8).seg]? = _; rw [q8.seg]; exact hk)
    (by show runs F9 ((stubSeg base).p.code[m9.pc]?.getD []) ((stubSeg base).ext[m9.pc]?.getD []) = true
        rw [show m9.pc = 9 from q9.pc]; exact jr q9.still.jump (modes_of h.fft c9)) s1 (t := mid F9 m10)
    (by show ((stubSeg base).ext[m9.pc]?.getD []).foldlM _ _ = _; rw [show m9.pc = 9 from q9.pc]; rfl)
    (by
      show Vspa.Machine.Full.goto { mid F9 m10 with jump := none } (.loc 0 0) = _
      unfold Vspa.Machine.Full.goto
      have : (!m10.loops.isEmpty) = false := by rw [s2.loops]; rfl
      show (if (!m10.loops.isEmpty) = true then _ else _) = _
      rw [this]; rfl)⟩
  have w : ∀ (F : FSt) (m : MSt), WinF F → (mid F m).flagsP = none := fun F m hw => (mid_outer F m).2.2 hw
  have w9 : WinF F9 := fun x y w' e => by
    have e : (mid F8 m9).flagsP = some (x, y, w') := e
    rw [w F8 m9 q8.win] at e; cases e
  have hG : G.rs = [(k, 10)] ∧ G.below = F0.below := ⟨x10.2.1.trans x9.2.1, x10.2.2.1.trans (x9.2.2.1.trans q8.below)⟩
  have hout : G.out = none := x10.2.2.2.2.1.trans (x9.2.2.2.2.1.trans q8.out)
  have hhal : G.halted = false := x10.2.2.2.2.2.1.trans (x9.2.2.2.2.2.1.trans q8.halted)
  refine ⟨{ G with rs := [], below := F0.below + 1 }, ?_, ?_, ?_, rfl, ?_, ?_, rfl, rfl⟩
  · have e : lift [(k, 10)] F0.below { G with rs := [], below := F0.below + 1 } = G := by
      show ({ G with rs := [(k, 10)], below := F0.below } : FSt) = G
      rw [← hG.1, ← hG.2]
    rw [e]
    exact .step ⟨rfl, h.seg⟩ r1 (.step ⟨q1.dmem, q1.seg⟩ r2 (.step ⟨q2.dmem, q2.seg⟩ r3 (.step ⟨q3.dmem, q3.seg⟩ r4 (.step ⟨q4.dmem, q4.seg⟩ r5 (.step ⟨q5.dmem, q5.seg⟩ r6
      (.step ⟨q6.dmem, q6.seg⟩ r7 (.step ⟨q7.dmem, q7.seg⟩ r8 (.step ⟨q8.dmem, q8.seg⟩ r9 (.step ⟨q9.dmem, x9.1.trans q8.seg⟩ r10 (.refl _))))))))))
  · exact {
      core := ⟨s2.a_size, s2.g_size, s2.snaps_size, s2.loops, s2.fault, s2.vra_size, s2.vraU_size,
        ⟨s2.ready.ops, s2.ready.mode_size, s2.ready.sign1, s2.ready.sign2, s2.ready.sprec_size⟩, modes_of (m := { m10 with pc := 0 }) h.fft c10⟩
      sload := s2.sload, inflight := s2.inflight, mjump := s2.jump, mhalted := s2.halted, flagsP := w F9 m10 w9, rs := rfl, jump := rfl
      out := hout, halted := hhal, below := Nat.le_add_left 1 _
      depth := by show F0.below + 1 < 16; have := h.below; omega }
  · intro x y w' e
    have e : (mid F9 m10).flagsP = some (x, y, w') := e
    rw [w F9 m10 w9] at e; cases e
  · exact x10.2.2.2.2.2.2.trans (x9.2.2.2.2.2.2.trans p8)
  · exact s5.trans (q9.dmem)

omit [Vspa.Backend.Own] in
/-- **Behind the program's return**: the core sleeps, and the next go finds it awake at address 0. -/
theorem done_ok (hk : P.segs[k]? = some (stubSeg base)) {ret : Nat} {rest : List Nat} {t : Backend.St} (f : Fin ret rest F t) (hw : WinF F) {b : Nat} (hb : b < 15) :
    ∃ F', Goes P (back k 10 [] b F) F' ∧ F'.asleep = true ∧ F'.sp = F.sp ∧ F'.m.dmem = F.m.dmem ∧ F'.below = b ∧ Awake k (wakeUp k F') := by
  have hs : F.m.sload = [] := by rw [f.data.pend.eq, f.pend]; rfl
  have hi : F.m.inflight = [] := List.eq_nil_iff_forall_not_mem.mpr fun l hl => by
    obtain ⟨p, hp, -⟩ := f.data.flying l hl; rw [f.pend] at hp; cases hp
  let D : FSt := back k 10 [] b F
  have st : Still D.m := ⟨f.core.a_size, f.core.g_size, f.core.snaps_size, f.core.loops, f.core.fault, f.core.vra_size, f.core.vraU_size,
    ⟨f.core.ready.ops, f.core.ready.mode_size, f.core.ready.sign1, f.core.ready.sign2, f.core.ready.sprec_size⟩, hs, hi, f.mj, rfl⟩
  obtain ⟨m', s1, s2, s3, s4, s5, s6⟩ := st.step (stubSeg base).p (ins := []) rfl D.m.creg D.m.ipLog (fun s e1 e2 _ _ _ => by rw [← e1, ← e2]; rfl) (.inl rfl)
  obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := mid_ctl D m'
  let F' : FSt := { mid D m' with out := some Vspa.Machine.Full.sleep }
  have g : Goes P D F' := ⟨rfl, f.out, step_of (sg := stubSeg base) hk
    (runs_still (F := D) f.fj f.mj rfl (by first | exact Nat.zero_le 1 | exact Nat.le_refl 1) rfl rfl (.inl f.core.modes)) s1 (t := F')
    (by
      show ([SOp.done].foldlM (Vspa.Machine.Full.exec P D) (mid D m') : Vspa.Machine.M FSt) = _
      have e : Vspa.Machine.Full.exec P D (mid D m') .done = .ok F' := by
        unfold Vspa.Machine.Full.exec
        have h1 : D.m.sload = [] := hs
        have h2 : D.m.inflight = [] := hi
        have h3 : D.m.loops = [] := f.core.loops
        simp only [h1, h2, h3, List.isEmpty_nil, Bool.not_true, Bool.or_false, Bool.false_eq_true, if_false]; rfl
      rw [List.foldlM_cons, e]; rfl)
    (control_none f.fj s2.halted)⟩
  refine ⟨F', g, rfl, x7, s5, x3, ?_⟩
  exact ⟨⟨s2.a_size, s2.g_size, s2.snaps_size, s2.loops, s2.fault, s2.vra_size, s2.vraU_size,
    ⟨s2.ready.ops, s2.ready.mode_size, s2.ready.sign1, s2.ready.sign2, s2.ready.sprec_size⟩, s2.sload, s2.inflight, s2.jump, s2.halted⟩, rfl, rfl,
    (fun x y w e => by
      have e : (mid D m').flagsP = some (x, y, w) := e
      rw [(mid_outer D m').2.2 hw] at e; cases e), x2, by show (mid D m').below < 15; rw [x3]; exact hb, x4.trans f.fj, rfl, x6, by
      show m'.cregD 15 = 0
      have h := f.core.modes
      unfold modesOk at h
      unfold Vspa.Machine.St.cregD at h ⊢
      rw [s6]
      exact eq_of_beq ((Bool.and_eq_true _ _).mp h).2⟩

omit [Vspa.Backend.Own] in
theorem halfAt_mem {m m' : MSt} (h : m.dmem = m'.dmem) : halfAt m = halfAt m' := by
  funext x
  have e : ∀ w, m.memWord w = m'.memWord w := fun w => by unfold Vspa.Machine.St.memWord; rw [h]
  unfold Vspa.Machine.Full.halfAt; rw [e]

open Vspa.Backend.Mir in
/-- A kernel's effect is the same beside the scalar routines. -/
theorem fok_aux {L : List Aux} (hL : AuxsOk L) {e : Ker × Backend.St → Backend.St} {g : Mir.Foreign} (h : FOk (ksOf e) g) : FOk (auxKs L (ksOf e)) g := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun vals hl s hp hI => ?_⟩
  obtain ⟨eff, he, h3⟩ := h2 vals hl s hp hI
  refine ⟨eff, ?_, h3⟩
  obtain ⟨k, hk, -⟩ := ksOf_mem _ _ _ he
  have : ∀ L' : List Aux, (∀ a ∈ L', a ∈ L) → (auxKs L' (ksOf e)).lookup g.sym = some eff := by
    intro L'; induction L' with
    | nil => exact fun _ => he
    | cons a L' ih =>
      intro ha
      show ((a.sym, a.eff) :: auxKs L' (ksOf e)).lookup g.sym = _
      rw [List.lookup_cons, beq_false_of_ne (by rw [hk]; exact (hL.ok a (ha a (List.mem_cons_self ..))).ker k)]
      exact ih fun b hb => ha b (List.mem_cons_of_mem _ hb)
  exact this L fun _ h => h

open Vspa.Backend.Mir in
/-- `complete` in a program that gets a message. -/
theorem complete_aux (q : EntryCalls.Place) (e : Ker × Backend.St → Backend.St) : FOk (auxKs (messageAux q) (ksOf e)) Mir.complete := complete_fok rfl

end Vspa.Pack.FullRun

namespace Vspa.Pack.ProgPacked
open Vspa.Backend Vspa.Backend.Mir Vspa.Backend.FullStep Vspa.Pack.BlockRun Vspa.Pack.BlockCheck Vspa.Pack.PackedMachine
  Vspa.Pack.FullRun
open Vspa.Machine.Full (halfAt)

/-- The whole image of a program that gets a message: the program, its kernels, `rattle_panic`, `rattle_complete`, the stub. -/
def messageProg (sg : Vspa.Machine.Full.Seg) (I : Image) (ks : List Ker) (q : EntryCalls.Place) (base : Word) : Vspa.Machine.Full.Prog :=
  progOf sg I ks ((messageAux q).map (·.sg) ++ [stubSeg base])

theorem messageAux_still (q : EntryCalls.Place) : ∀ a ∈ messageAux q, Vspa.Machine.Full.still a.sg.p = true := fun a ha => by
  rcases List.mem_cons.mp ha with rfl | ha
  · exact Vspa.Machine.Full.still_of rfl
  · rw [List.mem_singleton.mp ha]; exact Vspa.Machine.Full.still_of rfl

/-- The stub's segment in it. -/
def stubAt (ks : List Ker) : Nat := ks.length + 3

theorem stub_at (sg : Vspa.Machine.Full.Seg) (I : Image) (ks : List Ker) (q : EntryCalls.Place) (base : Word) :
    (messageProg sg I ks q base).segs[stubAt ks]? = some (stubSeg base) := by
  show (sg :: ((ks.map fun k => Vspa.Machine.Full.kernelSeg (I.prog k)) ++ [(replyAux q).sg, completeAux.sg, stubSeg base]))[ks.length + 2 + 1]? = _
  rw [List.getElem?_cons_succ, List.getElem?_append_right (by simp)]
  simp

namespace Prg
variable {p : Prg}

/-- What the M4 finds when the core sleeps again, `F` being the core at the wake-up. `Ret` says what is known when the program returned. -/
structure Slept (k : Nat) (lim base : Word) (Gd : Nat → Bool) (q : EntryCalls.Place) (F F' : FSt) (Ret : Prop) : Prop where
  asleep : F'.asleep = true
  sp : F'.sp = base
  /-- The next go finds it as this one did. -/
  again : Awake k (wakeUp k F')
  below : F'.below = F.below
  /-- Memory outside the stack is as before, but for the guarded region and, after a panic, `status` and `answer`. -/
  mem : ∀ y, y < base.toNat ∨ lim.toNat + stackReserve ≤ y → Gd y = false → ¬ panicVars q y → halfAt F'.m y = halfAt F.m y
  ends : (Ret ∧ ∀ y, y < base.toNat ∨ lim.toNat + stackReserve ≤ y → Gd y = false → halfAt F'.m y = halfAt F.m y) ∨
    -- `status` is 3, and `answer` the first word of the message
    (readWord (halfAt F'.m) (q.reply / 2 + 2) = 3#32 ∧ readWord (halfAt F'.m) (q.reply / 2 + 4) = readWord (halfAt F'.m) (q.message / 2))

/-- **What is known of the core before a bundle of such a run**, `F` being the core at the wake-up and `F'` at the end. In the stub memory is that of `F`, or at its `done`
that of `F'`. In between the core runs the program, with the stub's call below it, and `Vis` says where it is: in the program's own text, in a kernel and at every call memory is that of
`F` but for the stack, `Gd` and the two words that `rattle_panic` writes; or the core is in `rattle_complete` or in `rattle_panic`, with the call named. -/
inductive Moment (p : Prg) (cs : Packing) (lim base : Word) (N : Nat) (sg : Vspa.Machine.Full.Seg) (I : Image) (kers : List Ker) (Gd : Nat → Bool)
    (q : EntryCalls.Place) (F F' X : FSt) : Prop
  | before (h : halfAt X.m = halfAt F.m)
  | program (Y : FSt) (h : X = lift [(stubAt kers, 10)] F.below Y)
      (v : Vis (txtOf (pbOf (p.blks cs lim)) N sg I kers ((messageAux q).map (·.sg) ++ [stubSeg base])) I (messageAux q) (N :: List.replicate F.below N)
        (SameOut (Wr lim base.toNat Gd (panicVars q)) (halfAt F.m)) Y)
  | after (h : halfAt X.m = halfAt F'.m)

/-- **From a wake-up to the next sleep, bundle by bundle on `Machine/Full.lean`**, with every routine of the image running: the stub, the program, its kernels,
`rattle_complete` and `rattle_panic`. The run always ends in the stub's `done`. Then memory is what the MIR of the program that Rattle hands
over says, or the program panicked and the reply says so. The core is then in a state from which the next go starts it again (`Slept.again`).
Every state that the core reaches comes after the end, or `Moment` says what is known of it.

`Awake` asks nothing of the registers, `sp`, the control registers but 15 and memory. On the program: `ok`, `homed`, `packOk`, `callOk` and `textOkL` are evaluated. `hV`: the reply lies outside the stack. -/
theorem wake_ends {P : Program} {cs : Packing} {lim base : Word} (hok : p.ok lim = true) (hh : p.homed = true) (hcs : p.packOk cs lim = true)
    (hco : p.callOk = true) (hkd : p.kinds = []) (hlow : lim.toNat + 73 < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    (hb : spMax ≤ base.toNat) (hbl : base.toNat ≤ lim.toNat) (hbe : base.toNat % 2 = 0) {q : EntryCalls.Place} (hq : q.ok = true)
    (hFk : ∀ e : Ker × Backend.St → Backend.St, (∀ c, CallPreM c → CallOk c.1 c.2 (e c)) → ForeignsOk (auxKs (messageAux q) (ksOf e)) p.fns)
    (Gd : Nat → Bool) (hGt : p.onData = true → Small Gd lim) (hP : Carries Gd P p.fns) {N : Nat} (hN : (p.ops lim).length = N)
    {kers : List Ker} {sg : Vspa.Machine.Full.Seg} (hT : textOkL (pbOf (p.blks cs lim)) N kers [panicSym, completeSym] sg = true) (I : Image)
    {name : String} (hn : sg.p.labels.lookup name = some 0)
    (hV : ∀ x, panicVars q x → x < base.toNat ∨ (p.spAt base).toNat ≤ x)
    (hGd : ∀ x, Gd x = true → x < base.toNat ∨ lim.toNat ≤ x ∨ p.InArr base x)
    (F : FSt) (h : Awake (stubAt kers) F)
    (fuel : Nat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → halfAt F.m x = m x)
    (hx : execG Gd P fuel (2 * (p.spAt base).toNat) [.call 0 (.fn p.entry.name) []] e m = some (r, e1, m1)) :
    ∃ F' n, (∀ fuel, n ≤ fuel → Vspa.Machine.Full.runFuel (messageProg sg I kers q base) fuel F = .ok F' ∧
        Vspa.Machine.Full.runFuelN Target.addrBits (messageProg sg I kers q base) fuel F = .ok F') ∧
      Slept (stubAt kers) lim base Gd q F F' (r = .done ∧ ∀ y, Gd y = true → halfAt F'.m y = m1 y) ∧
      -- a program that returns, with room on the stack and no function that checks its own frame, does not come to `rattle_panic`
      (r = .done → p.chk = [] → Room lim (p.spAt base) p.needE → ∀ y, Gd y = true → halfAt F'.m y = m1 y) ∧
      ∀ X, Reach (messageProg sg I kers q base) F X → Reach (messageProg sg I kers q base) F' X ∨ Moment p cs lim base N sg I kers Gd q F F' X := by
  obtain ⟨hck, hop, hPK, h0, h40⟩ := packOk_spec hcs
  have hsz : (opsOf (p.blks cs lim)).toArray.size = N := by rw [hop, List.size_toArray, opsF_length]; exact hN
  have hk := stub_at sg I kers q base
  obtain ⟨Fc, g1, hc, hw, c1, c2, c3, c4, c5⟩ := stub_ok hk (by omega) h
  have hmF : halfAt Fc.m = halfAt F.m := halfAt_mem c3
  have hmS : (scalarOf N Fc).mem = halfAt F.m := by rw [← hmF]; funext x; exact (halfAt_eq (scalarOf_match hc N).regs x).symm
  have hsp : (scalarOf N Fc).sp = base := c2
  have hrs : (scalarOf N Fc).rs = N :: List.replicate (Fc.below - 1) N := by
    show List.replicate Fc.below N = _
    rw [← List.replicate_succ, Nat.sub_add_cancel hc.below]
  have hcall : p.callOf (scalarOf N Fc) = [.call 0 (.fn p.entry.name) []] := by unfold callOf; rw [hkd]; rfl
  obtain ⟨f, ea, r1, e2, m0, m2, he, hm0, hbd, hm2, hr, d1, d2⟩ := body_of_sourceA (ok_P hok) hh hco (by omega) Gd hP (scalarOf N Fc) (by rw [hsp]; exact hbl)
    (by rw [hsp]; exact hGd) fuel e m r e1 m1 (by rw [hmS]; exact hAg) (by rw [hsp, hcall]; exact hx)
  obtain ⟨F1, t, n, -, g2, fin, p1, p2, p3⟩ := full_runL (L := messageAux q) (segsOf (p.blks cs lim)) hPK hsz
    (fun x => pbOf_out hck) (MemRun.memOk_of_check hck) (messageAux_ok q) hT I [stubSeg base] Fc hc (bd_of_isStart hck h0)
    (fun t => t.sp = base ∧
      ((r1 = .ret (t.g (wr 0)) ∧ (∀ x, Gd x = true → t.mem x = m1 x) ∧
          ∀ y, y < base.toNat ∨ lim.toNat + stackReserve ≤ y → Gd y = false → t.mem y = halfAt F.m y) ∨
        ((∃ u : Backend.St, t.mem = (panicEff q u).mem ∧ t.g (wr 0) = (panicEff q u).g (wr 0)) ∧
          ∀ y, y < base.toNat ∨ lim.toNat + stackReserve ≤ y → Gd y = false → ¬ panicVars q y → t.mem y = halfAt F.m y)) ∧
      ∀ v, r1 = .ret v → p.chk = [] → Room lim (p.spAt base) p.needE → ∀ x, Gd x = true → t.mem x = m1 x)
    (fun eff heff => by
      obtain ⟨t, W, b1, b2, b3, b4, b5, b6, b7, b8⟩ := steps_totalIn hok hh (by omega) hfr (hFk eff heff) _ hGt
        (show (auxKs (messageAux q) (ksOf eff)).lookup panicSym = some (panicEff q) from rfl) (panicReply_ok q) (by decide) (scalarOf N Fc) rfl ⟨rfl, rfl⟩ rfl rfl
        (by rw [hsp]; exact hV) N _ hrs (Nat.le_of_eq hN) (by rw [hsp]; exact hb) (by rw [hsp]; exact hbl) (by rw [hsp]; omega) (by rw [hsp]; exact hbe)
        (by rw [hkd]; exact Nat.zero_le _) d1 (Go := Gd) (fun _ => bodyG_of) d2 f _ (fun _ => rfl) ea m0 r1 e2 m2 hm0 he hbd
        (hr.imp (fun h => h.1) fun ⟨v, q, _⟩ => ⟨v, q⟩)
      -- with room the run is that of `steps_returns`, as both stop outside the program
      have b9 : ∀ v, r1 = .ret v → p.chk = [] → Room lim (p.spAt base) p.needE → ∀ x, Gd x = true → t.mem x = m1 x := by
        intro v hv hck' hroom x hg
        subst hv
        obtain ⟨t', c1', c2', -, -, -, -, -, -, c8', c9'⟩ := steps_returns hok hck' (by omega) hfr (hFk eff heff) _ (small_arr hGt (fun _ => by have := frame_fits hok hck' (sp := (scalarOf N Fc).sp) (by rw [hsp]; exact hroom); omega) d2) (scalarOf N Fc) rfl ⟨rfl, rfl⟩ rfl rfl
          N _ hrs (Nat.le_of_eq hN) (by rw [hsp]; exact hb) (by rw [hsp]; omega) (by rw [hsp]; exact hbe)
          (by rw [hkd]; exact Nat.zero_le _) (by rw [hsp]; exact hroom) d1 f _ (fun _ => rfl) ea m0 v e2 m2 hm0 he hbd
        have hsN : ∀ x, x = N → (p.opsF lim).toArray[x]? = none := fun x hx =>
          Array.getElem?_eq_none (by rw [List.size_toArray, opsF_length]; omega)
        rw [Steps.stop_unique b1.any c1' b7 c8' (hsN _ b2) (hsN _ c2'), c9' x (bodyG_of hg), hm2 x hg]
      have b1 := b1.mono (Wr.toV (b8.imp (fun h => h.1) fun h => h.1))
      have b8 := b8.imp (fun h => h.2) (fun h => h.2)
      have b8 := b8.imp (fun ⟨z1, z2, z3⟩ => And.intro z1 (And.intro (fun x hg => (z2 x (bodyG_of hg)).trans (hm2 x hg)) z3)) id
      rw [hsp] at b4 b8
      rw [hmS] at b8
      exact ⟨t, by rw [hop]; exact b1, ⟨b7, by rw [hop, b2]; exact Array.getElem?_eq_none (by rw [List.size_toArray, opsF_length]; omega)⟩,
        by rw [b3, hrs]; rfl, b4, b8, b9⟩) hn
  have e2 : ({ Fc with seg := 0, m := { Fc.m with pc := 0 } } : FSt) = Fc := by
    obtain ⟨m, sg', sp, fl, fp, rs, b, j, g, o, out, hh⟩ := Fc
    have h1 : sg' = 0 := c4
    have h2 : m.pc = 0 := c5
    subst h1
    show (⟨{ m with pc := 0 }, 0, sp, fl, fp, rs, b, j, g, o, out, hh⟩ : FSt) = _
    rw [← h2]
  rw [e2] at g2
  obtain ⟨g3, hw1⟩ := g2.lift (stubAt kers) 10 [] F.below hc.halted (by rw [c1]; simp; omega) fin.halted fin.core.loops hw
  obtain ⟨F', g4, s1, s2, s3, s4, s5⟩ := done_ok hk fin hw1 h.below
  have hF' : F'.out.isSome = true := by
    cases ho : F'.out with
    | some => rfl
    | none => unfold Vspa.Machine.Full.St.asleep at s1; rw [ho] at s1; cases s1
  obtain ⟨n', hn'⟩ := (g1.reach.trans (g3.reach.trans (.one g4))).fuelOut hF' s5.still.fault
  -- the same with the chip's bits in the address registers: the stub's and the program's own steps are scalar, and the kernels' fit
  have fS : ∀ X : FSt, X.seg = stubAt kers → Vspa.Machine.Full.Fit Target.addrBits (messageProg sg I kers q base) X := fun X hX sg' h => by
    rw [hX, hk] at h; cases h; exact Vspa.Machine.Full.Fit.still (Vspa.Machine.Full.still_of rfl) _
  have hs := textOk_still (Bool.and_eq_true _ _ ▸ hT : _ ∧ _).1
  have hb := fun fuel => (((g1.mono fun X h => fS X h.2).trans (g3.mono (W := Vspa.Machine.Full.Fit Target.addrBits (messageProg sg I kers q base)) fun X ⟨Y, v, e⟩ => by
    subst e; exact v.fit rfl hs (messageAux_still q) (kersFit I))).trans (.step (fS _ rfl) g4 (.refl _))).runN (fun _ h => h) (.inr hF') fuel
  have hm : halfAt F'.m = t.mem := by
    rw [halfAt_mem s3]; funext x; exact halfAt_eq fin.data.regs x
  refine ⟨F', n', fun fuel hf => ⟨hn' fuel hf, (hb fuel).trans (hn' fuel hf)⟩, ⟨s1, by rw [s2, fin.data.sp, p1], s5, s4, fun y hy hg hv => ?_, ?_⟩, fun hd hck' hroom y hg => ?_, fun X hX => ?_⟩
  rotate_right 2
  · rcases hr with ⟨-, h⟩ | ⟨v, h, -⟩
    · rw [hd] at h; cases h
    · rw [hm]; exact p3 v h hck' hroom y hg
  · rcases g1.all hX with h | hX
    · exact .inr (.before (halfAt_mem h.1))
    rcases g3.all hX with ⟨Y, v, rfl⟩ | hX
    · refine .inr (.program Y rfl ?_)
      have hb1 : Fc.below - 1 = F.below := by rw [c1]; rfl
      rw [hmF, hb1, hsp] at v
      exact v
    cases hX with
    | refl => exact .inr (.after (halfAt_mem s3).symm)
    | step g r =>
      have e := g4.2.2.symm.trans g.2.2
      cases e; exact .inl r
  · rw [hm]
    rcases p2 with ⟨-, -, z⟩ | ⟨-, z⟩
    · exact z y hy hg
    · exact z y hy hg hv
  · rw [hm]
    rcases p2 with ⟨z1, z2, z3⟩ | ⟨⟨u, z1, -⟩, -⟩
    · refine .inl ⟨⟨?_, z2⟩, z3⟩
      rcases hr with q | ⟨v, -, q2, -⟩
      · rw [q.1] at z1; exact Mir.Res.noConfusion z1
      · exact q2
    · right
      simp only [EntryCalls.Place.ok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
      obtain ⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩ := hq
      have eR : (repAt q).toNat = q.reply / 2 := by unfold repAt; rw [BitVec.toNat_ofNat]; omega
      have eM : (msgAt q).toNat = q.message / 2 := by unfold msgAt; rw [BitVec.toNat_ofNat]; omega
      have z1 : t.mem = writeWord (writeWord u.mem (q.reply / 2 + 2) 3#32) (q.reply / 2 + 4) (readWord u.mem (q.message / 2)) := by
        have r2 : ((repAt q).toNat + 2) % 2 ^ 31 = q.reply / 2 + 2 := by rw [eR]; exact Nat.mod_eq_of_lt (by omega)
        have r4 : ((repAt q).toNat + 4) % 2 ^ 31 = q.reply / 2 + 4 := by rw [eR]; exact Nat.mod_eq_of_lt (by omega)
        have r0 : ((msgAt q).toNat + 0) % 2 ^ 31 = q.message / 2 := by rw [eM]; exact Nat.mod_eq_of_lt (by omega)
        rw [z1, ← r2, ← r4, ← r0]; rfl
      rw [z1]
      refine ⟨by rw [readWord_writeWord_ne _ _ _ _ (by omega), readWord_writeWord], ?_⟩
      rw [readWord_writeWord, readWord_writeWord_ne _ _ _ _ (by omega), readWord_writeWord_ne _ _ _ _ (by omega)]

/-- `wake_ends` without the last word on the panic: `status` is 3 after one, whatever the reason. -/
theorem wake_full {P : Program} {cs : Packing} {lim base : Word} (hok : p.ok lim = true) (hh : p.homed = true) (hcs : p.packOk cs lim = true)
    (hco : p.callOk = true) (hkd : p.kinds = []) (hlow : lim.toNat + 73 < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    (hb : spMax ≤ base.toNat) (hbl : base.toNat ≤ lim.toNat) (hbe : base.toNat % 2 = 0) {q : EntryCalls.Place} (hq : q.ok = true)
    (hFk : ∀ e : Ker × Backend.St → Backend.St, (∀ c, CallPreM c → CallOk c.1 c.2 (e c)) → ForeignsOk (auxKs (messageAux q) (ksOf e)) p.fns)
    (Gd : Nat → Bool) (hD : InDataMemory Gd lim) (hP : Carries Gd P p.fns) {N : Nat} (hN : (p.ops lim).length = N)
    {kers : List Ker} {sg : Vspa.Machine.Full.Seg} (hT : textOkL (pbOf (p.blks cs lim)) N kers [panicSym, completeSym] sg = true) (I : Image)
    {name : String} (hn : sg.p.labels.lookup name = some 0)
    (hV : ∀ x, panicVars q x → x < base.toNat ∨ (p.spAt base).toNat ≤ x)
    (hGd : ∀ x, Gd x = true → x < base.toNat ∨ lim.toNat ≤ x ∨ p.InArr base x)
    (F : FSt) (h : Awake (stubAt kers) F)
    (fuel : Nat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → halfAt F.m x = m x)
    (hx : execG Gd P fuel (2 * (p.spAt base).toNat) [.call 0 (.fn p.entry.name) []] e m = some (r, e1, m1)) :
    ∃ F' n, (∀ fuel, n ≤ fuel → Vspa.Machine.Full.runFuel (messageProg sg I kers q base) fuel F = .ok F' ∧
        Vspa.Machine.Full.runFuelN Target.addrBits (messageProg sg I kers q base) fuel F = .ok F') ∧
      Slept (stubAt kers) lim base Gd q F F' (r = .done ∧ ∀ y, Gd y = true → halfAt F'.m y = m1 y) ∧
      ∀ X, Reach (messageProg sg I kers q base) F X → Reach (messageProg sg I kers q base) F' X ∨ Moment p cs lim base N sg I kers Gd q F F' X := by
  have hGt := fun (_ : p.onData = true) => hD.small
  obtain ⟨F', n, h1, h2, -, h3⟩ := wake_ends hok hh hcs hco hkd hlow hfr hb hbl hbe hq hFk Gd hGt hP hN hT I hn hV hGd F h fuel e m r e1 m1 hAg hx
  exact ⟨F', n, h1, h2, h3⟩

/-- **At every moment `answer` tells the M4 the truth**, for the run of `wake_full`: the core is in `rattle_complete`, entered at `E` with the reply at `h` and
the request in `g0`. If `answer` is the request now, and was not at that call, then `value` and `status` are written, and all other memory is that of the call. -/
theorem told_moment {p : Prg} {cs : Packing} {lim base : Word} {N : Nat} {sg : Vspa.Machine.Full.Seg} {I : Image} {kers : List Ker} {q : EntryCalls.Place}
    {F E Y : FSt} {u : Backend.St} {i : Nat}
    (e : Entry (T := txtOf (pbOf (p.blks cs lim)) N sg I kers ((messageAux q).map (·.sg) ++ [stubSeg base])) completeAux.sg 0 (N :: List.replicate F.below N) E u i)
    (hf : u.flagsP = none) (w : completeAux.way u Y) {h : Nat} (hh : (E.m.a[0]!).toNat = h) (he : h % 2 = 0) (hb : h + 6 ≤ 2 ^ 31)
    (hold : readWord (halfAt E.m) (h + 4) ≠ E.m.g[0]!) (hnew : readWord (halfAt (lift [(stubAt kers, 10)] F.below Y).m) (h + 4) = E.m.g[0]!) :
    readWord (halfAt (lift [(stubAt kers, 10)] F.below Y).m) h = E.m.g[2]! ∧ readWord (halfAt (lift [(stubAt kers, 10)] F.below Y).m) (h + 2) = E.m.g[1]! ∧
      ∀ x, x < h ∨ h + 6 ≤ x → halfAt (lift [(stubAt kers, 10)] F.below Y).m x = halfAt E.m x :=
  told_state e hf hh he hb hold w hnew

end Prg

end Vspa.Pack.ProgPacked
