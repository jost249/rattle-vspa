/-
The packed program with its kernels on the kernels' own machine model (docs/PROOFS.md, "The kernels
in the run").

`Backend/KernelMachine.lean` runs unpacked scalar code and kernels jointly (`StepsM`). Here the
scalar code is packed: `StepsMP` is the joint run of `StepsP` (`BlockRun.lean`), bundle by bundle,
and `Machine.run` of a kernel's text at each call. `packed_machine` is about any program in blocks
(`POk`): if the *original* ends well for every choice of the kernels' effects that meets their
contracts, the packed program ends well with the kernels' own runs.

The two programs call a kernel at different addresses, and what the kernel does may depend on the
whole joint state. So the effects of the packed run's calls are chosen first, and the original gets
the same ones through the map of the call sites (`Sites`, `KsAt`, `packed_steps_at`).

Trusted: `tickB`, what a scalar bundle does to the kernel machine's state (as `tick` for one op).
-/
import VspaModel.Backend.KernelMachine
import VspaModel.Pack.BlockRun

variable [Vspa.Backend.Own]

namespace Vspa.Pack.PackedMachine
open Vspa.Backend Vspa.Proofs Vspa.Pack.BlockRun Vspa.Pack.ScalarSim Vspa.Pack.BlockEnd

/-! ## One bundle on both machines -/

/-- `older` for the loads of a bundle. -/
def olderB (ls : List Nat) (m : MSt) : MSt :=
  Vspa.Machine.age { Vspa.Machine.landData m with
    k := m.k + 1, vHist := m.vHist.push m.vPrec,
    inflight := (Vspa.Machine.landData m).inflight ++ ls.flatMap fun a => ldLine m (some a) }

omit [Vspa.Backend.Own] in
theorem olderB_eq (ls : List Nat) (m : MSt) : ∃ d, olderB ls m =
    olderW m (m.inflight.filter (fun l => !(l.due == 0)) ++ ls.flatMap fun a => ldLine m (some a)) d := by
  unfold olderB Vspa.Machine.landData
  rw [List.partition_eq_filter_filter]
  exact ⟨_, rfl⟩

/-- The words `ws` as in the scalar state (`withWord`). -/
def withWords (s : Backend.St) (ws : List (Nat × Bool)) (m : MSt) : MSt :=
  ws.foldl (fun m w => withWord s (some w) m) m

/-- The kernel machine over the scalar bundle `b`, which takes the scalar state from `s` to `s'`:
registers and written words follow `s'`, everything else is one bundle older; behind a scalar load
its line is in flight. -/
def tickB (b : List Op) (s s' : Backend.St) (m : MSt) : MSt :=
  withWords s' (b.filterMap (Op.writes s)) (withRegs s' (olderB (b.filterMap (Op.loads s)) m))

omit [Vspa.Backend.Own] in
/-- With one op it is `tick`. -/
theorem tickB_single (op : Op) (s s' : Backend.St) (m : MSt) : tickB [op] s s' m = tick op s s' m := by
  have h1 : olderB ([op].filterMap (Op.loads s)) m = older (op.loads s) m := by
    unfold olderB older
    cases h : op.loads s <;> simp [h, ldLine]
  unfold tickB tick
  rw [h1]
  cases h : op.writes s <;> simp [h, withWords, withWord]

omit [Vspa.Backend.Own] in
theorem withWords_eq (s : Backend.St) : ∀ (ws : List (Nat × Bool)) (m : MSt), withWords s ws m =
    { m with dmem := (withWords s ws m).dmem, dmemU := (withWords s ws m).dmemU }
  | [], _ => rfl
  | w :: ws, m => by
    have h := withWords_eq s ws (withWord s (some w) m)
    exact h

omit [Vspa.Backend.Own] in
theorem withWords_mem (s : Backend.St) (w : Nat) : ∀ (ws : List (Nat × Bool)) (m : MSt),
    (withWords s ws m).memWord w = if w ∈ ws.map (·.1) then readWord s.mem (2 * w) else m.memWord w
  | [], _ => by simp [withWords]
  | x :: ws, m => by
    show (withWords s ws (withWord s (some x) m)).memWord w = _
    rw [withWords_mem s w ws, withWord_mem]
    by_cases h1 : w ∈ ws.map (·.1)
    · rw [if_pos h1, if_pos (by rw [List.map_cons]; exact List.mem_cons_of_mem _ h1)]
    · rw [if_neg h1]
      by_cases h2 : x.1 = w
      · rw [if_pos (by rw [← h2]; rfl), if_pos (by rw [List.map_cons, h2]; exact List.mem_cons_self ..)]
      · rw [if_neg (by simpa using h2), if_neg]
        rw [List.map_cons, List.mem_cons]; rintro (h | h)
        · exact h2 h.symm
        · exact h1 h

omit [Vspa.Backend.Own] in
theorem withWords_memU (s : Backend.St) (w : Nat) : ∀ (ws : List (Nat × Bool)) (m : MSt),
    w ∉ ws.map (·.1) → (withWords s ws m).memWordU w = m.memWordU w
  | [], _, _ => rfl
  | x :: ws, m, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    exact (withWords_memU s w ws _ h.2).trans (withWord_memU _ _ _ _ (by simpa using fun e => h.1 e.symm))

omit [Vspa.Backend.Own] in
/-- What one op of a bundle leaves in memory outside the word it writes. -/
theorem exec_mem (s t : Backend.St) (op : Op) (w : Nat) (h : (op.writes s).map (·.1) ≠ some w) :
    readWord (exec s t op).mem (2 * w) = readWord t.mem (2 * w) := by
  have hw : ∀ (d : G) (v : Word) (n : Nat), (t.write d v n).mem = t.mem := by
    intro d v n; unfold St.write; split <;> rfl
  have full : ∀ a v, a / 2 ≠ w → readWord (writeWord t.mem a v) (2 * w) = readWord t.mem (2 * w) :=
    fun a v h => Mir.readWord_writeWord_ne _ _ _ _ (by omega)
  have half : ∀ a v, a / 2 ≠ w → readWord (updMem t.mem a v) (2 * w) = readWord t.mem (2 * w) := by
    intro a v h
    simp only [readWord, updMem]
    rw [if_neg (by omega), if_neg (by omega)]
  cases op with
  | st | stSp | stSpUp | stSpA | stPost | stx2 =>
    simp only [Op.writes, Option.map_some, ne_eq, Option.some.injEq] at h
    exact full _ _ h
  | sth | sthSp | sthPost | sthx =>
    simp only [Op.writes, Option.map_some, ne_eq, Option.some.injEq] at h
    exact half _ _ h
  | mvc c d r => simp only [exec]; split <;> first | rw [hw] | rfl
  | mvci c d v => simp only [exec]; split <;> first | rw [hw] | rfl
  | aluc c o d x y => simp only [exec]; split <;> first | rw [hw] | rfl
  | aluci c o d x v => simp only [exec]; split <;> first | rw [hw] | rfl
  | jmpc c t => simp only [exec]; split <;> rfl
  | jsr t => simp only [exec]; split <;> rfl
  | rts => simp only [exec]; split <;> rfl
  | setLoop r => simp only [exec]; split <;> rfl
  | loopEnd t => simp only [exec]; repeat' split
                 all_goals rfl
  | _ => simp only [exec] <;> first | rw [hw] | rfl

omit [Vspa.Backend.Own] in
theorem execs_mem (s : Backend.St) (w : Nat) : ∀ (b : List Op) (t : Backend.St),
    w ∉ (b.filterMap (Op.writes s)).map (·.1) →
    readWord (b.foldl (exec s) t).mem (2 * w) = readWord t.mem (2 * w)
  | [], _, _ => rfl
  | op :: b, t, h => by
    have h1 : (op.writes s).map (·.1) ≠ some w := by
      intro e; apply h
      cases ho : op.writes s with
      | none => rw [ho] at e; cases e
      | some x =>
        rw [ho] at e
        rw [List.filterMap_cons_some ho, List.map_cons]
        exact (Option.some.inj e) ▸ List.mem_cons_self ..
    have h2 : w ∉ (b.filterMap (Op.writes s)).map (·.1) := by
      intro e; apply h
      cases ho : op.writes s with
      | none => rw [List.filterMap_cons_none ho]; exact e
      | some x => rw [List.filterMap_cons_some ho, List.map_cons]; exact List.mem_cons_of_mem _ e
    exact (execs_mem s w b _ h2).trans (exec_mem s t op w h1)

omit [Vspa.Backend.Own] in
/-- Register writes in flight stay, and a load's goes in flight. -/
theorem exec_pending (s t : Backend.St) (op : Op) :
    (∀ p ∈ t.pending, p ∈ (exec s t op).pending) ∧
      (∀ a, op.loads s = some a → ∃ p ∈ (exec s t op).pending, p.2.2 = 3) := by
  have hw : ∀ d v n x, x ∈ t.pending → x ∈ (t.write d v n).pending := by
    intro d v n x hx; unfold St.write; split
    · exact hx
    · exact List.mem_append_left _ hx
  have h3 : ∀ d v, ∃ p ∈ (t.write d v 3).pending, p.2.2 = 3 := by
    intro d v; exact ⟨(d, v, 3), List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
  refine ⟨fun p h => ?_, fun a hl => ?_⟩
  · cases op <;> simp only [exec] <;> (repeat' split) <;> first | exact h | exact hw _ _ _ _ h
  · cases op <;> first | exact h3 _ _ | cases hl

omit [Vspa.Backend.Own] in
theorem execs_pending (s : Backend.St) : ∀ (b : List Op) (t : Backend.St),
    (∀ p ∈ t.pending, p ∈ (b.foldl (exec s) t).pending) ∧
      (∀ a ∈ b.filterMap (Op.loads s), ∃ p ∈ (b.foldl (exec s) t).pending, p.2.2 = 3)
  | [], _ => ⟨fun _ h => h, fun _ h => nomatch h⟩
  | op :: b, t => by
    obtain ⟨h1, h2⟩ := exec_pending s t op
    obtain ⟨i1, i2⟩ := execs_pending s b (exec s t op)
    refine ⟨fun p h => i1 p (h1 p h), fun a ha => ?_⟩
    cases ho : op.loads s with
    | none => rw [List.filterMap_cons_none ho] at ha; exact i2 a ha
    | some x =>
      rw [List.filterMap_cons_some ho] at ha
      rcases List.mem_cons.mp ha with rfl | ha
      · obtain ⟨p, hp, h3⟩ := h2 _ ho; exact ⟨p, i1 p hp, h3⟩
      · exact i2 a ha

omit [Vspa.Backend.Own] in
/-- `tickB` is a scalar gap of one bundle. -/
theorem tickB_gap (b : List Op) (s s' : Backend.St) (m : MSt) :
    Gap (fun w => w ∈ (b.filterMap (Op.writes s)).map (·.1)) 1 m (tickB b s s' m) := by
  obtain ⟨d, hd⟩ := olderB_eq (b.filterMap (Op.loads s)) m
  constructor
  case mem => intro w hw; unfold tickB; rw [hd, withWords_mem, if_neg hw]; exact older_mem _ _ _ _ _
  case memU =>
    intro w hw; unfold tickB; rw [hd, withWords_memU _ _ _ _ hw]
    unfold Vspa.Machine.St.memWordU; rw [older_dmem, older_dmemU]
  case nco => unfold tickB; rw [hd, withWords_eq]; dsimp only [withRegs, olderW, ncoAgeN]
  all_goals (unfold tickB; rw [hd, withWords_eq]; dsimp only [withRegs, olderW])

omit [Vspa.Backend.Own] in
/-- **A bundle keeps the two states together.** -/
theorem tickB_inv {s s' : Backend.St} {m : MSt} (b : List Op) (h : Backend.Inv s m) (ha : s'.a = (stepB s b).a)
    (hg : s'.g = (stepB s b).g) (hm : s'.mem = (stepB s b).mem)
    (hp : s'.pending = (stepB s b).pending) : Backend.Inv s' (tickB b s s' m) := by
  have F := h.fresh
  obtain ⟨d, hd⟩ := olderB_eq (b.filterMap (Op.loads s)) m
  refine ⟨?_, ?_, (tickB_gap b s s' m).ready h.ready, ?_⟩
  · rw [stands_iff]
    refine ⟨fun i => ?_, fun i => ?_, fun w => ?_⟩
    · unfold tickB; rw [hd, withWords_eq]; dsimp only [withRegs]; exact ofFn_get _ _
    · unfold tickB; rw [hd, withWords_eq]; dsimp only [withRegs]; exact ofFn_get _ _
    · unfold tickB; rw [hd, withWords_mem]
      split
      · rfl
      · next hw =>
        rw [hm, show (stepB s b).mem = (b.foldl (exec s) (age s)).mem from rfl, execs_mem s w b _ hw, older_mem]
        exact ((stands_iff _ _).mp h.stands).2.2 w
  · unfold tickB; rw [hd, withWords_eq]
    dsimp only [withRegs, olderW]
    exact { a_size := by simp, g_size := by simp,
            snaps_size := by simp [F.snaps_size],
            halted := F.halted, jump := F.jump, loops := F.loops,
            sload := by show List.map _ m.sload = []; rw [F.sload]; rfl,
            inflight := rfl,
            fault := F.fault, vra_size := F.vra_size, vraU_size := F.vraU_size }
  · have e : (tickB b s s' m).inflight = (m.inflight.filter (fun l => !(l.due == 0)) ++
        (b.filterMap (Op.loads s)).flatMap fun a => ldLine m (some a)).map
        fun l => { l with due := l.due - 1 } := by
      unfold tickB; rw [hd, withWords_eq]; dsimp only [withRegs, olderW]
    rw [e, hp]
    intro l hl
    obtain ⟨P1, P2⟩ := execs_pending s b (age s)
    obtain ⟨l0, h0, rfl⟩ := List.mem_map.mp hl
    rcases List.mem_append.mp h0 with h0 | h0
    · obtain ⟨h1, h2⟩ := List.mem_filter.mp h0
      have h2 : l0.due ≠ 0 := by simpa using h2
      obtain ⟨p, hp1, hp2⟩ := h.flying l0 h1
      refine ⟨(p.1, p.2.1, p.2.2 - 1), P1 _ ?_, by show l0.due - 1 + 1 ≤ p.2.2 - 1; omega⟩
      show _ ∈ (s.pending.filter _).map _
      exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp1, decide_eq_true (show 1 < p.2.2 by omega)⟩, rfl⟩
    · obtain ⟨a, ha, h0⟩ := List.mem_flatMap.mp h0
      cases List.mem_singleton.mp h0
      obtain ⟨p, hp1, hp2⟩ := P2 a ha
      exact ⟨p, hp1, by show 3 - 1 + 1 ≤ p.2.2; omega⟩

/-! ## The joint run -/

/-- The kernel machine beside one step of the packed program (`oneP`). -/
def oneM (pb : PProg) (s : Backend.St) (m : MSt) : MSt :=
  if s.trap then m else
  match pb.bundle s.pc with
  | none => m
  | some b => tickB b { s with jump := none } (oneP pb s) m

/-- The scalar state at a kernel's entry, called from `s`: the call's bundle and its two empty delay
bundles are over. -/
def kentryP (s : Backend.St) : Backend.St := age (age (age s))

/-- The kernel machine over these three bundles. -/
def kentryPM (s : Backend.St) (m : MSt) : MSt :=
  tick .nop (age (age s)) (kentryP s) (tick .nop (age s) (age (age s)) (tick .nop s (age s) m))

/-- Where the call at `p` returns to. -/
def retP (pb : PProg) (p : Nat) : Nat := pb.next (pb.next (pb.next p))

/-- The packed program is at a call of `k`. -/
structure AtCall (pb : PProg) (s : Backend.St) (k : Ker) : Prop where
  /-- An entry of the return stack is free. -/
  room : s.rs.length < 16
  trap : s.trap = false
  jump : s.jump = none
  call : ∃ b, pb.bundle s.pc = some b ∧ b.filter notNop = [.jsrExt k.sym]

/-- **The run of the packed program and its kernels, each on its machine model.** `fl` gives the
scalar flags after a kernel, which no contract fixes. A step over the bundle of a call ends in a
trap, from which nothing goes on: the run takes `call` there. -/
inductive StepsMP (pb : PProg) (I : Image) (fl : Ker → Backend.St → MSt → Word × FlagY) :
    Backend.St → MSt → Backend.St → MSt → Prop
  | refl (s : Backend.St) (m : MSt) : StepsMP pb I fl s m s m
  /-- One bundle. -/
  | step {s t : Backend.St} {m n : MSt} (rest : StepsMP pb I fl (oneP pb s) (oneM pb s m) t n) :
      StepsMP pb I fl s m t n
  /-- A kernel: the call's bundle and its delay slots, then the kernel's text on the kernel machine
  from its entry to its return. -/
  | call {s t : Backend.St} {m n r : MSt} (k : Ker) (hc : AtCall pb s k)
      (hr : Vspa.Machine.run (I.prog k) k.spec.entry (kentryPM s m) = .ok r)
      (rest : StepsMP pb I fl
        { backSt (kentryP s) r (fl k (kentryP s) (kentryPM s m)) with pc := retP pb s.pc }
        { r with halted := false } t n) : StepsMP pb I fl s m t n

/-- The packed program is over. -/
def StoppedP (pb : PProg) (t : Backend.St) : Prop := t.trap = false ∧ pb.bundle t.pc = none

omit [Vspa.Backend.Own] in
theorem oneM_inv {pb : PProg} {s : Backend.St} {m : MSt} (h : Backend.Inv s m) : Backend.Inv (oneP pb s) (oneM pb s m) := by
  unfold oneM
  by_cases ht : s.trap = true
  · rw [if_pos ht, show oneP pb s = s by simp [oneP, ht]]; exact h
  · rw [if_neg ht]
    cases hb : pb.bundle s.pc with
    | none => rw [show oneP pb s = s by simp [oneP, ht, hb]]; exact h
    | some b =>
      have adv : ∀ x : Backend.St, (advanceP pb.next x).a = x.a ∧ (advanceP pb.next x).g = x.g ∧
          (advanceP pb.next x).mem = x.mem ∧ (advanceP pb.next x).pending = x.pending := by
        intro x; unfold advanceP; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      have hx : ∃ x : Backend.St, oneP pb s = advanceP pb.next x ∧
          x.a = (stepB { s with jump := none } b).a ∧ x.g = (stepB { s with jump := none } b).g ∧
          x.mem = (stepB { s with jump := none } b).mem ∧
          x.pending = (stepB { s with jump := none } b).pending := by
        unfold oneP
        rw [if_neg ht, hb]
        refine ⟨_, rfl, ?_⟩
        split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨x, e, x1, x2, x3, x4⟩ := hx
      obtain ⟨a1, a2, a3, a4⟩ := adv x
      exact tickB_inv b (h.congr rfl rfl rfl rfl) (by rw [e, a1, x1]) (by rw [e, a2, x2])
        (by rw [e, a3, x3]) (by rw [e, a4, x4])

omit [Vspa.Backend.Own] in
theorem kentryPM_inv {s : Backend.St} {m : MSt} (h : Backend.Inv s m) : Backend.Inv (kentryP s) (kentryPM s m) :=
  tick_inv _ (tick_inv _ (tick_inv _ h rfl rfl rfl rfl) rfl rfl rfl rfl) rfl rfl rfl rfl

/-- `j` bundles of the packed program, with the kernel machine beside it. -/
def iterM (pb : PProg) : Nat → Backend.St → MSt → MSt
  | 0, _, m => m
  | j + 1, s, m => iterM pb j (oneP pb s) (oneM pb s m)

theorem iterM_ok (pb : PProg) (I : Image) (fl : Ker → Backend.St → MSt → Word × FlagY) :
    ∀ (j : Nat) (s : Backend.St) (m : MSt), Backend.Inv s m → Backend.Inv (iter pb j s) (iterM pb j s m) ∧
      ∀ t n, StepsMP pb I fl (iter pb j s) (iterM pb j s m) t n → StepsMP pb I fl s m t n
  | 0, _, _, h => ⟨h, fun _ _ h => h⟩
  | j + 1, _, _, h => by
    obtain ⟨i1, i2⟩ := iterM_ok pb I fl j _ _ (oneM_inv h)
    exact ⟨i1, fun t n hs => .step (i2 t n hs)⟩

/-! ## From every effect to the machine's -/

def CallsP (pb : PProg) (s : Backend.St) (c : Ker × Backend.St) : Prop :=
  ∃ j, AtCall pb (iter pb j s) c.1 ∧ kentryP (iter pb j s) = c.2

def StopsP (pb : PProg) (s t : Backend.St) : Prop := ∃ j, iter pb j s = t ∧ StoppedP pb t

omit [Vspa.Backend.Own] in
theorem iter_trapped {pb : PProg} {s : Backend.St} (h : s.trap = true) (n : Nat) : iter pb n s = s :=
  iter_fix (by simp [oneP, h]) n

/-- The scalar machine does not go past a call by itself. -/
theorem AtCall.stuck {pb : PProg} {s : Backend.St} {k : Ker} (h : AtCall pb s k) (n : Nat) :
    (iter pb (n + 1) s).trap = true := by
  obtain ⟨b, hb, hc⟩ := h.call
  have h1 : (stepB { s with jump := none } b).trap = true := by
    rw [← stepB_nops, hc]; rfl
  have adv : ∀ x : Backend.St, (advanceP pb.next x).trap = x.trap := by
    intro x; unfold advanceP; split <;> rfl
  have h2 : (oneP pb s).trap = true := by
    unfold oneP
    rw [if_neg (by simp [h.trap]), hb]
    show (advanceP pb.next _).trap = true
    rw [adv, h.jump]; exact h1
  rw [iter, iter_trapped h2]; exact h2

theorem callsP_first {pb : PProg} {s : Backend.St} {i j : Nat} {k : Ker} (h : AtCall pb (iter pb i s) k)
    (hj : (iter pb j s).trap = false) : j ≤ i := by
  rcases Nat.lt_or_ge i j with h' | h'
  · have := h.stuck (j - i - 1)
    rw [← iter_add, show i + (j - i - 1 + 1) = j by omega, hj] at this; cases this
  · exact h'

theorem callsP_det (pb : PProg) (s : Backend.St) (c c' : Ker × Backend.St) (h : CallsP pb s c)
    (h' : CallsP pb s c') : c = c' := by
  obtain ⟨i, a1, a2⟩ := h
  obtain ⟨j, b1, b2⟩ := h'
  obtain rfl := Nat.le_antisymm (callsP_first b1 a1.trap) (callsP_first a1 b1.trap)
  obtain ⟨b, hb, hc⟩ := a1.call
  obtain ⟨b', hb', hc'⟩ := b1.call
  rw [hb] at hb'; cases hb'
  rw [hc] at hc'
  have hk : c.1.sym = c'.1.sym := by injection hc' with h; injection h
  exact Prod.ext (Ker.sym_inj hk) (a2.symm.trans b2)

theorem stopsP_callsP (pb : PProg) (s t : Backend.St) (c : Ker × Backend.St) (h : StopsP pb s t) :
    ¬ CallsP pb s c := by
  obtain ⟨i, rfl, a2, a3⟩ := h
  rintro ⟨j, b1, -⟩
  have hij := callsP_first b1 a2
  have hf : oneP pb (iter pb i s) = iter pb i s := by simp [oneP, a2, a3]
  have e : iter pb j s = iter pb i s := by
    rw [show j = i + (j - i) by omega, iter_add, iter_fix hf]
  obtain ⟨b, hb, -⟩ := b1.call
  rw [e, a3] at hb; cases hb

omit [Vspa.Backend.Own] in
theorem StepsP.trapped {pb : PProg} {ks : List (String × (Backend.St → Backend.St))} {s t : Backend.St}
    (h : StepsP pb ks s t) (ht : s.trap = true) : t.trap = true := by
  induction h with
  | refl => exact ht
  | @step s t _ ih => rw [show oneP pb s = s by simp [oneP, ht]] at ih; exact ih ht
  | call h _ _ _ _ _ _ => rw [ht] at h; cases h

omit [Vspa.Backend.Own] in
/-- **With the return stack full, a program does not get past its next call**: the premise of `packed_steps` on free entries cannot
go. Every run from there ends at the call or in the trap. -/
theorem StepsP.full {pb : PProg} {ks : List (String × (Backend.St → Backend.St))} {s t : Backend.St} (h : StepsP pb ks s t)
    {b : List Op} {name : String} (hb : pb.bundle s.pc = some b) (hc : b.filter notNop = [.jsrExt name]) (hj : s.jump = none)
    (hfull : 16 ≤ s.rs.length) : t = s ∨ t.trap = true := by
  cases h with
  | refl => exact .inl rfl
  | step rest =>
    refine .inr (StepsP.trapped rest ?_)
    have h1 : (stepB { s with jump := none } b).trap = true := by rw [← stepB_nops, hc]; rfl
    have adv : ∀ x : Backend.St, (advanceP pb.next x).trap = x.trap := by intro x; unfold advanceP; split <;> rfl
    unfold oneP
    split
    · assumption
    · rw [hb]; show (advanceP pb.next _).trap = true; rw [adv, hj]; exact h1
  | call _ _ _ _ hd => omega

theorem StepsMP.trapped {pb : PProg} {I : Image} {fl : Ker → Backend.St → MSt → Word × FlagY}
    {s t : Backend.St} {m n : MSt} (h : StepsMP pb I fl s m t n) (ht : s.trap = true) : t.trap = true := by
  induction h with
  | refl => exact ht
  | @step s t _ _ _ ih => rw [show oneP pb s = s by simp [oneP, ht]] at ih; exact ih ht
  | call _ hc _ _ _ => have := hc.trap; rw [ht] at this; cases this

theorem StoppedP.stay {pb : PProg} {I : Image} {fl : Ker → Backend.St → MSt → Word × FlagY}
    {s t : Backend.St} {m n : MSt} (h : StepsMP pb I fl s m t n) (hs : StoppedP pb s) : t = s ∧ n = m := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | @step s t m n _ ih =>
    have e1 : oneP pb s = s := by simp [oneP, hs.1, hs.2]
    have e2 : oneM pb s m = m := by simp [oneM, hs.1, hs.2]
    rw [e1, e2] at ih; exact ih hs
  | call _ hc _ _ _ => obtain ⟨b, hb, -⟩ := hc.call; rw [hs.2] at hb; cases hb

/-- The packed joint run is deterministic: it stops in one state. -/
theorem StepsMP.stop_unique {pb : PProg} {I : Image} {fl : Ker → Backend.St → MSt → Word × FlagY}
    {s t u : Backend.St} {m n r : MSt} (h : StepsMP pb I fl s m t n) (h' : StepsMP pb I fl s m u r)
    (ht : StoppedP pb t) (hu : StoppedP pb u) : t = u ∧ n = r := by
  -- over a call's bundle by a plain step: a trap, so no end
  have past : ∀ {s x : Backend.St} {k : Ker} {m p : MSt}, AtCall pb s k →
      StepsMP pb I fl (oneP pb s) (oneM pb s m) x p → StoppedP pb x → False := by
    intro s x k m p hc h hx
    have := h.trapped (hc.stuck 0)
    rw [hx.1] at this; cases this
  induction h with
  | refl s m => obtain ⟨e1, e2⟩ := StoppedP.stay h' ht; exact ⟨e1.symm, e2.symm⟩
  | step h1 ih =>
    cases h' with
    | refl => exact StoppedP.stay (.step h1) hu
    | step h2 => exact ih h2 ht
    | call k hc _ _ => exact (past hc h1 ht).elim
  | call k hc hr _ ih =>
    cases h' with
    | refl => obtain ⟨b, hb, -⟩ := hc.call; rw [hu.2] at hb; cases hb
    | step h2 => exact (past hc h2 hu).elim
    | call k' hc' hr' h2 =>
      obtain ⟨b, hb, h3⟩ := hc.call
      obtain ⟨b', hb', h3'⟩ := hc'.call
      rw [hb] at hb'; cases hb'
      rw [h3] at h3'
      obtain rfl : k = k' := Ker.sym_inj (by injection h3' with h; injection h)
      rw [hr] at hr'; cases hr'
      exact ih h2 ht

theorem StepsP.toRuns {pb : PProg} {e : Ker × Backend.St → Backend.St}
    (he : ∀ c, CallPreM c → (e c).pc = retP pb c.2.pc) {s t : Backend.St} (h : StepsP pb (ksOf e) s t)
    (hs : StoppedP pb t) : Oracle.Runs (CallsP pb) (StopsP pb) CallPreM e s t := by
  induction h with
  | refl s => exact .done ⟨0, rfl, hs⟩
  | step _ ih =>
    cases ih hs with
    | done h => obtain ⟨i, h1, h2⟩ := h; exact .done ⟨i + 1, h1, h2⟩
    | call h hp rest => obtain ⟨i, h1, h2⟩ := h; exact .call ⟨i + 1, h1, h2⟩ hp rest
  | @call s t b name eff htr hj hb hc hd hk hrest ih =>
    obtain ⟨k, rfl, rfl⟩ := ksOf_mem e _ _ hk
    by_cases hp : CallPreM (k, kentryP s)
    · refine .call (c := (k, kentryP s)) ⟨0, ⟨hd, htr, hj, b, hb, hc⟩, rfl⟩ hp ?_
      have E : hopP pb.next (Backend.effOf e k) s = e (k, kentryP s) := by
        show { Backend.effOf e k (kentryP s) with pc := retP pb s.pc } = _
        rw [show Backend.effOf e k (kentryP s) = e (k, kentryP s) from if_pos hp]
        have := he _ hp
        rw [show (k, kentryP s).2.pc = s.pc from rfl] at this
        rw [← this]
      rw [← E]; exact ih hs
    · exfalso
      have E : hopP pb.next (Backend.effOf e k) s = { kentryP s with trap := true, pc := retP pb s.pc } := by
        show { Backend.effOf e k (kentryP s) with pc := retP pb s.pc } = _
        rw [show Backend.effOf e k (kentryP s) = { kentryP s with trap := true } from if_neg hp]
      rw [E] at hrest
      have := StepsP.trapped hrest rfl
      rw [hs.1] at this; cases this

/-- The states the contract allows after a call of the packed program: `CallOk`, control behind the
call's delay slots. -/
structure CallOkP (pb : PProg) (c : Ker × Backend.St) (x : Backend.St) : Prop where
  ok : CallOk c.1 c.2 { x with pc := c.2.pc + 2 }
  pc : x.pc = retP pb c.2.pc

theorem callPre_pc {k : Ker} {u : Backend.St} (p : Nat) (h : CallPreM (k, u)) :
    CallPreM (k, { u with pc := p }) :=
  ⟨h.quiet, h.jump, h.trap, by have := h.pre; cases k <;> first | exact this | exact (FullKernel.at_pc _ u p).1 this,
    by have := h.data; cases k <;> first | exact this | (
      next i =>
      show Own.list[i].g.InMem (Own.list[i].vals { u with pc := p }) u.mem
      rw [show Own.list[i].vals { u with pc := p } = Own.list[i].vals u from FullKernel.vals_regs _ rfl rfl]; exact this)⟩

/-- A contract does not look at the code address. -/
theorem callOk_pc {k : Ker} {u x : Backend.St} {p : Nat}
    (h : CallOk k { u with pc := p } { x with pc := p + 2 }) : CallOk k u { x with pc := u.pc + 2 } := by
  have hm : (k.eff { u with pc := p }).mem = (k.eff u).mem := by cases k <;> first | rfl | exact (FullKernel.at_pc _ u p).2.1
  have hg : (k.eff { u with pc := p }).g 0 = (k.eff u).g 0 := by cases k <;> first | rfl | exact congrFun (FullKernel.at_pc _ u p).2.2 0
  exact ⟨h.quiet, h.sp, h.rs, h.jump, h.trap, rfl, h.mem.trans hm, fun hk => (h.res hk).trans hg, h.g8, h.a12⟩

/-- The effects of the original's calls, from those of the packed program's: `φ` takes the original's
code address at a call to the packed program's. -/
def effAt (φ : Nat → Nat) (e : Ker × Backend.St → Backend.St) (c : Ker × Backend.St) : Backend.St :=
  { e (c.1, { c.2 with pc := φ c.2.pc }) with pc := c.2.pc + 2 }

theorem effAt_ok {pb : PProg} {φ : Nat → Nat} {e : Ker × Backend.St → Backend.St}
    (he : ∀ c, CallPreM c → CallOkP pb c (e c)) (c : Ker × Backend.St) (hc : CallPreM c) :
    CallOk c.1 c.2 (effAt φ e c) :=
  callOk_pc (he (c.1, { c.2 with pc := φ c.2.pc }) (callPre_pc _ hc)).ok

theorem effAt_at {pb : PProg} (φ : Nat → Nat) {e : Ker × Backend.St → Backend.St}
    (he : ∀ c, CallPreM c → CallOkP pb c (e c)) : KsAt φ (ksOf (effAt φ e)) (ksOf e) := by
  intro name eff hk
  obtain ⟨k, rfl, rfl⟩ := ksOf_mem _ _ _ hk
  refine ⟨⟨Backend.effOf e k, ksOf_lookup e k, fun s x => ?_⟩, fun s _ _ ht => ?_⟩
  · by_cases hp : CallPreM (k, s)
    · rw [show Backend.effOf (effAt φ e) k s = effAt φ e (k, s) from if_pos hp,
        show Backend.effOf e k { s with pc := φ s.pc } = e (k, { s with pc := φ s.pc }) from
          if_pos (callPre_pc _ hp)]
      rfl
    · rw [show Backend.effOf (effAt φ e) k s = { s with trap := true } from if_neg hp,
        show Backend.effOf e k { s with pc := φ s.pc } = { s with pc := φ s.pc, trap := true } from
          if_neg (show ¬ CallPreM (k, { s with pc := φ s.pc }) from fun h =>
            hp (callPre_pc (u := { s with pc := φ s.pc }) s.pc h))]
  · by_cases hp : CallPreM (k, s)
    · have O := effAt_ok (φ := φ) he (k, s) hp
      rw [show Backend.effOf (effAt φ e) k s = effAt φ e (k, s) from if_pos hp]
      exact ⟨O.quiet, O.jump, O.rs⟩
    · rw [show Backend.effOf (effAt φ e) k s = { s with trap := true } from if_neg hp] at ht; cases ht

/-- **The packed program with its kernels on their machine model.** `prog` in blocks, packed into `pb`
(`POk`), both over at the same places (`hout`); `s` and `m` match (`Inv`). If for every choice of the
kernels' effects that meets their contracts the original's scalar run ends well, the packed
program's joint run ends well, in matching states. -/
theorem packed_machine {prog : Array Op} {pb : PProg} (segs : (a : Nat) → Option (Seg prog pb a))
    (hP : POk prog pb segs) (hout : ∀ x, prog[x]? = none → pb.bundle x = none) (I : Image)
    (fl : Ker → Backend.St → MSt → Word × FlagY) (s : Backend.St) (m : MSt) (h0 : Backend.Inv s m)
    (hb : Bd prog segs s.pc) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hrs : ∀ x ∈ s.rs, Bd prog segs x) (hd : ∀ (i : Nat) (n : String), prog[i]? = some (Op.jsrExt n) → s.rs.length < 16) (Post : Backend.St → Prop)
    (H : ∀ e : Ker × Backend.St → Backend.St, (∀ c, CallPreM c → CallOk c.1 c.2 (e c)) →
      ∃ t, Steps prog (ksOf e) s t ∧ Stopped prog t ∧ Post t) :
    ∃ t n, StepsMP pb I fl s m t n ∧ StoppedP pb t ∧ Backend.Inv t n ∧ Post t := by
  classical
  obtain ⟨φ, hφ⟩ := hP.sites
  -- the kernel machine up to the kernel's entry
  let adv : Backend.St → MSt → MSt := fun x m =>
    if h : ∃ j k, AtCall pb (iter pb j x) k then
      kentryPM (iter pb h.choose x) (iterM pb h.choose x m) else m
  -- the kernel's own run
  let real : Ker × Backend.St → MSt → Backend.St × MSt := fun c m =>
    if h : CallPreM c ∧ Backend.Inv c.2 m then
      let r := (real_call I c.1 c.2 m h.2 h.1).choose
      ({ backSt c.2 r (fl c.1 c.2 m) with pc := retP pb c.2.pc }, { r with halted := false })
    else (c.2, m)
  have entry : ∀ x m c, CallsP pb x c → ∃ j, adv x m = kentryPM (iter pb j x) (iterM pb j x m) ∧
      AtCall pb (iter pb j x) c.1 ∧ kentryP (iter pb j x) = c.2 := by
    rintro x m c ⟨i, h1, h2⟩
    have hx : ∃ j k, AtCall pb (iter pb j x) k := ⟨i, c.1, h1⟩
    obtain ⟨k, hk⟩ := hx.choose_spec
    have e : hx.choose = i := Nat.le_antisymm (callsP_first h1 hk.trap) (callsP_first hk h1.trap)
    exact ⟨hx.choose, dif_pos hx, by rw [e]; exact h1, by rw [e]; exact h2⟩
  have hadv : ∀ x m c, Backend.Inv x m → CallsP pb x c → Backend.Inv c.2 (adv x m) := by
    intro x m c hi hc
    obtain ⟨j, e1, -, e4⟩ := entry x m c hc
    rw [e1, ← e4]; exact kentryPM_inv (iterM_ok pb I fl j x m hi).1
  have hreal : ∀ c m, Backend.Inv c.2 m → Backend.Inv (real c m).1 (real c m).2 := by
    intro c m hi
    show Backend.Inv (dite _ _ _ : Backend.St × MSt).1 (dite _ _ _ : Backend.St × MSt).2
    split
    · next h => exact ((real_call I c.1 c.2 m h.2 h.1).choose_spec.2 (fl c.1 c.2 m)).2.congr rfl rfl rfl rfl
    · exact hi
  obtain ⟨t, hJ, hPt⟩ := Oracle.joint_of_all (Pre := CallPreM) (callsP_det pb) (stopsP_callsP pb)
    (CallOkP pb) Backend.Inv (fun c m => Backend.Inv c.2 m)
    (fun c => { c.1.eff c.2 with pc := retP pb c.2.pc }) (fun c hc => ⟨c.1.eff_ok c.2 hc, rfl⟩)
    adv real hadv hreal
    (fun c m hi hp => by
      show CallOkP _ _ (dite _ _ _ : Backend.St × MSt).1
      rw [dif_pos ⟨hp, hi⟩]
      exact ⟨((real_call I c.1 c.2 m hi hp).choose_spec.2 _).1, rfl⟩)
    (fun t => StoppedP pb t ∧ Post t) s m h0
    (fun e he => by
      obtain ⟨t, h1, h2, h3⟩ := H (effAt φ e) (effAt_ok he)
      have hs : StoppedP pb t := ⟨h2.1, hout _ h2.2⟩
      have hr := packed_steps_at segs hP hφ (effAt_at φ he) h1 hb hq hj ht hrs hd (.inl h2.2) h2.1
      exact ⟨t, StepsP.toRuns (fun c hc => (he c hc).pc) hr hs, hs, h3⟩)
  have conv : ∀ x m t, Oracle.Joint (CallsP pb) (StopsP pb) CallPreM adv real x m t → Backend.Inv x m →
      ∃ n, StepsMP pb I fl x m t n ∧ Backend.Inv t n := by
    intro x m t h
    induction h with
    | @done x m t h =>
      intro hi
      obtain ⟨j, h1, -⟩ := h
      obtain ⟨k1, k2⟩ := iterM_ok pb I fl j x m hi
      rw [h1] at k1 k2
      exact ⟨_, k2 _ _ (.refl _ _), k1⟩
    | @call x m c t h hp _ ih =>
      intro hi
      have hc := hadv x m c hi h
      obtain ⟨n, r1, r2⟩ := ih (hreal c _ hc)
      obtain ⟨j, e1, e2, e4⟩ := entry x m c h
      have er : real c (adv x m) = ({ backSt c.2 (real_call I c.1 c.2 _ hc hp).choose
            (fl c.1 c.2 (adv x m)) with pc := retP pb c.2.pc },
          { (real_call I c.1 c.2 _ hc hp).choose with halted := false }) := dif_pos ⟨hp, hc⟩
      have hr := (real_call I c.1 c.2 _ hc hp).choose_spec.1
      generalize (real_call I c.1 c.2 _ hc hp).choose = r at er hr
      rw [er] at r1
      have hpc : c.2.pc = (iter pb j x).pc := by rw [← e4]; rfl
      refine ⟨n, (iterM_ok pb I fl j x m hi).2 _ _ (.call (r := r) c.1 e2 ?_ ?_), r2⟩
      · rw [← e1]; exact hr
      · rw [← e1, e4, ← hpc]; exact r1
  obtain ⟨n, h1, h2⟩ := conv s m t hJ h0
  exact ⟨t, n, h1, hPt.1, h2, hPt.2⟩

end Vspa.Pack.PackedMachine
