/-
A hardware loop around scalar code on the whole-program machine (docs/REGALLOC.md): what the bundles of `set.loop`,
`loop_begin` and `loop_end` do on `Machine/Full.lean`, as `FullStep.lean` says it of the others.
-/
import VspaModel.Backend.FullStep

namespace Vspa.Backend.FullStep
open Vspa.Machine.Full (SOp Tgt modesOk)
open Vspa.Machine (Instr Src Reg)

/-- The marks of a bundle of a loop: is it the first, is it the last? -/
def marks : Bool → Bool → List Instr
  | false, false => []
  | true, false => [.loopBegin]
  | false, true => [.loopEnd]
  | true, true => [.loopBegin, .loopEnd]

theorem marks_data (p : Vspa.Machine.MProg) (pc : Nat) (x y : Bool) (s : MSt) :
    Vspa.Machine.dataPath p pc (marks x y) s = .ok s := by cases x <;> cases y <;> rfl

theorem marks_land (x y : Bool) (s : MSt) :
    Vspa.Machine.landScalar (marks x y) s = Vspa.Machine.landScalar [] s := by cases x <;> cases y <;> rfl

/-- What passes a bundle unchanged. -/
theorem landed_ctl (m : MSt) : ∀ T, T = Vspa.Machine.landScalar [] (Vspa.Machine.landNco (Vspa.Machine.landData m)) →
    T.loops = m.loops ∧ T.jump = m.jump ∧ T.loopCnt = m.loopCnt := by
  rintro _ rfl
  obtain ⟨d, n, h0⟩ := landed_eq m
  rw [h0]
  obtain ⟨a, g, h1⟩ := landScalar_eq { m with inflight := m.inflight.filter (fun l => !(l.due == 0)), dataReg := d, nco := n }
  rw [h1]; exact ⟨rfl, rfl, rfl⟩

theorem idle_loopCnt (r : Bool) (m : MSt) : (idle r m).loopCnt = m.loopCnt := (landed_ctl m _ rfl).2.2

/-- **`Machine.step` on a bundle of the loop from `b` to `e`**, with `n` rounds to go: the first bundle starts the loop. -/
theorem step_body (p : Vspa.Machine.MProg) (m : MSt) (b e n : Nat) (hj : m.jump = none)
    (hc : p.code[m.pc]? = some (marks (m.pc == b) (m.pc == e))) (hE : p.loopEnd.lookup b = some e)
    (h1 : 1 ≤ n) (h2 : n ≤ 65536) (hl : m.loops = [⟨b, e, n⟩] ∨ m.pc = b ∧ m.loops = [] ∧ m.loopCnt = some n) :
    Vspa.Machine.step p m = .ok { idle false m with
      loops := if m.pc = e then (if 1 < n then [⟨b, e, n - 1⟩] else []) else [⟨b, e, n⟩]
      pc := if m.pc = e ∧ 1 < n then b else m.pc + 1 } := by
  unfold idle close Vspa.Machine.step
  have hT := landed_ctl m _ rfl
  generalize hx : (m.pc == b) = x at hc
  generalize hy : (m.pc == e) = y at hc
  have hd := marks_data p m.pc x y
  have hls := marks_land x y
  generalize Vspa.Machine.landNco (Vspa.Machine.landData m) = s0 at hT ⊢
  generalize he : Vspa.Machine.landScalar [] s0 = T at hT ⊢
  obtain ⟨t1, t2, t3⟩ := hT
  have over : Vspa.Machine.loopOver n = false := by unfold Vspa.Machine.loopOver; simp; omega
  have hn0 : (n == 0) = false := by simp; omega
  have pop : Vspa.Machine.popLoops m.pc [⟨b, e, n⟩] =
      (if m.pc = e then (if 1 < n then [⟨b, e, n - 1⟩] else []) else [⟨b, e, n⟩], if m.pc = e ∧ 1 < n then some b else none) := by
    unfold Vspa.Machine.popLoops
    by_cases h : m.pc = e
    · by_cases hn : 1 < n
      · simp [h, hn]
      · simp [h, hn, Vspa.Machine.popLoops]
    · have : (e == m.pc) = false := by simp; omega
      simp [h, this]
  have fin : (if m.pc = e ∧ 1 < n then some b else none : Option Nat).getD (m.pc + 1) = if m.pc = e ∧ 1 < n then b else m.pc + 1 := by
    split <;> rfl
  rw [hj] at t2 ⊢
  rcases hl with hl | ⟨hb, hl, hcnt⟩
  · rw [hl] at t1
    cases x
    · cases y <;> simp only [marks] at hc hd hls <;>
        simp [hc, bind, Except.bind, pure, Except.pure, hd, hls, he, t1, t2, t3, pop, fin] <;> rfl
    · obtain rfl : b = m.pc := by have : m.pc = b := by simpa using hx
                                  exact this.symm
      cases y <;> simp only [marks] at hc hd hls <;>
        simp [hc, bind, Except.bind, pure, Except.pure, hd, hls, he, t1, t2, t3, pop, fin] <;> rfl
  · rw [hl] at t1
    rw [hcnt] at t3
    subst hb
    obtain rfl : x = true := by rw [← hx]; simp
    cases y <;> simp only [marks] at hc hd hls <;>
      simp [hc, bind, Except.bind, pure, Except.pure, hd, hls, he, t1, t2, t3, pop, fin, hE, over, hn0] <;> rfl

/-- `Machine.step` on a `set.loop`. -/
theorem step_cnt (p : Vspa.Machine.MProg) (m : MSt) (r : Reg) (hj : m.jump = none) (hl : m.loops = [])
    (hc : p.code[m.pc]? = some [.setLoop (.reg r)]) :
    Vspa.Machine.step p m = .ok { idle false m with loopCnt := some (m.reg r).toNat } := by
  unfold idle close Vspa.Machine.step
  have hT := landed_ctl m _ rfl
  have hd : ∀ s : MSt, s.a = m.a → s.g = m.g → Vspa.Machine.dataPath p m.pc [.setLoop (.reg r)] s = .ok { s with loopCnt := some (m.reg r).toNat } := by
    intro s h1 h2
    have : m.reg r = s.reg r := by unfold Vspa.Machine.St.reg; rw [h1, h2]
    rw [this]; rfl
  obtain ⟨d, k, h0⟩ := landed_eq m
  have hd := hd (Vspa.Machine.landNco (Vspa.Machine.landData m)) (by rw [h0]) (by rw [h0])
  have hls : ∀ s : MSt, ∀ c, Vspa.Machine.landScalar [.setLoop (.reg r)] { s with loopCnt := c } =
      { Vspa.Machine.landScalar [] s with loopCnt := c } := by
    intro s c
    unfold Vspa.Machine.landScalar
    have F : ∀ (L : List (Nat × Nat × Word)) (t : MSt), L.foldl (fun (t : MSt) (x : Nat × Nat × Word) =>
        let r : Reg := if x.2.1 ≥ 100 then ⟨false, x.2.1 - 100⟩ else ⟨true, x.2.1⟩
        if ([] : List Reg).contains r then t else t.setReg r x.2.2) { t with loopCnt := c } =
        { L.foldl (fun (t : MSt) (x : Nat × Nat × Word) =>
          let r : Reg := if x.2.1 ≥ 100 then ⟨false, x.2.1 - 100⟩ else ⟨true, x.2.1⟩
          if ([] : List Reg).contains r then t else t.setReg r x.2.2) t with loopCnt := c } := by
      intro L
      induction L with
      | nil => intro t; rfl
      | cons x L ih =>
        intro t
        rw [List.foldl_cons, List.foldl_cons, ← ih]
        congr 1
        simp only [List.contains_nil, Bool.false_eq_true, if_false]
        unfold Vspa.Machine.St.setReg; split <;> rfl
    exact F _ { s with sload := (s.sload.partition (·.1 == 0)).2 }
  have hls := hls (Vspa.Machine.landNco (Vspa.Machine.landData m)) (some (m.reg r).toNat)
  generalize Vspa.Machine.landNco (Vspa.Machine.landData m) = s0 at hT hd hls ⊢
  generalize he : Vspa.Machine.landScalar [] s0 = T at hT hls ⊢
  obtain ⟨t1, t2, t3⟩ := hT
  rw [hl] at t1
  rw [hj] at t2 ⊢
  simp [hc, bind, Except.bind, pure, Except.pure, hd, hls, t1, t2, Vspa.Machine.popLoops] <;> rfl

/-! ## On the whole-program machine -/

theorem marks_calm (x y : Bool) (F : FSt) (xs : List SOp) (hj : F.jump = none) (hn : xs.filter SOp.isJump = []) :
    Vspa.Machine.Full.jumpClash F (marks x y) xs = false ∧ Vspa.Machine.Full.h2lClash F (marks x y) = false ∧
      Vspa.Machine.Full.halfAu (marks x y) xs = false := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Vspa.Machine.Full.jumpClash; rw [hj, hn]; simp
  · unfold Vspa.Machine.Full.h2lClash; cases x <;> cases y <;> simp [marks]
  · unfold Vspa.Machine.Full.halfAu
    have : (marks x y).contains .mads = false := by cases x <;> cases y <;> decide
    rw [this, Bool.and_false, Bool.or_false]
    cases x <;> cases y <;> simp [marks]

/-- `Full.step` where the kernel machine's step is known. -/
theorem step_eqM (P : Vspa.Machine.Full.Prog) (F : FSt) (sg : Vspa.Machine.Full.Seg) (xs : List SOp) (ins : List Instr) (m' : MSt)
    (hs : P.segs[F.seg]? = some sg) (hc : sg.p.code[F.m.pc]? = some ins) (hx : sg.ext[F.m.pc]?.getD [] = xs)
    (hmo : modesOk F.m = true) (hm : Vspa.Machine.step sg.p F.m = .ok m')
    (h : Vspa.Machine.Full.jumpClash F ins xs = false ∧ Vspa.Machine.Full.h2lClash F ins = false ∧ Vspa.Machine.Full.halfAu ins xs = false) :
    Vspa.Machine.Full.step P F = xs.foldlM (Vspa.Machine.Full.exec P F) { after false F with m := m' } >>= Vspa.Machine.Full.control F := by
  have h3 : Vspa.Machine.Full.modeClash F ins xs = false := by unfold Vspa.Machine.Full.modeClash; rw [hmo]; rfl
  unfold Vspa.Machine.Full.step
  simp only [hs, hc, hx, Option.getD_some, h.1, h.2.1, h.2.2, h3, Bool.false_eq_true, if_false, hm]
  rfl

/-- **A bundle of scalar ops in a loop.** `m'`: what the kernel machine makes of it, the passing of a bundle but for the loop. -/
theorem step_marked (P : Vspa.Machine.Full.Prog) {s : St} {F : FSt} (sg : Vspa.Machine.Full.Seg) (b : List Op) (x y : Bool)
    (xs : List SOp) (pd : List (G × Nat)) (L : List Vspa.Machine.Frame) (q : Nat) (hs : P.segs[F.seg]? = some sg)
    (hc : sg.p.code[F.m.pc]? = some (marks x y)) (hx : sg.ext[F.m.pc]?.getD [] = xs) (hm : matchL b xs = true) (h : Match s F)
    (hco : Core (nl F.m)) (hj : F.jump = none)
    (hst : Vspa.Machine.step sg.p F.m = .ok { idle false F.m with loops := L, pc := q })
    (hp : Among (age s).pending pd) (hcl : clashFree pd b = true) :
    ∃ t, Vspa.Machine.Full.step P F = Vspa.Machine.Full.control F t ∧ Match (b.foldl (exec s) (age s)) t ∧ Core (nl t.m) ∧
      XFrame { after false F with m := { idle false F.m with loops := L, pc := q } } t ∧
      Among (b.foldl (exec s) (age s)).pending (pd ++ b.flatMap lateOf) := by
  rw [step_eqM P F sg xs _ _ hs hc hx hco.modes hst (marks_calm x y F xs hj (matchL_noJump hm))]
  obtain ⟨h1, h2⟩ := idle_match' h hco false ((F.odd.map (· + 1)).filter (· < 3)) F.m.g
  have h1' : Match (age s) { after false F with m := { idle false F.m with loops := L, pc := q } } :=
    ⟨⟨h1.regs.a_size, h1.regs.g_size, h1.regs.a, h1.regs.g, h1.regs.mem⟩, ⟨h1.pend.pos, h1.pend.eq⟩, h1.flying, h1.sp, h1.flags, h1.flagsP⟩
  obtain ⟨t, k1, k2, k3, k4⟩ := execs_ok P h.regs h.sp h.flags b xs pd (age s) _ hm h1' hp hcl
  refine ⟨t, by rw [k1]; rfl, k2, ?_, k3, k4⟩
  have f := k3.m
  have h3 : Core (nl { idle false F.m with loops := L, pc := q }) :=
    ⟨h2.a_size, h2.g_size, h2.snaps_size, rfl, h2.fault, h2.vra_size, h2.vraU_size,
      ⟨h2.ready.ops, h2.ready.mode_size, h2.ready.sign1, h2.ready.sign2, h2.ready.sprec_size⟩, h2.modes⟩
  exact h3.frame (m := nl t.m) ⟨f.snaps, f.halted, f.jump, rfl, f.fault, f.vra, f.vraU, f.ops, f.mode, f.sprec, f.pc, f.creg⟩
    k2.regs.a_size k2.regs.g_size

end Vspa.Backend.FullStep
