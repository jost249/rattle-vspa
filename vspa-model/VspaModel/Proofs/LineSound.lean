/-
The check of LineCheck.lean is right (docs/PROOFS.md, "Line kernels"): a text that `accepts` takes returns, and line `i` of its output is the wanted term of line `i` of the
inputs (`lines_run`).
-/
import VspaModel.Proofs.LineBundle

namespace Vspa.Machine.Lines
open Vspa.Proofs
open Vspa.Machine.Walk
open Vspa.Arith.Lane (Prec SignMod wrConv cmadLane zero)

/-! ## The step of the machine -/

set_option maxHeartbeats 4000000 in
theorem step_ok (p : MProg) (s t : St) (ins : List Instr) (hins : p.code[s.pc]? = some ins) (hok : ins.all okIns = true)
    (ht : (if isFnop ins then .ok (landNco (landData s)) else dataPath p s.pc ins (landNco (landData s))) = .ok t) (hsl : t.sload = [])
    (hb : isBegin ins = true → (match t.loops.head? with | some f => f.start != s.pc | none => true) = true → ∃ cnt e, t.loopCnt = some cnt ∧ p.loopEnd.lookup s.pc = some e ∧ cnt ≤ 65536)
    (hj : isFnop ins = false → isRts ins = true → t.jump = none) :
    ∃ pc l j h, step p s = .ok (age { t with pc := pc, k := s.k + 1, loops := l, jump := j, halted := h, vHist := s.vHist.push s.vPrec }) := by
  have hland : ∀ l, landScalar l t = t := fun l => by
    unfold landScalar
    rw [hsl]
    show { t with sload := [] } = t
    rw [← hsl]
  unfold step
  dsimp only
  rw [hins]
  dsimp only
  split
  · rename_i u hu
    have := List.all_eq_true.mp hok _ (List.mem_of_find?_eq_some hu)
    cases this
  unfold isFnop isBegin isRts at *
  cases hn : ins.any (fun | .fnop => true | _ => false) <;> cases hbe : ins.any (fun | .loopBegin => true | _ => false) <;>
    cases hr : ins.any (fun | .rts => true | _ => false)
  all_goals
    simp only [if_true, if_false, Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and]
    first
      | (have ht := (if_neg (fun k => Bool.false_ne_true (hn.symm.trans k))).symm.trans ht
         rw [ht])
      | (have ht := Except.ok.inj ((if_pos hn).symm.trans ht)
         rw [ht])
    dsimp only [bind, Except.bind, pure, Except.pure]
    simp only [hland]
    try (have hj := hj hn hr; rw [hj])
    repeat' first
      | exact ⟨_, _, _, _, rfl⟩
      | split
  all_goals
    exfalso
    obtain ⟨cnt, e, h1, h2, h3⟩ := hb hbe (by simp_all)
    clear hb hj ht hland hins hok
    have h4 : loopOver cnt = false := by unfold loopOver; rw [decide_eq_false_iff_not]; omega
    simp_all

/-- A register that no op of the bundle writes is kept. -/
theorem path_reg (c : St) (r : Reg) : ∀ (l : List Instr) (u : St), l.all okIns = true → (∀ i ∈ l, ∀ r', written i = some r' → r ≠ r') →
    (l.foldl (slimMem c) u).reg r = u.reg r ∧ (l.foldl (slimScalar c) u).reg r = u.reg r
  | [], _, _, _ => ⟨rfl, rfl⟩
  | i :: l, u, h, k => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have one : (slimMem c u i).reg r = u.reg r ∧ (slimScalar c u i).reg r = u.reg r := by
      have hw := k i (.head _)
      cases i
      case stV r' pm | ldV r' pm => exact ⟨setReg_other _ _ _ _ (hw r' rfl), rfl⟩
      case mv d x | add d x y s | logic o d x y => exact ⟨rfl, setReg_other _ _ _ _ (hw d rfl)⟩
      all_goals first | (cases h.1; done) | exact ⟨rfl, rfl⟩
    obtain ⟨a, _⟩ := path_reg c r l (slimMem c u i) h.2 fun j hj => k j (.tail _ hj)
    obtain ⟨_, b⟩ := path_reg c r l (slimScalar c u i) h.2 fun j hj => k j (.tail _ hj)
    exact ⟨a.trans one.1, b.trans one.2⟩

theorem path_size (c : St) : ∀ (l : List Instr) (u : St), l.all okIns = true →
    ((l.foldl (slimMem c) u).a.size = u.a.size ∧ (l.foldl (slimMem c) u).g.size = u.g.size) ∧ (l.foldl (slimScalar c) u).a.size = u.a.size ∧ (l.foldl (slimScalar c) u).g.size = u.g.size
  | [], _, _ => ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  | i :: l, u, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have sr : ∀ (r : Reg) (v : Word), (u.setReg r v).a.size = u.a.size ∧ (u.setReg r v).g.size = u.g.size := fun r v => by
      unfold St.setReg; split <;> simp
    have one : ((slimMem c u i).a.size = u.a.size ∧ (slimMem c u i).g.size = u.g.size) ∧ (slimScalar c u i).a.size = u.a.size ∧ (slimScalar c u i).g.size = u.g.size := by
      cases i
      case stV r' pm | ldV r' pm => exact ⟨sr _ _, rfl, rfl⟩
      case mv d x | add d x y s | logic o d x y => exact ⟨⟨rfl, rfl⟩, sr _ _⟩
      all_goals first | (cases h.1; done) | exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨a, _⟩ := path_size c l (slimMem c u i) h.2
    obtain ⟨_, b⟩ := path_size c l (slimScalar c u i) h.2
    exact ⟨⟨a.1.trans one.1.1, a.2.trans one.1.2⟩, b.1.trans one.2.1, b.2.trans one.2.2⟩

theorem path_ctl (c : St) : ∀ (l : List Instr) (u : St), l.all okIns = true →
    ((l.foldl (slimMem c) u).jump = u.jump ∧ (l.foldl (slimMem c) u).loops = u.loops) ∧ (l.foldl (slimScalar c) u).jump = u.jump ∧ (l.foldl (slimScalar c) u).loops = u.loops
  | [], _, _ => ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  | i :: l, u, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have sr : ∀ (r : Reg) (v : Word), (u.setReg r v).jump = u.jump ∧ (u.setReg r v).loops = u.loops := fun r v => by
      unfold St.setReg; split <;> exact ⟨rfl, rfl⟩
    have one : ((slimMem c u i).jump = u.jump ∧ (slimMem c u i).loops = u.loops) ∧ (slimScalar c u i).jump = u.jump ∧ (slimScalar c u i).loops = u.loops := by
      cases i
      case stV r' pm | ldV r' pm => exact ⟨sr _ _, rfl, rfl⟩
      case mv d x | add d x y s | logic o d x y => exact ⟨⟨rfl, rfl⟩, sr _ _⟩
      all_goals first | (cases h.1; done) | exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨a, _⟩ := path_ctl c l (slimMem c u i) h.2
    obtain ⟨_, b⟩ := path_ctl c l (slimScalar c u i) h.2
    exact ⟨⟨a.1.trans one.1.1, a.2.trans one.1.2⟩, b.1.trans one.2.1, b.2.trans one.2.2⟩

/-- One bundle that both checks take. -/
theorem bundle_ok {E : St} {cx : Cx} {m dd : Nat} {nd : Node} (H : SumOk (env E cx.sh) cx.sh.sum) (room : Room E cx.sh m) (spot : SpotOk cx.sh m) (p : MProg) (q : Plan) (hm : ∀ r, q.count = some r → (E.reg r).toNat = m)
    (h0 : 0 < m) (hm' : m ≤ 65536) (ins : List Instr) (hins : p.code[nd.pc]? = some ins) (hbad : insBad p.code cx.sh nd ins = none) {s : St} (hsl : s.sload = []) (hh : Holds E m nd dd (slim s))
    {d d' : D} (R : Rel (env E cx.sh) (first cx m dd) d s) (n : Nat) (hn : (n : Int) = firstO cx m dd + d.done) (M : MemOk E cx.sh m n s.dmem) (hd : bundleD cx nd ins d = .ok d')
    (l : List Node) (hl : next p q nd = some l) (hcl : ∀ x y, l = x :: y → counts x.loop = true ∧ smallCnt x.cnt = true) :
    ∃ v, step p s = .ok v ∧ Rel (env E cx.sh) (first cx m dd) d' v ∧ (∃ n' : Nat, (n' : Int) = firstO cx m dd + d'.done ∧ MemOk E cx.sh m n' v.dmem) ∧ v.sload = [] ∧
      ((nd.jump = some 0 ∧ v.halted = true ∧ v.jump = none ∧ (nd.loop = none → nd.inner = none → v.loops = [])) ∨ ∃ n' ∈ l, ∃ dd', Goes m l n' dd dd' ∧ Holds E m n' dd' (slim v)) ∧
      (∀ r, cx.sh.clob.contains r = false → v.reg r = s.reg r) ∧ v.a.size = s.a.size ∧ v.g.size = s.g.size := by
  unfold insBad at hbad
  split at hbad; · cases hbad
  rename_i b1
  split at hbad; · cases hbad
  rename_i b2
  split at hbad; · cases hbad
  rename_i b3
  split at hbad; · cases hbad
  rename_i b4
  split at hbad; · cases hbad
  rename_i b5
  have hok : ins.all okIns = true := by simpa using b1
  have hc : counts nd.loop = true := by simpa using b4
  have hpc : s.pc = nd.pc := hh.pc
  have hins' : p.code[s.pc]? = some ins := by rw [hpc]; exact hins
  have R0 := land_ok R
  -- the data path
  obtain ⟨d1, t, t1, t2, t3, t4, t5⟩ : ∃ d1 t, (if isFnop ins then .ok (landNco (landData s)) else dataPath p s.pc ins (landNco (landData s))) = .ok t ∧
      Rel (env E cx.sh) (first cx m dd) d1 t ∧ t.vHist = s.vHist ∧ (∃ n' : Nat, (n' : Int) = firstO cx m dd + d1.done ∧ MemOk E cx.sh m n' t.dmem) ∧ d' = ageD d.vp d1 := by
    unfold bundleD at hd
    dsimp only at hd
    cases hf : isFnop ins with
    | true =>
      rw [hf] at hd
      cases hd
      exact ⟨_, _, rfl, R0, rfl, ⟨n, hn, M⟩, rfl⟩
    | false =>
      rw [hf] at hd
      simp only [Bool.false_eq_true, if_false] at hd
      split at hd
      · rename_i d1 hp
        cases hd
        obtain ⟨t, a1, a2, a3, a4⟩ := path_ok (s0 := landNco (landData s)) H room spot p ins hok h0 hc hh (by simpa using b5) R0 n hn M hp
        exact ⟨d1, t, by rw [hpc]; exact a1, a2, a3, a4, rfl⟩
      · cases hd
  have t6 : slim t = (if isFnop ins then slim s else slimPath ins (slim s)) ∧ t.sload = [] := by
    cases hf : isFnop ins with
    | true => rw [hf] at t1; cases t1; exact ⟨rfl, hsl⟩
    | false =>
      rw [hf] at t1
      simp only [Bool.false_eq_true, if_false] at t1 ⊢
      obtain ⟨a, b, _⟩ := path_slim (D := []) p s.pc ins _ t (all_plain hok []) t1
      refine ⟨a, ?_⟩
      have := b (fun x hx => by rw [show (landNco (landData s)).sload = [] from hsl] at hx; cases hx)
      cases hls : t.sload with
      | nil => rfl
      | cons x _ => cases this x (by rw [hls]; exact .head _)
  obtain ⟨t6, t7⟩ := t6
  have ctl : (if isFnop ins then slim s else slimPath ins (slim s)).jump = s.jump ∧ (if isFnop ins then slim s else slimPath ins (slim s)).loops = s.loops := by
    split
    · exact ⟨rfl, rfl⟩
    · obtain ⟨a, b⟩ := path_ctl (slim s) ins (slim s) hok
      obtain ⟨_, c⟩ := path_ctl (slim s) ins (ins.foldl (slimMem (slim s)) (slim s)) hok
      exact ⟨c.1.trans a.1, c.2.trans a.2⟩
  have hu : (if isFnop ins then slim s else slimPath ins (slim s)).jump = s.jump ∧ (isBegin ins = true →
      (match (if isFnop ins then slim s else slimPath ins (slim s)).loops.head? with | some f => f.start != s.pc | none => true) = true →
      ∃ cnt e, (if isFnop ins then slim s else slimPath ins (slim s)).loopCnt = some cnt ∧ p.loopEnd.lookup s.pc = some e ∧ cnt ≤ 65536) := by
    unfold next at hl
    split at hl
    · rename_i hj
      have nb : isBegin ins = false := by
        cases hb : isBegin ins with
        | false => rfl
        | true => rw [hb, hj] at b3; simp at b3
      refine ⟨?_, fun h => by rw [nb] at h; cases h⟩
      exact ctl.1
    · rw [hins] at hl
      dsimp only at hl
      split at hl; · cases hl
      rename_i tr cnt hw
      split at hl; · cases hl
      rename_i lp inn tr' he
      split at hl
      rotate_left; · cases hl
      cases hl
      obtain ⟨_, k2, k3⟩ := path_says q hm h0 hh ins tr cnt hw
      refine ⟨k2.jump, fun hb hf => ?_⟩
      unfold enter at he
      rw [hb] at he
      simp only [if_true] at he
      have hlo := hh.loop
      -- the count of a loop that begins
      have new : ∀ N e, cnt = some N → p.loopEnd.lookup nd.pc = some e → N.val m ≤ 65536 →
          ∃ cnt e, (if isFnop ins then slim s else slimPath ins (slim s)).loopCnt = some cnt ∧ p.loopEnd.lookup s.pc = some e ∧ cnt ≤ 65536 := fun N e hN hle hs =>
        ⟨N.val m, e, (k3 N hN).1, by rw [hpc]; exact hle, hs⟩
      have small : ∀ k, cnt = some (.num k) → k ≤ 65536 := fun k hk => by
        have : smallCnt cnt = true := by
          unfold after at hcl
          repeat' split at hcl
          all_goals exact (hcl _ _ rfl).2
        rw [hk] at this
        simpa [smallCnt] using this
      cases hin : nd.inner with
      | some x =>
        obtain ⟨a, b, k⟩ := x
        rw [hin] at he hlo
        obtain ⟨_, O, hL, _⟩ := hlo
        simp only [] at he
        split at he
        · rename_i hx
          rw [k2.loops, hL] at hf
          have hx : a = nd.pc := hx
          simp [hx, hpc] at hf
        · cases he
      | none =>
      rw [hin] at he hlo
      simp only [] at he
      cases hnl : nd.loop with
      | some x =>
        obtain ⟨a, b, N⟩ := x
        rw [hnl] at he hlo
        simp only [] at he
        split at he
        · rename_i hx
          rw [k2.loops, hlo.2] at hf
          have hx : a = nd.pc := hx
          simp [hx, hpc] at hf
        · split at he
          · rename_i k e hle
            exact new _ e rfl hle (small k rfl)
          · cases he
      | none =>
        rw [hnl] at he
        simp only [] at he
        split at he
        · rename_i N e hle
          cases N with
          | num k => exact new _ e rfl hle (small k rfl)
          | m => exact new _ e rfl hle hm'
        · cases he
  have e1 : t.jump = s.jump := (congrArg St.jump t6 : (slim t).jump = _).trans hu.1
  have e2 : t.loops = (if isFnop ins then slim s else slimPath ins (slim s)).loops := (congrArg St.loops t6 : (slim t).loops = _)
  have e3 : t.loopCnt = (if isFnop ins then slim s else slimPath ins (slim s)).loopCnt := (congrArg St.loopCnt t6 : (slim t).loopCnt = _)
  obtain ⟨pc, lo, j, hal, hst⟩ := step_ok p s t ins hins' hok t1 t7 (fun hb hf => by rw [e3]; rw [e2] at hf; exact hu.2 hb hf) (fun _ hr => by
    rw [e1, show s.jump = nd.jump.map (·, none) from hh.jump]
    cases hj : nd.jump with
    | none => rfl
    | some x => rw [hr, hj] at b3; simp at b3)
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_⟩
  · rw [t5, ← t3]
    exact age_ok t2 (fun p hp => R.vp p hp) _ _ _ _ _
  · rw [t5]; exact t4
  · show t.sload.map _ = []
    rw [t7]; rfl
  · obtain ⟨sl, _, _⟩ := step_slim p s _ (by rw [hins']; exact List.all_eq_true.mpr fun i hi => by have := List.all_eq_true.mp hok i hi; cases i <;> first | rfl | cases this) hsl hst
    rcases step_goes p q hm h0 hh l hl [] (fun _ h => nomatch h) with ⟨g1, g2⟩ | g
    · have b3' : isRts ins = false ∧ isBegin ins = false := by
        rw [g1] at b3
        cases h1 : isRts ins <;> cases h2 : isBegin ins <;> simp [h1, h2] at b3 ⊢
      have hj : s.jump = some (0, none) := hh.jump.trans (by rw [g1]; rfl)
      refine .inl ⟨g1, (congrArg St.halted sl).trans g2, (congrArg St.jump sl).trans ?_, fun hnl hni => (congrArg St.loops sl).trans ?_⟩
      · unfold slimStep slimNext
        rw [show (slim s).pc = s.pc from rfl, hins']
        simp only [Option.getD_some]
        have e : (if isFnop ins then slim s else slimPath ins (slim s)).jump = some (0, none) := ctl.1.trans hj
        have c : ((!ins.any fun | .fnop => true | _ => false) && ins.any (fun | .rts => true | _ => false)) = false := by
          show (!isFnop ins && isRts ins) = false
          rw [b3'.1, Bool.and_false]
        refine (if_neg (fun k => Bool.false_ne_true (c.symm.trans k))).trans ?_
        show (match (if isFnop ins then slim s else slimPath ins (slim s)).jump with | some (n + 1, x) => some (n, x) | _ => none) = none
        rw [e]
      · have hlo := hh.loop
        rw [hnl, hni] at hlo
        have e : (if isFnop ins then slim s else slimPath ins (slim s)).loops = [] := ctl.2.trans hlo.2
        have h3 : loops0 p s.pc ins (if isFnop ins then slim s else slimPath ins (slim s)) = [] := by
          unfold loops0; rw [b3'.2, e]; rfl
        unfold slimStep
        rw [show (slim s).pc = s.pc from rfl, hins']
        show (popLoops s.pc (loops0 p s.pc ins (if isFnop ins then slim s else slimPath ins (slim s)))).1 = []
        rw [h3]; rfl
    · refine .inr ?_
      rw [sl]
      exact g
  · have ss : ∀ r, (if isFnop ins then slim s else slimPath ins (slim s)).reg r = t.reg r := fun r => by rw [← t6]; rfl
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · show t.reg r = s.reg r
      rw [← ss]
      split
      · rfl
      · have hw : ∀ i ∈ ins, ∀ r', written i = some r' → r ≠ r' := fun i hi r' hw e => by
          subst e
          refine b2 (List.any_eq_true.mpr ⟨i, hi, ?_⟩)
          rw [hw]
          dsimp only
          rw [hr]; rfl
        exact (path_reg (slim s) r ins _ hok hw).2.trans (path_reg (slim s) r ins _ hok hw).1
    · show (slim t).a.size = s.a.size
      rw [t6]
      split
      · rfl
      · exact (path_size (slim s) ins _ hok).2.1.trans (path_size (slim s) ins _ hok).1.1
    · show (slim t).g.size = s.g.size
      rw [t6]
      split
      · rfl
      · exact (path_size (slim s) ins _ hok).2.2.trans (path_size (slim s) ins _ hok).1.2

/-! ## What all rounds have in common -/

theorem VOk.le {e : Env} {T : Int} {n : Nat} {x y : V} {f : Nat → Word} (h : V.le x y = true) (k : VOk e T n y f) : VOk e T n x f := by
  cases x with
  | bad => exact bad_ok
  | part => exact fun _ h => nomatch h
  | ok t => rw [show V.ok t = y by simpa [V.le] using h]; exact k

theorem POk.le {e : Env} {T : Int} {x y : V} {f : Nat → Word} (h : V.le x y = true) (k : POk e T y f) : POk e T x f := by
  cases x with
  | bad | ok => exact whole_ok rfl
  | part n t => rw [show V.part n t = y by simpa [V.le] using h]; exact k

theorem allLe_get {α : Type} (f : α → α → Bool) : ∀ (l k : List α), allLe f l k = true → l.length = k.length ∧ ∀ (i : Nat) x y, l[i]? = some x → k[i]? = some y → f x y = true
  | [], [], _ => ⟨rfl, fun _ _ _ h => by cases h⟩
  | x :: l, y :: k, h => by
    unfold allLe at h
    rw [Bool.and_eq_true] at h
    obtain ⟨a, b⟩ := allLe_get f l k h.2
    refine ⟨congrArg (· + 1) a, fun i u v hu hv => ?_⟩
    cases i with
    | zero => cases hu; cases hv; exact h.1
    | succ i => exact b i u v hu hv
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem optLe_ok {α : Type} [DecidableEq α] {x y : Option α} (h : optLe x y = true) : ∀ a, x = some a → y = some a := fun a ha => by
  subst ha
  have : some a = y := by simpa [optLe] using h
  exact this.symm

theorem allLe_opt {α : Type} [DecidableEq α] {l k : List (Option α)} (h : allLe optLe l k = true) (i : Nat) (a : α) (ha : l[i]?.getD none = some a) : k[i]?.getD none = some a := by
  obtain ⟨h1, h2⟩ := allLe_get _ _ _ h
  cases hl : l[i]? with
  | none => rw [hl] at ha; cases ha
  | some x =>
    rw [hl] at ha
    have : i < k.length := by rw [← h1]; exact (List.getElem?_eq_some_iff.mp hl).1
    have hk : k[i]? = some k[i] := List.getElem?_eq_getElem this
    rw [hk]
    exact optLe_ok (h2 i x _ hl hk) a ha

theorem preLe_ok {α β : Type} (f : α → α → Bool) {r : α → β → Prop} {P Q : List β → Prop} (hf : ∀ x y z, f x y = true → r y z → r x z) (hQ : ∀ k, Q k) :
    ∀ (l k : List α) (z : List β), preLe f l k = true → Pre r P k z → Pre r Q l z
  | [], _, z, _, _ => hQ z
  | x :: l, y :: k, [], _, h => h.elim
  | x :: l, y :: k, _ :: z, h, j => by
    unfold preLe at h
    rw [Bool.and_eq_true] at h
    exact ⟨hf _ _ _ h.1 j.1, preLe_ok f hf hQ l k z h.2 j.2⟩
  | _ :: _, [], _, h, _ => by cases h

/-- The same if the lists have one length: then the rest is the same. -/
theorem preLe_len {α β : Type} (f : α → α → Bool) {r : α → β → Prop} {P Q : List β → Prop} (hf : ∀ x y z, f x y = true → r y z → r x z) (hQ : ∀ k, P k → Q k) :
    ∀ (l k : List α) (z : List β), l.length = k.length → preLe f l k = true → Pre r P k z → Pre r Q l z
  | [], [], z, _, _, h => hQ z h
  | x :: l, y :: k, [], _, _, h => h.elim
  | x :: l, y :: k, _ :: z, hl, h, j => by
    unfold preLe at h
    rw [Bool.and_eq_true] at h
    exact ⟨hf _ _ _ h.1 j.1, preLe_len f hf hQ l k z (Nat.succ.inj hl) h.2 j.2⟩
  | _ :: _, [], _, h, _, _ => by cases h
  | [], _ :: _, _, h, _, _ => by cases h

theorem Rel.le {e : Env} {T : Int} {x y : D} {s : St} (h : x.le y = true) (R : Rel e T y s) : Rel e T x s := by
  unfold D.le at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  obtain ⟨l1, g1⟩ := allLe_get _ _ _ h1
  obtain ⟨l6, _⟩ := allLe_get _ _ _ h6
  obtain ⟨l7, g7⟩ := allLe_get _ _ _ h7
  have ops : ∀ a b (o : OpRes), (a.age == b.age && (!a.real || b.real) && (!a.whole || b.whole) && (!a.cplx || b.cplx) && a.v.le b.v) = true → OpOk e T b o → OpOk e T a o := fun a b o h k => by
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h4⟩ := h
    exact ⟨h1 ▸ k.1, k.2.1.le h4, fun e => k.2.2.1 (by simpa [e] using h2), fun e => k.2.2.2.1 (by simpa [e] using h3), fun e => k.2.2.2.2 (by simpa [e] using h5)⟩
  exact { R with
    vl := l1.trans R.vl
    vra := fun i hi => by
      have hx : i < x.vra.length := by rw [l1, R.vl]; exact hi
      have hy : i < y.vra.length := by rw [R.vl]; exact hi
      have := R.vra i hi
      rw [List.getElem?_eq_getElem hy] at this
      rw [List.getElem?_eq_getElem hx]
      exact VOk.le (g1 i _ _ (List.getElem?_eq_getElem hx) (List.getElem?_eq_getElem hy)) this
    part := fun i hi => by
      have hx : i < x.vra.length := by rw [l1, R.vl]; exact hi
      have hy : i < y.vra.length := by rw [R.vl]; exact hi
      have := R.part i hi
      rw [List.getElem?_eq_getElem hy] at this
      rw [List.getElem?_eq_getElem hx]
      exact POk.le (g1 i _ _ (List.getElem?_eq_getElem hx) (List.getElem?_eq_getElem hy)) this
    rag := fun q g hq hg => R.rag q g hq (allLe_opt h2 q g hg)
    prec := fun p hp => R.prec p (optLe_ok h3 p hp)
    vp := fun p hp => R.vp p (optLe_ok h4 p hp)
    vh := fun i p hp => R.vh i p (allLe_opt h5 i p hp)
    ml := l6.trans R.ml
    sl := l7.trans R.sl
    mode := fun q g hq hg => R.mode q g hq (allLe_opt h6 q g hg)
    snaps := fun q hq => by
      have hx : q < x.snaps.length := by rw [l7, R.sl]; exact hq
      have hy : q < y.snaps.length := by rw [R.sl]; exact hq
      have := R.snaps q hq
      rw [List.getElem?_eq_getElem hy] at this
      rw [List.getElem?_eq_getElem hx]
      refine preLe_ok _ (fun a b z h k => ?_) (fun _ => trivial) _ _ _ (g7 q _ _ (List.getElem?_eq_getElem hx) (List.getElem?_eq_getElem hy)) this
      rw [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨h.1 ▸ k.1, k.2.le h.2⟩
    ops := by
      cases ho : x.old with
      | none => exact preLe_ok _ (fun a b z => ops a b z) (fun _ _ h => nomatch h) _ _ _ h8 R.ops
      | some a =>
        rw [ho] at h9
        cases hy : y.old with
        | none => rw [hy] at h9; cases h9
        | some b =>
          rw [hy] at h9
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h9
          refine preLe_len _ (fun a b z => ops a b z) (fun k hk c hc o ho => ?_) _ _ _ h9.2 h8 R.ops
          cases hc
          obtain ⟨k1, k2⟩ := hk b hy o ho
          exact ⟨Nat.le_trans h9.1 k1, k2⟩
    fly := by rw [show x.fly = y.fly by simpa using h10]; exact R.fly
    dat := fun l hl => R.dat l (optLe_ok h11 l hl)
    rot := fun b hb => R.rot b (optLe_ok h13 b hb)
    fft := fun v hv => R.fft v (optLe_ok h14 v hv) }

theorem le_done {x y : D} (h : x.le y = true) : x.done = y.done := by
  unfold D.le at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

/-! ## A piece of the way -/

/-- Registers outside the list are kept. -/
structure Same' (sh : Shape) (s v : St) : Prop where
  regs : ∀ r, sh.clob.contains r = false → v.reg r = s.reg r
  a : v.a.size = s.a.size
  g : v.g.size = s.g.size

theorem Same'.rfl {sh : Shape} {s : St} : Same' sh s s := ⟨fun _ _ => Eq.refl _, Eq.refl _, Eq.refl _⟩
theorem Same'.trans {sh : Shape} {s t u : St} (h : Same' sh s t) (k : Same' sh t u) : Same' sh s u := ⟨fun r hr => (k.1 r hr).trans (h.1 r hr), k.2.trans h.2, k.3.trans h.3⟩

/-- What is true of the vector side and of memory. -/
structure Data (E : St) (cx : Cx) (m dd : Nat) (d : D) (s : St) : Prop where
  rel : Rel (env E cx.sh) (first cx m dd) d s
  mem : ∃ n : Nat, (n : Int) = firstO cx m dd + d.done ∧ MemOk E cx.sh m n s.dmem
  sload : s.sload = []
  sum : SumOk (env E cx.sh) cx.sh.sum

theorem counts_some {b : Node} (h : b.loop.isSome = true ∧ counts b.loop = true) {s x N} (hb : b.loop = some (s, x, N)) : N = .m := by
  rw [hb] at h
  cases N with
  | num => cases h.2
  | m => rfl

/-- Where `go` ends. -/
def Ended (E : St) (cx : Cx) (m dd : Nat) (v : St) : Out → Prop
  | .halt d => Data E cx m dd d v ∧ v.halted = true ∧ v.jump = none ∧ v.loops = []
  | .split b e d => Data E cx m dd d v ∧ counts b.loop = true ∧ ((Holds E m b (dd + 1) (slim v)) ∨ (Holds E m e 0 (slim v) ∧ m = dd + 1))

/-- What a caller promises about the count. -/
structure CountOk (E : St) (q : Plan) (m : Nat) : Prop where
  reg : ∀ r, q.count = some r → (E.reg r).toNat = m
  pos : 0 < m
  le : m ≤ 65536

theorem go_ok {E : St} {cx : Cx} {m dd : Nat} (room : Room E cx.sh m) (spot : SpotOk cx.sh m) (p : MProg) (q : Plan) (hm : CountOk E q m) : ∀ (f : Nat) (nd : Node) (d : D) (s : St) (o : Out),
    go (bareProg p.code p.loopEnd) q cx f nd d = .ok o → Data E cx m dd d s → Holds E m nd dd (slim s) → ∃ k v, k ≤ f ∧ steps p k s = .ok v ∧ Same' cx.sh s v ∧ Ended E cx m dd v o
  | 0, _, _, _, _, h, _, _ => by cases h
  | f + 1, nd, d, s, o, h, hD, hh => by
    unfold go at h
    split at h; · cases h
    rename_i ins hins
    have hins : p.code[nd.pc]? = some ins := hins
    split at h; · cases h
    rename_i hbad
    split at h; · cases h
    rename_i d' hd
    obtain ⟨n, n1, n2⟩ := hD.mem
    have B := fun l hl hcl => bundle_ok hD.sum room spot p q hm.reg hm.pos hm.le ins hins hbad hD.sload hh hD.rel n n1 n2 hd l hl hcl
    have one : ∀ v, step p s = .ok v → steps p 1 s = .ok v := fun v hv => by
      show (if s.halted then throw "halted" else step p s >>= steps p 0) = _
      rw [show s.halted = false from hh.halted, hv]; rfl
    split at h
    · cases h
    · rename_i hn
      split at h; · cases h
      rename_i hnl
      cases h
      obtain ⟨v, v1, v2, v3, v4, v5, v6, v7, v8⟩ := B [] hn (fun _ _ h => nomatch h)
      rcases v5 with ⟨_, a, b, c⟩ | ⟨_, hx, _⟩
      · exact ⟨1, v, by omega, one v v1, ⟨v6, v7, v8⟩, ⟨v2, v3, v4, hD.sum⟩, a, b, c (by simp at hnl; exact hnl.1) (by simp at hnl; exact hnl.2)⟩
      · cases hx
    · rename_i n' hn
      split at h; · cases h
      rename_i hcn
      split at h; · cases h
      rename_i hcs
      obtain ⟨v, v1, v2, v3, v4, v5, v6, v7, v8⟩ := B [n'] hn (fun x y h => by cases h; exact ⟨by simpa using hcn, by simpa using hcs⟩)
      rcases v5 with ⟨a, _⟩ | ⟨n2, hx, dd', hg, hv⟩
      · have : next p q nd = some [] := by unfold next; rw [if_pos a]
        rw [show next p q nd = some [n'] from hn] at this; cases this
      · rcases hg with ⟨g1, g2⟩ | ⟨b, e, s, x, N, g1, _⟩
        · cases g1
          subst g2
          obtain ⟨k, w, kf, w1, w2, w3⟩ := go_ok room spot p q hm f n' d' v o h ⟨v2, v3, v4, hD.sum⟩ hv
          exact ⟨1 + k, w, by omega, steps_trans (one v v1) w1, Same'.trans ⟨v6, v7, v8⟩ w2, w3⟩
        · cases g1
    · rename_i b e r hn
      split at h; · cases h
      rename_i hcn
      cases h
      obtain ⟨v, v1, v2, v3, v4, v5, v6, v7, v8⟩ := B _ hn (fun x y h => by cases h; simp at hcn; exact ⟨hcn.1.2, hcn.2⟩)
      rcases v5 with ⟨a, _⟩ | ⟨n2, hx, dd', hg, hv⟩
      · have : next p q nd = some [] := by unfold next; rw [if_pos a]
        rw [show next p q nd = some (b :: e :: r) from hn] at this; cases this
      · rcases hg with ⟨g1, g2⟩ | ⟨b', e', s', x, N, g1, g2, g3, g4⟩
        · cases g1
        · cases g1
          refine ⟨1, v, by omega, one v v1, ⟨v6, v7, v8⟩, ⟨v2, v3, v4, hD.sum⟩, by simp at hcn; exact hcn.1.2, ?_⟩
          rcases g4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl, g5⟩
          · exact .inl hv
          · rw [counts_some (by rw [Bool.not_eq_true'] at hcn; simp only [Bool.not_eq_false, Bool.and_eq_true] at hcn; exact hcn.1) g2] at g5
            exact .inr ⟨hv, g5⟩

/-! ## The rounds -/

theorem unit_last (u m dd : Nat) (h : m = dd + 1) : u * m = u * dd + u := by rw [h, Nat.mul_add, Nat.mul_one]

/-- The next round, and the end behind the last one, count their lines from `unit` further on. -/
theorem Data.next {E : St} {sh : Shape} {m dd : Nat} {d : D} {s : St} (h : Data E ⟨sh, false⟩ m dd d s) (cx : Cx) (hc : cx.sh = sh) (dd' : Nat) (hf : first cx m dd' = first ⟨sh, false⟩ m dd + sh.unit) (hfo : firstO cx m dd' = firstO ⟨sh, false⟩ m dd + sh.outU) :
    Data E cx m dd' (d.sh (-sh.unit) (-sh.outU)) s := by
  subst hc
  obtain ⟨n, n1, n2⟩ := h.mem
  have e : ((first ⟨cx.sh, false⟩ m dd : Nat) : Int) - (-(cx.sh.unit : Int)) = (first cx m dd' : Nat) := by rw [hf]; omega
  refine ⟨?_, ⟨n, ?_, n2⟩, h.sload, h.sum⟩
  · have := h.rel.sh (-(cx.sh.unit : Int)) (-(cx.sh.outU : Int))
    rw [e] at this; exact this
  · rw [n1, hfo]; unfold D.sh; dsimp only; omega

theorem Data.le {E : St} {cx : Cx} {m dd : Nat} {x y : D} {s : St} (h : x.le y = true) (k : Data E cx m dd y s) : Data E cx m dd x s := by
  obtain ⟨n, n1, n2⟩ := k.mem
  exact ⟨k.rel.le h, ⟨n, by rw [le_done h]; exact n1, n2⟩, k.sload, k.sum⟩

theorem rounds_ok (p : MProg) (q : Plan) (sh : Shape) (fuel : Nat) (b : Node) : ∀ (f : Nat) (i : D) (e : Node) (i' d : D), rounds p q sh fuel b f i = .ok (e, i', d) →
    ∃ dx, go p q ⟨sh, false⟩ fuel b i' = .ok (.split b e dx) ∧ d = dx.sh (-sh.unit) (-sh.outU) ∧ i'.le d = true
  | 0, _, _, _, _, h => by cases h
  | f + 1, i, e, i', d, h => by
    unfold rounds at h
    split at h
    · cases h
    · cases h
    · rename_i b' e' dx hg
      dsimp only at h
      split at h; · cases h
      rename_i h2
      split at h; · cases h
      split at h; · cases h
      have hb : b' = b := by simpa using h2
      subst hb
      split at h
      · rename_i hle
        cases h
        exact ⟨dx, hg, rfl, hle⟩
      · exact rounds_ok p q sh fuel b' f _ e i' d h

theorem loop_ok {E : St} {sh : Shape} {m : Nat} (room : Room E sh m) (spot : SpotOk sh m) (p : MProg) (q : Plan) (hm : CountOk E q m) (fuel : Nat) (b e : Node) (i dx : D)
    (hg : go (bareProg p.code p.loopEnd) q ⟨sh, false⟩ fuel b i = .ok (.split b e dx)) (hle : i.le (dx.sh (-sh.unit) (-sh.outU)) = true) (hc : counts b.loop = true) :
    ∀ (r dd : Nat) (s : St), m - dd = r → Data E ⟨sh, false⟩ m dd i s → Holds E m b dd (slim s) →
      ∃ k v, k ≤ r * fuel ∧ steps p k s = .ok v ∧ Same' sh s v ∧ Data E ⟨sh, true⟩ m 0 (dx.sh (-sh.unit) (-sh.outU)) v ∧ Holds E m e 0 (slim v) := by
  intro r
  induction r with
  | zero =>
    intro dd s hr _ hh
    have := round_lt hh hm.pos hc
    omega
  | succ r ih =>
    intro dd s hr hD hh
    obtain ⟨k, v, kf, v1, v2, v3, _, hv⟩ := go_ok (cx := ⟨sh, false⟩) room spot p q hm fuel b i s _ hg hD hh
    rcases hv with hv | ⟨hv, hl⟩
    · obtain ⟨k', w, kf', w1, w2, w3⟩ := ih (dd + 1) v (by omega) (Data.le hle (v3.next ⟨sh, false⟩ rfl (dd + 1) (by unfold first; dsimp only; rw [if_neg (by decide), if_neg (by decide), Nat.mul_add, Nat.mul_one]) (by unfold firstO; dsimp only; rw [if_neg (by decide), if_neg (by decide), Nat.mul_add, Nat.mul_one]))) hv
      exact ⟨k + k', w, by rw [Nat.succ_mul]; omega, steps_trans v1 w1, v2.trans w2, w3⟩
    · exact ⟨k, v, by rw [Nat.succ_mul]; omega, v1, v2, v3.next ⟨sh, true⟩ rfl 0 (by unfold first; dsimp only; rw [if_pos rfl, if_neg (by decide)]; exact unit_last _ m dd hl) (by unfold firstO; dsimp only; rw [if_pos rfl, if_neg (by decide)]; exact unit_last _ m dd hl), hv⟩

/-! ## The whole text -/

theorem finish_ok {E : St} {sh : Shape} {m : Nat} (room : Room E sh m) (spot : SpotOk sh m) (p : MProg) (q : Plan) (hm : CountOk E q m) (fuel : Nat) (e : Node) (d : D)
    (h : finish (bareProg p.code p.loopEnd) q sh fuel e d = .ok ()) (s : St) (hD : Data E ⟨sh, true⟩ m 0 d s) (hh : Holds E m e 0 (slim s)) :
    ∃ k v d', k ≤ fuel ∧ steps p k s = .ok v ∧ Same' sh s v ∧ Data E ⟨sh, true⟩ m 0 d' v ∧ (v.halted = true ∧ v.jump = none ∧ v.loops = []) ∧ endBad sh d' = none := by
  unfold finish at h
  split at h
  · cases h
  · cases h
  · rename_i d' hg
    split at h
    · cases h
    · rename_i hb
      obtain ⟨k, v, kf, v1, v2, v3, v4⟩ := go_ok (cx := ⟨sh, true⟩) room spot p q hm fuel e d s _ hg hD hh
      exact ⟨k, v, d', kf, v1, v2, v3, v4, hb⟩

theorem start_ok {E : St} {cx : Cx} (hb : cx.behind = false) (m : Nat) (s : St) (hs : Fresh s) (ha : AuReady s) (hE : E.dmem = s.dmem) (H : SumOk (env E cx.sh) cx.sh.sum) : Data E cx m 0 D.start s := by
  have f0 : first cx m 0 = 0 := by unfold first; rw [hb]; rfl
  have f1 : firstO cx m 0 = 0 := by unfold firstO; rw [hb]; rfl
  have none_ : ∀ {α : Type} (l : List (Option α)) (q : Nat) (g : α), (∀ x ∈ l, x = none) → l[q]?.getD none = some g → False := fun l q g hl h => by
    cases hx : l[q]? with
    | none => rw [hx] at h; cases h
    | some x => rw [hx, hl x (List.mem_of_getElem? hx)] at h; cases h
  refine ⟨?_, ⟨0, by rw [f1]; rfl, Nat.zero_le _, (fun _ _ h => absurd h (Nat.not_lt_zero _)), fun w _ => by rw [hE]⟩, hs.sload, H⟩
  exact {
    vs := hs.vra_size, vl := rfl
    vra := fun i hi x hx => by
      have : D.start.vra[i]?.getD (.bad ⟨0, 0⟩) = .bad ⟨0, 0⟩ := by
        unfold D.start; dsimp only; rw [List.getElem?_map]; cases (List.range 16)[i]? <;> rfl
      rw [this] at hx; cases hx
    part := fun i hi m x hx => by
      have : D.start.vra[i]?.getD (.bad ⟨0, 0⟩) = .bad ⟨0, 0⟩ := by
        unfold D.start; dsimp only; rw [List.getElem?_map]; cases (List.range 16)[i]? <;> rfl
      rw [this] at hx; cases hx
    us := hs.vraU_size, ps := ha.sprec_size
    rag := fun q g _ h => (none_ _ q g (by decide) h).elim
    prec := (fun _ h => nomatch h), vp := (fun _ h => nomatch h)
    vh := fun i p h => (none_ _ i p (by decide) h).elim
    ms := ha.mode_size, ml := rfl, sl := rfl, sg := ⟨ha.sign1, ha.sign2⟩
    mode := fun q g _ h => (none_ _ q g (by decide) h).elim
    ss := hs.snaps_size
    snaps := fun q hq => by match q, hq with | 0, _ | 1, _ | 2, _ => exact trivial
    ops := fun a h o ho => by
      cases h
      rcases ha.ops with h1 | ⟨o', r, h1, h2⟩
      · rw [h1] at ho; cases ho
      · rw [h1] at ho; cases ho; exact ⟨Nat.zero_le _, h2⟩
    fly := hs.inflight, dat := (fun _ h => nomatch h), flt := hs.fault, rot := (fun _ h => nomatch h), fft := (fun _ h => nomatch h) }

theorem start_holds (q : Plan) (m : Nat) (s : St) (hs : Fresh s) : Holds s m (Walk.start q s.pc) 0 (slim s) := by
  refine ⟨hs.a_size, hs.g_size, hs.halted, rfl, hs.jump, (fun N h => nomatch h), ⟨rfl, hs.loops⟩, (fun h => nomatch h), ?_⟩
  intro r l h
  have : l = ⟨some r, 0, 0, 0⟩ := by
    revert h
    show getR (q.regs.map fun r => (r, _)) r = some l → _
    generalize q.regs = rs
    induction rs with
    | nil => intro h; cases h
    | cons k rs ih =>
      intro h
      rw [List.map_cons, getR_cons] at h
      by_cases e : r = k
      · rw [if_pos e] at h; cases h; rw [e]
      · rw [if_neg e] at h; exact ih h
  subst this
  unfold Lin.val
  dsimp only
  rw [Int.zero_mul, Int.zero_mul]
  exact (BitVec.add_zero _).symm

theorem env_sum {q : Plan} {sh : Shape} (h : shapeBad q sh = none) (s : St) : SumOk (env s sh) sh.sum := by
  refine withSum_ok _ _ fun x hx => ?_
  unfold shapeBad at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i hc
  rw [hx] at hc
  simp only [Option.any_some, Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at hc
  exact hc.1

theorem shape_spot {q : Plan} {sh : Shape} (h : shapeBad q sh = none) (m : Nat) : SpotOk sh m := by
  refine spot_ok ?_ m
  unfold shapeBad at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i hc; simpa using hc

/-- **The check is right.** `s` is a state at the entry, `m` the value of the count register. The routine returns within the fuel of `run`, and

* word `j` of line `i` of the output is that of the wanted term, on the inputs as they were at the entry (for a sum, with the sum over all lines);
* no other word of memory is changed;
* the registers that the shape does not name are kept. -/
theorem lines_run (p : MProg) (q : Plan) (sh : Shape) (s : St) (hs : Fresh s) (ha : AuReady s) (hc : accepts p.code p.loopEnd q s.pc sh = true) (m : Nat) (hm : CountOk s q m)
    (room : Room s sh m) :
    ∃ k t, k < 9999999 ∧ steps p k s = .ok t ∧ t.halted = true ∧ t.fault = none ∧ t.sload = [] ∧ AuRest t ∧
      (∀ i j, i < sh.lines m → j < 32 → t.dmem.getD ((s.reg sh.out).toNat / 2 + 32 * i + j) 0#32 = wantW (env s sh) sh (sh.at m i) j) ∧
      (∀ w, ¬ ((s.reg sh.out).toNat / 2 ≤ w ∧ w < (s.reg sh.out).toNat / 2 + 32 * sh.lines m) → t.dmem.getD w 0#32 = s.dmem.getD w 0#32) ∧
      ∀ r, sh.clob.contains r = false → t.reg r = s.reg r := by
  have big : ∃ k t d, k < 9999999 ∧ steps p k s = .ok t ∧ Same' sh s t ∧ Data s ⟨sh, true⟩ m 0 d t ∧ (t.halted = true ∧ t.jump = none ∧ t.loops = []) ∧ endBad sh d = none ∧ SpotOk sh m := by
    unfold accepts at hc
    split at hc
    rotate_left; · cases hc
    rename_i r hr
    unfold check at hr
    dsimp only at hr
    split at hr; · cases hr
    rename_i hpl
    split at hr
    · cases hr
    · cases hr
    · rename_i b e dx hg
      split at hr; · cases hr
      rename_i hf
      split at hr; · cases hr
      rename_i hbig
      split at hr; · cases hr
      rename_i e' i d' hro
      split at hr; · cases hr
      rename_i hle
      split at hr; · cases hr
      rename_i hf'
      suffices ∃ k t d, k < 9999999 ∧ steps p k s = .ok t ∧ Same' sh s t ∧ Data s ⟨sh, true⟩ m 0 d t ∧ (t.halted = true ∧ t.jump = none ∧ t.loops = []) ∧ endBad sh d = none by
        obtain ⟨k, t, d, a, b, c, e, f, g⟩ := this; exact ⟨k, t, d, a, b, c, e, f, g, shape_spot hpl m⟩
      clear hr
      have spot := shape_spot hpl m
      have hle : i.le (dx.sh (-sh.unit) (-sh.outU)) = true := by simpa using hle
      obtain ⟨k, v, kf, v1, v2, v3, hcb, hv⟩ := go_ok (E := s) (cx := ⟨sh, false⟩) (dd := 0) room spot p q hm _ _ _ s _ hg (start_ok rfl m s hs ha rfl (env_sum hpl s)) (start_holds q m s hs)
      rcases hv with hv | ⟨hv, hl⟩
      · obtain ⟨dy, y1, rfl, y3⟩ := rounds_ok _ q sh _ b _ _ _ _ _ hro
        obtain ⟨k', w, kf', w1, w2, w3, w4⟩ := loop_ok room spot p q hm _ b e' i dy y1 y3 hcb _ 1 v rfl
          (Data.le hle (v3.next ⟨sh, false⟩ rfl 1 (by unfold first; dsimp only; rw [if_neg (by decide), if_neg (by decide)]; omega) (by unfold firstO; dsimp only; rw [if_neg (by decide), if_neg (by decide)]; omega))) hv
        obtain ⟨k2, t, d2, kf2, t1, t2, t3, t4, t5⟩ := finish_ok room spot p q hm _ e' _ hf' w w3 w4
        have : (m - 1) * roundLen (bareProg p.code p.loopEnd) q farthest b ≤ 65536 * roundLen (bareProg p.code p.loopEnd) q farthest b := Nat.mul_le_mul_right _ (by have := hm.le; omega)
        exact ⟨k + (k' + k2), t, d2, by omega, steps_trans v1 (steps_trans w1 t1), v2.trans (w2.trans t2), t3, t4, t5⟩
      · obtain ⟨k2, t, d2, kf2, t1, t2, t3, t4, t5⟩ := finish_ok room spot p q hm _ e _ hf v (v3.next ⟨sh, true⟩ rfl 0 (by unfold first; dsimp only; rw [if_pos rfl, if_neg (by decide)]; exact unit_last _ m 0 hl) (by unfold firstO; dsimp only; rw [if_pos rfl, if_neg (by decide)]; exact unit_last _ m 0 hl)) hv
        exact ⟨k + k2, t, d2, by omega, steps_trans v1 t1, v2.trans t2, t3, t4, t5⟩
  obtain ⟨k, t, d, tk, t1, t2, t3, ⟨t4, t5, t6⟩, t7, spot⟩ := big
  unfold endBad at t7
  split at t7; · cases t7
  rename_i e1
  split at t7; · cases t7
  split at t7; · cases t7
  rename_i e2
  have e1 : d.done = sh.rest := by simpa using e1
  have e2 : d.fly = [] := by simpa using e2
  split at t7; · cases t7
  rename_i o r ho
  split at t7
  rotate_left; · cases t7
  rename_i hor
  obtain ⟨n, n1, n2⟩ := t3.mem
  have hn : n = sh.lines m := by
    rw [e1] at n1; unfold firstO at n1; unfold Shape.lines; dsimp only at n1; rw [if_pos rfl] at n1; omega
  subst hn
  have R := t3.rel
  have hfly : t.inflight = [] := by have := R.fly; rw [e2] at this; exact this
  have hops : ∃ o r, t.ops = o :: r ∧ o.kind = .real := by
    have := R.ops
    rw [ho] at this
    cases hto : t.ops with
    | nil => rw [hto] at this; exact this.elim
    | cons y l => rw [hto] at this; exact ⟨y, l, rfl, this.1.2.2.1 hor⟩
  refine ⟨k, t, tk, t1, t4, R.flt, t3.sload, ⟨t6, t5, hfly, t2.a.trans hs.a_size, t2.g.trans hs.g_size, R.ss, R.vs, R.us, hops, R.ms, R.sg.1, R.sg.2, R.ps⟩, fun i j hi hj => ?_, fun w hw => n2.rest w fun i hi => ?_, t2.regs⟩
  · obtain ⟨n, a, rfl⟩ := spot.onto i hi
    exact n2.out n j a hj
  · have := spot.lt i hi
    show ¬ ((s.reg sh.out).toNat / 2 + 32 * sh.spot i ≤ w ∧ w < (s.reg sh.out).toNat / 2 + 32 * sh.spot i + 32)
    omega

end Vspa.Machine.Lines
