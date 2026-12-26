/-
Jumps to the next line (docs/PACK.md). The driver ends a loop, a branch and a function's body with a `jmp`, and often nothing
stands between that jump and its target. `fall` writes a `nop` for it. Every op keeps its place, so no label moves; the packer
then drops the `nop`, and a block that only such a jump ended becomes one with the next.

`StepsIn.fall`: a run of the old ops between two states without a jump on its way is a run of the new ones.
-/
import VspaModel.Pack.BlockEnd
import VspaModel.Backend.KernelMachine

variable [Vspa.Backend.Outs]

namespace Vspa.Pack.Fall
open Vspa Vspa.Backend Vspa.Pack.ScalarSound Vspa.Pack.BlockEnd

/-- What stands for op `i`, with the ops `r` behind it. -/
def at_ (i : Nat) (o : Op) (r : List Op) : Op :=
  match o, r with
  | .jmp t, d1 :: d2 :: _ => if Nat.beq t (i + 3) && (straight d1 && straight d2) then .nop else o
  | _, _ => o

/-- The ops from index `i` on, a `nop` for each `jmp` to the op behind its slots. -/
def fall : Nat → List Op → List Op
  | _, [] => []
  | i, o :: r => at_ i o r :: fall (i + 1) r

omit [Vspa.Backend.Outs] in
theorem length_fall : ∀ (l : List Op) (i : Nat), (fall i l).length = l.length
  | [], _ => rfl
  | _ :: r, i => congrArg (· + 1) (length_fall r (i + 1))

omit [Vspa.Backend.Outs] in
theorem get_fall : ∀ (l : List Op) (i k : Nat), (fall i l)[k]? = l[k]?.map fun o => at_ (i + k) o (l.drop (k + 1))
  | [], _, _ => by simp [fall]
  | _ :: _, _, 0 => rfl
  | _ :: r, i, k + 1 => by
    show (fall (i + 1) r)[k]? = _
    rw [get_fall r (i + 1) k, show i + 1 + k = i + (k + 1) by omega]; rfl

omit [Vspa.Backend.Outs] in
/-- An op stays, or it was a `jmp` to the op behind its slots. -/
theorem at_cases (i : Nat) (o : Op) (r : List Op) : at_ i o r = o ∨
    (o = .jmp (i + 3) ∧ at_ i o r = .nop ∧ ∃ d1 d2 r', r = d1 :: d2 :: r' ∧ straight d1 = true ∧ straight d2 = true) := by
  unfold at_
  split
  · rename_i t d1 d2 r'
    split
    · rename_i h
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      exact .inr ⟨by rw [h.1], rfl, d1, d2, r', rfl, h.2.1, h.2.2⟩
    · exact .inl rfl
  · exact .inl rfl

omit [Vspa.Backend.Outs] in
/-- Any other op than a `jmp` stays. -/
theorem at_other {i : Nat} {o : Op} {r : List Op} (h : ∀ t, o ≠ .jmp t) : at_ i o r = o := by
  rcases at_cases i o r with h' | ⟨h', -⟩
  · exact h'
  · exact absurd h' (h _)

variable {l : List Op}

omit [Vspa.Backend.Outs] in
theorem get_same {k : Nat} {o : Op} (h : l[k]? = some o) (hn : ∀ t, o ≠ .jmp t) : (fall 0 l)[k]? = some o := by
  rw [get_fall, h]; exact congrArg some (at_other hn)

omit [Vspa.Backend.Outs] in
/-- What is no `jmp` and no `nop` in the new ops was there before. -/
theorem get_back {k : Nat} {o : Op} (h : (fall 0 l)[k]? = some o) (hn : o ≠ .nop) : l[k]? = some o := by
  rw [get_fall] at h
  cases ho : l[k]? with
  | none => rw [ho] at h; cases h
  | some o' =>
    rw [ho] at h
    have h : at_ (0 + k) o' (l.drop (k + 1)) = o := Option.some.inj h
    rcases at_cases (0 + k) o' (l.drop (k + 1)) with h' | ⟨-, h', -⟩
    · rw [← h, h']
    · exact absurd (h.symm.trans h') hn

omit [Vspa.Backend.Outs] in
theorem retOk_fall (x : Nat) : retOk (fall 0 l).toArray x = retOk l.toArray x := by
  unfold retOk
  simp only [List.size_toArray, length_fall, List.getElem?_toArray]
  congr 2
  rw [get_fall]
  cases ho : l[x - 4]? with
  | none => rfl
  | some o =>
    show (match some (at_ _ o _) with | some (.mvLabel _ t) => t == x | _ => false) = _
    rcases at_cases (0 + (x - 4)) o (l.drop (x - 4 + 1)) with h | ⟨h1, h2, -⟩
    · rw [h]; rfl
    · rw [h2, h1]

/-- The states of both runs: the same, or the old one is in the slots of a jump that the new one does not have. -/
def Rel (l : List Op) (s s' : Backend.St) : Prop :=
  s' = s ∨ ∃ k, s.jump = some (k + 1, s.pc + (k + 1)) ∧ s.trap = false ∧ s' = { s with jump := none } ∧
    ∀ i, i ≤ k → ∃ o, l[s.pc + i]? = some o ∧ straight o = true

omit [Vspa.Backend.Outs] in
theorem straight_jmp {o : Op} (h : straight o = true) (t : Nat) : o ≠ .jmp t := by rintro rfl; cases h

omit [Vspa.Backend.Outs] in
theorem straight_bad {o : Op} (h : straight o = true) (p : Array Op) (s : Backend.St) : badJump p s o = false := by
  cases o <;> first | rfl | cases h

/-- One op, as `run` takes it. -/
def one (s : Backend.St) (op : Op) : Backend.St :=
  let t := Backend.step { s with jump := none } op
  advance (match s.jump with | some j => { t with jump := some j } | none => t)

omit [Vspa.Backend.Outs] in
theorem run_one {p : Array Op} {s : Backend.St} {op : Op} (ht : s.trap = false) (ho : p[s.pc]? = some op)
    (hb : badJump p s op = false) (n : Nat) : Backend.run p (n + 1) s = Backend.run p n (one s op) := by
  rw [Backend.run, if_neg (by rw [ht]; exact Bool.false_ne_true), ho]
  simp only [hb, Bool.false_eq_true, if_false]
  rfl

omit [Vspa.Backend.Outs] in
theorem straight_step (s : Backend.St) {o : Op} (h : straight o = true) :
    (Backend.step { s with jump := none } o).jump = none ∧ (Backend.step { s with jump := none } o).pc = s.pc ∧
    (Backend.step { s with jump := none } o).trap = s.trap := by
  have h := (ctl_exec { s with jump := none } (age { s with jump := none }) o h).trans (ctl_age _)
  simp only [ctl, Prod.mk.injEq] at h
  exact ⟨h.2.1, h.1, h.2.2.2.1⟩

omit [Vspa.Backend.Outs] in
/-- **Both runs side by side.** -/
theorem run_rel : ∀ (n : Nat) (s s' : Backend.St), Rel l s s' →
    Rel l (Backend.run l.toArray n s) (Backend.run (fall 0 l).toArray n s')
  | 0, _, _, h => h
  | n + 1, s, s', h => by
    rcases h with rfl | ⟨k, hj, ht, rfl, hs⟩
    · by_cases ht : s'.trap = true
      · rw [Backend.run, if_pos ht, Backend.run, if_pos ht]; exact .inl rfl
      have ht : s'.trap = false := by simpa using ht
      cases ho : l[s'.pc]? with
      | none =>
        have ho' : (fall 0 l)[s'.pc]? = none := by rw [get_fall, ho]; rfl
        rw [Backend.run, Backend.run]
        simp only [ht, Bool.false_eq_true, if_false, List.getElem?_toArray, ho, ho']
        exact .inl rfl
      | some o =>
        have hg := get_fall l 0 s'.pc
        rw [ho, Nat.zero_add] at hg
        have hg : (fall 0 l)[s'.pc]? = some (at_ s'.pc o (l.drop (s'.pc + 1))) := hg
        rcases at_cases s'.pc o (l.drop (s'.pc + 1)) with h | ⟨h1, h2, d1, d2, r, h3, h4, h5⟩
        · rw [h] at hg
          have hb : badJump (fall 0 l).toArray s' o = badJump l.toArray s' o := by
            unfold badJump; split
            · rw [retOk_fall]
            · rfl
          by_cases hbb : badJump l.toArray s' o = true
          · rw [Backend.run, Backend.run]
            simp only [ht, Bool.false_eq_true, if_false, List.getElem?_toArray, ho, hg, hb, hbb, if_true]
            exact .inl (by unfold stopped; simp only [List.size_toArray, length_fall])
          · have hbb : badJump l.toArray s' o = false := by simpa using hbb
            rw [run_one ht (by simpa using ho) hbb, run_one ht (by simpa using hg) (hb.trans hbb)]
            exact run_rel n _ _ (.inl rfl)
        · subst h1
          rw [h2] at hg
          rw [run_one ht (by simpa using ho) rfl, run_one ht (by simpa using hg) rfl]
          refine run_rel n _ _ ?_
          unfold one
          cases hj : s'.jump with
          | some j => exact .inl rfl
          | none =>
            refine .inr ⟨1, rfl, ht, rfl, fun i hi => ?_⟩
            have e : ∀ m, l[s'.pc + 1 + m]? = (d1 :: d2 :: r)[m]? := fun m => by rw [← h3, List.getElem?_drop]
            show ∃ o, l[s'.pc + 1 + i]? = some o ∧ _
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
            · exact ⟨d1, e 0, h4⟩
            · exact ⟨d2, e 1, h5⟩
    · obtain ⟨o, ho, hst⟩ := hs 0 (Nat.zero_le _)
      have ho : l[s.pc]? = some o := ho
      have ho' := get_same ho (straight_jmp hst)
      rw [run_one ht (by simpa using ho) (straight_bad hst _ _),
        run_one (s := { s with jump := none }) ht (by simpa using ho') (straight_bad hst _ _)]
      refine run_rel n _ _ ?_
      obtain ⟨a1, a2, a3⟩ := straight_step s hst
      have hr : one { s with jump := none } o = { Backend.step { s with jump := none } o with pc := s.pc + 1, jump := none } := by
        unfold one advance; simp only [a1, a2]
      rw [hr]
      unfold one
      rw [hj]
      cases k with
      | zero => exact .inl rfl
      | succ k =>
        refine .inr ⟨k, ?_, a3.trans ht, ?_, fun i hi => ?_⟩
        · show some (k + 1, s.pc + (k + 1 + 1)) = some (k + 1, (Backend.step { s with jump := none } o).pc + 1 + (k + 1))
          rw [a2]; congr 2; omega
        · show _ = { Backend.step { s with jump := none } o with pc := (Backend.step { s with jump := none } o).pc + 1, jump := none }
          rw [a2]
        · obtain ⟨q, h1, h2⟩ := hs (i + 1) (by omega)
          refine ⟨q, ?_, h2⟩
          show l[(Backend.step { s with jump := none } o).pc + 1 + i]? = some q
          rw [a2, ← h1]; congr 1; omega

omit [Vspa.Backend.Outs] in
theorem Rel.mem {s s' : Backend.St} (h : Rel l s s') : s'.mem = s.mem := by
  rcases h with rfl | ⟨_, _, _, h, _⟩
  · rfl
  · rw [h]

theorem steps_rel {ks : List (String × (Backend.St → Backend.St))} {R : Nat → Prop} {Q : String → Nat → Prop} {s t : Backend.St} (h : StepsIn R Q l.toArray ks s t) :
    ∀ s', Rel l s s' → ∃ t', StepsIn R Q (fall 0 l).toArray ks s' t' ∧ Rel l t t' := by
  induction h with
  | refl s => exact fun s' h => ⟨s', .refl _, h⟩
  | @run s u t j h hm _ ih =>
    intro s' hr
    have e : Backend.run l.toArray j s = u := h 0
    obtain ⟨t', h1, h2⟩ := ih _ (e ▸ run_rel j s s' hr)
    exact ⟨t', .run j (fun f => run_add _ j f s') (fun i hi => by rw [hr.mem, (run_rel i s s' hr).mem]; exact hm i hi) h1, h2⟩
  | @hop s t name eff htr hop hk hm _ ih =>
    intro s' hr
    rcases hr with rfl | ⟨_, _, ht, _⟩
    · obtain ⟨t', h1, h2⟩ := ih _ (.inl rfl)
      exact ⟨t', .hop htr (by
        rw [List.getElem?_toArray] at hop ⊢; exact get_same hop (fun _ => Op.noConfusion)) hk hm h1, h2⟩
    · rw [ht] at htr; cases htr

/-- **The new ops run like the old ones**, between states with no jump on its way. -/
theorem _root_.Vspa.Backend.StepsIn.fall {R : Nat → Prop} {Q : String → Nat → Prop} {ks : List (String × (Backend.St → Backend.St))} {s t : Backend.St}
    (h : StepsIn R Q l.toArray ks s t) (ht : t.jump = none) : StepsIn R Q (fall 0 l).toArray ks s t := by
  obtain ⟨t', h1, h2⟩ := steps_rel h s (.inl rfl)
  rcases h2 with rfl | ⟨k, hj, -⟩
  · exact h1
  · rw [ht] at hj; cases hj

end Vspa.Pack.Fall
