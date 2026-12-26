/-
A whole Rattle → Rattle call with stack arguments (docs/BACKEND.md), composed from the
pieces: `passStack_ok` (arguments from the 7th above `sp`), `passArgs_ok` (the first six into
`g0`…), the `sp` move, `callOps_soft_run` and `ctlFun_soft_ok` (the callee, whose stack
parameters are where `stackParam_addr` says), the `sp` move back, and `kpost_ok` (the result into
its home).
-/
import VspaModel.Backend.ControlProofs
import VspaModel.Backend.Kernel

namespace Vspa.Backend

theorem pushSp_run (h : Nat) (s : St) (hq : s.Quiet) (hb : (s.sp + BitVec.ofNat 32 h).toNat < 2 ^ 19) :
    runOps (pushSp h) s = { s with sp := s.sp + BitVec.ofNat 32 h } := by
  unfold pushSp
  split
  · subst_vars; simp [runOps]
  · simp [runOps, step, exec, age_quiet _ hq, cutSp_of hb]

theorem popSp_run (h : Nat) (s : St) (hq : s.Quiet) (hb : (s.sp - BitVec.ofNat 32 h).toNat < 2 ^ 19) :
    runOps (popSp h) s = { s with sp := s.sp - BitVec.ofNat 32 h } := by
  unfold popSp
  split
  · subst_vars; simp [runOps]
  · simp [runOps, step, exec, age_quiet _ hq, cutSp_of hb]

theorem pushSp_straight (h : Nat) : ∀ op ∈ pushSp h, op.straight := by
  unfold pushSp; split <;> simp [Op.straight]

theorem popSp_straight (h : Nat) : ∀ op ∈ popSp h, op.straight := by
  unfold popSp; split <;> simp [Op.straight]

theorem passStack_straight (n : Nat) (es : List Expr) (hes : ∀ e ∈ es, e.need ≤ 12) (j : Nat) :
    ∀ op ∈ passStack n es j, op.straight := by
  induction es generalizing j with
  | nil => simp [passStack]
  | cons e es ih =>
    intro op hop
    simp only [passStack, List.mem_append, List.mem_singleton] at hop
    rcases hop with (h | h) | h
    · exact (into_in e 0 (by have := hes e List.mem_cons_self; omega) op h).1
    · subst h; rfl
    · exact ih (fun e he => hes e (List.mem_cons_of_mem _ he)) _ op h

theorem passArgs_straight (es : List Expr) (k : Nat)
    (hk : ∀ i (h : i < es.length), k + i + es[i].need ≤ 12) : ∀ op ∈ passArgs es k, op.straight := by
  induction es generalizing k with
  | nil => simp [passArgs]
  | cons e es ih =>
    intro op hop
    simp only [passArgs, List.mem_append] at hop
    rcases hop with h | h
    · exact (into_in e k (by have := hk 0 (by simp); simp at this; omega) op h).1
    · exact ih (k + 1) (fun i h => by
        have := hk (i + 1) (by simp; omega); simp at this; omega) op h

theorem EvalAll.length_eq {sp : Word} {m : Nat → Half} {es : List Expr} {vs : List Word}
    (h : EvalAll sp m es vs) : vs.length = es.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The callee's registers at entry, as far as its frame depends on them: the arguments `vs` in
`g0`…, the link in `g7`. -/
def argRegs (vs : List Word) (link : Word) : G → Word :=
  fun r => if r = linkReg then link else vs.getD r.val 0#32

/-- **A Rattle call with stack arguments, soft linkage.** `callCode .soft at F args home` is
placed at `at`, the callee `ctlFunction .soft fr F body result` at `F`. The arguments from the
7th are stored above `sp` (memory `ms`, `stackMem`), the first six are evaluated in `ms` (`vs`);
the callee's body runs on its frame over `ms` with the parameters `vs` and ends normally with
memory `m1` and result `v`. Then the run reaches the end of the call code with `v` stored at
`home` (32 bits) in `m1`, and `sp`, the return stack and the control state as before. -/
theorem callCode_soft_ok (prog : Array Op) (at_ F : Nat) (fr : Frame) (body : Ctl)
    (result : Expr) (args : List Expr) (home : Expr) (fuel : Nat)
    (hb : body.need ≤ 8) (hr : result.need ≤ 8) (hh : home.need ≤ 7)
    (hleaf : fr.leaf = true → body.need ≤ 7 ∧ result.need ≤ 7)
    (hstk : ∀ e ∈ args.drop 6, e.need ≤ 12)
    (hreg : ∀ i (h : i < (args.take 6).length), i + (args.take 6)[i].need ≤ 12)
    (hF : Placed prog F (ctlFunction .soft fr F body result))
    (hP : Placed prog at_ (callCode .soft at_ F args home))
    (s : St) (hpc : s.pc = at_) (hq : s.Quiet) (hok : SpOk s.sp)
    (hs1 : (s.sp + BitVec.ofNat 32 (2 * (args.drop 6).length)).toNat < 2 ^ 19)
    (hokF : SpOk (s.sp + BitVec.ofNat 32 (2 * (args.drop 6).length) + BitVec.ofNat 32 fr.size)) (hj : s.jump = none) (ht : s.trap = false)
    (ms : Nat → Half) (vs : List Word) (m1 : Nat → Half) (v d : Word)
    (hms : stackMem s.sp (args.drop 6).length (args.drop 6) 0 s.mem = some ms)
    (hvs : EvalAll s.sp ms (args.take 6) vs) (hpar : fr.params ≤ vs.length)
    (hc4 : at_ + (passStack (args.drop 6).length (args.drop 6) 0 ++ passArgs (args.take 6) 0 ++
      pushSp (2 * (args.drop 6).length)).length + 4 < 2 ^ 32) :
    let n := (args.drop 6).length
    let spF := s.sp + BitVec.ofNat 32 (2 * n) + BitVec.ofNat 32 fr.size
    let c := at_ + (passStack n (args.drop 6) 0 ++ passArgs (args.take 6) 0 ++ pushSp (2 * n)).length
    body.eval spF fuel (entryMem (savesLink .soft fr) ms spF
      (argRegs vs (BitVec.ofNat 32 (c + 4))) fr.params) = some (.done m1) →
    (fr.leaf = false → readWord m1 (spF.toNat - linkHalf) =
      readWord (entryMem true ms spF (argRegs vs (BitVec.ofNat 32 (c + 4))) fr.params)
        (spF.toNat - linkHalf)) →
    result.eval spF m1 = some v →
    home.eval s.sp m1 = some d →
    ∃ k t, (∀ f, run prog (k + f) s = run prog f t) ∧
      t.pc = at_ + (callCode .soft at_ F args home).length ∧
      t.mem = storeEffect m1 .bits32 d v ∧ t.sp = s.sp ∧ t.rs = s.rs ∧
      t.Quiet ∧ t.jump = none ∧ t.trap = false := by
  intro n spF c hbody hlink hres hhome
  let pass := passStack n (args.drop 6) 0 ++ passArgs (args.take 6) 0 ++ pushSp (2 * n)
  let post := popSp (2 * n) ++ into home 1 ++ selStore .bits32 (wr 1) (wr 0) (wr 2) (wr 3) (wr 4) ta
  have hcode : callCode .soft at_ F args home = pass ++ (callOps .soft c F ++ post) := by
    simp [callCode, pass, post, c, n, List.append_assoc]
  rw [hcode] at hP ⊢
  have hPpass : Placed prog at_ pass := hP.left
  have hPcall : Placed prog c (callOps .soft c F) := hP.right.left
  have hPpost : Placed prog (c + 4) post := by
    have := hP.right.right; simpa [callOps] using this
  -- the arguments
  obtain ⟨hm1, hq1, hsp1, _, hk1⟩ := passStack_ok n (args.drop 6) hstk 0 s ms hq hok hms
  generalize hS1 : runOps (passStack n (args.drop 6) 0) s = S1 at hm1 hq1 hsp1 hk1
  obtain ⟨hv2, hq2, hm2, hsp2, hk2, _, _⟩ :=
    passArgs_ok (args.take 6) vs 0 12 (by omega) S1 hq1 s.sp ms hvs hsp1 hok hm1
      (fun i h => by have := hreg i h; omega)
  generalize hS2 : runOps (passArgs (args.take 6) 0) S1 = S2 at hv2 hq2 hm2 hsp2 hk2
  have hS3 : runOps pass s = { S2 with sp := S2.sp + BitVec.ofNat 32 (2 * n) } := by
    have h : (S2.sp + BitVec.ofNat 32 (2 * n)).toNat < 2 ^ 19 := by rw [hsp2, hsp1]; exact hs1
    simp only [pass, runOps_append, hS1, hS2, pushSp_run _ S2 hq2 h]
  have hstr : ∀ op ∈ pass, op.straight := by
    intro op hop
    simp only [pass, List.mem_append] at hop
    rcases hop with (h | h) | h
    · exact passStack_straight n _ hstk 0 op h
    · exact passArgs_straight _ 0 (fun i h => by have := hreg i h; omega) op h
    · exact pushSp_straight _ op h
  have hrun1 := run_seg prog pass at_ hPpass hstr s hpc hj ht
  rw [hS3] at hrun1
  let S3 : St := { S2 with sp := S2.sp + BitVec.ofNat 32 (2 * n), pc := at_ + pass.length }
  have hk12 := hk1.trans hk2
  -- the call
  have hcall := callOps_soft_run prog c F hPcall S3 rfl hq2 (by simp [S3, hk12.jump, hj])
    (by simp [S3, hk12.trap, ht])
  let S4 : St := { S3 with g := upd S3.g linkReg (BitVec.ofNat 32 (c + 4)), pc := F }
  have hsp4 : S4.sp + BitVec.ofNat 32 fr.size = spF := by
    show S2.sp + _ + _ = _; rw [hsp2, hsp1]
  have hm4 : S4.mem = ms := by show S2.mem = ms; rw [hm2, hm1]
  have hcg : ∀ i, i < fr.params → S4.g (wr i) = argRegs vs (BitVec.ofNat 32 (c + 4)) (wr i) := by
    intro i hi
    have hi6 : i < 6 := by
      have := hvs.length_eq; have := List.length_take_le 6 args
      omega
    have hne : wr i ≠ linkReg := by
      intro e; have := congrArg Fin.val e; rw [wr_val _ (by omega)] at this
      have h7 : (linkReg : Nat) = 7 := rfl
      omega
    have hlt : i < vs.length := by omega
    show upd S2.g linkReg _ (wr i) = _
    simp only [upd, if_neg hne, argRegs]
    rw [show (wr i).val = i from wr_val _ (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt]
    have := hv2 i hlt; simpa using this
  have hl4 : S4.g linkReg = argRegs vs (BitVec.ofNat 32 (c + 4)) linkReg := by
    simp [S4, upd, argRegs]
  have hent : ∀ b, entryMem b S4.mem (S4.sp + BitVec.ofNat 32 fr.size) S4.g fr.params =
      entryMem b ms spF (argRegs vs (BitVec.ofNat 32 (c + 4))) fr.params := fun b => by
    rw [hm4, hsp4, entryMem_congr _ _ _ _ _ _ hcg hl4]
  obtain ⟨k5, T, hrun5, hpc5, hrs5, hsp5, hm5, hv5, _, _, hq5, hj5, ht5⟩ :=
    ctlFun_soft_ok prog F (c + 4) fr body result fuel hb hr hleaf hF S4 rfl hq2
      (by rw [hsp4]; exact hokF) (by show (S2.sp + _).toNat < _; rw [hsp2, hsp1]; exact hs1) (by simp [S4, S3, hk12.jump, hj]) (by simp [S4, S3, hk12.trap, ht])
      (by simp [S4, upd, linkReg]; omega) (retOk_call hPcall) m1 v
      (by rw [hent, hsp4]; exact hbody)
      (fun h => by rw [hent, hsp4]; exact hlink h)
      (by rw [hsp4]; exact hres)
  -- after the return
  have hpoststr : ∀ op ∈ post, op.straight := by
    intro op hop
    simp only [post, List.mem_append] at hop
    rcases hop with (h | h) | h
    · exact popSp_straight _ op h
    · exact (into_in home 1 (by omega) op h).1
    · exact (selStore_in _ _ _ _ _ _ _ op h).1
  have hrun6 := run_seg prog post (c + 4) hPpost hpoststr T hpc5 hj5 ht5
  have hT6 : runOps (popSp (2 * n)) T = { T with sp := T.sp - BitVec.ofNat 32 (2 * n) } :=
    popSp_run _ _ hq5 (by
      rw [hsp5]; show (S2.sp + _ - _).toNat < _; rw [hsp2, hsp1, BitVec.add_sub_cancel]; exact hok.2)
  let T6 : St := { T with sp := T.sp - BitVec.ofNat 32 (2 * n) }
  have hq6 : T6.Quiet := hq5
  have hsp6 : T6.sp = s.sp := by
    show T.sp - _ = _; rw [hsp5]; show S2.sp + _ - _ = _; rw [hsp2, hsp1]
    exact BitVec.add_sub_cancel _ _
  obtain ⟨pm, pq, psp, pk, _, _⟩ := kpost_ok home hh T6 hq6 (by rw [hsp6]; exact hok) d (by rw [hsp6, show T6.mem = m1 from hm5]; exact hhome)
  have hpost : runOps post T = runOps (kpost home) T6 := by
    simp only [post, kpost, runOps_append, hT6, List.append_assoc]
    rfl
  refine ⟨pass.length + (4 + (k5 + post.length)),
    { runOps post T with pc := c + 4 + post.length }, fun f => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.add_assoc, hrun1, Nat.add_assoc, hcall, Nat.add_assoc, hrun5, hrun6]
  · show c + 4 + post.length = at_ + (pass ++ (callOps .soft c F ++ post)).length
    simp [callOps, c, pass]; omega
  · show (runOps post T).mem = _; rw [hpost, pm, hv5.symm.trans ?_]
    · show storeEffect T6.mem .bits32 d (T6.g (wr 0)) = _; rw [show T6.mem = m1 from hm5]
    · rfl
  · show (runOps post T).sp = _; rw [hpost, psp, hsp6]
  · show (runOps post T).rs = _
    rw [hpost, pk.rs]; show T.rs = s.rs; rw [hrs5]; show S2.rs = s.rs; exact hk12.rs
  · show (runOps post T).Quiet; rw [hpost]; exact pq
  · show (runOps post T).jump = none; rw [hpost, pk.jump]; exact hj5
  · show (runOps post T).trap = false; rw [hpost, pk.trap]; exact ht5

end Vspa.Backend
