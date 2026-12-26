/-
A call of a routine outside Rattle (`Mir.Foreign`), at the level of `callC` (docs/BACKEND.md): the code before the `jsr` puts the pointer arguments (halved) in `a0`… and the integers in
`g0`… and leaves memory, `sp` and the callee-saved registers alone (`foreign_call_pre`); the code
after it stores `g0` at the destination, or nothing for a routine without a result
(`foreign_call_post`). `foreign_call_ok` joins them around any state after the routine that
keeps what the NXP ABI keeps: a kernel's effect (`sumLo2Eff`, `copyEff`) instantiates
it with its contract. The routines' read footprints (`Foreign.SemReads`) are at the end.
-/
import VspaModel.Backend.KernelSem
import VspaModel.Backend.KernelRun

namespace Vspa.Backend

open Vspa.Proofs

/-! ## The code -/

/-- The pointer arguments from `a k` on: each computed into `g0`, halved, moved to `a k`. -/
def ptrOpsFrom : List Expr → Nat → List Op
  | [], _ => []
  | e :: es, k => into e 0 ++ [.alui .sr (wr 0) (wr 0) 1#32, .toA ⟨k % 20, Nat.mod_lt _ (by decide)⟩ (wr 0)] ++
      ptrOpsFrom es (k + 1)

theorem ptrOps_range' (es : List Expr) (k : Nat) :
    (es.zip (List.range' k es.length)).flatMap (fun (e, j) =>
      into e 0 ++ [.alui .sr (wr 0) (wr 0) 1#32, .toA ⟨j % 20, Nat.mod_lt _ (by decide)⟩ (wr 0)]) =
      ptrOpsFrom es k := by
  induction es generalizing k with
  | nil => rfl
  | cons e es ih =>
    simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.flatMap_cons, ptrOpsFrom]
    rw [ih (k + 1)]

/-- The pointer arguments of a C call, in order. -/
def cPtrs (args : List (CArg × Expr)) : List Expr := (args.filter (·.1 == CArg.ptr)).map (·.2)

/-- The integer arguments of a C call, in order. -/
def cInts (args : List (CArg × Expr)) : List Expr := (args.filter (·.1 == CArg.int)).map (·.2)

/-- The code before the `jsr` of a call with at most six integer arguments. -/
def cPre (args : List (CArg × Expr)) : List Op := ptrOpsFrom (cPtrs args) 0 ++ passArgs (cInts args) 0

/-- The code after the `jsr` and its delay slots. -/
def cPost (home : Expr) (result : Bool) : List Op := if result then kpost home else []

theorem callC_split (name : String) (args : List (CArg × Expr)) (home : Expr) (result : Bool)
    (h6 : (cInts args).length ≤ 6) :
    callC name args home result = cPre args ++ [.jsrExt name, .nop, .nop] ++ cPost home result := by
  have hd : (cInts args).drop 6 = [] := List.drop_eq_nil_of_le h6
  have ht : (cInts args).take 6 = cInts args := List.take_of_length_le h6
  have hp := ptrOps_range' (cPtrs args) 0
  rw [← List.range_eq_range'] at hp
  unfold cInts at hd ht
  unfold cPtrs at hp
  cases result <;> simp [callC, cPre, cPost, cInts, cPtrs, kpost, hd, ht, passStack, pushSp, popSp] <;>
    simpa using hp

/-! ## Before the `jsr` -/

theorem EvalAll.length {sp : Word} {m : Nat → Half} {es : List Expr} {vs : List Word}
    (h : EvalAll sp m es vs) : vs.length = es.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem ptrOp_ok (e : Expr) (k : Nat) (hk : k < 20) (he : e.need ≤ 8) (s : St) (hq : s.Quiet)
    (hok : SpOk s.sp) (q : Word) (hv : e.eval s.sp s.mem = some q) :
    let t := runOps (into e 0 ++ [.alui .sr (wr 0) (wr 0) 1#32,
      .toA ⟨k % 20, Nat.mod_lt _ (by decide)⟩ (wr 0)]) s
    (∀ x : A, x.val = k → t.a x = q >>> 1) ∧ t.Quiet ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ Keeps s t ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ (∀ x : A, x.val ≠ k → x ≠ ta → t.a x = s.a x) := by
  obtain ⟨hv0, hq0⟩ := into_ok e 0 (by omega) s hq hok q hv
  obtain ⟨hfg, hfm, hfsp, hfa, hfk⟩ := into_frame e 0 (by omega) s hq
  generalize hs1 : runOps (into e 0) s = s1 at hv0 hq0 hfg hfm hfsp hfa hfk
  obtain ⟨hp, hf⟩ := hq0
  have hrun : runOps (into e 0 ++ [.alui .sr (wr 0) (wr 0) 1#32,
      .toA ⟨k % 20, Nat.mod_lt _ (by decide)⟩ (wr 0)]) s =
      { s1 with g := upd s1.g (wr 0) (s1.g (wr 0) >>> 1),
                a := upd s1.a ⟨k % 20, Nat.mod_lt _ (by decide)⟩ (s1.g (wr 0) >>> 1) } := by
    simp only [runOps_append, hs1]
    simp [runOps, step, exec, age, St.write, upd, hp, hf, Alu.eval, Alu.latency]
  simp only
  rw [hrun]
  refine ⟨fun x hx => ?_, ⟨hp, hf⟩, hfm, hfsp, ⟨hfk.rs, hfk.pc, hfk.jump, hfk.trap, hfk.lc⟩,
    fun j hj => ?_, fun x h0 hx => ?_⟩
  · have : x = ⟨k % 20, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by simp [hx, Nat.mod_eq_of_lt hk])
    simp [upd, this, hv0]
  · have hne : j ≠ wr 0 := by intro h; subst h; simp [wr] at hj
    simp only [upd, if_neg hne]
    exact hfg j (Or.inr (by omega))
  · have hne : x ≠ ⟨k % 20, Nat.mod_lt _ (by decide)⟩ := by
      intro h; apply h0; rw [h]; simp [Nat.mod_eq_of_lt hk]
    simp only [upd, if_neg hne]; exact hfa x hx

theorem ptrOpsFrom_ok (es : List Expr) (qs : List Word) (k : Nat) (s : St) (hq : s.Quiet)
    (hok : SpOk s.sp) (hv : EvalAll s.sp s.mem es qs) (hn : k + es.length ≤ 10)
    (he : ∀ e ∈ es, e.need ≤ 8) :
    let t := runOps (ptrOpsFrom es k) s
    (∀ i (h : i < qs.length) (x : A), x.val = k + i → t.a x = qs[i] >>> 1) ∧
      t.Quiet ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ Keeps s t ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧
      (∀ x : A, (x.val < k ∨ k + es.length ≤ x.val) → x ≠ ta → t.a x = s.a x) := by
  induction es generalizing k s qs with
  | nil =>
    cases hv
    exact ⟨fun i h => absurd h (by simp), hq, rfl, rfl, Keeps.refl _, fun _ _ => rfl,
      fun _ _ _ => rfl⟩
  | cons e es ih =>
    cases hv with
    | cons hv1 hvs =>
    rename_i q qs'
    have hn' : k + 1 + es.length ≤ 10 := by simp at hn; omega
    obtain ⟨ha1, hq1, hm1, hsp1, hk1, hg1, hx1⟩ :=
      ptrOp_ok e k (by omega) (he e (by simp)) s hq hok q hv1
    have hsplit : runOps (ptrOpsFrom (e :: es) k) s = runOps (ptrOpsFrom es (k + 1))
        (runOps (into e 0 ++ [.alui .sr (wr 0) (wr 0) 1#32,
          .toA ⟨k % 20, Nat.mod_lt _ (by decide)⟩ (wr 0)]) s) := by
      rw [show ptrOpsFrom (e :: es) k = (into e 0 ++ [.alui .sr (wr 0) (wr 0) 1#32,
          .toA ⟨k % 20, Nat.mod_lt _ (by decide)⟩ (wr 0)]) ++ ptrOpsFrom es (k + 1) from rfl,
        runOps_append]
    simp only at ha1 hq1 hm1 hsp1 hk1 hg1 hx1 ⊢
    rw [hsplit]
    generalize hs1 : runOps (into e 0 ++ [.alui .sr (wr 0) (wr 0) 1#32,
      .toA ⟨k % 20, Nat.mod_lt _ (by decide)⟩ (wr 0)]) s = s1 at ha1 hq1 hm1 hsp1 hk1 hg1 hx1
    obtain ⟨ha2, hq2, hm2, hsp2, hk2, hg2, hx2⟩ :=
      ih qs' (k + 1) s1 hq1 (by rw [hsp1]; exact hok) (by rw [hsp1, hm1]; exact hvs) hn'
        (fun e' h => he e' (by simp [h]))
    refine ⟨fun i h x hx => ?_, hq2, hm2.trans hm1, hsp2.trans hsp1, hk1.trans hk2,
      fun j hj => (hg2 j hj).trans (hg1 j hj), fun x hx hta => ?_⟩
    · cases i with
      | zero =>
        have hta : x ≠ ta := by
          intro h; subst h; simp [ta] at hx; omega
        rw [hx2 x (Or.inl (by omega)) hta]
        simpa using ha1 x (by omega)
      | succ i =>
        simpa using ha2 i (by simpa using h) x (by omega)
    · simp only [List.length_cons] at hx
      rw [hx2 x (by omega) hta, hx1 x (by omega) hta]

/-- **Before the `jsr`.** From a quiet state with `SpOk`, the pointer arguments (at most ten,
`a0`…) and the integers (at most six, `g0`…) evaluated: `a k` holds pointer `k` halved, `g i`
integer `i`; memory, `sp`, the return stack, `g8`–`g11` and `a10`–`a19` but `ta` are as before. -/
theorem foreign_call_pre (args : List (CArg × Expr)) (s : St) (hq : s.Quiet) (hok : SpOk s.sp)
    (qs vs : List Word) (hp : EvalAll s.sp s.mem (cPtrs args) qs)
    (hi : EvalAll s.sp s.mem (cInts args) vs) (hpn : (cPtrs args).length ≤ 10)
    (hpe : ∀ e ∈ cPtrs args, e.need ≤ 8)
    (hie : ∀ i (h : i < (cInts args).length), i + (cInts args)[i].need ≤ 8) :
    let u := runOps (cPre args) s
    (∀ i (h : i < qs.length) (x : A), x.val = i → u.a x = qs[i] >>> 1) ∧
      (∀ i (h : i < vs.length), u.g (wr i) = vs[i]) ∧
      u.Quiet ∧ u.mem = s.mem ∧ u.sp = s.sp ∧ Keeps s u ∧
      (∀ j : G, 8 ≤ j.val → u.g j = s.g j) ∧ (∀ x : A, 10 ≤ x.val → x ≠ ta → u.a x = s.a x) := by
  obtain ⟨ha1, hq1, hm1, hsp1, hk1, hg1, hx1⟩ :=
    ptrOpsFrom_ok _ qs 0 s hq hok hp (by omega) hpe
  simp only at ha1 hq1 hm1 hsp1 hk1 hg1 hx1 ⊢
  rw [cPre, runOps_append]
  generalize hs1 : runOps (ptrOpsFrom (cPtrs args) 0) s = s1 at ha1 hq1 hm1 hsp1 hk1 hg1 hx1
  obtain ⟨hv2, hq2, hm2, hsp2, hk2, hg2, hx2⟩ :=
    passArgs_ok _ vs 0 8 (by omega) s1 hq1 s.sp s.mem hi hsp1 hok hm1
      (fun i h => by have := hie i h; omega)
  refine ⟨fun i h x hx => ?_, fun i h => by simpa using hv2 i h, hq2, hm2.trans hm1,
    hsp2.trans hsp1, hk1.trans hk2, fun j hj => (hg2 j (Or.inr hj)).trans (hg1 j hj),
    fun x hx hta => ?_⟩
  · have hl := hp.length
    have hta : x ≠ ta := by intro h; subst h; simp [ta] at hx; omega
    rw [hx2 x hta]
    exact ha1 i h x (by omega)
  · rw [hx2 x hta, hx1 x (Or.inr (by omega)) hta]

/-! ## After the `jsr` -/

/-- **After the `jsr`.** From any quiet state with `SpOk` at which `home` names `d`: with a
result, `g0` is stored at `d`; without, nothing changes. `sp`, the return stack, `g8`–`g11` and
the address registers but `ta` are kept. -/
theorem foreign_call_post (home : Expr) (hh : home.need ≤ 7) (result : Bool) (v : St)
    (hq : v.Quiet) (hok : SpOk v.sp) (d : Word) (hd : home.eval v.sp v.mem = some d) :
    let w := runOps (cPost home result) v
    w.mem = (if result then storeEffect v.mem .bits32 d (v.g (wr 0)) else v.mem) ∧
      w.Quiet ∧ w.sp = v.sp ∧ Keeps v w ∧ (∀ j : G, 8 ≤ j.val → w.g j = v.g j) ∧
      (∀ x : A, x ≠ ta → w.a x = v.a x) := by
  cases result with
  | false =>
    simp only [cPost]
    exact ⟨rfl, hq, rfl, Keeps.refl _, fun _ _ => rfl, fun _ _ => rfl⟩
  | true =>
    obtain ⟨pm, pq, psp, pk, pg, pa⟩ := kpost_ok home hh v hq hok d hd
    simp only [cPost, if_true]
    exact ⟨pm, pq, psp, pk, pg, pa⟩

/-- **A call of a foreign routine**, for any state `v` after the routine that keeps what the NXP
ABI keeps (`sp`, the return stack, `g8`–`g11`, `a12`–`a19`), is quiet, and whose memory is the
routine's writes on the caller's memory: the memory after the call is those writes, and for a
routine with a result the store of `v`'s `g0` at the destination. The routine's effect, from the
registers `foreign_call_pre` sets, is the hypothesis a kernel discharges (`copyEff`,
`sumLo2Eff` with `copy_sem_ok`, `sumLo2_sem_ok`). -/
theorem foreign_call_ok (g : Mir.Foreign) (home : Expr) (hh : home.need ≤ 7) (s : St)
    (hok : SpOk s.sp) (d : Word) (hd : ∀ mm, home.eval s.sp mm = some d)
    (ws : List (Nat × Half)) (res : Word) (v : St)
    (hq : v.Quiet) (hsp : v.sp = s.sp) (hrs : v.rs = s.rs) (hm : v.mem = Mir.applyWrites s.mem ws)
    (hres : g.result = true → v.g (wr 0) = res)
    (hg : ∀ j : G, 8 ≤ j.val → v.g j = s.g j) (ha : ∀ x : A, 12 ≤ x.val → v.a x = s.a x) :
    let w := runOps (cPost home g.result) v
    w.mem = (if g.result then storeEffect (Mir.applyWrites s.mem ws) .bits32 d res
      else Mir.applyWrites s.mem ws) ∧
      w.Quiet ∧ w.sp = s.sp ∧ w.rs = s.rs ∧ (∀ j : G, 8 ≤ j.val → w.g j = s.g j) ∧
      (∀ x : A, 12 ≤ x.val → w.a x = s.a x) := by
  obtain ⟨pm, pq, psp, pk, pg, pa⟩ :=
    foreign_call_post home hh g.result v hq (by rw [hsp]; exact hok) d (by rw [hsp]; exact hd _)
  refine ⟨?_, pq, psp.trans hsp, pk.rs.trans hrs, fun j hj => (pg j hj).trans (hg j hj),
    fun x hx => ?_⟩
  · rw [pm, hm]
    cases hr : g.result
    · rfl
    · simp only [if_true]; rw [hres hr]
  · have hta : x ≠ ta := by intro h; subst h; revert hx; decide
    rw [pa x hta, ha x hx]

/-! ## Read footprints -/

theorem sumLo2_semReads : Mir.sumLo2.SemReads := by
  refine ⟨fun _ _ _ _ h => h, ?_⟩
  intro args m m' hpre h
  have e : ∀ mm, Mir.sumLo2.sem args mm = Mir.sumLo2.sem [args.headD 0#32] mm := fun _ => rfl
  rw [e m, e m']
  exact sumLo2_sem_reads (args.headD 0#32) hpre m m' (fun x hx => h x hx)

theorem copy_semReads : Mir.copy.SemReads := by
  refine ⟨fun _ _ _ _ h => h, ?_⟩
  intro args m m' hpre h
  have e : ∀ mm, Mir.copy.sem args mm =
      Mir.copy.sem [args.headD 0#32, args.getD 1 0#32, args.getD 2 0#32] mm := fun _ => rfl
  rw [e m, e m']
  exact copy_sem_reads _ _ _ hpre m m' (fun x hx => h x hx)

end Vspa.Backend
