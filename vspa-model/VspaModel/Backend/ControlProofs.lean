/-
`Backend/Control.lean` against the scalar model: the code of a body with branches, blocks, loops
and exits does what `Ctl.eval` says (`ctl_ok`). Kernel-checked, no `sorry`.
-/
import VspaModel.Backend.CommandsProofs
import VspaModel.Backend.Control

namespace Vspa.Backend

/-- What a piece of code leaves alone, from `s` to `t`: `sp`, the registers from `need` up, the
address registers but `a10`, the return stack; and `t` is quiet with no jump or trap pending. -/
structure Kept (need : Nat) (s t : St) : Prop where
  sp : t.sp = s.sp
  g : ∀ j : G, need ≤ j.val → t.g j = s.g j
  a : ∀ x, x ≠ ta → t.a x = s.a x
  quiet : t.Quiet
  jump : t.jump = none
  trap : t.trap = false
  rs : t.rs = s.rs

theorem Kept.trans {n1 n2 : Nat} {s t u : St} (h1 : Kept n1 s t) (h2 : Kept n2 t u) :
    Kept (max n1 n2) s u :=
  ⟨h2.sp.trans h1.sp, fun j hj => (h2.g j (by omega)).trans (h1.g j (by omega)),
    fun x hx => (h2.a x hx).trans (h1.a x hx), h2.quiet, h2.jump, h2.trap, h2.rs.trans h1.rs⟩

theorem Kept.mono {n1 n2 : Nat} {s t : St} (h : Kept n1 s t) (hn : n1 ≤ n2) : Kept n2 s t :=
  ⟨h.sp, fun j hj => h.g j (by omega), h.a, h.quiet, h.jump, h.trap, h.rs⟩

theorem Kept.refl (s : St) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false) (n : Nat) :
    Kept n s s :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, hq, hj, ht, rfl⟩

theorem Kept.pc {n : Nat} {s t : St} (h : Kept n s t) (p : Nat) : Kept n s { t with pc := p } :=
  ⟨h.sp, h.g, h.a, h.quiet, h.jump, h.trap, h.rs⟩

/-- `jmp.<c>` and its two delay ops, from a quiet state: taken or not by the visible flags. -/
theorem run_jmpc (prog : Array Op) (s : St) (c : Nat) (cd : Cond) (tgt f : Nat) (hc : s.pc = c)
    (h0 : prog[c]? = some (.jmpc cd tgt)) (h1 : prog[c + 1]? = some .nop)
    (h2 : prog[c + 2]? = some .nop) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false) :
    run prog (f + 3) s =
      run prog f { s with pc := if cd.on s.flags.1 s.flags.2 then tgt else c + 3 } := by
  obtain ⟨hp, hf⟩ := hq
  obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap⟩ := s
  simp only at hc hp hf hj ht; subst hc hp hf hj ht
  cases hh : cd.on flags.1 flags.2 <;>
    simp [run, advance, step, exec, age, h0, h1, h2, hh]

/-- The code of `testCode t e` placed at `p`: with `t`'s value `v` it goes on at the `then`
code (`v ≠ 0`) or at `e` (`v = 0`), and keeps what its registers allow. -/
theorem test_run (prog : Array Op) (t : Expr) (e p : Nat) (ht8 : t.need ≤ 8)
    (hP : Placed prog p (testCode t e)) (s : St) (hpc : s.pc = p) (hq : s.Quiet)
    (hok : SpOk s.sp) (hj : s.jump = none) (htr : s.trap = false) (v : Word) (hv : t.eval s.sp s.mem = some v) :
    ∃ T, (∀ f, run prog ((testCode t e).length + f) s = run prog f T) ∧ T.mem = s.mem ∧
      T.pc = (if v ≠ 0#32 then p + (testCode t e).length else e) ∧ Kept (max t.need 2) s T := by
  let pre := into t 0 ++ [.mvi (wr 1) 0#32, .cmp (wr 0) (wr 1), .nop]
  have hsplit : testCode t e = pre ++ [.jmpc .eq e, .nop, .nop] := by simp [testCode, pre]
  have hin := into_in t 0 (by omega)
  have hstr : ∀ op ∈ pre, op.straight := by
    intro op hop
    simp only [pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with hop | rfl | rfl | rfl
    · exact (hin op hop).1
    all_goals rfl
  rw [hsplit] at hP
  have hPl := hP.left
  have hPr := hP.right
  obtain ⟨hvR, hqR⟩ := into_ok t 0 (by omega) s hq hok v hv
  have hfR := into_frame t 0 (by omega) s hq
  have hRX : ∀ R : St, R.Quiet → runOps [.mvi (wr 1) 0#32, .cmp (wr 0) (wr 1), .nop] R =
      { R with g := upd R.g (wr 1) 0#32, flags := (R.g (wr 0), 0#32) } := by
    intro R ⟨hp, hf⟩
    obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap⟩ := R
    simp only at hp hf; subst hp hf
    simp [runOps, step, exec, age, St.write, upd, wr]
  let R := runOps (into t 0) s
  have hqR2 : R.Quiet := hqR
  obtain ⟨hpR, hfR'⟩ := hqR
  let X := runOps pre s
  have hX : X = { R with g := upd R.g (wr 1) 0#32, flags := (R.g (wr 0), 0#32) } := by
    show runOps (into t 0 ++ _) s = _
    rw [runOps_append]
    exact hRX R hqR2
  have hw01 : wr 1 ≠ wr 0 := by decide
  have hXq : X.Quiet := by rw [hX]; exact ⟨hpR, hfR'⟩
  have hkX : Keeps s X := runOps_keeps _ _ hstr
  have hpre := run_seg prog pre p hPl hstr s hpc hj htr
  have hJ0 : prog[p + pre.length]? = some (.jmpc .eq e) := by simpa using hPr 0 (by simp)
  have hJ1 : prog[p + pre.length + 1]? = some .nop := by
    simpa [Nat.add_assoc] using hPr 1 (by simp)
  have hJ2 : prog[p + pre.length + 2]? = some .nop := by
    simpa [Nat.add_assoc] using hPr 2 (by simp)
  have hjc := fun f => run_jmpc prog { X with pc := p + pre.length } (p + pre.length) .eq e f rfl
    hJ0 hJ1 hJ2
    hXq (by show X.jump = none; rw [hkX.jump]; exact hj)
    (by show X.trap = false; rw [hkX.trap]; exact htr)
  have hflags : X.flags = (v, ((0#32 : Word) : FlagY)) := by rw [hX]; exact congrArg (·, (↑(0#32 : Word) : FlagY)) hvR
  refine ⟨{ X with pc := if v ≠ 0#32 then p + pre.length + 3 else e }, fun f => ?_, ?_, ?_, ?_⟩
  · rw [hsplit, List.length_append, show pre.length + [Op.jmpc .eq e, .nop, .nop].length + f =
      pre.length + (f + 3) by simp; omega, hpre, hjc f]
    show run prog f { X with pc := _ } = _
    rw [hflags]
    by_cases hv0 : v = 0#32 <;> simp [Cond.holds, hv0]
  · show X.mem = s.mem
    rw [hX]; exact hfR.2.1
  · simp [hsplit, Nat.add_assoc]
  · refine ⟨?_, fun j hj => ?_, fun x hx => ?_, hXq, ?_, ?_, ?_⟩
    · show X.sp = s.sp; rw [hX]; exact hfR.2.2.1
    · show X.g j = s.g j
      rw [hX]
      have hj1 : j ≠ wr 1 := by
        intro h; subst h; simp [wr] at hj; omega
      simp only [upd, hj1, if_false]
      exact hfR.1 j (Or.inr (by omega))
    · show X.a x = s.a x; rw [hX]; exact hfR.2.2.2.1 x hx
    · show X.jump = none; rw [hkX.jump]; exact hj
    · show X.trap = false; rw [hkX.trap]; exact htr
    · show X.rs = s.rs; exact hkX.rs

theorem Placed.three {prog : Array Op} {p : Nat} {a b c : Op} (h : Placed prog p [a, b, c]) :
    prog[p]? = some a ∧ prog[p + 1]? = some b ∧ prog[p + 2]? = some c :=
  ⟨by simpa using h 0 (by simp), by simpa using h 1 (by simp), by simpa using h 2 (by simp)⟩

theorem Placed.mid {prog : Array Op} {p : Nat} {a b c : List Op} (h : Placed prog p (a ++ b ++ c)) :
    Placed prog (p + a.length) b := h.left.right

/-- Where control is when a piece ends. -/
def Out.pc (end_ : Nat) (exits : List Nat) : Out → Nat
  | .done _ => end_
  | .exit d _ => exits.getD d 0

/-- An `exit` result stays within the enclosing constructs. -/
def Out.Scoped (n : Nat) : Out → Prop
  | .done _ => True
  | .exit d _ => d < n

/-- **Control flow.** The code of `c` placed at `at_` with exit targets `exits`, run from a quiet
state at `at_` whose memory gives `c` the result `out` (`Ctl.eval`, any fuel), reaches the state
`t` where `c` ends: at `at_ + c.len` when it is done, at `exits[d]` when it leaves `d + 1`
enclosing constructs, with memory `out.mem`, after some number `k` of ops; it keeps `sp`, the
registers from `c.need` up, the address registers but `a10` and the return stack, and `t` is
quiet. -/
theorem ctl_ok (prog : Array Op) (sp : Word) (hok : SpOk sp) :
    ∀ (n : Nat) (c : Ctl) (at_ : Nat) (exits : List Nat) (s : St) (out : Out),
      c.need ≤ 8 → Placed prog at_ (ctlCode at_ exits c) → s.pc = at_ → s.sp = sp → s.Quiet →
      s.jump = none → s.trap = false → c.eval sp n s.mem = some out → out.Scoped exits.length →
      ∃ k t, (∀ f, run prog (k + f) s = run prog f t) ∧ t.mem = out.mem ∧
        t.pc = out.pc (at_ + c.len) exits ∧ Kept c.need s t := by
  intro n
  induction n with
  | zero => intro c _ _ _ _ _ _ _ _ _ _ _ h; simp [Ctl.eval] at h
  | succ n ih =>
  intro c at_ exits s out hn hP hpc hsp hq hj ht hev hsc
  cases c with
  | cmd c =>
    simp only [Ctl.eval, Option.map_eq_some_iff] at hev
    obtain ⟨m', hm', rfl⟩ := hev
    have hin := cmd_in c (by simp [Ctl.need] at hn; omega)
    have hstr : ∀ op ∈ cmdCode c, op.straight := fun op hop => (hin op hop).1
    obtain ⟨hmem, hqt⟩ := cmd_ok c (by simp [Ctl.need] at hn; omega) s hq (by rw [hsp]; exact hok) m'
      (by rw [hsp]; exact hm')
    have hfr := cmd_frame c (by simp [Ctl.need] at hn; omega) s hq
    refine ⟨(cmdCode c).length, { runOps (cmdCode c) s with pc := at_ + (cmdCode c).length },
      fun f => run_seg prog (cmdCode c) at_ hP hstr s hpc hj ht f, hmem, rfl, ?_⟩
    exact ⟨hfr.2.1, hfr.1, hfr.2.2.1, hqt, hfr.2.2.2.jump.trans hj, hfr.2.2.2.trap.trans ht,
      hfr.2.2.2.rs⟩
  | seq a b =>
    simp only [Ctl.need] at hn
    have hPa : Placed prog at_ (ctlCode at_ exits a) := hP.left
    have hPb : Placed prog (at_ + a.len) (ctlCode (at_ + a.len) exits b) := by
      have := hP.right; rwa [ctlCode_length] at this
    simp only [Ctl.eval] at hev
    cases ha : a.eval sp n s.mem with
    | none => rw [ha] at hev; simp at hev
    | some oa =>
      rw [ha] at hev
      cases oa with
      | exit d m' =>
        simp at hev; subst hev
        obtain ⟨k, t, hrun, hm, hpc', hk⟩ := ih a at_ exits s _ (by omega) hPa hpc hsp hq hj ht ha hsc
        exact ⟨k, t, hrun, hm, hpc', hk.mono (by simp only [Ctl.need]; omega)⟩
      | done m' =>
        simp only at hev
        obtain ⟨k1, t1, hrun1, hm1, hpc1, hk1⟩ :=
          ih a at_ exits s _ (by omega) hPa hpc hsp hq hj ht ha trivial
        obtain ⟨k2, t2, hrun2, hm2, hpc2, hk2⟩ :=
          ih b (at_ + a.len) exits t1 out (by omega) hPb hpc1 (hk1.sp.trans hsp) hk1.quiet hk1.jump
            hk1.trap (by rw [hm1]; exact hev) hsc
        refine ⟨k1 + k2, t2, fun f => by rw [Nat.add_assoc, hrun1, hrun2], hm2, ?_,
          (hk1.trans hk2)⟩
        rw [hpc2]; cases out <;> simp [Out.pc, Ctl.len, Nat.add_assoc]
  | branch tst a b =>
    simp only [Ctl.need] at hn
    let thenAt := at_ + (into tst 0).length + 6
    let elseAt := thenAt + a.len + 3
    have hcode : ctlCode at_ exits (.branch tst a b) = testCode tst elseAt ++ ctlCode thenAt exits a ++
        [.jmp (elseAt + b.len), .nop, .nop] ++ ctlCode elseAt exits b := rfl
    rw [hcode] at hP
    have hPt : Placed prog at_ (testCode tst elseAt) := hP.left.left.left
    have hPa : Placed prog thenAt (ctlCode thenAt exits a) := by
      have := hP.left.left.right; rwa [testCode_length] at this
    have hPj : Placed prog (elseAt - 3) [.jmp (elseAt + b.len), .nop, .nop] := by
      have := hP.left.right
      rw [List.length_append, testCode_length, ctlCode_length] at this
      rwa [show at_ + ((into tst 0).length + 6 + a.len) = elseAt - 3 by simp [elseAt, thenAt]; omega]
        at this
    have hPb : Placed prog elseAt (ctlCode elseAt exits b) := by
      have := hP.right
      simp only [List.length_append, testCode_length, ctlCode_length, List.length_cons,
        List.length_nil] at this
      rwa [show at_ + ((into tst 0).length + 6 + a.len + (0 + 1 + 1 + 1)) = elseAt by
        simp [elseAt, thenAt]; omega] at this
    simp only [Ctl.eval] at hev
    cases hv : tst.eval sp s.mem with
    | none => rw [hv] at hev; simp at hev
    | some v =>
      rw [hv] at hev
      dsimp only at hev
      obtain ⟨T, hrunT, hmT, hpcT, hkT⟩ := test_run prog tst elseAt at_ (by omega) hPt s hpc hq
        (by rw [hsp]; exact hok) hj ht
        v (by rw [hsp]; exact hv)
      by_cases hv0 : v ≠ 0#32
      · rw [if_pos hv0] at hev hpcT
        rw [testCode_length] at hpcT hrunT
        obtain ⟨k1, t1, hrun1, hm1, hpc1, hk1⟩ := ih a thenAt exits T out (by omega) hPa hpcT
          (hkT.sp.trans hsp) hkT.quiet hkT.jump hkT.trap (by rw [hmT]; exact hev) hsc
        cases out with
        | exit d m' =>
          exact ⟨_ + k1, t1, fun f => by rw [Nat.add_assoc, hrunT, hrun1], hm1, hpc1,
            (hkT.trans hk1).mono (by simp only [Ctl.need]; omega)⟩
        | done m' =>
          have hj3 := hPj.three
          have hjmp := fun f => run_jmp prog t1 (elseAt - 3) (elseAt + b.len) f
            (by rw [hpc1]; simp only [Out.pc, elseAt, thenAt]; omega)
            hj3.1 (by rw [show elseAt - 3 + 1 = elseAt - 3 + 1 from rfl]; exact hj3.2.1)
            hj3.2.2 hk1.quiet hk1.jump hk1.trap
          refine ⟨_ + (k1 + 3), { t1 with pc := elseAt + b.len }, fun f => by
            rw [Nat.add_assoc, hrunT, Nat.add_assoc, hrun1, Nat.add_comm, hjmp], hm1, ?_,
            ((hkT.trans hk1).pc _).mono (by simp only [Ctl.need]; omega)⟩
          simp [Out.pc, Ctl.len, elseAt, thenAt]; omega
      · rw [if_neg hv0] at hev hpcT
        obtain ⟨k1, t1, hrun1, hm1, hpc1, hk1⟩ := ih b elseAt exits T out (by omega) hPb hpcT
          (hkT.sp.trans hsp) hkT.quiet hkT.jump hkT.trap (by rw [hmT]; exact hev) hsc
        refine ⟨_ + k1, t1, fun f => by rw [Nat.add_assoc, hrunT, hrun1], hm1, ?_,
          (hkT.trans hk1).mono (by simp only [Ctl.need]; omega)⟩
        rw [hpc1]; cases out <;> simp [Out.pc, Ctl.len, elseAt, thenAt]; omega
  | block b =>
    simp only [Ctl.need] at hn
    simp only [Ctl.eval] at hev
    cases hb : b.eval sp n s.mem with
    | none => rw [hb] at hev; simp at hev
    | some ob =>
      rw [hb] at hev
      have hscb : ob.Scoped ((at_ + b.len) :: exits).length := by
        cases ob with
        | done _ => trivial
        | exit d _ =>
          cases d with
          | zero => simp [Out.Scoped]
          | succ d => simp at hev; subst hev; simpa [Out.Scoped] using hsc
      obtain ⟨k, t, hrun, hm, hpc', hk⟩ := ih b at_ _ s ob (by omega) hP hpc hsp hq hj ht hb hscb
      refine ⟨k, t, hrun, ?_, ?_, hk⟩
      · cases ob with
        | done _ => simp at hev; subst hev; exact hm
        | exit d _ => cases d <;> simp at hev <;> subst hev <;> exact hm
      · rw [hpc']
        cases ob with
        | done _ => simp at hev; subst hev; simp [Out.pc, Ctl.len]
        | exit d _ => cases d <;> simp at hev <;> subst hev <;> simp [Out.pc, Ctl.len]
  | loop b =>
    simp only [Ctl.need] at hn
    have hPb : Placed prog at_ (ctlCode at_ ((at_ + b.len + 3) :: exits) b) := hP.left
    have hPj : Placed prog (at_ + b.len) [.jmp at_, .nop, .nop] := by
      have := hP.right; rwa [ctlCode_length] at this
    simp only [Ctl.eval] at hev
    cases hb : b.eval sp n s.mem with
    | none => rw [hb] at hev; simp at hev
    | some ob =>
      rw [hb] at hev
      have hscb : ob.Scoped ((at_ + b.len + 3) :: exits).length := by
        cases ob with
        | done _ => trivial
        | exit d _ =>
          cases d with
          | zero => simp [Out.Scoped]
          | succ d => simp at hev; subst hev; simpa [Out.Scoped] using hsc
      obtain ⟨k, t, hrun, hm, hpc', hk⟩ := ih b at_ _ s ob (by omega) hPb hpc hsp hq hj ht hb hscb
      cases ob with
      | exit d m' =>
        refine ⟨k, t, hrun, ?_, ?_, hk⟩
        · cases d <;> simp at hev <;> subst hev <;> exact hm
        · rw [hpc']; cases d <;> simp at hev <;> subst hev <;> simp [Out.pc, Ctl.len]; omega
      | done m' =>
        simp only at hev
        have hj3 := hPj.three
        have hjmp := fun f => run_jmp prog t (at_ + b.len) at_ f (by rw [hpc']; rfl)
          hj3.1 hj3.2.1 hj3.2.2 hk.quiet hk.jump hk.trap
        obtain ⟨k2, t2, hrun2, hm2, hpc2, hk2⟩ := ih (.loop b) at_ exits { t with pc := at_ } out
          (by simp [Ctl.need]; omega) hP rfl (hk.sp.trans hsp) hk.quiet hk.jump hk.trap
          (by show (Ctl.loop b).eval sp n t.mem = _; rw [hm]; exact hev) hsc
        refine ⟨k + (3 + k2), t2, fun f => by
          rw [Nat.add_assoc, hrun, Nat.add_assoc, Nat.add_comm 3, hjmp, hrun2], hm2, hpc2, ?_⟩
        exact (((hk.pc at_).trans hk2).mono (by simp [Ctl.need]))
  | exit d =>
    simp only [Ctl.eval, Option.some.injEq] at hev; subst hev
    have hj3 := (show Placed prog at_ [.jmp (exits.getD d 0), .nop, .nop] from hP).three
    refine ⟨3, { s with pc := exits.getD d 0 }, fun f => by
      rw [Nat.add_comm]; exact run_jmp prog s at_ _ f hpc hj3.1 hj3.2.1 hj3.2.2 hq hj ht,
      rfl, rfl, (Kept.refl s hq hj ht _).pc _⟩

end Vspa.Backend

namespace Vspa.Backend

/-- The exit of a function from a quiet state `B` (frame top `B.sp`): the result in `g0`, the
frame given back, and with the soft linkage the link in `g7` (reloaded, or kept by a leaf). -/
theorem exit_ok (l : Link) (fr : Frame) (result : Expr) (hr : result.need ≤ 8)
    (hleaf : l = .soft → fr.leaf = true → result.need ≤ 7)
    (B : St) (hq : B.Quiet) (hok : SpOk B.sp) (hex : (B.sp - BitVec.ofNat 32 fr.size).toNat < 2 ^ 19) (v : Word) (hres : result.eval B.sp B.mem = some v) :
    let E := runOps (exitOps l fr result) B
    E.g (wr 0) = v ∧ (∀ j : G, 8 ≤ j.val → E.g j = B.g j) ∧ (∀ x, x ≠ ta → E.a x = B.a x) ∧
      E.mem = B.mem ∧ E.sp = B.sp - BitVec.ofNat 32 fr.size ∧ E.Quiet ∧ Keeps B E ∧
      (l = .soft → E.g linkReg = if fr.leaf then B.g linkReg
        else readWord B.mem (B.sp.toNat - linkHalf)) := by
  intro E
  obtain ⟨hvR, hqR⟩ := into_ok result 0 (by omega) B hq hok v hres
  have hfR := into_frame result 0 (by omega) B hq
  have hin := into_in result 0 (by omega)
  have htail : ∀ op ∈ exitTail l fr, op.straight := by
    cases l <;> by_cases h : fr.leaf = true <;> simp [exitTail, h, Op.straight, linkReg]
  have hstr : ∀ op ∈ exitOps l fr result, op.straight := by
    intro op hop; simp only [exitOps, List.mem_append] at hop
    rcases hop with hop | hop
    · exact (hin op hop).1
    · exact htail op hop
  have hkeep : Keeps B E := runOps_keeps _ _ hstr
  let R := runOps (into result 0) B
  have hE : E = runOps (exitTail l fr) R := by
    show runOps (into result 0 ++ _) B = _; rw [runOps_append]
  have hRg' : ∀ j : G, result.need ≤ j.val → R.g j = B.g j :=
    fun j hj => hfR.1 j (Or.inr (by omega))
  have hRa : ∀ x, x ≠ ta → R.a x = B.a x := hfR.2.2.2.1
  have hRm : R.mem = B.mem := hfR.2.1
  have hRsp : R.sp = B.sp := hfR.2.2.1
  have hvR' : R.g (wr 0) = v := hvR
  have hqR' : R.Quiet := hqR
  have hct : cutSp (R.sp - BitVec.ofNat 32 fr.size) = R.sp - BitVec.ofNat 32 fr.size := cutSp_of (by rw [hRsp]; omega)
  clear_value R
  have hRq := hqR'
  obtain ⟨hp, hf⟩ := hqR'
  cases l with
  | hw =>
    have hE' : E = { R with sp := R.sp - BitVec.ofNat 32 fr.size } := by
      rw [hE]; simp [exitTail, runOps, step, exec, age_quiet R hRq, hct]
    rw [hE']
    exact ⟨hvR', fun j hj => hRg' j (by omega), hRa, hRm, by rw [hRsp], ⟨hp, hf⟩, hE' ▸ hkeep,
      fun h => by cases h⟩
  | soft =>
    cases hlf : fr.leaf with
    | true =>
      have hE' : E = { R with sp := R.sp - BitVec.ofNat 32 fr.size } := by
        rw [hE]; simp [exitTail, hlf, runOps, step, exec, age_quiet R hRq, hct]
      rw [hE']
      have h7 := hleaf rfl hlf
      exact ⟨hvR', fun j hj => hRg' j (by omega), hRa, hRm, by rw [hRsp], ⟨hp, hf⟩, hE' ▸ hkeep,
        fun _ => by rw [if_pos rfl]; exact hRg' linkReg (Nat.le_trans h7 (Nat.le_refl 7))⟩
    | false =>
      let lv := readWord R.mem (R.sp.toNat - linkHalf)
      have hE' : E = { R with g := upd R.g linkReg lv, sp := R.sp - BitVec.ofNat 32 fr.size } := by
        rw [hE]
        simp [lv, exitTail, hlf, runOps, step, exec, age, St.write, hp, hf, hct]
      rw [hE']
      refine ⟨?_, fun j hj => ?_, hRa, hRm, by rw [hRsp], ⟨hp, hf⟩, hE' ▸ hkeep, fun _ => ?_⟩
      · simp only [upd, show wr 0 ≠ linkReg by simp [wr, linkReg], if_false]; exact hvR'
      · have : j ≠ linkReg := by intro e; rw [e] at hj; exact absurd hj (by decide)
        simp only [upd, this, if_false]; exact hRg' j (by omega)
      · simp [upd, lv, hRm, hRsp]

end Vspa.Backend

namespace Vspa.Backend

theorem prologue_straight (l : Link) (fr : Frame) : ∀ op ∈ prologue l fr, op.straight := by
  have hsp : ∀ n, ∀ op ∈ storeParams n, op.straight := by
    intro n; induction n with
    | zero => simp [storeParams]
    | succ n ih =>
      intro op hop; simp only [storeParams, List.mem_append, List.mem_singleton] at hop
      rcases hop with hop | rfl
      · exact ih op hop
      · rfl
  intro op hop
  simp only [prologue, List.cons_append, List.mem_cons, List.mem_append] at hop
  rcases hop with rfl | hop | hop
  · rfl
  · exact hsp _ op hop
  · cases h : savesLink l fr <;> simp [storeLink, h] at hop; subst hop; rfl

theorem exitOps_straight (l : Link) (fr : Frame) (result : Expr) (hr : result.need ≤ 12) :
    ∀ op ∈ exitOps l fr result, op.straight := by
  have hin := into_in result 0 (by omega)
  intro op hop; simp only [exitOps, List.mem_append] at hop
  rcases hop with hop | hop
  · exact (hin op hop).1
  · cases l <;> by_cases h : fr.leaf = true <;> simp [exitTail, h] at hop <;>
      (try rcases hop with rfl | rfl | rfl | rfl | rfl) <;> (try subst hop) <;> rfl

/-- **A function with control flow, soft linkage, from its entry** (docs/BACKEND.md). The
function `ctlFunction .soft fr F body result` is placed at `F`; the state is at `F` with the
return address `ret` in `g7`. If the body ends normally (`Ctl.eval`, any fuel, gives `done m1`),
the run reaches `ret` with the result in `g0`, memory `m1`, and `sp`, the return stack,
`g8`–`g11` and every address register but `a10` as at entry. -/
theorem ctlFun_soft_ok (prog : Array Op) (F ret : Nat) (fr : Frame) (body : Ctl) (result : Expr)
    (fuel : Nat) (hb : body.need ≤ 8) (hr : result.need ≤ 8)
    (hleaf : fr.leaf = true → body.need ≤ 7 ∧ result.need ≤ 7)
    (hF : Placed prog F (ctlFunction .soft fr F body result))
    (s0 : St) (hpc : s0.pc = F) (hq : s0.Quiet) (hok : SpOk (s0.sp + BitVec.ofNat 32 fr.size)) (hs0 : s0.sp.toNat < 2 ^ 19)
    (hj : s0.jump = none) (ht : s0.trap = false)
    (hret : (s0.g linkReg).toNat = ret) (hra : retOk prog ret = true)
    (m1 : Nat → Half) (v : Word)
    (hbody : body.eval (s0.sp + BitVec.ofNat 32 fr.size) fuel
      (entryMem (savesLink .soft fr) s0.mem (s0.sp + BitVec.ofNat 32 fr.size) s0.g fr.params) =
        some (.done m1))
    (hlink : fr.leaf = false → readWord m1 ((s0.sp + BitVec.ofNat 32 fr.size).toNat - linkHalf) =
      readWord (entryMem true s0.mem (s0.sp + BitVec.ofNat 32 fr.size) s0.g fr.params)
        ((s0.sp + BitVec.ofNat 32 fr.size).toNat - linkHalf))
    (hres : result.eval (s0.sp + BitVec.ofNat 32 fr.size) m1 = some v) :
    ∃ k t, (∀ f, run prog (k + f) s0 = run prog f t) ∧
      t.pc = ret ∧ t.rs = s0.rs ∧ t.sp = s0.sp ∧ t.mem = m1 ∧ t.g (wr 0) = v ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s0.g j) ∧ (∀ x, x ≠ ta → t.a x = s0.a x) ∧
      t.Quiet ∧ t.jump = none ∧ t.trap = false := by
  let sp' := s0.sp + BitVec.ofNat 32 fr.size
  let pro := prologue .soft fr
  let bodyAt := F + pro.length
  let exAt := bodyAt + body.len
  let ex := exitOps .soft fr result
  -- placement
  have hF' : Placed prog F ((pro ++ ctlCode bodyAt [] body) ++ (ex ++ returnOps .soft)) := hF
  have hPp : Placed prog F pro := hF'.left.left
  have hPb : Placed prog bodyAt (ctlCode bodyAt [] body) := hF'.left.right
  have hPe : Placed prog exAt ex := by
    have := hF'.right.left
    rwa [List.length_append, ctlCode_length, ← Nat.add_assoc] at this
  have hPr : Placed prog (exAt + ex.length) (returnOps .soft) := by
    have := hF'.right.right
    rwa [List.length_append, ctlCode_length, ← Nat.add_assoc] at this
  -- prologue
  have hpro := run_seg prog pro F hPp (prologue_straight .soft fr) s0 hpc hj ht
  have hPeq := prologue_run .soft fr s0 hq sp' rfl hok.2
  let P : St := { runOps pro s0 with pc := F + pro.length }
  have hPsp : P.sp = sp' := by show (runOps pro s0).sp = sp'; rw [hPeq]
  have hPmem : P.mem = entryMem (savesLink .soft fr) s0.mem sp' s0.g fr.params := by
    show (runOps pro s0).mem = _; rw [hPeq]
  have hPg : P.g = s0.g := by show (runOps pro s0).g = _; rw [hPeq]
  have hPa : P.a = s0.a := by show (runOps pro s0).a = _; rw [hPeq]
  have hPrs : P.rs = s0.rs := by show (runOps pro s0).rs = _; rw [hPeq]
  have hqP : P.Quiet := by show (runOps pro s0).Quiet; rw [hPeq]; exact hq
  have hjP : P.jump = none := by show (runOps pro s0).jump = none; rw [hPeq]; exact hj
  have htP : P.trap = false := by show (runOps pro s0).trap = false; rw [hPeq]; exact ht
  -- the body
  obtain ⟨k1, T, hrun1, hmT, hpcT, hkT⟩ := ctl_ok prog sp' hok fuel body bodyAt [] P (.done m1) hb hPb
    rfl hPsp hqP hjP htP (by rw [hPmem]; exact hbody) trivial
  have hTsp : T.sp = sp' := hkT.sp.trans hPsp
  -- the exit
  have hexr := run_seg prog ex exAt hPe (exitOps_straight .soft fr result (by omega)) T hpcT
    hkT.jump hkT.trap
  obtain ⟨hv0, hg8, haE, hmE, hspE, hqE, hkE, hlE⟩ :=
    exit_ok .soft fr result hr (fun _ h => (hleaf h).2) T hkT.quiet (by rw [hTsp]; exact hok)
      (by rw [hTsp]; show (s0.sp + _ - _).toNat < _; rw [BitVec.add_sub_cancel]; exact hs0) v
      (by rw [hTsp, hmT]; exact hres)
  let E := runOps ex T
  have hE7 : (E.g linkReg).toNat = ret := by
    rw [hlE rfl]
    cases hlf : fr.leaf
    · rw [if_neg (by simp), hmT, hTsp]
      show (readWord m1 ((s0.sp + BitVec.ofNat 32 fr.size).toNat - linkHalf)).toNat = ret
      rw [hlink hlf]
      simp only [entryMem, if_true]
      rw [readWord_writeWord]; exact hret
    · rw [if_pos rfl, hkT.g linkReg (Nat.le_trans (hleaf hlf).1 (Nat.le_refl 7)), hPg]
      exact hret
  have hR0 : prog[exAt + ex.length]? = some (.jmpR linkReg) := by
    simpa [returnOps] using hPr 0 (by simp [returnOps])
  have hR1 : prog[exAt + ex.length + 1]? = some .nop := by
    simpa [returnOps, Nat.add_assoc] using hPr 1 (by simp [returnOps])
  have hR2 : prog[exAt + ex.length + 2]? = some .nop := by
    simpa [returnOps, Nat.add_assoc] using hPr 2 (by simp [returnOps])
  have hretR := fun f => run_jmpR prog { E with pc := exAt + ex.length } (exAt + ex.length) f
    linkReg rfl hR0 hR1 hR2 hqE (by show E.jump = none; rw [hkE.jump]; exact hkT.jump)
    (by show E.trap = false; rw [hkE.trap]; exact hkT.trap)
    (by show retOk prog (E.g linkReg).toNat = true; rw [hE7]; exact hra)
  refine ⟨pro.length + (k1 + (ex.length + 3)), { E with pc := ret }, fun f => ?_,
    rfl, ?_, ?_, ?_, hv0, fun j hj => ?_, fun x hx => ?_, hqE, ?_, ?_⟩
  · rw [Nat.add_assoc, hpro, show F + pro.length = bodyAt from rfl, Nat.add_assoc]
    show run prog (k1 + (ex.length + 3 + f)) P = _
    rw [hrun1, Nat.add_assoc, hexr, Nat.add_comm 3 f, hretR]
    show run prog f { E with pc := (E.g linkReg).toNat } = _
    rw [hE7]
  · show E.rs = s0.rs; rw [hkE.rs, hkT.rs, hPrs]
  · show E.sp = s0.sp; rw [hspE, hTsp]; exact BitVec.add_sub_cancel _ _
  · show E.mem = m1; rw [hmE, hmT]; rfl
  · show E.g j = s0.g j
    rw [hg8 j hj, hkT.g j (by omega), hPg]
  · show E.a x = s0.a x; rw [haE x hx, hkT.a x hx, hPa]
  · show E.jump = none; rw [hkE.jump]; exact hkT.jump
  · show E.trap = false; rw [hkE.trap]; exact hkT.trap

/-- The soft call's first four ops: the link into `g7`, the jump to `F`. -/
theorem callOps_soft_run (prog : Array Op) (c F : Nat) (hC : Placed prog c (callOps .soft c F))
    (s : St) (hc : s.pc = c) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false) :
    ∀ f, run prog (4 + f) s =
      run prog f { s with g := upd s.g linkReg (BitVec.ofNat 32 (c + 4)), pc := F } := by
  intro f
  have hC0 : prog[c]? = some (.mvLabel linkReg (c + 4)) := by
    have := hC 0 (by simp [callOps]); simpa [callOps] using this
  have hC1 : prog[c + 1]? = some (.jmp F) := by
    have := hC 1 (by simp [callOps]); simpa [callOps] using this
  have hC2 : prog[c + 1 + 1]? = some .nop := by
    have := hC 2 (by simp [callOps]); rw [show c + 1 + 1 = c + 2 by omega]; simpa [callOps] using this
  have hC3 : prog[c + 1 + 2]? = some .nop := by
    have := hC 3 (by simp [callOps]); rw [show c + 1 + 2 = c + 3 by omega]; simpa [callOps] using this
  let s1 : St := { s with g := upd s.g linkReg (BitVec.ofNat 32 (c + 4)) }
  have hq1 : s1.Quiet := hq
  have hm : runOps [.mvLabel linkReg (c + 4)] s = s1 := by
    simp [s1, runOps, step, exec, age_quiet _ hq, St.write]
  have ha : run prog (1 + (3 + f)) s = run prog (3 + f) { s1 with pc := c + 1 } := by
    rw [← hm]
    exact run_seg prog [.mvLabel linkReg (c + 4)] c (fun i hi => by
      simp at hi; subst hi; simpa using hC0) (by simp [Op.straight]) s hc hj ht (3 + f)
  rw [show 4 + f = 1 + (3 + f) by omega, ha, Nat.add_comm 3 f]
  exact run_jmp prog { s1 with pc := c + 1 } (c + 1) F f rfl hC1 hC2 hC3 hq1
    (by simp [s1, hj]) (by simp [s1, ht])

/-- **A call of a function with control flow, soft linkage** (docs/BACKEND.md). The function
`ctlFunction .soft fr F body result` is placed at `F`, `callOps .soft c F` at `c`. If the body
ends normally (`Ctl.eval`, any fuel, gives `done m1`), the run comes back to `c + 4` with the
result in `g0`, memory `m1`, and `sp`, the return stack, `g8`–`g11` and every address register
but `a10` as before. -/
theorem call_ctl_soft_ok (prog : Array Op) (F c : Nat) (fr : Frame) (body : Ctl) (result : Expr)
    (fuel : Nat) (hb : body.need ≤ 8) (hr : result.need ≤ 8)
    (hleaf : fr.leaf = true → body.need ≤ 7 ∧ result.need ≤ 7)
    (hF : Placed prog F (ctlFunction .soft fr F body result))
    (hC : Placed prog c (callOps .soft c F)) (hc4 : c + 4 < 2 ^ 32)
    (s : St) (hc : s.pc = c) (hq : s.Quiet)
    (hok : SpOk (s.sp + BitVec.ofNat 32 fr.size)) (hs0 : s.sp.toNat < 2 ^ 19) (hj : s.jump = none) (ht : s.trap = false)
    (m1 : Nat → Half) (v : Word)
    (hbody : body.eval (s.sp + BitVec.ofNat 32 fr.size) fuel
      (entryMem (savesLink .soft fr) s.mem (s.sp + BitVec.ofNat 32 fr.size)
        (upd s.g linkReg (BitVec.ofNat 32 (c + 4))) fr.params) = some (.done m1))
    (hlink : fr.leaf = false → readWord m1 ((s.sp + BitVec.ofNat 32 fr.size).toNat - linkHalf) =
      readWord (entryMem true s.mem (s.sp + BitVec.ofNat 32 fr.size)
        (upd s.g linkReg (BitVec.ofNat 32 (c + 4))) fr.params)
        ((s.sp + BitVec.ofNat 32 fr.size).toNat - linkHalf))
    (hres : result.eval (s.sp + BitVec.ofNat 32 fr.size) m1 = some v) :
    ∃ k t, (∀ f, run prog (k + f) s = run prog f t) ∧
      t.pc = c + 4 ∧ t.rs = s.rs ∧ t.sp = s.sp ∧ t.mem = m1 ∧ t.g (wr 0) = v ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ (∀ x, x ≠ ta → t.a x = s.a x) ∧
      t.Quiet ∧ t.jump = none ∧ t.trap = false := by
  let s2 : St := { s with g := upd s.g linkReg (BitVec.ofNat 32 (c + 4)), pc := F }
  have hcall := callOps_soft_run prog c F hC s hc hq hj ht
  obtain ⟨k, t, hrun, hpc, hrs, hsp, hm, hv, hg, ha, hqt, hjt, htt⟩ :=
    ctlFun_soft_ok prog F (c + 4) fr body result fuel hb hr hleaf hF s2 rfl hq hok hs0 hj ht
      (by simp [s2, upd, linkReg]; omega) (retOk_call hC) m1 v hbody hlink hres
  refine ⟨4 + k, t, fun f => ?_, hpc, hrs, hsp, hm, hv, fun j hj' => ?_, ha, hqt, hjt, htt⟩
  · rw [Nat.add_assoc, hcall]; exact hrun f
  · rw [hg j hj']
    have : j ≠ linkReg := by intro e; rw [e] at hj'; exact absurd hj' (by decide)
    simp [s2, upd, this]

end Vspa.Backend

namespace Vspa.Backend

/-! ## Stack arguments (docs/BACKEND.md) -/

/-- Memory after the stack arguments `es` (the `j`-th first) are stored above `sp`, each computed
in the memory the earlier stores left. -/
def stackMem (sp : Word) (n : Nat) : List Expr → Nat → (Nat → Half) → Option (Nat → Half)
  | [], _, m => some m
  | e :: es, j, m => do
    let v ← e.eval sp m
    stackMem sp n es (j + 1) (writeWord m (sp.toNat + (2 * n - 2 * (j + 1))) v)

/-- `passStack` stores the stack arguments where `stackMem` says, from a quiet state, and keeps
`sp`, the address registers but `a10`, the return stack, `pc`, jumps and traps. -/
theorem passStack_ok (n : Nat) (es : List Expr) (hes : ∀ e ∈ es, e.need ≤ 12) :
    ∀ (j : Nat) (s : St) (m' : Nat → Half), s.Quiet → SpOk s.sp →
      stackMem s.sp n es j s.mem = some m' →
      let t := runOps (passStack n es j) s
      t.mem = m' ∧ t.Quiet ∧ t.sp = s.sp ∧ (∀ x, x ≠ ta → t.a x = s.a x) ∧ Keeps s t := by
  induction es with
  | nil =>
    intro j s m' hq _ h
    simp [stackMem] at h; subst h
    exact ⟨rfl, hq, rfl, fun _ _ => rfl, Keeps.refl s⟩
  | cons e es ih =>
    intro j s m' hq hok h
    simp only [stackMem] at h
    cases hv : e.eval s.sp s.mem with
    | none => rw [hv] at h; simp at h
    | some v =>
    rw [hv] at h
    have hrest := h
    have he := hes e List.mem_cons_self
    obtain ⟨hvR, hqR⟩ := into_ok e 0 (by omega) s hq hok v hv
    have hfR := into_frame e 0 (by omega) s hq
    let R := runOps (into e 0) s
    have hRq : R.Quiet := hqR
    let W : St := { R with mem := writeWord R.mem (R.sp.toNat + (2 * n - 2 * (j + 1))) v }
    have hW : runOps [.stSpUp (2 * n - 2 * (j + 1)) (wr 0)] R = W := by
      have hvR' : R.g (wr 0) = v := hvR
      simp [runOps, step, exec, age_quiet R hRq, W, hvR']
    have hWq : W.Quiet := hRq
    have hWsp : W.sp = s.sp := hfR.2.2.1
    have hWm : W.mem = writeWord s.mem (s.sp.toNat + (2 * n - 2 * (j + 1))) v := by
      show writeWord R.mem (R.sp.toNat + _) v = _
      rw [show R.mem = s.mem from hfR.2.1, show R.sp = s.sp from hfR.2.2.1]
    obtain ⟨hm2, hq2, hsp2, ha2, hk2⟩ := ih (fun e he' => hes e (List.mem_cons_of_mem _ he')) (j + 1)
      W m' hWq (by rw [hWsp]; exact hok) (by rw [hWsp, hWm]; exact hrest)
    have hcode : passStack n (e :: es) j =
        into e 0 ++ [.stSpUp (2 * n - 2 * (j + 1)) (wr 0)] ++ passStack n es (j + 1) := rfl
    have hrun : runOps (passStack n (e :: es) j) s = runOps (passStack n es (j + 1)) W := by
      rw [hcode, runOps_append, runOps_append]; show runOps _ (runOps _ R) = _; rw [hW]
    have hkW : Keeps s W := by
      have := hfR.2.2.2.2
      exact ⟨this.rs, this.pc, this.jump, this.trap, this.lc⟩
    simp only [hrun]
    exact ⟨hm2, hq2, hsp2.trans hWsp, fun x hx => (ha2 x hx).trans (hfR.2.2.2.1 x hx),
      ⟨hk2.rs.trans hkW.rs, hk2.pc.trans hkW.pc, hk2.jump.trans hkW.jump,
        hk2.trap.trans hkW.trap, hk2.lc.trans hkW.lc⟩⟩

/-- Where the callee finds stack argument `j`: `stackParam`'s byte address, with the callee's
frame top `sp' = sp + 2n + size`, is `2(sp + 2n − 2(j+1))`, the half-word `passStack` wrote. -/
theorem stackParam_addr (sp n size j : Nat) (hj : j < n) :
    2 * (sp + 2 * n + size) - (2 * size + 4 * (j + 1)) = 2 * (sp + (2 * n - 2 * (j + 1))) := by
  omega

end Vspa.Backend

namespace Vspa.Backend

/-! ## The stack limit (docs/BACKEND.md) -/

/-- The state after the entry check. -/
def checked (s : St) (f : Frame) (lim : Word) (ovf p : Nat) (extra : Nat := 0) : St :=
  { s with g := upd s.g 6 s.sp, flags := (s.sp, lim - BitVec.ofNat 32 (f.size + extra)),
           pc := if (lim - BitVec.ofNat 32 (f.size + extra)).ult s.sp then ovf else p + 6 }

/-- **The entry check.** From a quiet state at its first op, `stackCheck` takes six ops and goes
on to the prologue when `sp ≤ lim − (size + extra)` (unsigned), else to `overflowAt`; it changes
only `g6` and the flags. -/
theorem check_run (prog : Array Op) (f : Frame) (lim : Word) (ovf p : Nat) {extra : Nat}
    (hP : Placed prog p (stackCheck f lim ovf limitSym extra)) (s : St) (hpc : s.pc = p) (hq : s.Quiet)
    (hj : s.jump = none) (ht : s.trap = false) :
    ∀ k, run prog (6 + k) s = run prog k (checked s f lim ovf p extra) := by
  intro k
  let pre : List Op := [.fromSp 6, .cmpLim 6 limitSym lim (f.size + extra), .nop]
  have hsplit : stackCheck f lim ovf limitSym extra = pre ++ [.jmpc .hi ovf, .nop, .nop] := rfl
  rw [hsplit] at hP
  have hstr : ∀ op ∈ pre, op.straight := by simp [pre, Op.straight]
  obtain ⟨hp, hf⟩ := hq
  let X : St := { s with g := upd s.g 6 s.sp, flags := (s.sp, lim - BitVec.ofNat 32 (f.size + extra)) }
  have hX : runOps pre s = X := by
    obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap⟩ := s
    simp only at hp hf; subst hp hf
    simp [pre, X, runOps, step, exec, age, St.write, upd]
  have hXq : X.Quiet := ⟨hp, hf⟩
  have hpre := run_seg prog pre p hP.left hstr s hpc hj ht (k + 3)
  rw [hX] at hpre
  have hPr := hP.right
  have hJ0 : prog[p + pre.length]? = some (.jmpc .hi ovf) := by simpa using hPr 0 (by simp)
  have hJ1 : prog[p + pre.length + 1]? = some .nop := by simpa [Nat.add_assoc] using hPr 1 (by simp)
  have hJ2 : prog[p + pre.length + 2]? = some .nop := by simpa [Nat.add_assoc] using hPr 2 (by simp)
  have hjc := run_jmpc prog { X with pc := p + pre.length } (p + pre.length) .hi ovf k rfl hJ0 hJ1
    hJ2 hXq hj ht
  rw [show 6 + k = pre.length + (k + 3) by simp [pre]; omega, hpre, hjc]
  simp [X, Cond.holds, pre, checked]

end Vspa.Backend

namespace Vspa.Backend

theorem paramMem_congr (m : Nat → Half) (sp : Word) (g g' : G → Word) (n : Nat)
    (h : ∀ i, i < n → g (wr i) = g' (wr i)) : paramMem m sp g n = paramMem m sp g' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [paramMem]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem entryMem_congr (b : Bool) (m : Nat → Half) (sp : Word) (g g' : G → Word) (n : Nat)
    (h : ∀ i, i < n → g (wr i) = g' (wr i)) (hl : g linkReg = g' linkReg) :
    entryMem b m sp g n = entryMem b m sp g' n := by
  unfold entryMem
  rw [paramMem_congr m sp g g' n h, hl]

/-- **The memory map gives `SpOk`.** If the stack-limit check passed (`hfit`), the limit is a
DMEM address (below `2³¹`) above the frame's size, and the stack starts above `spMax`, the
callee's frame top is `SpOk`. -/
theorem spOk_of_fit (sp lim : Word) (size : Nat)
    (hfit : (lim - BitVec.ofNat 32 size).ult sp = false) (hs : size ≤ lim.toNat)
    (hl : lim.toNat < 2 ^ 19) (hb : spMax ≤ sp.toNat) : SpOk (sp + BitVec.ofNat 32 size) := by
  have h : ¬ ((lim - BitVec.ofNat 32 size).toNat < sp.toNat) := by
    simpa [BitVec.ult] using hfit
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at h
  have hsz : size < 2 ^ 32 := by omega
  refine ⟨?_, ?_⟩ <;> rw [BitVec.toNat_add, BitVec.toNat_ofNat] <;> simp only [spMax] at * <;> omega

/-- What passes the check lies below the limit: `sp` itself is in its range. -/
theorem sp_of_fit (sp lim : Word) (n : Nat) (hfit : (lim - BitVec.ofNat 32 n).ult sp = false)
    (hs : n ≤ lim.toNat) (hl : lim.toNat < 2 ^ 19) : sp.toNat < 2 ^ 19 := by
  have h : ¬ ((lim - BitVec.ofNat 32 n).toNat < sp.toNat) := by
    simpa [BitVec.ult] using hfit
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at h
  omega

/-- `spOk_of_fit` from a check of more than the frame (`size ≤ n`: the frame plus `extra`). -/
theorem spOk_of_fit_le (sp lim : Word) (size n : Nat) (hn : size ≤ n)
    (hfit : (lim - BitVec.ofNat 32 n).ult sp = false) (hs : n ≤ lim.toNat)
    (hl : lim.toNat < 2 ^ 19) (hb : spMax ≤ sp.toNat) : SpOk (sp + BitVec.ofNat 32 size) := by
  have h : ¬ ((lim - BitVec.ofNat 32 n).toNat < sp.toNat) := by
    simpa [BitVec.ult] using hfit
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at h
  have hsz : n < 2 ^ 32 := by omega
  refine ⟨?_, ?_⟩ <;> rw [BitVec.toNat_add, BitVec.toNat_ofNat] <;> simp only [spMax] at * <;> omega

/-- **A checked call** (docs/BACKEND.md inside §8.5). As `call_ctl_soft_ok`, for the function
with the entry check (`checkedFunction`), when the frame fits below the limit
(`sp ≤ lim − size`, unsigned): the check passes and the call does what the unchecked one does. -/
theorem call_ctl_checked_soft_ok' (prog : Array Op) (F c : Nat) (fr : Frame) (lim : Word)
    (ovf : Nat) {extra : Nat} (body : Ctl) (result : Expr)
    (fuel : Nat) (hb : body.need ≤ 8) (hr : result.need ≤ 8) (hpar : fr.params ≤ 6)
    (hleaf : fr.leaf = true → body.need ≤ 7 ∧ result.need ≤ 7)
    (hF : Placed prog F (stackCheck fr lim ovf limitSym extra ++
      ctlFunction .soft fr (F + 6) body result))
    (hC : Placed prog c (callOps .soft c F)) (hc4 : c + 4 < 2 ^ 32)
    (s : St) (hc : s.pc = c) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hfit : (lim - BitVec.ofNat 32 (fr.size + extra)).ult s.sp = false)
    (hlim : fr.size + extra ≤ lim.toNat ∧ lim.toNat < 2 ^ 19) (hbase : spMax ≤ s.sp.toNat)
    (m1 : Nat → Half) (v : Word)
    (hbody : body.eval (s.sp + BitVec.ofNat 32 fr.size) fuel
      (entryMem (savesLink .soft fr) s.mem (s.sp + BitVec.ofNat 32 fr.size)
        (upd s.g linkReg (BitVec.ofNat 32 (c + 4))) fr.params) = some (.done m1))
    (hlink : fr.leaf = false → readWord m1 ((s.sp + BitVec.ofNat 32 fr.size).toNat - linkHalf) =
      readWord (entryMem true s.mem (s.sp + BitVec.ofNat 32 fr.size)
        (upd s.g linkReg (BitVec.ofNat 32 (c + 4))) fr.params)
        ((s.sp + BitVec.ofNat 32 fr.size).toNat - linkHalf))
    (hres : result.eval (s.sp + BitVec.ofNat 32 fr.size) m1 = some v) :
    ∃ k t, (∀ f, run prog (k + f) s = run prog f t) ∧
      t.pc = c + 4 ∧ t.rs = s.rs ∧ t.sp = s.sp ∧ t.mem = m1 ∧ t.g (wr 0) = v ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ (∀ x, x ≠ ta → t.a x = s.a x) ∧
      t.Quiet ∧ t.jump = none ∧ t.trap = false := by
  let g2 := upd s.g linkReg (BitVec.ofNat 32 (c + 4))
  let s2 : St := { s with g := g2, pc := F }
  have hcall := callOps_soft_run prog c F hC s hc hq hj ht
  have hFc : Placed prog F (stackCheck fr lim ovf limitSym extra) := hF.left
  have hFf : Placed prog (F + 6) (ctlFunction .soft fr (F + 6) body result) := by
    have := hF.right; simpa [stackCheck] using this
  have hchk := check_run prog fr lim ovf F hFc s2 rfl hq hj ht
  let s3 := checked s2 fr lim ovf F extra
  have h3pc : s3.pc = F + 6 := by simp [s3, checked, s2, hfit]
  have hg3 : ∀ r : G, r ≠ 6 → s3.g r = g2 r := fun r hr => by simp [s3, checked, upd, hr, s2]
  have hcg : ∀ i, i < fr.params → s3.g (wr i) = g2 (wr i) := fun i hi => hg3 _ (by
    intro e; have := congrArg Fin.val e; rw [wr_val _ (by omega)] at this
    have h6 : ((6 : G) : Nat) = 6 := rfl
    omega)
  have hl3 : s3.g linkReg = g2 linkReg := hg3 _ (by decide)
  have hsp3 : s3.sp = s.sp := rfl
  have hm3 : s3.mem = s.mem := rfl
  obtain ⟨k, t, hrun, hpc, hrs, hsp, hm, hv, hg, ha, hqt, hjt, htt⟩ :=
    ctlFun_soft_ok prog (F + 6) (c + 4) fr body result fuel hb hr hleaf hFf s3 h3pc hq
      (spOk_of_fit_le s.sp lim fr.size _ (Nat.le_add_right _ _) hfit hlim.1 hlim.2 hbase)
      (sp_of_fit s.sp lim _ hfit hlim.1 hlim.2) hj ht
      (by rw [hl3]; simp [g2, upd, linkReg]; omega) (retOk_call hC) m1 v
      (by rw [hsp3, hm3, entryMem_congr _ _ _ _ _ _ hcg hl3]; exact hbody)
      (fun h => by rw [hsp3, hm3, entryMem_congr _ _ _ _ _ _ hcg hl3]; exact hlink h)
      (by rw [hsp3]; exact hres)
  refine ⟨4 + (6 + k), t, fun f => ?_, hpc, hrs, hsp, hm, hv, fun j hj' => ?_, ha, hqt, hjt, htt⟩
  · rw [Nat.add_assoc, hcall, Nat.add_assoc, hchk]; exact hrun f
  · rw [hg j hj', hg3 j (by intro e; rw [e] at hj'; exact absurd hj' (by decide))]
    have : j ≠ linkReg := by intro e; rw [e] at hj'; exact absurd hj' (by decide)
    simp [g2, upd, this]

/-- **A call of `checkedFunction` with or without its check** (`ck`): when the frame fits below
the limit, as `call_ctl_soft_ok`; the room gives the callee's `SpOk` either way
(`spOk_of_fit`). -/
theorem call_ctl_checked_soft_ok (prog : Array Op) (F c : Nat) (fr : Frame) (lim : Word)
    (ovf : Nat) (ck : Bool) {extra : Nat} (body : Ctl) (result : Expr)
    (fuel : Nat) (hb : body.need ≤ 8) (hr : result.need ≤ 8) (hpar : fr.params ≤ 6)
    (hleaf : fr.leaf = true → body.need ≤ 7 ∧ result.need ≤ 7)
    (hF : Placed prog F (checkedFunction .soft fr F lim ovf body result ck extra))
    (hC : Placed prog c (callOps .soft c F)) (hc4 : c + 4 < 2 ^ 32)
    (s : St) (hc : s.pc = c) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hfit : (lim - BitVec.ofNat 32 (fr.size + extra)).ult s.sp = false)
    (hlim : fr.size + extra ≤ lim.toNat ∧ lim.toNat < 2 ^ 19) (hbase : spMax ≤ s.sp.toNat)
    (m1 : Nat → Half) (v : Word)
    (hbody : body.eval (s.sp + BitVec.ofNat 32 fr.size) fuel
      (entryMem (savesLink .soft fr) s.mem (s.sp + BitVec.ofNat 32 fr.size)
        (upd s.g linkReg (BitVec.ofNat 32 (c + 4))) fr.params) = some (.done m1))
    (hlink : fr.leaf = false → readWord m1 ((s.sp + BitVec.ofNat 32 fr.size).toNat - linkHalf) =
      readWord (entryMem true s.mem (s.sp + BitVec.ofNat 32 fr.size)
        (upd s.g linkReg (BitVec.ofNat 32 (c + 4))) fr.params)
        ((s.sp + BitVec.ofNat 32 fr.size).toNat - linkHalf))
    (hres : result.eval (s.sp + BitVec.ofNat 32 fr.size) m1 = some v) :
    ∃ k t, (∀ f, run prog (k + f) s = run prog f t) ∧
      t.pc = c + 4 ∧ t.rs = s.rs ∧ t.sp = s.sp ∧ t.mem = m1 ∧ t.g (wr 0) = v ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ (∀ x, x ≠ ta → t.a x = s.a x) ∧
      t.Quiet ∧ t.jump = none ∧ t.trap = false := by
  cases ck with
  | true =>
    exact call_ctl_checked_soft_ok' prog F c fr lim ovf body result fuel hb hr hpar hleaf hF hC hc4
      s hc hq hj ht hfit hlim hbase m1 v hbody hlink hres
  | false =>
    have hF' : Placed prog F (ctlFunction .soft fr F body result) := by
      simpa [checkedFunction, chkCode, chkLen] using hF
    exact call_ctl_soft_ok prog F c fr body result fuel hb hr hleaf hF' hC hc4 s hc hq
      (spOk_of_fit_le s.sp lim fr.size _ (Nat.le_add_right _ _) hfit hlim.1 hlim.2 hbase)
      (sp_of_fit s.sp lim _ hfit hlim.1 hlim.2) hj ht m1 v
      hbody hlink hres

end Vspa.Backend
