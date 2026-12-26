/-
A C call of the driver (`callC`, `Stmt.code` of `.call l (.foreign g) args`) as a `Steps` run
(docs/TRANSLATION.md): the argument moves (`foreign_call_pre`), the `jsrExt` that traps, the
hop over the routine's effect from `ks` (`Steps.hop`), and the store of the result
(`foreign_call_post`). The routine's effect is a premise (`CallEff` from `CallPre`, the shape of
`sumLo2_call_eff`, `copy_call_eff`).
-/
import VspaModel.Backend.TranslationCalls
import VspaModel.Backend.KernelCall

variable [Vspa.Backend.Outs]

namespace Vspa.Backend

omit [Vspa.Backend.Outs] in
theorem ptrOpsFrom_straight (es : List Expr) (k : Nat) (he : ∀ e ∈ es, e.need ≤ 12) :
    ∀ op ∈ ptrOpsFrom es k, op.straight := by
  induction es generalizing k with
  | nil => simp [ptrOpsFrom]
  | cons e es ih =>
    intro op hop
    simp only [ptrOpsFrom, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with (h | h | h) | h
    · exact (into_in e 0 (by have := he e List.mem_cons_self; omega) op h).1
    · subst h; rfl
    · subst h; rfl
    · exact ih (k + 1) (fun e' h' => he e' (List.mem_cons_of_mem _ h')) op h

omit [Vspa.Backend.Outs] in
theorem cPre_straight (args : List (CArg × Expr)) (hpe : ∀ e ∈ cPtrs args, e.need ≤ 8)
    (hie : ∀ i (h : i < (cInts args).length), i + (cInts args)[i].need ≤ 8) :
    ∀ op ∈ cPre args, op.straight := by
  intro op hop
  simp only [cPre, List.mem_append] at hop
  rcases hop with h | h
  · exact ptrOpsFrom_straight _ 0 (fun e he => by have := hpe e he; omega) op h
  · exact passArgs_straight _ 0 (fun i hi => by have := hie i hi; omega) op h

omit [Vspa.Backend.Outs] in
theorem cPost_straight (home : Expr) (hh : home.need ≤ 7) (result : Bool) :
    ∀ op ∈ cPost home result, op.straight := by
  intro op hop
  cases result with
  | false => simp [cPost] at hop
  | true =>
    simp only [cPost, if_true, kpost, List.mem_append] at hop
    rcases hop with h | h
    · exact (into_in home 1 (by omega) op h).1
    · exact (selStore_in .bits32 (wr 1) (wr 0) (wr 2) (wr 3) (wr 4) ta op h).1

omit [Vspa.Backend.Outs] in
/-- The `jsrExt` of a C call, from a quiet state: the machine traps, one past it. -/
theorem run_jsrExt (prog : Array Op) (u : St) (name : String) (f : Nat)
    (h0 : prog[u.pc]? = some (.jsrExt name)) (hq : u.Quiet) (hj : u.jump = none)
    (ht : u.trap = false) :
    run prog (1 + f) u = run prog f { u with trap := true, pc := u.pc + 1 } := by
  rw [Nat.add_comm, run_one prog u (.jsrExt name) f ht h0 hj rfl]
  congr 1
  simp only [step, exec, age_quiet u hq, advance]
  cases u; simp_all

omit [Vspa.Backend.Outs] in
theorem CallEff.pc {g : Mir.Foreign} {vals : List Word} {s v : St} (h : CallEff g vals s v)
    (p : Nat) : CallEff g vals s { v with pc := p } :=
  ⟨h.quiet, h.sp, h.rs, h.mem, h.res, h.g8, h.a12⟩

omit [Vspa.Backend.Outs] in
theorem CallEff.of_pc {g : Mir.Foreign} {vals : List Word} {s v : St} {p : Nat}
    (h : CallEff g vals { s with pc := p } v) : CallEff g vals s v :=
  ⟨h.quiet, h.sp, h.rs, h.mem, h.res, h.g8, h.a12⟩

/-- The registers `foreign_call_pre` sets: pointer `i` halved in `a i`, integer `i` in `g i`. -/
def ArgRegs (qs vs : List Word) (u : St) : Prop :=
  (∀ i (h : i < qs.length) (x : A), x.val = i → u.a x = qs[i] >>> 1) ∧
    (∀ i (h : i < vs.length), u.g (wr i) = vs[i])

/-- What the routine `g` needs of its effect `eff` for a call with the arguments `vals`, whose
registers are `qs` (pointers) and `vs` (integers): from every state `CallPre` describes with those
registers, the state after the hop meets `CallEff`, with no jump pending and no trap. (The `pc` of
the state before the call does not matter; `CallPre` takes it equal.) -/
def EffOk (g : Mir.Foreign) (eff : St → St) (vals qs vs : List Word) (s : St) : Prop :=
  ∀ u, CallPre { s with pc := u.pc } u → ArgRegs qs vs u →
    CallEff g vals { s with pc := u.pc } (eff (kentry u)) ∧ (eff (kentry u)).jump = none ∧
      (eff (kentry u)).trap = false

/-- **A C call as a `Steps` run.** From a quiet state at the call's code, with the pointer and
integer arguments evaluated (`qs`, `vs`) and the destination `home` naming `d`: if the routine's
effect `eff` (the one `ks` names for the symbol) meets `EffOk`, the call runs to its end, where
memory is the routine's writes and, with a result, its store at `d`; `sp`, the return stack,
`g8`–`g11` and `a12`–`a19` are kept. -/
theorem foreign_steps {ks : List (String × (St → St))} (prog : Array Op) (g : Mir.Foreign)
    (args : List (CArg × Expr)) (home : Expr) (hh : home.need ≤ 7) (at_ : Nat)
    (h6 : (cInts args).length ≤ 6)
    (hP : Placed prog at_ (callC g.sym args home g.result))
    (eff : St → St) (hk : ks.lookup g.sym = some eff)
    (s : St) (hpc : s.pc = at_) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hok : SpOk s.sp) (qs vs : List Word) (hp : EvalAll s.sp s.mem (cPtrs args) qs)
    (hi : EvalAll s.sp s.mem (cInts args) vs) (hpn : (cPtrs args).length ≤ 10)
    (hpe : ∀ e ∈ cPtrs args, e.need ≤ 8)
    (hie : ∀ i (h : i < (cInts args).length), i + (cInts args)[i].need ≤ 8)
    (vals : List Word) (d : Word) (hd : ∀ mm, home.eval s.sp mm = some d)
    (hE : EffOk g eff vals qs vs s) :
    ∃ t, Steps prog ks s t ∧ t.pc = at_ + (callC g.sym args home g.result).length ∧
      t.mem = (if g.result then
          storeEffect (Mir.applyWrites s.mem (g.sem vals s.mem).2) .bits32 d (g.sem vals s.mem).1
        else Mir.applyWrites s.mem (g.sem vals s.mem).2) ∧
      KeptA 8 s t := by
  have hsplit := callC_split g.sym args home g.result h6
  rw [hsplit] at hP ⊢
  have hPpre : Placed prog at_ (cPre args) := hP.left.left
  have hPj : Placed prog (at_ + (cPre args).length) [.jsrExt g.sym, .nop, .nop] := hP.left.right
  have hPpost : Placed prog (at_ + (cPre args ++ [Op.jsrExt g.sym, Op.nop, Op.nop]).length)
      (cPost home g.result) := hP.right
  -- the argument moves
  have hrun1 := run_seg prog (cPre args) at_ hPpre (cPre_straight args hpe hie) s hpc hj ht
  obtain ⟨ha, hgv, hq1, hm1, hsp1, hk1, hg1, hx1⟩ :=
    foreign_call_pre args s hq hok qs vs hp hi hpn hpe hie
  let J := at_ + (cPre args).length
  let u0 := runOps (cPre args) s
  let U : St := { u0 with pc := J }
  have hUj : U.jump = none := by show u0.jump = none; rw [hk1.jump]; exact hj
  have hUt : U.trap = false := by show u0.trap = false; rw [hk1.trap]; exact ht
  -- the `jsrExt`
  have hJ0 : prog[U.pc]? = some (.jsrExt g.sym) := by simpa using hPj 0 (by simp)
  have hrun2 := fun f => run_jsrExt prog U g.sym f hJ0 hq1 hUj hUt
  -- the hop
  let u' : St := { u0 with pc := J + 1 }
  have hpre : CallPre { s with pc := u'.pc } u' :=
    ⟨hq1, hm1, hsp1, ⟨hk1.rs, rfl, by show u0.jump = s.jump; exact hk1.jump,
      by show u0.trap = s.trap; exact hk1.trap, by show u0.lc = s.lc; exact hk1.lc⟩, hg1, hx1⟩
  obtain ⟨hce, hej, het⟩ := hE u' hpre ⟨ha, hgv⟩
  have hce' := hce.of_pc
  let V : St := { eff (kentry u') with pc := J + 1 + 2 }
  have hhop : hopState eff { U with trap := true, pc := U.pc + 1 } = V := rfl
  -- the result's store
  have hVq : V.Quiet := hce'.quiet
  have hVsp : V.sp = s.sp := hce'.sp
  have hpost := foreign_call_post home hh g.result V hVq (by rw [hVsp]; exact hok) d
    (by rw [hVsp]; exact hd _)
  obtain ⟨pm, pq, psp, pk, pg, pa⟩ := hpost
  have hlen : (cPre args ++ [Op.jsrExt g.sym, Op.nop, Op.nop]).length = (cPre args).length + 3 := by simp
  rw [hlen] at hPpost
  have hrun3 := run_seg prog (cPost home g.result) (at_ + ((cPre args).length + 3)) hPpost
    (cPost_straight home hh g.result) V (by show J + 1 + 2 = _; omega) hej het
  have hw := foreign_call_eff g vals home hh s hok d hd V (hce'.pc _)
  obtain ⟨wm, wq, wsp, wrs, wg, wa⟩ := hw
  refine ⟨{ runOps (cPost home g.result) V with pc := at_ + ((cPre args).length + 3) +
      (cPost home g.result).length }, ?_, ?_, ?_, ?_⟩
  · refine Steps.pre (cPre args).length hrun1 (.run 1 hrun2 (.hop rfl ?_ hk ?_))
    · show prog[U.pc + 1 - 1]? = some (.jsrExt g.sym); simpa using hJ0
    · rw [hhop]; exact Steps.ofRun _ hrun3
  · simp [List.length_append]; omega
  · exact wm
  · exact ⟨wsp, wg, wa, wq, by rw [pk.jump]; exact hej, by rw [pk.trap]; exact het, wrs⟩

/-! ## The kernels `sumLo2` and `copy`

`EffOk` for `Mir.sumLo2`, `Mir.copy` with the effects `runK` hops over
(`knownKernels`), from `sumLo2_call_eff`, `copy_call_eff` (`KernelCall.lean`),
where the routine's precondition holds. -/

omit [Vspa.Backend.Outs] in
theorem sumLo2_effOk (q : Word) (s : St) : EffOk Mir.sumLo2 sumLo2Eff [q] [q] [] s := by
  intro u hu har
  refine ⟨sumLo2_call_eff _ u hu q (har.1 0 (by simp) 0 rfl), ?_, ?_⟩ <;>
    (rw [kentry_eq u hu.quiet]; rfl)

omit [Vspa.Backend.Outs] in
theorem copy_effOk (y x n : Word) (hpre : copyPreB [y, x, n]) (s : St) :
    EffOk Mir.copy copyEff [y, x, n] [y, x] [n] s := by
  intro u hu har
  refine ⟨copy_call_eff _ u hu y x n (har.1 0 (by simp) 0 rfl) (har.1 1 (by simp) 1 rfl)
    (har.2 0 (by simp)) hpre, ?_, ?_⟩ <;> (rw [kentry_eq u hu.quiet]; rfl)

end Vspa.Backend
