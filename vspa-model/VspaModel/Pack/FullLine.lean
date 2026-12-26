/-
Scalar routines without a jump on the whole-program machine (docs/PROOFS.md, "The kernels in the run"): one op in a bundle, then `rts` and
two empty bundles. `line_ok`: such a segment runs, returns, and has done what its ops do. `rattle_complete` and the `rattle_panic` of a
program that gets a message are of this form.
-/
import VspaModel.Pack.FullPanic
import VspaModel.Pack.PanicReply
import VspaModel.Backend.Complete

variable [Vspa.Backend.Own]

namespace Vspa.Pack.FullRun
open Vspa.Backend Vspa.Backend.FullStep Vspa.Proofs Vspa.Pack.BlockRun Vspa.Pack.ScalarSim Vspa.Pack.BlockEnd
  Vspa.Pack.ScalarSound Vspa.Pack.PackedMachine Vspa.Pack.ProgPacked
open Vspa.Machine.Full (SOp Tgt halfAt)
open Vspa.Machine (Instr)
open Vspa.Backend.Mir (panicSym)

/-- The text: the ops `xs`, one in a bundle, and the return. -/
def lineSeg (name : String) (xs : List SOp) : Vspa.Machine.Full.Seg where
  p := { file := name, bundles := #[], code := ((xs.map fun _ => ([] : List Instr)) ++ [[Instr.rts], [], []]).toArray, labels := [("_" ++ name, 0)], loopEnd := [] }
  ext := ((xs.map fun x => [x]) ++ [[], [], []]).toArray

/-- `xs` are the ops `b`, none of them a jump, and every result has landed when the routine has returned. -/
def lineB : List (G × Nat) → List Op → List SOp → Bool
  | pd, [], [] => (agePd (agePd (agePd pd))).isEmpty
  | pd, o :: b, x :: xs => straight o && matchL [o] [x] && clashFree (agePd pd) [o] && lineB (aft pd [o]) b xs
  | _, _, _ => false

/-- What the ops do, one in a bundle. -/
def opsEff (b : List Op) (u : Backend.St) : Backend.St := b.foldl (fun s o => stepB s [o]) u

/-- In the routine `S`, before its bundle `j`, in the scalar state `s`. The rest is as at the entry (`Entry`). -/
structure In (T : Txt) (S : Vspa.Machine.Full.Seg) (base : List Nat) (F : FSt) (s : Backend.St) (i j : Nat) (pd : List (G × Nat)) : Prop where
  seg : T.P.segs[F.seg]? = some S
  pc : F.m.pc = j
  data : Match s F
  core : Core F.m
  jump : F.jump = none
  mjump : F.m.jump = none
  mhalted : F.m.halted = false
  out : F.out = none
  halted : F.halted = false
  below : F.below = base.length
  rs : F.rs = [(0, i + 3)]
  among : Among s.pending pd

variable {T : Txt}

omit [Vspa.Backend.Own] in
/-- An empty bundle, or one with an `rts`, when no jump of the scalar code is on its way. -/
theorem idle_goes {S : Vspa.Machine.Full.Seg} {F : FSt} (r : Bool) (hs : T.P.segs[F.seg]? = some S) (hc : S.p.code[F.m.pc]? = some (if r then [.rts] else []))
    (hx : S.ext[F.m.pc]?.getD [] = []) (hcore : Core F.m) (hj : F.jump = none) (hmj : r = true → F.m.jump = none) :
    Vspa.Machine.Full.step T.P F = Vspa.Machine.Full.control F (after r F) := by
  rw [step_eq T.P F S [] r hs hc hx hcore.loops hcore.modes hmj ?_]
  · rfl
  · unfold Vspa.Machine.Full.jumpClash; rw [hj]
    cases r <;> simp

/-- Memory is what the first ops of `b` make of `u`'s, for some number of them. -/
def Seen (b : List Op) (u : Backend.St) (X : FSt) : Prop := ∃ k, k ≤ b.length ∧ halfAt X.m = (opsEff (b.take k) u).mem

omit [Vspa.Backend.Own] in
theorem line_steps {S : Vspa.Machine.Full.Seg} {base : List Nat} {i : Nat} : ∀ (b : List Op) (xs : List SOp) (F : FSt) (s : Backend.St) (j : Nat)
    (pd : List (G × Nat)), In T S base F s i j pd → lineB pd b xs = true →
    (∀ k, k < xs.length → S.p.code[j + k]? = some [] ∧ S.ext[j + k]?.getD [] = [xs[k]!]) → s.jump = none →
    ∃ F' pd', Through T.P (fun X => Seen b s X ∧ X.seg = F.seg) F F' ∧ F'.seg = F.seg ∧ In T S base F' (opsEff b s) i (j + xs.length) pd' ∧ lineB pd' [] [] = true ∧
      (opsEff b s).jump = none ∧ (opsEff b s).trap = s.trap ∧ (opsEff b s).rs = s.rs ∧ (opsEff b s).lc = s.lc
  | [], [], F, s, j, pd, h, hl, _, hj => ⟨F, pd, .refl F, rfl, h, hl, hj, rfl, rfl, rfl⟩
  | [], _ :: _, _, _, _, _, _, hl, _, _ => by cases hl
  | _ :: _, [], _, _, _, _, _, hl, _, _ => by cases hl
  | o :: b, x :: xs, F, s, j, pd, h, hl, hk, hj => by
    simp only [lineB, Bool.and_eq_true] at hl
    obtain ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩ := hl
    obtain ⟨hc, hx⟩ := hk 0 (by simp)
    rw [Nat.add_zero, ← h.pc] at hc hx
    obtain ⟨t, k1, k2, k3, k4, k5⟩ := step_straight T.P S [o] _ (agePd pd) h.seg hc rfl (by rw [hx]; exact l2) h.data h.core (age_among h.among) l3
    obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := after_ctl false F
    have hm := k4.m
    have mh : t.m.halted = false := by rw [hm.halted]; show (idle false F.m).halted = false; rw [idle_halted, h.mjump]
    have mj : t.m.jump = none := by rw [hm.jump]; show (idle false F.m).jump = none; rw [idle_jump, h.mjump]; rfl
    have mp : t.m.pc = j + 1 := by
      rw [hm.pc]; show (idle false F.m).pc = _
      rw [idle_pc _ _ (by rw [h.mjump]; intro x h; cases h), h.pc]
    obtain ⟨c1, c2, c3, c4, c5⟩ := straight_ctl (b := [o]) (fun op hop => by rw [List.mem_singleton.mp hop]; exact l1) s
    have g : Goes T.P F t := by
      refine ⟨h.halted, h.out, ?_⟩
      rw [k1]; unfold Vspa.Machine.Full.control; rw [h.jump]; simp only [mh]; rfl
    have h' : In T S base t (stepB s [o]) i (j + 1) (aft pd [o]) := {
      seg := by rw [k4.seg, a1]; exact h.seg
      pc := mp, data := k2, core := k3
      jump := k4.jump.trans (a4.trans h.jump), mjump := mj, mhalted := mh
      out := k4.out.trans (a5.trans h.out), halted := k4.halted.trans (a6.trans h.halted)
      below := k4.below.trans (a3.trans h.below), rs := k4.rs.trans (a2.trans h.rs), among := k5 }
    obtain ⟨F', pd', r, zs, z, z1, z2, z3, z4, z5⟩ := line_steps b xs t (stepB s [o]) (j + 1) _ h' l4 (fun k hk' => by
      have := hk (k + 1) (by simp; omega)
      rw [show j + (k + 1) = j + 1 + k by omega] at this
      simpa using this) (c2.trans hj)
    have ts : t.seg = F.seg := k4.seg.trans a1
    refine ⟨F', pd', .step ⟨⟨0, Nat.zero_le _, h.data.half⟩, rfl⟩ g (r.mono fun X ⟨⟨k, k1, k2⟩, q⟩ => ⟨⟨k + 1, Nat.succ_le_succ k1, k2⟩, q.trans ts⟩), zs.trans ts, ?_, z1, z2, z3.trans c4, z4.trans c3, z5.trans c5⟩
    rw [show j + (x :: xs).length = j + 1 + xs.length by simp; omega]; exact z

omit [Vspa.Backend.Own] in
theorem age_mem (s : Backend.St) : (age s).mem = s.mem := by
  unfold age; dsimp only; repeat' split
  all_goals rfl

/-- **The routine runs and returns, and at each of its bundles memory has the stores of the ops before it.** -/
theorem line_through {pb : PProg} {I : Image} (M : Img T pb I) {name : String} {b : List Op} {xs : List SOp} (hb : lineB [] b xs = true)
    {base : List Nat} {F : FSt} {u : Backend.St} {i : Nat} (h : Entry (T := T) (lineSeg name xs) 0 base F u i)
    (hj : u.jump = none) (ht : u.trap = false) :
    ∃ F', Through T.P (fun X => Seen b u X ∧ X.seg = F.seg) F F' ∧ At T base F' { age (age (age (opsEff b u))) with pc := retP pb u.pc } (i + 3) ∧
      Idle base F' { age (age (age (opsEff b u))) with pc := retP pb u.pc } := by
  have hret : retP pb u.pc = T.ad (i + 3) := by
    have hlt := h.lt
    unfold retP
    rw [h.upc, M.next i (by omega), M.next (i + 1) (by omega), M.next (i + 2) (by omega)]
  have codeE : ∀ k : Nat, (lineSeg name xs).p.code[k]? = ((xs.map fun _ => []) ++ [[Instr.rts], [], []])[k]? := fun k => by
    show (List.toArray _)[k]? = _; rw [List.getElem?_toArray]
  have extE : ∀ k : Nat, (lineSeg name xs).ext[k]? = ((xs.map fun x => [x]) ++ [[], [], []])[k]? := fun k => by
    show (List.toArray _)[k]? = _; rw [List.getElem?_toArray]
  have tailC : ∀ k : Nat, (lineSeg name xs).p.code[xs.length + k]? = ([[Instr.rts], [], []] : List (List Instr))[k]? := fun k => by
    rw [codeE, List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map, Nat.add_sub_cancel_left]
  have tailX : ∀ k : Nat, (lineSeg name xs).ext[xs.length + k]?.getD [] = [] := fun k => by
    rw [extE, List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map, Nat.add_sub_cancel_left]
    match k with | 0 | 1 | 2 => rfl | _ + 3 => rfl
  have h0 : In T (lineSeg name xs) base F u i 0 [] :=
    ⟨h.seg, h.pc, h.data, h.core, h.jump, h.mjump, h.mhalted, h.out, h.halted, h.below, h.rs, by rw [h.pend]; intro x hx; cases hx⟩
  obtain ⟨F0, pd, r0, zs, z, zl, zj, zt, zr, zc⟩ := line_steps b xs F u 0 [] h0 hb (fun k hk => by
    rw [Nat.zero_add]
    constructor
    · rw [codeE, List.getElem?_append_left (by rw [List.length_map]; exact hk), List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
    · rw [extE, List.getElem?_append_left (by rw [List.length_map]; exact hk), List.getElem?_map, List.getElem?_eq_getElem hk, getElem!_pos xs k hk]; rfl) hj
  rw [Nat.zero_add] at z
  have hV : ∀ X : FSt, halfAt X.m = (opsEff b u).mem → Seen b u X := fun X e => ⟨b.length, Nat.le_refl _, by rw [List.take_length]; exact e⟩
  generalize Seen b u = V at r0 hV ⊢
  generalize opsEff b u = v at z zj zt zr zc hV ⊢
  have v0 := hV F0 z.data.half
  -- the `rts`
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := after_ctl true F0
  obtain ⟨m1, c1⟩ := idle_match z.data z.core true ((F0.odd.map (· + 1)).filter (· < 3)) F0.m.g
  have g1 : Goes T.P F0 (after true F0) := by
    refine ⟨z.halted, z.out, ?_⟩
    rw [idle_goes true z.seg (by rw [z.pc]; exact tailC 0) (by rw [z.pc]; exact tailX 0) z.core z.jump (fun _ => z.mjump)]
    have mh : (after true F0).m.halted = false := by show (idle true F0.m).halted = false; rw [idle_halted, z.mjump]
    unfold Vspa.Machine.Full.control; rw [z.jump]; simp only [mh]; rfl
  have p1 : (after true F0).m.pc = xs.length + 1 := by
    show (idle true F0.m).pc = _; rw [idle_pc _ _ (by rw [z.mjump]; intro x h; cases h), z.pc]
  have j1 : (after true F0).m.jump = some (1, none) := rfl
  change Match (age v) (after true F0) at m1
  change Core (after true F0).m at c1
  have v1 := hV _ (m1.half.trans (age_mem _))
  generalize after true F0 = F1 at *
  -- its delay bundles
  obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := after_ctl false F1
  obtain ⟨m2, c2⟩ := idle_match m1 c1 false ((F1.odd.map (· + 1)).filter (· < 3)) F1.m.g
  have g2 : Goes T.P F1 (after false F1) := by
    refine ⟨a6.trans z.halted, a5.trans z.out, ?_⟩
    rw [idle_goes false (by rw [a1]; exact z.seg) (by rw [p1]; exact tailC 1) (by rw [p1]; exact tailX 1) c1 (a4.trans z.jump) (fun h => nomatch h)]
    have mh : (after false F1).m.halted = false := by show (idle false F1.m).halted = false; rw [idle_halted, j1]; rfl
    unfold Vspa.Machine.Full.control; rw [a4, z.jump]; simp only [mh]; rfl
  have p2 : (after false F1).m.pc = xs.length + 2 := by
    show (idle false F1.m).pc = _; rw [idle_pc _ _ (by rw [j1]; intro x h; cases h), p1]
  have j2 : (after false F1).m.jump = some (0, none) := by show (idle false F1.m).jump = _; rw [idle_jump, j1]; rfl
  change Match (age (age v)) (after false F1) at m2
  change Core (after false F1).m at c2
  have v2 := hV _ (m2.half.trans ((age_mem _).trans (age_mem _)))
  generalize after false F1 = F2 at *
  obtain ⟨d1, d2, d3, d4, d5, d6, -⟩ := after_ctl false F2
  obtain ⟨m3, c3⟩ := idle_match m2 c2 false ((F2.odd.map (· + 1)).filter (· < 3)) F2.m.g
  obtain ⟨F3, hF3⟩ : ∃ F3, F3 = { after false F2 with seg := 0, rs := [], m := { idle false F2.m with pc := i + 3, halted := false } } := ⟨_, rfl⟩
  have g3 : Goes T.P F2 F3 := by
    refine ⟨b6.trans (a6.trans z.halted), b5.trans (a5.trans z.out), ?_⟩
    rw [idle_goes false (by rw [b1, a1]; exact z.seg) (by rw [p2]; exact tailC 2) (by rw [p2]; exact tailX 2) c2 (b4.trans (a4.trans z.jump)) (fun h => nomatch h)]
    have mh : (after false F2).m.halted = true := by show (idle false F2.m).halted = true; rw [idle_halted, j2]; rfl
    have hrs : (after false F2).rs = [(0, i + 3)] := d2.trans (b2.trans (a2.trans z.rs))
    have hl : (after false F2).m.loops = [] := c3.loops
    unfold Vspa.Machine.Full.control Vspa.Machine.Full.goto
    rw [b4, a4, z.jump]
    simp only [mh, hrs, if_true, hl, hF3]; rfl
  have hp : (age (age (age v))).pending = [] := by
    have := age_among (age_among (age_among z.among))
    rw [List.isEmpty_iff.mp zl] at this
    exact List.eq_nil_iff_forall_not_mem.mpr fun x hx => nomatch this x hx
  refine ⟨F3, r0.trans (.step ⟨v0, zs⟩ g1 (.step ⟨v1, a1.trans zs⟩ g2 (.step ⟨v2, b1.trans (a1.trans zs)⟩ g3 (.refl _)))), ?_, ?_⟩
  · rw [hF3]
    exact {
      lt := h.lt, seg := rfl, pc := rfl, spc := hret, trap := zt.trans ht
      data := m3.ctl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      core := (c3.pc _ _).nl
      out := d5.trans (b5.trans (a5.trans z.out)), halted := d6.trans (b6.trans (a6.trans z.halted)), mhalted := rfl
      below := d3.trans (b3.trans (a3.trans z.below)), rs := rfl
      among := fun y hy => by
        have hy : y ∈ (age (age (age v))).pending := hy
        rw [hp] at hy; cases hy
      early := fun r hr => absurd hr (h.noReg r) }
  · rw [hF3]
    exact ⟨zj, d4.trans (b4.trans (a4.trans z.jump)), by show (idle false F2.m).jump = none; rw [idle_jump, j2]; rfl, zr.trans h.urs, zc.trans h.ulc, c3.loops⟩

/-- **The routine runs and returns**, and at every bundle memory is what the first of its ops make of it. -/
theorem line_ok {pb : PProg} {I : Image} (M : Img T pb I) {name : String} {b : List Op} {xs : List SOp} (hb : lineB [] b xs = true)
    {base : List Nat} {F : FSt} {u : Backend.St} {i : Nat} (h : Entry (T := T) (lineSeg name xs) 0 base F u i)
    (hj : u.jump = none) (ht : u.trap = false) :
    ∃ F', Through T.P (fun X => Seen b u X ∧ X.seg = F.seg) F F' ∧ At T base F' { age (age (age (opsEff b u))) with pc := retP pb u.pc } (i + 3) ∧
      Idle base F' { age (age (age (opsEff b u))) with pc := retP pb u.pc } := by
  obtain ⟨F', h1, h2⟩ := line_through M hb h hj ht
  exact ⟨F', h1, h2⟩

/-! ## The two routines of a program that gets a message -/

/-- The op of the text for a straight op. -/
def lineOf (b : List Op) : List SOp := b.filterMap (encOp id [])

/-- `rattle_complete` without its return. -/
def completeLine : List Op := completeCode.take 3

def completeAux : Aux := ⟨completeSym, lineSeg completeSym (lineOf completeLine), completeEff, Seen completeLine⟩

theorem complete_lineB : lineB [] completeLine (lineOf completeLine) = true := by kernel_rfl

seal writeWord readWord in
theorem completeAux_ok : AuxOk completeAux where
  ker k := k.sym_ne_of (by rfl) (by rfl)
  pc _ _ := rfl
  keeps _ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  run {_ _ _} M {_ _ u _} h hf hj ht := by
    have e : age (age (age (opsEff completeLine u))) = completeEff u := by
      have hp := h.pend
      obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap, lc⟩ := u
      simp only at hp hf; subst hp hf
      rfl
    have := line_ok M complete_lineB h hj ht
    rw [e] at this; exact this

/-- **What a state within `rattle_complete` tells the M4**: `F` is the machine at the routine's first bundle, `h` the half-word address of the reply. If `answer` is the
request in `X`, and was not at the call, then `value` and `status` are written, and all other memory is that of the call. -/
theorem told_state {T : Txt} {base : List Nat} {F : FSt} {u : Backend.St} {i : Nat} (e : Entry (T := T) completeAux.sg 0 base F u i) (hf : u.flagsP = none)
    {h : Nat} (hh : (F.m.a[0]!).toNat = h) (he : h % 2 = 0) (hb : h + 6 ≤ 2 ^ 31) (hold : readWord (halfAt F.m) (h + 4) ≠ F.m.g[0]!) {X : FSt} (hX : completeAux.way u X)
    (hnew : readWord (halfAt X.m) (h + 4) = F.m.g[0]!) :
    readWord (halfAt X.m) h = F.m.g[2]! ∧ readWord (halfAt X.m) (h + 2) = F.m.g[1]! ∧ ∀ x, x < h ∨ h + 6 ≤ x → halfAt X.m x = halfAt F.m x := by
  have g0 : F.m.g[0]! = u.g (wr 0) := e.data.regs.g 0
  have g1 : F.m.g[1]! = u.g (wr 1) := e.data.regs.g 1
  have g2 : F.m.g[2]! = u.g (wr 2) := e.data.regs.g 2
  have a0 : F.m.a[0]! = u.a 0 := e.data.regs.a 0
  have hp := e.pend
  have hm := e.data.half
  have hk : ∀ k, k ≤ 3 → (opsEff (completeLine.take k) u).mem = replyAfter u.mem (u.a 0).toNat (u.g (wr 0)) (u.g (wr 1)) (u.g (wr 2)) k := by
    obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap, lc⟩ := u
    simp only at hp hf; subst hp hf
    intro k hk
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
  obtain ⟨k, k1, k2⟩ := hX
  rw [a0] at hh
  rw [hh] at hk
  rw [hm, g0] at hold
  rw [g0, k2, hk k k1] at hnew
  rw [hm, g1, g2, k2, hk k k1]
  exact answer_last u.mem h he hb _ _ _ _ hold hnew

/-- **What the M4 may conclude, bundle by bundle on `Machine/Full.lean`** (`complete_told` for the text that runs). `F` is the machine at the
first bundle of `rattle_complete`, called from the program, `h` the half-word address of the reply. The routine returns, to `F'`. Every state that the machine
reaches from `F` comes after the return, or: if `answer` is the request there, and was not at the call, then `value` and `status` are written, and all
other memory is that of the call. -/
theorem told_full {pb : PProg} {I : Image} (M : Img T pb I) {base : List Nat} {F : FSt} {u : Backend.St} {i : Nat}
    (e : Entry (T := T) completeAux.sg 0 base F u i) (hf : u.flagsP = none) (hj : u.jump = none) (ht : u.trap = false)
    {h : Nat} (hh : (F.m.a[0]!).toNat = h) (he : h % 2 = 0) (hb : h + 6 ≤ 2 ^ 31) (hold : readWord (halfAt F.m) (h + 4) ≠ F.m.g[0]!) :
    ∃ F', Reach T.P F F' ∧ F'.seg = 0 ∧ F'.m.pc = i + 3 ∧ halfAt F'.m = replyAfter (halfAt F.m) h (F.m.g[0]!) (F.m.g[1]!) (F.m.g[2]!) 3 ∧
      ∀ X, Reach T.P F X → Reach T.P F' X ∨ (readWord (halfAt X.m) (h + 4) = F.m.g[0]! →
        readWord (halfAt X.m) h = F.m.g[2]! ∧ readWord (halfAt X.m) (h + 2) = F.m.g[1]! ∧ ∀ x, x < h ∨ h + 6 ≤ x → halfAt X.m x = halfAt F.m x) := by
  have g0 : F.m.g[0]! = u.g (wr 0) := e.data.regs.g 0
  have g1 : F.m.g[1]! = u.g (wr 1) := e.data.regs.g 1
  have g2 : F.m.g[2]! = u.g (wr 2) := e.data.regs.g 2
  have a0 : F.m.a[0]! = u.a 0 := e.data.regs.a 0
  have hp := e.pend
  have hm := e.data.half
  obtain ⟨F', r, at_, -⟩ := line_through M complete_lineB e hj ht
  have hk : ∀ k, k ≤ 3 → (opsEff (completeLine.take k) u).mem = replyAfter u.mem (u.a 0).toNat (u.g (wr 0)) (u.g (wr 1)) (u.g (wr 2)) k := by
    obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap, lc⟩ := u
    simp only at hp hf; subst hp hf
    intro k hk
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
  have told := fun (X : FSt) (hX : completeAux.way u X) => told_state e hf hh he hb hold hX
  rw [hm, g0, g1, g2] at told ⊢
  rw [hm, g0] at hold
  rw [a0] at hh
  rw [hh] at hk
  refine ⟨F', r.reach, at_.seg, at_.pc, ?_, fun X hX => ?_⟩
  · rw [at_.data.half]
    show (age (age (age (opsEff completeLine u)))).mem = _
    rw [age_mem, age_mem, age_mem]
    exact hk 3 (Nat.le_refl 3)
  · exact (r.all hX).symm.imp id fun hX hnew => told X hX.1 hnew

/-- `panicReply` without its return. -/
def panicLine (p : EntryCalls.Place) : List Op := (panicReply p).take 8

def replyAux (p : EntryCalls.Place) : Aux := ⟨panicSym, lineSeg panicSym (lineOf (panicLine p)), panicEff p, Seen (panicLine p)⟩

theorem panic_lineB (p : EntryCalls.Place) : lineB [] (panicLine p) (lineOf (panicLine p)) = true := by
  have hi : ∀ w : Word, immIs (im w) w = true := fun w => by simp [immIs, im]
  simp [panicLine, panicReply, lineOf, encOp, lineB, straight, matchL, okX, clashFree, agePd, aft, lateOf, hi, rg]

seal writeWord readWord in
theorem replyAux_ok (p : EntryCalls.Place) : AuxOk (replyAux p) where
  ker := sym_ne
  pc _ _ := rfl
  keeps _ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  run {_ _ _} M {_ _ u _} h hf hj ht := by
    have e : age (age (age (opsEff (panicLine p) u))) = panicEff p u := by
      have hp := h.pend
      obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap, lc⟩ := u
      simp only at hp hf; subst hp hf
      unfold panicEff panicLine panicReply panicMem
      generalize repAt p = R
      generalize msgAt p = M
      let g1 := upd g (wr 0) M
      let g4 := upd g1 (wr 0) R
      let v := readWord mem ((M.toNat + 0) % 2 ^ 31)
      let g6 := upd (upd g4 (wr 1) v) (wr 2) 3#32
      let a2 := upd a 0 M
      let a5 := upd a2 0 R
      let m7 := writeWord mem ((R.toNat + 2) % 2 ^ 31) 3#32
      let S := fun g a mem pending => (⟨g, a, mem, flags, none, pending, pc, jump, sp, rs, trap, lc⟩ : Backend.St)
      have h1 : stepB (S g a mem []) [.mvi (wr 0) M] = S g1 a mem [] := rfl
      have h2 : stepB (S g1 a mem []) [.toA 0 (wr 0)] = S g1 a2 mem [] := rfl
      have h3 : stepB (S g1 a2 mem []) [.ld (wr 1) 0 0] = S g1 a2 mem [(wr 1, v, 3)] := rfl
      have h4 : stepB (S g1 a2 mem [(wr 1, v, 3)]) [.mvi (wr 0) R] = S g4 a2 mem [(wr 1, v, 2)] := rfl
      have h5 : stepB (S g4 a2 mem [(wr 1, v, 2)]) [.toA 0 (wr 0)] = S g4 a5 mem [(wr 1, v, 1)] := rfl
      have h6 : stepB (S g4 a5 mem [(wr 1, v, 1)]) [.mvi (wr 2) 3#32] = S g6 a5 mem [] := rfl
      have h7 : stepB (S g6 a5 mem []) [.st 0 2 (wr 2)] = S g6 a5 m7 [] := rfl
      have h8 : stepB (S g6 a5 m7 []) [.st 0 4 (wr 1)] = S g6 a5 (writeWord m7 ((R.toNat + 4) % 2 ^ 31) v) [] := rfl
      show age (age (age (stepB (stepB (stepB (stepB (stepB (stepB (stepB (stepB (S g a mem []) _) _) _) _) _) _) _) _))) = _
      rw [h1, h2, h3, h4, h5, h6, h7, h8]
      rfl
    have := line_ok M (panic_lineB p) h hj ht
    rw [e] at this; exact this

omit [Vspa.Backend.Own] in
seal writeWord readWord in
/-- After `k` ops of `panicLine`: nothing written, then `status`, then `answer`. -/
theorem panicLine_mem (p : EntryCalls.Place) (hr : (repAt p).toNat + 6 ≤ 2 ^ 31) (hm : (msgAt p).toNat < 2 ^ 31) (u : Backend.St) (hp : u.pending = []) (hf : u.flagsP = none) (k : Nat) (hk : k ≤ 8) :
    (opsEff ((panicLine p).take k) u).mem = u.mem ∨
    (opsEff ((panicLine p).take k) u).mem = writeWord u.mem ((repAt p).toNat + 2) 3#32 ∨
    (opsEff ((panicLine p).take k) u).mem = writeWord (writeWord u.mem ((repAt p).toNat + 2) 3#32) ((repAt p).toNat + 4) (readWord u.mem (msgAt p).toNat) := by
  have r2 : ((repAt p).toNat + 2) % 2 ^ 31 = (repAt p).toNat + 2 := Nat.mod_eq_of_lt (by omega)
  have r4 : ((repAt p).toNat + 4) % 2 ^ 31 = (repAt p).toNat + 4 := Nat.mod_eq_of_lt (by omega)
  have r0 : ((msgAt p).toNat + 0) % 2 ^ 31 = (msgAt p).toNat := Nat.mod_eq_of_lt (by omega)
  rw [← r2, ← r4, ← r0]
  obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap, lc⟩ := u
  simp only at hp hf; subst hp hf
  match k, hk with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inl rfl
  | 2, _ => exact .inl rfl
  | 3, _ => exact .inl rfl
  | 4, _ => exact .inl rfl
  | 5, _ => exact .inl rfl
  | 6, _ => exact .inl rfl
  | 7, _ => exact .inr (.inl rfl)
  | 8, _ => exact .inr (.inr rfl)

open Vspa.Backend.Mir in
/-- **The same for the `rattle_panic` of such a program** (`told_state`): if `answer` is the first word of the message in `X`, and was not at the call, then `status`
is 3, and all other memory but `answer` is that of the call. `value` is not written: a reply with the status 3 has none. -/
theorem told_panic {T : Txt} {base : List Nat} {F : FSt} {u : Backend.St} {i : Nat} (p : EntryCalls.Place) (hr : (repAt p).toNat + 6 ≤ 2 ^ 31)
    (hm : (msgAt p).toNat < 2 ^ 31) (e : Entry (T := T) (replyAux p).sg 0 base F u i)
    (hf : u.flagsP = none) (hold : readWord (halfAt F.m) ((repAt p).toNat + 4) ≠ readWord (halfAt F.m) (msgAt p).toNat) {X : FSt} (hX : (replyAux p).way u X)
    (hnew : readWord (halfAt X.m) ((repAt p).toNat + 4) = readWord (halfAt F.m) (msgAt p).toNat) :
    readWord (halfAt X.m) ((repAt p).toNat + 2) = 3#32 ∧
      ∀ x, x < (repAt p).toNat + 2 - (repAt p).toNat % 2 ∨ (repAt p).toNat + 6 ≤ x → halfAt X.m x = halfAt F.m x := by
  obtain ⟨k, k1, k2⟩ := hX
  rw [e.data.half] at hold hnew ⊢
  rw [k2] at hnew ⊢
  rcases panicLine_mem p hr hm u e.pend hf k k1 with h | h | h <;> rw [h] at hnew ⊢
  · exact absurd hnew hold
  · exact absurd ((readWord_writeWord_ne _ _ _ _ (by omega)).symm.trans hnew) hold
  · exact ⟨(readWord_writeWord_ne _ _ _ _ (by omega)).trans (readWord_writeWord _ _ _),
      fun x hx => (writeWord_other _ _ x _ (by omega)).trans (writeWord_other _ _ x _ (by omega))⟩

/-- The two of them, in the order of the segments. -/
def messageAux (p : EntryCalls.Place) : List Aux := [replyAux p, completeAux]

theorem messageAux_ok (p : EntryCalls.Place) : AuxsOk (messageAux p) where
  ok a ha := by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact replyAux_ok p
    · rw [List.mem_singleton.mp ha]; exact completeAux_ok
  inj a ha b hb h := by
    have hne : panicSym ≠ completeSym := by decide
    rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
    · rfl
    · rw [List.mem_singleton.mp hb] at h; exact absurd h hne
    · rw [List.mem_singleton.mp ha] at h; exact absurd h.symm hne
    · rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]

end Vspa.Pack.FullRun
