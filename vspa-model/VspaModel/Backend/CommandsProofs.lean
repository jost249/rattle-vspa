/-
Proofs for the command layer (`Backend.Commands`, docs/BACKEND.md).

* Frame lemmas for any straight-line code: what an op list leaves alone (registers it does not
  write, memory without stores, `sp` without `sp` moves, the return stack, `pc`, jumps).
* `into_ok`: the code of a word leaves its value in `g k`, keeps `g0`…`g(k−1)` and `g8`–`g11`,
  memory, `sp` and the address registers other than `a10`, and ends `Quiet`.
* `cmd_ok`: the code of a command changes memory exactly as `Cmd.eval` says.
-/
import VspaModel.Backend.Commands

namespace Vspa.Backend

set_option linter.unusedSimpArgs false

/-! ## What straight-line code leaves alone -/

/-- No jump, call or return. -/
def Op.straight : Op → Bool
  | .jmp _ | .jmpc _ _ | .jsr _ | .rts | .jmpR _ | .jsrExt _ | .setLoop _ | .loopEnd _ => false
  | _ => true

/-- The `g` register an op writes (now or later). -/
def Op.dst : Op → Option G
  | .mv d _ | .mvi d _ | .alu _ d _ _ | .alui _ d _ _ | .not d _ | .mvc _ d _ | .fromA d _
  | .ld d _ _ | .ldh d _ _ | .fromSp d | .ldSp d _ | .mvLabel d _
  | .mvci _ d _ | .aluc _ _ d _ _ | .aluci _ _ d _ _ | .aluT _ d _ | .ldhs d _ _ | .ldhSp d _ | .ldhsSp d _ | .mvSym d _ _
  | .ldPost d _ _ | .ldhPost d _ _ | .ldhsPost d _ _ | .ldx d _ _ | .ldx2 d _ _ | .ldhx d _ _ | .ldhsx d _ _ => some d
  | _ => none

def Op.dstA : Op → Option A
  | .toA d _ | .mvA d _ | .mvSymA d _ _
  | .ldPost _ d _ | .ldhPost _ d _ | .ldhsPost _ d _ | .stPost d _ _ | .sthPost d _ _ => some d
  | _ => none

def Op.stores : Op → Bool
  | .st _ _ _ | .sth _ _ _ | .stSp _ _ | .stSpUp _ _ | .sthSp _ _ | .stSpA _ _
  | .stPost _ _ _ | .sthPost _ _ _ | .sthx _ _ _ | .stx2 _ _ _ => true
  | _ => false

def Op.movesSp : Op → Bool
  | .addSp _ | .subSp _ | .toSp _ => true
  | _ => false

/-- No write of `r` in flight. -/
def NoPend (r : G) (s : St) : Prop := ∀ e ∈ s.pending, e.1 ≠ r

/-- The fields no straight-line op changes. -/
structure Keeps (s t : St) : Prop where
  rs : t.rs = s.rs
  pc : t.pc = s.pc
  jump : t.jump = s.jump
  trap : t.trap = s.trap
  lc : t.lc = s.lc

theorem Keeps.refl (s : St) : Keeps s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Keeps.trans {s t u : St} (h1 : Keeps s t) (h2 : Keeps t u) : Keeps s u :=
  ⟨h2.rs.trans h1.rs, h2.pc.trans h1.pc, h2.jump.trans h1.jump, h2.trap.trans h1.trap, h2.lc.trans h1.lc⟩

theorem age_fields (s : St) :
    (age s).mem = s.mem ∧ (age s).sp = s.sp ∧ (age s).a = s.a ∧ Keeps s (age s) := by
  simp only [age]; split <;> (try split) <;> exact ⟨by simp, by simp, by simp, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

theorem foldl_land (l : List (G × Word × Nat)) (g0 : G → Word) (r : G) (h : ∀ e ∈ l, e.1 ≠ r) :
    (l.foldl (fun g (x : G × Word × Nat) => match x with | (r', v, _) => upd g r' v) g0) r = g0 r := by
  induction l generalizing g0 with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨r', v, w⟩ := e
    simp only [List.foldl_cons]
    rw [ih _ (fun e he => h e (List.mem_cons_of_mem _ he))]
    have : r' ≠ r := h _ List.mem_cons_self
    simp [upd, Ne.symm this]

theorem age_g (s : St) (r : G) (h : NoPend r s) : (age s).g r = s.g r := by
  simp only [age]
  first
  | exact foldl_land _ _ _ (fun e he => h e (List.mem_filter.mp he).1)
  | split <;> (try split) <;>
    exact foldl_land _ _ _ (fun e he => h e (List.mem_filter.mp he).1)

theorem age_nopend (s : St) (r : G) (h : NoPend r s) : NoPend r (age s) := by
  intro e he
  simp only [age, List.mem_map, List.mem_filter] at he
  obtain ⟨e', ⟨he', _⟩, rfl⟩ := he
  exact h e' he'

theorem write_fields (t : St) (d : G) (v : Word) (lat : Nat) :
    (t.write d v lat).mem = t.mem ∧ (t.write d v lat).sp = t.sp ∧ (t.write d v lat).a = t.a ∧
    Keeps t (t.write d v lat) ∧ (t.write d v lat).flagsP = t.flagsP := by
  unfold St.write; split <;> exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem write_g (t : St) (d r : G) (v : Word) (lat : Nat) (hr : d ≠ r) (h : NoPend r t) :
    (t.write d v lat).g r = t.g r ∧ NoPend r (t.write d v lat) := by
  unfold St.write
  split
  · exact ⟨by simp [upd, Ne.symm hr], h⟩
  · refine ⟨rfl, ?_⟩
    intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact h e he
    · exact hr

theorem step_keeps (s : St) (op : Op) (h : op.straight) : Keeps s (step s op) := by
  have ha := (age_fields s).2.2.2
  cases op <;> simp [Op.straight] at h <;> simp only [step, exec] <;>
    (try split) <;>
    first
    | exact ha
    | exact ha.trans (write_fields _ _ _ _).2.2.2.1
    | exact ⟨ha.rs, ha.pc, ha.jump, ha.trap, ha.lc⟩

theorem step_mem (s : St) (op : Op) (h : op.stores = false) (h' : op.straight) :
    (step s op).mem = s.mem := by
  have ha := (age_fields s).1
  cases op <;> simp [Op.stores, Op.straight] at h h' <;> simp only [step, exec] <;>
    (try split) <;>
    first
    | exact ha
    | exact (write_fields _ _ _ _).1.trans ha

theorem step_sp (s : St) (op : Op) (h : op.movesSp = false) (h' : op.straight) :
    (step s op).sp = s.sp := by
  have ha := (age_fields s).2.1
  cases op <;> simp [Op.movesSp, Op.straight] at h h' <;> simp only [step, exec] <;>
    (try split) <;>
    first
    | exact ha
    | exact (write_fields _ _ _ _).2.1.trans ha

theorem step_a (s : St) (op : Op) (x : A) (h : op.dstA ≠ some x) (h' : op.straight) :
    (step s op).a x = s.a x := by
  have ha := (age_fields s).2.2.1
  cases op <;> simp [Op.dstA, Op.straight] at h h' <;> simp only [step, exec] <;>
    (try split) <;>
    first
    | exact congrFun ha x
    | exact congrFun ((write_fields _ _ _ _).2.2.1.trans ha) x
    | simp [upd, Ne.symm h, ha]

theorem step_g (s : St) (op : Op) (r : G) (h : op.dst ≠ some r) (h' : op.straight)
    (hp : NoPend r s) : (step s op).g r = s.g r ∧ NoPend r (step s op) := by
  have hg := age_g s r hp
  have hn := age_nopend s r hp
  cases op <;> simp [Op.dst, Op.straight] at h h' <;> simp only [step, exec] <;>
    (try split) <;>
    first
    | exact ⟨hg, hn⟩
    | exact ⟨(write_g _ _ _ _ _ h hn).1.trans hg, (write_g _ _ _ _ _ h hn).2⟩

/-! ## The same for op lists -/

theorem runOps_append (a b : List Op) (s : St) : runOps (a ++ b) s = runOps b (runOps a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op ops ih => exact ih _

theorem runOps_keeps (ops : List Op) (s : St) (h : ∀ op ∈ ops, op.straight) :
    Keeps s (runOps ops s) := by
  induction ops generalizing s with
  | nil => exact Keeps.refl s
  | cons op ops ih =>
    exact (step_keeps s op (h op List.mem_cons_self)).trans
      (ih _ (fun o ho => h o (List.mem_cons_of_mem _ ho)))

theorem runOps_mem (ops : List Op) (s : St) (h : ∀ op ∈ ops, op.straight ∧ op.stores = false) :
    (runOps ops s).mem = s.mem := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    have h0 := h op List.mem_cons_self
    exact (ih _ (fun o ho => h o (List.mem_cons_of_mem _ ho))).trans (step_mem s op h0.2 h0.1)

theorem runOps_sp (ops : List Op) (s : St) (h : ∀ op ∈ ops, op.straight ∧ op.movesSp = false) :
    (runOps ops s).sp = s.sp := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    have h0 := h op List.mem_cons_self
    exact (ih _ (fun o ho => h o (List.mem_cons_of_mem _ ho))).trans (step_sp s op h0.2 h0.1)

theorem runOps_a (ops : List Op) (s : St) (x : A)
    (h : ∀ op ∈ ops, op.straight ∧ op.dstA ≠ some x) : (runOps ops s).a x = s.a x := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    have h0 := h op List.mem_cons_self
    exact (ih _ (fun o ho => h o (List.mem_cons_of_mem _ ho))).trans (step_a s op x h0.2 h0.1)

theorem runOps_g (ops : List Op) (s : St) (r : G)
    (h : ∀ op ∈ ops, op.straight ∧ op.dst ≠ some r) (hp : NoPend r s) :
    (runOps ops s).g r = s.g r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    have h0 := h op List.mem_cons_self
    have hs := step_g s op r h0.2 h0.1 hp
    exact (ih _ (fun o ho => h o (List.mem_cons_of_mem _ ho)) hs.2).trans hs.1

theorem quiet_nopend {s : St} (h : s.Quiet) (r : G) : NoPend r s := by
  intro e he; rw [h.1] at he; simp at he

/-! ## What the code of a word touches -/

/-- A straight op that stores nothing, leaves `sp`, writes at most `a10` and a `g` register in
`[lo, hi)`. -/
def OpIn (lo hi : Nat) (op : Op) : Prop :=
  op.straight ∧ op.stores = false ∧ op.movesSp = false ∧ (∀ x, op.dstA = some x → x = ta) ∧
    (∀ r, op.dst = some r → lo ≤ r.val ∧ r.val < hi)

/-- The ops of a selected sequence: straight, no store, no `sp` move, writing only `ta'` and
`d`/`tmp`. -/
def SelIn (ta' : A) (d tmp : G) (op : Op) : Prop :=
  op.straight ∧ op.stores = false ∧ op.movesSp = false ∧ (∀ x, op.dstA = some x → x = ta') ∧
    (∀ r, op.dst = some r → r = d ∨ r = tmp)

theorem selLoad_in (w : Width) (d p tmp : G) (ta' : A) :
    ∀ op ∈ selLoad w d p tmp ta', SelIn ta' d tmp op := by
  cases w <;> simp [selLoad, selAddress, nops, SelIn, Op.straight, Op.stores, Op.movesSp,
    Op.dstA, Op.dst]

theorem selUnary_in (op' : Unary) (d x tmp : G) (ta' : A) :
    ∀ op ∈ selUnary op' d x, SelIn ta' d tmp op := by
  cases op' with
  | zeroExtend w => cases w <;> simp [selUnary, SelIn, Op.straight, Op.stores, Op.movesSp, Op.dstA, Op.dst]
  | signExtendFrom w => cases w <;> simp [selUnary, SelIn, Op.straight, Op.stores, Op.movesSp, Op.dstA, Op.dst]

theorem selBinary_in (op' : Binary) (d x y tmp : G) (ta' : A) :
    ∀ op ∈ selBinary op' d x y tmp, SelIn ta' d tmp op := by
  cases op' <;> simp [selBinary, selTest, nops, SelIn, Op.straight, Op.stores, Op.movesSp,
    Op.dstA, Op.dst]

theorem wr_val (k : Nat) (h : k < 12) : (wr k).val = k := Nat.mod_eq_of_lt h

theorem Expr.need_pos (e : Expr) : 1 ≤ e.need := by
  induction e <;> simp [Expr.need] <;> omega

theorem sel_opIn {ta' : A} {d tmp : G} {op : Op} (lo hi : Nat) (h : SelIn ta' d tmp op)
    (hta : ta' = ta) (hd : lo ≤ d.val ∧ d.val < hi) (ht : lo ≤ tmp.val ∧ tmp.val < hi) :
    OpIn lo hi op := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, fun x hx => (h4 x hx).trans hta, fun r hr => ?_⟩
  rcases h5 r hr with rfl | rfl <;> assumption

theorem opIn_mono {lo hi lo' hi' : Nat} {op : Op} (h : OpIn lo hi op) (h1 : lo' ≤ lo)
    (h2 : hi ≤ hi') : OpIn lo' hi' op := by
  obtain ⟨a, b, c, d, e⟩ := h
  exact ⟨a, b, c, d, fun r hr => ⟨by have := (e r hr).1; omega, by have := (e r hr).2; omega⟩⟩

/-- A word that `ld/st [sp-k]` reach directly is a frame word, 32-bit aligned, near the top. -/
theorem Expr.spWord_some {a : Expr} {h : Nat} (e : a.spWord = some h) :
    ∃ off, a = .frame off ∧ off % 4 = 0 ∧ h = off / 2 ∧ off / 2 ≤ spMax := by
  cases a with
  | frame off =>
    simp only [Expr.spWord] at e
    split at e
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      simp only [Option.some.injEq] at e
      exact ⟨off, rfl, hc.1, e.symm, hc.2⟩
    · simp at e
  | _ => simp [Expr.spWord] at e

theorem Expr.spAccess_some {w : Width} {a : Expr} {h : Nat} (e : Expr.spAccess w a = some h) :
    w = .bits32 ∧ ∃ off, a = .frame off ∧ off % 4 = 0 ∧ h = off / 2 ∧ off / 2 ≤ spMax := by
  unfold Expr.spAccess at e
  cases w with
  | bits32 => exact ⟨rfl, Expr.spWord_some e⟩
  | bits8 => rw [if_neg (by decide)] at e; cases e
  | bits16 => rw [if_neg (by decide)] at e; cases e

/-- **`[sp-k]` is the frame word.** With `SpOk sp`, the half-word that `ld/st [sp-k]` reach is
the one at the address `2·sp − 2k` that the general code computes (with wrap-around). -/
theorem spWord_half (sp : Word) (off : Nat) (hs : SpOk sp) (h4 : off % 4 = 0)
    (hm : off / 2 ≤ spMax) :
    ((sp <<< 1) - BitVec.ofNat 32 off).toNat / 2 = sp.toNat - off / 2 := by
  obtain ⟨h1, h2⟩ := hs
  simp only [spMax] at h1 hm
  have hsl : (sp <<< 1).toNat = 2 * sp.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_sub, hsl, BitVec.toNat_ofNat]
  omega

theorem ldSp_in (k h : Nat) (hk : k < 12) (n : Nat) :
    ∀ op ∈ Op.ldSp (wr k) h :: nops n, OpIn k (k + 1) op := by
  intro op hop
  simp only [nops, List.mem_cons, List.mem_replicate] at hop
  rcases hop with rfl | ⟨-, rfl⟩
  · refine ⟨by simp [Op.straight], by simp [Op.stores], by simp [Op.movesSp],
      fun x hx => by simp [Op.dstA] at hx, fun r hr => ?_⟩
    simp only [Op.dst, Option.some.injEq] at hr; subst hr; rw [wr_val k hk]; omega
  · simp [OpIn, Op.straight, Op.stores, Op.movesSp, Op.dstA, Op.dst]

theorem into_in (e : Expr) (k : Nat) (h : k + e.need ≤ 12) :
    ∀ op ∈ into e k, OpIn k (k + e.need) op := by
  induction e generalizing k with
  | number v =>
    simp [into, OpIn, Op.straight, Op.stores, Op.movesSp, Op.dstA, Op.dst, Expr.need] at h ⊢
    rw [wr_val k (by omega)]; omega
  | frame off =>
    simp [into, OpIn, Op.straight, Op.stores, Op.movesSp, Op.dstA, Op.dst, Expr.need] at h ⊢
    rw [wr_val k (by omega)]; omega
  | load w a ih =>
    simp only [Expr.need] at h
    intro op hop
    cases hs : Expr.spAccess w a with
    | some hh =>
      simp only [into, hs] at hop
      exact opIn_mono (ldSp_in k _ (by omega) 3 op hop) (Nat.le_refl _) (by simp [Expr.need]; omega)
    | none =>
    simp only [into, hs, List.mem_append] at hop
    rcases hop with hop | hop
    · exact opIn_mono (ih k (by omega) op hop) (Nat.le_refl _) (by simp [Expr.need]; omega)
    · exact sel_opIn _ _ (selLoad_in w _ _ _ _ op hop) rfl
        (by rw [wr_val k (by omega)]; simp [Expr.need]; omega)
        (by rw [wr_val (k + 1) (by omega)]; simp [Expr.need]; omega)
  | unary o a ih =>
    simp only [Expr.need] at h
    intro op hop
    simp only [into, List.mem_append] at hop
    rcases hop with hop | hop
    · exact ih k h op hop
    · exact sel_opIn _ _ (selUnary_in o _ _ (wr k) ta op hop) rfl
        (by rw [wr_val k (by have := a.need_pos; omega)]; have := a.need_pos; simp [Expr.need]; omega)
        (by rw [wr_val k (by have := a.need_pos; omega)]; have := a.need_pos; simp [Expr.need]; omega)
  | binary o a b iha ihb =>
    simp only [Expr.need] at h
    intro op hop
    simp only [into, List.mem_append] at hop
    rcases hop with (hop | hop) | hop
    · exact opIn_mono (iha k (by omega) op hop) (Nat.le_refl _) (by simp [Expr.need]; omega)
    · exact opIn_mono (ihb (k + 1) (by omega) op hop) (by omega) (by simp [Expr.need]; omega)
    · exact sel_opIn _ _ (selBinary_in o _ _ _ _ ta op hop) rfl
        (by rw [wr_val k (by omega)]; simp [Expr.need]; omega)
        (by rw [wr_val (k + 2) (by omega)]; simp [Expr.need]; omega)

/-! ## The code of a word -/

theorem selLoad_quiet (w : Width) (d p tmp : G) (ta' : A) (s : St) (hq : s.Quiet) :
    (runOps (selLoad w d p tmp ta') s).Quiet := by
  obtain ⟨hp, hf⟩ := hq
  cases w <;> simp [St.Quiet, selLoad, selAddress, nops, runOps, step, exec, age, St.write, hp, hf,
    Alu.latency]

theorem selUnary_quiet (op : Unary) (d x : G) (s : St) (hq : s.Quiet) :
    (runOps (selUnary op d x) s).Quiet := by
  obtain ⟨hp, hf⟩ := hq
  cases op with
  | zeroExtend w => cases w <;> simp [St.Quiet, selUnary, runOps, step, exec, age, St.write, hp, hf, Alu.latency]
  | signExtendFrom w => cases w <;> simp [St.Quiet, selUnary, runOps, step, exec, age, St.write, hp, hf, Alu.latency]

/-- What the code of a word leaves alone (from `into_in`). -/
theorem into_frame (e : Expr) (k : Nat) (hk : k + e.need ≤ 12) (s : St) (hq : s.Quiet) :
    let t := runOps (into e k) s
    (∀ j : G, (j.val < k ∨ k + e.need ≤ j.val) → t.g j = s.g j) ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      (∀ x, x ≠ ta → t.a x = s.a x) ∧ Keeps s t := by
  have hin := into_in e k hk
  refine ⟨fun j hj => ?_, ?_, ?_, fun x hx => ?_, ?_⟩
  · refine runOps_g _ _ _ (fun op hop => ⟨(hin op hop).1, fun hd => ?_⟩) (quiet_nopend hq j)
    have := (hin op hop).2.2.2.2 j hd; omega
  · exact runOps_mem _ _ (fun op hop => ⟨(hin op hop).1, (hin op hop).2.1⟩)
  · exact runOps_sp _ _ (fun op hop => ⟨(hin op hop).1, (hin op hop).2.2.1⟩)
  · exact runOps_a _ _ _ (fun op hop => ⟨(hin op hop).1, fun hd => hx ((hin op hop).2.2.2.1 x hd)⟩)
  · exact runOps_keeps _ _ (fun op hop => (hin op hop).1)

theorem into_ok (e : Expr) (k : Nat) (hk : k + e.need ≤ 12) (s : St) (hq : s.Quiet)
    (hsp : SpOk s.sp) (v : Word) (hv : e.eval s.sp s.mem = some v) :
    (runOps (into e k) s).g (wr k) = v ∧ (runOps (into e k) s).Quiet := by
  induction e generalizing k s v with
  | number w =>
    obtain ⟨hp, hf⟩ := hq
    simp [Expr.eval] at hv; subst hv
    simp [St.Quiet, into, runOps, step, exec, age, St.write, upd, hp, hf]
  | frame off =>
    obtain ⟨hp, hf⟩ := hq
    simp [Expr.eval] at hv; subst hv
    simp [St.Quiet, into, runOps, step, exec, age, St.write, upd, hp, hf, Alu.eval, Alu.latency]
  | load w a ih =>
    simp only [Expr.need] at hk
    simp only [Expr.eval, Option.map_eq_some_iff] at hv
    obtain ⟨p, hp, rfl⟩ := hv
    cases hs : Expr.spAccess w a with
    | some hh =>
      obtain ⟨rfl, off, rfl, h4, rfl, hm⟩ := Expr.spAccess_some hs
      simp only [into, hs]
      simp only [Expr.eval, Option.some.injEq] at hp; subst hp
      obtain ⟨hq1, hq2⟩ := hq
      refine ⟨?_, ?_⟩
      · simp [nops, runOps, step, exec, age, St.write, upd, hq1, hq2, loadValue]
        congr 1
        obtain ⟨h1, h2⟩ := hsp; simp only [spMax] at h1 hm
        rw [Nat.shiftLeft_eq]; omega
      · simp [St.Quiet, nops, runOps, step, exec, age, St.write, hq1, hq2]
    | none =>
    obtain ⟨hva, hqa⟩ := ih k (by omega) s hq hsp p hp
    have hfa := into_frame a k (by omega) s hq
    simp only [into, hs, runOps_append]
    refine ⟨?_, selLoad_quiet _ _ _ _ _ _ hqa⟩
    have hne : wr (k + 1) ≠ wr k := by
      intro h; have := congrArg Fin.val h; rw [wr_val _ (by omega), wr_val _ (by omega)] at this; omega
    cases w with
    | bits8 =>
      rw [load8_ok _ _ _ _ _ hqa hne hne, hva, hfa.2.1]; rfl
    | bits16 =>
      rw [load16_ok _ _ _ _ _ hqa, hva, hfa.2.1]; rfl
    | bits32 =>
      rw [load32_ok _ _ _ _ _ hqa, hva, hfa.2.1]; rfl
  | unary o a ih =>
    simp only [Expr.need] at hk
    simp only [Expr.eval, Option.map_eq_some_iff] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    obtain ⟨hva, hqa⟩ := ih k hk s hq hsp x hx
    simp only [into, runOps_append]
    exact ⟨by rw [unary_ok _ _ _ _ hqa, hva], selUnary_quiet _ _ _ _ hqa⟩
  | binary o a b iha ihb =>
    simp only [Expr.need] at hk
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨x, hx, y, hy, hv⟩ := hv
    split at hv
    case isFalse => simp at hv
    case isTrue hc =>
    simp only [Option.some.injEq] at hv; subst hv
    obtain ⟨hva, hqa⟩ := iha k (by omega) s hq hsp x hx
    have hfa := into_frame a k (by omega) s hq
    let s1 := runOps (into a k) s
    have hy1 : b.eval s1.sp s1.mem = some y := by rw [hfa.2.2.1, hfa.2.1]; exact hy
    obtain ⟨hvb, hqb⟩ := ihb (k + 1) (by omega) s1 hqa (by rw [hfa.2.2.1]; exact hsp) y hy1
    have hfb := into_frame b (k + 1) (by omega) s1 hqa
    have hk1 : (runOps (into b (k + 1)) s1).g (wr k) = x := by
      rw [hfb.1 (wr k) (Or.inl (by rw [wr_val _ (by omega)]; omega))]; exact hva
    simp only [into, runOps_append]
    have hne : wr (k + 2) ≠ wr k := by
      intro h; have := congrArg Fin.val h; rw [wr_val _ (by omega), wr_val _ (by omega)] at this; omega
    have hcan : CanApply o ((runOps (into b (k + 1)) s1).g (wr (k + 1))) := by
      rw [hvb]; cases o <;> simp_all [canApplyB, CanApply]
    refine ⟨?_, (binary_quiet _ _ _ _ _ _ hqb).1⟩
    rw [binary_ok _ _ _ _ _ _ hqb hne hne hcan, hk1, hvb]

/-! ## The code of a command -/

/-- An op of command code: straight, no `sp` move, writes at most `a10` and `g` below `hi`. -/
def CmdOpIn (hi : Nat) (op : Op) : Prop :=
  op.straight ∧ op.movesSp = false ∧ (∀ x, op.dstA = some x → x = ta) ∧
    (∀ r, op.dst = some r → r.val < hi)

theorem selStore_in (w : Width) (p v t t2 t3 : G) (ta' : A) :
    ∀ op ∈ selStore w p v t t2 t3 ta', op.straight ∧ op.movesSp = false ∧
      (∀ x, op.dstA = some x → x = ta') ∧ (∀ r, op.dst = some r → r = t ∨ r = t2 ∨ r = t3) := by
  cases w <;> simp [selStore, selAddress, Op.straight, Op.movesSp, Op.dstA, Op.dst]

theorem selStore_quiet (w : Width) (p v t t2 t3 : G) (ta' : A) (s : St) (hq : s.Quiet) :
    (runOps (selStore w p v t t2 t3 ta') s).Quiet := by
  obtain ⟨hp, hf⟩ := hq
  cases w <;> simp [St.Quiet, selStore, selAddress, runOps, step, exec, age, St.write, hp, hf,
    Alu.latency]

theorem cmd_in (c : Cmd) (hc : c.need ≤ 12) : ∀ op ∈ cmdCode c, CmdOpIn c.need op := by
  induction c with
  | skip => simp [cmdCode]
  | seq a b iha ihb =>
    simp only [Cmd.need] at hc
    intro op hop
    simp only [cmdCode, List.mem_append] at hop
    rcases hop with hop | hop
    · obtain ⟨h1, h2, h3, h4⟩ := iha (by omega) op hop
      exact ⟨h1, h2, h3, fun r hr => by have := h4 r hr; simp [Cmd.need]; omega⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ihb (by omega) op hop
      exact ⟨h1, h2, h3, fun r hr => by have := h4 r hr; simp [Cmd.need]; omega⟩
  | store w to v =>
    simp only [Cmd.need] at hc
    intro op hop
    cases hs : Expr.spAccess w to with
    | some hh =>
      simp only [cmdCode, hs, List.mem_append, List.mem_singleton] at hop
      rcases hop with hop | rfl
      · obtain ⟨h1, -, h3, h4, h5⟩ := into_in v 1 (by omega) op hop
        exact ⟨h1, h3, h4, fun r hr => by have := (h5 r hr).2; simp [Cmd.need]; omega⟩
      · simp [CmdOpIn, Op.straight, Op.movesSp, Op.dstA, Op.dst]
    | none =>
    simp only [cmdCode, hs, List.mem_append] at hop
    rcases hop with (hop | hop) | hop
    · obtain ⟨h1, -, h3, h4, h5⟩ := into_in to 0 (by omega) op hop
      exact ⟨h1, h3, h4, fun r hr => by have := (h5 r hr).2; simp [Cmd.need]; omega⟩
    · obtain ⟨h1, -, h3, h4, h5⟩ := into_in v 1 (by omega) op hop
      exact ⟨h1, h3, h4, fun r hr => by have := (h5 r hr).2; simp [Cmd.need]; omega⟩
    · obtain ⟨h1, h3, h4, h5⟩ := selStore_in w _ _ _ _ _ ta op hop
      refine ⟨h1, h3, h4, fun r hr => ?_⟩
      have : r.val < 5 := by
        rcases h5 r hr with rfl | rfl | rfl <;> simp [wr] <;> decide
      simp [Cmd.need]; omega

/-- What the code of a command leaves alone. -/
theorem cmd_frame (c : Cmd) (hc : c.need ≤ 12) (s : St) (hq : s.Quiet) :
    let t := runOps (cmdCode c) s
    (∀ j : G, c.need ≤ j.val → t.g j = s.g j) ∧ t.sp = s.sp ∧
      (∀ x, x ≠ ta → t.a x = s.a x) ∧ Keeps s t := by
  have hin := cmd_in c hc
  refine ⟨fun j hj => ?_, ?_, fun x hx => ?_, ?_⟩
  · refine runOps_g _ _ _ (fun op hop => ⟨(hin op hop).1, fun hd => ?_⟩) (quiet_nopend hq j)
    have := (hin op hop).2.2.2 j hd; omega
  · exact runOps_sp _ _ (fun op hop => ⟨(hin op hop).1, (hin op hop).2.1⟩)
  · exact runOps_a _ _ _ (fun op hop => ⟨(hin op hop).1, fun hd => hx ((hin op hop).2.2.1 x hd)⟩)
  · exact runOps_keeps _ _ (fun op hop => (hin op hop).1)

theorem wr_ne (i j : Nat) (hi : i < 12) (hj : j < 12) (h : i ≠ j) : wr i ≠ wr j := by
  intro e; have := congrArg Fin.val e; rw [wr_val _ hi, wr_val _ hj] at this; exact h this

theorem cmd_ok (c : Cmd) (hc : c.need ≤ 12) (s : St) (hq : s.Quiet) (hsp : SpOk s.sp)
    (m' : Nat → Half) (h : c.eval s.sp s.mem = some m') :
    (runOps (cmdCode c) s).mem = m' ∧ (runOps (cmdCode c) s).Quiet := by
  induction c generalizing s m' with
  | skip => simp [Cmd.eval] at h; subst h; exact ⟨rfl, hq⟩
  | seq a b iha ihb =>
    simp only [Cmd.need] at hc
    simp only [Cmd.eval, Option.bind_eq_some_iff] at h
    obtain ⟨m1, h1, h2⟩ := h
    obtain ⟨hm1, hq1⟩ := iha (by omega) s hq hsp m1 h1
    have hsp1 := (cmd_frame a (by omega) s hq).2.1
    simp only [cmdCode, runOps_append]
    exact ihb (by omega) _ hq1 (by rw [hsp1]; exact hsp) m' (by rw [hsp1, hm1]; exact h2)
  | store w to v =>
    simp only [Cmd.need] at hc
    simp only [Cmd.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, x, hx, h⟩ := h
    simp only [Option.some.injEq] at h; subst h
    cases hs : Expr.spAccess w to with
    | some hh =>
      obtain ⟨rfl, off, rfl, h4, rfl, hm⟩ := Expr.spAccess_some hs
      simp only [cmdCode, hs]
      simp only [Expr.eval, Option.some.injEq] at hp; subst hp
      obtain ⟨hv1, hq1⟩ := into_ok v 1 (by omega) s hq hsp x hx
      have hf1 := into_frame v 1 (by omega) s hq
      simp only [runOps_append]
      obtain ⟨a1, a2⟩ := hq1
      refine ⟨?_, ?_⟩
      · simp [runOps, step, exec, age, a1, a2, hv1, hf1.2.1, hf1.2.2.1, storeEffect]
        congr 1
        obtain ⟨h1, h2⟩ := hsp; simp only [spMax] at h1 hm
        rw [Nat.shiftLeft_eq]; omega
      · simp [St.Quiet, runOps, step, exec, age, a1, a2]
    | none =>
    obtain ⟨hv0, hq0⟩ := into_ok to 0 (by omega) s hq hsp p hp
    have hf0 := into_frame to 0 (by omega) s hq
    let s1 := runOps (into to 0) s
    have hx1 : v.eval s1.sp s1.mem = some x := by rw [hf0.2.2.1, hf0.2.1]; exact hx
    obtain ⟨hv1, hq1⟩ := into_ok v 1 (by omega) s1 hq0 (by rw [hf0.2.2.1]; exact hsp) x hx1
    have hf1 := into_frame v 1 (by omega) s1 hq0
    have hp1 : (runOps (into v 1) s1).g (wr 0) = p := by
      rw [hf1.1 (wr 0) (Or.inl (by simp [wr]))]; exact hv0
    have hm1 : (runOps (into v 1) s1).mem = s.mem := hf1.2.1.trans hf0.2.1
    simp only [cmdCode, hs, runOps_append]
    refine ⟨?_, selStore_quiet _ _ _ _ _ _ _ _ hq1⟩
    cases w with
    | bits8 =>
      rw [store8_ok _ _ _ _ _ _ _ hq1 (wr_ne 2 0 (by omega) (by omega) (by omega))
        (wr_ne 2 1 (by omega) (by omega) (by omega)) (wr_ne 3 1 (by omega) (by omega) (by omega))
        (wr_ne 4 1 (by omega) (by omega) (by omega)) (wr_ne 2 3 (by omega) (by omega) (by omega))
        (wr_ne 2 4 (by omega) (by omega) (by omega)) (wr_ne 3 4 (by omega) (by omega) (by omega)),
        hp1, hv1, hm1]
      rfl
    | bits16 =>
      show (runOps (selStore .bits16 (wr 0) (wr 1) (wr 2) (wr 2) (wr 2) ta) _).mem = _
      rw [store16_ok _ _ _ _ _ hq1 (wr_ne 2 1 (by omega) (by omega) (by omega)), hp1, hv1, hm1]
      rfl
    | bits32 =>
      show (runOps (selStore .bits32 (wr 0) (wr 1) (wr 2) (wr 2) (wr 2) ta) _).mem = _
      rw [store32_ok _ _ _ _ _ hq1 (wr_ne 2 1 (by omega) (by omega) (by omega)), hp1, hv1, hm1]
      rfl

/-! ## Running placed code: straight segments, `jsr`, `rts` -/

theorem age_quiet (s : St) (h : s.Quiet) : age s = s := by
  obtain ⟨hp, hf⟩ := h
  cases s; simp_all [age]

theorem step_pc (s : St) (op : Op) (q : Nat) (h : op.straight) :
    step { s with pc := q } op = { step s op with pc := q } := by
  cases op <;> simp [Op.straight] at h <;> simp [step, exec, age, St.write, St.addr, St.idx] <;>
    (try split) <;> (try split) <;> simp_all

theorem runOps_pc (ops : List Op) (s : St) (q : Nat) (h : ∀ op ∈ ops, op.straight) :
    runOps ops { s with pc := q } = { runOps ops s with pc := q } := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [runOps]
    rw [step_pc _ _ _ (h op List.mem_cons_self)]
    exact ih _ (fun o ho => h o (List.mem_cons_of_mem _ ho))

theorem with_jump_none (s : St) (h : s.jump = none) : { s with jump := none } = s := by
  cases s; simp_all

/-- One step of `run`, outside the delay ops of a jump. -/
theorem run_one (prog : Array Op) (s : St) (op : Op) (m : Nat) (ht : s.trap = false)
    (h0 : prog[s.pc]? = some op) (hj : s.jump = none) (hb : badJump prog s op = false) :
    run prog (m + 1) s = run prog m (advance (step s op)) := by
  rw [run]
  simp only [ht, Bool.false_eq_true, if_false, h0, hj, hb]
  cases s; simp_all

/-- A straight segment placed at `pc` runs like `runOps`. -/
theorem run_seg (prog : Array Op) (ops : List Op) (pc : Nat)
    (hprog : ∀ i (h : i < ops.length), prog[pc + i]? = some ops[i])
    (hs : ∀ op ∈ ops, op.straight) (s : St) (hpc : s.pc = pc) (hj : s.jump = none)
    (ht : s.trap = false) (f : Nat) :
    run prog (ops.length + f) s = run prog f { runOps ops s with pc := pc + ops.length } := by
  induction ops generalizing s pc with
  | nil => simp only [List.length_nil, Nat.zero_add, runOps, Nat.add_zero]; cases s; simp_all
  | cons op ops ih =>
    have h0 : prog[s.pc]? = some op := by
      have := hprog 0 (by simp); rw [List.getElem_cons_zero] at this; rw [hpc]; exact this
    have hst := hs op List.mem_cons_self
    have hk := step_keeps s op hst
    rw [show (op :: ops).length + f = (ops.length + f) + 1 by simp; omega, run_one prog s op _ ht h0 hj
      (by cases op <;> first | rfl | (simp [Op.straight] at hst))]
    have hadv : advance (step s op) = { step s op with pc := pc + 1 } := by
      simp [advance, hk.jump, hj, hk.pc, hpc]
    rw [hadv, ih (pc + 1)
      (fun i hi => by
        have := hprog (i + 1) (by simp; omega)
        rw [List.getElem_cons_succ] at this
        rw [Nat.add_assoc, Nat.add_comm 1 i]; exact this)
      (fun o ho => hs o (List.mem_cons_of_mem _ ho)) _ rfl (by simp [hk.jump, hj])
      (by simp [hk.trap, ht])]
    rw [runOps_pc _ _ _ (fun o ho => hs o (List.mem_cons_of_mem _ ho))]
    show run prog f { runOps ops (step s op) with pc := pc + 1 + ops.length } =
      run prog f { runOps ops (step s op) with pc := pc + (ops.length + 1) }
    rw [show pc + 1 + ops.length = pc + (ops.length + 1) by omega]

/-- `jsr` and its two delay ops, from a quiet state. -/
theorem run_jsr (prog : Array Op) (s : St) (c tgt f : Nat) (hc : s.pc = c)
    (h0 : prog[c]? = some (.jsr tgt)) (h1 : prog[c + 1]? = some .nop) (h2 : prog[c + 2]? = some .nop)
    (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false) (hd : s.rs.length < 16) :
    run prog (f + 3) s = run prog f { s with pc := tgt, rs := (c + 3) :: s.rs } := by
  obtain ⟨hp, hf⟩ := hq
  obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap⟩ := s
  simp only at hc hp hf hj ht hd; subst hc hp hf hj ht
  simp [run, advance, step, exec, age, hd, h0, h1, h2]

/-- `rts` and its two delay ops, from a quiet state. -/
theorem run_rts (prog : Array Op) (s : St) (c ret f : Nat) (rest : List Nat) (hc : s.pc = c)
    (h0 : prog[c]? = some .rts) (h1 : prog[c + 1]? = some .nop) (h2 : prog[c + 2]? = some .nop)
    (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false) (hr : s.rs = ret :: rest) :
    run prog (f + 3) s = run prog f { s with pc := ret, rs := rest } := by
  obtain ⟨hp, hf⟩ := hq
  obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap⟩ := s
  simp only at hc hp hf hj ht hr; subst hc hp hf hj ht hr
  simp [run, advance, step, exec, age, h0, h1, h2]

/-! ## Entry, exit and a whole call -/

theorem storeParams_run (n : Nat) (t : St) (hq : t.Quiet) :
    runOps (storeParams n) t = { t with mem := paramMem t.mem t.sp t.g n } := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [storeParams, runOps_append, ih]
    have hq' : ({ t with mem := paramMem t.mem t.sp t.g n } : St).Quiet := hq
    simp [runOps, step, exec, age_quiet _ hq', paramMem]

theorem storeLink_run (b : Bool) (t : St) (hq : t.Quiet) :
    runOps (storeLink b) t =
      { t with mem := (if b then writeWord t.mem (t.sp.toNat - linkHalf) (t.g linkReg) else t.mem) } := by
  cases b <;> simp [storeLink, runOps, step, exec, age_quiet _ hq]

theorem prologue_run (l : Link) (f : Frame) (s : St) (hq : s.Quiet) (sp' : Word)
    (hsp : sp' = s.sp + BitVec.ofNat 32 f.size) (hlt : sp'.toNat < 2 ^ 19) :
    runOps (prologue l f) s =
      { s with sp := sp', mem := entryMem (savesLink l f) s.mem sp' s.g f.params } := by
  subst hsp
  let s1 : St := { s with sp := s.sp + BitVec.ofNat 32 f.size }
  have hq1 : s1.Quiet := hq
  have h1 : runOps [.addSp f.size] s = s1 := by simp [s1, runOps, step, exec, age_quiet _ hq, cutSp_of hlt]
  have hp : prologue l f = [.addSp f.size] ++ storeParams f.params ++ storeLink (savesLink l f) :=
    rfl
  rw [hp, runOps_append, runOps_append, h1, storeParams_run _ _ hq1]
  let s2 : St := { s1 with mem := paramMem s1.mem s1.sp s1.g f.params }
  have hq2 : s2.Quiet := hq
  rw [show ({ s1 with mem := paramMem s1.mem s1.sp s1.g f.params } : St) = s2 from rfl,
    storeLink_run _ _ hq2]
  cases savesLink l f <;> rfl

theorem readWord_writeWord (m : Nat → Half) (h : Nat) (v : Word) :
    readWord (writeWord m h v) h = v := by
  simp only [readWord, writeWord, updMem]
  simp only [show ¬ (h - h % 2 + 1 = h - h % 2) by omega, if_false, if_true]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c : i < 16 <;> simp [c]
  rw [decide_eq_true (by omega), Bool.true_and, show 16 + (i - 16) = i by omega]

/-- The straight part of a function: everything but the return and its delay ops. -/
def segment (l : Link) (fr : Frame) (body : Cmd) (result : Expr) : List Op :=
  prologue l fr ++ cmdCode body ++ exitOps l fr result

theorem function_eq (l : Link) (fr : Frame) (body : Cmd) (result : Expr) :
    function l fr body result = segment l fr body result ++ returnOps l := by
  simp [function, epilogue, segment]

theorem segment_straight (l : Link) (fr : Frame) (body : Cmd) (result : Expr)
    (hb : body.need ≤ 12) (hr : result.need ≤ 12) :
    ∀ op ∈ segment l fr body result, op.straight := by
  have hsp : ∀ n, ∀ op ∈ storeParams n, op.straight := by
    intro n; induction n with
    | zero => simp [storeParams]
    | succ n ih =>
      intro op hop; simp only [storeParams, List.mem_append, List.mem_singleton] at hop
      rcases hop with hop | rfl
      · exact ih op hop
      · rfl
  have hpro : ∀ op ∈ prologue l fr, op.straight := by
    intro op hop
    simp only [prologue, List.cons_append, List.mem_cons, List.mem_append] at hop
    rcases hop with rfl | hop | hop
    · rfl
    · exact hsp _ op hop
    · cases h : savesLink l fr <;> simp [storeLink, h] at hop; subst hop; rfl
  have htail : ∀ op ∈ exitTail l fr, op.straight := by
    cases l <;> by_cases h : fr.leaf = true <;> simp [exitTail, h, Op.straight, linkReg]
  intro op hop
  simp only [segment, exitOps, List.mem_append] at hop
  rcases hop with (hop | hop) | hop | hop
  · exact hpro op hop
  · exact (cmd_in body hb op hop).1
  · exact (into_in result 0 (by omega) op hop).1
  · exact htail op hop

/-- **The callee.** From a quiet state on entry (frame top `s.sp`), the straight part of a
function stores the parameters (and the link, if kept in the frame), runs the body, computes the
result into `g0`, gives the frame back and, with the soft linkage, has the link in `g7`: reloaded,
or in a leaf never written (its code then needs at most 7 registers). -/
theorem segment_ok (l : Link) (fr : Frame) (body : Cmd) (result : Expr)
    (hb : body.need ≤ 8) (hr : result.need ≤ 8)
    (hleaf : l = .soft → fr.leaf = true → body.need ≤ 7 ∧ result.need ≤ 7) (s : St) (hq : s.Quiet) (hs0 : s.sp.toNat < 2 ^ 19)
    (hsp : SpOk (s.sp + BitVec.ofNat 32 fr.size)) (m1 : Nat → Half) (v : Word)
    (hbody : body.eval (s.sp + BitVec.ofNat 32 fr.size)
      (entryMem (savesLink l fr) s.mem (s.sp + BitVec.ofNat 32 fr.size) s.g fr.params) = some m1)
    (hres : result.eval (s.sp + BitVec.ofNat 32 fr.size) m1 = some v) :
    let E := runOps (segment l fr body result) s
    E.g (wr 0) = v ∧ (∀ j : G, 8 ≤ j.val → E.g j = s.g j) ∧ (∀ x, x ≠ ta → E.a x = s.a x) ∧
      E.mem = m1 ∧ E.sp = s.sp ∧ E.Quiet ∧ Keeps s E ∧
      (l = .soft → E.g linkReg = if fr.leaf then s.g linkReg
        else readWord m1 ((s.sp + BitVec.ofNat 32 fr.size).toNat - linkHalf)) := by
  intro E
  let sp' := s.sp + BitVec.ofNat 32 fr.size
  let P := runOps (prologue l fr) s
  have hP : P = { s with sp := sp', mem := entryMem (savesLink l fr) s.mem sp' s.g fr.params } :=
    prologue_run l fr s hq sp' rfl hsp.2
  have hqP : P.Quiet := by rw [hP]; exact hq
  obtain ⟨hmB, hqB⟩ := cmd_ok body (by omega) P hqP (by rw [hP]; exact hsp) m1
    (by rw [hP]; exact hbody)
  have hfB := cmd_frame body (by omega) P hqP
  let B := runOps (cmdCode body) P
  have hBsp : B.sp = sp' := by rw [hfB.2.1, hP]
  obtain ⟨hvR, hqR⟩ := into_ok result 0 (by omega) B hqB (by rw [hBsp]; exact hsp) v
    (by rw [hBsp, hmB]; exact hres)
  have hfR := into_frame result 0 (by omega) B hqB
  let R := runOps (into result 0) B
  have hstr := segment_straight l fr body result (by omega) (by omega)
  have hE : E = runOps (exitTail l fr) R := by
    show runOps (prologue l fr ++ cmdCode body ++ (into result 0 ++ _)) s = _
    simp only [runOps_append]; rfl
  have hRg' : ∀ j : G, body.need ≤ j.val → result.need ≤ j.val → R.g j = s.g j := by
    intro j hj1 hj2
    show (runOps (into result 0) B).g j = s.g j
    rw [hfR.1 j (Or.inr (by omega)), hfB.1 j (by omega)]
    show P.g j = s.g j; rw [hP]
  have hRg : ∀ j : G, 8 ≤ j.val → R.g j = s.g j := fun j hj => hRg' j (by omega) (by omega)
  have hRa : ∀ x, x ≠ ta → R.a x = s.a x := by
    intro x hx
    show (runOps (into result 0) B).a x = s.a x
    rw [hfR.2.2.2.1 x hx, hfB.2.2.1 x hx]
    show P.a x = s.a x; rw [hP]
  have hRm : R.mem = m1 := hfR.2.1.trans hmB
  have hRsp : R.sp = sp' := hfR.2.2.1.trans hBsp
  have hkeep : Keeps s E := runOps_keeps _ _ hstr
  have hvR' : R.g (wr 0) = v := hvR
  have hqR' : R.Quiet := hqR
  clear_value R
  have hRq := hqR'
  obtain ⟨hp, hf⟩ := hqR'
  have hsp0 : R.sp - BitVec.ofNat 32 fr.size = s.sp := by rw [hRsp]; exact BitVec.add_sub_cancel _ _
  have hct : cutSp (R.sp - BitVec.ofNat 32 fr.size) = R.sp - BitVec.ofNat 32 fr.size := cutSp_of (by rw [hsp0]; omega)
  cases l with
  | hw =>
    let E' : St := { R with sp := R.sp - BitVec.ofNat 32 fr.size }
    have hE' : E = E' := by rw [hE]; simp [E', exitTail, runOps, step, exec, age_quiet R hRq, hct]
    rw [hE']
    exact ⟨hvR', hRg, hRa, hRm, hsp0, ⟨hp, hf⟩, hE' ▸ hkeep, fun h => by cases h⟩
  | soft =>
    cases hlf : fr.leaf with
    | true =>
      let E' : St := { R with sp := R.sp - BitVec.ofNat 32 fr.size }
      have hE' : E = E' := by
        rw [hE]; simp [E', exitTail, hlf, runOps, step, exec, age_quiet R hRq, hct]
      rw [hE']
      obtain ⟨h1, h2⟩ := hleaf rfl hlf
      exact ⟨hvR', hRg, hRa, hRm, hsp0, ⟨hp, hf⟩, hE' ▸ hkeep,
        fun _ => by
          rw [if_pos rfl]
          exact hRg' linkReg (Nat.le_trans h1 (Nat.le_refl 7)) (Nat.le_trans h2 (Nat.le_refl 7))⟩
    | false =>
    let lv := readWord R.mem (R.sp.toNat - linkHalf)
    let E' : St := { R with g := upd R.g linkReg lv, sp := R.sp - BitVec.ofNat 32 fr.size }
    have hE' : E = E' := by
      rw [hE]
      simp [E', lv, exitTail, hlf, runOps, step, exec, age, St.write, upd, hp, hf, hct]
    have h7 : ∀ j : G, j ≠ linkReg → E'.g j = R.g j := by
      intro j hj; simp [E', upd, hj]
    rw [hE']
    refine ⟨?_, fun j hj => ?_, hRa, hRm, hsp0, ⟨hp, hf⟩, hE' ▸ hkeep, fun _ => ?_⟩
    · rw [h7 _ (by simp [wr, linkReg])]; exact hvR'
    · rw [h7 _ (by intro e; rw [e] at hj; exact absurd hj (by decide))]; exact hRg j hj
    · simp [E', upd, lv, hRm, hRsp, sp']

/-- `jmp t` and its two delay ops, from a quiet state. -/
theorem run_jmp (prog : Array Op) (s : St) (c tgt f : Nat) (hc : s.pc = c)
    (h0 : prog[c]? = some (.jmp tgt)) (h1 : prog[c + 1]? = some .nop)
    (h2 : prog[c + 2]? = some .nop) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false) :
    run prog (f + 3) s = run prog f { s with pc := tgt } := by
  obtain ⟨hp, hf⟩ := hq
  obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap⟩ := s
  simp only at hc hp hf hj ht; subst hc hp hf hj ht
  simp [run, advance, step, exec, age, h0, h1, h2]

/-- `jmp gR` and its two delay ops, from a quiet state. -/
theorem run_jmpR (prog : Array Op) (s : St) (c f : Nat) (r : G) (hc : s.pc = c)
    (h0 : prog[c]? = some (.jmpR r)) (h1 : prog[c + 1]? = some .nop)
    (h2 : prog[c + 2]? = some .nop) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hra : retOk prog (s.g r).toNat = true) :
    run prog (f + 3) s = run prog f { s with pc := (s.g r).toNat } := by
  obtain ⟨hp, hf⟩ := hq
  obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap⟩ := s
  simp only at hc hp hf hj ht; subst hc hp hf hj ht
  simp only at hra
  simp [run, advance, step, exec, age, h0, h1, h2, hra]

/-- Where the ops of a placed list sit. -/
def Placed (prog : Array Op) (at_ : Nat) (ops : List Op) : Prop :=
  ∀ i (h : i < ops.length), prog[at_ + i]? = some ops[i]

theorem Placed.left {prog : Array Op} {at_ : Nat} {a b : List Op} (h : Placed prog at_ (a ++ b)) :
    Placed prog at_ a := fun i hi => by
  have := h i (by simp; omega); rw [List.getElem_append_left hi] at this; exact this

theorem Placed.right {prog : Array Op} {at_ : Nat} {a b : List Op} (h : Placed prog at_ (a ++ b)) :
    Placed prog (at_ + a.length) b := fun i hi => by
  have := h (a.length + i) (by simp; omega)
  rw [List.getElem_append_right (by omega)] at this
  simp only [Nat.add_sub_cancel_left] at this
  rw [Nat.add_assoc]; exact this

/-- A soft call's return address is one `jmp gR` may go to. -/
theorem retOk_call {prog : Array Op} {c F : Nat} (h : Placed prog c (callOps .soft c F)) :
    retOk prog (c + 4) = true := by
  have h0 : prog[c + 4 - 4]? = some (.mvLabel linkReg (c + 4)) := by
    have := h 0 (by simp [callOps]); simpa [callOps] using this
  unfold retOk; rw [h0]; simp

/-- **A call with the soft linkage** (option B, the provisional default). The function
`function .soft fr body result` is placed at op index `F`, `callOps .soft c F` at `c`. From a
quiet state at `c` the run comes back to `c + 4` with the result in `g0`, memory as the entry
stores and the body leave it, and `sp`, the return stack (not used: no hardware return address),
`g8`–`g11` and every address register but `a10` as before. The body must leave the link's word
alone (`hlink`; a body that only stores to its locals and to objects outside the frame does). -/
theorem call_soft_ok (prog : Array Op) (F c f : Nat) (fr : Frame) (body : Cmd) (result : Expr)
    (hb : body.need ≤ 8) (hr : result.need ≤ 8)
    (hF : Placed prog F (function .soft fr body result)) (hC : Placed prog c (callOps .soft c F))
    (hleaf : fr.leaf = true → body.need ≤ 7 ∧ result.need ≤ 7)
    (hc4 : c + 4 < 2 ^ 32)
    (s : St) (hc : s.pc = c) (hq : s.Quiet)
    (hok : SpOk (s.sp + BitVec.ofNat 32 fr.size)) (hs0 : s.sp.toNat < 2 ^ 19) (hj : s.jump = none) (ht : s.trap = false)
    (m1 : Nat → Half) (v : Word)
    (hbody : body.eval (s.sp + BitVec.ofNat 32 fr.size)
      (entryMem (savesLink .soft fr) s.mem (s.sp + BitVec.ofNat 32 fr.size)
        (upd s.g linkReg (BitVec.ofNat 32 (c + 4))) fr.params) = some m1)
    (hlink : fr.leaf = false → readWord m1 ((s.sp + BitVec.ofNat 32 fr.size).toNat - linkHalf) =
      readWord (entryMem true s.mem (s.sp + BitVec.ofNat 32 fr.size)
        (upd s.g linkReg (BitVec.ofNat 32 (c + 4))) fr.params)
        ((s.sp + BitVec.ofNat 32 fr.size).toNat - linkHalf))
    (hres : result.eval (s.sp + BitVec.ofNat 32 fr.size) m1 = some v) :
    ∃ t, run prog ((function .soft fr body result).length + 4 + f) s = run prog f t ∧
      t.pc = c + 4 ∧ t.rs = s.rs ∧ t.sp = s.sp ∧ t.mem = m1 ∧ t.g (wr 0) = v ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ (∀ x, x ≠ ta → t.a x = s.a x) ∧
      t.Quiet ∧ t.jump = none ∧ t.trap = false := by
  have hcode := function_eq .soft fr body result
  let seg := segment .soft fr body result
  have hstr := segment_straight .soft fr body result (by omega) (by omega)
  have hC0 : prog[c]? = some (.mvLabel linkReg (c + 4)) := by
    have := hC 0 (by simp [callOps]); simpa [callOps] using this
  have hC1 : prog[c + 1]? = some (.jmp F) := by
    have := hC 1 (by simp [callOps]); simpa [callOps] using this
  have hC2 : prog[c + 1 + 1]? = some .nop := by
    have := hC 2 (by simp [callOps]); rw [show c + 1 + 1 = c + 2 by omega]; simpa [callOps] using this
  have hC3 : prog[c + 1 + 2]? = some .nop := by
    have := hC 3 (by simp [callOps]); rw [show c + 1 + 2 = c + 3 by omega]; simpa [callOps] using this
  rw [hcode] at hF
  have hFs := hF.left
  have hFr := hF.right
  -- the link, then the jump
  let s1 : St := { s with g := upd s.g linkReg (BitVec.ofNat 32 (c + 4)) }
  have hq1 : s1.Quiet := hq
  have hm : runOps [.mvLabel linkReg (c + 4)] s = s1 := by
    simp [s1, runOps, step, exec, age_quiet _ hq, St.write]
  let s2 : St := { s1 with pc := F }
  have hq2 : s2.Quiet := hq
  obtain ⟨hv0, hg8, ha, hmem, hsp, hqE, hkeep, hl⟩ :=
    segment_ok .soft fr body result hb hr (fun _ => hleaf) s2 hq2 hs0 hok m1 v hbody hres
  let E := runOps seg s2
  have hE7 : (E.g linkReg).toNat = c + 4 := by
    rw [hl rfl]
    cases hlf : fr.leaf
    · rw [if_neg (by simp), hlink hlf]
      simp only [entryMem, if_true]
      rw [readWord_writeWord]; simp [upd, linkReg]; omega
    · rw [if_pos rfl]; simp [s2, s1, upd, linkReg]; omega
  have hlen : (seg ++ returnOps .soft).length = seg.length + 3 := by simp [returnOps]
  refine ⟨{ E with pc := c + 4 }, ?_, rfl, hkeep.rs, hsp, hmem, hv0, fun j hj8 => ?_, ha, hqE,
    by show E.jump = none; rw [hkeep.jump]; exact hj,
    by show E.trap = false; rw [hkeep.trap]; exact ht⟩
  rotate_left
  · show E.g j = s.g j
    rw [hg8 j hj8]
    have : j ≠ linkReg := by intro e; rw [e] at hj8; exact absurd hj8 (by decide)
    simp [s2, s1, upd, this]
  rw [hcode, hlen]
  have ha : run prog (1 + (seg.length + (f + 3) + 3)) s =
      run prog (seg.length + (f + 3) + 3) { s1 with pc := c + 1 } := by
    rw [← hm]
    exact run_seg prog [.mvLabel linkReg (c + 4)] c (fun i hi => by
      simp at hi; subst hi; simpa using hC0) (by simp [Op.straight]) s hc hj ht _
  have hb' : run prog (seg.length + (f + 3) + 3) { s1 with pc := c + 1 } =
      run prog (seg.length + (f + 3)) s2 :=
    run_jmp prog { s1 with pc := c + 1 } (c + 1) F _ rfl hC1 hC2 hC3 hq1
      (by simp [s1, hj]) (by simp [s1, ht])
  have hc' := run_seg prog seg F hFs hstr s2 rfl (by simp [s2, s1, hj]) (by simp [s2, s1, ht]) (f + 3)
  rw [show seg.length + 3 + 4 + f = 1 + (seg.length + (f + 3) + 3) by omega, ha, hb', hc']
  have hR0 : prog[F + seg.length]? = some (.jmpR linkReg) := by simpa [returnOps] using hFr 0 (by simp [returnOps])
  have hR1 : prog[F + seg.length + 1]? = some .nop := by simpa [returnOps, Nat.add_assoc] using hFr 1 (by simp [returnOps])
  have hR2 : prog[F + seg.length + 2]? = some .nop := by simpa [returnOps, Nat.add_assoc] using hFr 2 (by simp [returnOps])
  refine (run_jmpR prog { E with pc := F + seg.length } (F + seg.length) f linkReg rfl hR0 hR1 hR2
    hqE (by show E.jump = none; rw [hkeep.jump]; exact hj)
    (by show E.trap = false; rw [hkeep.trap]; exact ht)
    (by show retOk prog (E.g linkReg).toNat = true; rw [hE7]; exact retOk_call hC)).trans ?_
  show run prog f { E with pc := (E.g linkReg).toNat } = _
  rw [hE7]

/-- **A call with the hardware linkage** (option A): as `call_soft_ok`, with `jsr`/`rts`; it
needs fewer than 16 return addresses in use and leaves the return stack as it was. -/
theorem call_hw_ok (prog : Array Op) (F c f : Nat) (fr : Frame) (body : Cmd) (result : Expr)
    (hb : body.need ≤ 8) (hr : result.need ≤ 8)
    (hF : Placed prog F (function .hw fr body result)) (hC : Placed prog c (callOps .hw c F))
    (s : St) (hc : s.pc = c) (hq : s.Quiet)
    (hok : SpOk (s.sp + BitVec.ofNat 32 fr.size)) (hs0 : s.sp.toNat < 2 ^ 19) (hj : s.jump = none) (ht : s.trap = false)
    (hd : s.rs.length < 16) (m1 : Nat → Half) (v : Word)
    (hbody : body.eval (s.sp + BitVec.ofNat 32 fr.size)
      (entryMem (savesLink .hw fr) s.mem (s.sp + BitVec.ofNat 32 fr.size) s.g fr.params) = some m1)
    (hres : result.eval (s.sp + BitVec.ofNat 32 fr.size) m1 = some v) :
    ∃ t, run prog ((function .hw fr body result).length + 3 + f) s = run prog f t ∧
      t.pc = c + 3 ∧ t.rs = s.rs ∧ t.sp = s.sp ∧ t.mem = m1 ∧ t.g (wr 0) = v ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ (∀ x, x ≠ ta → t.a x = s.a x) ∧
      t.Quiet ∧ t.jump = none ∧ t.trap = false := by
  have hcode := function_eq .hw fr body result
  let seg := segment .hw fr body result
  have hstr := segment_straight .hw fr body result (by omega) (by omega)
  have hC0 : prog[c]? = some (.jsr F) := by
    have := hC 0 (by simp [callOps]); simpa [callOps] using this
  have hC1 : prog[c + 1]? = some .nop := by
    have := hC 1 (by simp [callOps]); simpa [callOps] using this
  have hC2 : prog[c + 2]? = some .nop := by
    have := hC 2 (by simp [callOps]); simpa [callOps] using this
  rw [hcode] at hF
  have hFs := hF.left
  have hFr := hF.right
  let s2 : St := { s with pc := F, rs := (c + 3) :: s.rs }
  have hq2 : s2.Quiet := hq
  obtain ⟨hv0, hg8, ha, hmem, hsp, hqE, hkeep, -⟩ :=
    segment_ok .hw fr body result hb hr (fun h => by cases h) s2 hq2 hs0 hok m1 v hbody hres
  let E := runOps seg s2
  have hlen : (seg ++ returnOps .hw).length = seg.length + 3 := by simp [returnOps]
  refine ⟨{ E with pc := c + 3, rs := s.rs }, ?_, rfl, rfl, hsp, hmem, hv0, hg8, ha, hqE,
    by show E.jump = none; rw [hkeep.jump]; exact hj,
    by show E.trap = false; rw [hkeep.trap]; exact ht⟩
  rw [hcode, hlen, show seg.length + 3 + 3 + f = (seg.length + (f + 3)) + 3 by omega,
    run_jsr prog s c F _ hc hC0 hC1 hC2 hq hj ht hd,
    run_seg prog seg F hFs hstr s2 rfl hj ht (f + 3)]
  have hR0 : prog[F + seg.length]? = some .rts := by simpa [returnOps] using hFr 0 (by simp [returnOps])
  have hR1 : prog[F + seg.length + 1]? = some .nop := by simpa [returnOps, Nat.add_assoc] using hFr 1 (by simp [returnOps])
  have hR2 : prog[F + seg.length + 2]? = some .nop := by simpa [returnOps, Nat.add_assoc] using hFr 2 (by simp [returnOps])
  exact run_rts prog { E with pc := F + seg.length } (F + seg.length) (c + 3) f s.rs rfl hR0 hR1
    hR2 hqE (by show E.jump = none; rw [hkeep.jump]; exact hj)
    (by show E.trap = false; rw [hkeep.trap]; exact ht) (by show E.rs = _; rw [hkeep.rs])

/-! ## Passing arguments -/

/-- Each word evaluates to its value. -/
inductive EvalAll (sp : Word) (m : Nat → Half) : List Expr → List Word → Prop where
  | nil : EvalAll sp m [] []
  | cons {e es v vs} : e.eval sp m = some v → EvalAll sp m es vs → EvalAll sp m (e :: es) (v :: vs)

/-- After `passArgs es k`, argument `i` is in `g (k+i)`; the registers below `k` and from
`hi` up, memory and `sp` are kept, nothing is in flight. -/
theorem passArgs_ok (es : List Expr) (vs : List Word) (k hi : Nat) (hhi : hi ≤ 12) (s : St)
    (hq : s.Quiet) (sp : Word) (m : Nat → Half) (hv : EvalAll sp m es vs) (hsp : s.sp = sp)
    (hok : SpOk sp) (hm : s.mem = m) (hk : ∀ i (h : i < es.length), k + i + es[i].need ≤ hi) :
    let t := runOps (passArgs es k) s
    (∀ i (h : i < vs.length), t.g (wr (k + i)) = vs[i]) ∧ t.Quiet ∧ t.mem = s.mem ∧
      t.sp = s.sp ∧ Keeps s t ∧ (∀ j : G, (j.val < k ∨ hi ≤ j.val) → t.g j = s.g j) ∧
      (∀ x, x ≠ ta → t.a x = s.a x) := by
  induction hv generalizing k s with
  | nil =>
    exact ⟨fun i h => absurd h (by simp), hq, rfl, rfl, Keeps.refl _, fun _ _ => rfl, fun _ _ => rfl⟩
  | @cons e es v vs he hes ih =>
    have hke : k + e.need ≤ hi := by
      have := hk 0 (by simp); rw [List.getElem_cons_zero] at this; omega
    obtain ⟨hv0, hq0⟩ := into_ok e k (by omega) s hq (by rw [hsp]; exact hok) v
      (by rw [hsp, hm]; exact he)
    have hf0 := into_frame e k (by omega) s hq
    let s1 := runOps (into e k) s
    obtain ⟨ia, iq, im, isp, ik, ig, iaa⟩ := ih (k + 1) s1 hq0 (hf0.2.2.1.trans hsp)
      (hf0.2.1.trans hm) (fun i h => by
      have := hk (i + 1) (by simp; omega); rw [List.getElem_cons_succ] at this; omega)
    simp only [passArgs, runOps_append]
    refine ⟨fun i h => ?_, iq, im.trans hf0.2.1, isp.trans hf0.2.2.1, hf0.2.2.2.2.trans ik,
      fun j hj => ?_, fun x hx => (iaa x hx).trans (hf0.2.2.2.1 x hx)⟩
    · cases i with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        have := e.need_pos
        rw [ig (wr k) (Or.inl (by rw [wr_val _ (by omega)]; omega))]; exact hv0
      | succ i =>
        simp only [List.getElem_cons_succ]
        rw [show k + (i + 1) = k + 1 + i by omega]
        exact ia i (by simp at h; omega)
    · rw [ig j (by omega), hf0.1 j (by omega)]

end Vspa.Backend
