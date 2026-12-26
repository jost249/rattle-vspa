/-
Where a run panics, and what is still in place there.

`OvfRun` says that a run reaches the place `ovf` of a failed stack check. `PanRun` says more, if `full` asks for it:
the run may also stand at the code of an `abort`, and what the C entry stub needs to go back to C is as it was
(`Keep8`). `FnRunP` is `FnRun` with that: with `full` a body that ends in `abort` is covered as well.
Without it both are the old statements (`FnRunP.toFnRun`, `FnRun.toP`), so code by `Fn.code`, for which the stronger
one is not proved, can be mixed in as before.
-/
import VspaModel.Backend.RunMem

variable [Vspa.Backend.Outs]

namespace Vspa.Backend.Mir
open Vspa.Backend

/-- Where panics go. -/
structure Pan where
  /-- A failed stack check jumps here. -/
  ovf : Nat
  /-- Are aborts covered, and is `Keep8` claimed? -/
  full : Prop
  /-- The stub's panic exit. -/
  exit : Nat
  /-- The registers from `g8` on that no function has as a home, so that nobody writes them. -/
  free : G → Prop
  free8 : ∀ j, free j → 8 ≤ j.val
  /-- The memory below this half-word is claimed to be kept, -/
  base : Nat
  /-- and with `full` the memory from this one on, the end of the stack. -/
  hi : Nat
  /-- Words outside the stack and the guarded region that a called C routine, by its symbol, may write although its MIR contract does not say so. The
  program's own code does not write them (`StepsIn`). -/
  hid : String → Nat → Prop := fun _ _ => False

/-- Today's statement: only the checks. -/
def Pan.only (ovf : Nat) : Pan := ⟨ovf, False, 0, fun _ => False, fun _ h => h.elim, 0, 0, fun _ _ => False⟩
def Pan.at (o : Pan) (base : Nat) : Pan := { o with base }
/-- Outside the free part of the stack. -/
def Pan.Out (o : Pan) (h : Nat) : Prop := h < o.base ∨ (o.full ∧ o.hi ≤ h)
/-- What stays as it is over the whole run, but for the guarded region. -/
def Pan.Kept (o : Pan) (h : Nat) : Prop := (∀ n, ¬ o.hid n h) ∧ o.Out h
/-- The same with nothing in `hid`: for the program's own code. -/
def Pan.own (o : Pan) : Pan := { o with hid := fun _ _ => False }
/-- `hid` is off the stack from `sp` on, and off `Go`. -/
def Pan.Hid (o : Pan) (Go : Nat → Bool) (lim : Word) (sp : Nat) : Prop := ∀ n h, o.hid n h → (h < sp ∨ lim.toNat ≤ h) ∧ Go h = false

omit [Vspa.Backend.Outs] in
theorem Pan.Hid.up {o : Pan} {Go : Nat → Bool} {lim : Word} {sp sp' : Nat} (h : o.Hid Go lim sp) (hs : sp ≤ sp') : o.Hid Go lim sp' :=
  fun n x hx => ⟨(h n x hx).1.imp (fun q => Nat.lt_of_lt_of_le q hs) id, (h n x hx).2⟩

/-- Where a run may write: in the free stack and in `Gd`, or, without `full`, anywhere. -/
def Pan.In (o : Pan) (Gd : Nat → Bool) (h : Nat) : Prop := o.full → o.Out h → Gd h = true

omit [Vspa.Backend.Outs] in
theorem Pan.In.same {o : Pan} {Gd : Nat → Bool} {m m' : Nat → Half} (h : o.full → ∀ x, o.Out x → Gd x = false → m' x = m x) :
    SameOut (o.In Gd) m m' := fun x hx => by
  simp only [Pan.In, Classical.not_imp, Bool.not_eq_true] at hx
  exact h hx.1 x hx.2.1 hx.2.2

omit [Vspa.Backend.Outs] in
theorem Pan.Out.low {o : Pan} {b b' h : Nat} (hb : b' ≤ b) (q : (o.at b').Out h) : (o.at b).Out h :=
  q.imp (fun q => Nat.lt_of_lt_of_le q hb) id

omit [Vspa.Backend.Outs] in
theorem Pan.Kept.low {o : Pan} {b b' h : Nat} (hb : b' ≤ b) (q : (o.at b').Kept h) : (o.at b).Kept h := ⟨q.1, q.2.low hb⟩

omit [Vspa.Backend.Outs] in
theorem Pan.In.low {o : Pan} {Gd : Nat → Bool} {b b' : Nat} (hb : b' ≤ b) (h : Nat) (q : (o.at b).In Gd h) : (o.at b').In Gd h :=
  fun f w => q f (w.low hb)

omit [Vspa.Backend.Outs] in
theorem Pan.In.guard {o : Pan} {Gd Go : Nat → Bool} (hG : ∀ h, o.Out h → Go h = false → Gd h = false) (h : Nat) (q : o.In Gd h) : o.In Go h :=
  fun f w => Classical.byContradiction fun c => by
    have := hG h w (by simpa using c); rw [q f w] at this; cases this

/-- What code leaves alone on its way to a panic: the return stack, the registers that are no homes (`g8` among them,
where the stub keeps C's `sp`), and memory outside the free stack but for `Gd` and `hid`. -/
structure Keep8 (o : Pan) (Gd : Nat → Bool) (s t : St) : Prop where
  rs : t.rs = s.rs
  g : ∀ j, o.free j → t.g j = s.g j
  mem : ∀ h, o.Kept h → Gd h = false → t.mem h = s.mem h

omit [Vspa.Backend.Outs] in
theorem Keep8.refl (o : Pan) (Gd : Nat → Bool) (s : St) : Keep8 o Gd s s := ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

omit [Vspa.Backend.Outs] in
theorem Keep8.trans {o : Pan} {Gd : Nat → Bool} {s t u : St} (h1 : Keep8 o Gd s t) (h2 : Keep8 o Gd t u) : Keep8 o Gd s u :=
  ⟨h2.rs.trans h1.rs, fun j q => (h2.g j q).trans (h1.g j q), fun h a b => (h2.mem h a b).trans (h1.mem h a b)⟩

omit [Vspa.Backend.Outs] in
theorem Keep8.low {o : Pan} {Gd : Nat → Bool} {b b' : Nat} {s t : St} (h : Keep8 (o.at b) Gd s t) (hb : b' ≤ b) :
    Keep8 (o.at b') Gd s t := ⟨h.rs, h.g, fun x hx => h.mem x (hx.low hb)⟩

/-- The run from `s` panics: it reaches the panic of a failed check or, if `o.full`, that of an `abort`. Both places have
the code `ovfCode`: the call of `rattle_panic`, then the jump to the stub's panic exit.
With `o.full` every step of the run writes in the free stack and `Gd` only (`StepsIn`). -/
def PanRun (prog : Array Op) (ks : List (String × (St → St))) (Gd : Nat → Bool) (o : Pan) (s : St) : Prop :=
  ∃ t, StepsIn (o.In Gd) o.hid prog ks s t ∧ t.jump = none ∧ t.trap = false ∧ (t.pc = o.ovf ∨ (o.full ∧ Placed prog t.pc (ovfCode o.exit))) ∧
    (o.full → t.Quiet ∧ (o.base ≤ t.sp.toNat ∧ t.sp.toNat ≤ o.hi) ∧ Keep8 o Gd s t)

section
variable {prog : Array Op} {ks : List (String × (St → St))} {Gd : Nat → Bool} {o : Pan} {s u : St}

theorem PanRun.preS (h : StepsIn (o.In Gd) o.hid prog ks s u) (hk : o.full → Keep8 o Gd s u) : PanRun prog ks Gd o u → PanRun prog ks Gd o s := by
  rintro ⟨t, hr, hj, ht, hp, hf⟩
  exact ⟨t, h.trans hr, hj, ht, hp, fun f => ⟨(hf f).1, (hf f).2.1, (hk f).trans (hf f).2.2⟩⟩

/-- Another guard, equal outside the free stack. -/
theorem PanRun.guard {Go : Nat → Bool} (hG : ∀ h, o.Out h → Go h = false → Gd h = false) : PanRun prog ks Gd o u → PanRun prog ks Go o u := by
  rintro ⟨t, hr, hj, ht, hp, hf⟩
  exact ⟨t, hr.mono (Pan.In.guard hG), hj, ht, hp, fun f => ⟨(hf f).1, (hf f).2.1, (hf f).2.2.rs, (hf f).2.2.g, fun h a b => (hf f).2.2.mem h a (hG h a.2 b)⟩⟩

theorem PanRun.low {b b' : Nat} (hb : b' ≤ b) : PanRun prog ks Gd (o.at b) u → PanRun prog ks Gd (o.at b') u := by
  rintro ⟨t, hr, hj, ht, hp, hf⟩
  exact ⟨t, hr.mono (Pan.In.low hb), hj, ht, hp, fun f => ⟨(hf f).1, ⟨Nat.le_trans hb (hf f).2.1.1, (hf f).2.1.2⟩, (hf f).2.2.low hb⟩⟩

theorem PanRun.toOvf {ovf b : Nat} : PanRun prog ks Gd ((Pan.only ovf).at b) s → OvfRun prog ks ovf s := by
  rintro ⟨t, hr, hj, ht, hp, -⟩
  exact ⟨t, hr.any, hp.elim id fun h => h.1.elim, hj, ht⟩

theorem OvfRun.toPan {ovf b : Nat} : OvfRun prog ks ovf s → PanRun prog ks Gd ((Pan.only ovf).at b) s := by
  rintro ⟨t, hr, hp, hj, ht⟩
  exact ⟨t, hr.mono fun _ _ h => h.elim, hj, ht, .inl hp, fun h => h.elim⟩
end

/-- The result in `g0`; nothing ends normally with `abort`. -/
def endVal (r : Res) (t : St) : Prop :=
  match r with
  | .ret v => t.g (wr 0) = v
  | .abort => False
  | _ => True

/-- **`FnRun` with the panics.** With `o.full` the body may end in `abort`, and then the run panics.
`Gd` is the guard of the body's run, `Go` what the caller sees changed: for a function with stack arrays `Gd` has those words too. -/
def FnRunA (P : Program) (prog : Array Op) (ks : List (String × (St → St))) (chk : String → Bool)
    (need : String → Nat) (o : Pan) (Gd Go : Nat → Bool) (lim : Word) (F : Nat) (g : Fn)
    (E : St → Nat → (Nat → Word) → Prop) (f : Nat) : Prop :=
  ∀ (s : St) (top : Nat) (e : Nat → Word) (m : Nat → Half) (r : Res) (e1 : Nat → Word) (m1 : Nat → Half),
    s.pc = F → s.Quiet → s.jump = none → s.trap = false → retOk prog (s.g linkReg).toNat = true →
    Room lim s.sp 0 → (chk g.name = false → Room lim s.sp (need g.name)) →
    (∀ h, Gd h = true → s.mem h = m h) →
    spMax ≤ s.sp.toNat → s.sp.toNat % 2 = 0 → 2 * (g.params - 6) ≤ s.sp.toNat → E s top e →
    execG Gd P f top g.body e m = some (r, e1, m1) → (r = .abort ∨ ∃ v, r = .ret v) → (r = .abort → o.full) → o.Hid Go lim s.sp.toNat →
    PanRun prog ks Go (o.at s.sp.toNat) s ∨ ∃ t, StepsIn ((o.at s.sp.toNat).In Go) o.hid prog ks s t ∧
      t.pc = (s.g linkReg).toNat ∧ t.rs = s.rs ∧ t.sp = s.sp ∧ endVal r t ∧
      (∀ h, (o.at s.sp.toNat).Kept h → Go h = false → t.mem h = s.mem h) ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ (∀ x : A, 12 ≤ x.val → t.a x = s.a x) ∧
      t.Quiet ∧ t.jump = none ∧ t.trap = false ∧ (∀ h, Gd h = true → t.mem h = m1 h)

/-- The same with one guard. -/
abbrev FnRunP (P : Program) (prog : Array Op) (ks : List (String × (St → St))) (chk : String → Bool)
    (need : String → Nat) (o : Pan) (Gd : Nat → Bool) (lim : Word) (F : Nat) (g : Fn)
    (E : St → Nat → (Nat → Word) → Prop) (f : Nat) : Prop := FnRunA P prog ks chk need o Gd Gd lim F g E f

section
variable {P : Program} {prog : Array Op} {ks : List (String × (St → St))} {chk : String → Bool} {need : String → Nat}
  {Gd : Nat → Bool} {lim : Word} {F : Nat} {g : Fn} {E : St → Nat → (Nat → Word) → Prop} {f : Nat}

theorem FnRunP.toFnRun {ovf : Nat} (h : FnRunP P prog ks chk need (Pan.only ovf) Gd lim F g E f) :
    FnRun P prog ks chk need ovf Gd lim F g E f :=
  fun s top e m v e1 m1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hE hx =>
    (h s top e m (.ret v) e1 m1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hE hx (.inr ⟨v, rfl⟩) (fun h => Res.noConfusion h) fun _ _ h => h.elim).imp PanRun.toOvf
      fun ⟨t, a1, a2, a3, a4, a5, a6, a7⟩ => ⟨t, a1.any, a2, a3, a4, a5, fun x hx => a6 x ⟨fun _ h => h, .inl hx⟩, a7⟩

theorem FnRun.toP {ovf : Nat} (h : FnRun P prog ks chk need ovf Gd lim F g E f) :
    FnRunP P prog ks chk need (Pan.only ovf) Gd lim F g E f :=
  fun s top e m r e1 m1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hE hx hr hf _ => by
    rcases hr with rfl | ⟨v, rfl⟩
    · exact (hf rfl).elim
    · exact (h s top e m v e1 m1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hE hx).imp OvfRun.toPan
        fun ⟨t, a1, a2, a3, a4, a5, a6, a7⟩ => ⟨t, a1.mono fun _ _ h => h.elim, a2, a3, a4, a5, fun x hx => a6 x (hx.2.resolve_right fun q => q.1), a7⟩

/-- A call of `F`, as `FnRun.called`. -/
theorem FnRunA.called {o : Pan} {Go : Nat → Bool} (h : FnRunA P prog ks chk need o Gd Go lim F g E f)
    (c : Nat) (hC : Placed prog c (callOps .soft c F)) (hc4 : c + 4 < 2 ^ 32)
    (s : St) (hc : s.pc = c) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (top : Nat) (e : Nat → Word) (m : Nat → Half) (r : Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hst : Room lim s.sp 0) (hneed : chk g.name = false → Room lim s.sp (need g.name))
    (hAg : ∀ h, Gd h = true → s.mem h = m h) (hsb : spMax ≤ s.sp.toNat)
    (hev : s.sp.toNat % 2 = 0) (hstk : 2 * (g.params - 6) ≤ s.sp.toNat)
    (hE : E { s with g := upd s.g linkReg (BitVec.ofNat 32 (c + 4)), pc := F } top e)
    (hx : execG Gd P f top g.body e m = some (r, e1, m1)) (hr : r = .abort ∨ ∃ v, r = .ret v) (hf : r = .abort → o.full) (hH : o.Hid Go lim s.sp.toNat) :
    PanRun prog ks Go (o.at s.sp.toNat) s ∨ ∃ t, StepsIn ((o.at s.sp.toNat).In Go) o.hid prog ks s t ∧
      t.pc = c + 4 ∧ t.rs = s.rs ∧ t.sp = s.sp ∧ endVal r t ∧
      (∀ h, (o.at s.sp.toNat).Kept h → Go h = false → t.mem h = s.mem h) ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ (∀ x : A, 12 ≤ x.val → t.a x = s.a x) ∧
      t.Quiet ∧ t.jump = none ∧ t.trap = false ∧ (∀ h, Gd h = true → t.mem h = m1 h) := by
  let S4 : St := { s with g := upd s.g linkReg (BitVec.ofNat 32 (c + 4)), pc := F }
  have hcall := callOps_soft_run prog c F hC s hc hq hj ht
  have hlk : (S4.g linkReg).toNat = c + 4 := by simp [S4, upd]; omega
  have hg8 : ∀ j : G, 8 ≤ j.val → S4.g j = s.g j := fun j hj' => by
    have : j ≠ linkReg := by intro e; rw [e] at hj'; exact absurd hj' (by decide)
    simp [S4, upd, this]
  have hin : StepsIn ((o.at s.sp.toNat).In Go) o.hid prog ks s S4 :=
    .segJump (pre := [.mvLabel linkReg (c + 4)]) (op := .jmp F) hC (by simp [Op.straight]) rfl rfl hc hj ht rfl hcall
  rcases h S4 top e m r e1 m1 rfl hq hj ht (by rw [hlk]; exact retOk_call hC) hst hneed hAg hsb hev hstk hE hx hr hf hH with
    hO | ⟨t, hrun, hpc, hrs, hsp, hv0, hlow, hg, ha, hqt, hjt, htt, hm1⟩
  · exact .inl (PanRun.preS hin (fun _ => ⟨rfl, fun j q => hg8 j (o.free8 j q), fun _ _ _ => rfl⟩) hO)
  exact .inr ⟨t, hin.trans hrun, by rw [hpc, hlk], hrs, hsp, hv0, hlow, fun j hj' => (hg j hj').trans (hg8 j hj'), ha, hqt,
    hjt, htt, hm1⟩
end

end Vspa.Backend.Mir
