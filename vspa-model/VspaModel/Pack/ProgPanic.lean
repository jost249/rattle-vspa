/-
The end-to-end theorem for every run that has an end in the MIR, a panic included (docs/PROOFS.md).

`Prg.packed` (ProgPacked) says of a run whose MIR returns a value that the packed program returns it or reaches the panic. It
says nothing of a MIR run that ends in `abort`, nor of what C sees after a panic. Here both are covered, for a
program whose functions all have homes (`Prg.homed`): `Prg.packed_total`. In every case C gets control back at its return
address, with its `sp` and its `g8` to `g11`, and memory outside the free stack is as before but for the guarded region and
the variables of `rattle_panic`.

What stays a premise: that `execG` has a result at all, so a run that does not end, or that leaves the guarded region, is not
covered; and that `rattle_panic` keeps what `PanicC` says. For the routine that the test and chip images link, `panicCode_ok` proves
it from its three ops.
-/
import VspaModel.Pack.ProgPacked
import VspaModel.Backend.EntryPanic
import VspaModel.Backend.PassLink

variable [Vspa.Backend.Outs]

namespace Vspa.Pack.ProgPacked
open Vspa.Backend Vspa.Backend.Mir Vspa.Pack.BlockRun Vspa.Pack.BlockCheck

namespace Prg

variable {p : Prg}

/-- Every function is compiled with homes. The older driver's code has no theorem for a panic. -/
def homed (p : Prg) : Bool := p.fns.all fun f => (p.alOf f.name).isSome

/-- Where the program's panics go, and what they leave alone. `H`: what a called routine may write unseen. -/
def pan (p : Prg) (lim : Word) (H : String → Nat → Prop) : Pan :=
  { hid := H, ovf := p.ovfAt, full := True, exit := p.panicAt, free := keptFree p.kept, free8 := fun _ h => h.1, base := 0, hi := lim.toNat }

/-- A guard with the entry's stack arrays: in the data memory if these end below the stack limit. -/
theorem small_arr {Go Gd : Nat → Bool} {lim : Word} {T : Nat} (h : p.onData = true → Small Go lim) (hT : p.arr = true → T ≤ 2 * lim.toNat)
    (hGo : ∀ x, Go x = false → Gd x = true → p.arr = true ∧ p.entry.arrAt T x = true) (hh : p.onData = true) : Small Gd lim :=
  ⟨fun x hx => by
    cases hg : Go x with
    | true => exact (h hh).guard x hg
    | false =>
      obtain ⟨h1, h2⟩ := hGo x hg hx
      obtain ⟨-, -, i, -, -, h3⟩ := Fn.arrAt_iff.mp h2
      have := hT h1; have := (h hh).lim; have : Target.dataHalves = 0x4000 := rfl; omega, (h hh).lim⟩

/-- **Every function of the program does what `execG` says of it, or panics as it says**, as `entry_run`. -/
theorem entry_runP {H : String → Nat → Prop} {lim : Word} (h : p.ok lim = true) (hh : p.homed = true) (hlow : lim.toNat < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    {ks : List (String × (Backend.St → Backend.St))} (hFk : ForeignsOkH H ks p.fns) (Gd : Nat → Bool) {Go : Nat → Bool} (hGt : p.onData = true → Small Go lim)
    {T : Nat} (hGo : ∀ x, Go x = false → Gd x = true → p.arr = true ∧ p.entry.arrAt T x = true) (fuel : Nat) :
    FnRunA p.fns (p.ops lim).toArray ks p.chkF p.needAt (p.pan lim H) Gd Go lim (p.fnAt p.entry.name) p.entry
      (fun s top e => p.EntryE Gd lim s top e ∧ (p.arr = true → top = T)) fuel := by
  replace h := ok_P h; simp only [okP, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, -⟩, h7⟩, -⟩, -⟩ := h
  have hcodes : Placed (p.ops lim).toArray (p.ovfAt + 6) (p.fns.flatMap (p.code lim p.ovfAt)) := by
    have := placed_append (pre := p.stub lim ++ ovfCode p.panicAt) (l := p.fns.flatMap (p.code lim p.ovfAt)) (post := [])
    rw [List.append_nil, List.append_assoc, List.length_append, h1] at this
    exact this
  have hmem : p.entry ∈ p.fns := by
    unfold entry
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h4]
    exact List.getElem_mem h4
  have hf : ∀ g ∈ p.fns, _ := fun g hg => by
    have := h3 g hg
    simp only [fnOk, Bool.and_eq_true, Nat.ble_eq] at this
    exact this
  have har : ∀ g ∈ p.fns, ∀ q, p.ar g.name = some q → g.params = q := fun g hg q hq => by
    obtain ⟨⟨⟨-, h⟩, -⟩, -⟩ := hf g hg
    rw [hq] at h; exact Nat.eq_of_beq_eq_true h
  have hsmall : (p.ops lim).toArray.size < 2 ^ 32 := by rw [List.size_toArray]; exact h7
  have hom : ∀ g ∈ p.fns, ∃ al, p.alOf g.name = some al ∧ (∀ j, keptFree p.kept j → ∀ l, al.home l ≠ .reg j) ∧
      HomeFn H (p.ops lim).toArray ks p.fnAt p.panicAt p.ar lim p.ovfAt p.chkF p.needAt al immFit p.arr g :=
    fun g hg => by
      obtain ⟨al, hal⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hh g hg)
      obtain ⟨⟨⟨a1, -⟩, a4⟩, a5⟩ := hf g hg
      have a0 := placed_codes h2 hcodes g hg
      unfold code at a0
      rw [hal] at a0 a1
      exact ⟨al, hal, fun j hj l => keptOf_free (mem_of_lookup hal) (homesOk_spec a1).no8 hj l,
        a0, a1, needAt_of_check a4, Nat.le_trans a5 hfr, hFk g hg⟩
  -- the called functions, at every fuel
  have K : (p.arr = true → T ≤ 2 * lim.toNat) → ∀ f, ∀ g ∈ p.fns, p.ar g.name ≠ none →
      FnFam p.fns (p.ops lim).toArray ks p.chkF p.needAt (p.pan lim H) Gd lim (p.fnAt g.name) p.arr g f := fun r f =>
    home_fam (o := p.pan lim H) (H := p.onData = true) (fun _ => rfl) (fun _ => Nat.le_refl _) hsmall hlow har (fun g hg _ => by
      obtain ⟨al, hal, hfree, C⟩ := hom g hg
      exact ⟨al, immFit, C, hfree, fun h => onData_of hal hg h⟩) f Gd (small_arr hGt r hGo)
  obtain ⟨al, hal, hfree, D⟩ := hom _ hmem
  have he : p.entryAl = al := by unfold entryAl; rw [hal]; rfl
  have C : ∀ s top e, (p.EntryE Gd lim s top e ∧ (p.arr = true → top = T)) → CalledH Gd lim al p.arr p.entry s top e := fun s top e h => by
    obtain ⟨h, -⟩ := h
    unfold EntryE at h
    split at h
    · next hA => rw [he] at h; rw [hA]; exact h
    · next hA => exact ⟨fun x hg => (h.1 x hg).imp id .inl, h.2, fun h' => absurd h' hA⟩
  refine home_runA (R := p.arr = true → T ≤ 2 * lim.toNat) (o := p.pan lim H) (fun _ => rfl) (fun _ => Nat.le_refl _) hsmall hlow har
    (fun r f' _ => K r f') p.entry D hfree (fun r h => (small_arr hGt r hGo (onData_of hal hmem h)).guard)
    (fun s top e hfit h ha => by
      have h1 := (C s top e h).2.2 ha
      have h2 := h.2 ha
      have h3 : (s.sp + BitVec.ofNat 32 p.entry.frame.size).toNat ≤ s.sp.toNat + p.entry.frame.size := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add_left (Nat.mod_le _ _) _)
      omega) (fun s top e _ h => C s top e h) fun s top e hsl h x h1 h2 => ?_
  obtain ⟨ha, hx⟩ := hGo x h1 h2
  obtain ⟨-, -, htop⟩ := C s top e h
  obtain ⟨-, -, i, g1, -, g2⟩ := Fn.arrAt_iff.mp hx
  have g3 := (h.2 ha).symm.trans (htop ha)
  have g4 := D.fits
  have hs : p.entry.frame.size = 2 * (p.entry.locals + 3) := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := p.entry.frame.size) (by omega), Nat.mod_eq_of_lt (by omega)] at g3
  omega

/-- **Called from C, the unpacked program returns what `execG` says, or stands at a call of `rattle_panic`** with all in place that
the panic exit needs, as `runs`. -/
theorem runsP {H : String → Nat → Prop} {lim : Word} (h : p.ok lim = true) (hh : p.homed = true) (hlow : lim.toNat < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    {ks : List (String × (Backend.St → Backend.St))} (hFk : ForeignsOkH H ks p.fns) (Gd : Nat → Bool) {Go : Nat → Bool} (hGt : p.onData = true → Small Go lim)
    (s : Backend.St) (hpc : s.pc = 0) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest) (hsb : spMax ≤ s.sp.toNat)
    (hsp : s.sp.toNat + 73 < 2 ^ 19) (hev : s.sp.toNat % 2 = 0) (hcs : 2 * p.kinds.length ≤ s.sp.toNat)
    (hGd : ∀ x, Gd x = true → x < s.sp.toNat ∨ lim.toNat ≤ x ∨ p.InArr s.sp x)
    (hsub : ∀ x, Go x = true → Gd x = true) (hGo : ∀ x, Go x = false → Gd x = true → p.arr = true ∧ p.entry.arrAt (2 * (p.frameAt s.sp).toNat) x = true)
    (fuel top : Nat) (htop : p.arr = true → top = 2 * (p.frameAt s.sp).toNat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → s.mem x = m x) (he : ∀ i, i < p.entry.params → e i = cArgValS p.kinds s i)
    (hx : execG Gd p.fns fuel top p.entry.body e m = some (r, e1, m1)) (hr : r = .abort ∨ ∃ v, r = .ret v)
    (hHid : (p.pan lim H).Hid Go lim s.sp.toNat) :
    (∃ t, AtPanic (p.ops lim).toArray ks H Go lim p.kept p.ovfAt p.panicAt s t) ∨
    ∃ t, StepsIn (CIn lim Go s.sp.toNat) H (p.ops lim).toArray ks s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧ endVal r t ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧
      (∀ x, x < s.sp.toNat ∨ (lim.toNat ≤ x ∧ s.sp.toNat + 10 ≤ x) → Go x = false → (∀ n, ¬ H n x) → t.mem x = s.mem x) ∧
      t.jump = none ∧ t.trap = false ∧ ∀ x, Gd x = true → t.mem x = m1 x := by
  have hF := entry_runP h hh hlow hfr hFk Gd hGt hGo fuel
  replace h := ok_P h; simp only [okP, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩, h8⟩, h9⟩ := h
  have hsz : p.entry.frame.size ≤ lim.toNat := by
    have hmem : p.entry ∈ p.fns := by
      unfold entry
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h4]
      exact List.getElem_mem h4
    have := h3 _ hmem
    simp only [fnOk, Bool.and_eq_true, Nat.ble_eq] at this
    omega
  have hstub : Placed (p.ops lim).toArray 0 (p.stub lim) := placed_append (pre := []) (l := p.stub lim)
  have hnE : p.needE = p.needAt p.entry.name + 2 * (p.kinds.length - 6) := rfl
  obtain ⟨he1, he2, -⟩ : _ ≤ (p.spAt s.sp).toNat ∧ (p.spAt s.sp).toNat ≤ _ ∧ _ := homesSp_bounds (keptOf_ok p.als) s.sp (by omega)
  refine entry_homesP hF hsub (keptOf_ok p.als) trivial rfl rfl 0 p.kinds hstub h5
    (fun i hi hf => ?_) (by rw [Nat.zero_add]; exact Nat.lt_of_le_of_lt (Nat.le_of_eq h1) (by omega)) s hpc hq hj ht ret rest hrs hsp (by omega) hev hcs
    hlow hsb top e m r e1 m1 hAg (fun hR x hg => ?_) (fun hR u husp hargs' => ⟨?_, fun ha => htop ha⟩) hx hr hHid
  · rcases h6 i (by simpa using hi) with h | h
    · rw [hf] at h; cases h
    · exact h
  · have hR1 := hR.1
    change (p.spAt s.sp).toNat + _ ≤ _ at hR1
    change _ ∨ (p.spAt s.sp).toNat + _ ≤ _
    rcases hGd x hg with h | h | ⟨-, i, hi, -, h⟩
    · omega
    · omega
    · have := arr_above p hR hlow hsz i hi; omega
  · have h1 := hR.1
    change (p.spAt s.sp).toNat + _ ≤ _ at h1
    change u.sp = p.spAt s.sp + _ at husp
    have hus : u.sp.toNat = (p.spAt s.sp).toNat + 2 * (p.kinds.length - 6) := by
      rw [husp, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 * (p.kinds.length - 6)) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hargs : ArgsAt p.entry u e := fun i hi => by
      rw [he i hi, hargs' i hi]
    unfold EntryE
    split
    · refine ⟨fun x hg => ?_, hargs, fun _ => ?_⟩
      · rcases hGd x hg with h | h | ⟨-, i, hi, h2, h⟩
        · exact .inl (by omega)
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨i, hi, h2, by rw [husp]; exact h⟩)
      · rw [husp]; exact htop ‹_›
    · refine ⟨fun x hg => ?_, hargs⟩
      rcases hGd x hg with h | h | ⟨h, -⟩
      · exact .inl (by omega)
      · exact .inr h
      · exact absurd h ‹_›

/-- What the link keeps free behind the stack limit, in half-words: `_rattle_stack_limit` is the stack's end less 0x200 bytes
(`STACK_MARGIN` in tests/backend/Makefile, and silicon/vspa/Makefile). -/
def stackReserve : Nat := 256

/-- Where a program called from C with `sp` may write, at every step: in the free stack, in `Go`, and in `V`. -/
def Wr (lim : Word) (sp : Nat) (Go : Nat → Bool) (V : Nat → Prop) (x : Nat) : Prop :=
  x < sp ∨ lim.toNat + stackReserve ≤ x → Go x = true ∨ V x

omit [Vspa.Backend.Outs] in
/-- With the variables of `rattle_panic` allowed in every case. -/
theorem Wr.toV {lim : Word} {sp : Nat} {Go : Nat → Bool} {W V : Nat → Prop} (h : (∀ x, ¬ W x) ∨ W = V) (x : Nat) (w : Wr lim sp Go W x) : Wr lim sp Go V x :=
  fun q => (w q).imp id fun v => h.elim (fun h => absurd v (h x)) fun h => h ▸ v

/-- **`packed_total` before packing: the ops themselves (`opsF`), with what is written at every step.** `Go` is the guard for the memory outside: the
words that only `Gd` has are in stack arrays of the entry function. `W` is what may be written beside it: nothing, or after a panic the
variables of `rattle_panic`. A word that is overwritten and restored counts as written. `H` is what a called routine may write although the MIR's contract does not say so: the program's
own ops do not write there (`StepsIn`). A kernel's output lies in what may be written (`HopOk`). -/
theorem steps_totalH {H : String → Nat → Prop} {lim : Word} (hok : p.ok lim = true) (hh : p.homed = true)
    (hlow : lim.toNat < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    {ks : List (String × (Backend.St → Backend.St))} (hFk : ForeignsOkH H ks p.fns) (Gd : Nat → Bool) {Go : Nat → Bool} (hGt : p.onData = true → Small Go lim)
    {K : Backend.St → Backend.St} {V : Nat → Prop} {d : Nat} (hK : ks.lookup panicSym = some K) (hC : PanicC K V d) (hd : d + 73 ≤ stackReserve)
    {Vw : Nat → Prop} (hVw : ∀ x, V x → Vw x ∨ H panicSym x)
    (s : Backend.St) (hpc : s.pc = 0) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hV : ∀ x, V x → x < s.sp.toNat ∨ (p.spAt s.sp).toNat ≤ x)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest) (hret : (p.ops lim).length ≤ ret)
    (hsb : spMax ≤ s.sp.toNat) (hsl : s.sp.toNat ≤ lim.toNat) (hsp : s.sp.toNat + 73 < 2 ^ 19) (hev : s.sp.toNat % 2 = 0)
    (hcs2 : 2 * p.kinds.length ≤ s.sp.toNat)
    (hGd : ∀ x, Gd x = true → x < s.sp.toNat ∨ lim.toNat ≤ x ∨ p.InArr s.sp x)
    (hsub : ∀ x, Go x = true → Gd x = true) (hGo : ∀ x, Go x = false → Gd x = true → p.arr = true ∧ p.entry.arrAt (2 * (p.frameAt s.sp).toNat) x = true)
    (fuel top : Nat) (htop : p.arr = true → top = 2 * (p.frameAt s.sp).toNat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → s.mem x = m x) (he : ∀ i, i < p.entry.params → e i = cArgValS p.kinds s i)
    (hx : execG Gd p.fns fuel top p.entry.body e m = some (r, e1, m1)) (hr : r = .abort ∨ ∃ v, r = .ret v)
    (hHid : (p.pan lim H).Hid Go lim s.sp.toNat) :
    ∃ t W, StepsIn (Wr lim s.sp.toNat Go W) H (p.opsF lim).toArray ks s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧ (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧
      t.jump = none ∧ t.trap = false ∧
      (((∀ x, ¬ W x) ∧ r = .ret (t.g (wr 0)) ∧ (∀ x, Gd x = true → t.mem x = m1 x) ∧
          ∀ x, x < s.sp.toNat ∨ lim.toNat + stackReserve ≤ x → Go x = false → (∀ n, ¬ H n x) → t.mem x = s.mem x) ∨
        (W = Vw ∧ (∃ u : Backend.St, t.mem = (K u).mem ∧ t.g (wr 0) = (K u).g (wr 0)) ∧
          ∀ x, x < s.sp.toNat ∨ lim.toNat + stackReserve ≤ x → Go x = false → (∀ n, ¬ H n x) → ¬ V x → t.mem x = s.mem x)) := by
  have hres : stackReserve = 256 := rfl
  have hD := ok_nd hok
  cases hB : p.bareOn lim with
  | true =>
    obtain ⟨t, h, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := bare_steps hB hok (small_arr hGt (fun h => by rw [bareOn_arr hB] at h; cases h) hGo) s hpc hq hj ht ret rest hrs hret fuel top e m r e1 m1 hAg he hx hr
    have go : ∀ x, Go x = false → Gd x = false := fun x hg => by
      cases hd : Gd x with
      | false => rfl
      | true => have := (hGo x hg hd).1; rw [bareOn_arr hB] at this; cases this
    refine ⟨t, fun _ => False, h.mono fun x hd _ => .inl ?_, a1, a2, a3, a5, a6, a7, .inl ⟨fun _ h => h, a4, a8, fun x _ hg _ => a9 x (go x hg)⟩⟩
    cases hg : Go x with
    | true => rfl
    | false => rw [go x hg] at hd; cases hd
  | false =>
  rcases runsP hok hh hlow hfr hFk Gd hGt s hpc hq hj ht ret rest hrs hsb hsp hev hcs2 hGd hsub hGo fuel top htop e m r e1 m1 hAg he hx hr hHid with
    ⟨t, hP⟩ | ⟨t, h, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  · have hstub : Placed (p.ops lim).toArray 0 (p.stub lim) := placed_append (pre := []) (l := p.stub lim)
    have hPB : Placed (p.ops lim).toArray p.panicAt (panicBack p.kept) :=
      placed_at hstub.right.right.right.right.right (by
        unfold panicAt ovfAt
        simp only [cEntryH, List.length_append, List.length_cons, List.length_nil, callOps, entryHeadH]; omega)
    have hPO : Placed (p.ops lim).toArray p.ovfAt (ovfCode p.panicAt) := by
      have h1 : (p.stub lim).length = p.ovfAt := by
        replace hok := ok_P hok; simp only [okP, Bool.and_eq_true, Nat.beq_eq] at hok
        exact hok.1.1.1.1.1.1.1.1
      have := placed_append (pre := p.stub lim) (l := ovfCode p.panicAt) (post := p.fns.flatMap (p.code lim p.ovfAt))
      rw [h1] at this; exact this
    obtain ⟨b1, -, -⟩ := homesSp_bounds (keptOf_ok p.als) s.sp (by omega)
    obtain ⟨u, T, u1, u2, hT, a1, a2, a3, a4, a5, a6, a7, a8⟩ := panic_back (keptOf_ok p.als) hPO hPB hK hC hVw hV hP hsp hev ret rest hrs
    obtain ⟨-, -, -, -, -, -, -, -, c1, c3, c2⟩ := hP
    have c1 : (p.spAt s.sp).toNat ≤ t.sp.toNat := c1
    have b1 : s.sp.toNat + 2 + _ ≤ (p.spAt s.sp).toNat := b1
    refine ⟨T, Vw, opsF_steps hB hD (hT.mono fun x h w => ?_) a7, a1, a2, a3, a6, a7, a8, .inr ⟨rfl, ⟨u, a4, a5⟩, fun x h1 h2 hh h3 => ?_⟩⟩
    · rcases h with h | h | h
      · exact .inl (h (w.imp id fun h => by omega))
      · exact .inr h
      · exfalso; omega
    rw [a4, hC.mem u x (by rw [u2]; omega) h3, u1]
    exact c2 x (h1.imp id fun h => by omega) h2 hh
  · obtain ⟨v, rfl⟩ := hr.resolve_left fun h => by subst h; exact a4
    exact ⟨t, fun _ => False, opsF_steps hB hD (h.mono fun x h w => .inl (h (w.imp id fun h => by omega))) a7, a1, a2, a3, a5, a7, a8, .inl ⟨fun _ h => h, congrArg Mir.Res.ret (Eq.symm a4), a9, fun x h1 h2 hh => a6 x (h1.imp id fun h => by omega) h2 hh⟩⟩

/-- `steps_totalH` with nothing hidden. -/
theorem steps_totalIn {lim : Word} (hok : p.ok lim = true) (hh : p.homed = true)
    (hlow : lim.toNat < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    {ks : List (String × (Backend.St → Backend.St))} (hFk : ForeignsOk ks p.fns) (Gd : Nat → Bool) {Go : Nat → Bool} (hGt : p.onData = true → Small Go lim)
    {K : Backend.St → Backend.St} {V : Nat → Prop} {d : Nat} (hK : ks.lookup panicSym = some K) (hC : PanicC K V d) (hd : d + 73 ≤ stackReserve)
    (s : Backend.St) (hpc : s.pc = 0) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hV : ∀ x, V x → x < s.sp.toNat ∨ (p.spAt s.sp).toNat ≤ x)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest) (hret : (p.ops lim).length ≤ ret)
    (hsb : spMax ≤ s.sp.toNat) (hsl : s.sp.toNat ≤ lim.toNat) (hsp : s.sp.toNat + 73 < 2 ^ 19) (hev : s.sp.toNat % 2 = 0)
    (hcs2 : 2 * p.kinds.length ≤ s.sp.toNat)
    (hGd : ∀ x, Gd x = true → x < s.sp.toNat ∨ lim.toNat ≤ x ∨ p.InArr s.sp x)
    (hsub : ∀ x, Go x = true → Gd x = true) (hGo : ∀ x, Go x = false → Gd x = true → p.arr = true ∧ p.entry.arrAt (2 * (p.frameAt s.sp).toNat) x = true)
    (fuel top : Nat) (htop : p.arr = true → top = 2 * (p.frameAt s.sp).toNat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → s.mem x = m x) (he : ∀ i, i < p.entry.params → e i = cArgValS p.kinds s i)
    (hx : execG Gd p.fns fuel top p.entry.body e m = some (r, e1, m1)) (hr : r = .abort ∨ ∃ v, r = .ret v) :
    ∃ t W, StepsIn (Wr lim s.sp.toNat Go W) noHid (p.opsF lim).toArray ks s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧ (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧
      t.jump = none ∧ t.trap = false ∧
      (((∀ x, ¬ W x) ∧ r = .ret (t.g (wr 0)) ∧ (∀ x, Gd x = true → t.mem x = m1 x) ∧
          ∀ x, x < s.sp.toNat ∨ lim.toNat + stackReserve ≤ x → Go x = false → t.mem x = s.mem x) ∨
        (W = V ∧ (∃ u : Backend.St, t.mem = (K u).mem ∧ t.g (wr 0) = (K u).g (wr 0)) ∧
          ∀ x, x < s.sp.toNat ∨ lim.toNat + stackReserve ≤ x → Go x = false → ¬ V x → t.mem x = s.mem x)) := by
  obtain ⟨t, W, h, a1, a2, a3, a4, a5, a6, a7⟩ := steps_totalH hok hh hlow hfr (fun f hf g hg => (hFk f hf g hg).toH noHid) Gd hGt hK hC hd (fun _ => .inl) s hpc hq hj ht hV ret rest hrs hret hsb hsl hsp hev hcs2 hGd hsub hGo fuel top htop
    e m r e1 m1 hAg he hx hr fun _ _ h => h.elim
  exact ⟨t, W, h, a1, a2, a3, a4, a5, a6, a7.imp (fun h => ⟨h.1, h.2.1, h.2.2.1, fun x h1 h2 => h.2.2.2 x h1 h2 fun _ => id⟩)
    fun h => ⟨h.1, h.2.1, fun x h1 h2 => h.2.2 x h1 h2 fun _ => id⟩⟩

/-- `steps_totalIn` for the end alone. -/
theorem steps_total {lim : Word} (hok : p.ok lim = true) (hh : p.homed = true)
    (hlow : lim.toNat < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    {ks : List (String × (Backend.St → Backend.St))} (hFk : ForeignsOk ks p.fns) (Gd : Nat → Bool) {Go : Nat → Bool} (hGt : p.onData = true → Small Go lim)
    {K : Backend.St → Backend.St} {V : Nat → Prop} {d : Nat} (hK : ks.lookup panicSym = some K) (hC : PanicC K V d) (hd : d + 73 ≤ stackReserve)
    (s : Backend.St) (hpc : s.pc = 0) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hV : ∀ x, V x → x < s.sp.toNat ∨ (p.spAt s.sp).toNat ≤ x)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest) (hret : (p.ops lim).length ≤ ret)
    (hsb : spMax ≤ s.sp.toNat) (hsl : s.sp.toNat ≤ lim.toNat) (hsp : s.sp.toNat + 73 < 2 ^ 19) (hev : s.sp.toNat % 2 = 0)
    (hcs2 : 2 * p.kinds.length ≤ s.sp.toNat)
    (hGd : ∀ x, Gd x = true → x < s.sp.toNat ∨ lim.toNat ≤ x ∨ p.InArr s.sp x)
    (hsub : ∀ x, Go x = true → Gd x = true) (hGo : ∀ x, Go x = false → Gd x = true → p.arr = true ∧ p.entry.arrAt (2 * (p.frameAt s.sp).toNat) x = true)
    (fuel top : Nat) (htop : p.arr = true → top = 2 * (p.frameAt s.sp).toNat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → s.mem x = m x) (he : ∀ i, i < p.entry.params → e i = cArgValS p.kinds s i)
    (hx : execG Gd p.fns fuel top p.entry.body e m = some (r, e1, m1)) (hr : r = .abort ∨ ∃ v, r = .ret v) :
    ∃ t, Steps (p.opsF lim).toArray ks s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧ (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧
      t.jump = none ∧ t.trap = false ∧
      ((r = .ret (t.g (wr 0)) ∧ (∀ x, Gd x = true → t.mem x = m1 x) ∧
          ∀ x, x < s.sp.toNat ∨ lim.toNat + stackReserve ≤ x → Go x = false → t.mem x = s.mem x) ∨
        ((∃ u : Backend.St, t.mem = (K u).mem ∧ t.g (wr 0) = (K u).g (wr 0)) ∧
          ∀ x, x < s.sp.toNat ∨ lim.toNat + stackReserve ≤ x → Go x = false → ¬ V x → t.mem x = s.mem x)) := by
  obtain ⟨t, W, h, a1, a2, a3, a4, a5, a6, a7⟩ := steps_totalIn hok hh hlow hfr hFk Gd hGt hK hC hd s hpc hq hj ht hV ret rest hrs hret hsb hsl hsp hev hcs2 hGd hsub hGo fuel top htop e m r e1 m1 hAg he hx hr
  exact ⟨t, h.any, a1, a2, a3, a4, a5, a6, a7.imp (fun h => h.2) fun h => h.2⟩

/-- `packed_total` with a second guard `Go`, for the memory outside: the words that only `Gd` has are in stack arrays of the
entry function. -/
theorem packed_totalA {cs : Packing} {lim : Word} (hok : p.ok lim = true) (hh : p.homed = true) (hcs : p.packOk cs lim = true)
    (hlow : lim.toNat < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    {ks : List (String × (Backend.St → Backend.St))} (hFk : ForeignsOk ks p.fns) (hks : KsOk ks) (Gd : Nat → Bool) {Go : Nat → Bool} (hGt : p.onData = true → Small Go lim)
    {K : Backend.St → Backend.St} {V : Nat → Prop} {d : Nat} (hK : ks.lookup panicSym = some K) (hC : PanicC K V d) (hd : d + 73 ≤ stackReserve)
    (s : Backend.St) (hpc : s.pc = 0) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hV : ∀ x, V x → x < s.sp.toNat ∨ (p.spAt s.sp).toNat ≤ x)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest) (hret : ∀ x ∈ s.rs, (p.ops lim).length ≤ x) (hcalls : s.rs.length + p.returns lim ≤ 16)
    (hsb : spMax ≤ s.sp.toNat) (hsl : s.sp.toNat ≤ lim.toNat) (hsp : s.sp.toNat + 73 < 2 ^ 19) (hev : s.sp.toNat % 2 = 0)
    (hcs2 : 2 * p.kinds.length ≤ s.sp.toNat)
    (hGd : ∀ x, Gd x = true → x < s.sp.toNat ∨ lim.toNat ≤ x ∨ p.InArr s.sp x)
    (hsub : ∀ x, Go x = true → Gd x = true) (hGo : ∀ x, Go x = false → Gd x = true → p.arr = true ∧ p.entry.arrAt (2 * (p.frameAt s.sp).toNat) x = true)
    (fuel top : Nat) (htop : p.arr = true → top = 2 * (p.frameAt s.sp).toNat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → s.mem x = m x) (he : ∀ i, i < p.entry.params → e i = cArgValS p.kinds s i)
    (hx : execG Gd p.fns fuel top p.entry.body e m = some (r, e1, m1)) (hr : r = .abort ∨ ∃ v, r = .ret v) :
    ∃ t, StepsP (pbOf (p.blks cs lim)) ks s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧ (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧
      t.jump = none ∧ t.trap = false ∧
      ((r = .ret (t.g (wr 0)) ∧ (∀ x, Gd x = true → t.mem x = m1 x) ∧
          ∀ x, x < s.sp.toNat ∨ lim.toNat + stackReserve ≤ x → Go x = false → t.mem x = s.mem x) ∨
        ((∃ u : Backend.St, t.mem = (K u).mem ∧ t.g (wr 0) = (K u).g (wr 0)) ∧
          ∀ x, x < s.sp.toNat ∨ lim.toNat + stackReserve ≤ x → Go x = false → ¬ V x → t.mem x = s.mem x)) := by
  obtain ⟨hck, hop, hPK, h0, -⟩ := packOk_spec hcs
  have hout : ∀ x, (p.ops lim).length ≤ x → Bd (opsOf (p.blks cs lim)).toArray (segsOf (p.blks cs lim)) x :=
    fun x hx => Or.inl (Array.getElem?_eq_none (by rw [hop, List.size_toArray, opsF_length]; exact hx))
  obtain ⟨t, h, a1, a2, a3, a4, a5, a6, a7⟩ := steps_total hok hh hlow hfr hFk Gd hGt hK hC hd s hpc hq hj ht hV ret rest hrs (hret ret (by rw [hrs]; simp)) hsb hsl hsp hev hcs2
    hGd hsub hGo fuel top htop e m r e1 m1 hAg he hx hr
  exact ⟨t, packed_steps (segsOf (p.blks cs lim)) hPK hks (by rw [hop]; exact h) (hpc ▸ bd_of_isStart hck h0) hq hj ht
    (fun x hx => hout x (hret x hx)) (by rw [hop]; exact returns_room hcalls) (a1 ▸ hout ret (hret ret (by rw [hrs]; simp))) a6, a1, a2, a3, a4, a5, a6, a7⟩

/-- **The packed program, called from C, always comes back to C.** The premises are those of `packed`, that every function has
homes, that C calls with its `sp` not above the limit and at most 15 entries of the return stack in use, its own return address
included (`hcalls`; a program with homes has the call of `rattle_panic`), and that `rattle_panic` (its effect is `K`, its variables are `V`, it uses `d` half-words of
stack) keeps the C ABI. `r` is how the MIR's run ends: a value or an `abort`. In every case control is at C's return address, with C's
`sp`, return stack and `g8` to `g11`. And one of two holds:

- the run returned: `r` is the value in `g0`, and the guarded region is as the MIR left it;
- the run panicked: `rattle_panic` was called in a state `u`, and memory and `g0` are as it left them.

In both, no other memory outside the free stack has changed, but for the variables of `rattle_panic` after a panic. The free stack is
the half-words from C's `sp` to `stackReserve` behind the limit: the stub's words before its check, and
`rattle_panic`'s own stack, may lie behind the limit, and the link keeps that room for them.

An `abort` always panics. A value may, if a stack check fails. -/
theorem packed_total {cs : Packing} {lim : Word} (hok : p.ok lim = true) (hh : p.homed = true) (hcs : p.packOk cs lim = true)
    (hlow : lim.toNat < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    {ks : List (String × (Backend.St → Backend.St))} (hFk : ForeignsOk ks p.fns) (hks : KsOk ks) (Gd : Nat → Bool) (hGt : p.onData = true → Small Gd lim)
    {K : Backend.St → Backend.St} {V : Nat → Prop} {d : Nat} (hK : ks.lookup panicSym = some K) (hC : PanicC K V d) (hd : d + 73 ≤ stackReserve)
    (s : Backend.St) (hpc : s.pc = 0) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hV : ∀ x, V x → x < s.sp.toNat ∨ (p.spAt s.sp).toNat ≤ x)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest) (hret : ∀ x ∈ s.rs, (p.ops lim).length ≤ x) (hcalls : s.rs.length + p.returns lim ≤ 16)
    (hsb : spMax ≤ s.sp.toNat) (hsl : s.sp.toNat ≤ lim.toNat) (hsp : s.sp.toNat + 73 < 2 ^ 19) (hev : s.sp.toNat % 2 = 0)
    (hcs2 : 2 * p.kinds.length ≤ s.sp.toNat)
    (hGd : ∀ x, Gd x = true → x < s.sp.toNat ∨ lim.toNat ≤ x ∨ p.InArr s.sp x)
    (fuel top : Nat) (htop : p.arr = true → top = 2 * (p.frameAt s.sp).toNat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → s.mem x = m x) (he : ∀ i, i < p.entry.params → e i = cArgValS p.kinds s i)
    (hx : execG Gd p.fns fuel top p.entry.body e m = some (r, e1, m1)) (hr : r = .abort ∨ ∃ v, r = .ret v) :
    ∃ t, StepsP (pbOf (p.blks cs lim)) ks s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧ (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧
      t.jump = none ∧ t.trap = false ∧
      ((r = .ret (t.g (wr 0)) ∧ (∀ x, Gd x = true → t.mem x = m1 x) ∧
          ∀ x, x < s.sp.toNat ∨ lim.toNat + stackReserve ≤ x → Gd x = false → t.mem x = s.mem x) ∨
        ((∃ u : Backend.St, t.mem = (K u).mem ∧ t.g (wr 0) = (K u).g (wr 0)) ∧
          ∀ x, x < s.sp.toNat ∨ lim.toNat + stackReserve ≤ x → Gd x = false → ¬ V x → t.mem x = s.mem x)) :=
  packed_totalA hok hh hcs hlow hfr hFk hks Gd hGt hK hC hd s hpc hq hj ht hV ret rest hrs hret hcalls hsb hsl hsp hev hcs2 hGd
    (fun _ h => h) (fun x h1 h2 => by rw [h1] at h2; cases h2) fuel top htop e m r e1 m1 hAg he hx hr

/-! ## From the program Rattle hands over -/

omit [Vspa.Backend.Outs] in
theorem find_of_idx {q : Fn → Bool} : ∀ {L : List Fn}, L.findIdx q < L.length → L.find? q = L[L.findIdx q]?
  | [], h => absurd h (Nat.not_lt_zero _)
  | g :: L, h => by
    rw [List.findIdx_cons] at h ⊢
    rw [List.find?_cons]
    cases hg : q g with
    | true => rfl
    | false =>
      rw [hg] at h
      simp only [cond_false, List.length_cons, Nat.add_lt_add_iff_right] at h ⊢
      rw [find_of_idx h]; rfl

/-- The entry can be called from outside by its name, with C's arguments, and its frame is far from the end of the addresses. -/
def callOk (p : Prg) : Bool :=
  Nat.beq (p.fns.findIdx fun g => g.name == p.entry.name) p.ent && Nat.ble p.kinds.length p.entry.params && Nat.ble p.frames 536870912

/-- C's call of the entry function, with the arguments as C passes them at `s`. -/
def callOf (p : Prg) (s : Backend.St) : List Stmt :=
  [.call 0 (.fn p.entry.name) ((List.range p.kinds.length).map fun i => .const (cArgValS p.kinds s i))]

/-- The entry function's guard in a call from C: that of the call, and its own stack arrays, as for every called function. -/
def bodyG (p : Prg) (Gd : Nat → Bool) (sp : Word) : Nat → Bool := plus Gd (p.entry.arrAt (2 * (p.frameAt sp).toNat))

omit [Vspa.Backend.Outs] in
theorem bodyG_of {Gd : Nat → Bool} {sp : Word} {x : Nat} (h : Gd x = true) : p.bodyG Gd sp x = true := by simp only [bodyG, plus, h, Bool.true_or]

omit [Vspa.Backend.Outs] in
/-- C's call of the entry function in the program `P` that Rattle hands over, as a run of the compiled function's body. `m0` is the
memory at the call, on the guard of the body. -/
theorem body_of_sourceA {P : Program} {lim : Word} (hok : p.okP lim = true) (hh : p.homed = true) (hco : p.callOk = true) (hlow : lim.toNat < 2 ^ 19)
    (Gd : Nat → Bool) (hP : Carries Gd P p.fns) (s : Backend.St) (hsl : s.sp.toNat ≤ lim.toNat)
    (hGd : ∀ x, Gd x = true → x < s.sp.toNat ∨ lim.toNat ≤ x ∨ p.InArr s.sp x)
    (fuel : Nat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res) (e1 : Nat → Word) (m1 : Nat → Half) (hAg : ∀ x, Gd x = true → s.mem x = m x)
    (hx : execG Gd P fuel (2 * (p.spAt s.sp).toNat) (p.callOf s) e m = some (r, e1, m1)) :
    ∃ f ea r1 e2 m0 m2, (∀ i, i < p.entry.params → ea i = cArgValS p.kinds s i) ∧ (∀ x, p.bodyG Gd s.sp x = true → s.mem x = m0 x) ∧
      execG (p.bodyG Gd s.sp) p.fns f (2 * (p.frameAt s.sp).toNat) p.entry.body ea m0 = some (r1, e2, m2) ∧ (∀ x, Gd x = true → m2 x = m1 x) ∧
      (r1 = .abort ∧ r = .abort ∨ ∃ v, r1 = .ret v ∧ r = .done ∧ e1 0 = v) ∧
      (∀ x, p.bodyG Gd s.sp x = true → x < s.sp.toNat ∨ lim.toNat ≤ x ∨ p.InArr s.sp x) ∧
      ∀ x, Gd x = false → p.bodyG Gd s.sp x = true → p.arr = true ∧ p.entry.arrAt (2 * (p.frameAt s.sp).toNat) x = true := by
  simp only [callOk, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hco
  obtain ⟨⟨c1, c2⟩, c3⟩ := hco
  have hok' := hok
  simp only [okP, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at hok'
  obtain ⟨⟨⟨⟨⟨⟨⟨-, h3⟩, h4⟩, -⟩, -⟩, -⟩, h8⟩, -⟩ := hok'
  have hent : p.fns[p.ent]? = some p.entry := by
    unfold entry; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h4]; rfl
  have hfind : p.fns.find? (fun g => g.name == p.entry.name) = some p.entry := by
    rw [find_of_idx (by rw [c1]; exact h4), c1, hent]
  have hsz : p.entry.frame.size ≤ p.frames := by
    have := h3 _ (List.mem_of_getElem? hent)
    simp only [fnOk, Bool.and_eq_true, Nat.ble_eq] at this
    omega
  have hlen : ((List.range p.kinds.length).map fun i => Operand.const (cArgValS p.kinds s i)).length = p.kinds.length := by simp
  obtain ⟨f1, hx1⟩ := hP.run fuel _ 0 p.entry.name _ e m _ (by
    rw [arity_call, ← hP.params, hfind]; simp only [Option.map_some, hlen]; exact decide_eq_true c2) hx
  obtain ⟨f2, r1, e2, hb, hr⟩ := call_body hfind hx1
  obtain ⟨-, he2, -⟩ : _ ≤ (p.spAt s.sp).toNat ∧ (p.spAt s.sp).toNat ≤ _ ∧ _ := homesSp_bounds (keptOf_ok p.als) s.sp (by omega)
  have hnE : p.needE = p.needAt p.entry.name + 2 * (p.kinds.length - 6) := rfl
  have hs : p.entry.frame.size = 2 * (p.entry.locals + 3) := rfl
  have htop : calleeTop (2 * (p.spAt s.sp).toNat) p.entry.locals (p.kinds.length - 6) = 2 * (p.frameAt s.sp).toNat := by
    unfold frameAt calleeTop
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := 2 * (p.kinds.length - 6)) (by omega), Nat.mod_eq_of_lt (a := p.entry.frame.size) (by omega),
      Nat.mod_eq_of_lt (a := (p.spAt s.sp).toNat + _) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [hlen, htop] at hb
  have hpar := fun i (hi : i < p.entry.params) => (show (if h : i < p.kinds.length then cArgValS p.kinds s i else 0#32) = cArgValS p.kinds s i from
    dif_pos (by
      have : p.entry.params ≤ p.kinds.length := by
        simp only [okP, Bool.and_eq_true, Nat.ble_eq] at hok
        exact hok.1.1.1.1.2
      omega))
  -- the entry's own stack arrays, as for every called function
  obtain ⟨m0, e3, m2, hm0, hb, hm2⟩ := callee_from hb hAg
  have hal : p.entry.homesOk p.ar p.arr p.entryAl = true := by
    obtain ⟨al, hal⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hh _ (List.mem_of_getElem? hent))
    have := h3 _ (List.mem_of_getElem? hent)
    simp only [fnOk, Bool.and_eq_true, hal] at this
    unfold entryAl; rw [hal]; exact this.1.1.1
  have hKo := homesOk_spec hal
  have harr : ∀ x, p.entry.arrAt (2 * (p.frameAt s.sp).toNat) x = true → p.arr = true ∧ ∃ i, i < p.entry.locals ∧ p.entryAl.arrays.has i = true ∧
      x / 2 = slotH (p.frameAt s.sp) i / 2 := fun x hx => by
    obtain ⟨g1, -, i, g2, g3, g4⟩ := Fn.arrAt_iff.mp hx
    have ha : p.arr = true := by
      cases h' : p.arr with
      | true => rfl
      | false => have := hKo.frag; rw [h'] at this; rw [noAddr_of_okH this] at g1; cases g1
    exact ⟨ha, i, g2, hKo.isArr g1 i g2 g3, by unfold slotH; omega⟩
  refine ⟨f2, _, r1, e3, m0, m2, fun i hi => ?_, hm0, hb, hm2, ?_, fun x hx => ?_, fun x hx1 hx2 => ?_⟩
  · simp only [List.getElem_map, List.getElem_range, Operand.val]; exact hpar i hi
  · rcases hr with ⟨q, q2⟩ | ⟨v, q1, q2⟩
    · simp only [Prod.mk.injEq] at q2; exact .inl ⟨q, q2.1⟩
    · simp only [Prod.mk.injEq] at q2
      exact .inr ⟨v, q1, q2.1, by rw [q2.2.1]; simp only [setL, if_true]⟩
  · simp only [bodyG, plus, Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · exact hGd x hx
    · obtain ⟨g1, i, g2, g3, g4⟩ := harr x hx
      exact .inr (.inr ⟨g1, i, g2, g3, by omega⟩)
  · simp only [bodyG, plus, hx1, Bool.false_or] at hx2
    exact ⟨(harr x hx2).1, hx2⟩

omit [Vspa.Backend.Outs] in
/-- The same without what `r` is after an abort. -/
theorem body_of_source {P : Program} {lim : Word} (hok : p.okP lim = true) (hh : p.homed = true) (hco : p.callOk = true) (hlow : lim.toNat < 2 ^ 19)
    (Gd : Nat → Bool) (hP : Carries Gd P p.fns) (s : Backend.St) (hsl : s.sp.toNat ≤ lim.toNat)
    (hGd : ∀ x, Gd x = true → x < s.sp.toNat ∨ lim.toNat ≤ x ∨ p.InArr s.sp x)
    (fuel : Nat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res) (e1 : Nat → Word) (m1 : Nat → Half) (hAg : ∀ x, Gd x = true → s.mem x = m x)
    (hx : execG Gd P fuel (2 * (p.spAt s.sp).toNat) (p.callOf s) e m = some (r, e1, m1)) :
    ∃ f ea r1 e2 m0 m2, (∀ i, i < p.entry.params → ea i = cArgValS p.kinds s i) ∧ (∀ x, p.bodyG Gd s.sp x = true → s.mem x = m0 x) ∧
      execG (p.bodyG Gd s.sp) p.fns f (2 * (p.frameAt s.sp).toNat) p.entry.body ea m0 = some (r1, e2, m2) ∧ (∀ x, Gd x = true → m2 x = m1 x) ∧
      (r1 = .abort ∨ ∃ v, r1 = .ret v ∧ r = .done ∧ e1 0 = v) ∧
      (∀ x, p.bodyG Gd s.sp x = true → x < s.sp.toNat ∨ lim.toNat ≤ x ∨ p.InArr s.sp x) ∧
      ∀ x, Gd x = false → p.bodyG Gd s.sp x = true → p.arr = true ∧ p.entry.arrAt (2 * (p.frameAt s.sp).toNat) x = true := by
  obtain ⟨f, ea, r1, e2, m0, m2, h1, h2, h3, h4, h5, h6⟩ := body_of_sourceA hok hh hco hlow Gd hP s hsl hGd fuel e m r e1 m1 hAg hx
  exact ⟨f, ea, r1, e2, m0, m2, h1, h2, h3, h4, h5.imp (fun h => h.1) id, h6⟩

omit [Vspa.Backend.Outs] in
/-- With the room that a caller promises, the entry's frame ends below the limit. -/
theorem frame_fits {lim sp : Word} (hok : p.ok lim = true) (hchk : p.chk = []) (hroom : Room lim (p.spAt sp) p.needE) : (p.frameAt sp).toNat ≤ lim.toNat := by
  replace hok := ok_P hok; simp only [okP, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, h3⟩, h4⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hok
  have hmem : p.entry ∈ p.fns := by
    unfold entry
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h4]
    exact List.getElem_mem h4
  have h := h3 _ hmem
  simp only [fnOk, Bool.and_eq_true, Nat.ble_eq] at h
  have hf := (needAt_of_check h.1.2).frame (by unfold chkF; rw [hchk]; rfl)
  have h1 := hroom.1
  have hn : p.needE = p.needAt p.entry.name + 2 * (p.kinds.length - 6) := rfl
  unfold frameAt
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have a1 := Nat.mod_le (((p.spAt sp).toNat + 2 * (p.kinds.length - 6) % 2 ^ 32) % 2 ^ 32 + p.entry.frame.size % 2 ^ 32) (2 ^ 32)
  have a2 := Nat.mod_le ((p.spAt sp).toNat + 2 * (p.kinds.length - 6) % 2 ^ 32) (2 ^ 32)
  have a3 := Nat.mod_le (2 * (p.kinds.length - 6)) (2 ^ 32)
  have a4 := Nat.mod_le p.entry.frame.size (2 ^ 32)
  omega

/-- **`packed_total` for the program `P` that Rattle hands over.** The passes on the MIR lead from `P` to the compiled program
(`hP`, put together from the instances in `Backend/PassLink.lean`). The premise on the MIR is a run of C's call in `P`; it ends in `done`, with the
returned value in local 0, or in `abort`. -/
theorem packed_source {P : Program} {cs : Packing} {lim : Word} (hok : p.ok lim = true) (hh : p.homed = true) (hcs : p.packOk cs lim = true)
    (hco : p.callOk = true) (hlow73 : lim.toNat + 73 < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    {ks : List (String × (Backend.St → Backend.St))} (hFk : ForeignsOk ks p.fns) (hks : KsOk ks) (Gd : Nat → Bool) (hGt : p.onData = true → Small Gd lim) (hP : Carries Gd P p.fns)
    {K : Backend.St → Backend.St} {V : Nat → Prop} {d : Nat} (hK : ks.lookup panicSym = some K) (hC : PanicC K V d) (hd : d + 73 ≤ stackReserve)
    (s : Backend.St) (hpc : s.pc = 0) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hV : ∀ x, V x → x < s.sp.toNat ∨ (p.spAt s.sp).toNat ≤ x)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest) (hret : ∀ x ∈ s.rs, (p.ops lim).length ≤ x) (hcalls : s.rs.length + p.returns lim ≤ 16)
    (hsb : spMax ≤ s.sp.toNat) (hsl : s.sp.toNat ≤ lim.toNat) (hev : s.sp.toNat % 2 = 0) (hcs2 : 2 * p.kinds.length ≤ s.sp.toNat)
    (hGd : ∀ x, Gd x = true → x < s.sp.toNat ∨ lim.toNat ≤ x ∨ p.InArr s.sp x)
    (fuel : Nat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → s.mem x = m x)
    (hx : execG Gd P fuel (2 * (p.spAt s.sp).toNat) (p.callOf s) e m = some (r, e1, m1)) :
    ∃ t, StepsP (pbOf (p.blks cs lim)) ks s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧ (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧
      t.jump = none ∧ t.trap = false ∧
      ((r = .done ∧ t.g (wr 0) = e1 0 ∧ (∀ x, Gd x = true → t.mem x = m1 x) ∧
          ∀ x, x < s.sp.toNat ∨ lim.toNat + stackReserve ≤ x → Gd x = false → t.mem x = s.mem x) ∨
        ((∃ u : Backend.St, t.mem = (K u).mem ∧ t.g (wr 0) = (K u).g (wr 0)) ∧
          ∀ x, x < s.sp.toNat ∨ lim.toNat + stackReserve ≤ x → Gd x = false → ¬ V x → t.mem x = s.mem x)) := by
  have hlow : lim.toNat < 2 ^ 19 := by omega
  obtain ⟨f, ea, r1, e2, m0, m2, he, hm0, hb, hm2, hr, g1, g2⟩ := body_of_source (ok_P hok) hh hco hlow Gd hP s hsl hGd fuel e m r e1 m1 hAg hx
  obtain ⟨t, a1, a2, a3, a4, a5, a6, a7, h⟩ := packed_totalA hok hh hcs hlow hfr hFk hks _ hGt hK hC hd s hpc hq hj ht hV ret rest hrs hret hcalls hsb hsl
    (by omega) hev hcs2 g1 (Go := Gd) (fun _ => bodyG_of) g2 f _ (fun _ => rfl) ea m0 r1 e2 m2 hm0 he hb (hr.imp id fun ⟨v, q, _⟩ => ⟨v, q⟩)
  refine ⟨t, a1, a2, a3, a4, a5, a6, a7, h.imp (fun ⟨b1, b2, b3⟩ => ?_) id⟩
  rcases hr with q | ⟨v, q1, q2, q3⟩
  · rw [q] at b1; exact Mir.Res.noConfusion b1
  · rw [q1] at b1
    exact ⟨q2, (Mir.Res.ret.inj b1).symm.trans q3.symm, fun x hx => (b2 x (bodyG_of hx)).trans (hm2 x hx), b3⟩

end Prg

/-! ## The premises on `rattle_panic` -/

omit [Vspa.Backend.Outs] in
theorem ksOk_panic {ks : List (String × (Backend.St → Backend.St))} (h : KsOk ks) {K : Backend.St → Backend.St} {V : Nat → Prop} {d : Nat}
    (hC : PanicC K V d) (hpc : ∀ (s : Backend.St) (pc : Nat), K { s with pc := pc } = { K s with pc := pc }) :
    KsOk ((panicSym, K) :: ks) := by
  intro name eff hk s
  rw [List.lookup_cons] at hk
  split at hk
  · cases hk; exact ⟨hpc s, hC.quiet s, hC.jump s, hC.trap s, hC.rs s⟩
  · exact h name eff hk s

/-- The proved effects of the C routines stay with `rattle_panic` beside them. -/
theorem foreigns_panic {ks : List (String × (Backend.St → Backend.St))} {P : Program} (h : ForeignsOk ks P)
    (hn : ks.lookup panicSym = none) (K : Backend.St → Backend.St) : ForeignsOk ((panicSym, K) :: ks) P := by
  intro f hf g hg
  obtain ⟨h1, h2⟩ := h f hf g hg
  refine ⟨h1, fun vals hl s hp hI => ?_⟩
  obtain ⟨eff, he, h3⟩ := h2 vals hl s hp hI
  refine ⟨eff, ?_, h3⟩
  rw [List.lookup_cons]
  split
  · next hh => rw [eq_of_beq hh, hn] at he; cases he
  · exact he

/-! ## The linked `rattle_panic`

`void rattle_panic(void) { g_panicked = 1u; }` of the harnesses. The C compiler makes three ops of it, the same in every image built so far:

    rts
    st _g_panicked, +1
    nop

The scalar machine's ops have no store of a constant at an absolute address, so that op gets its meaning here
(`stSym`); the two others are the machine's own. The store is the assumption of this section. -/

/-- An op of the routine: one of the scalar machine, or `st SYM, V` with the symbol at half-word `x`. -/
inductive COp where
  | op (o : Op)
  | stSym (x : Nat) (v : Word)

def COp.step (s : Backend.St) : COp → Backend.St
  | .op o => Backend.step s o
  | .stSym x v => { age s with mem := writeWord s.mem x v }

/-- The routine, with `g_panicked` at half-word `x`. -/
def panicCode (x : Nat) : List COp := [.op .rts, .stSym x 1#32, .op .nop]

/-- The effect: `g_panicked` is 1, and nothing else changes. -/
def panicSet (x : Nat) (s : Backend.St) : Backend.St := { s with mem := writeWord s.mem x 1#32 }

omit [Vspa.Backend.Outs] in
/-- **The routine's three ops have this effect**: called with the return address `ret` on the return stack, control is at `ret`
behind them, the stack popped, and `panicSet` done. -/
theorem panicCode_run (x : Nat) (s : Backend.St) (hq : s.Quiet) (hj : s.jump = none) (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest) :
    (panicCode x).foldl (fun s op => advance (op.step s)) s = { panicSet x s with pc := ret, rs := rest } := by
  obtain ⟨hp, hf⟩ := hq
  obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap⟩ := s
  simp only at hp hf hj hrs; subst hp hf hj hrs
  simp [panicCode, COp.step, Backend.step, Backend.exec, age, advance, panicSet]

omit [Vspa.Backend.Outs] in
/-- **It keeps what `PanicC` asks**, with `g_panicked` as its only variable and no stack of its own. -/
theorem panicCode_ok (x : Nat) : PanicC (panicSet x) (fun h => h - h % 2 = x - x % 2) 0 :=
  ⟨fun _ h => h, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun s _ _ hv => writeWord_other _ _ _ _ hv⟩

omit [Vspa.Backend.Outs] in
theorem panicSet_pc (x : Nat) (s : Backend.St) (pc : Nat) : panicSet x { s with pc := pc } = { panicSet x s with pc := pc } := rfl

end Vspa.Pack.ProgPacked
