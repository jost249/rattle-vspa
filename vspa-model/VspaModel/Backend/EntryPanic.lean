/-
The C entry stub around a function that may panic (docs/PROOFS.md).

`entry_homes_ok` (EntryHomes) follows a run that returns. Here the function meets `FnRunP`, so a run that ends in an
`abort` or in a failed check is followed as well: up to the call of `rattle_panic` (`entry_homesP`), over that call and
through the stub's panic exit back to C (`panic_back`).
-/
import VspaModel.Backend.EntryHomes

variable [Vspa.Backend.Outs]

namespace Vspa.Backend.Mir
open Vspa.Backend

/-! ## The registers that nobody writes -/

/-- `g8`, and those of `g9` to `g11` that the stub does not save. -/
def keptFree (kept : List (Nat × Nat)) (j : G) : Prop := 8 ≤ j.val ∧ ∀ q ∈ kept, gk q.1 ≠ j

omit [Vspa.Backend.Outs] in
theorem keptFrom_mem : ∀ (rs : List Nat) (n i : Nat), i ∈ rs → ∃ k, (i, k) ∈ keptFrom rs n
  | [], _, _, h => absurd h List.not_mem_nil
  | r :: rs, n, i, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨n, List.mem_cons_self⟩
    · obtain ⟨k, hk⟩ := keptFrom_mem rs (n + 1) i h
      exact ⟨k, List.mem_cons_of_mem _ hk⟩

omit [Vspa.Backend.Outs] in
/-- No function has such a register as a home. -/
theorem keptOf_free {als : List (String × Alloc)} {x : String × Alloc} (hx : x ∈ als) (h8 : ∀ l, x.2.home l ≠ .reg 8)
    {j : G} (hj : keptFree (keptOf als) j) (l : Nat) : x.2.home l ≠ .reg j := by
  intro hl
  obtain ⟨h1, h2⟩ := hj
  have hj12 := j.isLt
  by_cases he : j.val = 8
  · exact h8 l (by rw [hl, show j = 8 from Fin.ext he])
  have hin : (x.2.inReg (8 + (j.val - 8))).has l = true := by
    rw [show 8 + (j.val - 8) = j.val by omega]; exact Alloc.home_reg hl
  have hmem : (j.val - 8) ∈ [1, 2, 3].filter fun j => als.any fun x => !(Nat.beq (x.2.inReg (8 + j)) 0) := by
    refine List.mem_filter.mpr ⟨by simp; omega, List.any_eq_true.mpr ⟨x, hx, ?_⟩⟩
    cases hb : Nat.beq (x.2.inReg (8 + (j.val - 8))) 0 with
    | false => rfl
    | true => rw [Nat.eq_of_beq_eq_true hb, LSet.not_has_zero] at hin; cases hin
  obtain ⟨k, hk⟩ := keptFrom_mem _ 0 _ hmem
  exact h2 _ hk (Fin.ext (by rw [gk_val (by omega)]; omega))

/-! ## The stub -/

omit [Vspa.Backend.Outs] in
/-- The stub's words lie between C's `sp` and the `sp` of the called function. -/
theorem KeptAt.of_mem {kept : List (Nat × Nat)} (hk : KeptOk kept) {s t u : St} (hsp : s.sp.toNat + 73 < 2 ^ 19) (hev : s.sp.toNat % 2 = 0)
    (h : KeptAt kept s t) (h8 : u.g g8 = t.g g8)
    (hm : ∀ x, s.sp.toNat ≤ x → x < s.sp.toNat + 2 + keptSize kept → u.mem x = t.mem x) : KeptAt kept s u := by
  have hs8 := keptSize_le hk
  obtain ⟨k1, k2, k3⟩ := h
  have e : (s.sp + 2#32 + BitVec.ofNat 32 (keptSize kept)).toNat = s.sp.toNat + 2 + keptSize kept := by
    rw [BitVec.toNat_add, sp_add2 s.sp (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := keptSize kept) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨h8.trans k1, Eq.trans ?_ k2, fun p hp => Eq.trans ?_ (k3 p hp)⟩
  · exact readWord_eqOn _ _ _ (hm _ (by omega) (by omega)) (hm _ (by omega) (by omega))
  · have h1 := hk.low p hp
    have h2 : keptSize kept = 2 * kept.length + 2 := by
      unfold keptSize; cases kept with
      | nil => cases hp
      | cons => rfl
    have h4 := keptSize_even kept
    have h3 : slotH (s.sp + 2#32 + BitVec.ofNat 32 (keptSize kept)) p.2 =
      (s.sp + 2#32 + BitVec.ofNat 32 (keptSize kept)).toNat - 2 * (p.2 + 2) := rfl
    exact readWord_eqOn _ _ _ (hm _ (by omega) (by omega)) (hm _ (by omega) (by omega))

/-- Where a run called from C with `sp` may write: the free stack, with the stub's words, and `Gd`. -/
def CIn (lim : Word) (Gd : Nat → Bool) (sp : Nat) (x : Nat) : Prop := x < sp ∨ (lim.toNat ≤ x ∧ sp + 10 ≤ x) → Gd x = true

/-- A run called from C at `s` stands at a call of `rattle_panic`, and everything the panic exit needs is in place.
Outside the free stack only `Gd` may have changed, at any step, and in the called routines `H`. -/
def AtPanic (prog : Array Op) (kern : List (String × (St → St))) (H : String → Nat → Prop) (Gd : Nat → Bool) (lim : Word) (kept : List (Nat × Nat))
    (ovf exit : Nat) (s t : St) : Prop :=
  StepsIn (CIn lim Gd s.sp.toNat) H prog kern s t ∧ t.jump = none ∧ t.trap = false ∧ (t.pc = ovf ∨ Placed prog t.pc (ovfCode exit)) ∧ t.Quiet ∧ t.rs = s.rs ∧
    KeptAt kept s t ∧ (∀ j, keptFree kept j → j ≠ g8 → t.g j = s.g j) ∧ (homesSp kept s.sp).toNat ≤ t.sp.toNat ∧
    (t.sp.toNat ≤ lim.toNat ∨ t.sp.toNat ≤ s.sp.toNat + 73) ∧
    ∀ x, x < s.sp.toNat ∨ (lim.toNat ≤ x ∧ s.sp.toNat + 10 ≤ x) → Gd x = false → (∀ n, ¬ H n x) → t.mem x = s.mem x

/-- **The whole stub**, as `entry_homes_ok`, for a function that may panic. `Go` is the guard for the memory outside: `hFn`
says which words may be in `Gd` alone. -/
theorem entry_homesP {P : Program} {prog : Array Op}
    {Gd Go : Nat → Bool} {lim : Word} {o : Pan}
    {chk : String → Bool} {need : String → Nat} {kern : List (String × (St → St))}
    {F : Nat} {g : Fn} {E : St → Nat → (Nat → Word) → Prop} {fuel : Nat}
    (hFn : FnRunA P prog kern chk need o Gd Go lim F g E fuel)
    (hsub : ∀ h, Go h = true → Gd h = true)
    {kept : List (Nat × Nat)} (hk : KeptOk kept) (hfull : o.full) (hhi : o.hi = lim.toNat) (hfree : o.free = keptFree kept)
    (at_ : Nat) (ks : List CArg)
    (hP : Placed prog at_ (cEntryH kept at_ F ks lim (need g.name + 2 * (ks.length - 6)) o.ovf))
    (hpar : g.params ≤ ks.length)
    (hptr : ∀ i, i < ks.length → (cSlot ks i).1 = false → (cSlot ks i).2 < 6)
    (hc4 : at_ + (cEntryH kept at_ F ks lim (need g.name + 2 * (ks.length - 6)) o.ovf).length < 2 ^ 32)
    (s : St) (hpc : s.pc = at_) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest)
    (hsp : s.sp.toNat + 73 < 2 ^ 19) (hneed : need g.name + 2 * (ks.length - 6) ≤ 2 ^ 30)
    (hev0 : s.sp.toNat % 2 = 0) (hcs : 2 * ks.length ≤ s.sp.toNat)
    (hl : lim.toNat < 2 ^ 19) (hsb : spMax ≤ s.sp.toNat)
    (top : Nat) (e : Nat → Word) (m : Nat → Half) (r : Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ h, Gd h = true → s.mem h = m h)
    (hGd : Room lim (homesSp kept s.sp) (need g.name + 2 * (ks.length - 6)) → ∀ h, Gd h = true →
      h < s.sp.toNat ∨ (homesSp kept s.sp).toNat + 2 * (ks.length - 6) ≤ h)
    (hE : Room lim (homesSp kept s.sp) (need g.name + 2 * (ks.length - 6)) → ∀ u : St,
      u.sp = homesSp kept s.sp + BitVec.ofNat 32 (2 * (ks.length - 6)) →
      (∀ i, i < g.params → entryArg u i = cArgValS ks s i) → E u top e)
    (hx : execG Gd P fuel top g.body e m = some (r, e1, m1)) (hr : r = .abort ∨ ∃ v, r = .ret v) (hH : o.Hid Go lim s.sp.toNat) :
    (∃ t, AtPanic prog kern o.hid Go lim kept o.ovf o.exit s t) ∨
    ∃ t, StepsIn (CIn lim Go s.sp.toNat) o.hid prog kern s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧
      endVal r t ∧ (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧
      (∀ x, x < s.sp.toNat ∨ (lim.toNat ≤ x ∧ s.sp.toNat + 10 ≤ x) → Go x = false → (∀ n, ¬ o.hid n x) → t.mem x = s.mem x) ∧ t.jump = none ∧ t.trap = false ∧
      (∀ h, Gd h = true → t.mem h = m1 h) := by
  obtain ⟨t, hrun, tsp, trs, tq, tj, tt, ta', tg, tk, tm, tr, tn⟩ :=
    entry_checkH prog hk at_ F ks lim _ o.ovf hP s hpc hq hj ht hsp hev0 hneed hl
  obtain ⟨b1, b2, b3⟩ := homesSp_bounds hk s.sp (by omega)
  have hs8 := keptSize_le hk
  have hrun := hrun kern (CIn lim Go s.sp.toNat) o.hid fun h h1 h2 w => by omega
  have hin : ∀ b, s.sp.toNat ≤ b → ∀ x, (o.at b).In Go x → CIn lim Go s.sp.toNat x := fun b hb x q w =>
    q hfull (w.imp (fun q => by show x < b; omega) fun q => ⟨hfull, by show o.hi ≤ x; rw [hhi]; exact q.1⟩)
  have hj6 : ∀ j : G, 8 ≤ j.val → j ≠ 6 := fun j h h6 => by rw [h6] at h; exact absurd h (by decide)
  by_cases hR : Room lim t.sp (need g.name + 2 * (ks.length - 6))
  case neg =>
    exact .inl ⟨t, hrun, tj, tt, .inl (tn hR), tq, trs, tk, fun j h1 h2 => tg j h2 (hj6 j h1.1),
      by rw [tsp]; exact Nat.le_refl _, .inr (by rw [tsp]; exact b2), fun x hh _ _ => tm x (hh.imp id fun q => by omega)⟩
  have hR' := hR
  rw [tsp] at hR'
  have h0 := hR'.1
  have hG := hGd hR'
  have hL := hP.right.right
  simp only [List.length_append, List.length_cons, List.length_nil, cEntryH, callOps] at hc4
  rcases entry_restP (fun _ => by rw [hhi]; exact Nat.le_refl _) hFn hsub (at_ + (entryHeadH kept lim (need g.name + 2 * (ks.length - 6))).length + 3) ks hL.left hL.right.left
      hL.right.right.left hpar hptr (by omega) s ret rest hrs hev0 hcs hl hsb t (tr hR) tq tj tt (by rw [tsp]; exact b3)
      (by rw [tsp]; omega) tk.1 trs tg ta' (fun h hh => tm h (.inl hh)) tk.2.1 hR top e m r e1 m1
      (fun h hh => by rw [← hAg h hh]; exact tm h ((hG h hh).imp id fun h => by omega)) (by rw [tsp]; exact hG)
      (fun u h1 h2 h3 => hE hR' u (by rw [h1, tsp])
        (argsH_read ks s u t.sp t.mem g.params hpar (by rw [tsp]; omega) (by rw [tsp]; omega) h1 h2 h3)) hx hr (fun _ => hfull) hH with
    ⟨u, u1, u2, u3, u4, u5⟩ | ⟨T, hT, a1, a2, a3, a4, a5, a6, a7⟩
  · obtain ⟨v1, v2, v3⟩ := u5 hfull
    have v4 : u.sp.toNat ≤ lim.toNat := by have : u.sp.toNat ≤ o.hi := v2.2; omega
    have v2 : t.sp.toNat ≤ u.sp.toNat := v2.1
    have hg : ∀ j, keptFree kept j → u.g j = t.g j := fun j h => v3.g j (by show o.free j; rw [hfree]; exact h)
    refine .inl ⟨u, hrun.trans (u1.mono (hin _ (by rw [tsp]; omega))), u2, u3, u4.imp id fun h => h.2, v1, v3.rs.trans trs, ?_,
      fun j h1 h2 => (hg j h1).trans (tg j h2 (hj6 j h1.1)), by rw [← tsp]; exact v2, .inl v4, fun x hh hgx hhx => ?_⟩
    · refine tk.of_mem hk hsp hev0 (hg g8 ⟨by decide, fun q hq => gk_ne8 (hk.reg q hq)⟩) fun x h1 h2 => ?_
      refine v3.mem x ⟨fun m q => by have := (hH m x q).1; omega, .inl (by show x < t.sp.toNat; rw [tsp]; omega)⟩ ?_
      cases hgx : Go x with
      | false => rfl
      | true => rcases hG x (hsub x hgx) with h | h <;> omega
    · refine (v3.mem x ⟨hhx, ?_⟩ hgx).trans (tm x (hh.imp id fun q => by omega))
      exact hh.imp (fun q => by show x < t.sp.toNat; rw [tsp]; omega) fun q => ⟨hfull, by show o.hi ≤ x; rw [hhi]; exact q.1⟩
  · exact .inr ⟨T, hrun.trans (hT.mono (hin _ (Nat.le_refl _))), a1, a2, a3, a4, a5, fun x hh hgx hhx =>
      (a6 x ⟨hhx, hh.imp id fun q => ⟨hfull, by show o.hi ≤ x; rw [hhi]; exact q.1⟩⟩ hgx).trans (tm x (hh.imp id fun q => by omega)), a7⟩

/-! ## The panic -/

/-- **What the C routine `rattle_panic` must keep**: the C ABI's registers, and the all memory but its own
variables `V` and the `d` half-words of stack it uses. Its effect is `K`. -/
structure PanicC (K : St → St) (V : Nat → Prop) (d : Nat) : Prop where
  quiet : ∀ s, s.Quiet → (K s).Quiet
  jump : ∀ s, (K s).jump = s.jump
  trap : ∀ s, (K s).trap = s.trap
  rs : ∀ s, (K s).rs = s.rs
  g : ∀ s (j : G), 8 ≤ j.val → (K s).g j = s.g j
  mem : ∀ s x, x < s.sp.toNat ∨ s.sp.toNat + d ≤ x → ¬ V x → (K s).mem x = s.mem x

/-- **From the panic back to C**: `rattle_panic` runs, then the stub's panic exit, and C has its `sp` and its `g8` to `g11`.
Memory and `g0` are as `rattle_panic` left them; `u` is the state it was called in. What it writes is in `W`, or hidden (`H`). -/
theorem panic_back {prog : Array Op} {kern : List (String × (St → St))} {H : String → Nat → Prop} {Gd : Nat → Bool} {lim : Word} {kept : List (Nat × Nat)}
    (hk : KeptOk kept) {ovf exit : Nat} (hovf : Placed prog ovf (ovfCode exit)) (hexit : Placed prog exit (panicBack kept))
    {K : St → St} {V : Nat → Prop} {d : Nat} (hK : kern.lookup panicSym = some K) (hC : PanicC K V d)
    {W : Nat → Prop} (hW : ∀ x, V x → W x ∨ H panicSym x) {s t : St}
    (hV : ∀ x, V x → x < s.sp.toNat ∨ (homesSp kept s.sp).toNat ≤ x)
    (h : AtPanic prog kern H Gd lim kept ovf exit s t) (hsp : s.sp.toNat + 73 < 2 ^ 19) (hev : s.sp.toNat % 2 = 0)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest) :
    ∃ u T, u.mem = t.mem ∧ u.sp = t.sp ∧
      StepsIn (fun x => CIn lim Gd s.sp.toNat x ∨ W x ∨ (t.sp.toNat ≤ x ∧ x < t.sp.toNat + d)) H prog kern s T ∧ T.pc = ret ∧ T.rs = rest ∧ T.sp = s.sp ∧ T.mem = (K u).mem ∧
      T.g (wr 0) = (K u).g (wr 0) ∧ (∀ j : G, 8 ≤ j.val → T.g j = s.g j) ∧ T.jump = none ∧ T.trap = false := by
  obtain ⟨h1, hj, ht, hpc, hq, hrst, hka, hg, hspt, -, -⟩ := h
  obtain ⟨b1, -, -⟩ := homesSp_bounds hk s.sp (by omega)
  have hP : Placed prog t.pc (ovfCode exit) := hpc.elim (fun h => h ▸ hovf) id
  have p0 : prog[t.pc]? = some (.jsrExt panicSym) := by simpa [ovfCode] using hP 0 (by simp [ovfCode])
  have p3 : prog[t.pc + 3]? = some (.jmp exit) := by simpa [ovfCode] using hP 3 (by simp [ovfCode])
  have p4 : prog[t.pc + 3 + 1]? = some .nop := by simpa [ovfCode] using hP 4 (by simp [ovfCode])
  have p5 : prog[t.pc + 3 + 2]? = some .nop := by simpa [ovfCode] using hP 5 (by simp [ovfCode])
  have hrun := fun f => run_jsrExt prog t panicSym f p0 hq hj ht
  let u := kentry { t with trap := true, pc := t.pc + 1 }
  have hu : u = { t with trap := false, jump := none, pc := t.pc + 1 } := kentry_eq _ hq
  let v : St := { K u with pc := t.pc + 3 }
  have huq : u.Quiet := by rw [hu]; exact hq
  have hvq : v.Quiet := hC.quiet u huq
  have hvj : v.jump = none := (hC.jump u).trans (by rw [hu])
  have hvt : v.trap = false := (hC.trap u).trans (by rw [hu])
  have hvrs : v.rs = ret :: rest := (hC.rs u).trans (by rw [hu]; exact hrst.trans hrs)
  have hvg : ∀ j : G, 8 ≤ j.val → v.g j = t.g j := fun j h => (hC.g u j h).trans (by rw [hu])
  let R : Nat → Prop := fun x => CIn lim Gd s.sp.toNat x ∨ W x ∨ (t.sp.toNat ≤ x ∧ x < t.sp.toNat + d)
  have hsv : StepsIn R H prog kern t v := .run 1 hrun (fun i hi => .of_eq (run_stores i t fun k hk' o ho => by
      obtain rfl : k = 0 := by omega
      rw [show Backend.run prog 0 t = t from rfl, p0] at ho; cases ho; rfl))
    (.hop rfl (by simpa using p0) hK ⟨fun x hx' => by
      have hx : ¬ R x := fun h => hx' (.inl h)
      show (K u).mem x = t.mem x
      rw [hC.mem u x (by
        have h : ¬ (t.sp.toNat ≤ x ∧ x < t.sp.toNat + d) := fun h => hx (.inr (.inr h))
        rw [hu]; show x < t.sp.toNat ∨ t.sp.toNat + d ≤ x; omega) (fun h => (hW x h).elim (fun h => hx (.inr (.inl h))) fun h => hx' (.inr h)), hu],
      fun x h => (outAt_taken (by decide) (by decide) _ x h).elim⟩ (StepsIn.refl _))
  let w : St := { v with pc := exit }
  have hsw : StepsIn R H prog kern v w := .jump3 rfl p3 p4 p5 rfl hvj hvt fun f => by
    exact run_jmp prog v (t.pc + 3) exit f rfl p3 p4 p5 hvq hvj hvt
  have hkw : KeptAt kept s w := by
    refine hka.of_mem hk hsp hev (hvg g8 (by decide)) fun x h1 h2 => ?_
    show (K u).mem x = t.mem x
    rw [hC.mem u x (.inl (by rw [hu]; show x < t.sp.toNat; omega)) fun hv => by have := hV x hv; omega, hu]
  obtain ⟨T, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ :=
    panic_exit_ok (kern := kern) hk exit hexit s w hkw hsp rfl hvq hvj hvt ret rest hvrs
  have hgk : ∀ p ∈ kept, 8 < (gk p.1).val := fun p hp => by
    rcases hk.reg p hp with h | h | h <;> rw [h] <;> decide
  refine ⟨u, T, by rw [hu], by rw [hu], (((h1.mono fun _ h => .inl h).trans hsv).trans hsw).trans (c1 R H), c2, c3, c4, c5, c8 _ (by decide) fun p hp h => ?_, fun j hj8 => ?_, c9, c10⟩
  · have := hgk p hp; rw [h] at this; exact absurd this (by decide)
  · by_cases he : j = g8
    · rw [he]; exact c6
    · by_cases hin : ∃ q ∈ kept, gk q.1 = j
      · obtain ⟨q, hq1, hq2⟩ := hin; rw [← hq2]; exact c7 q hq1
      · have hn : ∀ q ∈ kept, gk q.1 ≠ j := fun q h1 h2 => hin ⟨q, h1, h2⟩
        exact ((c8 j he hn).trans (hvg j hj8)).trans (hg j ⟨hj8, hn⟩ he)

end Vspa.Backend.Mir
