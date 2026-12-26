/-
A compiled and packed program that C calls without a stub and without a stack check (docs/BACKEND.md): the entry function is all of it, and
it calls C routines only (Pack/DirectEntry.lean).

- `Prg.direct_source`: a run of C's call in the MIR that Rattle hands over is a run of the packed code's ops. It returns; there is no panic.
- `Prg.packed_direct`: the same for the packed code, the C routines as effects.
- `Prg.full_direct`: the same on `Machine/Full.lean`, with the kernels' own runs.

Each asks for `Room lim sp p.entry.directSize`: the frame, which is all the stack that the program uses, ends below the limit. A stub would check
this at run time; here it has to be shown for the linked image. The C routines' own stack is not in it, as the kernels with a proof use none.
-/
import VspaModel.Pack.DataMemory
import VspaModel.Pack.FullTotal

variable [Vspa.Backend.Own]

namespace Vspa.Pack.ProgPacked
open Vspa.Backend Vspa.Backend.Mir Vspa.Backend.FullStep Vspa.Pack.BlockRun Vspa.Pack.BlockCheck Vspa.Pack.PackedMachine
  Vspa.Pack.FullRun
open Vspa.Machine.Full (halfAt)

namespace Prg
variable {p : Prg}

/-- **The entry without a stub does what C's call of it in `P` does**, and returns. -/
theorem direct_source {P : Program} {lim : Word} (hD : p.directOn lim = true) (hok : p.okP lim = true) (hh : p.homed = true) (hco : p.callOk = true)
    {ks : List (String × (Backend.St → Backend.St))} (hFk : ForeignsOk ks p.fns) (Gd : Nat → Bool) (hGt : p.onData = true → Small Gd lim)
    (hP : Carries Gd P p.fns) (s : Backend.St) (hpc : s.pc = 0) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hsb : spMax ≤ s.sp.toNat) (hev : s.sp.toNat % 2 = 0) (hroom : Room lim s.sp p.entry.directSize)
    (hGd : ∀ x, Gd x = true → x < s.sp.toNat ∨ lim.toNat ≤ x)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest)
    (fuel : Nat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res) (e1 : Nat → Word) (m1 : Nat → Half) (hAg : ∀ x, Gd x = true → s.mem x = m x)
    (hx : execG Gd P fuel (2 * (p.spAt s.sp).toNat) (p.callOf s) e m = some (r, e1, m1)) :
    ∃ t, StepsIn (fun x => x < s.sp.toNat ∨ lim.toNat ≤ x → Gd x = true) noHid (p.opsF lim).toArray ks s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧
      r = .done ∧ t.g (wr 0) = e1 0 ∧ (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ t.jump = none ∧ t.trap = false ∧ (∀ x, Gd x = true → t.mem x = m1 x) ∧
      ∀ x, x < s.sp.toNat ∨ lim.toNat ≤ x → Gd x = false → t.mem x = s.mem x := by
  have ha := directOn_arr hD
  obtain ⟨f, ea, r1, e2, m0, m2, he, hm0, hb, hm2, hr, g1, g2⟩ := body_of_source hok hh hco hroom.2 Gd hP s (by have := hroom.1; omega)
    (fun x hx => (hGd x hx).imp id .inl) fuel e m r e1 m1 hAg hx
  have hG : ∀ x, Gd x = false → p.bodyG Gd s.sp x = false := fun x hg => by
    cases h : p.bodyG Gd s.sp x with
    | false => rfl
    | true => have := (g2 x hg h).1; rw [ha] at this; cases this
  obtain ⟨t, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := direct_steps hD hok hFk (small_arr hGt (T := 2 * (p.frameAt s.sp).toNat) (fun h => by rw [ha] at h; cases h) g2) s hpc hq hj ht hsb hev hroom
    (fun x hx => (g1 x hx).imp id fun h => h.resolve_right fun h => by rw [h.1] at ha; cases ha)
    ret rest hrs f _ ea m0 r1 e2 m2 hm0 he hb (hr.imp id fun ⟨v, q, _⟩ => ⟨v, q⟩)
  rcases hr with q | ⟨v, q1, q2, q3⟩
  · rw [q] at a5; exact Mir.Res.noConfusion a5
  rw [q1] at a5
  refine ⟨t, a1.mono fun x h w => ?_, a2, a3, a4, q2, (Mir.Res.ret.inj a5).symm.trans q3.symm, a6, a7, a8,
    fun x hx => (a9 x (bodyG_of hx)).trans (hm2 x hx), fun x hh hg => a10 x hh (hG x hg)⟩
  cases hg : Gd x with
  | true => rfl
  | false => have := h w; rw [hG x hg] at this; cases this

/-- **`direct_source` for the packed code.** `hroom` is what a stub would check. -/
theorem packed_direct {P : Program} {cs : Packing} {lim : Word} (hD : p.directOn lim = true) (hok : p.okP lim = true) (hh : p.homed = true)
    (hcs : p.packOk cs lim = true) (hco : p.callOk = true)
    {ks : List (String × (Backend.St → Backend.St))} (hFk : ForeignsOk ks p.fns) (hks : KsOk ks) (Gd : Nat → Bool) (hGt : p.onData = true → Small Gd lim)
    (hP : Carries Gd P p.fns) (s : Backend.St) (hpc : s.pc = 0) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hsb : spMax ≤ s.sp.toNat) (hev : s.sp.toNat % 2 = 0) (hroom : Room lim s.sp p.entry.directSize)
    (hGd : ∀ x, Gd x = true → x < s.sp.toNat ∨ lim.toNat ≤ x)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest) (hret : ∀ x ∈ s.rs, (p.ops lim).length ≤ x) (hcalls : s.rs.length + p.returns lim ≤ 16)
    (fuel : Nat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res) (e1 : Nat → Word) (m1 : Nat → Half) (hAg : ∀ x, Gd x = true → s.mem x = m x)
    (hx : execG Gd P fuel (2 * (p.spAt s.sp).toNat) (p.callOf s) e m = some (r, e1, m1)) :
    ∃ t, StepsP (pbOf (p.blks cs lim)) ks s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧
      r = .done ∧ t.g (wr 0) = e1 0 ∧ (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ t.jump = none ∧ t.trap = false ∧ (∀ x, Gd x = true → t.mem x = m1 x) ∧
      ∀ x, x < s.sp.toNat ∨ lim.toNat ≤ x → Gd x = false → t.mem x = s.mem x := by
  obtain ⟨hck, hop, hPK, h0, -⟩ := packOk_spec hcs
  have hout : ∀ x, (p.ops lim).length ≤ x → Bd (opsOf (p.blks cs lim)).toArray (segsOf (p.blks cs lim)) x :=
    fun x hx => Or.inl (Array.getElem?_eq_none (by rw [hop, List.size_toArray, opsF_length]; exact hx))
  have hr1 := hret ret (by rw [hrs]; simp)
  obtain ⟨t, h, a1, a2, a3, a4, a5, a6, a7, a8, a⟩ := direct_source hD hok hh hco hFk Gd hGt hP s hpc hq hj ht hsb hev hroom hGd ret rest hrs fuel e m r e1 m1 hAg hx
  exact ⟨t, packed_steps (segsOf (p.blks cs lim)) hPK hks (by rw [hop]; exact h.any) (hpc ▸ bd_of_isStart hck h0) hq hj ht
    (fun x hx => hout x (hret x hx)) (by rw [hop]; exact returns_room hcalls) (a1 ▸ hout ret hr1) a8, a1, a2, a3, a4, a5, a6, a7, a8, a⟩

/-- **`direct_source` on the whole-program machine**: the text and its kernels' texts run bundle by bundle. -/
theorem full_direct {P : Program} {cs : Packing} {lim : Word} (hD : p.directOn lim = true) (hok : p.okP lim = true) (hh : p.homed = true)
    (hcs : p.packOk cs lim = true) (hco : p.callOk = true)
    (hFk : ∀ e : Ker × Backend.St → Backend.St, (∀ c, CallPreM c → CallOk c.1 c.2 (e c)) → ForeignsOk (ksOf e) p.fns)
    (Gd : Nat → Bool) (hM : InDataMemory Gd lim) (hP : Carries Gd P p.fns) {N : Nat} (hN : (p.ops lim).length = N)
    {kers : List Ker} {sg : Vspa.Machine.Full.Seg} (hT : textOk (pbOf (p.blks cs lim)) N kers sg = true) (I : Image)
    {name : String} (hn : sg.p.labels.lookup name = some 0) (F : FSt) (h : Called F)
    (hsb : spMax ≤ F.sp.toNat) (hev : F.sp.toNat % 2 = 0) (hroom : Room lim F.sp p.entry.directSize)
    (hGd : ∀ x, Gd x = true → x < F.sp.toNat ∨ lim.toNat ≤ x)
    (fuel : Nat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res) (e1 : Nat → Word) (m1 : Nat → Half) (hAg : ∀ x, Gd x = true → halfAt F.m x = m x)
    (hx : execG Gd P fuel (2 * (p.spAt F.sp).toNat) (p.callOf (scalarOf N F)) e m = some (r, e1, m1)) :
    ∃ F' n, (∀ fuel, n ≤ fuel → Vspa.Machine.Full.run (progOf sg I kers) name F fuel = .ok F' ∧
        Vspa.Machine.Full.runN Target.addrBits (progOf sg I kers) name F fuel = .ok F') ∧
      F'.halted = true ∧ F'.out = none ∧ F'.sp = F.sp ∧ r = .done ∧ F'.m.g[0]! = e1 0 ∧
      (∀ j, 8 ≤ j → j < 12 → F'.m.g[j]! = F.m.g[j]!) ∧
      (∀ x, x < F.sp.toNat ∨ lim.toNat ≤ x → Gd x = false → halfAt F'.m x = halfAt F.m x) ∧
      ∀ x, Gd x = true → halfAt F'.m x = m1 x := by
  have hGt := fun (_ : p.onData = true) => hM.small
  obtain ⟨hck, hop, hPK, h0, -⟩ := packOk_spec hcs
  have hsz : (opsOf (p.blks cs lim)).toArray.size = N := by rw [hop, List.size_toArray, opsF_length]; exact hN
  have hrs : (scalarOf N F).rs = N :: List.replicate (F.below - 1) N := by
    show List.replicate F.below N = _
    rw [← List.replicate_succ, Nat.sub_add_cancel h.below]
  obtain ⟨F', t, n, h1, h2, h3, mt, -, p1, p2, p3, p4, p5, p6⟩ := full_run (segsOf (p.blks cs lim)) hPK hsz
    (fun x => pbOf_out hck) (MemRun.memOk_of_check hck) hT I F h (bd_of_isStart hck h0)
    (fun t => t.sp = (scalarOf N F).sp ∧ r = .done ∧ t.g (wr 0) = e1 0 ∧ (∀ j : G, 8 ≤ j.val → t.g j = (scalarOf N F).g j) ∧
      (∀ x, x < (scalarOf N F).sp.toNat ∨ lim.toNat ≤ x → Gd x = false → t.mem x = (scalarOf N F).mem x) ∧
      ∀ x, Gd x = true → t.mem x = m1 x)
    (fun eff heff => by
      obtain ⟨t, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := direct_source hD hok hh hco (hFk eff heff) Gd hGt hP (scalarOf N F) rfl ⟨rfl, rfl⟩ rfl rfl
        hsb hev hroom hGd N _ hrs fuel e m r e1 m1 hAg hx
      exact ⟨t, by rw [hop]; exact a1.any, ⟨a9, by rw [hop, a2]; exact Array.getElem?_eq_none (by rw [List.size_toArray, opsF_length]; omega)⟩,
        by rw [a3, hrs]; rfl, a4, a5, a6, a7, a11, a10⟩) hn
  refine ⟨F', n, h1, h2, h3, mt.sp.trans p1, p2, (mt.regs.g 0).trans p3, fun j h8 hj => ?_, fun x hx hg => ?_, fun x hg => ?_⟩
  · exact (mt.regs.g ⟨j, hj⟩).trans (p4 ⟨j, hj⟩ h8)
  · rw [halfAt_eq mt.regs]; exact p5 x hx hg
  · rw [halfAt_eq mt.regs]; exact p6 x hg

end Prg

end Vspa.Pack.ProgPacked
