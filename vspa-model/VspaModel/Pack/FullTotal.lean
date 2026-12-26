/-
Every run of a compiled and packed program with homes, on the whole-program machine (docs/PROOFS.md, "The kernels in
the run").

`Prg.full_total` and `Prg.full_source` are `Prg.packed_total` and `Prg.packed_source` (`ProgPanic.lean`) for the run of
the text on `Full.step`: the kernels run, and so does `rattle_panic`. They hold for functions that check their own
frame, and for runs that end in a panic. On `rattle_panic` there is no premise any more but where its variable lies.
-/
import VspaModel.Pack.DataMemory
import VspaModel.Pack.BitsRun

variable [Vspa.Backend.Own]

namespace Vspa.Pack.ProgPacked
open Vspa.Backend Vspa.Backend.Mir Vspa.Backend.FullStep Vspa.Pack.BlockRun Vspa.Pack.BlockCheck Vspa.Pack.PackedMachine
  Vspa.Pack.FullRun
open Vspa.Machine.Full (halfAt)

namespace Prg
variable {p : Prg}

/-- What C finds after the call, `F` before it and `F'` after it. `Ret` says what is known when the program returned; `x` is where
`g_panicked` lies. -/
structure Back (lim : Word) (Gd : Nat → Bool) (x : Nat) (F F' : FSt) (Ret : Prop) : Prop where
  halted : F'.halted = true
  out : F'.out = none
  sp : F'.sp = F.sp
  g8 : ∀ j, 8 ≤ j → j < 12 → F'.m.g[j]! = F.m.g[j]!
  /-- Memory outside the free stack is as before, but for the guarded region and, after a panic, `g_panicked`. -/
  mem : ∀ y, y < F.sp.toNat ∨ lim.toNat + stackReserve ≤ y → Gd y = false → y / 2 ≠ x / 2 → halfAt F'.m y = halfAt F.m y
  ends : (Ret ∧ (x < F.sp.toNat ∨ lim.toNat + stackReserve ≤ x → Gd x = false → Gd (x + 1) = false →
      F'.m.memWord (x / 2) = F.m.memWord (x / 2))) ∨ F'.m.memWord (x / 2) = 1#32

/-- **What is known of every state of a run of the program from C's call at `F`** (`Vis`): in the program's own text, in a kernel and at every call, memory is that of
`F` but for the free stack, `Gd`, and the word `g_panicked` at `x`. `N` is the number of the program's ops. -/
abbrev Known (p : Prg) (cs : Packing) (lim : Word) (N : Nat) (sg : Vspa.Machine.Full.Seg) (I : Image) (kers : List Ker) (Gd : Nat → Bool) (x : Nat) (F : FSt) :
    FSt → Prop :=
  Vis (txtOf (pbOf (p.blks cs lim)) N sg I kers [panicSeg x]) I [panicAux x] (N :: List.replicate (F.below - 1) N)
    (SameOut (Wr lim F.sp.toNat Gd fun y => y - y % 2 = x - x % 2) (halfAt F.m))

/-- `full_total` with a second guard `Go`, for the memory outside: the words that only `Gd` has are in stack arrays of the entry function. -/
theorem full_totalA {cs : Packing} {lim : Word} (hok : p.ok lim = true) (hh : p.homed = true) (hcs : p.packOk cs lim = true)
    (hlow : lim.toNat + 73 < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    (hFk : ∀ e : Ker × Backend.St → Backend.St, (∀ c, CallPreM c → CallOk c.1 c.2 (e c)) → ForeignsOk (ksOf e) p.fns)
    (Gd : Nat → Bool) {Go : Nat → Bool} (hGt : p.onData = true → Small Go lim) {N : Nat} (hN : (p.ops lim).length = N)
    {kers : List Ker} {sg : Vspa.Machine.Full.Seg} (hT : textOkP (pbOf (p.blks cs lim)) N kers sg = true) (I : Image)
    {x : Nat} (hx2 : x % 2 = 0) {name : String} (hn : sg.p.labels.lookup name = some 0) (F : FSt) (h : Called F)
    (hV : x < F.sp.toNat ∨ (p.spAt F.sp).toNat ≤ x)
    (hsb : spMax ≤ F.sp.toNat) (hsl : F.sp.toNat ≤ lim.toNat) (hev : F.sp.toNat % 2 = 0)
    (hcs2 : 2 * p.kinds.length ≤ F.sp.toNat)
    (hGd : ∀ x, Gd x = true → x < F.sp.toNat ∨ lim.toNat ≤ x ∨ p.InArr F.sp x)
    (hsub : ∀ x, Go x = true → Gd x = true) (hGo : ∀ x, Go x = false → Gd x = true → p.arr = true ∧ p.entry.arrAt (2 * (p.frameAt F.sp).toNat) x = true)
    (fuel top : Nat) (htop : p.arr = true → top = 2 * (p.frameAt F.sp).toNat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res)
    (e1 : Nat → Word) (m1 : Nat → Half) (hAg : ∀ x, Gd x = true → halfAt F.m x = m x)
    (he : ∀ i, i < p.entry.params → e i = cArgValS p.kinds (scalarOf N F) i)
    (hx : execG Gd p.fns fuel top p.entry.body e m = some (r, e1, m1)) (hr : r = .abort ∨ ∃ v, r = .ret v) :
    ∃ F' n, (∀ fuel, n ≤ fuel → Vspa.Machine.Full.run (progOf sg I kers [panicSeg x]) name F fuel = .ok F' ∧
        Vspa.Machine.Full.runN Target.addrBits (progOf sg I kers [panicSeg x]) name F fuel = .ok F') ∧
      Through (progOf sg I kers [panicSeg x]) (Known p cs lim N sg I kers Go x F) { F with seg := 0, m := { F.m with pc := 0 } } F' ∧
      Back lim Go x F F' (r = .ret F'.m.g[0]! ∧ ∀ y, Gd y = true → halfAt F'.m y = m1 y) := by
  obtain ⟨hck, hop, hPK, h0, h40⟩ := packOk_spec hcs
  have hsz : (opsOf (p.blks cs lim)).toArray.size = N := by rw [hop, List.size_toArray, opsF_length]; exact hN
  have hrs : (scalarOf N F).rs = N :: List.replicate (F.below - 1) N := by
    show List.replicate F.below N = _
    rw [← List.replicate_succ, Nat.sub_add_cancel h.below]
  obtain ⟨F', t, n, h1, rw_, h2, h3, mt, -, p1, p2, p3⟩ := full_runP (segsOf (p.blks cs lim)) hPK hsz
    (fun x => pbOf_out hck) (MemRun.memOk_of_check hck) hT I hx2 F h (bd_of_isStart hck h0)
    (fun t => t.sp = (scalarOf N F).sp ∧ (∀ j : G, 8 ≤ j.val → t.g j = (scalarOf N F).g j) ∧
      ((r = .ret (t.g (wr 0)) ∧ (∀ x, Gd x = true → t.mem x = m1 x) ∧
          ∀ y, y < (scalarOf N F).sp.toNat ∨ lim.toNat + stackReserve ≤ y → Go y = false → t.mem y = (scalarOf N F).mem y) ∨
        ((∃ u : Backend.St, t.mem = (panicSet x u).mem ∧ t.g (wr 0) = (panicSet x u).g (wr 0)) ∧
          ∀ y, y < (scalarOf N F).sp.toNat ∨ lim.toNat + stackReserve ≤ y → Go y = false → ¬ y - y % 2 = x - x % 2 →
            t.mem y = (scalarOf N F).mem y)))
    (fun eff heff => by
      have hnl : (ksOf eff).lookup panicSym = none := by
        cases hl : (ksOf eff).lookup panicSym with
        | none => rfl
        | some f => obtain ⟨k, hk, -⟩ := ksOf_mem eff _ _ hl; exact absurd hk.symm (sym_ne k)
      obtain ⟨t, W, b1, b2, b3, b4, b5, b6, b7, b8⟩ := steps_totalIn hok hh (by omega) hfr (foreigns_panic (hFk eff heff) hnl (panicSet x)) Gd hGt
        (by rw [lookup_panic, if_pos rfl]) (panicCode_ok x) (by decide) (scalarOf N F) rfl ⟨rfl, rfl⟩ rfl rfl
        (fun y hy => by
          have hs : (p.spAt F.sp).toNat % 2 = 0 ∨ (p.spAt F.sp).toNat % 2 = 1 := by omega
          have e : y = x ∨ y = x + 1 := by have : y - y % 2 = x - x % 2 := hy; omega
          show y < F.sp.toNat ∨ (p.spAt F.sp).toNat ≤ y
          rcases hV with h | h
          · left; omega
          · right; omega)
        N _ hrs (Nat.le_of_eq hN) hsb hsl (by show F.sp.toNat + 73 < _; omega) hev hcs2 hGd hsub hGo fuel top htop e m r e1 m1 hAg he hx hr
      exact ⟨t, by rw [hop]; exact b1.mono (Wr.toV (b8.imp (fun h => h.1) fun h => h.1)), ⟨b7, by rw [hop, b2]; exact Array.getElem?_eq_none (by rw [List.size_toArray, opsF_length]; omega)⟩,
        by rw [b3, hrs]; rfl, b4, b5, b8.imp (fun h => h.2) fun h => h.2⟩) hn
  have hw : ∀ (s : Backend.St) (m : MSt), Regs s m → ∀ w, m.memWord w = readWord s.mem (2 * w) := fun _ _ h => h.mem
  have mF := (scalarOf_match h N).regs
  refine ⟨F', n, runs_bits (Bool.and_eq_true _ _ ▸ hT : _ ∧ _).1 hn (panicAux_still x) rw_ h2 h1, rw_, h2, h3, mt.sp.trans p1, fun j h8 hj => (mt.regs.g ⟨j, hj⟩).trans (p2 ⟨j, hj⟩ h8), fun y hy hg hyx => ?_, ?_⟩
  · rw [halfAt_eq mt.regs]
    rcases p3 with ⟨-, -, q⟩ | ⟨-, q⟩
    · exact q y hy hg
    · exact q y hy hg (by omega)
  · rcases p3 with ⟨q1, q2, q3⟩ | ⟨⟨u, q1, -⟩, -⟩
    · refine .inl ⟨⟨q1.trans (congrArg Mir.Res.ret (mt.regs.g 0).symm), fun y hg => by rw [halfAt_eq mt.regs]; exact q2 y hg⟩, fun ho g1 g2 => ?_⟩
      have hx' : 2 * (x / 2) = x := by omega
      have hlen : lim.toNat + stackReserve ≤ x → lim.toNat + stackReserve ≤ x + 1 := fun h => by omega
      rw [hw _ _ mt.regs, hw _ _ mF, hx', readWord_eqOn _ _ _ (q3 _ (by show _ < F.sp.toNat ∨ _; omega) (by rw [show x - x % 2 = x by omega]; exact g1))
        (q3 _ (by show _ < F.sp.toNat ∨ _; omega) (by rw [show x - x % 2 + 1 = x + 1 by omega]; exact g2))]
    · right
      have hx' : 2 * (x / 2) = x := by omega
      rw [hw _ _ mt.regs, hx', q1]
      exact readWord_writeWord u.mem x 1#32

/-- **The text of a compiled and packed program, called from C, always comes back to C**, and it did what `execG` says of
the entry function, or it panicked. Run bundle by bundle on `Machine/Full.lean`, with its kernels and `rattle_panic`.

On the program: `ok`, `homed`, `packOk` and `textOkP` are evaluated; `hFk` as in `full_returns`. On the call: `Called`,
an even `sp` not above the limit, `g_panicked` at `x`, a word outside the stack. `hx` is the run of the MIR from C's arguments and memory. It ends in a value
or in an `abort`; an `abort` always panics, a value may, if a stack check fails. `Known` says what memory is before every bundle, not only at the end. -/
theorem full_total {cs : Packing} {lim : Word} (hok : p.ok lim = true) (hh : p.homed = true) (hcs : p.packOk cs lim = true)
    (hlow : lim.toNat + 73 < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    (hFk : ∀ e : Ker × Backend.St → Backend.St, (∀ c, CallPreM c → CallOk c.1 c.2 (e c)) → ForeignsOk (ksOf e) p.fns)
    (Gd : Nat → Bool) (hD : InDataMemory Gd lim) {N : Nat} (hN : (p.ops lim).length = N)
    {kers : List Ker} {sg : Vspa.Machine.Full.Seg} (hT : textOkP (pbOf (p.blks cs lim)) N kers sg = true) (I : Image)
    {x : Nat} (hx2 : x % 2 = 0) {name : String} (hn : sg.p.labels.lookup name = some 0) (F : FSt) (h : Called F)
    (hV : x < F.sp.toNat ∨ (p.spAt F.sp).toNat ≤ x)
    (hsb : spMax ≤ F.sp.toNat) (hsl : F.sp.toNat ≤ lim.toNat) (hev : F.sp.toNat % 2 = 0)
    (hcs2 : 2 * p.kinds.length ≤ F.sp.toNat)
    (hGd : ∀ x, Gd x = true → x < F.sp.toNat ∨ lim.toNat ≤ x ∨ p.InArr F.sp x)
    (fuel top : Nat) (htop : p.arr = true → top = 2 * (p.frameAt F.sp).toNat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res)
    (e1 : Nat → Word) (m1 : Nat → Half) (hAg : ∀ x, Gd x = true → halfAt F.m x = m x)
    (he : ∀ i, i < p.entry.params → e i = cArgValS p.kinds (scalarOf N F) i)
    (hx : execG Gd p.fns fuel top p.entry.body e m = some (r, e1, m1)) (hr : r = .abort ∨ ∃ v, r = .ret v) :
    ∃ F' n, (∀ fuel, n ≤ fuel → Vspa.Machine.Full.run (progOf sg I kers [panicSeg x]) name F fuel = .ok F' ∧
        Vspa.Machine.Full.runN Target.addrBits (progOf sg I kers [panicSeg x]) name F fuel = .ok F') ∧
      Through (progOf sg I kers [panicSeg x]) (Known p cs lim N sg I kers Gd x F) { F with seg := 0, m := { F.m with pc := 0 } } F' ∧
      Back lim Gd x F F' (r = .ret F'.m.g[0]! ∧ ∀ y, Gd y = true → halfAt F'.m y = m1 y) :=
  have hGt := fun (_ : p.onData = true) => hD.small
  full_totalA hok hh hcs hlow hfr hFk Gd hGt hN hT I hx2 hn F h hV hsb hsl hev hcs2 hGd (fun _ h => h) (fun x h1 h2 => by rw [h1] at h2; cases h2)
    fuel top htop e m r e1 m1 hAg he hx hr

/-- **`full_total` for the program `P` that Rattle hands over**, as `packed_source` is for `packed_total`: the premise on the
MIR is a run of C's call in `P`, before the driver's passes. -/
theorem full_source {P : Program} {cs : Packing} {lim : Word} (hok : p.ok lim = true) (hh : p.homed = true) (hcs : p.packOk cs lim = true)
    (hco : p.callOk = true) (hlow : lim.toNat + 73 < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    (hFk : ∀ e : Ker × Backend.St → Backend.St, (∀ c, CallPreM c → CallOk c.1 c.2 (e c)) → ForeignsOk (ksOf e) p.fns)
    (Gd : Nat → Bool) (hD : InDataMemory Gd lim) (hP : Carries Gd P p.fns) {N : Nat} (hN : (p.ops lim).length = N)
    {kers : List Ker} {sg : Vspa.Machine.Full.Seg} (hT : textOkP (pbOf (p.blks cs lim)) N kers sg = true) (I : Image)
    {x : Nat} (hx2 : x % 2 = 0) {name : String} (hn : sg.p.labels.lookup name = some 0) (F : FSt) (h : Called F)
    (hV : x < F.sp.toNat ∨ (p.spAt F.sp).toNat ≤ x)
    (hsb : spMax ≤ F.sp.toNat) (hsl : F.sp.toNat ≤ lim.toNat) (hev : F.sp.toNat % 2 = 0)
    (hcs2 : 2 * p.kinds.length ≤ F.sp.toNat)
    (hGd : ∀ x, Gd x = true → x < F.sp.toNat ∨ lim.toNat ≤ x ∨ p.InArr F.sp x)
    (fuel : Nat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → halfAt F.m x = m x)
    (hx : execG Gd P fuel (2 * (p.spAt F.sp).toNat) (p.callOf (scalarOf N F)) e m = some (r, e1, m1)) :
    ∃ F' n, (∀ fuel, n ≤ fuel → Vspa.Machine.Full.run (progOf sg I kers [panicSeg x]) name F fuel = .ok F' ∧
        Vspa.Machine.Full.runN Target.addrBits (progOf sg I kers [panicSeg x]) name F fuel = .ok F') ∧
      Through (progOf sg I kers [panicSeg x]) (Known p cs lim N sg I kers Gd x F) { F with seg := 0, m := { F.m with pc := 0 } } F' ∧
      Back lim Gd x F F' (r = .done ∧ F'.m.g[0]! = e1 0 ∧ ∀ y, Gd y = true → halfAt F'.m y = m1 y) := by
  have hGt := fun (_ : p.onData = true) => hD.small
  obtain ⟨f, ea, r1, e2, m0, m2, he, hm0, hb, hm2, hr, g1, g2⟩ := body_of_source (ok_P hok) hh hco (by omega) Gd hP (scalarOf N F) hsl hGd fuel e m r e1 m1 hAg hx
  obtain ⟨F', n, h1, hs, h2⟩ := full_totalA hok hh hcs hlow hfr hFk _ hGt hN hT I hx2 hn F h hV hsb hsl hev hcs2 g1 (Go := Gd)
    (fun _ => bodyG_of) g2 f _ (fun _ => rfl) ea m0 r1 e2 m2 hm0 he hb (hr.imp id fun ⟨v, q, _⟩ => ⟨v, q⟩)
  refine ⟨F', n, h1, hs, h2.halted, h2.out, h2.sp, h2.g8, h2.mem, h2.ends.imp (fun ⟨⟨b1, b2⟩, b3⟩ => ⟨?_, b3⟩) id⟩
  rcases hr with q | ⟨v, q1, q2, q3⟩
  · rw [q] at b1; exact Mir.Res.noConfusion b1
  · rw [q1] at b1
    exact ⟨q2, (Mir.Res.ret.inj b1).symm.trans q3.symm, fun y hy => (b2 y (bodyG_of hy)).trans (hm2 y hy)⟩

end Prg

end Vspa.Pack.ProgPacked
