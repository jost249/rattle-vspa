/-
Any compiled and packed program on the whole-program machine (docs/PROOFS.md, "The kernels in the run").

`Prg.full_returns` is `Prg.packed_returns` (`ProgPacked.lean`) for the run of a text and its kernels' texts on
`Full.step`: the kernels run, no effect function stands for them, and the machine is one.
-/
import VspaModel.Pack.DataMemory
import VspaModel.Pack.BitsRun
import VspaModel.Pack.ProgPacked

variable [Vspa.Backend.Own]

namespace Vspa.Pack.ProgPacked
open Vspa.Backend Vspa.Backend.Mir Vspa.Backend.FullStep Vspa.Pack.BlockRun Vspa.Pack.BlockCheck Vspa.Pack.PackedMachine
  Vspa.Pack.FullRun
open Vspa.Machine.Full (halfAt)

namespace Prg
variable {p : Prg}

/-- **The text of a compiled and packed program, called from C, does what `execG` says of the entry
function**, run bundle by bundle with its kernels on `Machine/Full.lean`.

On the program: `ok`, `packOk` and `textOk` are evaluated; `hFk` says that the C routines it calls are proved
kernels (`foreigns_of` with `copy_fokM` and its like). On the call: `Called`, room on the stack, an even `sp`, the guarded region `Gd` away from
the free stack. `hx` is the run of the MIR from C's arguments and memory.

At the end the program has returned, with the result in `g0`, `Gd` as the MIR left it, and everything else below `sp`,
`sp` and `g8`–`g11` unchanged. -/
theorem full_returns {cs : Packing} {lim : Word} (hok : p.ok lim = true) (hcs : p.packOk cs lim = true)
    (hchk : p.chk = []) (hlow : lim.toNat < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    (hFk : ∀ e : Ker × Backend.St → Backend.St, (∀ c, CallPreM c → CallOk c.1 c.2 (e c)) → ForeignsOk (ksOf e) p.fns)
    (Gd : Nat → Bool) (hD : InDataMemory Gd lim) {N : Nat} (hN : (p.ops lim).length = N)
    {kers : List Ker} {sg : Vspa.Machine.Full.Seg} (hT : textOk (pbOf (p.blks cs lim)) N kers sg = true) (I : Image)
    {name : String} (hn : sg.p.labels.lookup name = some 0) (F : FSt) (h : Called F)
    (hsb : spMax ≤ F.sp.toNat) (hsp : F.sp.toNat + 73 < 2 ^ 19) (hev : F.sp.toNat % 2 = 0)
    (hcs2 : 2 * p.kinds.length ≤ F.sp.toNat) (hroom : Room lim (p.spAt F.sp) p.needE)
    (hGd : ∀ x, Gd x = true → x < F.sp.toNat ∨ lim.toNat ≤ x ∨ p.InArr F.sp x)
    (fuel top : Nat) (htop : p.arr = true → top = 2 * (p.frameAt F.sp).toNat) (e : Nat → Word) (m : Nat → Half) (v : Word)
    (e1 : Nat → Word) (m1 : Nat → Half) (hAg : ∀ x, Gd x = true → halfAt F.m x = m x)
    (he : ∀ i, i < p.entry.params → e i = cArgValS p.kinds (scalarOf N F) i)
    (hx : execG Gd p.fns fuel top p.entry.body e m = some (.ret v, e1, m1)) :
    ∃ F' n, (∀ fuel, n ≤ fuel → Vspa.Machine.Full.run (progOf sg I kers) name F fuel = .ok F' ∧
        Vspa.Machine.Full.runN Target.addrBits (progOf sg I kers) name F fuel = .ok F') ∧
      F'.halted = true ∧ F'.out = none ∧ F'.sp = F.sp ∧ F'.m.g[0]! = v ∧
      (∀ j, 8 ≤ j → j < 12 → F'.m.g[j]! = F.m.g[j]!) ∧
      (∀ x, x < F.sp.toNat → Gd x = false → halfAt F'.m x = halfAt F.m x) ∧
      ∀ x, Gd x = true → halfAt F'.m x = m1 x := by
  have hGt := fun (_ : p.onData = true) => hD.small
  obtain ⟨hck, hop, hPK, h0, h40⟩ := packOk_spec hcs
  have hsz : (opsOf (p.blks cs lim)).toArray.size = N := by rw [hop, List.size_toArray, opsF_length]; exact hN
  have hrs : (scalarOf N F).rs = N :: List.replicate (F.below - 1) N := by
    show List.replicate F.below N = _
    rw [← List.replicate_succ, Nat.sub_add_cancel h.below]
  obtain ⟨F', t, n, h1, h2, h3, mt, -, p1, p2, p3, p4, p5⟩ := full_run (segsOf (p.blks cs lim)) hPK hsz
    (fun x => pbOf_out hck) (MemRun.memOk_of_check hck) hT I F h (bd_of_isStart hck h0)
    (fun t => t.sp = (scalarOf N F).sp ∧ t.g (wr 0) = v ∧ (∀ j : G, 8 ≤ j.val → t.g j = (scalarOf N F).g j) ∧
      (∀ x, x < (scalarOf N F).sp.toNat → Gd x = false → t.mem x = (scalarOf N F).mem x) ∧
      ∀ x, Gd x = true → t.mem x = m1 x)
    (fun eff heff => by
      have key := steps_returns hok hchk hlow hfr (hFk eff heff) Gd hGt (scalarOf N F) rfl ⟨rfl, rfl⟩ rfl rfl N _ hrs (Nat.le_of_eq hN)
        hsb hsp hev hcs2 hroom hGd fuel top htop e m v e1 m1 hAg he hx
      obtain ⟨t, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := key
      exact ⟨t, by rw [hop]; exact a1.any, ⟨a9, by rw [hop, a2]; exact Array.getElem?_eq_none (by rw [List.size_toArray, opsF_length]; omega)⟩,
        by rw [a3, hrs]; rfl, a4, a5, a6, a7, a10⟩) hn
  refine ⟨F', n, h1, h2, h3, mt.sp.trans p1, (mt.regs.g 0).trans p2, fun j h8 hj => ?_, fun x hx hg => ?_, fun x hg => ?_⟩
  · exact (mt.regs.g ⟨j, hj⟩).trans (p3 ⟨j, hj⟩ h8)
  · rw [halfAt_eq mt.regs]; exact p4 x hx hg
  · rw [halfAt_eq mt.regs]; exact p5 x hg

/-- **`full_returns` for a leaf without stub, frame and stack check**: it returns, whatever `sp` and the stack limit are, no memory outside the guarded
region has changed, and there is no panic. -/
theorem full_leaf {cs : Packing} {lim : Word} (hB : p.bareOn lim = true) (hok : p.ok lim = true) (hcs : p.packOk cs lim = true)
    (Gd : Nat → Bool) (hD : InDataMemory Gd lim) {N : Nat} (hN : (p.ops lim).length = N)
    {kers : List Ker} {sg : Vspa.Machine.Full.Seg} (hT : textOk (pbOf (p.blks cs lim)) N kers sg = true) (I : Image)
    {name : String} (hn : sg.p.labels.lookup name = some 0) (F : FSt) (h : Called F)
    (fuel top : Nat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res)
    (e1 : Nat → Word) (m1 : Nat → Half) (hAg : ∀ x, Gd x = true → halfAt F.m x = m x)
    (he : ∀ i, i < p.entry.params → e i = cArgValS p.kinds (scalarOf N F) i)
    (hx : execG Gd p.fns fuel top p.entry.body e m = some (r, e1, m1)) (hr : r = .abort ∨ ∃ v, r = .ret v) :
    ∃ F' n, (∀ fuel, n ≤ fuel → Vspa.Machine.Full.run (progOf sg I kers) name F fuel = .ok F' ∧
        Vspa.Machine.Full.runN Target.addrBits (progOf sg I kers) name F fuel = .ok F') ∧
      F'.halted = true ∧ F'.out = none ∧ F'.sp = F.sp ∧ r = .ret F'.m.g[0]! ∧
      (∀ j, 8 ≤ j → j < 12 → F'.m.g[j]! = F.m.g[j]!) ∧
      (∀ x, Gd x = false → halfAt F'.m x = halfAt F.m x) ∧
      ∀ x, Gd x = true → halfAt F'.m x = m1 x := by
  have hGt := fun (_ : p.onData = true) => hD.small
  obtain ⟨hck, hop, hPK, h0, -⟩ := packOk_spec hcs
  have hsz : (opsOf (p.blks cs lim)).toArray.size = N := by rw [hop, List.size_toArray, opsF_length]; exact hN
  have hrs : (scalarOf N F).rs = N :: List.replicate (F.below - 1) N := by
    show List.replicate F.below N = _
    rw [← List.replicate_succ, Nat.sub_add_cancel h.below]
  obtain ⟨F', t, n, h1, h2, h3, mt, -, p1, p2, p3, p4, p5⟩ := full_run (segsOf (p.blks cs lim)) hPK hsz
    (fun x => pbOf_out hck) (MemRun.memOk_of_check hck) hT I F h (bd_of_isStart hck h0)
    (fun t => t.sp = (scalarOf N F).sp ∧ r = .ret (t.g (wr 0)) ∧ (∀ j : G, 8 ≤ j.val → t.g j = (scalarOf N F).g j) ∧
      (∀ x, Gd x = false → t.mem x = (scalarOf N F).mem x) ∧
      ∀ x, Gd x = true → t.mem x = m1 x)
    (fun eff _ => by
      obtain ⟨t, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := bare_steps (Q := Mir.noHid) (ks := ksOf eff) hB hok hGt (scalarOf N F) rfl ⟨rfl, rfl⟩ rfl rfl N _ hrs (Nat.le_of_eq hN)
        fuel top e m r e1 m1 hAg he hx hr
      exact ⟨t, by rw [hop]; exact a1.any, ⟨a8, by rw [hop, a2]; exact Array.getElem?_eq_none (by rw [List.size_toArray, opsF_length]; omega)⟩,
        by rw [a3, hrs]; rfl, a4, a5, a6, a10, a9⟩) hn
  refine ⟨F', n, h1, h2, h3, mt.sp.trans p1, p2.trans (congrArg Mir.Res.ret (mt.regs.g 0).symm), fun j h8 hj => ?_, fun x hg => ?_, fun x hg => ?_⟩
  · exact (mt.regs.g ⟨j, hj⟩).trans (p3 ⟨j, hj⟩ h8)
  · rw [halfAt_eq mt.regs]; exact p4 x hg
  · rw [halfAt_eq mt.regs]; exact p5 x hg

end Prg

end Vspa.Pack.ProgPacked
