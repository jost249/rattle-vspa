/-
A program with `n` bits in every address register (docs/MACHINE.md, "Bits of an address").

The theorems of a program speak of `Machine/Full.lean`, where the vector loads and stores of a kernel step an address register over all 32 bits. The chip keeps fewer.
`runN_of_through`: a run of which every state is known as `Vis` says is the same run on the machine with `n` bits, if the steps of every kernel fit (`KersFit`). The program's own
text and the scalar routines have no such steps (`still`).
-/
import VspaModel.Pack.FullPanic
import VspaModel.Machine.FullBits
import VspaModel.Proofs.KernelSteps
import VspaModel.Proofs.BitrevStores

variable [Vspa.Backend.Own]

namespace Vspa.Pack.FullRun
open Vspa.Backend Vspa.Backend.FullStep Vspa.Proofs Vspa.Pack.BlockRun Vspa.Pack.ScalarSim Vspa.Pack.BlockEnd
open Vspa.Machine.Full (still)

/-- **The steps of the kernels fit `n` bits**, at every call that their preconditions allow. -/
def KersFit (n : Nat) (I : Image) : Prop := ∀ (k : Ker) (u : Backend.St) (m : MSt) (e : Nat), (I.prog k).labels.lookup k.spec.entry = some e → m.pc = e →
  Regs u m → Rest m → k.pre u → k.InData u → Vspa.Machine.StepsFit n (I.prog k) m

/-- **The room that a kernel's steps need** behind its pointers: every address that a load or store of it leaves in a register, the last one behind the buffer included, is below
`2 ^ n`. In half-words. A project's own kernel says it itself. -/
def _root_.Vspa.Backend.Ker.Room (n : Nat) (I : Image) (k : Ker) (u : Backend.St) : Prop := match k with
  | .sumLo2 => (u.a 0).toNat + 64 < 2 ^ n
  | .copy => (u.a 0).toNat + 64 * (u.g 0).toNat < 2 ^ n ∧ (u.a 1).toNat + (384 + 64 * (u.g 0).toNat) < 2 ^ n
  | .vecAdd | .vecMul => (u.a 0).toNat + 64 * (u.g 0).toNat < 2 ^ n ∧ (u.a 1).toNat + (320 + 64 * (u.g 0).toNat) < 2 ^ n ∧ (u.a 2).toNat + (320 + 64 * (u.g 0).toNat) < 2 ^ n
  | .copybits => (u.a 0).toNat + 64 * (u.g 0).toNat < 2 ^ n ∧ (u.a 1).toNat + 64 * (u.g 0).toNat < 2 ^ n
  | .bitrev => (u.a 0).toNat + 2112 < 2 ^ n ∧ (u.a 1).toNat + 2112 < 2 ^ n
  | .own i => ∀ (m : MSt) (e : Nat), (I.prog (.own i)).labels.lookup (Ker.own i).spec.entry = some e → m.pc = e → Regs u m → Rest m → Vspa.Machine.StepsFit n (I.prog (.own i)) m

open Vspa.Proofs Vspa.Machine.Walk in
/-- **With that room every step of a kernel fits.** -/
theorem ker_steps {n : Nat} (hn : n ≤ 32) (I : Image) (k : Ker) (u : Backend.St) (m : MSt) (e : Nat) (he : (I.prog k).labels.lookup k.spec.entry = some e) (hpc : m.pc = e)
    (hr : Regs u m) (h : Rest m) (hp : k.pre u) (hR : k.Room n I u) : Vspa.Machine.StepsFit n (I.prog k) m := by
  have ok := I.ok k
  simp only [Prod.mk.injEq] at ok
  obtain ⟨o1, o2, o3⟩ := ok
  have he0 := he
  rw [o2] at he
  have E : Entered (I.prog k) k.spec.code k.spec.loopEnd e m := ⟨o1, o3, h.a_size, h.g_size, h.halted, h.jump, h.loops, h.sload, hpc⟩
  have a0 : m.reg (rA 0) = u.a 0 := hr.a 0
  have a1 : m.reg (rA 1) = u.a 1 := hr.a 1
  have a2 : m.reg (rA 2) = u.a 2 := hr.a 2
  have g0 : m.reg (rG 0) = u.g 0 := hr.g 0
  cases k with
  | sumLo2 =>
    obtain rfl : 79 = e := Option.some.inj he
    have hR : (u.a 0).toNat + 64 < 2 ^ n := hR
    refine steps_ok E sumLo2_steps_ok hn Nat.one_pos ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Reach.Room, a0]; omega
  | copy =>
    obtain rfl : 55 = e := Option.some.inj he
    have hp : CpPre (u.a 1) (u.a 0) (u.g 0).toNat := hp
    obtain ⟨r0, r1⟩ : (u.a 0).toNat + 64 * (u.g 0).toNat < 2 ^ n ∧ _ := hR
    refine steps_ok E copy_steps_ok hn (by show 0 < (m.reg (rG 0)).toNat; rw [g0]; exact hp.n_pos) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Reach.Room, a0, a1, show (stepPlan timeStarts [rA 0, rA 1]).m m = (m.reg (rG 0)).toNat from rfl, g0]
    exact ⟨by omega, r1⟩
  | vecAdd =>
    obtain rfl : 27 = e := Option.some.inj he
    have hp : AdPre (u.a 1) (u.a 2) (u.a 0) (u.g 0).toNat := hp
    obtain ⟨r0, r1, r2⟩ : (u.a 0).toNat + 64 * (u.g 0).toNat < 2 ^ n ∧ _ := hR
    refine steps_ok E add_steps_ok hn (by show 0 < (m.reg (rG 0)).toNat; rw [g0]; exact hp.n_pos) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Reach.Room, a0, a1, a2, show (stepPlan timeStarts [rA 0, rA 1, rA 2]).m m = (m.reg (rG 0)).toNat from rfl, g0]
    exact ⟨by omega, r1, r2⟩
  | vecMul =>
    obtain rfl : 0 = e := Option.some.inj he
    have hp : MuPre (u.a 1) (u.a 2) (u.a 0) (u.g 0).toNat := hp
    obtain ⟨r0, r1, r2⟩ : (u.a 0).toNat + 64 * (u.g 0).toNat < 2 ^ n ∧ _ := hR
    refine steps_ok E mul_steps_ok hn (by show 0 < (m.reg (rG 0)).toNat; rw [g0]; exact hp.n_pos) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Reach.Room, a0, a1, a2, show (stepPlan timeStarts [rA 0, rA 1, rA 2]).m m = (m.reg (rG 0)).toNat from rfl, g0]
    exact ⟨by omega, r1, r2⟩
  | copybits =>
    obtain rfl : 0 = e := Option.some.inj he
    have hp : CbPre (u.a 1) (u.a 0) (u.g 0).toNat := hp
    obtain ⟨r0, r1⟩ : (u.a 0).toNat + 64 * (u.g 0).toNat < 2 ^ n ∧ _ := hR
    refine steps_ok E copybits_steps_ok hn (by show 0 < (m.reg (rG 0)).toNat; rw [g0]; exact hp.n_pos) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Reach.Room, a0, a1, show (stepPlan [5] [rA 0, rA 1, rA 2]).m m = (m.reg (rG 0)).toNat from rfl, g0]
    exact ⟨by omega, by omega⟩
  | bitrev =>
    obtain rfl : 0 = e := Option.some.inj he
    obtain ⟨r0, r1⟩ : (u.a 0).toNat + 2112 < 2 ^ n ∧ _ := hR
    exact bitrev_steps E hn (by rw [a0]; exact r0) (by rw [a1]; exact r1)
  | own i => exact hR m e he0 hpc hr h

/-- If every precondition asks for the room, all steps fit. -/
theorem KersFit.of {n : Nat} (hn : n ≤ 32) (I : Image) (h : ∀ (k : Ker) (u : Backend.St), k.pre u → k.InData u → k.Room n I u) : KersFit n I :=
  fun k u m e h1 h2 h3 h4 h5 hd => ker_steps hn I k u m e h1 h2 h3 h4 h5 (h k u h5 hd)

/-- **On the chip every kernel's steps fit**, and no premise is left: a call from a program has its buffers in the data memory (`CallPreM.data`), which ends at 0x4000, and the
farthest step ends 384 half-words behind a buffer. -/
theorem kersFit (I : Image) : KersFit Target.addrBits I := .of (by decide) I fun k u hp hd => by
  have hD : Target.dataHalves = 0x4000 := rfl
  have hW : 2 ^ Target.addrBits = 0x80000 := rfl
  cases k with
  | own i =>
    intro m e he hpc hr h
    have ok := I.ok (.own i)
    simp only [Prod.mk.injEq] at ok
    obtain ⟨o1, o2, o3⟩ := ok
    rw [o2] at he
    exact Own.list[i].steps _ m e _ u he ⟨o1, o3, h.a_size, h.g_size, h.halted, h.jump, h.loops, h.sload, hpc⟩ ⟨hr.a, hr.g⟩ hp hd
  | _ => simp only [Ker.InData, Ker.Room, hD, hW] at hd ⊢; omega

variable {T : Txt}

theorem Vis.fit {n : Nat} {I : Image} {L : List Aux} {base : List Nat} {W : (Nat → Half) → Prop} {X : FSt} (h : Vis T I L base W X)
    (h0 : T.P.segs[0]? = some T.sg) (hs : still T.sg.p = true) (hL : ∀ a ∈ L, still a.sg.p = true) (hk : KersFit n I) : Vspa.Machine.Full.Fit n T.P X := by
  intro sg hsg
  cases h with
  | own h => rw [h.1, h0] at hsg; cases hsg; exact Vspa.Machine.Full.Fit.still hs _
  | ker k u i E B entry pre mem here from_ to back inside =>
    rw [inside.seg] at hsg; cases hsg
    obtain ⟨e, he, h⟩ := entry
    exact hk k u E.m e he h.pc h.data.regs ⟨h.core.a_size, h.core.g_size, h.mhalted, h.mjump, h.core.loops, by rw [h.data.pend.eq, pre.quiet.1]; rfl⟩ pre.pre pre.data X.m inside.run
  | aux a ha u i E entry pre mem way seg =>
    rw [seg, entry.seg] at hsg; cases hsg; exact Vspa.Machine.Full.Fit.still (hL a ha) _

omit [Vspa.Backend.Own] in
/-- A run whose steps fit, bundle by bundle, up to a halted state. -/
theorem Through.runN {n : Nat} {P : Vspa.Machine.Full.Prog} {V : FSt → Prop} {F F' : FSt} (h : Through P V F F') (hV : ∀ X, V X → Vspa.Machine.Full.Fit n P X)
    (hh : F'.halted = true ∨ F'.out.isSome = true) : ∀ fuel, Vspa.Machine.Full.runFuelN n P fuel F = Vspa.Machine.Full.runFuel P fuel F := by
  induction h with
  | refl F =>
    intro fuel
    cases fuel with
    | zero => rfl
    | succ k =>
      have e : (F.halted || F.out.isSome) = true := by rcases hh with h | h <;> simp [h]
      unfold Vspa.Machine.Full.runFuelN Vspa.Machine.Full.runFuel
      simp only [e, if_true]; rfl
  | step v g _ ih =>
    intro fuel
    cases fuel with
    | zero => rfl
    | succ k =>
      unfold Vspa.Machine.Full.runFuelN Vspa.Machine.Full.runFuel
      rw [Vspa.Machine.Full.stepN_eq (hV _ v), g.2.2]
      split
      · rfl
      · exact ih hh k

/-- **The program on the machine with `n` bits**: what is proved of `Full.run` holds of `Full.runN n`. -/
theorem runN_of_through {n : Nat} {I : Image} {L : List Aux} {base : List Nat} {W : (Nat → Half) → Prop} {name : String} {F F' : FSt}
    (h : Through T.P (Vis T I L base W) { F with seg := 0, m := { F.m with pc := 0 } } F') (hh : F'.halted = true) (he : T.P.entry name = some (0, 0))
    (h0 : T.P.segs[0]? = some T.sg) (hs : still T.sg.p = true) (hL : ∀ a ∈ L, still a.sg.p = true) (hk : KersFit n I) (fuel : Nat) :
    Vspa.Machine.Full.runN n T.P name F fuel = Vspa.Machine.Full.run T.P name F fuel := by
  unfold Vspa.Machine.Full.runN Vspa.Machine.Full.run
  rw [he]
  exact h.runN (fun X v => v.fit h0 hs hL hk) (.inl hh) fuel

omit [Vspa.Backend.Own] in
theorem panicAux_still (x : Nat) : ∀ a ∈ [panicAux x], still a.sg.p = true := fun a ha => by
  rw [List.mem_singleton.mp ha]; exact Vspa.Machine.Full.still_of rfl

/-- **The run of the text on the chip's machine**: with `Target.addrBits` bits in the address registers the run ends as with 32, for the same fuel. No premise on a kernel is left (`kersFit`). -/
theorem runs_bits {pb : PProg} {N : Nat} {ks : List Ker} {sg : Vspa.Machine.Full.Seg} {I : Image} {tl : List Vspa.Machine.Full.Seg} {L : List Aux} {base : List Nat}
    {W : (Nat → Half) → Prop} {name : String} {F F' : FSt} {n : Nat} (hT : textOk pb N ks sg = true) (hn : sg.p.labels.lookup name = some 0) (hL : ∀ a ∈ L, still a.sg.p = true)
    (h : Through (progOf sg I ks tl) (Vis (txtOf pb N sg I ks tl) I L base W) { F with seg := 0, m := { F.m with pc := 0 } } F') (hh : F'.halted = true)
    (h1 : ∀ fuel, n ≤ fuel → Vspa.Machine.Full.run (progOf sg I ks tl) name F fuel = .ok F') :
    ∀ fuel, n ≤ fuel → Vspa.Machine.Full.run (progOf sg I ks tl) name F fuel = .ok F' ∧
      Vspa.Machine.Full.runN Target.addrBits (progOf sg I ks tl) name F fuel = .ok F' := by
  have e : (progOf sg I ks tl).entry name = some (0, 0) := by
    show ((sg :: _).zipIdx.findSome? _) = _
    rw [List.zipIdx_cons, List.findSome?_cons]
    simp only [hn, Option.map_some]
  exact fun fuel hf => ⟨h1 fuel hf, (runN_of_through (T := txtOf pb N sg I ks tl) h hh e rfl (textOk_still hT) hL (kersFit I) fuel).trans (h1 fuel hf)⟩

/-- **What is proved of the original program holds for the run of the text**, on `Machine/Full.lean` and with the chip's bits in the address registers. `H` is the original's theorem, for
every choice of the kernels' effects that meets their contracts; its `Post` holds of a scalar state that
matches the machine's when the program has returned. -/
theorem full_run {prog : Array Op} {pb : PProg} (segs : (a : Nat) → Option (Seg prog pb a))
    (hP : POk prog pb segs) {N : Nat} (hsz : prog.size = N) (hout : ∀ x, prog[x]? = none → pb.bundle x = none)
    (hM : ∀ a g, segs a = some g → Vspa.Pack.MemRun.MemOk g) {ks : List Ker} {sg : Vspa.Machine.Full.Seg} (hT : textOk pb N ks sg = true) (I : Image) (F : FSt) (h : Called F)
    (hb : Bd prog segs 0) (Post : Backend.St → Prop)
    (H : ∀ e : Ker × Backend.St → Backend.St, (∀ c, CallPreM c → CallOk c.1 c.2 (e c)) →
      ∃ t, Steps prog (ksOf e) (scalarOf N F) t ∧ Stopped prog t ∧ t.rs = (scalarOf N F).rs.tail ∧ Post t)
    {name : String} (hn : sg.p.labels.lookup name = some 0) :
    ∃ F' t n, (∀ fuel, n ≤ fuel → Vspa.Machine.Full.run (progOf sg I ks) name F fuel = .ok F' ∧
        Vspa.Machine.Full.runN Target.addrBits (progOf sg I ks) name F fuel = .ok F') ∧
      F'.halted = true ∧ F'.out = none ∧ Match t F' ∧ Core F'.m ∧ Post t := by
  have hN : ∀ x, N ≤ x → pb.bundle x = none := fun x hx => hout x (Array.getElem?_eq_none (by omega))
  obtain ⟨F', t, n, h1, r, f, h2⟩ := run_from hT I [] F h Post hn (V := Vis (txtOf pb N sg I ks []) I [] (N :: List.replicate (F.below - 1) N)
      (Vspa.Backend.SameOut (fun _ => True) (scalarOf N F).mem)) fun hbase a0 w0 => by
    have hmem : ∀ x ∈ N :: List.replicate (F.below - 1) N, x = N := by
      intro x hx; rcases List.mem_cons.mp hx with e | e
      · exact e
      · exact List.eq_of_mem_replicate e
    obtain ⟨t, F', r, f, p⟩ := full_machineL segs hP hout hM I (textOk_img hT hN I) (L := []) ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩ (fun _ _ _ h => (nomatch h))
      (scalarOf N F) _ N (List.replicate (F.below - 1) N) 0 a0 w0 hb
      ⟨rfl, rfl⟩ (fun x hx => by rw [hmem x hx]; exact .inl (Array.getElem?_eq_none (by omega))) (hN N (Nat.le_refl _))
      (by have := h.below; have := h.depth; simp; omega)
      (fun t => t.rs = List.replicate (F.below - 1) N ∧ Post t) (fun t h => h.1)
      (fun e he => by have := H e he; rw [hbase] at this; exact this)
    exact ⟨t, F', r, f, p.2⟩
  exact ⟨F', t, n, runs_bits (L := []) hT hn (fun _ h => (nomatch h)) r f.halted h1, f.halted, f.out, f.data, f.core, h2⟩

end Vspa.Pack.FullRun
