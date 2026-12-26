/-
The start and wake-up entry of a program without a C caller (docs/STARTUP.md).

The core starts at the same address after a reset and after every wake-up, and keeps whatever `sp` was. So the image has a few
bundles there that set `sp` to the start of the stack and call the program; behind the call is the `done`. `Prg.wake_total` is
`Prg.packed_total` from that address on: nothing is asked of `sp`, of a register or of the flags.
-/
import VspaModel.Pack.ProgPanic

variable [Vspa.Backend.Outs]

namespace Vspa.Pack.BlockRun
open Vspa.Backend

omit [Vspa.Backend.Outs] in
/-- A run stays a run in a larger program that has the same bundles at the same places. -/
theorem StepsP.mono {pb pb' : PProg} {ks : List (String × (Backend.St → Backend.St))}
    (hb : ∀ x b, pb.bundle x = some b → pb'.bundle x = some b) (hn : pb'.next = pb.next) {s t : Backend.St} (h : StepsP pb ks s t) :
    StepsP pb' ks s t := by
  induction h with
  | refl s => exact .refl s
  | @step s t _ ih =>
    by_cases ht : s.trap = true
    · rwa [show oneP pb s = s by simp [oneP, ht]] at ih
    · cases hs : pb.bundle s.pc with
      | none => rwa [show oneP pb s = s by simp [oneP, ht, hs]] at ih
      | some b =>
        refine .step ?_
        rwa [show oneP pb' s = oneP pb s by simp only [oneP, hs, hb _ _ hs, hn]]
  | call h1 h2 h3 h4 h5 h6 _ ih => exact .call h1 h2 (hb _ _ h3) h4 h5 h6 (hn ▸ ih)

end Vspa.Pack.BlockRun

namespace Vspa.Pack.ProgPacked
open Vspa.Backend Vspa.Backend.Mir Vspa.Pack.BlockRun Vspa.Pack.BlockCheck

/-- The symbol of the stack's first half-word. -/
def stackSym : String := "_rattle_stack"

/-- The wake-up stub: `sp` to the start of the stack, then the program at 0. The `done` is behind it. -/
def wakeOps (base : Word) : List Op := [.mvSym (wr 0) stackSym base, .toSp (wr 0), .nop, .jsr 0, .nop, .nop]

/-- What runs before the stub and is not in the scalar machine: the two mode registers, and the write that clears `host_go` before the
program can read the request. It leaves 1 in `g0`, which `wake_total` allows. -/
def wakePrelude : List String := ["set.creg 22, 0", "set.creg 4, 0", "mv g0, 1", "mvip 2, g0, 1"]

/-- The prelude and the stub as text, for the section that the linker puts at PRAM address 0. `name` is the program's C name. -/
def wakeText (name : String) (base : Word) : List String :=
  ["    .section .init, \"ax\", @progbits", "    .global _start", "    .type _start, @function", "_start:"] ++
  wakePrelude.map (fun l => s!"    {l};") ++
  (wakeOps base).map (fun op => s!"    {op.text fun _ => "_" ++ name};") ++
  ["    done;", "    nop;", "    nop;", "    .size _start, .-_start"]

/-- The program with the stub at `w`, one op in a bundle. -/
def withWake (pb : PProg) (w : Nat) (base : Word) : PProg where
  bundle x := if x < w then pb.bundle x else (wakeOps base)[x - w]?.map fun o => [o]
  next := pb.next

omit [Vspa.Backend.Outs] in
/-- The stub's six bundles: `sp` is `base`, control is at 0, and the address behind the stub is on the return stack. -/
theorem wake_steps {pb : PProg} {w : Nat} (base : Word) (hb : ∀ k, pb.bundle (w + k) = (wakeOps base)[k]?.map fun o => [o])
    (hn : ∀ x, w ≤ x → pb.next x = x + 1) (s : Backend.St) (hpc : s.pc = w) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hl : s.rs.length < 16) (hbs : base.toNat < 2 ^ 19) :
    (iter pb 6 s).pc = 0 ∧ (iter pb 6 s).Quiet ∧ (iter pb 6 s).jump = none ∧ (iter pb 6 s).trap = false ∧
      (iter pb 6 s).rs = (w + 6) :: s.rs ∧ (iter pb 6 s).sp = base ∧ (iter pb 6 s).mem = s.mem := by
  obtain ⟨hp, hf⟩ := hq
  have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4; have b5 := hb 5
  have n0 := hn w (Nat.le_refl _)
  have n1 := hn (w + 1) (by omega); have n2 := hn (w + 2) (by omega)
  have n3 := hn (w + 3) (by omega); have n4 := hn (w + 4) (by omega)
  simp only [wakeOps, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Nat.add_zero] at b0 b1 b2 b3 b4 b5
  obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap⟩ := s
  simp only at hp hf hpc hj ht hl; subst hp hf hpc hj ht
  simp [iter, oneP, advanceP, ScalarSim.stepB, b0, b1, b2, b3, b4, b5, n0, n1, n2, n3, n4, Backend.exec, age, Nat.add_assoc, Backend.St.write, upd, hl, Backend.St.Quiet, cutSp_of hbs]

/-- What a wake-up at `w` gives, `t` the state in which the core fell asleep: nothing is in flight, and the return stack is as it
was, or empty. Nothing is said of the registers, `sp`, the flags and memory. -/
structure Wakes (w : Nat) (t s : Backend.St) : Prop where
  pc : s.pc = w
  quiet : s.Quiet
  jump : s.jump = none
  trap : s.trap = false
  rs : s.rs = t.rs ∨ s.rs = []

namespace Prg
variable {p : Prg}

/-- Where the stub is: right behind the program. -/
def wakeAt (p : Prg) (lim : Word) : Nat := (p.ops lim).length

/-- The whole image but for the C routines. -/
def image (p : Prg) (cs : Packing) (lim base : Word) : PProg := withWake (pbOf (p.blks cs lim)) (p.wakeAt lim) base

/-- **From the wake-up to the `done`.** The premises on the program are those of `packed_total`. On the state there are only these: control is
at the stub, nothing is in flight, and the return stack has room, with no address in it that lies in the program. In every case control comes to the `done` behind
the stub, with the return stack as before and `sp` at the start of the stack. -/
theorem wake_total {cs : Packing} {lim base : Word} (hok : p.ok lim = true) (hh : p.homed = true) (hcs : p.packOk cs lim = true)
    (hkd : p.kinds = []) (hlow : lim.toNat + 73 < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    (hb : spMax ≤ base.toNat) (hbl : base.toNat ≤ lim.toNat) (hbe : base.toNat % 2 = 0)
    {ks : List (String × (Backend.St → Backend.St))} (hFk : ForeignsOk ks p.fns) (hks : KsOk ks) (Gd : Nat → Bool) (hGt : p.onData = true → Small Gd lim)
    {K : Backend.St → Backend.St} {V : Nat → Prop} {d : Nat} (hK : ks.lookup panicSym = some K) (hC : PanicC K V d) (hd : d + 73 ≤ stackReserve)
    (hV : ∀ x, V x → x < base.toNat ∨ (p.spAt base).toNat ≤ x)
    (s : Backend.St) (hpc : s.pc = p.wakeAt lim) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hret : ∀ x ∈ s.rs, p.wakeAt lim ≤ x) (hcalls : s.rs.length + 1 + p.returns lim ≤ 16)
    (hGd : ∀ x, Gd x = true → x < base.toNat ∨ lim.toNat ≤ x ∨ p.InArr base x)
    (fuel top : Nat) (htop : p.arr = true → top = 2 * (p.frameAt base).toNat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → s.mem x = m x)
    (hx : execG Gd p.fns fuel top p.entry.body e m = some (r, e1, m1)) (hr : r = .abort ∨ ∃ v, r = .ret v) :
    ∃ t, StepsP (p.image cs lim base) ks s t ∧ t.pc = p.wakeAt lim + 6 ∧ t.rs = s.rs ∧ t.sp = base ∧ t.jump = none ∧ t.trap = false ∧
      ((r = .ret (t.g (wr 0)) ∧ (∀ x, Gd x = true → t.mem x = m1 x) ∧
          ∀ x, x < base.toNat ∨ lim.toNat + stackReserve ≤ x → Gd x = false → t.mem x = s.mem x) ∨
        ((∃ u : Backend.St, t.mem = (K u).mem ∧ t.g (wr 0) = (K u).g (wr 0)) ∧
          ∀ x, x < base.toNat ∨ lim.toNat + stackReserve ≤ x → Gd x = false → ¬ V x → t.mem x = s.mem x)) := by
  obtain ⟨hck, hop, -, -, -⟩ := packOk_spec hcs
  have hloc : ∀ x, p.wakeAt lim ≤ x → locate (p.blks cs lim) 0 x = none := by
    intro x hx
    simp only [check, Bool.and_eq_true] at hck
    have h := locate_spec (p.blks cs lim) 0 x (Nat.zero_le _) (fun b hb => (b.good_of_check (List.all_eq_true.mp hck.1.1 b hb)).pos_len)
    cases hl : locate (p.blks cs lim) 0 x with
    | none => rfl
    | some ab =>
      obtain ⟨a, b⟩ := ab
      rw [hl] at h
      obtain ⟨-, -, h1, h2, h3, -⟩ := h
      have h4 := (h3 (x - a) (by omega)).1
      rw [hop, List.getElem?_eq_none (by rw [opsF_length]; show (p.ops lim).length ≤ _; have : p.wakeAt lim = (p.ops lim).length := rfl; omega),
        List.getElem?_eq_getElem (by omega)] at h4
      cases h4
  have hout : ∀ x, p.wakeAt lim ≤ x → (pbOf (p.blks cs lim)).bundle x = none := fun x hx => by simp only [pbOf, hloc x hx]
  have hnx : ∀ x, p.wakeAt lim ≤ x → (p.image cs lim base).next x = x + 1 := fun x hx => by
    show (pbOf (p.blks cs lim)).next x = _
    simp only [pbOf, hloc x hx]
  have hbn : ∀ k, (p.image cs lim base).bundle (p.wakeAt lim + k) = (wakeOps base)[k]?.map fun o => [o] := fun k => by
    show (if p.wakeAt lim + k < p.wakeAt lim then _ else _) = _
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
  let s1 : Backend.St := iter (p.image cs lim base) 6 s
  have h1 : s1.pc = 0 ∧ s1.Quiet ∧ s1.jump = none ∧ s1.trap = false ∧ s1.rs = (p.wakeAt lim + 6) :: s.rs ∧ s1.sp = base ∧ s1.mem = s.mem := by
    exact wake_steps base hbn hnx s hpc hq hj ht (by omega) (by omega)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
  have hst : (p.entry.params) = 0 := by
    replace hok := ok_P hok; simp only [okP, Bool.and_eq_true, Nat.ble_eq] at hok
    have := hok.1.1.1.1.2; rw [hkd] at this; simpa using this
  obtain ⟨t, g, b1, b2, b3, -, b5, b6, b7⟩ := packed_total hok hh hcs (by omega) hfr hFk hks Gd hGt hK hC hd s1 a1 a2 a3 a4 (by rw [a6]; exact hV)
    (p.wakeAt lim + 6) s.rs a5 (by rw [a5]; intro x hx; rcases List.mem_cons.mp hx with h | h; · rw [h]; exact Nat.le_add_right _ _
                                   · exact hret x h)
    (by rw [a5]; exact hcalls) (by rw [a6]; exact hb) (by rw [a6]; exact hbl) (by rw [a6]; omega) (by rw [a6]; exact hbe) (by rw [hkd]; exact Nat.zero_le _)
    (by rw [a6]; exact hGd) fuel top (by rw [a6]; exact htop) e m r e1 m1 (by rw [a7]; exact hAg) (fun i hi => absurd hi (by rw [hst]; exact Nat.not_lt_zero i)) hx hr
  rw [a6, a7] at b7
  refine ⟨t, StepsP.iter 6 (StepsP.mono (pb := pbOf (p.blks cs lim)) (pb' := p.image cs lim base) (fun x b h => ?_) rfl g), b1, b2, by rw [b3, a6], b5, b6, b7⟩
  by_cases hlt : x < p.wakeAt lim
  · exact (if_pos hlt).trans h
  · rw [hout x (by omega)] at h; cases h

/-- **`wake_total` for the program `P` that Rattle hands over**: the premise is a run of the call of the entry in `P`, before the driver's
passes, as in `packed_source`. -/
theorem wake_source {P : Program} {cs : Packing} {lim base : Word} (hok : p.ok lim = true) (hh : p.homed = true) (hcs : p.packOk cs lim = true)
    (hco : p.callOk = true) (hkd : p.kinds = []) (hlow : lim.toNat + 73 < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    (hb : spMax ≤ base.toNat) (hbl : base.toNat ≤ lim.toNat) (hbe : base.toNat % 2 = 0)
    {ks : List (String × (Backend.St → Backend.St))} (hFk : ForeignsOk ks p.fns) (hks : KsOk ks) (Gd : Nat → Bool) (hGt : p.onData = true → Small Gd lim) (hP : Carries Gd P p.fns)
    {K : Backend.St → Backend.St} {V : Nat → Prop} {d : Nat} (hK : ks.lookup panicSym = some K) (hC : PanicC K V d) (hd : d + 73 ≤ stackReserve)
    (hV : ∀ x, V x → x < base.toNat ∨ (p.spAt base).toNat ≤ x)
    (s : Backend.St) (hpc : s.pc = p.wakeAt lim) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hret : ∀ x ∈ s.rs, p.wakeAt lim ≤ x) (hcalls : s.rs.length + 1 + p.returns lim ≤ 16)
    (hGd : ∀ x, Gd x = true → x < base.toNat ∨ lim.toNat ≤ x ∨ p.InArr base x)
    (fuel : Nat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → s.mem x = m x)
    (hx : execG Gd P fuel (2 * (p.spAt base).toNat) [.call 0 (.fn p.entry.name) []] e m = some (r, e1, m1)) :
    ∃ t, StepsP (p.image cs lim base) ks s t ∧ t.pc = p.wakeAt lim + 6 ∧ t.rs = s.rs ∧ t.sp = base ∧ t.jump = none ∧ t.trap = false ∧
      ((r = .done ∧ t.g (wr 0) = e1 0 ∧ (∀ x, Gd x = true → t.mem x = m1 x) ∧
          ∀ x, x < base.toNat ∨ lim.toNat + stackReserve ≤ x → Gd x = false → t.mem x = s.mem x) ∨
        ((∃ u : Backend.St, t.mem = (K u).mem ∧ t.g (wr 0) = (K u).g (wr 0)) ∧
          ∀ x, x < base.toNat ∨ lim.toNat + stackReserve ≤ x → Gd x = false → ¬ V x → t.mem x = s.mem x)) := by
  obtain ⟨hck, hop, -, -, -⟩ := packOk_spec hcs
  have hloc : ∀ x, p.wakeAt lim ≤ x → locate (p.blks cs lim) 0 x = none := by
    intro x hx
    simp only [check, Bool.and_eq_true] at hck
    have h := locate_spec (p.blks cs lim) 0 x (Nat.zero_le _) (fun b hb => (b.good_of_check (List.all_eq_true.mp hck.1.1 b hb)).pos_len)
    cases hl : locate (p.blks cs lim) 0 x with
    | none => rfl
    | some ab =>
      obtain ⟨a, b⟩ := ab
      rw [hl] at h
      obtain ⟨-, -, h1, h2, h3, -⟩ := h
      have h4 := (h3 (x - a) (by omega)).1
      rw [hop, List.getElem?_eq_none (by rw [opsF_length]; show (p.ops lim).length ≤ _; have : p.wakeAt lim = (p.ops lim).length := rfl; omega),
        List.getElem?_eq_getElem (by omega)] at h4
      cases h4
  have hout : ∀ x, p.wakeAt lim ≤ x → (pbOf (p.blks cs lim)).bundle x = none := fun x hx => by simp only [pbOf, hloc x hx]
  have hnx : ∀ x, p.wakeAt lim ≤ x → (p.image cs lim base).next x = x + 1 := fun x hx => by
    show (pbOf (p.blks cs lim)).next x = _
    simp only [pbOf, hloc x hx]
  have hbn : ∀ k, (p.image cs lim base).bundle (p.wakeAt lim + k) = (wakeOps base)[k]?.map fun o => [o] := fun k => by
    show (if p.wakeAt lim + k < p.wakeAt lim then _ else _) = _
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
  let s1 : Backend.St := iter (p.image cs lim base) 6 s
  have h1 : s1.pc = 0 ∧ s1.Quiet ∧ s1.jump = none ∧ s1.trap = false ∧ s1.rs = (p.wakeAt lim + 6) :: s.rs ∧ s1.sp = base ∧ s1.mem = s.mem := by
    exact wake_steps base hbn hnx s hpc hq hj ht (by omega) (by omega)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
  have hcall : p.callOf s1 = [.call 0 (.fn p.entry.name) []] := by unfold callOf; rw [hkd]; rfl
  obtain ⟨t, g, b1, b2, b3, -, b5, b6, b7⟩ := packed_source hok hh hcs hco hlow hfr hFk hks Gd hGt hP hK hC hd s1 a1 a2 a3 a4 (by rw [a6]; exact hV)
    (p.wakeAt lim + 6) s.rs a5 (by rw [a5]; intro x hx; rcases List.mem_cons.mp hx with h | h; · rw [h]; exact Nat.le_add_right _ _
                                   · exact hret x h)
    (by rw [a5]; exact hcalls) (by rw [a6]; exact hb) (by rw [a6]; exact hbl) (by rw [a6]; exact hbe) (by rw [hkd]; exact Nat.zero_le _)
    (by rw [a6]; exact hGd) fuel e m r e1 m1 (by rw [a7]; exact hAg) (by rw [a6, hcall]; exact hx)
  rw [a6, a7] at b7
  refine ⟨t, StepsP.iter 6 (StepsP.mono (pb := pbOf (p.blks cs lim)) (pb' := p.image cs lim base) (fun x b h => ?_) rfl g), b1, b2, by rw [b3, a6], b5, b6, b7⟩
  by_cases hlt : x < p.wakeAt lim
  · exact (if_pos hlt).trans h
  · rw [hout x (by omega)] at h; cases h

omit [Vspa.Backend.Outs] in
/-- **It can sleep and wake for ever**: what `wake_total` asks of the state holds again at the next wake-up. -/
theorem wake_again {lim : Word} {s t s' : Backend.St} (hw : Wakes (p.wakeAt lim) t s') (hrs : t.rs = s.rs)
    (hret : ∀ x ∈ s.rs, p.wakeAt lim ≤ x) (hcalls : s.rs.length + 1 + p.returns lim ≤ 16) :
    s'.pc = p.wakeAt lim ∧ s'.Quiet ∧ s'.jump = none ∧ s'.trap = false ∧ (∀ x ∈ s'.rs, p.wakeAt lim ≤ x) ∧
      s'.rs.length + 1 + p.returns lim ≤ 16 := by
  refine ⟨hw.pc, hw.quiet, hw.jump, hw.trap, ?_, ?_⟩ <;> rcases hw.rs with h | h <;> rw [h]
  · rw [hrs]; exact hret
  · intro x hx; cases hx
  · rw [hrs]; exact hcalls
  · simp only [List.length_nil]; omega

end Prg
end Vspa.Pack.ProgPacked
