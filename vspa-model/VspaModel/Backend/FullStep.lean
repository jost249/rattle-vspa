/-
A bundle of scalar code on the machine of whole programs (`Machine/Full.lean`; docs/PROOFS.md, "The
kernels in the run").

The proofs of Rattle's code speak of `Backend.St` and of ops (`Backend/Scalar.lean`); `Full.step` runs the
decoded text, on the kernel machine's state with the scalar one around it. Here the two meet for one
bundle: if the states match (`Match`) and the decoded ops are the bundle's (`okX`), then what
`Full.step` leaves matches what `stepB` leaves. The state of the vector unit ages as in a bundle of a
kernel, because `Machine.step` itself runs: nothing about it is assumed.
-/
import VspaModel.Backend.KernelMachine
import VspaModel.Machine.Full
import VspaModel.Machine.Modes

namespace Vspa.Backend.FullStep
open Vspa.Machine (Reg Src Instr PostMod)
open Vspa.Machine.Full (SOp AMode LdKind Tgt modesOk)
open Vspa.Proofs

abbrev FSt := Vspa.Machine.Full.St

/-! ## The ops of a text -/

def gR (d : G) : Reg := ⟨false, d.val⟩
def aR (i : A) : Reg := ⟨true, i.val⟩

/-- The immediate `x` has the bits `w`. -/
def immIs (x : Src) (w : Word) : Bool :=
  match x with
  | .imm v => BitVec.ofInt 32 v == w
  | _ => false

/-- **The decoded op is the backend's op.** Jumps are not here (`okJ`). -/
def okX : Op → SOp → Bool
  | .mv d r, x => decide (x = .mv (gR d) (.reg (gR r)))
  | .mvi d v, .mv d' x => decide (d' = gR d) && immIs x v
  | .toA d r, x => decide (x = .mv (aR d) (.reg (gR r)))
  | .fromA d r, x => decide (x = .mv (gR d) (.reg (aR r)))
  | .mvA d r, x => decide (x = .mv (aR d) (.reg (aR r)))
  | .mvLabel d t, .mv d' x => decide (d' = gR d) && immIs x (BitVec.ofNat 32 t)
  | .mvSym d _ v, .mv d' x => decide (d' = gR d) && immIs x v
  | .mvSymA d _ v, .mv d' x => decide (d' = aR d) && immIs x v
  | .alu o d a b, x => decide (x = .alu o (gR d) (.reg (gR a)) (.reg (gR b)))
  | .alui o d a v, .alu o' d' x y => decide (o' = o) && decide (d' = gR d) && decide (x = .reg (gR a)) && immIs y v
  | .aluT o d v, .alu o' d' x y => decide (o' = o) && decide (d' = gR d) && decide (x = .reg (gR d)) && immIs y v
  | .not d r, x => decide (x = .not (gR d) (.reg (gR r)))
  | .cmp a b, x => decide (x = .cmp (.reg (gR a)) (.reg (gR b)))
  | .cmpLim a _ v off, .cmp x y => decide (x = .reg (gR a)) && immIs y (v - BitVec.ofNat 32 off)
  | .cmpi a v, .cmp x y => decide (x = .reg (gR a)) && immIs y v
  | .mvc c d r, x => decide (x = .mvc c (gR d) (.reg (gR r)))
  | .mvci c d v, .mvc c' d' x => decide (c' = c) && decide (d' = gR d) && immIs x v
  | .btst a n, x => decide (x = .btst (.reg (gR a)) n)
  | .aluc c o d a b, x => decide (x = .aluc c o (gR d) (.reg (gR a)) (.reg (gR b)))
  | .aluci c o d a v, .aluc c' o' d' x y => decide (c' = c) && decide (o' = o) && decide (d' = gR d) && decide (x = .reg (gR a)) && immIs y v
  | .addSp n, .addSp k => BitVec.ofInt 32 k == BitVec.ofNat 32 n
  | .subSp n, .addSp k => BitVec.ofInt 32 k == - BitVec.ofNat 32 n
  | .fromSp d, x => decide (x = .fromSp (gR d))
  | .toSp r, x => decide (x = .toSp (.reg (gR r)))
  | .ld d b off, x => decide (x = .ld .word (gR d) (.off (aR b) off))
  | .ldh d b off, x => decide (x = .ld .half (gR d) (.off (aR b) off))
  | .ldhs d b off, x => decide (x = .ld .halfS (gR d) (.off (aR b) off))
  | .ldSp d k, x => decide (x = .ld .word (gR d) (.sp (-(k : Int))))
  | .ldhSp d k, x => decide (x = .ld .half (gR d) (.sp (-(k : Int))))
  | .ldhsSp d k, x => decide (x = .ld .halfS (gR d) (.sp (-(k : Int))))
  | .ldPost d b k, x => decide (x = .ld .word (gR d) (.post (aR b) (.units k)))
  | .ldhPost d b k, x => decide (x = .ld .half (gR d) (.post (aR b) (.units k)))
  | .ldhsPost d b k, x => decide (x = .ld .halfS (gR d) (.post (aR b) (.units k)))
  | .st b off r, x => decide (x = .st false (.off (aR b) off) (gR r))
  | .sth b off r, x => decide (x = .st true (.off (aR b) off) (gR r))
  | .stSp k r, x => decide (x = .st false (.sp (-(k : Int))) (gR r))
  | .stSpUp k r, x => decide (x = .st false (.sp k) (gR r))
  | .stSpA k r, x => decide (x = .st false (.sp (-(k : Int))) (aR r))
  | .sthSp k r, x => decide (x = .st true (.sp (-(k : Int))) (gR r))
  | .stPost b k r, x => decide (x = .st false (.post (aR b) (.units k)) (gR r))
  | .sthPost b k r, x => decide (x = .st true (.post (aR b) (.units k)) (gR r))
  | .ldx d b i, x => decide (x = .ld .word (gR d) (.idx (aR b) (gR i) 1))
  | .ldx2 d b i, x => decide (x = .ld .word (gR d) (.idx (aR b) (gR i) 2))
  | .ldhx d b i, x => decide (x = .ld .half (gR d) (.idx (aR b) (gR i) 1))
  | .ldhsx d b i, x => decide (x = .ld .halfS (gR d) (.idx (aR b) (gR i) 1))
  | .sthx b i r, x => decide (x = .st true (.idx (aR b) (gR i) 1) (gR r))
  | .stx2 b i r, x => decide (x = .st false (.idx (aR b) (gR i) 2) (gR r))
  | _, _ => false

/-! ## Matching states -/

/-- Registers and memory of the scalar state in the machine's. -/
structure Regs (s : St) (m : MSt) : Prop where
  a_size : m.a.size = 20
  g_size : m.g.size = 12
  a : ∀ i : A, m.a[i.val]! = s.a i
  g : ∀ i : G, m.g[i.val]! = s.g i
  mem : ∀ w, m.memWord w = readWord s.mem (2 * w)

/-- A register write in flight as `Machine.St.sload` has it. -/
def pf (p : G × Word × Nat) : Nat × Nat × Word := (p.2.2 - 1, 100 + p.1.val, p.2.1)

/-- The same register writes in flight, in the same order. -/
structure Pend (p : List (G × Word × Nat)) (l : List (Nat × Nat × Word)) : Prop where
  pos : ∀ x ∈ p, 1 ≤ x.2.2
  eq : l = p.map pf

/-- What a scalar bundle leaves alone between its ops. -/
structure Frame (m0 m : MSt) : Prop where
  snaps : m.snaps = m0.snaps
  halted : m.halted = m0.halted
  jump : m.jump = m0.jump
  loops : m.loops = m0.loops
  fault : m.fault = m0.fault
  vra : m.vra = m0.vra
  vraU : m.vraU = m0.vraU
  ops : m.ops = m0.ops
  mode : m.mode = m0.mode
  sprec : m.sprec = m0.sprec
  pc : m.pc = m0.pc
  creg : m.creg = m0.creg

/-- The data of the two states match. -/
structure Match (s : St) (t : FSt) : Prop where
  regs : Regs s t.m
  pend : Pend s.pending t.m.sload
  flying : ∀ l ∈ t.m.inflight, ∃ p ∈ s.pending, l.due + 1 ≤ p.2.2
  sp : t.sp = s.sp
  flags : t.flags = s.flags
  flagsP : t.flagsP = s.flagsP

theorem reg_g {s : St} {m : MSt} (h : Regs s m) (d : G) : m.reg (gR d) = s.g d := h.g d
theorem reg_a {s : St} {m : MSt} (h : Regs s m) (d : A) : m.reg (aR d) = s.a d := h.a d

theorem src_imm {m : MSt} {x : Src} {w : Word} (h : immIs x w = true) : m.src x = w := by
  cases x with
  | reg => cases h
  | imm v => exact eq_of_beq h

theorem set_get {l : Array Word} {n : Nat} (hs : l.size = n) (i j : Fin n) (v : Word) :
    (l.set! i.val v)[j.val]! = if j = i then v else l[j.val]! := by
  have hi : i.val < l.size := by rw [hs]; exact i.isLt
  have hj : j.val < l.size := by rw [hs]; exact j.isLt
  by_cases e : j = i
  · subst e; simp [hj]
  · have : i.val ≠ j.val := fun h => e (Fin.ext h.symm)
    simp [e, hj, this, Array.getElem?_setIfInBounds]

theorem Regs.setG {s : St} {m : MSt} (h : Regs s m) (d : G) (v : Word) :
    Regs { s with g := upd s.g d v } (m.setReg (gR d) v) where
  a_size := h.a_size
  g_size := by show (m.g.set! _ _).size = 12; simp [h.g_size]
  a := h.a
  g i := by show (m.g.set! d.val v)[i.val]! = upd s.g d v i; rw [set_get h.g_size]; unfold upd; rw [h.g]
  mem := h.mem

theorem Regs.setA {s : St} {m : MSt} (h : Regs s m) (d : A) (v : Word) :
    Regs { s with a := upd s.a d v } (m.setReg (aR d) v) where
  a_size := by show (m.a.set! _ _).size = 20; simp [h.a_size]
  g_size := h.g_size
  a i := by show (m.a.set! d.val v)[i.val]! = upd s.a d v i; rw [set_get h.a_size]; unfold upd; rw [h.a]
  g := h.g
  mem := h.mem

/-! ## Memory -/

theorem readWord_two (mem : Nat → Half) (w : Nat) : readWord mem (2 * w) = mem (2 * w + 1) ++ mem (2 * w) := by
  unfold readWord; rw [show 2 * w - 2 * w % 2 = 2 * w by omega]

theorem lo_app (x y : Half) : (x ++ y).extractLsb' 0 16 = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  rw [if_pos (by omega)]; simp [hi]

theorem hi_app (x y : Half) : (x ++ y).extractLsb' 16 16 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  rw [if_neg (by omega), show 16 + i - 16 = i by omega]; simp [hi]

theorem halfAt_eq {s : St} {m : MSt} (h : Regs s m) (x : Nat) : Vspa.Machine.Full.halfAt m x = s.mem x := by
  unfold Vspa.Machine.Full.halfAt
  rw [h.mem, readWord_two, lo_app, hi_app]
  split
  · rw [show 2 * (x / 2) = x by omega]
  · rw [show 2 * (x / 2) + 1 = x by omega]

theorem word_eq {s : St} {m : MSt} (h : Regs s m) (x : Nat) : m.memWord (x / 2) = readWord s.mem x := by
  rw [h.mem, readWord_two]; unfold readWord
  rw [show 2 * (x / 2) = x - x % 2 by omega]

theorem store_word (mem : Nat → Half) (h : Nat) (v : Word) (w : Nat) :
    readWord (writeWord mem h v) (2 * w) = if h / 2 = w then v else readWord mem (2 * w) := by
  split
  · next e =>
    have := readWord_writeWord mem h v
    unfold readWord at this ⊢
    rw [show 2 * w - 2 * w % 2 = h - h % 2 by omega]; exact this
  · next e => exact Mir.readWord_writeWord_ne _ _ _ _ (by omega)

theorem store_half (mem : Nat → Half) (h : Nat) (v : Half) (w : Nat) :
    readWord (updMem mem h v) (2 * w) = if h / 2 = w then
      (if h % 2 = 0 then mem (2 * w + 1) ++ v else v ++ mem (2 * w)) else readWord mem (2 * w) := by
  rw [readWord_two, readWord_two]
  unfold updMem
  by_cases e : h / 2 = w
  · rw [if_pos e]
    by_cases e2 : h % 2 = 0
    · rw [if_pos e2, if_neg (by omega), if_pos (by omega)]
    · rw [if_neg e2, if_pos (by omega), if_neg (by omega)]
  · rw [if_neg e, if_neg (by omega), if_neg (by omega)]

theorem store_mem (m : MSt) (h : Nat) (half : Bool) (v : Word) (w : Nat) :
    (Vspa.Machine.Full.store m h half v).memWord w = if h / 2 = w then
      (if !half then v else if h % 2 = 0 then (m.memWord w).extractLsb' 16 16 ++ v.extractLsb' 0 16
        else v.extractLsb' 0 16 ++ (m.memWord w).extractLsb' 0 16) else m.memWord w := by
  show (m.dmem.insert (h / 2) _).getD w 0#32 = _
  rw [Std.HashMap.getD_insert]
  by_cases e : h / 2 = w
  · subst e; simp
  · simp [e]; rfl

theorem Regs.storeW {s : St} {m : MSt} (hr : Regs s m) (h : Nat) (v : Word) :
    Regs { s with mem := writeWord s.mem h v } (Vspa.Machine.Full.store m h false v) where
  a_size := hr.a_size
  g_size := hr.g_size
  a := hr.a
  g := hr.g
  mem w := by
    rw [store_mem]; show _ = readWord (writeWord s.mem h v) _; rw [store_word, hr.mem]; simp

theorem Regs.storeH {s : St} {m : MSt} (hr : Regs s m) (h : Nat) (v : Word) :
    Regs { s with mem := updMem s.mem h (v.setWidth 16) } (Vspa.Machine.Full.store m h true v) where
  a_size := hr.a_size
  g_size := hr.g_size
  a := hr.a
  g := hr.g
  mem w := by
    rw [store_mem]; show _ = readWord (updMem s.mem h _) _
    have e : v.extractLsb' 0 16 = v.setWidth 16 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    rw [store_half, hr.mem, readWord_two, lo_app, hi_app, e]; simp

/-! ## One op -/

/-- What the ops of a bundle leave alone. -/
structure XFrame (t0 t : FSt) : Prop where
  m : Frame t0.m t.m
  seg : t.seg = t0.seg
  rs : t.rs = t0.rs
  below : t.below = t0.below
  jump : t.jump = t0.jump
  gPrev : t.gPrev = t0.gPrev
  out : t.out = t0.out
  halted : t.halted = t0.halted

theorem XFrame.refl (t : FSt) : XFrame t t :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem XFrame.trans {a b c : FSt} (h : XFrame a b) (k : XFrame b c) : XFrame a c :=
  ⟨⟨k.m.snaps.trans h.m.snaps, k.m.halted.trans h.m.halted, k.m.jump.trans h.m.jump, k.m.loops.trans h.m.loops,
    k.m.fault.trans h.m.fault, k.m.vra.trans h.m.vra, k.m.vraU.trans h.m.vraU, k.m.ops.trans h.m.ops,
    k.m.mode.trans h.m.mode, k.m.sprec.trans h.m.sprec, k.m.pc.trans h.m.pc, k.m.creg.trans h.m.creg⟩,
    k.seg.trans h.seg, k.rs.trans h.rs, k.below.trans h.below, k.jump.trans h.jump, k.gPrev.trans h.gPrev,
    k.out.trans h.out, k.halted.trans h.halted⟩

theorem frame_setReg (m : MSt) (r : Reg) (v : Word) : Frame m (m.setReg r v) := by
  unfold Vspa.Machine.St.setReg; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem xframe_m (t : FSt) (m : MSt) (h : Frame t.m m) : XFrame t { t with m := m } :=
  ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem setReg_sload (m : MSt) (r : Reg) (v : Word) : (m.setReg r v).sload = m.sload := by
  unfold Vspa.Machine.St.setReg; split <;> rfl
theorem setReg_inflight (m : MSt) (r : Reg) (v : Word) : (m.setReg r v).inflight = m.inflight := by
  unfold Vspa.Machine.St.setReg; split <;> rfl

/-- A register write that the next bundle sees. -/
theorem Match.g0 {u : St} {t : FSt} (h : Match u t) (d : G) (v : Word) :
    Match (u.write d v 0) { t with m := t.m.setReg (gR d) v } ∧ XFrame t { t with m := t.m.setReg (gR d) v } :=
  ⟨⟨h.regs.setG d v, by rw [setReg_sload]; exact h.pend, by rw [setReg_inflight]; exact h.flying, h.sp, h.flags, h.flagsP⟩,
    xframe_m t _ (frame_setReg _ _ _)⟩

theorem Match.a0 {u : St} {t : FSt} (h : Match u t) (d : A) (v : Word) :
    Match { u with a := upd u.a d v } { t with m := t.m.setReg (aR d) v } ∧
      XFrame t { t with m := t.m.setReg (aR d) v } :=
  ⟨⟨h.regs.setA d v, by rw [setReg_sload]; exact h.pend, by rw [setReg_inflight]; exact h.flying, h.sp, h.flags, h.flagsP⟩,
    xframe_m t _ (frame_setReg _ _ _)⟩

theorem Pend.snoc {p : List (G × Word × Nat)} {l : List (Nat × Nat × Word)} (h : Pend p l) (d : G) (v : Word) (n : Nat) :
    Pend (p ++ [(d, v, n + 1)]) (l ++ [(n, 100 + d.val, v)]) where
  pos x hx := by
    rcases List.mem_append.mp hx with hx | hx
    · exact h.pos x hx
    · cases List.mem_singleton.mp hx; show 1 ≤ n + 1; omega
  eq := by rw [h.eq]; simp [pf]

/-- A register write that lands later, and with `l` a line for the load data beside it. -/
theorem Match.late {u : St} {t : FSt} (h : Match u t) (d : G) (v : Word) (n : Nat)
    (l : List Vspa.Machine.Landing) (hl : ∀ x ∈ l, x.due + 1 ≤ n + 1) :
    Match (u.write d v (n + 1)) { t with m := { t.m with
        sload := t.m.sload ++ [(n, 100 + d.val, v)], inflight := t.m.inflight ++ l } } ∧
      XFrame t { t with m := { t.m with
        sload := t.m.sload ++ [(n, 100 + d.val, v)], inflight := t.m.inflight ++ l } } := by
  have e : u.write d v (n + 1) = { u with pending := u.pending ++ [(d, v, n + 1)] } := if_neg (by omega)
  rw [e]
  refine ⟨⟨⟨h.regs.a_size, h.regs.g_size, h.regs.a, h.regs.g, h.regs.mem⟩, h.pend.snoc d v n, fun x hx => ?_,
    h.sp, h.flags, h.flagsP⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨p, hp, h2⟩ := h.flying x hx
    exact ⟨p, List.mem_append_left _ hp, h2⟩
  · exact ⟨(d, v, n + 1), List.mem_append_right _ (List.mem_singleton.mpr rfl), hl x hx⟩

theorem Match.mem' {u : St} {t : FSt} (h : Match u t) (mem : Nat → Half) (m : MSt) (o : List Nat)
    (hr : Regs { u with mem := mem } m) (hf : Frame t.m m) (hs : m.sload = t.m.sload)
    (hi : ∀ l ∈ m.inflight, ∃ l' ∈ t.m.inflight, l.due = l'.due) :
    Match { u with mem := mem } { t with m := m, odd := o } ∧ XFrame t { t with m := m, odd := o } :=
  ⟨⟨hr, by show Pend _ m.sload; rw [hs]; exact h.pend, fun l hl => by
      obtain ⟨l', h1, h2⟩ := hi l hl
      obtain ⟨p, h3, h4⟩ := h.flying l' h1
      exact ⟨p, h3, by rw [h2]; exact h4⟩, h.sp, h.flags, h.flagsP⟩,
    ⟨hf, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- No `mpy` lands with an earlier `div` (or beside a load) in one register. -/
def noClash (u : St) : Op → Prop
  | .alu .mpy d _ _ | .alui .mpy d _ _ | .aluT .mpy d _ => ∀ p ∈ u.pending, ¬ (p.1 = d ∧ p.2.2 = 3)
  | _ => True

theorem cut_g (o : Alu) (d : G) (v : Word) : o.cut (gR d) v = v := by cases o <;> rfl

/-- `exec` of an ALU op. -/
theorem exec_alu (P : Vspa.Machine.Full.Prog) {s u : St} {F t : FSt} (o : Alu) (d : G) (x y : Src)
    (a b : Word) (ha : F.m.src x = a) (hb : F.m.src y = b) (h : Match u t)
    (hc : o = .mpy → ∀ p ∈ u.pending, ¬ (p.1 = d ∧ p.2.2 = 3)) :
    ∃ t', Vspa.Machine.Full.exec P F t (.alu o (gR d) x y) = .ok t' ∧
      Match (u.write d (o.eval a b) o.latency) t' ∧ XFrame t t' := by
  subst ha hb
  have hno : (o.latency = 3 && t.m.sload.any (fun l => l.1 == 2 && l.2.1 == Vspa.Machine.Full.regNo (gR d))) = false := by
    cases o <;> try rfl
    simp only [Bool.and_eq_false_iff, List.any_eq_false]
    right
    intro l hl
    rw [h.pend.eq] at hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
    have h1 := h.pend.pos p hp
    have h2 := hc rfl p hp
    simp only [pf, Vspa.Machine.Full.regNo, gR, Bool.false_eq_true, if_false, Bool.and_eq_true, beq_iff_eq]
    rintro ⟨h3, h4⟩
    exact h2 ⟨Fin.ext (by omega), by omega⟩
  unfold Vspa.Machine.Full.exec
  simp only [hno, Bool.false_eq_true, if_false, cut_g]
  refine ⟨_, rfl, ?_⟩
  by_cases hl : o.latency = 0
  · rw [hl]; exact h.g0 d _
  · obtain ⟨n, hn⟩ : ∃ n, o.latency = n + 1 := ⟨o.latency - 1, by omega⟩
    rw [hn]
    have := h.late d (o.eval (F.m.src x) (F.m.src y)) n [] (fun _ h => nomatch h)
    simp only [List.append_nil] at this
    exact this

theorem addr_off {s : St} {F : FSt} (hr : Regs s F.m) (b : A) (off : Nat) :
    AMode.addr F (.off (aR b) off) = s.addr b off := by
  show (((F.m.reg (aR b)).toNat + (off : Int)) % 2 ^ 31).toNat = _
  rw [reg_a hr]; unfold St.addr; omega

theorem addr_spm {s : St} {F : FSt} (hs : F.sp = s.sp) (k : Nat) :
    AMode.addr F (.sp (-(k : Int))) = s.sp.toNat - k := by
  show ((F.sp).toNat + (-(k : Int))).toNat = _
  rw [hs]; omega

theorem addr_spp {s : St} {F : FSt} (hs : F.sp = s.sp) (k : Nat) :
    AMode.addr F (.sp k) = s.sp.toNat + k := by
  show ((F.sp).toNat + (k : Int)).toNat = _
  rw [hs]; omega

theorem addr_post {s : St} {F : FSt} (hr : Regs s F.m) (b : A) (k : Nat) :
    AMode.addr F (.post (aR b) (.units k)) = s.addr b 0 := by
  show (F.m.reg (aR b)).toNat % 2 ^ 31 = _
  rw [reg_a hr]; rfl

theorem addr_idx {s : St} {F : FSt} (hr : Regs s F.m) (b : A) (i : G) (k : Nat) :
    AMode.addr F (.idx (aR b) (gR i) k) = s.idx b i k := by
  show ((F.m.reg (aR b)).toNat + k * (F.m.reg (gR i)).toNat) % 2 ^ 31 = _
  rw [reg_a hr, reg_g hr]; rfl

/-- The pointer step of a memory op. -/
theorem step_post {s u : St} {F t : FSt} (hr : Regs s F.m) (h : Match u t) (b : A) (k : Nat) :
    AMode.step F t.m (.post (aR b) (.units k)) = t.m.setReg (aR b) (stepA (s.a b) k) := by
  show t.m.setReg (aR b) (AMode.cut (aR b) (Vspa.Machine.postMod F.m (F.m.reg (aR b)) (.units k))) = _
  rw [reg_a hr]
  show t.m.setReg (aR b) (BitVec.ofNat 32 ((s.a b + BitVec.ofInt 32 (k : Int)).toNat % 2 ^ Target.addrBits)) = _
  rw [BitVec.ofInt_natCast]; rfl

theorem read_word {s : St} {m : MSt} (h : Regs s m) (x : Nat) : LdKind.read m x .word = readWord s.mem x := word_eq h x
theorem read_half {s : St} {m : MSt} (h : Regs s m) (x : Nat) : LdKind.read m x .half = (s.mem x).setWidth 32 := by
  show (Vspa.Machine.Full.halfAt m x).setWidth 32 = _; rw [halfAt_eq h]
theorem read_halfS {s : St} {m : MSt} (h : Regs s m) (x : Nat) : LdKind.read m x .halfS = (s.mem x).signExtend 32 := by
  show (Vspa.Machine.Full.halfAt m x).signExtend 32 = _; rw [halfAt_eq h]

/-- A load; `t1` is `t` after the pointer's step. -/
theorem exec_ld (P : Vspa.Machine.Full.Prog) {F t : FSt} {u1 : St} (k : LdKind) (d : G) (m : AMode) (v : Word)
    (hv : k.read F.m (m.addr F) = v) (h : Match u1 { t with m := m.step F t.m })
    (hx : XFrame t { t with m := m.step F t.m }) :
    ∃ t', Vspa.Machine.Full.exec P F t (.ld k (gR d) m) = .ok t' ∧ Match (u1.write d v 3) t' ∧ XFrame t t' := by
  subst hv
  obtain ⟨h1, h2⟩ := h.late d (k.read F.m (m.addr F)) 2
    [{ due := 2, line := (F.m.memLine (m.addr F)).1, off := m.addr F % Vspa.Machine.lineHalves,
       lineU := (F.m.memLine (m.addr F)).2 }] (fun x hx => by cases List.mem_singleton.mp hx; exact Nat.le_refl 3)
  exact ⟨_, rfl, h1, hx.trans h2⟩

/-- A store. -/
theorem exec_st (P : Vspa.Machine.Full.Prog) {F t : FSt} {u1 : St} (half : Bool) (m : AMode) (r : Reg) (v : Word)
    (mem : Nat → Half) (hv : F.m.reg r = v) (h : Match u1 { t with m := m.step F t.m })
    (hx : XFrame t { t with m := m.step F t.m })
    (hr : Regs { u1 with mem := mem } (Vspa.Machine.Full.store (m.step F t.m) (m.addr F) half v)) :
    ∃ t', Vspa.Machine.Full.exec P F t (.st half m r) = .ok t' ∧ Match { u1 with mem := mem } t' ∧ XFrame t t' := by
  subst hv
  have hf : Frame (m.step F t.m) (Vspa.Machine.Full.store (m.step F t.m) (m.addr F) half (F.m.reg r)) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold Vspa.Machine.Full.exec
  by_cases e : m.addr F % 2 = 0
  · obtain ⟨h1, h2⟩ := h.mem' mem _ t.odd hr hf rfl (fun l hl => ⟨l, hl, rfl⟩)
    refine ⟨_, by simp only [e, if_true]; rfl, h1, hx.trans h2⟩
  · obtain ⟨h1, h2⟩ := h.mem' mem { Vspa.Machine.Full.store (m.step F t.m) (m.addr F) half (F.m.reg r) with
        inflight := (Vspa.Machine.Full.store (m.step F t.m) (m.addr F) half (F.m.reg r)).inflight.map fun l =>
          if l.due == 1 then { l with off := l.off ||| 1 } else l } (0 :: t.odd)
      ⟨hr.a_size, hr.g_size, hr.a, hr.g, hr.mem⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
      (fun l hl => by
        obtain ⟨l', h1, rfl⟩ := List.mem_map.mp hl
        exact ⟨l', h1, by split <;> rfl⟩)
    refine ⟨_, by simp only [e, if_false]; rfl, h1, hx.trans h2⟩

/-- **One op.** `s` and `F` match before the bundle, `u` and `t` after its earlier ops. -/
theorem exec_ok (P : Vspa.Machine.Full.Prog) {s u : St} {F t : FSt} {op : Op} {x : SOp} (hx : okX op x = true)
    (hr : Regs s F.m) (hsp : F.sp = s.sp) (hfl : F.flags = s.flags) (h : Match u t) (hc : noClash u op) :
    ∃ t', Vspa.Machine.Full.exec P F t x = .ok t' ∧ Match (exec s u op) t' ∧ XFrame t t' := by
  have xr : XFrame t t := XFrame.refl t
  have holds : ∀ c : Cond, F.holds c = c.on s.flags.1 s.flags.2 := fun c => by
    unfold Vspa.Machine.Full.St.holds; rw [hfl]
  have rg : ∀ r : G, F.m.src (.reg (gR r)) = s.g r := fun r => reg_g hr r
  have ra : ∀ r : A, F.m.src (.reg (aR r)) = s.a r := fun r => reg_a hr r
  have mvg : ∀ (d : G) (y : Src) (v : Word), F.m.src y = v →
      ∃ t', Vspa.Machine.Full.exec P F t (.mv (gR d) y) = .ok t' ∧ Match (u.write d v 0) t' ∧ XFrame t t' :=
    fun d y v e => by subst e; exact ⟨_, rfl, h.g0 d _⟩
  have mva : ∀ (d : A) (y : Src) (v : Word), F.m.src y = v →
      ∃ t', Vspa.Machine.Full.exec P F t (.mv (aR d) y) = .ok t' ∧ Match { u with a := upd u.a d v } t' ∧ XFrame t t' :=
    fun d y v e => by subst e; exact ⟨_, rfl, h.a0 d _⟩
  have cmp : ∀ (y z : Src) (v w : Word), F.m.src y = v → F.m.src z = w →
      ∃ t', Vspa.Machine.Full.exec P F t (.cmp y z) = .ok t' ∧ Match { u with flagsP := some (v, w, 1) } t' ∧ XFrame t t' :=
    fun y z v w e1 e2 => by
      subst e1 e2
      exact ⟨_, rfl, ⟨⟨h.regs.a_size, h.regs.g_size, h.regs.a, h.regs.g, h.regs.mem⟩, h.pend, h.flying, h.sp, h.flags, rfl⟩,
        ⟨xr.m, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have mvc : ∀ (c : Cond) (d : G) (y : Src) (v : Word), F.m.src y = v →
      ∃ t', Vspa.Machine.Full.exec P F t (.mvc c (gR d) y) = .ok t' ∧
        Match (if c.on s.flags.1 s.flags.2 then u.write d v 0 else u) t' ∧ XFrame t t' :=
    fun c d y v e => by
      subst e
      show ∃ t', Except.ok (if F.holds c then { t with m := t.m.setReg (gR d) (F.m.src y) } else t) = .ok t' ∧ _
      rw [holds c]
      by_cases hh : c.on s.flags.1 s.flags.2 = true
      · rw [if_pos hh, if_pos hh]; exact ⟨_, rfl, h.g0 d _⟩
      · rw [if_neg hh, if_neg hh]; exact ⟨_, rfl, h, xr⟩
  have aluc : ∀ (c : Cond) (o : COp) (d : G) (x y : Src) (v w : Word), F.m.src x = v → F.m.src y = w →
      ∃ t', Vspa.Machine.Full.exec P F t (.aluc c o (gR d) x y) = .ok t' ∧
        Match (if c.on s.flags.1 s.flags.2 then u.write d (o.alu.eval v w) 0 else u) t' ∧ XFrame t t' :=
    fun c o d x y v w e1 e2 => by
      subst e1 e2
      show ∃ t', Except.ok (if F.holds c then { t with m := t.m.setReg (gR d) (o.alu.eval (F.m.src x) (F.m.src y)) } else t) = .ok t' ∧ _
      rw [holds c]
      by_cases hh : c.on s.flags.1 s.flags.2 = true
      · rw [if_pos hh, if_pos hh]; exact ⟨_, rfl, h.g0 d _⟩
      · rw [if_neg hh, if_neg hh]; exact ⟨_, rfl, h, xr⟩
  have sps : ∀ v : Word, Match { u with sp := v } { t with sp := v } ∧ XFrame t { t with sp := v } := fun v =>
    ⟨⟨⟨h.regs.a_size, h.regs.g_size, h.regs.a, h.regs.g, h.regs.mem⟩, h.pend, h.flying, rfl, h.flags, h.flagsP⟩,
      ⟨xr.m, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have post : ∀ (b : A) (k : Nat), Match { u with a := upd u.a b (stepA (s.a b) k) }
      { t with m := AMode.step F t.m (.post (aR b) (.units k)) } ∧
      XFrame t { t with m := AMode.step F t.m (.post (aR b) (.units k)) } := fun b k => by
    rw [step_post hr h]; exact h.a0 b _
  cases op with
  | mv d r => cases of_decide_eq_true hx; exact mvg d _ _ (rg r)
  | toA d r => cases of_decide_eq_true hx; exact mva d _ _ (rg r)
  | fromA d r => cases of_decide_eq_true hx; exact mvg d _ _ (ra r)
  | mvA d r => cases of_decide_eq_true hx; exact mva d _ _ (ra r)
  | mvi d v =>
    cases x <;> simp only [okX, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at hx
    obtain ⟨rfl, h2⟩ := hx; exact mvg d _ _ (src_imm h2)
  | mvLabel d v =>
    cases x <;> simp only [okX, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at hx
    obtain ⟨rfl, h2⟩ := hx; exact mvg d _ _ (src_imm h2)
  | mvSym d _ v =>
    cases x <;> simp only [okX, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at hx
    obtain ⟨rfl, h2⟩ := hx; exact mvg d _ _ (src_imm h2)
  | mvSymA d _ v =>
    cases x <;> simp only [okX, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at hx
    obtain ⟨rfl, h2⟩ := hx; exact mva d _ _ (src_imm h2)
  | alu o d a b =>
    cases of_decide_eq_true hx
    exact exec_alu P (s := s) o d _ _ _ _ (rg a) (rg b) h (fun e => by subst e; exact hc)
  | alui o d a v =>
    cases x <;> simp only [okX, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at hx
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h2⟩ := hx
    exact exec_alu P (s := s) _ d _ _ _ _ (rg a) (src_imm h2) h (fun e => by subst e; exact hc)
  | aluT o d v =>
    cases x <;> simp only [okX, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at hx
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h2⟩ := hx
    exact exec_alu P (s := s) _ d _ _ _ _ (rg d) (src_imm h2) h (fun e => by subst e; exact hc)
  | not d r =>
    cases of_decide_eq_true hx
    refine ⟨_, rfl, ?_⟩
    rw [rg]; exact h.g0 d _
  | cmp a b => cases of_decide_eq_true hx; exact cmp _ _ _ _ (rg a) (rg b)
  | cmpLim a _ v off =>
    cases x <;> simp only [okX, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at hx
    obtain ⟨rfl, h2⟩ := hx; exact cmp _ _ _ _ (rg a) (src_imm h2)
  | cmpi a v =>
    cases x <;> simp only [okX, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at hx
    obtain ⟨rfl, h2⟩ := hx; exact cmp _ _ _ _ (rg a) (src_imm h2)
  | mvc c d r => cases of_decide_eq_true hx; exact mvc c d _ _ (rg r)
  | mvci c d v =>
    cases x <;> simp only [okX, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at hx
    obtain ⟨⟨rfl, rfl⟩, h2⟩ := hx; exact mvc _ d _ _ (src_imm h2)
  | btst a n =>
    cases of_decide_eq_true hx
    refine ⟨_, rfl, ⟨⟨h.regs.a_size, h.regs.g_size, h.regs.a, h.regs.g, h.regs.mem⟩, h.pend, h.flying, h.sp, h.flags, ?_⟩,
      ⟨xr.m, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    show some (t.flags.1, (⟨t.flags.2.y, some (F.m.src (.reg (gR a)) &&& (1#32 <<< n))⟩ : FlagY), 1) = _
    rw [rg, h.flags]
    rfl
  | aluc c o d a b => cases of_decide_eq_true hx; exact aluc c o d _ _ _ _ (rg a) (rg b)
  | aluci c o d a v =>
    cases x <;> simp only [okX, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at hx
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h2⟩ := hx; exact aluc _ _ d _ _ _ _ (rg a) (src_imm h2)
  | addSp n =>
    cases x <;> simp only [okX, beq_iff_eq, Bool.false_eq_true] at hx
    refine ⟨_, rfl, ?_⟩
    rw [hx, h.sp]; exact sps _
  | subSp n =>
    cases x <;> simp only [okX, beq_iff_eq, Bool.false_eq_true] at hx
    refine ⟨_, rfl, ?_⟩
    rw [hx, h.sp, ← BitVec.sub_eq_add_neg]; exact sps _
  | fromSp d =>
    cases of_decide_eq_true hx
    refine ⟨_, rfl, ?_⟩
    rw [hsp]; exact h.g0 d _
  | toSp r =>
    cases of_decide_eq_true hx
    refine ⟨_, rfl, ?_⟩
    rw [rg]; exact sps _
  | ld d b off =>
    cases of_decide_eq_true hx
    exact exec_ld P _ d _ _ (by rw [addr_off hr, read_word hr]) h xr
  | ldh d b off =>
    cases of_decide_eq_true hx
    exact exec_ld P _ d _ _ (by rw [addr_off hr, read_half hr]) h xr
  | ldhs d b off =>
    cases of_decide_eq_true hx
    exact exec_ld P _ d _ _ (by rw [addr_off hr, read_halfS hr]) h xr
  | ldSp d k =>
    cases of_decide_eq_true hx
    exact exec_ld P _ d _ _ (by rw [addr_spm hsp, read_word hr]) h xr
  | ldhSp d k =>
    cases of_decide_eq_true hx
    exact exec_ld P _ d _ _ (by rw [addr_spm hsp, read_half hr]) h xr
  | ldhsSp d k =>
    cases of_decide_eq_true hx
    exact exec_ld P _ d _ _ (by rw [addr_spm hsp, read_halfS hr]) h xr
  | ldPost d b k =>
    cases of_decide_eq_true hx
    exact exec_ld P _ d _ _ (by rw [addr_post hr, read_word hr]) (post b k).1 (post b k).2
  | ldhPost d b k =>
    cases of_decide_eq_true hx
    exact exec_ld P _ d _ _ (by rw [addr_post hr, read_half hr]) (post b k).1 (post b k).2
  | ldhsPost d b k =>
    cases of_decide_eq_true hx
    exact exec_ld P _ d _ _ (by rw [addr_post hr, read_halfS hr]) (post b k).1 (post b k).2
  | st b off r =>
    cases of_decide_eq_true hx
    exact exec_st P _ _ _ _ _ (rg r) h xr (by rw [addr_off hr]; exact h.regs.storeW _ _)
  | sth b off r =>
    cases of_decide_eq_true hx
    exact exec_st P _ _ _ _ _ (rg r) h xr (by rw [addr_off hr]; exact h.regs.storeH _ _)
  | stSp k r =>
    cases of_decide_eq_true hx
    exact exec_st P _ _ _ _ _ (rg r) h xr (by rw [addr_spm hsp]; exact h.regs.storeW _ _)
  | stSpUp k r =>
    cases of_decide_eq_true hx
    exact exec_st P _ _ _ _ _ (rg r) h xr (by rw [addr_spp hsp]; exact h.regs.storeW _ _)
  | stSpA k r =>
    cases of_decide_eq_true hx
    exact exec_st P _ _ _ _ _ (ra r) h xr (by rw [addr_spm hsp]; exact h.regs.storeW _ _)
  | sthSp k r =>
    cases of_decide_eq_true hx
    exact exec_st P _ _ _ _ _ (rg r) h xr (by rw [addr_spm hsp]; exact h.regs.storeH _ _)
  | stPost b k r =>
    cases of_decide_eq_true hx
    exact exec_st P _ _ _ _ _ (rg r) (post b k).1 (post b k).2 (by rw [addr_post hr]; exact (post b k).1.regs.storeW _ _)
  | sthPost b k r =>
    cases of_decide_eq_true hx
    exact exec_st P _ _ _ _ _ (rg r) (post b k).1 (post b k).2 (by rw [addr_post hr]; exact (post b k).1.regs.storeH _ _)
  | ldx d b i =>
    cases of_decide_eq_true hx
    exact exec_ld P _ d _ _ (by rw [addr_idx hr, read_word hr]) h xr
  | ldx2 d b i =>
    cases of_decide_eq_true hx
    exact exec_ld P _ d _ _ (by rw [addr_idx hr, read_word hr]) h xr
  | ldhx d b i =>
    cases of_decide_eq_true hx
    exact exec_ld P _ d _ _ (by rw [addr_idx hr, read_half hr]) h xr
  | ldhsx d b i =>
    cases of_decide_eq_true hx
    exact exec_ld P _ d _ _ (by rw [addr_idx hr, read_halfS hr]) h xr
  | sthx b i r =>
    cases of_decide_eq_true hx
    exact exec_st P _ _ _ _ _ (rg r) h xr (by rw [addr_idx hr]; exact h.regs.storeH _ _)
  | stx2 b i r =>
    cases of_decide_eq_true hx
    exact exec_st P _ _ _ _ _ (rg r) h xr (by rw [addr_idx hr]; exact h.regs.storeW _ _)
  | _ => cases x <;> cases hx

/-! ## The kernel machine over a bundle without ops of its own -/

/-- The end of `Machine.step` over a bundle that holds nothing for it, or (`r`) an `rts`: `m` is the state
before the bundle, `t` the one with everything landed. -/
def close (r : Bool) (m t : MSt) : MSt :=
  Vspa.Machine.age { t with
    pc := match m.jump with | some (0, some x) => x | _ => m.pc + 1
    k := m.k + 1, loops := []
    jump := if r then some (1, none) else match m.jump with | some (n + 1, x) => some (n, x) | _ => none
    halted := match m.jump with | some (0, none) => true | _ => false
    vHist := m.vHist.push m.vPrec }

/-- `Machine.step` over such a bundle. -/
def idle (r : Bool) (m : MSt) : MSt :=
  close r m (Vspa.Machine.landScalar [] (Vspa.Machine.landNco (Vspa.Machine.landData m)))

theorem land_eq (L : List (Nat × Nat × Word)) (m : MSt) : ∃ a g, L.foldl (fun (t : MSt) (x : Nat × Nat × Word) =>
      let r : Reg := if x.2.1 ≥ 100 then ⟨false, x.2.1 - 100⟩ else ⟨true, x.2.1⟩
      if ([] : List Reg).contains r then t else t.setReg r x.2.2) m = { m with a := a, g := g } := by
  induction L generalizing m with
  | nil => exact ⟨m.a, m.g, rfl⟩
  | cons x L ih =>
    rw [List.foldl_cons]
    obtain ⟨a, g, h⟩ := ih (let r : Reg := if x.2.1 ≥ 100 then ⟨false, x.2.1 - 100⟩ else ⟨true, x.2.1⟩
      if ([] : List Reg).contains r then m else m.setReg r x.2.2)
    rw [h]
    dsimp only
    simp only [List.contains_nil, Bool.false_eq_true, if_false]
    generalize (if x.2.1 ≥ 100 then (⟨false, x.2.1 - 100⟩ : Reg) else ⟨true, x.2.1⟩) = r
    unfold Vspa.Machine.St.setReg
    split <;> exact ⟨_, _, rfl⟩

/-- `landScalar` without direct writes: registers, and the loads that stay in flight. -/
theorem landScalar_eq (m : MSt) : ∃ a g, Vspa.Machine.landScalar [] m =
    { m with a := a, g := g, sload := m.sload.filter fun l => !(l.1 == 0) } := by
  unfold Vspa.Machine.landScalar
  rw [List.partition_eq_filter_filter]
  obtain ⟨a, g, h⟩ := land_eq (m.sload.filter (·.1 == 0)) { m with sload := m.sload.filter fun l => !(l.1 == 0) }
  exact ⟨a, g, h⟩

theorem landed_eq (m : MSt) : ∃ d n, Vspa.Machine.landNco (Vspa.Machine.landData m) =
    { m with inflight := m.inflight.filter (fun l => !(l.due == 0)), dataReg := d, nco := n } := by
  unfold Vspa.Machine.landNco Vspa.Machine.landData
  rw [List.partition_eq_filter_filter]
  exact ⟨_, _, rfl⟩

/-- `Machine.step` on such a bundle. -/
theorem step_idle (p : Vspa.Machine.MProg) (m : MSt) (r : Bool)
    (hc : p.code[m.pc]? = some (if r then [.rts] else [])) (hl : m.loops = []) (hj : r = true → m.jump = none) :
    Vspa.Machine.step p m = .ok (idle r m) := by
  have hT : (Vspa.Machine.landScalar [] (Vspa.Machine.landNco (Vspa.Machine.landData m))).loops = m.loops ∧
      (Vspa.Machine.landScalar [] (Vspa.Machine.landNco (Vspa.Machine.landData m))).jump = m.jump := by
    obtain ⟨d, n, h0⟩ := landed_eq m
    rw [h0]
    obtain ⟨a, g, h1⟩ := landScalar_eq { m with inflight := m.inflight.filter (fun l => !(l.due == 0)), dataReg := d, nco := n }
    rw [h1]; exact ⟨rfl, rfl⟩
  have hd : ∀ s : MSt, Vspa.Machine.dataPath p m.pc (if r then [.rts] else []) s = .ok s := by
    intro s; cases r <;> rfl
  have hls : ∀ s : MSt, Vspa.Machine.landScalar (if r then [.rts] else []) s = Vspa.Machine.landScalar [] s := by
    intro s; cases r <;> rfl
  unfold idle close Vspa.Machine.step
  generalize Vspa.Machine.landNco (Vspa.Machine.landData m) = s0 at hT ⊢
  generalize he : Vspa.Machine.landScalar [] s0 = T at hT ⊢
  obtain ⟨h1, h2⟩ := hT
  rw [hl] at h1
  simp only [hc]
  cases r
  · simp only [Bool.false_eq_true, if_false] at hd hls ⊢
    simp only [List.find?_nil, List.any_nil, Bool.false_eq_true, if_false, hd, hls, he, bind, Except.bind, pure,
      Except.pure, h1, h2, Vspa.Machine.popLoops, Bool.not_false, Bool.and_false]
    rcases m.jump with _ | ⟨_ | k, _ | x⟩ <;> rfl
  · simp only [if_true] at hd hls ⊢
    have hj := hj rfl
    rw [hj] at h2 ⊢
    simp only [List.find?_cons, List.find?_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.false_eq_true,
      if_false, hd, hls, he, bind, Except.bind, pure, Except.pure, h1, h2, Vspa.Machine.popLoops, Bool.not_false,
      Bool.and_true, if_true, Option.isSome_none, Option.getD_none]

/-! ## The passing of a bundle -/

theorem land_regs {s : St} : ∀ (L : List (G × Word × Nat)) (f : G → Word) (m : MSt), Regs { s with g := f } m →
    Regs { s with g := L.foldl (fun g (r, v, _) => upd g r v) f } ((L.map pf).foldl (fun (t : MSt) (x : Nat × Nat × Word) =>
      let r : Reg := if x.2.1 ≥ 100 then ⟨false, x.2.1 - 100⟩ else ⟨true, x.2.1⟩
      if ([] : List Reg).contains r then t else t.setReg r x.2.2) m)
  | [], _, _, h => h
  | (d, v, w) :: L, f, m, h => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    refine land_regs L (upd f d v) _ ?_
    have e : (if (pf (d, v, w)).2.1 ≥ 100 then (⟨false, (pf (d, v, w)).2.1 - 100⟩ : Reg) else ⟨true, (pf (d, v, w)).2.1⟩)
        = gR d := by
      show (if 100 + d.val ≥ 100 then (⟨false, 100 + d.val - 100⟩ : Reg) else _) = _
      rw [if_pos (by omega), Nat.add_sub_cancel_left]; rfl
    dsimp only
    rw [e]
    simp only [List.contains_nil, Bool.false_eq_true, if_false]
    exact h.setG d v

/-- What is at rest between the kernels, but for a return on its way (`jump`). -/
structure Core (m : MSt) : Prop where
  a_size : m.a.size = 20
  g_size : m.g.size = 12
  snaps_size : m.snaps.size = 3
  loops : m.loops = []
  fault : m.fault = none
  vra_size : m.vra.size = 256
  vraU_size : m.vraU.size = 512
  ready : AuReady m
  modes : modesOk m = true

theorem Core.frame {m0 m : MSt} (h : Core m0) (f : Frame m0 m) (ha : m.a.size = 20) (hg : m.g.size = 12) : Core m where
  a_size := ha
  g_size := hg
  snaps_size := by rw [f.snaps]; exact h.snaps_size
  loops := by rw [f.loops]; exact h.loops
  fault := by rw [f.fault]; exact h.fault
  vra_size := by rw [f.vra]; exact h.vra_size
  vraU_size := by rw [f.vraU]; exact h.vraU_size
  ready := ⟨by rw [f.ops]; exact h.ready.ops, by rw [f.mode]; exact h.ready.mode_size,
    by rw [f.mode]; exact h.ready.sign1, by rw [f.mode]; exact h.ready.sign2, by rw [f.sprec]; exact h.ready.sprec_size⟩
  modes := by unfold modesOk Vspa.Machine.St.cregD; rw [f.creg]; exact h.modes

/-- The state outside every hardware loop. -/
def nl (m : MSt) : MSt := { m with loops := [] }

theorem nl_eq {m : MSt} (h : m.loops = []) : nl m = m := by unfold nl; rw [← h]

theorem Core.nl {m : MSt} (h : Core m) : Core (nl m) := by rw [nl_eq h.loops]; exact h

/-- **A bundle passes on both machines.** -/
theorem idle_match' {s : St} {F : FSt} (h : Match s F) (hc : Core (nl F.m)) (r : Bool) (o : List Nat) (gp : Array Word) :
    Match (age s) { Vspa.Machine.Full.ageFlags F with m := idle r F.m, gPrev := gp, odd := o } ∧ Core (idle r F.m) := by
  obtain ⟨d, n, h0⟩ := landed_eq F.m
  have hsn : F.m.snaps.size = 3 := hc.snaps_size
  have hop : F.m.ops = [] ∨ ∃ o r, F.m.ops = o :: r ∧ _ := hc.ready.ops
  have hs : F.m.sload.filter (fun l => l.1 == 0) = (s.pending.filter (fun (_, _, w) => w ≤ 1)).map pf := by
    rw [h.pend.eq, List.filter_map]
    congr 1
    refine List.filter_congr fun x hx => ?_
    have := h.pend.pos x hx
    show ((x.2.2 - 1 == 0) : Bool) = decide (x.2.2 ≤ 1)
    by_cases e : x.2.2 ≤ 1
    · rw [decide_eq_true e, show x.2.2 - 1 = 0 by omega]; rfl
    · rw [decide_eq_false e]; exact beq_false_of_ne (by omega)
  have hs' : (F.m.sload.filter (fun l => !(l.1 == 0))).map (fun (d, dn, v) => (d - 1, dn, v)) =
      ((s.pending.filter (fun (_, _, w) => 1 < w)).map (fun (r, v, w) => (r, v, w - 1))).map pf := by
    rw [h.pend.eq, List.filter_map, List.map_map, List.map_map]
    rw [List.filter_congr (q := fun (x : G × Word × Nat) => decide (1 < x.2.2)) fun x hx => ?_]
    · rfl
    · have := h.pend.pos x hx
      show (!(x.2.2 - 1 == 0) : Bool) = decide (1 < x.2.2)
      by_cases e : 1 < x.2.2
      · rw [decide_eq_true e, beq_false_of_ne (show x.2.2 - 1 ≠ 0 by omega)]; rfl
      · rw [decide_eq_false e, show x.2.2 - 1 = 0 by omega]; rfl
  have land := land_regs (s := s) (s.pending.filter (fun (_, _, w) => w ≤ 1)) s.g
    { F.m with inflight := F.m.inflight.filter (fun l => !(l.due == 0)), dataReg := d, nco := n,
               sload := F.m.sload.filter fun l => !(l.1 == 0) }
    ⟨h.regs.a_size, h.regs.g_size, h.regs.a, h.regs.g, h.regs.mem⟩
  rw [← hs] at land
  obtain ⟨a, g, hl⟩ := land_eq (F.m.sload.filter (·.1 == 0))
    { F.m with inflight := F.m.inflight.filter (fun l => !(l.due == 0)), dataReg := d, nco := n,
               sload := F.m.sload.filter fun l => !(l.1 == 0) }
  rw [hl] at land
  have e : Vspa.Machine.landScalar [] (Vspa.Machine.landNco (Vspa.Machine.landData F.m)) =
      { F.m with inflight := F.m.inflight.filter (fun l => !(l.due == 0)), dataReg := d, nco := n,
                 sload := F.m.sload.filter (fun l => !(l.1 == 0)), a := a, g := g } := by
    rw [h0]; unfold Vspa.Machine.landScalar; rw [List.partition_eq_filter_filter]; exact hl
  have ei := congrArg (close r F.m) e
  change idle r F.m = _ at ei
  constructor
  · refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · show Regs _ (idle r F.m)
      rw [ei]
      exact ⟨land.a_size, land.g_size, land.a, land.g, land.mem⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have := (List.mem_filter.mp hy).2
      have : 1 < y.2.2 := of_decide_eq_true this
      show 1 ≤ y.2.2 - 1; omega
    · show (idle r F.m).sload = _
      rw [ei]; exact hs'
    · intro l hl
      have hl : l ∈ (idle r F.m).inflight := hl
      rw [ei] at hl
      obtain ⟨l0, h1, rfl⟩ := List.mem_map.mp hl
      obtain ⟨h1, h2⟩ := List.mem_filter.mp h1
      have h2 : l0.due ≠ 0 := by simpa using h2
      obtain ⟨p, hp, h3⟩ := h.flying l0 h1
      refine ⟨(p.1, p.2.1, p.2.2 - 1), List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, rfl⟩, ?_⟩
      · exact decide_eq_true (show 1 < p.2.2 by omega)
      · show l0.due - 1 + 1 ≤ p.2.2 - 1; omega
    · show (Vspa.Machine.Full.ageFlags F).sp = s.sp
      unfold Vspa.Machine.Full.ageFlags; rw [← h.sp]; split
      · split <;> rfl
      · rfl
    · show (Vspa.Machine.Full.ageFlags F).flags = (age s).flags
      unfold Vspa.Machine.Full.ageFlags age; rw [← h.flags, ← h.flagsP]
      rcases F.flagsP with _ | ⟨x, y, w⟩
      · rfl
      · dsimp only; split <;> rfl
    · show (Vspa.Machine.Full.ageFlags F).flagsP = (age s).flagsP
      unfold Vspa.Machine.Full.ageFlags age; rw [← h.flagsP]
      rcases hf : F.flagsP with _ | ⟨x, y, w⟩
      · exact hf
      · dsimp only; split <;> rfl
  · rw [ei]
    exact ⟨land.a_size, land.g_size, by show (F.m.snaps.map _).size = 3; simp [hsn], rfl, hc.fault,
      hc.vra_size, hc.vraU_size, ⟨by
        rcases hop with h | ⟨o, r, h, h'⟩
        · left; show List.map _ F.m.ops = []; rw [h]; rfl
        · right; exact ⟨{ o with age := o.age + 1 }, _, by show List.map _ F.m.ops = _; rw [h, List.map_cons], h'⟩,
        hc.ready.mode_size, hc.ready.sign1, hc.ready.sign2, hc.ready.sprec_size⟩, hc.modes⟩

theorem idle_match {s : St} {F : FSt} (h : Match s F) (hc : Core F.m) (r : Bool) (o : List Nat) (gp : Array Word) :
    Match (age s) { Vspa.Machine.Full.ageFlags F with m := idle r F.m, gPrev := gp, odd := o } ∧ Core (idle r F.m) :=
  idle_match' h hc.nl r o gp

/-! ## One bundle -/

/-- The decoded ops of a bundle, one by one. -/
def matchL : List Op → List SOp → Bool
  | [], [] => true
  | op :: b, x :: xs => okX op x && matchL b xs
  | _, _ => false

/-- The register an op writes later than the next bundle, and when. -/
def lateOf : Op → List (G × Nat)
  | .alu o d _ _ | .alui o d _ _ | .aluT o d _ => if o.latency = 0 then [] else [(d, o.latency)]
  | .ld d _ _ | .ldh d _ _ | .ldhs d _ _ | .ldSp d _ | .ldhSp d _ | .ldhsSp d _ | .ldPost d _ _ | .ldhPost d _ _ | .ldhsPost d _ _
  | .ldx d _ _ | .ldx2 d _ _ | .ldhx d _ _ | .ldhsx d _ _ => [(d, 3)]
  | _ => []

/-- No `mpy` of the bundle lands with an earlier `div`, if the writes in flight are among `pd`. -/
def clashFree : List (G × Nat) → List Op → Bool
  | _, [] => true
  | pd, op :: b => (match op with
    | .alu .mpy d _ _ | .alui .mpy d _ _ | .aluT .mpy d _ => !(pd.contains (d, 3))
    | _ => true) && clashFree (pd ++ lateOf op) b

/-- The writes in flight are among `pd`. -/
def Among (p : List (G × Word × Nat)) (pd : List (G × Nat)) : Prop := ∀ x ∈ p, (x.1, x.2.2) ∈ pd

theorem exec_among (s u : St) (op : Op) {pd : List (G × Nat)} (h : Among u.pending pd) :
    Among (exec s u op).pending (pd ++ lateOf op) := by
  have base : Among u.pending (pd ++ lateOf op) := fun x hx => List.mem_append_left _ (h x hx)
  have wr : ∀ (d : G) (v : Word) (n : Nat) (l : List (G × Nat)), (n ≠ 0 → (d, n) ∈ l) →
      Among (u.write d v n).pending (pd ++ l) := by
    intro d v n l hl x hx
    unfold St.write at hx
    split at hx
    · exact List.mem_append_left _ (h x hx)
    · next hn =>
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (h x hx)
      · cases List.mem_singleton.mp hx; exact List.mem_append_right _ (hl hn)
  have alu : ∀ (o : Alu) (d : G) (v : Word), Among (u.write d v o.latency).pending
      (pd ++ if o.latency = 0 then [] else [(d, o.latency)]) :=
    fun o d v => wr d v _ _ fun hn => by rw [if_neg hn]; exact List.mem_singleton.mpr rfl
  cases op with
  | alu o d => exact alu o d _
  | alui o d => exact alu o d _
  | aluT o d => exact alu o d _
  | mvc c d r => simp only [exec]; split <;> first | exact wr _ _ 0 _ (fun h => absurd rfl h) | exact base
  | mvci c d r => simp only [exec]; split <;> first | exact wr _ _ 0 _ (fun h => absurd rfl h) | exact base
  | aluc c o d x y => simp only [exec]; split <;> first | exact wr _ _ 0 _ (fun h => absurd rfl h) | exact base
  | aluci c o d x v => simp only [exec]; split <;> first | exact wr _ _ 0 _ (fun h => absurd rfl h) | exact base
  | jmpc c d => simp only [exec]; split <;> exact base
  | jsr d => simp only [exec]; split <;> exact base
  | rts => simp only [exec]; split <;> exact base
  | setLoop r => simp only [exec]; split <;> exact base
  | loopEnd t => simp only [exec]; repeat' split
                 all_goals exact base
  | _ => first
    | exact base
    | exact wr _ _ 0 _ (fun h => absurd rfl h)
    | exact wr _ _ 3 _ (fun _ => List.mem_singleton.mpr rfl)

theorem clash_no {u : St} {op : Op} {b : List Op} {pd : List (G × Nat)} (h : Among u.pending pd)
    (hc : clashFree pd (op :: b) = true) : noClash u op := by
  have key : ∀ d : G, (!(pd.contains (d, 3))) = true → ∀ p ∈ u.pending, ¬ (p.1 = d ∧ p.2.2 = 3) := by
    rintro d hd p hp ⟨h1, h2⟩
    have := h p hp
    rw [h1, h2] at this
    simp [this] at hd
  unfold clashFree at hc
  rw [Bool.and_eq_true] at hc
  unfold noClash
  split <;> first | exact key _ hc.1 | trivial

/-- **The ops of a bundle.** -/
theorem execs_ok (P : Vspa.Machine.Full.Prog) {s : St} {F : FSt} (hr : Regs s F.m) (hsp : F.sp = s.sp)
    (hfl : F.flags = s.flags) : ∀ (b : List Op) (xs : List SOp) (pd : List (G × Nat)) (u : St) (t : FSt),
    matchL b xs = true → Match u t → Among u.pending pd → clashFree pd b = true →
    ∃ t', xs.foldlM (Vspa.Machine.Full.exec P F) t = .ok t' ∧ Match (b.foldl (exec s) u) t' ∧ XFrame t t' ∧
      Among (b.foldl (exec s) u).pending (pd ++ b.flatMap lateOf)
  | [], [], pd, u, t, _, h, hp, _ => ⟨t, rfl, h, XFrame.refl t, by simpa using hp⟩
  | [], _ :: _, _, _, _, hm, _, _, _ => by cases hm
  | _ :: _, [], _, _, _, hm, _, _, _ => by cases hm
  | op :: b, x :: xs, pd, u, t, hm, h, hp, hc => by
    simp only [matchL, Bool.and_eq_true] at hm
    obtain ⟨t1, h1, h2, h3⟩ := exec_ok P hm.1 hr hsp hfl h (clash_no hp hc)
    have hc' := hc
    unfold clashFree at hc'
    rw [Bool.and_eq_true] at hc'
    obtain ⟨t2, k1, k2, k3, k4⟩ := execs_ok P hr hsp hfl b xs (pd ++ lateOf op) (exec s u op) t1 hm.2 h2
      (exec_among s u op hp) hc'.2
    refine ⟨t2, ?_, k2, h3.trans k3, by rw [List.flatMap_cons, ← List.append_assoc]; exact k4⟩
    rw [List.foldlM_cons, h1]; exact k1

theorem okX_noJump {op : Op} {x : SOp} (h : okX op x = true) : x.isJump = false := by
  cases op <;> first
    | (cases of_decide_eq_true h; rfl)
    | (cases x <;> first | rfl | (simp only [okX, Bool.false_eq_true] at h) | cases h)

theorem matchL_noJump : ∀ {b : List Op} {xs : List SOp}, matchL b xs = true → xs.filter SOp.isJump = []
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | op :: b, x :: xs, h => by
    simp only [matchL, Bool.and_eq_true] at h
    rw [List.filter_cons, okX_noJump h.1]; exact matchL_noJump h.2

/-- What a bundle's ops start from: the bundle has passed. -/
def after (r : Bool) (F : FSt) : FSt :=
  { Vspa.Machine.Full.ageFlags F with
    m := idle r F.m, gPrev := F.m.g, odd := (F.odd.map (· + 1)).filter (· < 3) }

theorem ageFlags_ctl (F : FSt) : (Vspa.Machine.Full.ageFlags F).seg = F.seg ∧ (Vspa.Machine.Full.ageFlags F).rs = F.rs ∧
    (Vspa.Machine.Full.ageFlags F).below = F.below ∧ (Vspa.Machine.Full.ageFlags F).jump = F.jump ∧
    (Vspa.Machine.Full.ageFlags F).out = F.out ∧ (Vspa.Machine.Full.ageFlags F).halted = F.halted := by
  unfold Vspa.Machine.Full.ageFlags
  split
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Full.step` on a bundle of scalar code. -/
theorem step_eq (P : Vspa.Machine.Full.Prog) (F : FSt) (sg : Vspa.Machine.Full.Seg) (xs : List SOp) (r : Bool)
    (hs : P.segs[F.seg]? = some sg) (hc : sg.p.code[F.m.pc]? = some (if r then [.rts] else []))
    (hx : sg.ext[F.m.pc]?.getD [] = xs) (hl : F.m.loops = []) (hmo : modesOk F.m = true) (hj : r = true → F.m.jump = none)
    (hn : Vspa.Machine.Full.jumpClash F (if r then [.rts] else []) xs = false) :
    Vspa.Machine.Full.step P F = xs.foldlM (Vspa.Machine.Full.exec P F) (after r F) >>= Vspa.Machine.Full.control F := by
  have h1 : Vspa.Machine.Full.h2lClash F (if r then [.rts] else []) = false := by
    unfold Vspa.Machine.Full.h2lClash; cases r <;> simp
  have h2 : Vspa.Machine.Full.halfAu (if r then [.rts] else []) xs = false := by
    unfold Vspa.Machine.Full.halfAu
    cases r
    · simp
    · show (_ && false || _ && false) = false
      rw [Bool.and_false, Bool.and_false]; rfl
  have h3 : Vspa.Machine.Full.modeClash F (if r then [.rts] else []) xs = false := by
    unfold Vspa.Machine.Full.modeClash; rw [hmo]; rfl
  unfold Vspa.Machine.Full.step
  simp only [hs, hc, hx, Option.getD_some, hn, h1, h2, h3, Bool.false_eq_true, if_false, step_idle sg.p F.m r hc hl hj]
  rfl

/-- **A bundle without a jump.** The states match before it and after it. -/
theorem step_straight (P : Vspa.Machine.Full.Prog) {s : St} {F : FSt} (sg : Vspa.Machine.Full.Seg) (b : List Op)
    (xs : List SOp) (pd : List (G × Nat)) (hs : P.segs[F.seg]? = some sg) (hc : sg.p.code[F.m.pc]? = some [])
    (hx : sg.ext[F.m.pc]?.getD [] = xs) (hm : matchL b xs = true) (h : Match s F) (hco : Core F.m)
    (hp : Among (age s).pending pd) (hcl : clashFree pd b = true) :
    ∃ t, Vspa.Machine.Full.step P F = Vspa.Machine.Full.control F t ∧ Match (b.foldl (exec s) (age s)) t ∧ Core t.m ∧
      XFrame (after false F) t ∧ Among (b.foldl (exec s) (age s)).pending (pd ++ b.flatMap lateOf) := by
  have hn : Vspa.Machine.Full.jumpClash F [] xs = false := by
    unfold Vspa.Machine.Full.jumpClash; rw [matchL_noJump hm]; simp
  rw [step_eq P F sg xs false hs hc hx hco.loops hco.modes (fun h => nomatch h) hn]
  obtain ⟨h1, h2⟩ := idle_match h hco false ((F.odd.map (· + 1)).filter (· < 3)) F.m.g
  obtain ⟨t, k1, k2, k3, k4⟩ := execs_ok P h.regs h.sp h.flags b xs pd (age s) (after false F) hm h1 hp hcl
  refine ⟨t, by rw [k1]; rfl, k2, ?_, k3, k4⟩
  exact h2.frame k3.m k2.regs.a_size k2.regs.g_size

end Vspa.Backend.FullStep
