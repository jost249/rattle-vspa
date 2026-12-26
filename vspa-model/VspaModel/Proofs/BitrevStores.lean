/-
`pf_bitrev_sx` stores in its output only, at every bundle (docs/PROOFS.md, "Inside a kernel").

Two nested loops of 32 rounds with one `st.w.br`. Before store `k` the pointer is `Y + 2 + 2 k`, and the address that the store takes is the one latched before,
`brAddr 5 (Y + 2 k)`: word `rev10 k` of the output.
-/
import VspaModel.Proofs.KernelStores
import VspaModel.Machine.AddrBits

namespace Vspa.Proofs
open Vspa.Machine Vspa.Machine.Walk Vspa.Proofs.Programs

/-- The slim state after `k` stores, but for `pc`. `Z` is the source pointer. -/
structure Br (Y Z : Word) (c : St) (k : Nat) (cn : Option Nat) (L : List Frame) : Prop where
  sa : c.a.size = 20
  sg : c.g.size = 12
  halted : c.halted = false
  jump : c.jump = none
  loops : c.loops = L
  cnt : ∀ n, cn = some n → c.loopCnt = some n
  a0 : c.reg (rA 0) = Y + BitVec.ofNat 32 (2 + 2 * k)
  a1 : c.reg (rA 1) = Z
  a2 : c.reg (rA 2) = 2#32
  br : c.br[0]? = some (5, brAddr 5 (Y.toNat + 2 * k))

theorem Br.cast {Y Z Z' : Word} {c : St} {k : Nat} {cn : Option Nat} {L : List Frame} (h : Br Y Z c k cn L) (e : Z = Z') : Br Y Z' c k cn L := e ▸ h

theorem Br.weaken {Y Z : Word} {c : St} {k : Nat} {cn : Option Nat} {L : List Frame} (h : Br Y Z c k cn L) : Br Y Z c k none L :=
  ⟨h.sa, h.sg, h.halted, h.jump, h.loops, fun _ e => (nomatch e), h.a0, h.a1, h.a2, h.br⟩

theorem Br.count {Y Z : Word} {c : St} {k : Nat} {cn : Option Nat} {L : List Frame} (h : Br Y Z c k cn L) (n : Nat) : Br Y Z { c with loopCnt := some n } k (some n) L :=
  ⟨h.sa, h.sg, h.halted, h.jump, h.loops, fun _ e => by cases e; rfl, h.a0, h.a1, h.a2, h.br⟩

/-- `n` lines behind the source pointer. -/
def srcAt (X : Word) (n : Nat) : Word := X + BitVec.ofNat 32 (64 * n)

theorem srcAt_step (c : St) (X : Word) (n : Nat) (h : c.reg (rA 1) = srcAt X n) : postMod c (c.reg (rA 1)) (.lines 1) = srcAt X (n + 1) := by
  rw [h]
  show X + BitVec.ofNat 32 (64 * n) + BitVec.ofInt 32 64 = X + BitVec.ofNat 32 (64 * (n + 1))
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [show BitVec.ofInt 32 64 = 64#32 from rfl, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

/-- The source pointer steps. -/
theorem Br.src {Y Z : Word} {c : St} {k : Nat} {cn : Option Nat} {L : List Frame} (h : Br Y Z c k cn L) (v : Word) : Br Y v (c.setReg (rA 1) v) k cn L := by
  have k0 := setReg_like (c := c) (c' := c) ⟨h.sa, h.sg, rfl, rfl⟩ (rA 1) v
  refine ⟨k0.sa, k0.sg, h.halted, h.jump, h.loops, h.cnt, ?_, ?_, ?_, h.br⟩
  · rw [setReg_reg c h.sa h.sg (rA 1) (rA 0) v rfl, if_neg (by decide)]; exact h.a0
  · rw [setReg_reg c h.sa h.sg (rA 1) (rA 1) v rfl, if_pos rfl]
  · rw [setReg_reg c h.sa h.sg (rA 1) (rA 2) v rfl, if_neg (by decide)]; exact h.a2

/-- One store. -/
theorem Br.store {Y Z : Word} {c : St} {k : Nat} {cn : Option Nat} {L : List Frame} (h : Br Y Z c k cn L) (hk : k < 1024) (hY : Y.toNat + 2112 < 2 ^ 32) :
    Br Y Z (slimMem c c (.stW (rA 0) (.reg (rA 2) false) true)) (k + 1) cn L := by
  have e : slimMem c c (.stW (rA 0) (.reg (rA 2) false) true) =
      ({ c with br := c.br.insert 0 (5, brAddr 5 (c.reg (rA 0)).toNat) } : St).setReg (rA 0) (c.reg (rA 0) + c.reg (rA 2)) := by
    show (if true = true then (match c.br[0]? with | some (cd, _) => { c with br := c.br.insert 0 (cd, brAddr cd (c.reg (rA 0)).toNat) } | none => c) else c).setReg (rA 0) _ = _
    rw [if_pos rfl, h.br]
    rfl
  rw [e]
  have k0 := setReg_like (c := c) (c' := { c with br := c.br.insert 0 (5, brAddr 5 (c.reg (rA 0)).toNat) }) ⟨h.sa, h.sg, rfl, rfl⟩ (rA 0) (c.reg (rA 0) + c.reg (rA 2))
  have hr : ∀ r, (({ c with br := c.br.insert 0 (5, brAddr 5 (c.reg (rA 0)).toNat) } : St).setReg (rA 0) (c.reg (rA 0) + c.reg (rA 2))).reg r =
      if r = rA 0 then c.reg (rA 0) + c.reg (rA 2) else c.reg r := fun r =>
    setReg_reg { c with br := c.br.insert 0 (5, brAddr 5 (c.reg (rA 0)).toNat) } h.sa h.sg (rA 0) r _ rfl
  refine ⟨k0.sa, k0.sg, h.halted, h.jump, h.loops, h.cnt, ?_, ?_, ?_, ?_⟩
  · rw [hr, if_pos rfl, h.a0, h.a2, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · rw [hr, if_neg (by decide)]; exact h.a1
  · rw [hr, if_neg (by decide)]; exact h.a2
  · show (c.br.insert 0 (5, brAddr 5 (c.reg (rA 0)).toNat))[0]? = _
    rw [Std.HashMap.getElem?_insert_self, h.a0, BitVec.toNat_add, BitVec.toNat_ofNat]
    congr 3
    omega

def bp : MProg := bareProg bitrevCode bitrevLoopEnd

/-- The control part of a bundle without `rts`. -/
theorem Br.next {Y Z : Word} {u : St} {k pc : Nat} {cn : Option Nat} {L L' : List Frame} {o : Option Nat} (h : Br Y Z u k cn L) (ins : List Instr) (hr : isRts ins = false)
    (hl : popLoops pc (loops0 bp pc ins u) = (L', o)) : Br Y Z (slimNext bp pc ins u) k cn L' ∧ (slimNext bp pc ins u).pc = o.getD (pc + 1) := by
  refine ⟨⟨h.sa, h.sg, ?_, ?_, ?_, h.cnt, h.a0, h.a1, h.a2, h.br⟩, ?_⟩
  · show (match u.jump with | some (0, none) => true | _ => false) = false
    rw [h.jump]
  · show (if (!isFnop ins) && isRts ins then some (1, none) else match u.jump with | some (n + 1, x) => some (n, x) | _ => none) = _
    rw [hr, h.jump, Bool.and_false]; rfl
  · show (popLoops pc (loops0 bp pc ins u)).1 = _
    rw [hl]
  · show (match u.jump with | some (0, some x) => x | _ => (popLoops pc (loops0 bp pc ins u)).2.getD (pc + 1)) = _
    rw [h.jump, hl]

/-- A bundle outside the loops' ends. -/
theorem pop_other (pc : Nat) (f : Frame) (L : List Frame) (h : f.stop ≠ pc) : popLoops pc (f :: L) = (f :: L, none) := by
  unfold popLoops; rw [if_neg (by rw [beq_iff_eq]; exact h)]
theorem pop_back (pc : Nat) (f : Frame) (L : List Frame) (h : f.stop = pc) (hl : 1 < f.left) : popLoops pc (f :: L) = ({ f with left := f.left - 1 } :: L, some f.start) := by
  unfold popLoops; rw [if_pos (beq_iff_eq.mpr h), if_pos hl]
theorem pop_out (pc : Nat) (f : Frame) (L : List Frame) (h : f.stop = pc) (hl : ¬ 1 < f.left) : popLoops pc (f :: L) = popLoops pc L := by
  conv => lhs; unfold popLoops
  rw [if_pos (beq_iff_eq.mpr h), if_neg hl]

/-- The outer loop with `i` rounds done. -/
def outer (i : Nat) : Frame := ⟨7, 11, 32 - i⟩

/-- Where the routine is, before its last bundles. -/
inductive At (Y X : Word) (c : St) : Prop
  | b0 (pc : c.pc = 0) (sa : c.a.size = 20) (sg : c.g.size = 12) (halted : c.halted = false) (jump : c.jump = none) (loops : c.loops = []) (a0 : c.reg (rA 0) = Y) (a1 : c.reg (rA 1) = srcAt X 0)
  | b1 (pc : c.pc = 1) (sa : c.a.size = 20) (sg : c.g.size = 12) (halted : c.halted = false) (jump : c.jump = none) (loops : c.loops = []) (a0 : c.reg (rA 0) = Y) (a1 : c.reg (rA 1) = srcAt X 0)
      (br : c.br[0]? = some (5, brAddr 5 Y.toNat))
  | b2 (pc : c.pc = 2) (sa : c.a.size = 20) (sg : c.g.size = 12) (halted : c.halted = false) (jump : c.jump = none) (loops : c.loops = []) (a0 : c.reg (rA 0) = Y) (a1 : c.reg (rA 1) = srcAt X 0)
      (br : c.br[0]? = some (5, brAddr 5 Y.toNat)) (a2 : c.reg (rA 2) = 2#32)
  | b3 (pc : c.pc = 3) (h : Br Y (srcAt X 0) c 0 none [])
  | b4 (pc : c.pc = 4) (h : Br Y (srcAt X 1) c 0 none [])
  | b5 (pc : c.pc = 5) (h : Br Y (srcAt X 1) c 0 none [])
  | b6 (pc : c.pc = 6) (h : Br Y (srcAt X 1) c 0 (some 32) [])
  | b7 (pc : c.pc = 7) (h : Br Y (srcAt X 1) c 0 (some 32) [])
  | r7 (i : Nat) (hi : i < 32) (pc : c.pc = 7) (h : Br Y (srcAt X (i + 1)) c (32 * i) none [outer i])
  | r8 (i : Nat) (hi : i < 32) (pc : c.pc = 8) (h : Br Y (srcAt X (i + 1)) c (32 * i) none [outer i])
  | r9 (i : Nat) (hi : i < 32) (pc : c.pc = 9) (h : Br Y (srcAt X (i + 1)) c (32 * i) (some 32) [outer i])
  | s0 (i : Nat) (hi : i < 32) (pc : c.pc = 10) (h : Br Y (srcAt X (i + 2)) c (32 * i) (some 32) [outer i])
  | s (i j : Nat) (hi : i < 32) (hj : j < 32) (pc : c.pc = 10) (h : Br Y (srcAt X (i + 2)) c (32 * i + j) none [⟨10, 10, 32 - j⟩, outer i])
  | r11 (i : Nat) (hi : i < 32) (pc : c.pc = 11) (h : Br Y (srcAt X (i + 2)) c (32 * i + 32) none [outer i])

theorem at_step {Y X : Word} (hY : Y.toNat + 2112 < 2 ^ 32) {c : St} (h : At Y X c) : At Y X (slimStep bp c) ∨ ((slimStep bp c).pc = 12 ∧ (slimStep bp c).loops = [] ∧ (slimStep bp c).jump = none) := by
  have go : ∀ (n : Nat) (ins : List Instr), c.pc = n → bitrevCode[n]?.getD [] = ins → isFnop ins = false → slimStep bp c = slimNext bp n ins (slimPath ins c) := by
    intro n ins h1 h2 h3
    unfold slimStep
    rw [h1, show bp.code[n]?.getD [] = ins from h2]
    show slimNext bp n ins (if isFnop ins then c else _) = _
    rw [h3]; rfl
  have nop : ∀ (n : Nat) (ins : List Instr) (u : St), isBegin ins = false → loops0 bp n ins u = u.loops := fun n ins u hb => by
    unfold loops0; rw [hb, Bool.false_and]; rfl
  have none0 : ∀ n, popLoops n [] = ([], none) := fun _ => rfl
  cases h with
  | b0 pc sa sg halted jump loops a0 a1 =>
    rw [go 0 _ pc rfl rfl]
    refine .inl (.b1 ?_ sa sg ?_ ?_ ?_ a0 a1 ?_)
    · show (match c.jump with | some (0, some x) => x | _ => (popLoops 0 c.loops).2.getD 1) = 1
      rw [jump, loops]; rfl
    · show (match c.jump with | some (0, none) => true | _ => false) = false
      rw [jump]
    · show (match c.jump with | some (n + 1, x) => some (n, x) | _ => none) = _
      rw [jump]
    · show (popLoops 0 c.loops).1 = []
      rw [loops]; rfl
    · show (c.br.insert 0 (5, brAddr 5 (c.reg (rA 0)).toNat))[0]? = _
      rw [Std.HashMap.getElem?_insert_self, a0]
  | b1 pc sa sg halted jump loops a0 a1 br =>
    have k0 := setReg_like (c := c) (c' := c) ⟨sa, sg, rfl, rfl⟩ (rA 2) 2#32
    rw [go 1 _ pc rfl rfl]
    refine .inl (.b2 ?_ k0.sa k0.sg ?_ ?_ ?_ ?_ ?_ br ?_)
    · show (match c.jump with | some (0, some x) => x | _ => (popLoops 1 c.loops).2.getD 2) = 2
      rw [jump, loops]; rfl
    · show (match c.jump with | some (0, none) => true | _ => false) = false
      rw [jump]
    · show (match c.jump with | some (n + 1, x) => some (n, x) | _ => none) = _
      rw [jump]
    · show (popLoops 1 c.loops).1 = []
      rw [loops]; rfl
    · exact (setReg_reg c sa sg (rA 2) (rA 0) 2#32 rfl).trans a0
    · exact (setReg_reg c sa sg (rA 2) (rA 1) 2#32 rfl).trans a1
    · exact setReg_reg c sa sg (rA 2) (rA 2) 2#32 rfl
  | b2 pc sa sg halted jump loops a0 a1 br a2 =>
    have k0 := setReg_like (c := c) (c' := c) ⟨sa, sg, rfl, rfl⟩ (rA 0) (c.reg (rA 0) + 2#32)
    have hu : Br Y (srcAt X 0) (c.setReg (rA 0) (c.reg (rA 0) + 2#32)) 0 none [] :=
      ⟨k0.sa, k0.sg, halted, jump, loops, fun _ e => (nomatch e), (setReg_reg c sa sg (rA 0) (rA 0) _ rfl).trans (by rw [if_pos rfl, a0]),
        (setReg_reg c sa sg (rA 0) (rA 1) _ rfl).trans a1, (setReg_reg c sa sg (rA 0) (rA 2) _ rfl).trans a2, br⟩
    rw [go 2 _ pc rfl rfl]
    obtain ⟨x, y⟩ := hu.next (pc := 2) (bitrevCode[2]?.getD []) rfl (by rw [nop _ _ _ rfl, hu.loops])
    exact .inl (.b3 y x)
  | b3 pc h =>
    rw [go 3 _ pc rfl rfl]
    obtain ⟨x, y⟩ := (h.src (postMod c (c.reg (rA 1)) (.lines 1))).next (pc := 3) (bitrevCode[3]?.getD []) rfl (by rw [nop _ _ _ rfl, (h.src _).loops])
    exact .inl (.b4 y (x.cast (srcAt_step c X 0 h.a1)))
  | b4 pc h =>
    rw [go 4 _ pc rfl rfl]
    obtain ⟨x, y⟩ := h.next (pc := 4) (bitrevCode[4]?.getD []) rfl (by rw [nop _ _ _ rfl, h.loops])
    exact .inl (.b5 y x)
  | b5 pc h =>
    rw [go 5 _ pc rfl rfl]
    obtain ⟨x, y⟩ := (h.count 32).next (pc := 5) (bitrevCode[5]?.getD []) rfl (by rw [nop _ _ _ rfl, (h.count 32).loops])
    exact .inl (.b6 y x)
  | b6 pc h =>
    rw [go 6 _ pc rfl rfl]
    obtain ⟨x, y⟩ := h.next (pc := 6) (bitrevCode[6]?.getD []) rfl (by rw [nop _ _ _ rfl, h.loops])
    exact .inl (.b7 y x)
  | b7 pc h =>
    rw [go 7 _ pc rfl rfl]
    obtain ⟨x, y⟩ := h.next (pc := 7) (L' := [outer 0]) (o := none) (bitrevCode[7]?.getD []) rfl (by unfold loops0; rw [h.loops, h.cnt 32 rfl]; rfl)
    exact .inl (.r8 0 (by omega) y x.weaken)
  | r7 i hi pc h =>
    rw [go 7 _ pc rfl rfl]
    obtain ⟨x, y⟩ := h.next (pc := 7) (L' := [outer i]) (o := none) (bitrevCode[7]?.getD []) rfl (by
      unfold loops0; rw [h.loops]; exact pop_other 7 (outer i) [] (show 11 ≠ 7 by decide))
    exact .inl (.r8 i hi y x)
  | r8 i hi pc h =>
    rw [go 8 _ pc rfl rfl]
    obtain ⟨x, y⟩ := (h.count 32).next (pc := 8) (L' := [outer i]) (o := none) (bitrevCode[8]?.getD []) rfl (by
      rw [nop _ _ _ rfl, (h.count 32).loops]; exact pop_other 8 (outer i) [] (show 11 ≠ 8 by decide))
    exact .inl (.r9 i hi y x)
  | r9 i hi pc h =>
    rw [go 9 _ pc rfl rfl]
    obtain ⟨x, y⟩ := (h.src (postMod c (c.reg (rA 1)) (.lines 1))).next (pc := 9) (L' := [outer i]) (o := none) (bitrevCode[9]?.getD []) rfl (by
      rw [nop _ _ _ rfl, (h.src _).loops]; exact pop_other 9 (outer i) [] (show 11 ≠ 9 by decide))
    exact .inl (.s0 i hi y (x.cast (srcAt_step c X (i + 1) h.a1)))
  | s0 i hi pc h =>
    rw [go 10 _ pc rfl rfl]
    have hs := h.store (by omega) hY
    obtain ⟨x, y⟩ := hs.next (pc := 10) (L' := [⟨10, 10, 31⟩, outer i]) (o := some 10) (bitrevCode[10]?.getD []) rfl (by
      unfold loops0; rw [hs.loops, hs.cnt 32 rfl]; exact pop_back 10 ⟨10, 10, 32⟩ [outer i] rfl (by decide))
    exact .inl (.s i 1 hi (by omega) y x.weaken)
  | s i j hi hj pc h =>
    rw [go 10 _ pc rfl rfl]
    have hs := h.store (by omega) hY
    have hl : loops0 bp 10 (bitrevCode[10]?.getD []) (slimMem c c (.stW (rA 0) (.reg (rA 2) false) true)) = [⟨10, 10, 32 - j⟩, outer i] := by
      unfold loops0; rw [hs.loops]; rfl
    by_cases hlast : j = 31
    · subst hlast
      obtain ⟨x, y⟩ := hs.next (pc := 10) (L' := [outer i]) (o := none) (bitrevCode[10]?.getD []) rfl (by
        rw [hl, pop_out 10 _ _ rfl (by decide)]; exact pop_other 10 (outer i) [] (show 11 ≠ 10 by decide))
      exact .inl (.r11 i hi y x)
    · obtain ⟨x, y⟩ := hs.next (pc := 10) (L' := [⟨10, 10, 32 - (j + 1)⟩, outer i]) (o := some 10) (bitrevCode[10]?.getD []) rfl (by
        rw [hl]; exact pop_back 10 _ _ rfl (by show 1 < 32 - j; omega))
      exact .inl (.s i (j + 1) hi (by omega) y x)
  | r11 i hi pc h =>
    rw [go 11 _ pc rfl rfl]
    by_cases hlast : i = 31
    · subst hlast
      obtain ⟨x, y⟩ := h.next (pc := 11) (L' := []) (o := none) (bitrevCode[11]?.getD []) rfl (by
        rw [nop _ _ _ rfl, h.loops, pop_out 11 _ _ rfl (by decide)]; rfl)
      exact .inr ⟨y, x.loops, x.jump⟩
    · obtain ⟨x, y⟩ := h.next (pc := 11) (L' := [outer (i + 1)]) (o := some 7) (bitrevCode[11]?.getD []) rfl (by
        rw [nop _ _ _ rfl, h.loops]; exact pop_back 11 _ _ rfl (by show 1 < 32 - i; omega))
      exact .inl (.r7 (i + 1) (by omega) y x)

/-- The store is in the output. -/
theorem br_store {Y Z : Word} (hA : Y.toNat % 2048 = 0) {c : St} {k : Nat} {cn : Option Nat} {L : List Frame} (h : Br Y Z c k cn L) (hk : k < 1024) (w : Nat)
    (hw : ∀ x, c.br[(rA 0).n]? = some x → w = x.2 / 2) : linesAt Y 32 w := by
  have := hw _ h.br
  rw [this]
  show linesAt Y 32 (brAddr 5 (Y.toNat + 2 * k) / 2)
  rw [brAddr_key Y.toNat k hA hk]
  have := rev10_lt hk
  unfold linesAt
  omega

theorem at_stores {Y X : Word} (hA : Y.toNat % 2048 = 0) {c : St} (h : At Y X c) (w : Nat) (hw : ¬ linesAt Y 32 w) :
    ∀ i ∈ bitrevCode[c.pc]?.getD [], ¬ storesAt c w i := by
  have free : ∀ n, c.pc = n → (bitrevCode[n]?.getD []).all noStore = true → ∀ i ∈ bitrevCode[c.pc]?.getD [], ¬ storesAt c w i := by
    intro n hn ha i hi hs
    rw [hn] at hi
    have := List.all_eq_true.mp ha i hi
    cases i <;> first | exact hs | cases this
  have store : ∀ Z k cn L, c.pc = 10 → Br Y Z c k cn L → k < 1024 → ∀ i ∈ bitrevCode[c.pc]?.getD [], ¬ storesAt c w i := by
    intro Z k cn L hn hB hk i hi hs
    rw [hn] at hi
    have hi : i ∈ [Instr.stW (rA 0) (.reg (rA 2) false) true, .ror, .loopBegin, .loopEnd] := hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · have hs : if true = true then (∀ x, c.br[(rA 0).n]? = some x → w = x.2 / 2) else w = (c.reg (rA 0)).toNat / 2 := hs
      rw [if_pos rfl] at hs
      exact hw (br_store hA hB hk w hs)
    all_goals exact hs
  cases h with
  | b0 pc | b1 pc | b2 pc | b3 pc | b4 pc | b5 pc | b6 pc | b7 pc => exact free _ pc rfl
  | r7 i hi pc | r8 i hi pc | r9 i hi pc | r11 i hi pc => exact free _ pc rfl
  | s0 i hi pc h => exact store _ _ _ _ pc h (by omega)
  | s i j hi hj pc h => exact store _ _ _ _ pc h (by omega)

theorem bitrev_ok {p : MProg} {s : St} (h : Entered p bitrevCode bitrevLoopEnd 0 s) (hA : (s.reg (rA 0)).toNat % 2048 = 0) (hY : (s.reg (rA 0)).toNat + 2112 < 2 ^ 32) :
    StoresIn p (linesAt (s.reg (rA 0)) 32) s := by
  have hstep : ∀ c, slimStep p c = slimStep bp c := fun c => by
    show slimStep (bareProg p.code p.loopEnd) c = _
    rw [h.code, h.loopEnd]; rfl
  refine ⟨fun X => ((At (s.reg (rA 0)) (s.reg (rA 1)) (slim X) ∧ X.sload = []) ∨ From 12 X) ∧ ∀ w, ¬ linesAt (s.reg (rA 0)) 32 w → X.dmem.getD w 0#32 = s.dmem.getD w 0#32,
    ⟨.inl ⟨.b0 h.pc h.a_size h.g_size h.halted h.jump h.loops rfl (BitVec.add_zero _).symm, h.sload⟩, fun _ _ => rfl⟩, ?_⟩
  intro X ⟨hX, hm⟩
  refine ⟨hm, fun Y hY' => ?_⟩
  rcases hX with ⟨hat, hsl⟩ | hf
  · have hpl : (p.code[X.pc]?.getD []).all plain = true := by
      rw [h.code]
      have all : bitrevCode.toList.all (·.all plain) = true := by decide +kernel
      cases hi : bitrevCode[X.pc]? with
      | none => rfl
      | some ins => exact List.all_eq_true.mp all ins (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi))
    obtain ⟨a1, a2, a3⟩ := step_slim p X Y hpl hsl hY'
    have hm' : ∀ w, ¬ linesAt (s.reg (rA 0)) 32 w → Y.dmem.getD w 0#32 = s.dmem.getD w 0#32 := fun w hw =>
      (a3 w (by rw [h.code]; exact at_stores hA hat w hw)).trans (hm w hw)
    refine ⟨hm', .inr ⟨?_, hm'⟩⟩
    rcases at_step hY hat with g | ⟨g1, g2, g3⟩
    · exact .inl ⟨by rw [a1, hstep]; exact g, a2⟩
    · rw [← hstep, ← a1] at g1 g2 g3
      exact .inr ⟨Nat.le_of_eq g1.symm, by rw [show Y.loops = [] from g2]; exact fun _ h => (nomatch h), by rw [show Y.jump = none from g3]; exact fun _ h => (nomatch h)⟩
  · cases hins : p.code[X.pc]? with
    | none => unfold step at hY'; dsimp only at hY'; rw [hins] at hY'; cases hY'
    | some ins =>
      have hp : ins.all noStore = true := by
        have all : (bitrevCode.toList.drop 12).all (·.all noStore) = true := by decide +kernel
        refine List.all_eq_true.mp all ins (List.mem_iff_getElem?.mpr ⟨X.pc - 12, ?_⟩)
        rw [List.getElem?_drop, show 12 + (X.pc - 12) = X.pc by have := hf.pc; omega, Array.getElem?_toList, ← h.code]
        exact hins
      obtain ⟨a, b⟩ := step_calm p 12 X ins hins hp hf Y hY'
      have hm' : ∀ w, ¬ linesAt (s.reg (rA 0)) 32 w → Y.dmem.getD w 0#32 = s.dmem.getD w 0#32 := fun w hw => by rw [a]; exact hm w hw
      exact ⟨hm', .inr ⟨.inr b, hm'⟩⟩

/-- The routine steps its pointers within 2050 half-words of the output and 2112 of the source. -/
theorem at_steps {n : Nat} {Y X : Word} (hn : n ≤ 32) (hY : Y.toNat + 2112 < 2 ^ n) (hX : X.toNat + 2112 < 2 ^ n) {c : St} (h : At Y X (slim c)) {p : MProg}
    (hp : p.code = bitrevCode) : Fit n p c := by
  have hp32 : 2 ^ n ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hn
  have free : ∀ k, c.pc = k → (bitrevCode[k]?.getD []).all (fun i => (stepped {} i).isNone) = true → Fit n p c := by
    intro k hk ha ins hi i hin r v e _
    rw [hp, hk] at hi
    rw [hi] at ha
    have := List.all_eq_true.mp ha i hin
    rw [stepped_none this] at e; cases e
  have line : ∀ k, k < 33 → c.reg (rA 1) = srcAt X k → (∀ ins, bitrevCode[c.pc]? = some ins → ∀ i ∈ ins, ∀ r v, stepped c i = some (r, v) → v = srcAt X (k + 1)) → Fit n p c := by
    intro k hk _ hv ins hi i hin r v e _
    rw [hv ins (hp ▸ hi) i hin r v e]
    unfold srcAt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have store : ∀ Z k cn L, c.pc = 10 → Br Y Z (slim c) k cn L → k < 1024 → Fit n p c := by
    intro Z k cn L hk hB hlt ins hi i hin r v e _
    rw [hp, hk] at hi
    cases hi
    have hin : i ∈ [Instr.stW (rA 0) (.reg (rA 2) false) true, .ror, .loopBegin, .loopEnd] := hin
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
    rcases hin with rfl | rfl | rfl | rfl
    · cases e
      have a0 : c.reg (rA 0) = _ := hB.a0
      have a2 : c.reg (rA 2) = _ := hB.a2
      show (c.reg (rA 0) + c.reg (rA 2)).toNat < _
      rw [a0, a2, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    all_goals cases e
  cases h with
  | b0 pc | b1 pc | b2 pc | b4 pc | b5 pc | b6 pc | b7 pc => exact free _ pc rfl
  | b3 pc h =>
    have a1 : c.reg (rA 1) = _ := h.a1
    refine line 0 (by omega) a1 fun ins hi i hin r v e => ?_
    rw [show c.pc = 3 from pc] at hi
    cases hi
    obtain rfl := List.mem_singleton.mp (show _ ∈ [Instr.ldV (rA 1) (.lines 1)] from hin)
    cases e
    exact srcAt_step c X 0 a1
  | r7 i hi pc | r8 i hi pc | r11 i hi pc => exact free _ pc rfl
  | r9 k hk pc h =>
    have a1 : c.reg (rA 1) = _ := h.a1
    refine line (k + 1) (by omega) a1 fun ins hi i hin r v e => ?_
    rw [show c.pc = 9 from pc] at hi
    cases hi
    obtain rfl := List.mem_singleton.mp (show _ ∈ [Instr.ldV (rA 1) (.lines 1)] from hin)
    cases e
    exact srcAt_step c X (k + 1) a1
  | s0 i hi pc h => exact store _ _ _ _ pc h (by omega)
  | s i j hi hj pc h => exact store _ _ _ _ pc h (by omega)

theorem bitrev_steps {p : MProg} {s : St} (h : Entered p bitrevCode bitrevLoopEnd 0 s) {n : Nat} (hn : n ≤ 32) (hY : (s.reg (rA 0)).toNat + 2112 < 2 ^ n)
    (hX : (s.reg (rA 1)).toNat + 2112 < 2 ^ n) : StepsFit n p s := by
  have hp32 : 2 ^ n ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hn
  have hstep : ∀ c, slimStep p c = slimStep bp c := fun c => by
    show slimStep (bareProg p.code p.loopEnd) c = _
    rw [h.code, h.loopEnd]; rfl
  refine .of (fun X => (At (s.reg (rA 0)) (s.reg (rA 1)) (slim X) ∧ X.sload = []) ∨ From 12 X)
    (.inl ⟨.b0 h.pc h.a_size h.g_size h.halted h.jump h.loops rfl (BitVec.add_zero _).symm, h.sload⟩) ?_
  intro X hX
  rcases hX with ⟨hat, hsl⟩ | hf
  · refine ⟨at_steps hn hY ‹_› hat h.code, fun Y hY' => .inr ?_⟩
    have hpl : (p.code[X.pc]?.getD []).all plain = true := by
      rw [h.code]
      have all : bitrevCode.toList.all (·.all plain) = true := by decide +kernel
      cases hi : bitrevCode[X.pc]? with
      | none => rfl
      | some ins => exact List.all_eq_true.mp all ins (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi))
    obtain ⟨a1, a2, -⟩ := step_slim p X Y hpl hsl hY'
    rcases at_step (by omega) hat with g | ⟨g1, g2, g3⟩
    · exact .inl ⟨by rw [a1, hstep]; exact g, a2⟩
    · rw [← hstep, ← a1] at g1 g2 g3
      exact .inr ⟨Nat.le_of_eq g1.symm, by rw [show Y.loops = [] from g2]; exact fun _ h => (nomatch h), by rw [show Y.jump = none from g3]; exact fun _ h => (nomatch h)⟩
  · have last : ∀ ins, p.code[X.pc]? = some ins → ins.all (fun i => noStore i && (stepped {} i).isNone) = true := fun ins hins => by
      have all : (bitrevCode.toList.drop 12).all (·.all fun i => noStore i && (stepped {} i).isNone) = true := by decide +kernel
      refine List.all_eq_true.mp all ins (List.mem_iff_getElem?.mpr ⟨X.pc - 12, ?_⟩)
      rw [List.getElem?_drop, show 12 + (X.pc - 12) = X.pc by have := hf.pc; omega, Array.getElem?_toList, ← h.code]
      exact hins
    refine ⟨fun ins hi i hin r v e _ => ?_, fun Y hY' => ?_⟩
    · have := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp (last ins hi) i hin)).2
      rw [stepped_none this] at e; cases e
    · cases hins : p.code[X.pc]? with
      | none => unfold step at hY'; dsimp only at hY'; rw [hins] at hY'; cases hY'
      | some ins =>
        exact .inr (.inr (step_calm p 12 X ins hins (List.all_eq_true.mpr fun i hi => ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp (last ins hins) i hi)).1) hf Y hY').2)

end Vspa.Proofs
