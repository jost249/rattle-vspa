/-
A leaf called from C without a stub, a frame or a stack check (docs/BACKEND.md).

A function that makes no call, cannot panic, and keeps every local in a register that C lets it change needs nothing of the
entry stub: C's arguments go to the registers Rattle passes them in, the body runs, and `rts` returns to C. No op reads or
writes `sp`, so no stack is used and there is nothing to check.

- `bareCode`: this code, with the body where the function's body stands behind the stub.
- `Steps.at_sp`: a program without an op that uses `sp` runs alike for every `sp`.
- `bare_ok`: the code returns to C with what `execG` says. The proof is that of the function with a frame (`homes_ok`) at an `sp`
  that the machine never has: no local's home is the frame, so nothing of it shows.
-/
import VspaModel.Backend.EntryProofs
import VspaModel.Backend.HomeFn
import VspaModel.Backend.KernelSteps
import VspaModel.Pack.BlockCheck
import VspaModel.Pack.Region

variable [Vspa.Backend.Outs]

namespace Vspa.Backend.Mir
open Vspa.Backend

/-! ## The code -/

/-- The register in which C passes argument `i` if it is a pointer: it holds the address halved, as a home does. -/
def dirOf (ks : List CArg) (i : Nat) : Option A := match cSlot ks i with
  | (false, k) => if h : k < 4 then some ⟨k, by omega⟩ else none
  | _ => none

/-- C's arguments, without the pointers that go straight from C's register to their home. -/
def leafRegs (al : Alloc) (ks : List CArg) : List Op :=
  ((List.range (min ks.length 6)).reverse.filter fun i => (halved al (dirOf ks) i).isNone).flatMap fun i => cArgInto ks i (wr i)

/-- Where the body starts, if the function starts at `F`. -/
def Fn.bareAt (al : Alloc) (f : Fn) (F : Nat) (ks : List CArg) : Nat := F + 1 + al.saves.length + (paramsCode al f.frame.size f.params 0 (dirOf ks)).length

/-- The body's code. -/
def Fn.bareBody (al : Alloc) (imm : Binary → Word → Bool) (fnAt : String → Nat) (f : Fn) (F panicAt : Nat) (ks : List CArg) : List Op :=
  let c0 : HCtx := { al, imm, fnAt, retAt := 0, panicAt }
  Stmt.codeHL { c0 with retAt := f.bareAt al F ks + (Stmt.codeHL c0 (f.bareAt al F ks) [] f.body).length } (f.bareAt al F ks) [] f.body

/-- Where the leaf keeps the registers that C wants back: each in an address register that is no home and that the body leaves alone. C lets a function change these. -/
def parksOf (al : Alloc) (body : List Op) : List (G × A) :=
  (al.saves.map fun p => gk p.1).zip (([6, 7, 8, 9, 11] : List A).filter fun x => Nat.beq (al.inAdr x.val) 0 && body.all fun o => !(o.dstA == some x))

def parkCode (pk : List (G × A)) : List Op := pk.map fun p => .toA p.2 p.1

/-- As long as `restoreCode`. -/
def unparkCode : List (G × A) → List Op
  | [] => []
  | p :: r => (.fromA p.1 p.2 :: nops 3) ++ unparkCode r

/-- From the entry `F` of the function on: a `nop` for the frame, C's registers put away, the parameters, the body, C's registers back, a `nop` for the frame, the return to C. -/
def bareFn (al : Alloc) (imm : Binary → Word → Bool) (fnAt : String → Nat) (f : Fn) (F panicAt : Nat) (ks : List CArg) : List Op :=
  let body := f.bareBody al imm fnAt F panicAt ks
  [.nop] ++ (parkCode (parksOf al body) ++ (paramsCode al f.frame.size f.params 0 (dirOf ks) ++ (body ++ (unparkCode (parksOf al body) ++ [.nop, .rts, .nop, .nop]))))

/-- The whole program: up to `F` only C's arguments. -/
def bareCode (al : Alloc) (imm : Binary → Word → Bool) (fnAt : String → Nat) (f : Fn) (F panicAt : Nat) (ks : List CArg) : List Op :=
  nops (F - (leafRegs al ks).length) ++ (leafRegs al ks ++ bareFn al imm fnAt f F panicAt ks)

/-- An op that neither reads nor writes `sp`, and calls no C routine. -/
def _root_.Vspa.Backend.Op.noSp : Op → Bool
  | .addSp _ | .subSp _ | .fromSp _ | .ldSp .. | .stSp .. | .stSpUp .. | .toSp _ | .ldhSp .. | .ldhsSp .. | .sthSp .. | .stSpA ..
  | .jsrExt _ => false
  | _ => true

def distinctA : List A → Bool
  | [] => true
  | x :: r => r.all (fun y => !Nat.beq x.val y.val) && distinctA r

/-- **What the driver checks of a function for `bareCode`.** The body runs on its own: it jumps nowhere else, so the registers put away before it are still there behind it. -/
def Fn.bareOk (al : Alloc) (imm : Binary → Word → Bool) (fnAt : String → Nat) (f : Fn) (F panicAt : Nat) (ks : List CArg) (code : List Op) : Bool :=
  let body := f.bareBody al imm fnAt F panicAt ks
  let pk := parksOf al body
  Nat.beq pk.length al.saves.length && distinctA (pk.map (·.2)) && pk.all (fun p => Nat.ble 8 p.1.val && !Nat.beq p.2.val 10 && Nat.ble 4 p.2.val && Nat.beq (al.inAdr p.2.val) 0) &&
  body.all (Op.inPiece (f.bareAt al F ks) (pk.map (·.2))) &&
  (List.range 3).all (fun j => Nat.beq (al.inReg (9 + j)) 0 || pk.any fun p => Nat.beq p.1.val (9 + j)) &&
  f.homesOk (fun _ => none) false al && !Stmt.callsL f.body &&
  (List.range f.locals).all (fun i => match al.home i with | .frame => false | _ => true) &&
  Nat.ble f.params ks.length && Nat.ble ks.length 6 && Nat.ble f.locals 65536 &&
  Nat.ble (leafRegs al ks).length F && code.all Op.noSp

/-! ## `sp` -/

omit [Vspa.Backend.Outs] in
theorem age_sp (s : St) (w : Word) : age { s with sp := w } = { age s with sp := w } := by
  obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap, lc⟩ := s
  rcases flagsP with _ | ⟨x, y, n⟩
  · rfl
  · by_cases h : n ≤ 1 <;> simp only [age, h, if_true, if_false]

omit [Vspa.Backend.Outs] in
theorem write_sp (t : St) (w : Word) (d : G) (v : Word) (l : Nat) : St.write { t with sp := w } d v l = { St.write t d v l with sp := w } := by
  unfold St.write; split <;> rfl

omit [Vspa.Backend.Outs] in
theorem exec_sp (s t : St) (w : Word) {op : Op} (h : op.noSp = true) :
    Backend.exec { s with sp := w } { t with sp := w } op = { Backend.exec s t op with sp := w } := by
  cases op
  case rts => simp only [Backend.exec]; split <;> rfl
  all_goals first
    | (cases h; done)
    | rfl
    | (simp only [Backend.exec, St.addr, St.idx, write_sp]; done)
    | (simp only [Backend.exec, St.addr, St.idx, write_sp]; split <;> first | rfl | (split <;> first | rfl | (split <;> rfl)))

omit [Vspa.Backend.Outs] in
theorem step_sp (s : St) (w : Word) {op : Op} (h : op.noSp = true) : step { s with sp := w } op = { step s op with sp := w } := by
  show Backend.exec _ (age _) op = _
  rw [age_sp]; exact exec_sp s (age s) w h

omit [Vspa.Backend.Outs] in
theorem run_sp {prog : Array Op} (hN : ∀ (i : Nat) (op : Op), prog[i]? = some op → op.noSp = true) (w : Word) :
    ∀ (n : Nat) (s : St), Backend.run prog n { s with sp := w } = { Backend.run prog n s with sp := w }
  | 0, _ => rfl
  | n + 1, s => by
    rw [Backend.run, Backend.run]
    by_cases ht : s.trap = true
    · rw [if_pos ht, if_pos ht]
    rw [if_neg ht, if_neg ht]
    show (match prog[s.pc]? with | none => _ | some op => _) = _
    cases ho : prog[s.pc]? with
    | none => rfl
    | some op =>
      have hb : badJump prog { s with sp := w } op = badJump prog s op := by cases op <;> rfl
      simp only [hb]
      split
      · rfl
      · have e : step { s with sp := w, jump := none } op = { step { s with jump := none } op with sp := w } :=
          step_sp { s with jump := none } w (hN _ _ ho)
        rw [e]
        cases hj : s.jump with
        | none =>
          refine Eq.trans ?_ (run_sp hN w n _)
          congr 1
          simp only [advance]; split <;> rfl
        | some j =>
          refine Eq.trans ?_ (run_sp hN w n _)
          congr 1
          simp only [advance]; split <;> rfl

theorem _root_.Vspa.Backend.StepsIn.at_sp {R : Nat → Prop} {prog : Array Op} {ks : List (String × (St → St))}
    (hN : ∀ (i : Nat) (op : Op), prog[i]? = some op → op.noSp = true) (w : Word)
    {s t : St} (h : StepsIn R noHid prog ks s t) : StepsIn R noHid prog ks { s with sp := w } { t with sp := w } := by
  induction h with
  | refl s => exact .refl _
  | @run s u t j hj hm _ ih =>
    exact .run j (fun f => ((run_sp hN w _ s).trans (by rw [hj f])).trans (run_sp hN w f u).symm) (fun i hi => by rw [run_sp hN w i s]; exact hm i hi) ih
  | hop htr hop hk _ _ _ => exact Bool.noConfusion (hN _ _ hop)

/-! ## The pieces -/

omit [Vspa.Backend.Outs] in
theorem no_calls : ∀ (ss : List Stmt), Stmt.callsL ss = false → Stmt.callsOfL ss = [] ∧ Stmt.foreignsOfL ss = []
  | [], _ => ⟨rfl, rfl⟩
  | s :: r, h => by
    simp only [Stmt.callsL, Bool.or_eq_false_iff] at h
    obtain ⟨h1, h2⟩ := no_calls r h.2
    simp only [Stmt.callsOfL, Stmt.foreignsOfL, h1, h2, List.append_nil]
    cases s with
    | call => simp [Stmt.calls] at h
    | cond o a b =>
      simp only [Stmt.calls, Bool.or_eq_false_iff] at h
      simp only [Stmt.callsOf, Stmt.foreignsOf, no_calls a h.1.1, no_calls b h.1.2, List.append_nil, and_self]
    | block b => simp only [Stmt.calls] at h; simp only [Stmt.callsOf, Stmt.foreignsOf, no_calls b h.1, and_self]
    | loop b => simp only [Stmt.calls] at h; simp only [Stmt.callsOf, Stmt.foreignsOf, no_calls b h.1, and_self]
    | _ => exact ⟨rfl, rfl⟩

omit [Vspa.Backend.Outs] in
theorem cArg_straight (ks : List CArg) (L : List Nat) : ∀ op ∈ (L.flatMap fun i => cArgInto ks i (wr i)), op.straight := by
  intro op hop
  simp only [List.mem_flatMap] at hop
  obtain ⟨i, -, hop⟩ := hop
  unfold cArgInto at hop
  split at hop
  · split at hop
    · split at hop
      · simp at hop
      · simp at hop; subst hop; simp [Op.straight]
    · simp at hop; rcases hop with rfl | rfl | rfl | rfl <;> simp [Op.straight]
  · simp at hop; rcases hop with rfl | rfl <;> simp [Op.straight]

omit [Vspa.Backend.Outs] in
theorem entryRegs_straight (ks : List CArg) : ∀ op ∈ entryRegs ks, op.straight := cArg_straight ks _

omit [Vspa.Backend.Outs] in
theorem runOps_nops : ∀ (n : Nat) (s : St), s.Quiet → runOps (nops n) s = s
  | 0, _, _ => rfl
  | n + 1, s, h => by
    show runOps (nops n) (step s .nop) = s
    have : step s .nop = s := by simp only [step, Backend.exec, age_quiet s h]
    rw [this]; exact runOps_nops n s h

omit [Vspa.Backend.Outs] in
theorem nops_straight (n : Nat) : ∀ op ∈ nops n, op.straight := fun op h => by
  rw [List.eq_of_mem_replicate h]; rfl

omit [Vspa.Backend.Outs] in
theorem nops_no (n : Nat) : noPut (nops n) = true := noPut_of fun op h => by rw [List.eq_of_mem_replicate h]; rfl

omit [Vspa.Backend.Outs] in
theorem cArg_no (ks : List CArg) (L : List Nat) : noPut (L.flatMap fun i => cArgInto ks i (wr i)) = true := noPut_of fun op hop => by
  simp only [List.mem_flatMap] at hop
  obtain ⟨i, -, hop⟩ := hop
  unfold cArgInto at hop
  split at hop
  · split at hop
    · split at hop
      · simp at hop
      · simp at hop; subst hop; rfl
    · simp at hop; rcases hop with rfl | rfl | rfl | rfl <;> rfl
  · simp at hop; rcases hop with rfl | rfl <;> rfl

omit [Vspa.Backend.Outs] in
theorem entryRegs_no (ks : List CArg) : noPut (entryRegs ks) = true := cArg_no ks _

omit [Vspa.Backend.Outs] in
theorem dirOf_lt {ks : List CArg} {i : Nat} {y : A} (h : dirOf ks i = some y) : y.val < 4 := by
  unfold dirOf at h; split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

omit [Vspa.Backend.Outs] in
/-- C's pointer is the address halved. -/
theorem dirOf_halves {ks : List CArg} {i : Nat} {y : A} (h : dirOf ks i = some y) (g : G → Word) (a : A → Word) : Halves (a y) (cArgVal ks g a i) := by
  unfold dirOf at h; split at h
  · next k hk =>
    split at h
    · next hlt =>
      cases h
      have e : (⟨k % 20, Nat.mod_lt _ (by decide)⟩ : A) = ⟨k, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      simp only [cArgVal, hk, e, Alu.eval, Halves]
      simp [Nat.shiftLeft_eq]; omega
    · cases h
  · cases h

omit [Vspa.Backend.Outs] in
/-- Parameters that do not live in the frame are not stored. -/
theorem paramsCode_no {al : Alloc} (size : Nat) (dir : Nat → Option A := fun _ => none) : ∀ (k i : Nat), (∀ j, j < i + k → al.home j ≠ .frame) → noPut (paramsCode al size k i dir) = true
  | 0, _, _ => rfl
  | k + 1, i, h => by
    refine noPut_append.mpr ⟨?_, paramsCode_no size dir k (i + 1) fun j hj => h j (by omega)⟩
    unfold paramCode
    split
    · split
      · split <;> rfl
      · rfl
    · split
      · split <;> rfl
      · rfl
    · next hf => exact absurd hf (h i (by omega))
    · rfl

/-! ## C's registers in address registers -/

/-- The address registers behind `parkCode`. -/
def parked : List (G × A) → (G → Word) → (A → Word) → A → Word
  | [], _, a => a
  | p :: r, g, a => parked r g (upd a p.2 (g p.1))

/-- The registers behind `unparkCode`. -/
def unparked : List (G × A) → (A → Word) → (G → Word) → G → Word
  | [], _, g => g
  | p :: r, a, g => unparked r a (upd g p.1 (a p.2))

omit [Vspa.Backend.Outs] in
theorem quiet_g {s : St} (h : s.Quiet) (g : G → Word) : ({ s with g := g } : St).Quiet := h
omit [Vspa.Backend.Outs] in
theorem quiet_a {s : St} (h : s.Quiet) (a : A → Word) : ({ s with a := a } : St).Quiet := h

omit [Vspa.Backend.Outs] in
theorem parkCode_run : ∀ (pk : List (G × A)) (s : St), s.Quiet → runOps (parkCode pk) s = { s with a := parked pk s.g s.a }
  | [], _, _ => rfl
  | p :: r, s, h => by
    show runOps (parkCode r) (step s (.toA p.2 p.1)) = _
    have : step s (.toA p.2 p.1) = { s with a := upd s.a p.2 (s.g p.1) } := by simp only [step, Backend.exec, age_quiet s h]
    rw [this, parkCode_run r _ (quiet_a h _)]; rfl

omit [Vspa.Backend.Outs] in
theorem unparkCode_run : ∀ (pk : List (G × A)) (s : St), s.Quiet → runOps (unparkCode pk) s = { s with g := unparked pk s.a s.g }
  | [], _, _ => rfl
  | p :: r, s, h => by
    show runOps (nops 3 ++ unparkCode r) (step s (.fromA p.1 p.2)) = _
    have : step s (.fromA p.1 p.2) = { s with g := upd s.g p.1 (s.a p.2) } := by simp only [step, Backend.exec, age_quiet s h, St.write, if_pos]
    rw [this, runOps_append, runOps_nops _ _ (quiet_g h _), unparkCode_run r _ (quiet_g h _)]; rfl

omit [Vspa.Backend.Outs] in
theorem parked_not (g : G → Word) : ∀ (pk : List (G × A)) (a : A → Word) (x : A), x ∉ pk.map (·.2) → parked pk g a x = a x
  | [], _, _, _ => rfl
  | p :: r, a, x, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [parked, parked_not g r _ x h.2]; unfold upd; rw [if_neg h.1]

omit [Vspa.Backend.Outs] in
theorem parked_mem (g : G → Word) : ∀ (pk : List (G × A)) (a : A → Word), distinctA (pk.map (·.2)) = true → ∀ p ∈ pk, parked pk g a p.2 = g p.1
  | q :: r, a, h, p, hp => by
    simp only [List.map_cons, distinctA, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [parked, parked_not]
      · unfold upd; rw [if_pos rfl]
      · intro hm; have := h.1 _ hm; rw [Nat.beq_refl] at this; cases this
    · exact parked_mem g r _ h.2 p hp

omit [Vspa.Backend.Outs] in
theorem unparked_not (a : A → Word) : ∀ (pk : List (G × A)) (g : G → Word) (j : G), (∀ p ∈ pk, p.1 ≠ j) → unparked pk a g j = g j
  | [], _, _, _ => rfl
  | p :: r, g, j, h => by
    rw [unparked, unparked_not a r _ j fun q hq => h q (List.mem_cons_of_mem _ hq)]
    unfold upd; rw [if_neg]; intro e; exact h p List.mem_cons_self e.symm

omit [Vspa.Backend.Outs] in
/-- Each register gets the value that all its address registers hold. -/
theorem unparked_mem (a : A → Word) (C : G → Word) : ∀ (pk : List (G × A)) (g : G → Word), (∀ p ∈ pk, a p.2 = C p.1) →
    ∀ p ∈ pk, unparked pk a g p.1 = C p.1
  | q :: r, g, h, p, hp => by
    rw [unparked]
    by_cases hr : ∃ q' ∈ r, q'.1 = p.1
    · obtain ⟨q', h1, h2⟩ := hr
      rw [← h2]; exact unparked_mem a C r _ (fun p hp => h p (List.mem_cons_of_mem _ hp)) q' h1
    · rw [unparked_not a r _ _ fun q' h1 h2 => hr ⟨q', h1, h2⟩]
      rcases List.mem_cons.mp hp with rfl | hp
      · unfold upd; rw [if_pos rfl]; exact h _ List.mem_cons_self
      · exact absurd ⟨p, hp, rfl⟩ hr

omit [Vspa.Backend.Outs] in
theorem parkCode_len (pk : List (G × A)) : (parkCode pk).length = pk.length := List.length_map _
omit [Vspa.Backend.Outs] in
theorem parkCode_mem {pk : List (G × A)} {op : Op} (h : op ∈ parkCode pk) : op.straight ∧ op.stores = false := by
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp h; exact ⟨rfl, rfl⟩
omit [Vspa.Backend.Outs] in
theorem unparkCode_mem : ∀ {pk : List (G × A)} {op : Op}, op ∈ unparkCode pk → op.straight ∧ op.stores = false
  | [], _, h => nomatch h
  | p :: r, op, h => by
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨rfl, rfl⟩
      · rw [List.eq_of_mem_replicate h]; exact ⟨rfl, rfl⟩
    · exact unparkCode_mem h

/-! ## The run -/

section
variable {P : Program} {prog : Array Op} {ks : List (String × (St → St))} {fnAt : String → Nat}

/-- `bare_ok` at an `sp` of the proof's own. The left case is that of a function with a stack check, whose panic is at any place `ov`. -/
theorem bare_at {al : Alloc} {imm : Binary → Word → Bool} {f : Fn} {F panicAt : Nat} {kinds : List CArg} {code : List Op}
    (hc : f.bareOk al imm fnAt F panicAt kinds code = true) (hP : Placed prog 0 (bareCode al imm fnAt f F panicAt kinds)) (hN : ∀ (i : Nat) (op : Op), prog[i]? = some op → op.noSp = true)
    (hsmall : prog.size < 2 ^ 32)
    {Gd : Nat → Bool} (hHalf : f.OnData al → InData Gd) (ov : Nat)
    (s : St) (hpc : s.pc = 0) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false) (hsp : s.sp = 0x40000#32)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest)
    (fuel top : Nat) (e : Nat → Word) (m : Nat → Half) (r : Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → s.mem x = m x) (he : ∀ i, i < f.params → e i = cArgValS kinds s i)
    (hx : execG Gd P fuel top f.body e m = some (r, e1, m1)) (hr : r = .abort ∨ ∃ v, r = .ret v) :
    OvfRun prog ks ov s ∨ ∃ t, StepsIn (fun x => Gd x = true) noHid prog ks s t ∧ t.pc = ret ∧ t.rs = rest ∧ r = .ret (t.g (wr 0)) ∧ (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧
      t.jump = none ∧ t.trap = false ∧ (∀ x, Gd x = true → t.mem x = m1 x) ∧ ∀ x, Gd x = false → t.mem x = s.mem x := by
  let pk := parksOf al (f.bareBody al imm fnAt F panicAt kinds)
  simp only [Fn.bareOk, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Bool.not_eq_true', List.all_eq_true, List.mem_range, Bool.or_eq_true, List.any_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, c1⟩, c2⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, -⟩ := hc
  change pk.length = _ at p1
  change distinctA (pk.map (·.2)) = true at p2
  change ∀ p ∈ pk, _ at p3
  have K := homesOk_spec c1
  have hfr : ∀ i, i < f.locals → al.home i ≠ .frame := fun i hi h => by have := c4 i hi; rw [h] at this; cases this
  have hno : ∀ j : G, 8 ≤ j.val → (∀ p ∈ pk, p.1 ≠ j) → ∀ l, al.home l ≠ .reg j := fun j hj8 hpj l h => by
    have hh := Alloc.home_reg h
    have h12 := j.isLt
    by_cases h8 : j.val = 8
    · exact K.no8 l (by rw [h]; congr 1; exact Fin.ext h8)
    rcases p5 (j.val - 9) (by omega) with h0 | ⟨p, hp, hq⟩
    · rw [show 9 + (j.val - 9) = j.val by omega] at h0
      rw [h0, LSet.not_has_zero] at hh; cases hh
    · exact hpj p hp (Fin.ext (by omega))
  have hsize : f.frame.size = 2 * (f.locals + 3) := rfl
  let nF := (nops (F - (leafRegs al kinds).length)).length
  have hnF : nF + (leafRegs al kinds).length = F := by show (List.replicate _ _).length + _ = _; rw [List.length_replicate]; omega
  -- C's arguments
  have hP1 := hP.left
  have hP2 := hP.right.left
  have hP3 := hP.right.right
  have hP3 : Placed prog F (bareFn al imm fnAt f F panicAt kinds) := by
    rw [show 0 + (nops (F - (leafRegs al kinds).length)).length + (leafRegs al kinds).length = F by rw [Nat.zero_add]; exact hnF] at hP3; exact hP3
  let R : Nat → Prop := fun x => Gd x = true
  have run1 := StepsIn.seg0 (R := R) (H := noHid) (ks := ks) hP1 (nops_straight _) hpc hj ht (nops_no _)
  rw [runOps_nops _ _ hq] at run1
  let s1 : St := { s with pc := 0 + (nops (F - (leafRegs al kinds).length)).length }
  have q1 : s1.Quiet := hq
  have run2 := StepsIn.seg0 (R := R) (H := noHid) (ks := ks) hP2 (cArg_straight kinds _) (s := s1) rfl hj ht (cArg_no kinds _)
  let q : Nat → Bool := fun i => (halved al (dirOf kinds) i).isNone
  have hregs : runOps (leafRegs al kinds) s1 = { s1 with g := regsG kinds s1.a ((List.range (min kinds.length 6)).reverse.filter q) s1.g } :=
    regs_run kinds _ (fun i hi => by have := (List.mem_filter.mp hi).1; simp at this; omega) s1 q1
  rw [hregs] at run2
  -- the parameters, below a frame that is not there
  let bodyAt := f.bareAt al F kinds
  let c0 : HCtx := { al, imm, fnAt, retAt := 0, panicAt }
  let c : HCtx := { c0 with retAt := bodyAt + (Stmt.codeHL c0 bodyAt [] f.body).length }
  have hlen0 : (Stmt.codeHL c0 bodyAt [] f.body).length = (Stmt.codeHL c bodyAt [] f.body).length :=
    Stmt.codeHL_len c0 c rfl rfl f.body _ _ _ _
  have hbA : F + 1 + pk.length + (paramsCode al f.frame.size f.params 0 (dirOf kinds)).length = bodyAt := by rw [p1]; rfl
  have hPk : Placed prog F (([.nop] ++ parkCode pk) ++ (paramsCode al f.frame.size f.params 0 (dirOf kinds) ++
      (Stmt.codeHL c bodyAt [] f.body ++ (unparkCode pk ++ [.nop, .rts, .nop, .nop])))) := by rw [List.append_assoc]; exact hP3
  have hPf : Placed prog (F + 1 + pk.length) (paramsCode al f.frame.size f.params 0 (dirOf kinds) ++
      (Stmt.codeHL c bodyAt [] f.body ++ (unparkCode pk ++ [.nop, .rts, .nop, .nop]))) := by
    have := hPk.right; rw [List.length_append, parkCode_len, ← Nat.add_assoc] at this; exact this
  let sp : Word := s.sp
  have hspN : sp.toNat = 0x40000 := by show s.sp.toNat = _; rw [hsp]; rfl
  have hfits : Fits sp f.locals := ⟨by omega, by omega⟩
  let s1' : St := { s1 with g := regsG kinds s1.a ((List.range (min kinds.length 6)).reverse.filter q) s1.g, pc := F }
  have run2 : StepsIn R noHid prog ks s1 s1' := by
    have : 0 + (nops (F - (leafRegs al kinds).length)).length + (leafRegs al kinds).length = F := by rw [Nat.zero_add]; exact hnF
    rw [this] at run2; exact run2
  -- C's registers put away
  let s2 : St := { s1' with a := parked pk s1'.g s1'.a, pc := F + 1 + pk.length }
  have q1' : s1'.Quiet := hq
  have runP : StepsIn R noHid prog ks s1' s2 := by
    have h := StepsIn.seg0 (R := R) (H := noHid) (ks := ks) hPk.left (s := s1') (fun op h => by
        rcases List.mem_append.mp h with h | h
        · rw [List.mem_singleton.mp h]; rfl
        · exact (parkCode_mem h).1) rfl hj ht (noPut_of fun op h => by
        rcases List.mem_append.mp h with h | h
        · rw [List.mem_singleton.mp h]; rfl
        · exact (parkCode_mem h).2)
    have e : runOps ([Op.nop] ++ parkCode pk) s1' = { s1' with a := parked pk s1'.g s1'.a } := by
      rw [runOps_append, show runOps [Op.nop] s1' = s1' from runOps_nops 1 s1' q1']; exact parkCode_run pk s1' q1'
    rw [e, List.length_append, parkCode_len, ← Nat.add_assoc] at h; exact h
  have hg2 : ∀ j : G, s2.g j = if j.val < min kinds.length 6 ∧ q j.val = true then cArgVal kinds s.g s.a j.val else s.g j := fun j =>
    regsG_some kinds s.a q _ (Nat.min_le_right _ _) s.g j
  have par := params_ok (al := al) K.good (n := f.locals) (np := f.params) (size := f.frame.size) (e := e) K.params K.move K.apart K.apartA K.ring hsize (dir := dirOf kinds) (fun _ _ h => dirOf_lt h)
    f.params 0 s2 (Nat.zero_add _) hq hfits (by show _ ≤ sp.toNat; omega) (by show sp.toNat < _; omega)
    (fun j hj => absurd hj (Nat.not_lt_zero _))
    (fun j _ h2 h3 h4 => by
      have hw : (wr j).val = j := wr_val j (by omega)
      rw [hg2, hw, if_pos ⟨by omega, by show (halved al (dirOf kinds) j).isNone = true; rw [h4]; rfl⟩, he j h2, cArgValS_lt6 _ _ _ h3])
    (fun j x y _ h2 h => by
      have hy : dirOf kinds j = some y := by
        unfold halved at h; split at h
        · next h' => cases h; exact h'
        · cases h
      refine ⟨by omega, ?_⟩
      have hn : y ∉ pk.map (·.2) := fun hm => by
        obtain ⟨p, hp, e⟩ := List.mem_map.mp hm
        have h3 := (p3 p hp).1.2
        have := dirOf_lt hy
        rw [e] at h3; omega
      show Halves (parked pk s1'.g s1'.a y) _
      rw [parked_not _ _ _ _ hn, he j h2, cArgValS_lt6 _ _ _ (by omega)]
      exact dirOf_halves hy _ _)
    (fun j h1 h2 => by omega)
  have run3 := StepsIn.seg0 (R := R) (H := noHid) (ks := ks) hPf.left (paramsCode_straight _ _ _ _ _) (s := s2) rfl hj ht
    (paramsCode_no (al := al) f.frame.size (dirOf kinds) f.params 0 fun j h => hfr j (by have := K.params; omega))
  rw [hbA] at run3
  simp only at par
  generalize runOps (paramsCode al f.frame.size f.params 0 (dirOf kinds)) s2 = B at par run3
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := par
  let B' : St := { B with pc := bodyAt }
  have hBmem : ∀ h, B.mem h = s.mem h := fun h => b7 h fun j hj' hr => absurd hr (hfr j hj')
  have hrunB : StepsIn R noHid prog ks s B' := ((run1.trans run2).trans runP).trans run3
  have hFr : FrameAt Gd sp c false f.locals sp top := ⟨hfits, ⟨Nat.le_refl _, by omega⟩, by show 274 ≤ _; omega, by omega,
    fun h _ i hi hr => absurd hr (hfr i hi), fun h _ => Nat.lt_or_ge h sp.toNat, fun h => Bool.noConfusion h, fun l x h => hHalf (.inl ⟨l, x, h⟩)⟩
  have hA : AtH Gd c sp (Stmt.liveL c.al.dead [] 0 f.body) e m B' := ⟨b3, b2, b5.jump.trans hj, b5.trap.trans ht, fun i hi => by
      obtain ⟨k1, k2, k3, k4⟩ := K.live i hi
      have := b1 i k1
      show match al.home i with | .frame => _ | .reg r => _ | .adr a => _ | _ => False
      cases hr : al.home i with
      | frame => exact this.2.1 hr
      | reg r => exact this.1 r hr
      | adr x => exact this.2.2 x hr (k4 x hr)
      | dead =>
        have hd : al.dead.has i = true := by
          unfold Alloc.home at hr
          split at hr
          · cases hr
          · split at hr
            · assumption
            · split at hr
              · cases hr
              · split at hr <;> cases hr
        rw [hd] at k2; cases k2
      | fused =>
        unfold Alloc.home at hr
        split at hr
        · cases hr
        · split at hr
          · cases hr
          · rw [k3, if_neg Bool.false_ne_true] at hr; split at hr <;> exact Home.noConfusion hr, fun h hg => (hBmem h).trans (hAg h hg)⟩
  -- the body
  let o : Pan := { ovf := ov, full := True, exit := panicAt, free := fun _ => False, free8 := fun _ h => h.elim, base := sp.toNat, hi := sp.toNat }
  have hpn : o.full → PanAt o sp c f.locals sp := fun _ =>
    ⟨rfl, fun _ h => h.elim, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, fun h _ i hi hr => absurd hr (hfr i hi)⟩
  have hoR : ∀ x, o.In Gd x → R x := fun x h => h trivial ((Nat.lt_or_ge x sp.toNat).imp id fun h => ⟨trivial, h⟩)
  have hcr : CallRoom Gd noHid ks (fun _ => false) (fun _ => 0) sp sp f.body := by
    obtain ⟨n1, n2⟩ := no_calls f.body c2
    exact ⟨fun c a hm => (by rw [n1] at hm; cases hm), fun g hg => (by rw [n2] at hg; cases hg)⟩
  -- the body on its own
  let alone : Array Op := (nops bodyAt ++ Stmt.codeHL c bodyAt [] f.body).toArray
  have hal : ∀ i, alone[i]? = (nops bodyAt ++ Stmt.codeHL c bodyAt [] f.body)[i]? := fun i => List.getElem?_toArray
  have hnl : (nops bodyAt).length = bodyAt := List.length_replicate
  have hPb : Placed prog bodyAt (Stmt.codeHL c bodyAt [] f.body) := by have := hPf.right.left; rw [hbA] at this; exact this
  have hPa : Placed alone bodyAt (Stmt.codeHL c bodyAt [] f.body) := fun i hi => by
    rw [hal, List.getElem?_append_right (by omega), hnl, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi]
  have hag : ∀ (i : Nat) (op : Op), bodyAt ≤ i → alone[i]? = some op → prog[i]? = some op := fun i op hi h => by
    rw [hal, List.getElem?_append_right (by omega), hnl] at h
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp h
    have := hPb (i - bodyAt) h1; rw [h2, Nat.add_sub_cancel' hi] at this; exact this
  have hin : ∀ (i : Nat) (op : Op), alone[i]? = some op → op.inPiece bodyAt (pk.map (·.2)) = true := fun i op h => by
    rw [hal] at h
    rcases List.mem_append.mp (List.mem_of_getElem? h) with h | h
    · rw [List.eq_of_mem_replicate h]
      simp [Op.inPiece, Op.dstA]
    · exact p4 op h
  have hNa : ∀ (i : Nat) (op : Op), alone[i]? = some op → op.noSp = true := fun i op h => by
    rw [hal] at h
    rcases List.mem_append.mp (List.mem_of_getElem? h) with h | h
    · rw [List.eq_of_mem_replicate h]; rfl
    · obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
      exact hN (bodyAt + j) op (by rw [hPb j hj, e])
  have hsmallA : alone.size < 2 ^ 32 := by
    have : alone.size = bodyAt + (Stmt.codeHL c bodyAt [] f.body).length := by
      show (nops bodyAt ++ _).toArray.size = _; rw [List.size_toArray, List.length_append, hnl]
    rw [this]
    cases hl : (Stmt.codeHL c bodyAt [] f.body).length with
    | zero => have := (Array.getElem?_eq_some_iff.mp (hPf.right.right (Nat.zero : Nat) (by simp))).1; rw [hbA, hl] at this; omega
    | succ k => have := (Array.getElem?_eq_some_iff.mp (hPb k (by omega))).1; omega
  have hB'in : B'.InPiece bodyAt := ⟨Nat.le_refl _, fun k t e => by have e' : B.jump = some (k, t) := e; rw [b5.jump] at e'; rw [show s2.jump = none from hj] at e'; cases e'⟩
  have hbody := homes_ok (P := P) (prog := alone) (ks := ks) (ar := fun _ => none) (chk := fun _ => false) (need := fun _ => 0) (ovf := o) (Gd := Gd) (c := c)
    (sp := sp) (top := top) hpn hFr (fun _ _ h => h.elim) (fun _ _ h => h.elim) K.good K.fused hsmallA (fun _ _ _ h => by cases h) fuel (fun _ _ _ _ h => absurd rfl h)
    |>.2 f.body e m r e1 m1 bodyAt [] [] 0 B' hx (fun _ => trivial) K.frag K.body (fun d => by simp only [List.getD_nil]; exact Below.zero _)
    (Below.zero _) hPa rfl hcr hA
  rcases hbody with hO | ⟨T, rT, AT, KT, pT, vT⟩
  · obtain ⟨t, h1, h2, h3, h4, -⟩ := hO
    refine .inl ⟨t, (hrunB.trans ((h1.region hag hin hB'in).1.mono hoR)).any, h4.elim id fun h => ?_, h2, h3⟩
    exact Bool.noConfusion (hNa _ _ (h.2 0 (by simp [ovfCode])))
  obtain ⟨v, rfl⟩ := hr.resolve_left fun h => by subst h; exact vT
  obtain ⟨rT, -, hTa⟩ := rT.region hag hin hB'in
  -- the return
  have hPx := hPf.right.right
  rw [hbA, ← hlen0] at hPx
  have hpT : T.pc = bodyAt + (Stmt.codeHL c0 bodyAt [] f.body).length := pT
  let U : St := { T with g := unparked pk T.a T.g }
  have hPn : Placed prog (bodyAt + (Stmt.codeHL c0 bodyAt [] f.body).length) ((unparkCode pk ++ [Op.nop]) ++ [.rts, .nop, .nop]) := by
    rw [List.append_assoc]; exact hPx
  have runN := StepsIn.seg0 (R := R) (H := noHid) (ks := ks) hPn.left (fun op h => by
      rcases List.mem_append.mp h with h | h
      · exact (unparkCode_mem h).1
      · rw [List.mem_singleton.mp h]; rfl) hpT AT.jump AT.trap (noPut_of fun op h => by
      rcases List.mem_append.mp h with h | h
      · exact (unparkCode_mem h).2
      · rw [List.mem_singleton.mp h]; rfl)
  have hN1 : runOps (unparkCode pk ++ [Op.nop]) T = U := by
    rw [runOps_append, unparkCode_run pk T AT.quiet]; exact runOps_nops 1 U AT.quiet
  rw [hN1] at runN
  -- what C gets back
  have hback : ∀ j : G, 8 ≤ j.val → U.g j = s.g j := fun j hj' => by
    by_cases hp : ∃ p ∈ pk, p.1 = j
    · obtain ⟨p, hp, rfl⟩ := hp
      refine unparked_mem T.a s.g pk T.g (fun q hq => ?_) p hp
      have h1 : T.a q.2 = B'.a q.2 := hTa q.2 (List.mem_map_of_mem hq)
      have h3 := p3 q hq
      have h2 : B.a q.2 = s2.a q.2 := b4 q.2 (fun e => by have := h3.1.1.2; rw [e] at this; exact absurd this (by decide)) fun j _ h => by
        have := (Alloc.home_adr h).2; rw [h3.2, LSet.not_has_zero] at this; cases this
      have h4 : s2.a q.2 = s1'.g q.1 := parked_mem s1'.g pk s1'.a p2 q hq
      rw [h1]; refine (h2.trans h4).trans ?_
      have := hg2 q.1; rw [if_neg (by omega)] at this; exact this
    · have hn : ∀ p ∈ pk, p.1 ≠ j := fun p h e => hp ⟨p, h, e⟩
      show unparked pk T.a T.g j = _
      rw [unparked_not _ _ _ _ hn]
      refine (KT.g j (.inl hj') (hno j hj' hn)).trans ((b6 j (fun h => by subst h; revert hj'; decide) (hno j hj' hn)).trans ?_)
      rw [hg2, if_neg (by omega)]
  have hU0 : U.g (wr 0) = T.g (wr 0) := unparked_not _ _ _ _ fun p hp e => by
    have := (p3 p hp).1.1.1; rw [e] at this; exact absurd this (by decide)
  have hP3 := hPn.right.three
  have hTrs : T.rs = ret :: rest := (KT.rs.trans b5.rs).trans hrs
  refine .inr ⟨{ U with pc := ret, rs := rest }, (hrunB.trans (rT.mono hoR)).trans (runN.trans (.rts3 rfl hP3.1 hP3.2.1 hP3.2.2 AT.jump AT.trap hTrs fun f' => ?_)), rfl, rfl,
    congrArg Res.ret ((Eq.symm vT).trans hU0.symm), hback, AT.jump, AT.trap, AT.agree, fun x hg => ?_⟩
  · exact run_rts prog _ _ ret f' rest rfl hP3.1 hP3.2.1 hP3.2.2 (quiet_g AT.quiet (unparked pk T.a T.g)) AT.jump AT.trap hTrs
  · exact (KT.mem x ⟨fun _ => id, (Nat.lt_or_ge x sp.toNat).imp id fun h => ⟨trivial, h⟩⟩ hg fun i hi hr => absurd hr (hfr i hi)).trans (hBmem x)

/-- **The code called from C returns to C** with the result in `g0`, the guarded region as the MIR left it, and all other memory, `sp` and
`g8` to `g11` as they were. No op stores outside the guarded region. No premise is on the stack, as none is used. -/
theorem bare_ok {al : Alloc} {imm : Binary → Word → Bool} {f : Fn} {F panicAt : Nat} {kinds : List CArg} {code : List Op}
    (hc : f.bareOk al imm fnAt F panicAt kinds code = true) (hP : Placed prog 0 (bareCode al imm fnAt f F panicAt kinds)) (hN : ∀ (i : Nat) (op : Op), prog[i]? = some op → op.noSp = true)
    (hsmall : prog.size < 2 ^ 32) {Gd : Nat → Bool} (hHalf : f.OnData al → InData Gd)
    (s : St) (hpc : s.pc = 0) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest) (hret : prog.size ≤ ret)
    (fuel top : Nat) (e : Nat → Word) (m : Nat → Half) (r : Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → s.mem x = m x) (he : ∀ i, i < f.params → e i = cArgValS kinds s i)
    (hx : execG Gd P fuel top f.body e m = some (r, e1, m1)) (hr : r = .abort ∨ ∃ v, r = .ret v) :
    ∃ t, StepsIn (fun x => Gd x = true) noHid prog ks s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧ r = .ret (t.g (wr 0)) ∧ (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧
      t.jump = none ∧ t.trap = false ∧ (∀ x, Gd x = true → t.mem x = m1 x) ∧ ∀ x, Gd x = false → t.mem x = s.mem x := by
  have hp6 : f.params ≤ 6 := by
    simp only [Fn.bareOk, Bool.and_eq_true, Nat.ble_eq] at hc
    obtain ⟨⟨⟨⟨⟨-, h1⟩, h2⟩, -⟩, -⟩, -⟩ := hc
    omega
  have A := fun ov => bare_at (P := P) (ks := ks) hc hP hN hsmall hHalf ov { s with sp := 0x40000#32 } hpc hq hj ht rfl ret rest hrs
    fuel top e m r e1 m1 hAg (fun i hi => by rw [he i hi, cArgValS_lt6 _ _ _ (by omega), cArgValS_lt6 _ _ _ (by omega)]) hx hr
  have hnone : ∀ x, prog.size ≤ x → prog[x]? = none := fun x h => Array.getElem?_eq_none h
  have go : ∀ {t}, StepsIn (fun x => Gd x = true) noHid prog ks { s with sp := 0x40000#32 } t → StepsIn (fun x => Gd x = true) noHid prog ks s { t with sp := s.sp } := fun h => h.at_sp hN s.sp
  rcases A prog.size with ⟨t, h1, p1, _, q1⟩ | ⟨t, h, a1, a2, a3, a4, a5, a6, a7, a8⟩
  · rcases A (prog.size + 1) with ⟨u, h2, p2, _, q2⟩ | ⟨t, h, a1, a2, a3, a4, a5, a6, a7, a8⟩
    · have e := h1.stop_unique h2 q1 q2 (hnone _ (by omega)) (hnone _ (by omega))
      rw [e] at p1; omega
    · exact ⟨_, go h, a1, a2, rfl, a3, a4, a5, a6, a7, a8⟩
  · exact ⟨_, go h, a1, a2, rfl, a3, a4, a5, a6, a7, a8⟩

end

end Vspa.Backend.Mir
