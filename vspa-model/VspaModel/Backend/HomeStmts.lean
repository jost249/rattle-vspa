/-
The driver for a function whose locals have homes (docs/REGALLOC.md): the code of a statement list
(`Stmt.codeHL`), and its theorem (`homes_ok`): where the check `Alloc.okL` takes the list, its code does
what `execG` says, with every live local in its home at every place.

The straight forms and the calls are in Backend/HomeOps.lean; here is the control flow and the induction.
-/
import VspaModel.Backend.HomeSelect
import VspaModel.Backend.InData
import VspaModel.Backend.HomeLoop
import VspaModel.Backend.LoopRun
import VspaModel.Backend.PanicRun
import VspaModel.Backend.LiveSound
import VspaModel.Backend.TranslationExecG

variable [Vspa.Backend.Outs]

namespace Vspa.Backend.Mir

open Vspa.Backend

/-! ## The driver -/

/-- What the code of a statement needs to know. `imm`: which constants become immediates. -/
structure HCtx where
  al : Alloc
  imm : Binary → Word → Bool
  fnAt : String → Nat
  retAt : Nat
  panicAt : Nat := 0

/-- Whether the branch jumps to `a`, the side for a true condition: where `a` is only a jump's target. -/
def farA : List Stmt → List Stmt → Bool
  | [.exit _], _ => true
  | [], [.exit _] => false
  | [], _ => true
  | _, _ => false

/-- The condition of a comparison, and its opposite. -/
def cmpCond : Binary → Cond
  | .isBelow => .lo
  | .isLess => .lt
  | .and => .ne
  | _ => .eq
def cmpCondN : Binary → Cond
  | .isBelow => .hs
  | .isLess => .ge
  | .and => .eq
  | _ => .ne

/-- The flags of `cmp x, y`, for a jump right behind. -/
def testCmp0 (al : Alloc) (imm : Binary → Word → Bool) (op : Binary) (x y : Operand) : List Op :=
  match y with
  | .const v =>
    if imm op v then srcCode al scr0 x ++ [.cmpi (srcReg al scr0 x) v, .nop]
    else srcCode al scr0 x ++ (srcCode al scr1 y ++ [.cmp (srcReg al scr0 x) (srcReg al scr1 y), .nop])
  | .loc _ => srcCode al scr0 x ++ (srcCode al scr1 y ++ [.cmp (srcReg al scr0 x) (srcReg al scr1 y), .nop])

/-- The same, or those of a bit test. -/
def testCmp (al : Alloc) (imm : Binary → Word → Bool) (op : Binary) (x y : Operand) : List Op :=
  match testBit op y with
  | some n => srcCode al scr0 x ++ [.btst (srcReg al scr0 x) n, .nop]
  | none => testCmp0 al imm op x y

/-- A comparison with the branch behind it: the test, the condition to jump, and the opposite one. -/
def pairTest (al : Alloc) (imm : Binary → Word → Bool) (rv : Rvalue) (a b : List Stmt) : List Op × Cond × Cond :=
  match rv with
  | .binary op x y => (testCmp al imm op x y, if farA a b then (cmpCond op, cmpCondN op) else (cmpCondN op, cmpCond op))
  | _ => ([], .eq, .ne)

/-- A word or a half-word (`sx`: with its sign) at the address in `a`, and the step. -/
def ldPostAt (sx : Bool) (w : Width) (d : G) (a : A) : Op := match w with
  | .bits32 => .ldPost d a w.halves
  | _ => if sx then .ldhsPost d a w.halves else .ldhPost d a w.halves
def stPostAt (w : Width) (a : A) (r : G) : Op := match w with
  | .bits32 => .stPost a w.halves r
  | _ => .sthPost a w.halves r

/-- `l := load [q]; q := q + w.step`, for a `q` in the register `a`. -/
def loadPost (al : Alloc) (sx : Bool) (w : Width) (l : Nat) (a : A) : List Op :=
  match al.home l with
  | .reg r => ldPostAt sx w r a :: nops 3
  | _ => (ldPostAt sx w scr0 a :: nops 3) ++ [.stSp (2 * (l + 2)) scr0]

/-- `store [q] v; q := q + w.step`. -/
def storePost (al : Alloc) (w : Width) (v : Operand) (a : A) : List Op := srcCode al scr1 v ++ [stPostAt w a (srcReg al scr1 v)]

/-- The access of such a pair, with the step. -/
def Stmt.codePost (al : Alloc) (a : A) : Stmt → List Op
  | .assign l (.load w _) => loadPost al false w l a
  | .assign l (.elemH sx _ _) => loadPost al sx .bits16 l a
  | .store w _ v => storePost al w v a
  | _ => []

/-- The list starts with a comparison whose word lives in the flags. -/
def cmpHd (al : Alloc) : List Stmt → Bool
  | .assign l _ :: .cond _ _ _ :: _ => al.fused.has l
  | _ => false

/-- The list starts with two statements that become one form. -/
def fusedHd (al : Alloc) (ss : List Stmt) : Bool := cmpHd al ss || (al.postHd ss).isSome || (al.idxHd ss).isSome

/-- The test a loop's body starts with, if it is a jump. -/
def headTest (al : Alloc) (imm : Binary → Word → Bool) : List Stmt → Option (List Op × Cond × Cond)
  | .assign l rv :: .cond _ a b :: _ =>
    if al.fused.has l && (pairMove al imm rv a b).isNone then some (pairTest al imm rv a b) else none
  | _ => none

/-- A loop's end, behind its body's code `cb` at `at_`: back to the head, or, where the body starts with a
test, that test once more, which jumps past the one at the head. -/
def loopBack (at_ : Nat) (h : Option (List Op × Cond × Cond)) (cb : List Op) : List Op :=
  match h with
  | none => [.jmp at_, .nop, .nop]
  | some (t, _, cn) => t ++ [.jmpc cn (at_ + t.length + 3), .nop, .nop,
      .jmp (match cb[t.length]? with | some (.jmpc _ x) => x | _ => 0), .nop, .nop]

/-- The context for the body of a loop in hardware. -/
def HCtx.inLoop (c : HCtx) (b : List Stmt) : HCtx :=
  match hwOf c.al c.imm b with
  | none => c
  | some (i, _, _, _) => { c with al := c.al.inLoop i }

/-- What stands in front of a loop's code. `cb`: its body's code in the context `al1`, a jumping test and then straight code. -/
def loopPre (al al1 : Alloc) (imm : Binary → Word → Bool) (at_ : Nat) (exits : List Nat) (b : List Stmt) (cb : Unit → List Op) : List Op :=
  match hwOf al imm b with
  | none => []
  | some (i, n, d, t) =>
    hwPre al (testCmp al imm .isBelow (.loc i) n) ((cb ()).drop ((testCmp al1 imm .isBelow (.loc i) n).length + 3)) at_ i n t (exits.getD d 0)

/-- `[l := k, loop b]` with a known number of rounds: the loop's code. -/
def loopKnown (al al1 : Alloc) (imm : Binary → Word → Bool) (k : Word) (at_ : Nat) (exits : List Nat) (b : List Stmt) (cb : Unit → List Op) : List Op :=
  match hwOf al imm b with
  | none => []
  | some (i, n, d, _) => hwKnown k ((cb ()).drop ((testCmp al1 imm .isBelow (.loc i) n).length + 3)) at_ (exits.getD d 0)

/-- The rounds of the loop, if the list is such a pair. -/
def roundsHd (al : Alloc) (imm : Binary → Word → Bool) : List Stmt → Option Word
  | [.assign l rv, .loop b] => hwRounds al imm l rv b
  | _ => none

/-- A branch: the test `t`, then a jump to `far` where `cc` holds; the other side follows. A far side that is
empty or one `exit` is only the jump's target. -/
def brCode (at_ : Nat) (t : List Op) (cc : Cond) (exits : List Nat) (far : List Stmt) (near fcode : Nat → List Op) : List Op :=
  let nAt := at_ + t.length + 3
  let cn := near nAt
  match far with
  | [] => t ++ [.jmpc cc (nAt + cn.length), .nop, .nop] ++ cn
  | [.exit d] => t ++ [.jmpc cc (exits.getD d 0), .nop, .nop] ++ cn
  | _ =>
    let fAt := nAt + cn.length + 3
    let cf := fcode fAt
    t ++ [.jmpc cc fAt, .nop, .nop] ++ cn ++ [.jmp (fAt + cf.length), .nop, .nop] ++ cf

mutual
/-- Code of one statement at `at_`; `exits` are the targets of `exit 0`, `exit 1`, …. -/
def Stmt.codeH (c : HCtx) (at_ : Nat) (exits : List Nat) : Stmt → List Op
  | .assign l rv => assignCode c.al c.imm l rv
  | .store w p v => storeCode c.al w p v
  | .call l (.fn name) args => fnCallCode c.al at_ (c.fnAt name) l args
  | .call l (.foreign g) args => foreignCode c.al g l args
  | .cond o a b => match moveOf c.al (wordTest c.al o) a b with
    | some ops => ops
    | none =>
    if farA a b then
      brCode at_ (testZero c.al o) .ne exits a (fun p => Stmt.codeHL c p exits b) (fun p => Stmt.codeHL c p exits a)
    else brCode at_ (testZero c.al o) .eq exits b (fun p => Stmt.codeHL c p exits a) (fun p => Stmt.codeHL c p exits b)
  | .block b =>
    let n := (Stmt.codeHL c at_ (0 :: exits) b).length
    Stmt.codeHL c at_ ((at_ + n) :: exits) b
  | .loop b =>
    let pre := loopPre c.al (c.inLoop b).al c.imm at_ exits b fun _ => Stmt.codeHL (c.inLoop b) at_ [] b
    if hwSole c.al c.imm b then pre else
    let hAt := at_ + pre.length
    let cb := Stmt.codeHL c hAt (hAt :: exits) b
    pre ++ (cb ++ loopBack hAt (headTest c.al c.imm b) cb)
  | .exit d => [.jmp (exits.getD d 0), .nop, .nop]
  | .ret o => moveCode c.al 0 o ++ [.jmp c.retAt, .nop, .nop]
  | .abort => [.jsrExt panicSym, .nop, .nop, .jmp c.panicAt, .nop, .nop]
def Stmt.codeHL (c : HCtx) (at_ : Nat) (exits : List Nat) : List Stmt → List Op
  | [] => []
  | .assign l rv :: .cond o a b :: r =>
    if c.al.fused.has l then
      let T := pairTest c.al c.imm rv a b
      let cs := match pairMove c.al c.imm rv a b with
        | some ops => ops
        | none => if farA a b then brCode at_ T.1 T.2.1 exits a (fun p => Stmt.codeHL c p exits b) (fun p => Stmt.codeHL c p exits a)
          else brCode at_ T.1 T.2.1 exits b (fun p => Stmt.codeHL c p exits a) (fun p => Stmt.codeHL c p exits b)
      cs ++ Stmt.codeHL c (at_ + cs.length) exits r
    else
      let cs := Stmt.codeH c at_ exits (.assign l rv)
      cs ++ Stmt.codeHL c (at_ + cs.length) exits (.cond o a b :: r)
  | .assign l rv :: .assign q rv' :: r =>
    match c.al.postHd (.assign l rv :: .assign q rv' :: r) with
    | some x =>
      let cs := Stmt.codePost c.al x (.assign l rv)
      cs ++ Stmt.codeHL c (at_ + cs.length) exits r
    | none =>
      let cs := Stmt.codeH c at_ exits (.assign l rv)
      cs ++ Stmt.codeHL c (at_ + cs.length) exits (.assign q rv' :: r)
  | .assign l rv :: .store w p v :: r =>
    match c.al.idxHd (.assign l rv :: .store w p v :: r) with
    | some (h, b, i) =>
      let cs := storeElem c.al h b i v
      cs ++ Stmt.codeHL c (at_ + cs.length) exits r
    | none =>
      let cs := Stmt.codeH c at_ exits (.assign l rv)
      cs ++ Stmt.codeHL c (at_ + cs.length) exits (.store w p v :: r)
  | .store w p v :: .assign q rv' :: r =>
    match c.al.postHd (.store w p v :: .assign q rv' :: r) with
    | some x =>
      let cs := Stmt.codePost c.al x (.store w p v)
      cs ++ Stmt.codeHL c (at_ + cs.length) exits r
    | none =>
      let cs := Stmt.codeH c at_ exits (.store w p v)
      cs ++ Stmt.codeHL c (at_ + cs.length) exits (.assign q rv' :: r)
  | [.assign l rv, .loop b] =>
    let cs := Stmt.codeH c at_ exits (.assign l rv)
    match hwRounds c.al c.imm l rv b with
    | some k =>
      -- a counter that nobody reads doesn't even need its start
      let cs := if c.al.free.has l then [] else cs
      cs ++ loopKnown c.al (c.inLoop b).al c.imm k (at_ + cs.length) exits b fun _ => Stmt.codeHL (c.inLoop b) at_ [] b
    | none => cs ++ Stmt.codeHL c (at_ + cs.length) exits [.loop b]
  | s :: r =>
    let cs := Stmt.codeH c at_ exits s
    cs ++ Stmt.codeHL c (at_ + cs.length) exits r
end

/-- The code of a comparison and the branch behind it. -/
def pairCode (c : HCtx) (at_ : Nat) (exits : List Nat) (rv : Rvalue) (a b : List Stmt) : List Op :=
  let T := pairTest c.al c.imm rv a b
  match pairMove c.al c.imm rv a b with
  | some ops => ops
  | none =>
  if farA a b then brCode at_ T.1 T.2.1 exits a (fun p => Stmt.codeHL c p exits b) (fun p => Stmt.codeHL c p exits a)
  else brCode at_ T.1 T.2.1 exits b (fun p => Stmt.codeHL c p exits a) (fun p => Stmt.codeHL c p exits b)

omit [Vspa.Backend.Outs] in
theorem codeHL_pair {c : HCtx} {l : Nat} (h : c.al.fused.has l = true) (at_ : Nat) (exits : List Nat) (rv : Rvalue)
    (o : Operand) (a b r : List Stmt) :
    Stmt.codeHL c at_ exits (.assign l rv :: .cond o a b :: r) =
      pairCode c at_ exits rv a b ++ Stmt.codeHL c (at_ + (pairCode c at_ exits rv a b).length) exits r := by
  rw [Stmt.codeHL, if_pos h]; rfl

omit [Vspa.Backend.Outs] in
theorem codeHL_cons {c : HCtx} {s : Stmt} {r : List Stmt} (h : fusedHd c.al (s :: r) = false) (at_ : Nat) (exits : List Nat)
    (hk : roundsHd c.al c.imm (s :: r) = none := by rfl) :
    Stmt.codeHL c at_ exits (s :: r) =
      Stmt.codeH c at_ exits s ++ Stmt.codeHL c (at_ + (Stmt.codeH c at_ exits s).length) exits r := by
  rw [Stmt.codeHL.eq_def]
  split
  · cases ‹_ = _›
  · rename_i h'; cases h'
    rw [if_neg (by simpa [fusedHd, cmpHd, Alloc.postHd, Alloc.idxHd] using h)]
  · rename_i h'; cases h'
    rw [show c.al.postHd _ = none by simpa [fusedHd, cmpHd, Alloc.idxHd] using h]
  · rename_i h'; cases h'
    rw [show c.al.idxHd _ = none by simpa [fusedHd, cmpHd, Alloc.postHd] using h]
  · rename_i h'; cases h'
    rw [show c.al.postHd _ = none by simpa [fusedHd, cmpHd, Alloc.idxHd] using h]
  · rename_i h'; cases h'
    rw [show hwRounds c.al c.imm _ _ _ = none from hk]
  · rename_i h'; cases h'; rfl

omit [Vspa.Backend.Outs] in
theorem roundsHd_some {al : Alloc} {imm : Binary → Word → Bool} {ss : List Stmt} {k : Word} (h : roundsHd al imm ss = some k) :
    ∃ l rv b, ss = [.assign l rv, .loop b] ∧ hwRounds al imm l rv b = some k := by
  unfold roundsHd at h
  split at h
  · exact ⟨_, _, _, rfl, h⟩
  · cases h

omit [Vspa.Backend.Outs] in
theorem codeHL_known {c : HCtx} {l : Nat} {rv : Rvalue} {b : List Stmt} {k : Word} (h : hwRounds c.al c.imm l rv b = some k) (at_ : Nat) (exits : List Nat) :
    Stmt.codeHL c at_ exits [.assign l rv, .loop b] = (if c.al.free.has l then [] else Stmt.codeH c at_ exits (.assign l rv)) ++
      loopKnown c.al (c.inLoop b).al c.imm k (at_ + (if c.al.free.has l then [] else Stmt.codeH c at_ exits (.assign l rv)).length) exits b
        fun _ => Stmt.codeHL (c.inLoop b) at_ [] b := by
  rw [Stmt.codeHL]; simp only [h]

/-- The load of such a pair: at `q`, with its sign or without. -/
def steppedLoad (sx : Bool) (w : Width) (q : Nat) : Rvalue := if sx then .elemH true (.loc q) (.const 0#32) else .load w (.loc q)

omit [Vspa.Backend.Outs] in
theorem codePost_load {al : Alloc} {a : A} {l q : Nat} {sx : Bool} {w : Width} (h : sx = true → w = .bits16) :
    Stmt.codePost al a (.assign l (steppedLoad sx w q)) = loadPost al sx w l a := by
  cases sx
  · rfl
  · rw [h rfl]; rfl

omit [Vspa.Backend.Outs] in
theorem steppedLoad_uses (sx : Bool) (w : Width) (q : Nat) : (steppedLoad sx w q).uses = LSet.one q := by
  cases sx
  · rfl
  · show LSet.one q ||| 0 = _
    simp

omit [Vspa.Backend.Outs] in
theorem steppedLoad_eval {sx : Bool} {w : Width} (h : sx = true → w = .bits16) {G : Nat → Bool} {e : Nat → Word} {m : Nat → Half} {q top : Nat} {v : Word}
    (hv : (steppedLoad sx w q).evalG G e m top = some v) : ∃ v0, (Rvalue.load w (.loc q)).evalG G e m top = some v0 ∧ v = withSign sx v0 := by
  cases sx
  · exact ⟨v, hv, rfl⟩
  · rw [h rfl]
    have ha : halfAddr (e q) 0#32 = e q := by simp [halfAddr]
    simp only [steppedLoad, if_true, Rvalue.evalG, Rvalue.eval, Operand.val, ha] at hv ⊢
    split at hv
    · next hg => exact ⟨_, if_pos hg, (Option.some.inj hv).symm⟩
    · cases hv

omit [Vspa.Backend.Outs] in
/-- A pair with a step has this shape. -/
theorem postHd_some {al : Alloc} {ss : List Stmt} {x : A} (h : al.postHd ss = some x) :
    ∃ w s q r, w ≠ .bits8 ∧ ss = s :: .assign q (.binary .add (.loc q) (.const w.step)) :: r ∧ al.home q = .adr x ∧
      ((∃ l sx, (sx = true → w = .bits16) ∧ s = .assign l (steppedLoad sx w q)) ∨ ∃ v, s = .store w (.loc q) v) := by
  have st : ∀ {w : Width} {p : Operand} {q : Nat} {rv : Rvalue}, al.stepOf w p q rv = some x →
      w ≠ .bits8 ∧ p = .loc q ∧ rv = .binary .add (.loc q) (.const w.step) ∧ al.home q = .adr x := by
    intro w p q rv h
    unfold Alloc.stepOf at h
    split at h
    · rename_i hq
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨h1, h2⟩, rfl, hw⟩ := hc
        obtain rfl := Nat.eq_of_beq_eq_true h1
        obtain rfl := Nat.eq_of_beq_eq_true h2
        cases h
        exact ⟨hw, rfl, rfl, hq⟩
      · cases h
    · cases h
  unfold Alloc.postHd at h
  split at h
  · obtain ⟨hw, rfl, rfl, h3⟩ := st h; exact ⟨_, _, _, _, hw, rfl, h3, .inl ⟨_, false, fun h => (Bool.noConfusion h), rfl⟩⟩
  · split at h
    · next h0 => subst h0; obtain ⟨hw, rfl, rfl, h3⟩ := st h; exact ⟨_, _, _, _, hw, rfl, h3, .inl ⟨_, true, fun _ => rfl, rfl⟩⟩
    · cases h
  · obtain ⟨hw, rfl, rfl, h3⟩ := st h; exact ⟨_, _, _, _, hw, rfl, h3, .inr ⟨_, rfl⟩⟩
  · cases h

omit [Vspa.Backend.Outs] in
/-- A store by index has this shape. -/
theorem idxHd_some {al : Alloc} {ss : List Stmt} {y : Bool × Operand × Operand} (h : al.idxHd ss = some y) :
    ∃ q v r, ss = .assign q (.binary (idxOp y.1) y.2.1 y.2.2) :: .store (idxW y.1) (.loc q) v :: r ∧ al.fused.has q = true := by
  unfold Alloc.idxHd at h
  split at h
  · split at h
    · next hc =>
      rw [Bool.and_eq_true] at hc
      obtain rfl := Nat.eq_of_beq_eq_true hc.2
      cases h
      exact ⟨_, _, _, rfl, hc.1⟩
    · cases h
  · split at h
    · next hc =>
      rw [Bool.and_eq_true] at hc
      obtain rfl := Nat.eq_of_beq_eq_true hc.2
      cases h
      exact ⟨_, _, _, rfl, hc.1⟩
    · cases h
  · cases h

omit [Vspa.Backend.Outs] in
theorem codeHL_idx {c : HCtx} {q : Nat} {w : Bool} {b i v : Operand} {r : List Stmt} (h : c.al.fused.has q = true) (at_ : Nat) (exits : List Nat) :
    Stmt.codeHL c at_ exits (.assign q (.binary (idxOp w) b i) :: .store (idxW w) (.loc q) v :: r) =
      storeElem c.al w b i v ++ Stmt.codeHL c (at_ + (storeElem c.al w b i v).length) exits r := by
  rw [Stmt.codeHL]
  cases w <;> simp only [idxOp, idxW, Bool.false_eq_true, if_false, Alloc.idxHd, h, Nat.beq_refl, Bool.and_self, if_true]

omit [Vspa.Backend.Outs] in
theorem codeHL_post {c : HCtx} {s t : Stmt} {r : List Stmt} {x : A} (h : c.al.postHd (s :: t :: r) = some x) (at_ : Nat)
    (exits : List Nat) : Stmt.codeHL c at_ exits (s :: t :: r) =
      Stmt.codePost c.al x s ++ Stmt.codeHL c (at_ + (Stmt.codePost c.al x s).length) exits r := by
  obtain ⟨w, s', q, r', -, he, -, ⟨l, sx, -, rfl⟩ | ⟨v, rfl⟩⟩ := postHd_some h <;> cases he <;> rw [Stmt.codeHL, h]

omit [Vspa.Backend.Outs] in
theorem brCode_len (t : List Op) (cc : Cond) (far : List Stmt) (near fcode near' fcode' : Nat → List Op)
    (hn : ∀ p q, (near p).length = (near' q).length) (hf : ∀ p q, (fcode p).length = (fcode' q).length)
    (at_ at' : Nat) (ex ex' : List Nat) :
    (brCode at_ t cc ex far near fcode).length = (brCode at' t cc ex' far near' fcode').length := by
  unfold brCode
  split
  · simp only [List.length_append]; rw [hn _ (at' + t.length + 3)]; rfl
  · simp only [List.length_append]; rw [hn _ (at' + t.length + 3)]; rfl
  · simp only [List.length_append]
    rw [hn _ (at' + t.length + 3), hf _ (at' + t.length + 3 + (near' (at' + t.length + 3)).length + 3)]; rfl

omit [Vspa.Backend.Outs] in
theorem fusedHd_true {al : Alloc} {s : Stmt} {r : List Stmt} (h : fusedHd al (s :: r) = true) :
    (∃ l rv o a b r', s = .assign l rv ∧ r = .cond o a b :: r' ∧ al.fused.has l = true) ∨
      (∃ x t r', r = t :: r' ∧ al.postHd (s :: t :: r') = some x) ∨
      ∃ q w b i v r', s = .assign q (.binary (idxOp w) b i) ∧ r = .store (idxW w) (.loc q) v :: r' ∧ al.fused.has q = true := by
  rw [fusedHd, Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · unfold cmpHd at h
    split at h
    · rename_i h'; cases h'; exact .inl ⟨_, _, _, _, _, _, rfl, rfl, h⟩
    · cases h
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨_, _, _, _, -, he, -⟩ := postHd_some hx
    cases he
    exact .inr (.inl ⟨x, _, _, rfl, hx⟩)
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨_, _, _, he, hf⟩ := idxHd_some hy
    cases he
    exact .inr (.inr ⟨_, _, _, _, _, _, rfl, rfl, hf⟩)

omit [Vspa.Backend.Outs] in
mutual
/-- The length does not depend on the place or on the targets. -/
theorem Stmt.codeH_len (c c' : HCtx) (ha : c.al = c'.al) (hi : c.imm = c'.imm) (s : Stmt) :
    ∀ (at_ at' : Nat) (ex ex' : List Nat), (Stmt.codeH c at_ ex s).length = (Stmt.codeH c' at' ex' s).length := by
  intro at_ at' ex ex'
  match s with
  | .assign .. => simp only [Stmt.codeH, ha, hi]
  | .store .. => simp only [Stmt.codeH, ha]
  | .call l (.fn name) args => simp [Stmt.codeH, ha, fnCallCode, callOps]
  | .call l (.foreign g) args => simp only [Stmt.codeH, ha]
  | .cond o a b =>
    have h1 := Stmt.codeHL_len c c' ha hi a
    have h2 := Stmt.codeHL_len c c' ha hi b
    simp only [Stmt.codeH, ha]
    split
    · rfl
    split
    · exact brCode_len _ _ _ _ _ _ _ (fun p q => h2 p q _ _) (fun p q => h1 p q _ _) _ _ _ _
    · exact brCode_len _ _ _ _ _ _ _ (fun p q => h1 p q _ _) (fun p q => h2 p q _ _) _ _ _ _
  | .block b => simp only [Stmt.codeH]; exact Stmt.codeHL_len c c' ha hi b _ _ _ _
  | .loop b =>
    have hb := Stmt.codeHL_len c c' ha hi b
    have hal : (c.inLoop b).al = (c'.inLoop b).al := by unfold HCtx.inLoop; rw [ha, hi]; split <;> simp_all
    have him : (c.inLoop b).imm = (c'.inLoop b).imm := by unfold HCtx.inLoop; rw [ha, hi]; split <;> simp_all
    have hb1 := Stmt.codeHL_len (c.inLoop b) (c'.inLoop b) hal him b
    have hp : (loopPre c.al (c.inLoop b).al c.imm at_ ex b fun _ => Stmt.codeHL (c.inLoop b) at_ [] b).length =
        (loopPre c'.al (c'.inLoop b).al c'.imm at' ex' b fun _ => Stmt.codeHL (c'.inLoop b) at' [] b).length := by
      unfold loopPre
      rw [ha, hi, hal]
      split
      · rfl
      · exact hwPre_len _ _ (by rw [List.length_drop, List.length_drop, hb1 at_ at' [] []]) _ _ _ _ _ _ _
    have hq : ∀ p p' cb cb', (loopBack p (headTest c.al c.imm b) cb).length = (loopBack p' (headTest c'.al c'.imm b) cb').length := by
      intro p p' cb cb'; rw [ha, hi]; unfold loopBack; split <;> simp
    have hs : hwSole c.al c.imm b = hwSole c'.al c'.imm b := by rw [ha, hi]
    simp only [Stmt.codeH]
    rw [hs]
    split
    · exact hp
    · rw [List.length_append, List.length_append, List.length_append, List.length_append, hp, hq _ _ _ _, hb _ _ _ _]
  | .exit d => simp [Stmt.codeH]
  | .ret o => simp [Stmt.codeH, ha]
  | .abort => simp [Stmt.codeH]
termination_by sizeOf s
theorem Stmt.codeHL_len (c c' : HCtx) (ha : c.al = c'.al) (hi : c.imm = c'.imm) (ss : List Stmt) :
    ∀ (at_ at' : Nat) (ex ex' : List Nat), (Stmt.codeHL c at_ ex ss).length = (Stmt.codeHL c' at' ex' ss).length := by
  intro at_ at' ex ex'
  match ss with
  | [] => simp [Stmt.codeHL]
  | s :: r =>
    cases hk : roundsHd c.al c.imm (s :: r) with
    | some k =>
      obtain ⟨l, rv, b, he, h⟩ := roundsHd_some hk
      cases he
      have hal : (c.inLoop b).al = (c'.inLoop b).al := by unfold HCtx.inLoop; rw [ha, hi]; split <;> simp_all
      have him : (c.inLoop b).imm = (c'.inLoop b).imm := by unfold HCtx.inLoop; rw [ha, hi]; split <;> simp_all
      have hb1 := Stmt.codeHL_len (c.inLoop b) (c'.inLoop b) hal him b
      rw [codeHL_known h, codeHL_known (by rw [← ha, ← hi]; exact h), List.length_append, List.length_append,
        show (if c.al.free.has l then [] else Stmt.codeH c at_ ex (.assign l rv)).length =
          (if c'.al.free.has l then [] else Stmt.codeH c' at' ex' (.assign l rv)).length by simp only [Stmt.codeH, ha, hi]]
      congr 1
      unfold loopKnown
      rw [ha, hi, hal]
      split
      · rfl
      · simp only [hwKnown, List.length_append, List.length_cons, List.length_nil, List.length_drop, hb1 at_ at' [] []]
    | none =>
    by_cases h : fusedHd c.al (s :: r) = false
    · rw [codeHL_cons h _ _ hk, codeHL_cons (ha ▸ h) _ _ (by rw [← ha, ← hi]; exact hk), List.length_append, List.length_append, Stmt.codeH_len c c' ha hi s at_ at' ex ex',
        Stmt.codeHL_len c c' ha hi r _ (at' + (Stmt.codeH c' at' ex' s).length) ex ex']
    rcases fusedHd_true (by simpa using h) with ⟨l, rv, o, a, b, r', rfl, rfl, -⟩ | ⟨x, t, r', rfl, hx⟩ | ⟨q, w, b, i, v, r', rfl, rfl, hx⟩
    rotate_left 2
    · rw [codeHL_idx hx, codeHL_idx (ha ▸ hx), List.length_append, List.length_append, ha,
        Stmt.codeHL_len c c' ha hi r' _ (at' + (storeElem c'.al w b i v).length) ex ex']
    rotate_left
    · rw [codeHL_post hx, codeHL_post (ha ▸ hx), List.length_append, List.length_append, ha,
        Stmt.codeHL_len c c' ha hi r' _ (at' + (Stmt.codePost c'.al x s).length) ex ex']
    have h1 := Stmt.codeHL_len c c' ha hi a
    have h2 := Stmt.codeHL_len c c' ha hi b
    have h3 := Stmt.codeHL_len c c' ha hi r'
    have h4 := Stmt.codeHL_len c c' ha hi (.cond o a b :: r')
    rw [Stmt.codeHL, Stmt.codeHL]
    simp only [ha, hi]
    split
    · have : ∀ (cs cs' : List Op), cs.length = cs'.length → (cs ++ Stmt.codeHL c (at_ + cs.length) ex r').length =
          (cs' ++ Stmt.codeHL c' (at' + cs'.length) ex' r').length := fun cs cs' h => by
        rw [List.length_append, List.length_append, h, h3 _ (at' + cs'.length) ex ex']
      apply this
      split
      · rfl
      split
      · exact brCode_len _ _ _ _ _ _ _ (fun p q => h2 p q _ _) (fun p q => h1 p q _ _) _ _ _ _
      · exact brCode_len _ _ _ _ _ _ _ (fun p q => h1 p q _ _) (fun p q => h2 p q _ _) _ _ _ _
    · have h5 : (Stmt.codeH c at_ ex (.assign l rv)).length = (Stmt.codeH c' at' ex' (.assign l rv)).length := by
        simp only [Stmt.codeH, ha, hi]
      have := h4 (at_ + (Stmt.codeH c at_ ex (.assign l rv)).length) (at' + (Stmt.codeH c' at' ex' (.assign l rv)).length) ex ex'
      rw [List.length_append, List.length_append]; omega
termination_by sizeOf ss
end

/-! ## The fragment -/

/-- As `okC`, and the address of a local where `arr` allows it (the function's frame then has a known
address: `FrameAt.top`). -/
def Rvalue.okA (arr : Bool) (n : Nat) : Rvalue → Bool
  | .addrOf l => arr && decide (l < n)
  | .load _ p => p.ok n
  | .elem b i | .elemH _ b i => b.ok n && i.ok n
  | rv => rv.okR n

mutual
def Stmt.okH (ar : String → Option Nat) (arr : Bool) (n : Nat) : Stmt → Bool
  | .assign l rv => decide (l < n) && rv.okA arr n
  | .cond o a b => o.ok n && Stmt.okHL ar arr n a && Stmt.okHL ar arr n b
  | .block b => Stmt.okHL ar arr n b
  | .loop b => Stmt.okHL ar arr n b
  | .exit _ => true
  | .ret o => o.ok n
  | .store _ p v => p.ok n && v.ok n
  | .call l (.fn name) args => decide (l < n) &&
      (match ar name with
        | some p => decide (p ≤ args.length) && decide (args.length ≤ 6 ∨ args.length = p)
        | none => false) && args.all (·.ok n)
  | .call l (.foreign g) args => decide (l < n) && args.all (·.ok n) &&
      decide (args.length = g.kinds.length) && decide ((intArgs g.kinds args).length ≤ 6) &&
      decide ((ptrArgs g.kinds args).length ≤ 10)
  | .abort => true
def Stmt.okHL (ar : String → Option Nat) (arr : Bool) (n : Nat) : List Stmt → Bool
  | [] => true
  | s :: r => Stmt.okH ar arr n s && Stmt.okHL ar arr n r
end

/-- Every local of `S` is below `n`. -/
def Below (n : Nat) (S : LSet) : Prop := ∀ i, S.has i = true → i < n

omit [Vspa.Backend.Outs] in
theorem Below.zero (n : Nat) : Below n 0 := fun i h => by rw [LSet.not_has_zero] at h; cases h
omit [Vspa.Backend.Outs] in
theorem Below.or {n : Nat} {S T : LSet} (h1 : Below n S) (h2 : Below n T) : Below n (S ||| T) := fun i h => by
  rw [LSet.has_or, Bool.or_eq_true] at h; exact h.elim (h1 i) (h2 i)
omit [Vspa.Backend.Outs] in
theorem Below.del {n : Nat} {S : LSet} (h : Below n S) (T : LSet) : Below n (S.del T) := fun i hi => by
  rw [LSet.has_del, Bool.and_eq_true] at hi; exact h i hi.1

omit [Vspa.Backend.Outs] in
theorem Operand.uses_below {n : Nat} {o : Operand} (h : o.ok n = true) : Below n o.uses := by
  cases o with
  | loc i =>
    intro j hj
    simp only [Operand.uses, LSet.has_one, decide_eq_true_eq] at hj
    subst hj; simpa [Operand.ok] using h
  | const v => exact Below.zero n

omit [Vspa.Backend.Outs] in
theorem usesL_below {n : Nat} : ∀ {os : List Operand}, os.all (·.ok n) = true → Below n (usesL os)
  | [], _ => Below.zero n
  | o :: os, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact (Operand.uses_below h.1).or (usesL_below h.2)

omit [Vspa.Backend.Outs] in
mutual
theorem noAddr_okH {ar : String → Option Nat} {n : Nat} : ∀ (s : Stmt), Stmt.okH ar false n s = true → s.takesAddr = false
  | .assign _ rv, h => by cases rv <;> first | rfl | simp [Stmt.okH, Rvalue.okA] at h
  | .cond _ a b, h => by
    simp only [Stmt.okH, Bool.and_eq_true] at h
    simp only [Stmt.takesAddr, noAddr_of_okH h.1.2, noAddr_of_okH h.2, Bool.or_self]
  | .block _, h => by simp only [Stmt.okH] at h; simp only [Stmt.takesAddr, noAddr_of_okH h]
  | .loop _, h => by simp only [Stmt.okH] at h; simp only [Stmt.takesAddr, noAddr_of_okH h]
  | .store .., _ | .call .., _ | .exit _, _ | .ret _, _ | .abort, _ => rfl
/-- Without `arr` the check takes no local's address. -/
theorem noAddr_of_okH {ar : String → Option Nat} {n : Nat} : ∀ {ss : List Stmt}, Stmt.okHL ar false n ss = true → Stmt.takesAddrL ss = false
  | [], _ => rfl
  | s :: r, h => by
    simp only [Stmt.okHL, Bool.and_eq_true] at h
    simp only [Stmt.takesAddrL, noAddr_okH s h.1, noAddr_of_okH h.2, Bool.or_self]
end

omit [Vspa.Backend.Outs] in
theorem Rvalue.uses_below {arr : Bool} {n : Nat} {rv : Rvalue} (h : rv.okA arr n = true) : Below n rv.uses := by
  cases rv with
  | use o => exact Operand.uses_below (by simpa [Rvalue.okA, Rvalue.okR, Rvalue.ok] using h)
  | unary op o => exact Operand.uses_below (by simpa [Rvalue.okA, Rvalue.okR, Rvalue.ok] using h)
  | binary op a b =>
    have h : a.ok n = true ∧ b.ok n = true := by simpa [Rvalue.okA, Rvalue.okR, Rvalue.ok] using h
    exact (Operand.uses_below h.1).or (Operand.uses_below h.2)
  | elem a b =>
    have h : a.ok n = true ∧ b.ok n = true := by simpa [Rvalue.okA] using h
    exact (Operand.uses_below h.1).or (Operand.uses_below h.2)
  | elemH x a b =>
    have h : a.ok n = true ∧ b.ok n = true := by simpa [Rvalue.okA] using h
    exact (Operand.uses_below h.1).or (Operand.uses_below h.2)
  | load w p =>
    refine Operand.uses_below (o := p) ?_
    simpa [Rvalue.okA] using h
  | addrOf l => exact Below.zero n

omit [Vspa.Backend.Outs] in
mutual
theorem Stmt.live_below {ar : String → Option Nat} {arr : Bool} {n : Nat} (dead : LSet) : ∀ (s : Stmt) (ex : List LSet) (out : LSet),
    Stmt.okH ar arr n s = true → (∀ d, Below n (ex.getD d 0)) → Below n out → Below n (Stmt.live dead ex out s)
  | .assign l rv, ex, out, h, _, ho => by
    simp only [Stmt.okH, Bool.and_eq_true] at h
    rw [Stmt.live]; split
    · exact ho
    · exact (ho.del _).or (Rvalue.uses_below h.2)
  | .store w p v, ex, out, h, _, ho => by
    simp only [Stmt.okH, Bool.and_eq_true] at h
    rw [Stmt.live]; exact ho.or ((Operand.uses_below h.1).or (Operand.uses_below h.2))
  | .call l f args, ex, out, h, _, ho => by
    have h : args.all (·.ok n) = true := by
      cases f <;> simp only [Stmt.okH, Bool.and_eq_true] at h
      · exact h.2
      · exact h.1.1.1.2
    rw [Stmt.live]
    refine Below.or ?_ (usesL_below h)
    split
    · exact ho.del _
    · exact ho
  | .cond o a b, ex, out, h, hx, ho => by
    simp only [Stmt.okH, Bool.and_eq_true] at h
    rw [Stmt.live]
    exact (Operand.uses_below h.1.1).or ((Stmt.liveL_below dead a ex out h.1.2 hx ho).or (Stmt.liveL_below dead b ex out h.2 hx ho))
  | .block b, ex, out, h, hx, ho => by
    simp only [Stmt.okH] at h
    rw [Stmt.live]
    exact Stmt.liveL_below dead b _ out h (fun d => by
      cases d with
      | zero => exact ho
      | succ d => exact hx d) ho
  | .loop b, ex, out, h, hx, _ => by
    simp only [Stmt.okH] at h
    rw [Stmt.live, loopHead]
    exact Stmt.liveL_below dead b _ 0 h (fun d => by
      cases d with
      | zero => exact Below.zero n
      | succ d => exact hx d) (Below.zero n)
  | .exit d, ex, out, _, hx, _ => by rw [Stmt.live]; exact hx d
  | .ret o, ex, out, h, _, _ => by simp only [Stmt.okH] at h; rw [Stmt.live]; exact Operand.uses_below h
  | .abort, ex, out, _, _, _ => by rw [Stmt.live]; exact Below.zero n
theorem Stmt.liveL_below {ar : String → Option Nat} {arr : Bool} {n : Nat} (dead : LSet) : ∀ (ss : List Stmt) (ex : List LSet) (out : LSet),
    Stmt.okHL ar arr n ss = true → (∀ d, Below n (ex.getD d 0)) → Below n out → Below n (Stmt.liveL dead ex out ss)
  | [], _, _, _, _, ho => by rw [Stmt.liveL]; exact ho
  | s :: r, ex, out, h, hx, ho => by
    simp only [Stmt.okHL, Bool.and_eq_true] at h
    rw [Stmt.liveL]
    exact Stmt.live_below dead s ex _ h.1 hx (Stmt.liveL_below dead r ex out h.2 hx ho)
end

omit [Vspa.Backend.Outs] in
/-- Without comparisons kept in the flags the check goes statement by statement. -/
theorem okL_cons {al : Alloc} {s : Stmt} {r : List Stmt} (hf : fusedHd al (s :: r) = false) (ex : List LSet) (out : LSet) :
    al.okL ex out (s :: r) = (al.okS ex (Stmt.liveL al.dead ex out r) s && al.okL ex out r) := by
  rw [Alloc.okL.eq_def]
  split
  · cases ‹_ = _›
  · rename_i l rv o a b r' h
    cases h
    rw [if_neg (by simpa [fusedHd, cmpHd, Alloc.postHd, Alloc.idxHd] using hf)]
    conv => rhs; rw [okL_tail]
  · rename_i l rv q rv' r' h
    cases h
    have hn : al.postHd (.assign l rv :: .assign q rv' :: r') = none := by simpa [fusedHd, cmpHd, Alloc.idxHd] using hf
    simp only [hn, Option.isSome_none, Bool.false_eq_true, if_false]
  · rename_i l rv w p v r' h
    cases h
    have hn : al.idxHd (.assign l rv :: .store w p v :: r') = none := by simpa [fusedHd, cmpHd, Alloc.postHd] using hf
    simp only [hn]
  · rename_i w p v q rv' r' h
    cases h
    have hn : al.postHd (.store w p v :: .assign q rv' :: r') = none := by simpa [fusedHd, cmpHd, Alloc.idxHd] using hf
    simp only [hn, Option.isSome_none, Bool.false_eq_true, if_false]
  · rename_i h; cases h; rfl
where
  okL_tail : ∀ {o a b r'}, al.okL ex out (.cond o a b :: r') =
      (al.okS ex (Stmt.liveL al.dead ex out r') (.cond o a b) && al.okL ex out r') := by
    intro o a b r'; rw [Alloc.okL] <;> (intros; contradiction)

/-! ## Straight code -/

omit [Vspa.Backend.Outs] in
theorem rvCode_straight (al : Alloc) (imm : Binary → Word → Bool) (d : G) (rv : Rvalue) :
    ∀ op ∈ rvCode al imm d rv, op.straight := by
  have hs := fun t o op h => (srcCode_in al t o op h).1
  cases rv with
  | use o =>
    intro op h
    rcases List.mem_append.mp h with h | h
    · exact hs _ _ _ h
    · split at h
      · cases h
      · cases List.mem_singleton.mp h; rfl
  | unary op' o =>
    intro op h
    rcases List.mem_append.mp h with h | h
    · exact hs _ _ _ h
    · exact (selUnary_in op' _ _ d ta op h).1
  | binary op' a b => exact binCode_straight al imm d op' a b
  | load w p =>
    intro op h
    simp only [rvCode] at h
    split at h
    · unfold ldAt at h; split at h <;> revert op <;> simp [nops, Op.straight]
    rcases List.mem_append.mp h with h | h
    · exact hs _ _ _ h
    · exact (selLoad_in w _ _ _ ta op h).1
  | elem b i =>
    have tail : ∀ x, ∀ op ∈ elemLd al d x i, op.straight := fun x op h => by
      unfold elemLd at h
      split at h
      · revert op; simp [nops, Op.straight]
      rcases List.mem_append.mp h with h | h
      · exact hs _ _ _ h
      · rcases List.mem_cons.mp h with rfl | h
        · rfl
        · cases (List.mem_replicate.mp h).2; rfl
    intro op h
    simp only [rvCode] at h
    split at h
    · exact tail _ op h
    rcases List.mem_append.mp h with h | h
    · exact hs _ _ _ h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · rfl
      · cases List.mem_singleton.mp h; rfl
    · exact tail _ op h
  | elemH x' b i =>
    have tail : ∀ x, ∀ op ∈ elemLdH al x' d x i, op.straight := fun x op h => by
      unfold elemLdH at h
      split at h
      · revert op; cases x' <;> simp [nops, Op.straight]
      rcases List.mem_append.mp h with h | h
      · exact hs _ _ _ h
      · rcases List.mem_cons.mp h with rfl | h
        · cases x' <;> rfl
        · cases (List.mem_replicate.mp h).2; rfl
    intro op h
    simp only [rvCode] at h
    split at h
    · exact tail _ op h
    rcases List.mem_append.mp h with h | h
    · exact hs _ _ _ h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · rfl
      · cases List.mem_singleton.mp h; rfl
    · exact tail _ op h
  | addrOf l => simp [rvCode, addrCode, Op.straight]

omit [Vspa.Backend.Outs] in
theorem assignCode_straight (al : Alloc) (imm : Binary → Word → Bool) (l : Nat) (rv : Rvalue) :
    ∀ op ∈ assignCode al imm l rv, op.straight := by
  have back : ∀ (L : List Op) x, (∀ op ∈ L, op.straight) → ∀ op ∈ L ++ [.stSp (2 * (l + 2)) x], op.straight := by
    intro L x hL op h
    rcases List.mem_append.mp h with h | h
    · exact hL op h
    · cases List.mem_singleton.mp h; rfl
  unfold assignCode
  split
  · exact rvCode_straight _ _ _ _
  · split
    · exact back _ _ fun op h => (srcCode_in al _ _ op h).1
    · exact back _ _ (rvCode_straight _ _ _ _)
  · intro op h
    rcases List.mem_append.mp h with h | h
    · exact rvCode_straight _ _ _ _ op h
    · rcases List.mem_cons.mp h with rfl | h
      · rfl
      · cases List.mem_singleton.mp h; rfl
  · intro op h; cases h

omit [Vspa.Backend.Outs] in
theorem storeCode_straight (al : Alloc) (w : Width) (p v : Operand) : ∀ op ∈ storeCode al w p v, op.straight := by
  have hs : ∀ t o, ∀ op ∈ srcCode al t o, op.straight := fun t o op h => (srcCode_in al t o op h).1
  have two : ∀ (L : List Op), (∀ op ∈ L, op.straight) → ∀ op ∈ srcCode al scr0 p ++ (srcCode al scr1 v ++ L), op.straight := fun L hL op h => by
    rcases List.mem_append.mp h with h | h
    · exact hs _ _ _ h
    · rcases List.mem_append.mp h with h | h
      · exact hs _ _ _ h
      · exact hL op h
  cases w with
  | bits8 =>
    intro op h
    simp only [storeCode, List.mem_append] at h
    rcases h with h | h | h | h
    · exact hs _ _ _ h
    · revert op; simp [byteAddr, Op.straight]
    · exact hs _ _ _ h
    · revert op; simp [byteMerge, nops, Op.straight]
  | _ =>
    simp only [storeCode]
    split
    · intro op h
      rcases List.mem_append.mp h with h | h
      · exact hs _ _ _ h
      · cases List.mem_singleton.mp h; rfl
    · exact two _ (by simp [selStore, selAddress, Op.straight])

omit [Vspa.Backend.Outs] in
theorem testZero_straight (al : Alloc) (o : Operand) : ∀ op ∈ testZero al o, op.straight := by
  intro op h
  rcases List.mem_append.mp h with h | h
  · exact (srcCode_in al _ _ op h).1
  · have : ∀ op ∈ [Op.cmpi (srcReg al scr0 o) 0#32, .nop], op.straight := by simp [Op.straight]
    exact this op h

omit [Vspa.Backend.Outs] in
theorem moveCode_straight (al : Alloc) (d : G) (o : Operand) : ∀ op ∈ moveCode al d o, op.straight :=
  rvCode_straight al (fun _ _ => false) d (.use o)

omit [Vspa.Backend.Outs] in
/-- What `evalG` gives does not depend on the frame's address, but for `addrOf`. -/
theorem evalG_top {Gd : Nat → Bool} {e : Nat → Word} {m : Nat → Half} {top top' n : Nat} {rv : Rvalue}
    (h : rv.okA false n = true) : rv.evalG Gd e m top = rv.evalG Gd e m top' := by
  cases rv with
  | addrOf l => simp [Rvalue.okA] at h
  | load w p => cases w <;> rfl
  | _ => rfl

omit [Vspa.Backend.Outs] in
theorem okH_of_okA {arr : Bool} {n : Nat} {rv : Rvalue} (h : rv.okA arr n = true) : rv.okH n = true := by
  cases rv <;> simp_all [Rvalue.okA, Rvalue.okH]

/-! ## The claim -/

section
variable (P : Program) (prog : Array Op) (ks : List (String × (St → St)))
  (ar : String → Option Nat) (chk : String → Bool) (need : String → Nat) (ovf : Pan)
  (Gd : Nat → Bool) (lim : Word) (c : HCtx) (arr : Bool) (n : Nat) (sp : Word) (top : Nat)

/-- What holds of a function's frame throughout its body. -/
structure FrameAt : Prop where
  fits : Fits sp n
  room : Room lim sp 0
  low : spMax ≤ sp.toNat
  even : sp.toNat % 2 = 0
  /-- No store of the program reaches a local's frame word. Words of stack arrays belong to no local with
  the home `frame`. -/
  apart : ∀ h, Gd h = true → ∀ i, i < n → c.al.home i = .frame → h - h % 2 ≠ slotH sp i - slotH sp i % 2
  /-- Nor the free stack. -/
  out : ∀ h, Gd h = true → h < sp.toNat ∨ lim.toNat ≤ h
  top : arr = true → top = 2 * sp.toNat
  /-- Where an address lives halved: the program touches the data memory only, so a step loses nothing. -/
  half : ∀ l x, c.al.home l = .adr x → InData Gd

/-- What a called function relies on at its entry: `Gd` is off the free stack, the arguments are in place, and with arrays in the
program `top` is its frame's address. -/
def CalledT (Gd : Nat → Bool) (lim : Word) (arr : Bool) (g : Fn) (t0 : Nat) (s : St) (top : Nat) (e : Nat → Word) : Prop :=
  GdOut Gd lim s ∧ ArgsAt g s e ∧ top = t0 ∧ (arr = true → t0 = 2 * (s.sp.toNat + g.frame.size))

/-- **A called function, for the guard `Gd` of its caller**: its body runs with the words of its own stack arrays too, wherever its
frame is; what the caller sees changed is `Gd`. -/
def FnFam (P : Program) (prog : Array Op) (ks : List (String × (St → St))) (chk : String → Bool) (need : String → Nat) (o : Pan)
    (Gd : Nat → Bool) (lim : Word) (F : Nat) (arr : Bool) (g : Fn) (f : Nat) : Prop :=
  (Stmt.takesAddrL g.body = true → arr = true) ∧
  ∀ t0, FnRunA P prog ks chk need o (plus Gd (g.arrAt t0)) Gd lim F g (CalledT Gd lim arr g t0) f

/-- A function without stack arrays, from what it does for `Gd` alone. -/
theorem FnFam.of_plain {P : Program} {prog : Array Op} {ks : List (String × (St → St))} {chk : String → Bool} {need : String → Nat} {o : Pan}
    {Gd : Nat → Bool} {lim : Word} {F : Nat} {arr : Bool} {g : Fn} {f : Nat} (ha : Stmt.takesAddrL g.body = false)
    (h : FnRunP P prog ks chk need o Gd lim F g (Called Gd lim g) f) : FnFam P prog ks chk need o Gd lim F arr g f :=
  ⟨fun h' => (by rw [ha] at h'; cases h'), fun t0 => by
    rw [plus_plain (Fn.arrAt_plain ha t0)]
    exact fun s top e m r e1 m1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hE => h s top e m r e1 m1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ⟨hE.1, hE.2.1⟩⟩

omit [Vspa.Backend.Outs] in
/-- The callee's run, from a memory that is the machine's `μ` where the callee may look. -/
theorem called_on {arr : Bool} {Gd A : Nat → Bool} {run : (Nat → Half) → Option (Res × (Nat → Word) × (Nat → Half))} {m μ : Nat → Half}
    {x : Res × (Nat → Word) × (Nat → Half)} (h : called arr Gd run m = some x) (hA : arr = false → ∀ h, A h = false)
    (hlow : ∀ h, A h = true → h < 2 ^ 31) (hAg : ∀ h, Gd h = true → μ h = m h) :
    ∃ m0 e1 m1, run m0 = some (x.1, e1, m1) ∧ (∀ h, plus Gd A h = true → μ h = m0 h) ∧ ∀ h, Gd h = true → m1 h = x.2.2 h := by
  obtain ⟨h1, h2⟩ := called_some.mp h
  cases ha : arr with
  | false =>
    refine ⟨m, x.2.1, x.2.2, h1, fun h hh => hAg h ?_, fun _ _ => rfl⟩
    simpa only [plus, hA ha h, Bool.or_false] using hh
  | true =>
    have hm : ∀ h, Gd h = true ∨ 2 ^ 31 ≤ h → (if h < 2 ^ 31 then μ h else m h) = m h := fun h hh => by
      split
      · exact hAg h (hh.resolve_right (by omega))
      · rfl
    obtain ⟨e1, m1, h3, h4⟩ := h2 ha (fun h => if h < 2 ^ 31 then μ h else m h) hm
    refine ⟨_, e1, m1, h3, fun h hh => ?_, fun h hh => h4 h (hm h (.inl hh))⟩
    split
    · rfl
    · simp only [plus, Bool.or_eq_true] at hh
      exact hAg h (hh.resolve_right fun q => absurd (hlow h q) ‹_›)

/-- The state at a place where the locals of `S` are live: they have their values in their homes, memory
agrees on `Gd`, nothing is in flight. -/
structure AtH (S : LSet) (e : Nat → Word) (m : Nat → Half) (s : St) : Prop where
  sp : s.sp = sp
  quiet : s.Quiet
  jump : s.jump = none
  trap : s.trap = false
  holds : HoldsAt c.al S e s
  agree : ∀ h, Gd h = true → s.mem h = m h

/-- What a part of the body leaves alone (`cl`: it makes calls): registers that are no home, and memory
below `sp` but for `Gd` and the words of locals that live in the frame. -/
structure KeepH (cl : Bool) (s t : St) : Prop where
  rs : t.rs = s.rs
  a : ∀ x : A, 12 ≤ x.val → t.a x = s.a x
  g : ∀ j : G, (8 ≤ j.val ∨ (j.val = 7 ∧ cl = false)) → (∀ l, c.al.home l ≠ .reg j) → t.g j = s.g j
  mem : ∀ h, (ovf.at sp.toNat).Kept h → Gd h = false →
    (∀ i, i < n → c.al.home i = .frame → h - h % 2 ≠ slotH sp i - slotH sp i % 2) → t.mem h = s.mem h

/-- What a panic inside the body needs of the frame: `ovf.free` has no homes, and `ovf.base` lies below the frame. -/
structure PanAt : Prop where
  exit : c.panicAt = ovf.exit
  free : ∀ j, ovf.free j → ∀ l, c.al.home l ≠ .reg j
  low : ovf.base ≤ sp.toNat
  hi : lim.toNat ≤ ovf.hi
  top : sp.toNat ≤ ovf.hi
  slot : ∀ h, ovf.Out h → ∀ i, i < n → c.al.home i = .frame → h - h % 2 ≠ slotH sp i - slotH sp i % 2

/-- How a part of the body ends. -/
def EndH (cl : Bool) (at_ len : Nat) (exits : List Nat) (ex : List LSet) (out : LSet) (r : Res) (e' : Nat → Word)
    (m' : Nat → Half) (s : St) : Prop :=
  PanRun prog ks Gd ovf s ∨ ∃ t, StepsIn (ovf.In Gd) ovf.hid prog ks s t ∧ AtH Gd c sp (endLive ex out r) e' m' t ∧ KeepH ovf Gd c n sp cl s t ∧
    t.pc = endPc at_ len c.retAt exits r ∧ endVal r t

/-- The claim for one statement list at one fuel. -/
def HS (f : Nat) (ss : List Stmt) : Prop :=
  ∀ (e : Nat → Word) (m : Nat → Half) (r : Res) (e' : Nat → Word) (m' : Nat → Half) (at_ : Nat) (exits : List Nat)
    (ex : List LSet) (out : LSet) (s : St),
    execG Gd P f top ss e m = some (r, e', m') → (r = .abort → ovf.full) → Stmt.okHL ar arr n ss = true →
    c.al.okL ex out ss = true → (∀ d, Below n (ex.getD d 0)) → Below n out →
    Placed prog at_ (Stmt.codeHL c at_ exits ss) → s.pc = at_ → CallRoom Gd ovf.hid ks chk need lim sp ss →
    AtH Gd c sp (Stmt.liveL c.al.dead ex out ss) e m s →
    EndH prog ks ovf Gd c n sp (Stmt.callsL ss) at_ (Stmt.codeHL c at_ exits ss).length exits ex out r e' m' s

def HSim (f : Nat) : Prop := (ovf.full → PanAt ovf lim c n sp) ∧ ∀ ss, HS P prog ks ar chk need ovf Gd lim c arr n sp top f ss

end

section
variable {P : Program} {prog : Array Op} {ks : List (String × (St → St))}
  {ar : String → Option Nat} {chk : String → Bool} {need : String → Nat} {ovf : Pan}
  {Gd : Nat → Bool} {lim : Word} {c : HCtx} {arr : Bool} {n : Nat} {sp : Word} {top : Nat}

omit [Vspa.Backend.Outs] in
theorem AtH.mono {S T : LSet} {e : Nat → Word} {m : Nat → Half} {s : St} (h : AtH Gd c sp T e m s)
    (hs : ∀ i, S.has i = true → T.has i = true) : AtH Gd c sp S e m s :=
  ⟨h.sp, h.quiet, h.jump, h.trap, fun i hi => h.holds i (hs i hi), h.agree⟩

omit [Vspa.Backend.Outs] in
theorem AtH.pc {S : LSet} {e : Nat → Word} {m : Nat → Half} {s : St} (h : AtH Gd c sp S e m s) (p : Nat) :
    AtH Gd c sp S e m { s with pc := p } := ⟨h.sp, h.quiet, h.jump, h.trap, h.holds, h.agree⟩

omit [Vspa.Backend.Outs] in
theorem KeepH.refl (cl : Bool) (s : St) : KeepH ovf Gd c n sp cl s s :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

omit [Vspa.Backend.Outs] in
theorem KeepH.trans {c1 c2 cl : Bool} {s t u : St} (h1 : KeepH ovf Gd c n sp c1 s t) (h2 : KeepH ovf Gd c n sp c2 t u)
    (hc : cl = false → c1 = false ∧ c2 = false) : KeepH ovf Gd c n sp cl s u :=
  ⟨h2.rs.trans h1.rs, fun x hx => (h2.a x hx).trans (h1.a x hx),
    fun j hj hl => (h2.g j (hj.imp id fun h => ⟨h.1, (hc h.2).2⟩) hl).trans (h1.g j (hj.imp id fun h => ⟨h.1, (hc h.2).1⟩) hl),
    fun h a b d => (h2.mem h a b d).trans (h1.mem h a b d)⟩

omit [Vspa.Backend.Outs] in
theorem KeepH.pc {cl : Bool} {s t : St} (h : KeepH ovf Gd c n sp cl s t) (p : Nat) : KeepH ovf Gd c n sp cl s { t with pc := p } :=
  ⟨h.rs, h.a, h.g, h.mem⟩

omit [Vspa.Backend.Outs] in
theorem KeepH.mono' {c1 cl : Bool} {s t : St} (h : KeepH ovf Gd c n sp c1 s t) (hc : cl = false → c1 = false) :
    KeepH ovf Gd c n sp cl s t := ⟨h.rs, h.a, fun j hj => h.g j (hj.imp id fun q => ⟨q.1, hc q.2⟩), h.mem⟩

omit [Vspa.Backend.Outs] in
theorem KeepH.mono {cl : Bool} {s t : St} (h : KeepH ovf Gd c n sp false s t) : KeepH ovf Gd c n sp cl s t := h.mono' fun _ => rfl

omit [Vspa.Backend.Outs] in
theorem KeepH.keep8 {cl : Bool} {s t : St} (h : KeepH ovf Gd c n sp cl s t) (hp : PanAt ovf lim c n sp) : Keep8 ovf Gd s t :=
  ⟨h.rs, fun j q => h.g j (.inl (ovf.free8 j q)) (hp.free j q), fun x hx hg => h.mem x (hx.low (o := ovf) hp.low) hg (hp.slot x hx.2)⟩

omit [Vspa.Backend.Outs] in
/-- What a part of the body leaves alone, as the region of `StepsIn`. -/
theorem KeepH.same {cl : Bool} {s t : St} (h : KeepH ovf.own Gd c n sp cl s t) (hpn : ovf.full → PanAt ovf lim c n sp) :
    SameOut (ovf.In Gd) s.mem t.mem :=
  Pan.In.same fun f x hx => (h.keep8 (ovf := ovf.own) (let p := hpn f; ⟨p.exit, p.free, p.low, p.hi, p.top, p.slot⟩)).mem x ⟨fun _ => id, hx⟩

theorem EndH.pre {cl c1 c2 : Bool} {at_ len : Nat} {exits : List Nat} {ex : List LSet} {out : LSet} {r : Res}
    {e' : Nat → Word} {m' : Nat → Half} {s t : St} (hpn : ovf.full → PanAt ovf lim c n sp) (hr : StepsIn (ovf.In Gd) ovf.hid prog ks s t) (hk : KeepH ovf Gd c n sp c1 s t)
    (h : EndH prog ks ovf Gd c n sp c2 at_ len exits ex out r e' m' t) (hc : cl = false → c1 = false ∧ c2 = false) :
    EndH prog ks ovf Gd c n sp cl at_ len exits ex out r e' m' s := by
  rcases h with h | ⟨u, h1, h2, h3, h4, h5⟩
  · exact .inl (PanRun.preS hr (fun q => hk.keep8 (hpn q)) h)
  · exact .inr ⟨u, hr.trans h1, h2, hk.trans h3 hc, h4, h5⟩

variable (P prog ks ar chk need ovf Gd lim c arr n sp) in
/-- `full` is a first part with the code `cst`, then `rest`; what the proof needs to go on with `rest`. -/
structure Head (at_ : Nat) (exits : List Nat) (ex : List LSet) (out : LSet) (full rest : List Stmt) (cst : List Op) (cl : Bool) : Prop where
  code : Stmt.codeHL c at_ exits full = cst ++ Stmt.codeHL c (at_ + cst.length) exits rest
  calls : Stmt.callsL full = (cl || Stmt.callsL rest)
  ok : Stmt.okHL ar arr n rest = true
  ck : c.al.okL ex out rest = true
  placed : Placed prog at_ (Stmt.codeHL c at_ exits full)
  room : CallRoom Gd ovf.hid ks chk need lim sp rest

theorem Head.of {at_ : Nat} {exits : List Nat} {ex : List LSet} {out : LSet} {st : Stmt} {rest : List Stmt}
    (hnf : fusedHd c.al (st :: rest) = false)
    (hok : Stmt.okHL ar arr n (st :: rest) = true) (hck : c.al.okL ex out (st :: rest) = true)
    (hP : Placed prog at_ (Stmt.codeHL c at_ exits (st :: rest))) (hcr : CallRoom Gd ovf.hid ks chk need lim sp (st :: rest))
    (hk : roundsHd c.al c.imm (st :: rest) = none := by rfl) :
    Head prog ks ar chk need ovf Gd lim c arr n sp at_ exits ex out (st :: rest) rest (Stmt.codeH c at_ exits st) st.calls := by
  rw [okL_cons hnf, Bool.and_eq_true] at hck
  have hok' := hok
  simp only [Stmt.okHL, Bool.and_eq_true] at hok'
  exact ⟨codeHL_cons hnf _ _ hk, rfl, hok'.2, hck.2, hP, hcr.tail⟩

/-- A statement that ended normally, then the rest of the list. -/
theorem hs_seq {f : Nat} (ih : HSim P prog ks ar chk need ovf Gd lim c arr n sp top f)
    {e1 e' : Nat → Word} {m m' : Nat → Half} {r : Res} {at_ : Nat} {exits : List Nat} {ex : List LSet} {out : LSet}
    {full rest : List Stmt} {cst : List Op} {cl : Bool} {s t : St}
    (H : Head prog ks ar chk need ovf Gd lim c arr n sp at_ exits ex out full rest cst cl) (hrun : StepsIn (ovf.In Gd) ovf.hid prog ks s t)
    (hpc : t.pc = at_ + cst.length)
    (hA : AtH Gd c sp (Stmt.liveL c.al.dead ex out rest) e1 m t) (hK : KeepH ovf Gd c n sp cl s t)
    (hx : execG Gd P f top rest e1 m = some (r, e', m')) (hna : r = .abort → ovf.full)
    (hex : ∀ d, Below n (ex.getD d 0)) (hout : Below n out) :
    EndH prog ks ovf Gd c n sp (Stmt.callsL full) at_ (Stmt.codeHL c at_ exits full).length exits ex out r e' m' s := by
  have hP := H.placed
  rw [H.code] at hP
  have h := ih.2 rest e1 m r e' m' _ exits ex out t hx hna H.ok H.ck hex hout hP.right hpc H.room hA
  have hlen : (Stmt.codeHL c at_ exits full).length = cst.length + (Stmt.codeHL c (at_ + cst.length) exits rest).length := by
    rw [H.code, List.length_append]
  refine EndH.pre ih.1 hrun hK ?_ (fun h => by simpa only [H.calls, Bool.or_eq_false_iff] using h)
  rcases h with h | ⟨u, h1, h2, h3, h4, h5⟩
  · exact .inl h
  · refine .inr ⟨u, h1, h2, h3, h4.trans ?_, h5⟩
    cases r <;> simp only [endPc]
    rw [hlen]; omega

/-- Straight code of a statement: at most one store, and that where the statement may write. -/
theorem straight_run {R : Nat → Prop} {H : String → Nat → Prop} {ops : List Op} {at_ : Nat} (hP : Placed prog at_ ops) (hs : ∀ op ∈ ops, op.straight) {s : St}
    (hpc : s.pc = at_) (hj : s.jump = none) (ht : s.trap = false) (h1 : onePut ops = true) (hm : SameOut R s.mem (runOps ops s).mem) :
    StepsIn R H prog ks s { runOps ops s with pc := at_ + ops.length } := .seg1 hP hs hpc hj ht h1 hm

omit [Vspa.Backend.Outs] in
theorem home_g7 {cl : Bool} {j : G} (hj : 8 ≤ j.val ∨ (j.val = 7 ∧ cl = false)) : j ≠ scr0 ∧ j ≠ scr1 := by
  constructor <;> intro h <;> subst h <;> rcases hj with hj | ⟨hj, -⟩ <;> revert hj <;> decide

omit [Vspa.Backend.Outs] in
/-- A write to a local keeps what `KeepH` says and the memory on `Gd`. -/
theorem Wrote.keep {l : Nat} {v : Word} {s t : St} (h : Wrote c.al l v s t) (hF : FrameAt Gd lim c arr n sp top)
    (hal : c.al.Good) (hsp : s.sp = sp) (hln : l < n) (cl : Bool) :
    KeepH ovf Gd c n sp cl s t ∧ ∀ h, Gd h = true → t.mem h = s.mem h := by
  refine ⟨⟨h.keeps.rs, fun x hx => h.a x (a12_ne_ta x hx) (Alloc.home_a (by omega)), fun j hj hl => ?_, fun a h1 h2 h3 => ?_⟩, fun a ha => ?_⟩
  · have := home_g7 hj
    exact h.g j this.1 this.2 (hl l)
  · rw [h.mem]; split
    · rw [writeWord_other _ _ _ _ (by rw [hsp]; exact h3 l hln ‹_›)]
    · rfl
  · rw [h.mem]; split
    · rw [writeWord_other _ _ _ _ (by rw [hsp]; exact hF.apart a ha l hln ‹_›)]
    · rfl

theorem hs_assign {f : Nat} (ih : HSim P prog ks ar chk need ovf Gd lim c arr n sp top f)
    (hF : FrameAt Gd lim c arr n sp top) (hal : c.al.Good) (l : Nat) (rv : Rvalue) (rest : List Stmt)
    (hnf : fusedHd c.al (.assign l rv :: rest) = false) (hkn : roundsHd c.al c.imm (.assign l rv :: rest) = none) :
    HS P prog ks ar chk need ovf Gd lim c arr n sp top (f + 1) (.assign l rv :: rest) := by
  intro e m r e' m' at_ exits ex out s hx hna hok hck hex hout hP hpc hcr hA
  have hok' := hok; have hck' := hck; have hP' := hP
  rw [okL_cons hnf, Bool.and_eq_true] at hck'
  simp only [Stmt.okHL, Stmt.okH, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨⟨hln, hrv⟩, hrest⟩ := hok'
  simp only [execG] at hx
  cases hv : rv.evalG Gd e m top with
  | none => rw [hv] at hx; simp at hx
  | some v =>
  rw [hv] at hx; simp only at hx
  have hv' : rv.evalG Gd e m (2 * s.sp.toNat) = some v := by
    rw [hA.sp, ← hv]
    cases ha : arr with
    | true => rw [hF.top ha]
    | false => rw [ha] at hrv; exact evalG_top hrv
  obtain ⟨h1, h2⟩ := assign_ok hal (imm := c.imm) hA.quiet (by rw [hA.sp]; exact hF.fits) hA.agree l rv hln
    (Stmt.liveL_below _ rest ex out hrest hex hout) (okH_of_okA hrv) hck'.1 (by rw [← Stmt.liveL]; exact hA.holds) hv'
  have hk := h2.keep (ovf := ovf) hF hal hA.sp hln false
  rw [codeHL_cons hnf _ _ hkn] at hP'
  have hrun := straight_run (H := ovf.hid) (ks := ks) hP'.left (by rw [Stmt.codeH]; exact assignCode_straight _ _ _ _) hpc hA.jump hA.trap
    (by rw [Stmt.codeH]; exact assignCode_one _ _ _ _) (by rw [Stmt.codeH]; exact (h2.keep (ovf := ovf.own) hF hal hA.sp hln false).1.same ih.1)
  rw [show Stmt.codeH c at_ exits (.assign l rv) = assignCode c.al c.imm l rv by rw [Stmt.codeH]] at hrun
  refine hs_seq ih (Head.of hnf hok hck hP hcr hkn) hrun (by rw [Stmt.codeH]) ⟨h2.sp.trans hA.sp, h2.quiet, h2.keeps.jump.trans hA.jump,
    h2.keeps.trap.trans hA.trap, h1, fun h hh => (hk.2 h hh).trans (hA.agree h hh)⟩ ?_ hx hna hex hout
  exact (by simpa [Stmt.calls] using hk.1.pc _)

omit [Vspa.Backend.Outs] in
/-- A store of the program changes no local. -/
theorem stored_holds {S : LSet} {e : Nat → Word} {s t : St} (hal : c.al.Good) (hF : FrameAt Gd lim c arr n sp top) (hsp : s.sp = sp)
    (hbl : Below n S) (hh : ∀ i, S.has i = true → Held c.al e s i) (h3 : t.sp = s.sp) (hmo : ∀ h, Gd h = false → t.mem h = s.mem h)
    (h4 : ∀ x, x ≠ ta → t.a x = s.a x) (h6 : ∀ r, r ≠ scr0 → r ≠ scr1 → t.g r = s.g r) : HoldsAt c.al S e t := by
  rw [holdsAt_iff]
  intro i hi
  have hi0 := hh i hi
  unfold Held at hi0 ⊢
  cases hr : c.al.home i with
  | frame =>
    rw [hr] at hi0; dsimp only at hi0 ⊢
    have hap := fun h hg => hF.apart h hg i (hbl i hi) hr
    have g0 : ∀ h, h - h % 2 = slotH sp i - slotH sp i % 2 → Gd h = false := fun h he => by
      cases hg : Gd h with
      | false => rfl
      | true => exact absurd he (hap h hg)
    rw [h3, ← hi0, hsp]
    simp only [readWord]
    rw [hmo _ (g0 _ (by omega)), hmo _ (g0 _ (by omega))]
  | reg r =>
    rw [hr] at hi0
    exact (h6 r (fun h => hal.s0 i (by rw [hr, h])) (fun h => hal.s1 i (by rw [hr, h]))).trans hi0
  | adr x => rw [hr] at hi0; show Halves _ _; rw [h4 x (Alloc.home_ta hr)]; exact hi0
  | dead => rw [hr] at hi0; exact hi0
  | fused => rw [hr] at hi0; exact hi0

theorem hs_store {f : Nat} (ih : HSim P prog ks ar chk need ovf Gd lim c arr n sp top f)
    (hF : FrameAt Gd lim c arr n sp top) (hal : c.al.Good) (w : Width) (p v : Operand) (rest : List Stmt)
    (hnf : fusedHd c.al (.store w p v :: rest) = false) :
    HS P prog ks ar chk need ovf Gd lim c arr n sp top (f + 1) (.store w p v :: rest) := by
  intro e m r e' m' at_ exits ex out s hx hna hok hck hex hout hP hpc hcr hA
  have hok' := hok; have hP' := hP
  simp only [Stmt.okHL, Stmt.okH, Bool.and_eq_true] at hok'
  obtain ⟨-, hrest⟩ := hok'
  simp only [execG] at hx
  by_cases hso : storeOk Gd w (p.val e) = true
  case neg => rw [if_neg hso] at hx; simp at hx
  rw [if_pos hso] at hx
  have hh : HoldsAt c.al (Stmt.liveL c.al.dead ex out rest ||| (p.uses ||| v.uses)) e s := by
    have := hA.holds; rwa [Stmt.liveL, Stmt.live] at this
  have hck' := hck
  rw [okL_cons hnf, Alloc.okS] at hck'
  simp only [Bool.and_eq_true] at hck'
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := store_ok hal hA.quiet w p v
    (.of hck'.1.1 fun i hi => hh i (by simp only [LSet.has_or, show p.uses.has i = true from hi, Bool.true_or, Bool.or_true]))
    (fun i hi => Held.inHome (hh i (by simp only [LSet.has_or, hi, Bool.or_true])) (Alloc.reads_home hck'.1.2 hi))
  have hmo : ∀ h, Gd h = false → (runOps (storeCode c.al w p v) s).mem h = s.mem h := fun h hg => by
    rw [h1]; exact storeEffect_other hso _ _ hg
  rw [codeHL_cons hnf] at hP'
  have hrun := straight_run (H := ovf.hid) (ks := ks) hP'.left (by rw [Stmt.codeH]; exact storeCode_straight _ _ _ _) hpc hA.jump hA.trap
    (by rw [Stmt.codeH]; exact storeCode_one _ _ _ _) (by rw [Stmt.codeH]; exact Pan.In.same (o := ovf) (Gd := Gd) fun _ h _ hg => hmo h hg)
  rw [show Stmt.codeH c at_ exits (.store w p v) = storeCode c.al w p v by rw [Stmt.codeH]] at hrun
  have hfl := hF.fits.le
  have hbl := Stmt.liveL_below c.al.dead rest ex out hrest hex hout
  refine hs_seq ih (Head.of hnf hok hck hP hcr) hrun (by rw [Stmt.codeH]) ⟨h3.trans hA.sp, h2, h5.jump.trans hA.jump,
    h5.trap.trans hA.trap, ?_, fun h hh => ?_⟩ ?_ hx hna hex hout
  · exact stored_holds hal hF hA.sp hbl (fun i hi => hh i (by simp only [LSet.has_or, hi, Bool.true_or])) h3 hmo h4 h6
  · show (runOps (storeCode c.al w p v) s).mem h = storeEffect m w (p.val e) (v.val e) h
    rw [h1]; exact storeEffect_congr _ _ (hA.agree h hh)
  · refine ⟨h5.rs, fun x hx => h4 x (a12_ne_ta x hx), fun j hj _ => ?_, fun h _ hg _ => hmo h hg⟩
    have := home_g7 hj
    exact h6 j this.1 this.2

theorem hs_nil {f : Nat} : HS P prog ks ar chk need ovf Gd lim c arr n sp top (f + 1) [] := by
  intro e m r e' m' at_ exits ex out s hx _ _ _ _ _ _ hpc _ hA
  simp only [execG, Option.some.injEq, Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl, rfl⟩ := hx
  exact .inr ⟨s, StepsIn.refl s, by rw [Stmt.liveL] at hA; exact hA, .refl _ s, by simp [endPc, hpc, Stmt.codeHL],
    trivial⟩

/-- **An `abort`**: the run stands at its panic. -/
theorem hs_abort {f : Nat} (hpn : ovf.full → PanAt ovf lim c n sp) (rest : List Stmt) :
    HS P prog ks ar chk need ovf Gd lim c arr n sp top (f + 1) (.abort :: rest) := by
  have hnf : fusedHd c.al (.abort :: rest) = false := rfl
  intro e m r e' m' at_ exits ex out s hx hna _ _ _ _ hP hpc _ hA
  simp only [execG, Option.some.injEq, Prod.mk.injEq] at hx
  have hfl := hna hx.1.symm
  have q := hpn hfl
  rw [codeHL_cons hnf] at hP
  have hP1 := hP.left
  rw [Stmt.codeH, q.exit] at hP1
  exact .inl ⟨s, StepsIn.refl s, hA.jump, hA.trap, .inr ⟨hfl, by rw [hpc]; exact hP1⟩, fun _ => ⟨hA.quiet, by rw [hA.sp]; exact ⟨q.low, q.top⟩,
    .refl _ _ _⟩⟩

theorem hs_exit {f : Nat} (d : Nat) (rest : List Stmt) :
    HS P prog ks ar chk need ovf Gd lim c arr n sp top (f + 1) (.exit d :: rest) := by
  have hnf : fusedHd c.al (.exit d :: rest) = false := rfl
  intro e m r e' m' at_ exits ex out s hx _ _ _ _ _ hP hpc _ hA
  simp only [execG, Option.some.injEq, Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl, rfl⟩ := hx
  rw [codeHL_cons hnf] at hP
  have hj3 := (show Placed prog at_ [.jmp (exits.getD d 0), .nop, .nop] by have := hP.left; rwa [Stmt.codeH] at this).three
  rw [Stmt.liveL, Stmt.live] at hA
  exact .inr ⟨{ s with pc := exits.getD d 0 }, .jump3 hpc hj3.1 hj3.2.1 hj3.2.2 rfl hA.jump hA.trap fun f' =>
      run_jmp prog s at_ _ f' hpc hj3.1 hj3.2.1 hj3.2.2 hA.quiet hA.jump hA.trap,
    hA.pc _, (KeepH.refl _ s).pc _, rfl, trivial⟩

theorem hs_ret {f : Nat} (o : Operand) (rest : List Stmt) :
    HS P prog ks ar chk need ovf Gd lim c arr n sp top (f + 1) (.ret o :: rest) := by
  have hnf : fusedHd c.al (.ret o :: rest) = false := rfl
  intro e m r e' m' at_ exits ex out s hx _ _ hck _ _ hP hpc _ hA
  simp only [execG, Option.some.injEq, Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl, rfl⟩ := hx
  rw [okL_cons hnf, Alloc.okS, Bool.and_eq_true] at hck
  rw [codeHL_cons hnf] at hP
  have hP1 : Placed prog at_ (moveCode c.al 0 o ++ [.jmp c.retAt, .nop, .nop]) := by have := hP.left; rwa [Stmt.codeH] at this
  have hj3 := hP1.right.three
  rw [Stmt.liveL, Stmt.live] at hA
  obtain ⟨h1, h2⟩ := move_ok hA.quiet 0 o fun i hi => Held.inHome (hA.holds i hi) (Alloc.reads_home hck.1 hi)
  have hrun := straight_run (ks := ks) (R := ovf.In Gd) (H := ovf.hid) hP1.left (moveCode_straight _ _ _) hpc hA.jump hA.trap (onePut_of_all (moveCode_no _ _ _)) (.of_eq h1.mem)
  have hj := h1.keeps.jump.trans hA.jump
  have ht := h1.keeps.trap.trans hA.trap
  refine .inr ⟨{ runOps (moveCode c.al 0 o) s with pc := c.retAt }, hrun.trans (.jump3 rfl hj3.1 hj3.2.1 hj3.2.2 rfl hj ht fun f' =>
      run_jmp prog _ _ _ f' rfl hj3.1 hj3.2.1 hj3.2.2 h1.quiet hj ht), ?_, ?_, rfl,
    h2⟩
  · exact ⟨h1.sp.trans hA.sp, h1.quiet, hj, ht, fun i hi => (by
      have hi : LSet.has 0 i = true := hi
      rw [LSet.not_has_zero] at hi; cases hi),
      fun h hh => (congrFun h1.mem h).trans (hA.agree h hh)⟩
  · exact ⟨h1.keeps.rs, fun x _ => h1.a x (fun h => h), fun j hj _ => h1.g j (fun h => by
        subst h; rcases hj with hj | ⟨hj, -⟩ <;> revert hj <;> decide),
      fun h _ _ _ => congrFun h1.mem h⟩

/-! ## An access with the step of its address -/

omit [Vspa.Backend.Outs] in
theorem sub_of {S T : LSet} (h : ∀ i, S.has i = true → T.has i = true) : S.sub T = true := by
  unfold LSet.sub
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  have := h i
  simp only [LSet.has] at this
  rw [Nat.testBit_or]
  cases h1 : Nat.testBit S i <;> simp_all

omit [Vspa.Backend.Outs] in
theorem writes_del {al : Alloc} {out T : LSet} {l : Nat} (h : al.writes out 0 l = true) : al.writes (out.del T) 0 l = true := by
  have sub : ∀ {U V : LSet}, LSet.sub (out &&& U) V = true → LSet.sub (out.del T &&& U) V = true := fun {U V} h =>
    sub_of fun i hi => by
      rw [LSet.has_and, LSet.has_del, Bool.and_eq_true, Bool.and_eq_true] at hi
      exact LSet.sub_spec h (by rw [LSet.has_and, hi.1.1, hi.2]; rfl)
  unfold Alloc.writes at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have h := h.2
  split at h
  · exact h
  · exact sub h
  · rw [Bool.not_eq_true'] at h ⊢; rw [LSet.has_del, h]; rfl
  · cases h
  · exact sub h

omit [Vspa.Backend.Outs] in
/-- Where a guarded word lies. -/
theorem inData_word {Gd : Nat → Bool} (h : InData Gd) {x : Nat} (hx : wordOk Gd x = true) : x < Target.dataHalves := by
  simp only [wordOk, Bool.and_eq_true] at hx
  have := h _ hx.2; omega

omit [Vspa.Backend.Outs] in
/-- The step: `q`'s register, and nothing else. -/
theorem wrote_step {al : Alloc} {q : Nat} {x : A} (hr : al.home q = .adr x) {p : Word} {s : St} (hq : s.Quiet)
    (h : Halves (s.a x) p) (hp : p.toNat / 2 < Target.dataHalves) (w : Width) :
    Wrote al q (p + w.step) s { s with a := upd s.a x (stepA (s.a x) w.halves) } :=
  ⟨hq, rfl, fun y _ hy => by simp [upd, show y ≠ x from fun e => hy (by rw [hr, e])], fun y hy => by
    rw [hr] at hy; cases hy; simp only [upd, if_true]; exact h.step hp (by cases w <;> decide), fun _ _ _ _ => rfl, by rw [hr]; simp, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

omit [Vspa.Backend.Outs] in
theorem inData_load {Gd : Nat → Bool} (h : InData Gd) {w : Width} (hw : w ≠ .bits8) {e : Nat → Word} {m : Nat → Half} {q top : Nat} {v : Word}
    (hv : (Rvalue.load w (.loc q)).evalG Gd e m top = some v) : (e q).toNat / 2 < Target.dataHalves := by
  cases w with
  | bits8 => exact absurd rfl hw
  | bits16 =>
    simp only [Rvalue.evalG] at hv
    split at hv
    · next hg => exact h _ hg
    · cases hv
  | bits32 =>
    simp only [Rvalue.evalG] at hv
    split at hv
    · next hg => exact inData_word h hg
    · cases hv

omit [Vspa.Backend.Outs] in
/-- `ldPost`, and the way to the frame: the step, then the loaded word in `l`. -/
theorem loadPost_ok {al : Alloc} (hal : al.Good) {sx : Bool} {w : Width} (hsx : sx = true → w = .bits16) (hw : w ≠ .bits8) {l q : Nat} {x : A} (hx : al.home q = .adr x) (hl : (al.home l).holdsWord = true)
    {s : St} (hq : s.Quiet) :
    let u : St := { s with a := upd s.a x (stepA (s.a x) w.halves) }
    Wrote al l (withSign sx (loadValue s.mem w (BitVec.ofNat 32 (2 * s.addr x 0)))) u (runOps (loadPost al sx w l x) s) ∧
      ∀ r, al.home l = .reg r → (runOps (loadPost al sx w l x) s).g r = withSign sx (loadValue s.mem w (BitVec.ofNat 32 (2 * s.addr x 0))) := by
  intro u
  have hld : ∀ r : G, runOps (ldPostAt sx w r x :: nops 3) s = { u with g := upd s.g r (withSign sx (loadValue s.mem w (BitVec.ofNat 32 (2 * s.addr x 0)))) } := fun r => by
    obtain ⟨hp, hf⟩ := hq
    have ha : (BitVec.ofNat 32 (2 * s.addr x 0)).toNat / 2 = s.addr x 0 := by
      have : s.addr x 0 < 2 ^ 31 := Nat.mod_lt _ (by decide)
      rw [BitVec.toNat_ofNat]; omega
    have he : runOps (ldPostAt sx w r x :: nops 3) s =
        { u with g := upd s.g r (match w with | .bits32 => readWord s.mem (s.addr x 0) | _ => if sx then (s.mem (s.addr x 0)).signExtend 32 else (s.mem (s.addr x 0)).setWidth 32) } := by
      cases w <;> cases sx <;> simp [u, ldPostAt, nops, runOps, step, Backend.exec, age, St.write, hp, hf]
    rw [he]
    cases w with
    | bits8 => exact absurd rfl hw
    | bits16 => simp only [loadValue, ha, withSign_half]
    | bits32 =>
      cases sx with
      | false => simp only [loadValue, ha, withSign, Bool.false_eq_true, if_false]
      | true => cases hsx rfl
  have S : ∀ r : G, SameBut (Form r) OnlyTa u { u with g := upd s.g r (withSign sx (loadValue s.mem w (BitVec.ofNat 32 (2 * s.addr x 0)))) } := fun r =>
    ⟨hq, rfl, rfl, fun _ _ => rfl, fun y hy => by simp [u, upd, show y ≠ r from fun e => hy (.inl e)], ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  cases hr : al.home l with
  | reg r =>
    simp only [loadPost, hr]
    rw [hld r]
    exact ⟨wrote_reg hr (S r), fun r' h => by cases h; simp [upd]⟩
  | frame =>
    simp only [loadPost, hr]
    rw [runOps_append, hld scr0]
    exact ⟨wrote_frame hr (S scr0) (by simp [upd]), fun r' h => by cases h⟩
  | _ => rw [hr] at hl; cases hl

/-- **A load or store and the step of its address, as one op.** -/
theorem hs_post {f : Nat} (ih' : ∀ f', f' ≤ f → HSim P prog ks ar chk need ovf Gd lim c arr n sp top f')
    (hF : FrameAt Gd lim c arr n sp top) (hal : c.al.Good) {s0 t0 : Stmt} {rest : List Stmt} {x : A}
    (hp : c.al.postHd (s0 :: t0 :: rest) = some x) :
    HS P prog ks ar chk need ovf Gd lim c arr n sp top (f + 1) (s0 :: t0 :: rest) := by
  intro e m r e' m' at_ exits ex out s hx hna hok hck hex hout hP hpc hcr hA
  obtain ⟨wd, s1, q, r1, hwd, he, hq, hs1⟩ := postHd_some hp
  cases he
  have hdq : c.al.dead.has q = false := by
    cases h : c.al.dead.has q with
    | false => rfl
    | true => rw [hal.dead q h] at hq; cases hq
  have hok' := hok
  simp only [Stmt.okHL, Bool.and_eq_true] at hok'
  obtain ⟨hok1, hok2, hrest⟩ := hok'
  simp only [Stmt.okH, Bool.and_eq_true, decide_eq_true_eq] at hok2
  have hbl := Stmt.liveL_below c.al.dead rest ex out hrest hex hout
  have hAq : Held c.al e s q → Halves (s.a x) (e q) := fun h => by unfold Held at h; rw [hq] at h; exact h
  have hstep : ∀ (e1 : Nat → Word) (m1 : Nat → Half),
      (Rvalue.binary .add (.loc q) (.const wd.step)).evalG Gd e1 m1 top = some (e1 q + wd.step) := fun _ _ => rfl
  have u1 : (Operand.loc q).uses = LSet.one q := rfl
  have u2 : (Operand.const wd.step).uses = 0 := rfl
  match f, ih', hx with
  | 0, _, hx =>
    exfalso
    rcases hs1 with ⟨l, sx, hsx, rfl⟩ | ⟨v, rfl⟩ <;> rw [execG] at hx <;> split at hx <;> simp [execG] at hx
  | f + 1, ih', hx =>
  have ih := ih' f (by omega)
  rcases hs1 with ⟨l, sx, hsx, rfl⟩ | ⟨v, rfl⟩
  · -- a load
    simp only [Stmt.okH, Bool.and_eq_true, decide_eq_true_eq] at hok1
    have hln := hok1.1
    have hck' := hck
    rw [Alloc.okL] at hck'
    simp only [hp, Option.isSome_some, if_true, Bool.and_eq_true, Bool.not_eq_true'] at hck'
    obtain ⟨⟨⟨⟨hlq, hw⟩, hwl⟩, hwq⟩, hcrest⟩ := hck'
    have hlq : l ≠ q := fun h => by rw [h, Nat.beq_refl] at hlq; cases hlq
    have hdl : c.al.dead.has l = false := by
      cases h : c.al.dead.has l with
      | false => rfl
      | true => rw [hal.dead l h] at hw; cases hw
    have H : Head prog ks ar chk need ovf Gd lim c arr n sp at_ exits ex out _ rest (loadPost c.al sx wd l x) false :=
      ⟨by rw [codeHL_post hp, codePost_load hsx], by simp only [Stmt.callsL, Stmt.calls, Bool.false_or], hrest, hcrest, hP, hcr.tail.tail⟩
    have hPc := H.placed
    rw [H.code] at hPc
    -- MIR
    rw [execG] at hx
    cases hv : (steppedLoad sx wd q).evalG Gd e m top with
    | none => rw [hv] at hx; simp at hx
    | some v =>
    rw [hv] at hx; simp only at hx
    simp only [execG, hstep] at hx
    have hql : setL e l v q = e q := by simp [setL, Ne.symm hlq]
    rw [hql] at hx
    obtain ⟨v0, hv1, hv2⟩ := steppedLoad_eval hsx hv
    have hv0 := loadAt_eq hwd hA.agree hv1
    -- what is live
    have hlive : ∀ i, (Stmt.liveL c.al.dead ex out rest).has i = true ∨ i = q → i ≠ l → Held c.al e s i := fun i hi hil => by
      refine hA.holds i ?_
      simp only [Stmt.liveL, Stmt.live, steppedLoad_uses]
      simp only [hdl, hdq, Bool.false_eq_true, if_false, LSet.has_or, LSet.has_del, LSet.has_one,
        Rvalue.uses, u1, u2, LSet.not_has_zero]
      by_cases hiq : i = q
      · subst hiq; simp
      · rcases hi with hi | hi
        · simp [hi, Ne.symm hil, Ne.symm hiq]
        · exact absurd hi hiq
    have hax := hAq (hlive q (.inr rfl) (Ne.symm hlq))
    have hadr : s.addr x 0 = (e q).toNat / 2 := hax.addr
    have hin : (e q).toNat / 2 < Target.dataHalves := inData_load (hF.half q x hq) hwd hv1
    have w1 := wrote_step hq hA.quiet hax hin wd
    obtain ⟨w2, hg2⟩ := loadPost_ok hal hsx hwd hq hw hA.quiet
    rw [hadr, hv0, ← hv2] at w2 hg2
    have hfit : Fits s.sp n := by rw [hA.sp]; exact hF.fits
    have k1 := w1.holds hal hfit hok2.1 (fun r h => by rw [hq] at h; cases h) (e := e)
      (writes_del (T := LSet.one l) hwq) (fun i hi => by rw [LSet.not_has_zero] at hi; cases hi)
      (fun i hi => hbl i (by rw [LSet.has_del, Bool.and_eq_true] at hi; exact hi.1)) fun i hi _ => by
        rw [LSet.has_del, LSet.has_one, Bool.and_eq_true] at hi
        exact hlive i (.inl hi.1) (fun h => by simp [h] at hi)
    have k2 := w2.holds hal (by exact hfit) hln hg2 (e := setL e q (e q + wd.step)) hwl
      (fun i hi => by rw [LSet.not_has_zero] at hi; cases hi) hbl fun i hi hil => holdsAt_iff.mp k1 i (by
        rw [LSet.has_del, LSet.has_one, hi]; simp [Ne.symm hil])
    have hcomm : setL (setL e q (e q + wd.step)) l v = setL (setL e l v) q (e q + wd.step) := by
      funext i; simp only [setL]; split
      · next h => subst h; simp [hlq]
      · rfl
    rw [hcomm] at k2
    have g1 := w1.keep (ovf := ovf) hF hal hA.sp hok2.1 false
    have g2 := w2.keep (ovf := ovf) hF hal hA.sp hln false
    have hrun := straight_run (H := ovf.hid) (ks := ks) hPc.left (by
      intro op h; unfold loadPost ldPostAt at h; split at h <;> split at h <;> cases sx <;> revert op <;> simp [nops, Op.straight]) hpc hA.jump hA.trap
      (by unfold loadPost ldPostAt; split <;> split <;> cases sx <;> rfl) (((w1.keep (ovf := ovf.own) hF hal hA.sp hok2.1 false).1.trans (w2.keep (ovf := ovf.own) hF hal hA.sp hln false).1
        (cl := false) fun h => ⟨h, h⟩).same ih.1)
    exact hs_seq ih H hrun rfl ⟨w2.sp.trans hA.sp, w2.quiet, w2.keeps.jump.trans hA.jump, w2.keeps.trap.trans hA.trap, k2,
      fun h hh => (g2.2 h hh).trans ((g1.2 h hh).trans (hA.agree h hh))⟩ ((g1.1.trans g2.1 fun h => ⟨h, h⟩).pc _) hx hna hex hout
  · -- a store
    simp only [Stmt.okH, Bool.and_eq_true] at hok1
    have hck' := hck
    rw [Alloc.okL] at hck'
    simp only [hp, Option.isSome_some, if_true, Bool.and_eq_true] at hck'
    obtain ⟨⟨hrv, hwq⟩, hcrest⟩ := hck'
    have H : Head prog ks ar chk need ovf Gd lim c arr n sp at_ exits ex out _ rest (Stmt.codePost c.al x (.store wd (.loc q) v)) false :=
      ⟨codeHL_post hp _ _, by simp only [Stmt.callsL, Stmt.calls, Bool.false_or], hrest, hcrest, hP, hcr.tail.tail⟩
    simp only [Stmt.codePost] at H
    have hPc := H.placed
    rw [H.code] at hPc
    rw [execG] at hx
    by_cases hso : storeOk Gd wd ((Operand.loc q).val e) = true
    case neg => rw [if_neg hso] at hx; simp at hx
    rw [if_pos hso] at hx
    simp only [execG, hstep] at hx
    have hlive : ∀ i, (Stmt.liveL c.al.dead ex out rest).has i = true ∨ i = q ∨ v.uses.has i = true → Held c.al e s i := fun i hi => by
      refine hA.holds i ?_
      simp only [Stmt.liveL, Stmt.live, hdq, Bool.false_eq_true, if_false, LSet.has_or, LSet.has_del, LSet.has_one,
        Rvalue.uses, u1, u2, LSet.not_has_zero]
      by_cases hiq : i = q
      · subst hiq; simp
      · rcases hi with hi | hi | hi
        · simp [hi, Ne.symm hiq]
        · exact absurd hi hiq
        · simp [hi]
    have hax := hAq (hlive q (.inr (.inl rfl)))
    have hadr : s.addr x 0 = (e q).toNat / 2 := hax.addr
    obtain ⟨S, hvr⟩ := src_ok (al := c.al) (e := e) hA.quiet scr1 v fun i hi => (hlive i (.inr (.inr hi))).inHome (Alloc.reads_home hrv hi)
    -- the store, then the step
    obtain ⟨y, hy⟩ : ∃ y, y = runOps (srcCode c.al scr1 v) s := ⟨_, rfl⟩
    rw [← hy] at S hvr
    let u : St := { y with mem := storeEffect s.mem wd (e q) (v.val e) }
    have hyx : Halves (y.a x) (e q) := by rw [S.a x fun h => h]; exact hax
    have hrunE : runOps (storePost c.al wd v x) s = { u with a := upd u.a x (stepA (u.a x) wd.halves) } := by
      have hay : y.addr x 0 = (e q).toNat / 2 := hyx.addr
      unfold storePost
      rw [runOps_append, ← hy]
      cases wd with
      | bits8 => exact absurd rfl hwd
      | _ => simp only [stPostAt, runOps, step, Backend.exec, age_quiet y S.quiet, hvr, hay, S.mem, u, storeEffect]
    have hmo : ∀ h, Gd h = false → u.mem h = s.mem h := fun h hg => storeEffect_other hso _ _ hg
    have ku : HoldsAt c.al (Stmt.liveL c.al.dead ex out rest) e u := stored_holds hal hF hA.sp hbl (fun i hi => hlive i (.inl hi)) S.sp hmo
      (fun y' _ => S.a y' fun h => h) fun r _ h => S.g r h
    have hin : (e q).toNat / 2 < Target.dataHalves := by
      cases wd with
      | bits8 => exact absurd rfl hwd
      | bits16 => exact hF.half q x hq _ hso
      | bits32 => exact inData_word (hF.half q x hq) hso
    have w1 := wrote_step (s := u) hq S.quiet hyx hin wd
    have k1 := w1.holds hal (by show Fits y.sp n; rw [S.sp, hA.sp]; exact hF.fits) hok2.1 (fun r h => by rw [hq] at h; cases h) (e := e) hwq
      (fun i hi => by rw [LSet.not_has_zero] at hi; cases hi) hbl fun i hi _ => holdsAt_iff.mp ku i hi
    have g1 := w1.keep (ovf := ovf) hF hal (S.sp.trans hA.sp) hok2.1 false
    have g0 : KeepH ovf Gd c n sp false s u := ⟨S.keeps.rs, fun x' _ => S.a x' fun h => h, fun j hj _ => S.g j (home_g7 hj).2,
      fun h _ hg _ => hmo h hg⟩
    have hrun := straight_run (H := ovf.hid) (ks := ks) hPc.left (by
      intro op h
      rcases List.mem_append.mp h with h | h
      · exact (srcCode_in c.al scr1 v op h).1
      · cases List.mem_singleton.mp h; cases wd <;> rfl) hpc hA.jump hA.trap
      (onePut_append (srcCode_no _ _ _) (by cases wd <;> rfl)) (by rw [hrunE]; exact (KeepH.trans (ovf := ovf.own) ⟨g0.rs, g0.a, g0.g, fun h _ hg _ => hmo h hg⟩
        (w1.keep (ovf := ovf.own) hF hal (S.sp.trans hA.sp) hok2.1 false).1 (cl := false) fun h => ⟨h, h⟩).same ih.1)
    rw [hrunE] at hrun
    exact hs_seq ih H hrun rfl ⟨S.sp.trans hA.sp, S.quiet, S.keeps.jump.trans hA.jump, S.keeps.trap.trans hA.trap, k1,
      fun h hh => by
        refine (g1.2 h hh).trans ?_
        show storeEffect s.mem wd (e q) (v.val e) h = storeEffect m wd (e q) (v.val e) h
        exact storeEffect_congr _ _ (hA.agree h hh)⟩ ((g0.trans g1.1 fun h => ⟨h, h⟩).pc _) hx hna hex hout

omit [Vspa.Backend.Outs] in
theorem storeElem_straight (al : Alloc) (w : Bool) (b i v : Operand) : ∀ op ∈ storeElem al w b i v, op.straight := by
  have hs : ∀ t o, ∀ op ∈ srcCode al t o, op.straight := fun t o op h => (srcCode_in al t o op h).1
  have two : ∀ x : A, ∀ op ∈ storeAt al w x i v, op.straight := fun x op h => by
    unfold storeAt at h
    split at h
    · rcases List.mem_append.mp h with h | h
      · exact hs _ _ _ h
      · cases List.mem_singleton.mp h; cases w <;> rfl
    rcases List.mem_append.mp h with h | h
    · exact hs _ _ _ h
    · rcases List.mem_append.mp h with h | h
      · exact hs _ _ _ h
      · cases List.mem_singleton.mp h; cases w <;> rfl
  intro op h
  unfold storeElem at h
  split at h
  · exact two _ _ h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact hs _ _ _ h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> rfl
    · exact two _ _ h

/-- **A store by index, as one op.** The address has no home; nobody reads it behind the store. -/
theorem hs_idx {f : Nat} (ih' : ∀ f', f' ≤ f → HSim P prog ks ar chk need ovf Gd lim c arr n sp top f')
    (hF : FrameAt Gd lim c arr n sp top) (hal : c.al.Good) (hdf : ∀ l, c.al.fused.has l = true → c.al.dead.has l = false)
    {q : Nat} {w : Bool} {b i v : Operand} {rest : List Stmt} (hfl : c.al.fused.has q = true) :
    HS P prog ks ar chk need ovf Gd lim c arr n sp top (f + 1) (.assign q (.binary (idxOp w) b i) :: .store (idxW w) (.loc q) v :: rest) := by
  intro e m r e' m' at_ exits ex out s hx hna hok hck hex hout hP hpc hcr hA
  have hok' := hok
  simp only [Stmt.okHL, Bool.and_eq_true] at hok'
  obtain ⟨-, -, hrest⟩ := hok'
  have hbl := Stmt.liveL_below c.al.dead rest ex out hrest hex hout
  have hdq := hdf q hfl
  have hck' := hck
  rw [Alloc.okL] at hck'
  rw [show c.al.idxHd (.assign q (.binary (idxOp w) b i) :: .store (idxW w) (.loc q) v :: rest) = some (w, b, i) by
    cases w <;> simp only [idxOp, idxW, Bool.false_eq_true, if_false, if_true, Alloc.idxHd, hfl, Nat.beq_refl, Bool.and_self]] at hck'
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hck'
  obtain ⟨⟨⟨⟨⟨hrb, hri⟩, hrv⟩, hvq⟩, hnl⟩, hcrest⟩ := hck'
  have hveq : ∀ x, v.val (setL e q x) = v.val e := fun x => Operand.val_on fun j hj => by
    have : j ≠ q := fun h => by rw [h, hvq] at hj; cases hj
    simp [setL, this]
  have H : Head prog ks ar chk need ovf Gd lim c arr n sp at_ exits ex out _ rest (storeElem c.al w b i v) false :=
    ⟨codeHL_idx hfl _ _, by simp only [Stmt.callsL, Stmt.calls, Bool.false_or], hrest, hcrest, hP, hcr.tail.tail⟩
  have hPc := H.placed
  rw [H.code] at hPc
  have hstep : (Rvalue.binary (idxOp w) b i).evalG Gd e m top = some (idxAddr w (b.val e) (i.val e)) := by
    cases w
    · show some (b.val e + i.val e <<< 2) = some (elemAddr _ _)
      rw [elemAddr, BitVec.add_comm]
    · show some (b.val e + i.val e <<< 1) = some (halfAddr _ _)
      rw [halfAddr, BitVec.add_comm]
  match f, ih', hx with
  | 0, _, hx => exfalso; rw [execG, hstep] at hx; simp [execG] at hx
  | f + 1, ih', hx =>
  have ih := ih' f (by omega)
  rw [execG, hstep] at hx
  simp only at hx
  rw [execG] at hx
  have hqv : (Operand.loc q).val (setL e q (idxAddr w (b.val e) (i.val e))) = idxAddr w (b.val e) (i.val e) := by simp [Operand.val, setL]
  rw [hqv, hveq] at hx
  by_cases hso : storeOk Gd (idxW w) (idxAddr w (b.val e) (i.val e)) = true
  case neg => rw [if_neg hso] at hx; simp at hx
  rw [if_pos hso] at hx
  have hlive : ∀ j, (Stmt.liveL c.al.dead ex out rest).has j = true ∨ b.uses.has j = true ∨ i.uses.has j = true ∨ v.uses.has j = true → Held c.al e s j := fun j hj => by
    refine hA.holds j ?_
    simp only [Stmt.liveL, Stmt.live, hdq, Bool.false_eq_true, if_false, LSet.has_or, LSet.has_del, LSet.has_one, Rvalue.uses]
    rcases hj with hj | hj | hj | hj
    · have : q ≠ j := fun h => by rw [← h, hnl] at hj; cases hj
      simp [hj, this]
    · simp [hj]
    · simp [hj]
    · have : q ≠ j := fun h => by rw [← h, hvq] at hj; cases hj
      simp [hj, this]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := storeElem_ok w hal hA.quiet b i v (.of hrb fun j hj => hlive j (.inr (.inl hj)))
    (fun j hj => (hlive j (.inr (.inr (.inl hj)))).inHome (Alloc.reads_home hri hj))
    (fun j hj => (hlive j (.inr (.inr (.inr hj)))).inHome (Alloc.reads_home hrv hj))
  have hmo : ∀ h, Gd h = false → (runOps (storeElem c.al w b i v) s).mem h = s.mem h := fun h hg => by
    rw [h1]; exact storeEffect_other hso _ _ hg
  have hrun := straight_run (H := ovf.hid) (ks := ks) hPc.left (storeElem_straight _ _ _ _ _) hpc hA.jump hA.trap
    (storeElem_one _ _ _ _ _) (Pan.In.same (o := ovf) (Gd := Gd) fun _ h _ hg => hmo h hg)
  have k1 := stored_holds hal hF hA.sp hbl (fun j hj => hlive j (.inl hj)) h3 hmo h4 h6
  refine hs_seq ih H hrun rfl ⟨h3.trans hA.sp, h2, h5.jump.trans hA.jump, h5.trap.trans hA.trap, ?_, fun h hh => ?_⟩ ?_ hx hna hex hout
  · rw [holdsAt_iff] at k1 ⊢
    intro j hj
    have hjq : j ≠ q := fun h => by rw [h, hnl] at hj; cases hj
    have := k1 j hj
    show Held c.al (setL e q _) _ j
    unfold Held at this ⊢
    rw [show setL e q (idxAddr w (b.val e) (i.val e)) j = e j by simp [setL, hjq]]; exact this
  · show (runOps (storeElem c.al w b i v) s).mem h = storeEffect m (idxW w) (idxAddr w (b.val e) (i.val e)) (v.val e) h
    rw [h1]; exact storeEffect_congr _ _ (hA.agree h hh)
  · refine ⟨h5.rs, fun x hx => h4 x (a12_ne_ta x hx), fun j hj _ => ?_, fun h _ hg _ => hmo h hg⟩
    have := home_g7 hj
    exact h6 j this.1 this.2

/-! ## Branches, blocks and loops -/

/-- A part `b` of statement `st` has run from `V`, at `p`; behind it the rest of the list, if it ended normally. -/
theorem hs_part {f : Nat} (ih : HSim P prog ks ar chk need ovf Gd lim c arr n sp top f)
    {e1 e' : Nat → Word} {m1 m' : Nat → Half} {r r1 : Res} {at_ p len : Nat} {exits : List Nat} {ex : List LSet} {out : LSet}
    {full rest : List Stmt} {cst : List Op} {cl cb : Bool} {s V : St}
    (H : Head prog ks ar chk need ovf Gd lim c arr n sp at_ exits ex out full rest cst cl) (hrun : StepsIn (ovf.In Gd) ovf.hid prog ks s V) (hK : KeepH ovf Gd c n sp false s V)
    (hE : EndH prog ks ovf Gd c n sp cb p len exits ex (Stmt.liveL c.al.dead ex out rest) r1 e1 m1 V)
    (hcb : cl = false → cb = false)
    (hfin : ∀ u : St, u.pc = p + len → u.Quiet → u.jump = none → u.trap = false →
      StepsIn (ovf.In Gd) ovf.hid prog ks u { u with pc := at_ + cst.length })
    (hx : (match (some (r1, e1, m1) : Option (Res × (Nat → Word) × (Nat → Half))) with
      | some (.done, e', m') => execG Gd P f top rest e' m'
      | r => r) = some (r, e', m')) (hna : r = .abort → ovf.full)
    (hex : ∀ d, Below n (ex.getD d 0)) (hout : Below n out) :
    EndH prog ks ovf Gd c n sp (Stmt.callsL full) at_ (Stmt.codeHL c at_ exits full).length exits ex out r e' m' s := by
  rcases hE with hE | ⟨u, h1, h2, h3, h4, h5⟩
  · exact .inl (PanRun.preS hrun (fun q => hK.keep8 (ih.1 q)) hE)
  have hc1 : Stmt.callsL full = false → false = false ∧ cb = false := fun h => by
    rw [H.calls, Bool.or_eq_false_iff] at h; exact ⟨rfl, hcb h.1⟩
  cases r1 with
  | done =>
    exact hs_seq ih H ((hrun.trans h1).trans (hfin u h4 h2.quiet h2.jump h2.trap)) rfl (h2.pc _)
      ((hK.trans h3 fun h => ⟨rfl, hcb h⟩).pc _) hx hna hex hout
  | abort => exact h5.elim
  | exit d =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact .inr ⟨u, hrun.trans h1, h2, hK.trans h3 hc1, h4, trivial⟩
  | ret v =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact .inr ⟨u, hrun.trans h1, h2, hK.trans h3 hc1, h4, h5⟩

/-- **A branch**, for any test: straight code `t`, behind which `cc` holds where the far side runs. -/
theorem hs_branch {f : Nat} (ih : HSim P prog ks ar chk need ovf Gd lim c arr n sp top f)
    {e e' : Nat → Word} {m m' : Nat → Half} {r : Res} {at_ : Nat} {exits : List Nat} {ex : List LSet} {out : LSet}
    {full rest far near : List Stmt} {t cst : List Op} {cc : Cond} {tk cl : Bool} {s : St}
    (H : Head prog ks ar chk need ovf Gd lim c arr n sp at_ exits ex out full rest cst cl)
    (hcode : cst =
      brCode at_ t cc exits far (fun p => Stmt.codeHL c p exits near) (fun p => Stmt.codeHL c p exits far))
    (go : ∀ tgt : Nat, Placed prog at_ (t ++ [.jmpc cc tgt, .nop, .nop]) →
      StepsIn (ovf.In Gd) ovf.hid prog ks s { runOps t s with pc := if tk then tgt else at_ + t.length + 3 })
    (hAn : AtH Gd c sp (Stmt.liveL c.al.dead ex (Stmt.liveL c.al.dead ex out rest) near) e m (runOps t s))
    (hAf : AtH Gd c sp (Stmt.liveL c.al.dead ex (Stmt.liveL c.al.dead ex out rest) far) e m (runOps t s))
    (hK : KeepH ovf Gd c n sp false s (runOps t s))
    (hx : (match execG Gd P f top (if tk then far else near) e m with
      | some (.done, e', m') => execG Gd P f top rest e' m'
      | r => r) = some (r, e', m')) (hna : r = .abort → ovf.full)
    (hokn : Stmt.okHL ar arr n near = true) (hokf : Stmt.okHL ar arr n far = true)
    (hckn : c.al.okL ex (Stmt.liveL c.al.dead ex out rest) near = true)
    (hckf : c.al.okL ex (Stmt.liveL c.al.dead ex out rest) far = true)
    (hcalls : cl = false → Stmt.callsL near = false ∧ Stmt.callsL far = false)
    (hcrn : CallRoom Gd ovf.hid ks chk need lim sp near) (hcrf : CallRoom Gd ovf.hid ks chk need lim sp far)
    (hex : ∀ d, Below n (ex.getD d 0)) (hout : Below n out) :
    EndH prog ks ovf Gd c n sp (Stmt.callsL full) at_ (Stmt.codeHL c at_ exits full).length exits ex out r e' m' s := by
  have hP1 : Placed prog at_ (brCode at_ t cc exits far (fun p => Stmt.codeHL c p exits near) (fun p => Stmt.codeHL c p exits far)) := by
    have := H.placed; rw [H.code] at this; rw [← hcode]; exact this.left
  have hbl := Stmt.liveL_below c.al.dead rest ex out H.ok hex hout
  cases hr1 : execG Gd P f top (if tk then far else near) e m with
  | none => rw [hr1] at hx; simp at hx
  | some y =>
  obtain ⟨r1, e1, m1⟩ := y
  rw [hr1] at hx
  have hna1 : r1 = .abort → ovf.full := by
    intro h; subst h; simp only [Option.some.injEq, Prod.mk.injEq] at hx; exact hna hx.1.symm
  have hf0 : ∃ f0, f = f0 + 1 := by
    cases f with
    | zero => simp [execG] at hr1
    | succ f0 => exact ⟨f0, rfl⟩
  -- the near side, behind the jump
  have hnear : tk = false → ∀ tgt cn, cn = Stmt.codeHL c (at_ + t.length + 3) exits near →
      Placed prog at_ (t ++ [.jmpc cc tgt, .nop, .nop]) → Placed prog (at_ + t.length + 3) cn →
      (∀ u : St, u.pc = at_ + t.length + 3 + cn.length → u.Quiet → u.jump = none → u.trap = false →
        StepsIn (ovf.In Gd) ovf.hid prog ks u { u with pc := at_ + cst.length }) →
      EndH prog ks ovf Gd c n sp (Stmt.callsL full) at_ (Stmt.codeHL c at_ exits full).length exits ex out r e' m' s := by
    intro htk tgt cn hcn hPt hPn hfin
    subst hcn
    rw [htk, if_neg Bool.false_ne_true] at hr1
    have hrun := go tgt hPt
    rw [htk, if_neg Bool.false_ne_true] at hrun
    exact hs_part ih H hrun (hK.pc _)
      (ih.2 near e m r1 e1 m1 _ exits ex _ _ hr1 hna1 hokn hckn hex hbl hPn rfl hcrn (hAn.pc _)) (fun h => (hcalls h).1)
      hfin hx hna hex hout
  unfold brCode at hP1
  have hlen : cst.length = _ := congrArg List.length hcode
  unfold brCode at hlen
  split at hP1
  · -- nothing on the far side
    simp only at hlen
    have hl2 : at_ + t.length + 3 + (Stmt.codeHL c (at_ + t.length + 3) exits near).length =
        at_ + cst.length := by rw [hlen]; simp; omega
    cases htk : tk with
    | false =>
      refine hnear htk _ _ rfl hP1.left (Placed.move hP1.right (by simp; omega)) fun u hu _ _ _ => ?_
      rw [← hl2, ← hu]; exact StepsIn.refl _
    | true =>
      have hrun := go _ hP1.left
      rw [htk, if_pos rfl] at hrun hr1
      obtain ⟨f0, rfl⟩ := hf0
      simp only [execG, Option.some.injEq, Prod.mk.injEq] at hr1
      obtain ⟨rfl, rfl, rfl⟩ := hr1
      rw [Stmt.liveL] at hAf
      exact hs_seq ih H hrun hl2 (hAf.pc _) (hK.pc _).mono hx hna hex hout
  · -- one `exit` on the far side
    rename_i d
    simp only at hlen
    cases htk : tk with
    | false =>
      refine hnear htk _ _ rfl hP1.left (Placed.move hP1.right (by simp; omega)) fun u hu _ _ _ => ?_
      rw [show at_ + cst.length = u.pc by rw [hlen, hu]; simp; omega]; exact StepsIn.refl _
    | true =>
      have hrun := go _ hP1.left
      rw [htk, if_pos rfl] at hrun hr1
      obtain ⟨f0, rfl⟩ := hf0
      simp only [execG, Option.some.injEq, Prod.mk.injEq] at hr1
      obtain ⟨rfl, rfl, rfl⟩ := hr1
      simp only [Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      rw [Stmt.liveL, Stmt.live] at hAf
      exact .inr ⟨_, hrun, hAf.pc _, (hK.pc _).mono, rfl, trivial⟩
  · -- both sides
    simp only at hlen
    have hPn := hP1.left.left.right
    have hPj := hP1.left.right.three
    have hPf := hP1.right
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen hPj hPf
    cases htk : tk with
    | false =>
      refine hnear htk _ _ rfl hP1.left.left.left (Placed.move hPn (by simp; omega)) fun u hu hq hj' ht' => ?_
      refine .jump3 (hu.trans (by omega)) hPj.1 hPj.2.1 hPj.2.2 rfl hj' ht' fun f' => ?_
      rw [run_jmp prog u _ _ f' (hu.trans (by omega)) hPj.1 hPj.2.1 hPj.2.2 hq hj' ht']
      rw [hlen]; congr 2; omega
    | true =>
      have hrun := go _ hP1.left.left.left
      rw [htk, if_pos rfl] at hrun hr1
      refine hs_part ih H hrun (hK.pc _)
        (ih.2 far e m r1 e1 m1 _ exits ex _ _ hr1 hna1 hokf hckf hex hbl (Placed.move hPf (by omega)) rfl hcrf (hAf.pc _))
        (fun h => (hcalls h).2) (fun u hu _ _ _ => ?_) hx hna hex hout
      rw [show at_ + cst.length = u.pc by rw [hlen, hu]; omega]; exact StepsIn.refl _

/-- Straight code with a jump behind it, at the place the code was made for. -/
theorem go_at {at_ : Nat} {t : List Op} {cc : Cond} {tk : Bool} {s : St} (hts : ∀ op ∈ t, op.straight)
    (hpc : s.pc = at_) (hj : s.jump = none) (htr : s.trap = false) (hq : (runOps t s).Quiet) (hj' : (runOps t s).jump = none)
    (ht' : (runOps t s).trap = false) (hcc : cc.on (runOps t s).flags.1 (runOps t s).flags.2 = tk) (tgt : Nat)
    (hPt : Placed prog at_ (t ++ [.jmpc cc tgt, .nop, .nop])) {R : Nat → Prop} {H : String → Nat → Prop} (hno : noPut t = true) :
    StepsIn R H prog ks s { runOps t s with pc := if tk then tgt else at_ + t.length + 3 } := by
  have h3 := hPt.right.three
  refine (StepsIn.seg0 hPt.left hts hpc hj htr hno).trans (.jump3 rfl h3.1 h3.2.1 h3.2.2 rfl hj' ht' fun f' => ?_)
  refine (run_jmpc prog { runOps t s with pc := at_ + t.length } _ cc tgt f' rfl h3.1 h3.2.1 h3.2.2 hq hj' ht').trans ?_
  simp only [hcc]

omit [Vspa.Backend.Outs] in
theorem step_below {ar : String → Option Nat} {arr : Bool} {n l i : Nat} {op1 op : Binary} {v : Word} {y : Operand}
    (h : Stmt.okHL ar arr n [.assign l (.binary op1 (.loc i) (.const v)), .assign l (.binary op (.loc l) y)] = true) :
    l < n ∧ ∀ j, y.uses.has j = true → j < n := by
  simp only [Stmt.okHL, Stmt.okH, Rvalue.okA, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, fun j hj => ?_⟩
  have h2 := h.2
  cases y with
  | const v => simp [Operand.uses, LSet.not_has_zero] at hj
  | loc k =>
    simp only [Operand.uses, LSet.has_one, decide_eq_true_eq] at hj
    subst hj
    simp [Rvalue.okR, Operand.ok] at h2
    omega

/-- A `cond` that became a move, whatever its test. -/
theorem hs_move {f : Nat} (ih : HSim P prog ks ar chk need ovf Gd lim c arr n sp top f) (hF : FrameAt Gd lim c arr n sp top)
    (hal : c.al.Good) {e e' : Nat → Word} {m m' : Nat → Half} {r : Res} {at_ : Nat} {exits : List Nat} {ex : List LSet} {out : LSet}
    {full rest a b : List Stmt} {cst : List Op} {cl tk : Bool} {s : St} {T : List Op × Op × Cond} {X : Word} {Y : FlagY}
    (H : Head prog ks ar chk need ovf Gd lim c arr n sp at_ exits ex out full rest cst cl)
    (hmv : moveOf c.al T a b = some cst) (hS : SameBut Scr NoA s (runOps T.1 s)) (hT : ∀ o ∈ T.1 ++ [T.2.1], o.straight)
    (hTn : noPut (T.1 ++ [T.2.1]) = true) (hc : Compares (runOps T.1 s) T.2.1 X Y) (hh : T.2.2.on X Y = tk) (hpc : s.pc = at_)
    (hAa : AtH Gd c sp (Stmt.liveL c.al.dead ex (Stmt.liveL c.al.dead ex out rest) a) e m s)
    (hAb : AtH Gd c sp (Stmt.liveL c.al.dead ex (Stmt.liveL c.al.dead ex out rest) b) e m s)
    (hx : (match execG Gd P f top (if tk then a else b) e m with
      | some (.done, e', m') => execG Gd P f top rest e' m'
      | r => r) = some (r, e', m')) (hna : r = .abort → ovf.full)
    (hoa : Stmt.okHL ar arr n a = true) (hob : Stmt.okHL ar arr n b = true)
    (hca : c.al.okL ex (Stmt.liveL c.al.dead ex out rest) a = true)
    (hcb : c.al.okL ex (Stmt.liveL c.al.dead ex out rest) b = true)
    (hex : ∀ d, Below n (ex.getD d 0)) (hout : Below n out) :
    EndH prog ks ovf Gd c n sp (Stmt.callsL full) at_ (Stmt.codeHL c at_ exits full).length exits ex out r e' m' s := by
  -- both kinds: one local is set, and it is in a register
  have two : ∃ l v d, (∀ y, execG Gd P f top (if tk then a else b) e m = some y → y = (.done, setL e l v, m)) ∧
      HoldsAt c.al (Stmt.liveL c.al.dead ex out rest) (setL e l v) (runOps cst s) ∧ c.al.home l = .reg d ∧ SameBut (Form d) NoA s (runOps cst s) ∧
      (∀ o ∈ cst, o.straight) ∧ noPut cst = true := by
    unfold moveOf at hmv
    split at hmv
    case h_3 =>
      obtain ⟨w, hs, hmv⟩ := Option.bind_eq_some_iff.mp hmv
      obtain ⟨z, l, op1, i, v, op, y⟩ := w
      have hln : l < n ∧ ∀ j, y.uses.has j = true → j < n := by
        have h1 := (twoStep_sides hs).2.2.1
        cases z
        · rw [show b = _ from h1] at hob; exact step_below hob
        · rw [show a = _ from h1] at hoa; exact step_below hoa
      obtain ⟨h1, d, hd, h2⟩ := stepOp_ok hal (by rw [hAa.sp]; exact hF.fits) hS hc hh hs hmv hln.1 hln.2
        (Stmt.liveL_below _ rest ex out H.ok hex hout) hca hcb hAa.holds hAb.holds
      exact ⟨l, _, d, fun y h3 => twoStep_exec hs tk e m h3, h1, hd, h2, stepCode_straight hT hmv, stepCode_no hTn hmv⟩
    case h_1 l o1 o2 hs =>
      have hln : l < n := by
        unfold selectOf at hs
        split at hs
        · split at hs
          · cases hs; simp only [Stmt.okHL, Stmt.okH, Bool.and_eq_true, decide_eq_true_eq] at hoa; exact hoa.1.1
          · cases hs
        · cases hs; simp only [Stmt.okHL, Stmt.okH, Bool.and_eq_true, decide_eq_true_eq] at hoa; exact hoa.1.1
        · cases hs; simp only [Stmt.okHL, Stmt.okH, Bool.and_eq_true, decide_eq_true_eq] at hob; exact hob.1.1
        · cases hs
      obtain ⟨h1, d, hd, h2⟩ := condSelect_ok hal (by rw [hAa.sp]; exact hF.fits) hS hc hh hs hmv hln
        (Stmt.liveL_below _ rest ex out H.ok hex hout) hca hcb hAa.holds hAb.holds
      exact ⟨l, _, d, fun y h3 => selectOf_exec' hs tk e m h3, h1, hd, h2, selectCode_straight hT hmv, selectCode_no hTn hmv⟩
    case h_2 w _ hs =>
      obtain ⟨z, l, op, x, y⟩ := w
      have hln : l < n := by
        have h1 := (opOf_sides hs).2.1
        cases z
        · rw [show b = _ from h1] at hob; simp only [Stmt.okHL, Stmt.okH, Bool.and_eq_true, decide_eq_true_eq] at hob; exact hob.1.1
        · rw [show a = _ from h1] at hoa; simp only [Stmt.okHL, Stmt.okH, Bool.and_eq_true, decide_eq_true_eq] at hoa; exact hoa.1.1
      obtain ⟨h1, d, hd, h2⟩ := condOp_ok hal (by rw [hAa.sp]; exact hF.fits) hS hc hh hs hmv hln
        (Stmt.liveL_below _ rest ex out H.ok hex hout) hca hcb hAa.holds hAb.holds
      exact ⟨l, _, d, fun y h3 => opOf_exec hs tk e m h3, h1, hd, h2, opCode_straight hT hmv, opCode_no hTn hmv⟩
  obtain ⟨l, v, d, hex1, h1, hd, h2, hst, hnp⟩ := two
  have hPc := H.placed
  rw [H.code] at hPc
  have hrun := straight_run (ks := ks) (R := ovf.In Gd) (H := ovf.hid) hPc.left hst hpc hAa.jump hAa.trap (onePut_of_all hnp) (.of_eq h2.mem)
  cases h3 : execG Gd P f top (if tk then a else b) e m with
  | none => rw [h3] at hx; simp at hx
  | some y =>
  rw [h3, hex1 y h3] at hx
  have hK : KeepH ovf Gd c n sp false s (runOps cst s) :=
    ⟨h2.keeps.rs, fun x _ => h2.a x (fun h => h), fun j hj hl => h2.g j (fun h => by
      rcases h with h | h | h
      · exact hl l (by rw [hd, h])
      · exact (home_g7 hj).1 h
      · exact (home_g7 hj).2 h), fun h _ _ _ => congrFun h2.mem h⟩
  exact hs_seq ih H hrun rfl ⟨h2.sp.trans hAa.sp, h2.quiet, h2.keeps.jump.trans hAa.jump, h2.keeps.trap.trans hAa.trap, h1,
    fun h hg => (congrFun h2.mem h).trans (hAa.agree h hg)⟩ (hK.pc _).mono hx hna hex hout

theorem hs_cond {f : Nat} (ih : HSim P prog ks ar chk need ovf Gd lim c arr n sp top f) (hF : FrameAt Gd lim c arr n sp top) (hal : c.al.Good)
    (o : Operand) (a b rest : List Stmt) :
    HS P prog ks ar chk need ovf Gd lim c arr n sp top (f + 1) (.cond o a b :: rest) := by
  have hnf : fusedHd c.al (.cond o a b :: rest) = false := rfl
  intro e m r e' m' at_ exits ex out s hx hna hok hck hex hout hP hpc hcr hA
  have hok' := hok; have hck' := hck
  simp only [Stmt.okHL, Stmt.okH, Bool.and_eq_true] at hok'
  obtain ⟨⟨⟨-, hoa⟩, hob⟩, -⟩ := hok'
  rw [okL_cons hnf, Alloc.okS] at hck'
  simp only [Bool.and_eq_true] at hck'
  obtain ⟨⟨⟨hro, hca⟩, hcb⟩, -⟩ := hck'
  have hA' := hA
  rw [Stmt.liveL, Stmt.live] at hA'
  obtain ⟨h1, h2, h3⟩ := testZero_ok (al := c.al) (e := e) hA.quiet o fun i hi =>
    Held.inHome (hA'.holds i (by rw [LSet.has_or, hi]; rfl)) (Alloc.reads_home hro hi)
  have hne : Cond.on .ne (runOps (testZero c.al o) s).flags.1 (runOps (testZero c.al o) s).flags.2 = decide (o.val e ≠ 0#32) := by
    rw [h2]; simp [Cond.holds, bne, BEq.beq]
  have hAt : AtH Gd c sp (Stmt.liveL c.al.dead ex (Stmt.liveL c.al.dead ex out rest) a |||
      Stmt.liveL c.al.dead ex (Stmt.liveL c.al.dead ex out rest) b) e m (runOps (testZero c.al o) s) :=
    ⟨h1.sp.trans hA.sp, h1.quiet, h1.keeps.jump.trans hA.jump, h1.keeps.trap.trans hA.trap, fun i hi => by
      have h0 : Held c.al e s i := hA'.holds i (by rw [LSet.has_or, hi, Bool.or_true])
      refine h1.held h0 (fun r hr h => ?_) fun _ _ h => h
      subst h
      exact hal.s0 i hr, fun h hh => (congrFun h1.mem h).trans (hA.agree h hh)⟩
  have hAa := hAt.mono (S := Stmt.liveL c.al.dead ex (Stmt.liveL c.al.dead ex out rest) a) fun i hi => by rw [LSet.has_or, hi]; rfl
  have hAb := hAt.mono (S := Stmt.liveL c.al.dead ex (Stmt.liveL c.al.dead ex out rest) b) fun i hi => by rw [LSet.has_or, hi, Bool.or_true]
  have hKt : KeepH ovf Gd c n sp false s (runOps (testZero c.al o) s) :=
    ⟨h1.keeps.rs, fun x _ => h1.a x (fun h => h), fun j hj _ => h1.g j (home_g7 hj).1, fun h _ _ _ => congrFun h1.mem h⟩
  have hcalls : (Stmt.cond o a b).calls = false → Stmt.callsL a = false ∧ Stmt.callsL b = false := fun h => by
    simpa only [Stmt.calls, Bool.or_eq_false_iff] using h
  dsimp only [execG] at hx
  cases hmv : moveOf c.al (wordTest c.al o) a b with
  | some ops =>
    obtain ⟨g1, g2⟩ := src_ok (al := c.al) (e := e) hA.quiet scr0 o fun i hi =>
      Held.inHome (hA'.holds i (by rw [LSet.has_or, hi]; rfl)) (Alloc.reads_home hro hi)
    have hB := hA'.mono (S := Stmt.liveL c.al.dead ex (Stmt.liveL c.al.dead ex out rest) a ||| Stmt.liveL c.al.dead ex (Stmt.liveL c.al.dead ex out rest) b)
      fun i hi => by rw [LSet.has_or, hi, Bool.or_true]
    have H := Head.of hnf hok hck hP hcr
    rw [show Stmt.codeH c at_ exits (.cond o a b) = ops by rw [Stmt.codeH, hmv]] at H
    refine hs_move ih hF hal H hmv (tk := decide (o.val e ≠ 0#32)) (g1.mono (fun _ h => .inl h) fun _ h => h) (fun x hx' => ?_)
      ?_ (compares_cmpi g1.quiet _ _) (by rw [g2]; simp [wordTest, Cond.holds, bne, BEq.beq]) hpc
      (hB.mono fun i hi => by rw [LSet.has_or, hi]; rfl) (hB.mono fun i hi => by rw [LSet.has_or, hi, Bool.or_true]) ?_ hna hoa hob hca hcb hex hout
    · rcases List.mem_append.mp hx' with h | h
      · exact (srcCode_in c.al _ _ x h).1
      · cases List.mem_singleton.mp h; rfl
    · exact noPut_append.mpr ⟨srcCode_no _ _ _, rfl⟩
    · rw [show (if decide (o.val e ≠ 0#32) = true then a else b) = if o.val e ≠ 0#32 then a else b by
        by_cases hz : o.val e = 0#32 <;> simp [hz]]
      exact hx
  | none =>
  by_cases hs : farA a b = true
  · refine hs_branch ih (Head.of hnf hok hck hP hcr) (far := a) (near := b) (tk := decide (o.val e ≠ 0#32)) (cc := .ne)
      (by rw [Stmt.codeH, hmv]; simp only [if_pos hs]) (fun tgt hPt => go_at (testZero_straight _ _) hpc hA.jump hA.trap hAt.quiet hAt.jump hAt.trap hne tgt hPt (noPut_append.mpr ⟨srcCode_no _ _ _, rfl⟩)) hAb hAa hKt ?_ hna hob hoa hcb hca
      (fun h => (hcalls h).symm) (CallRoom.cond_b hcr) (CallRoom.cond_a hcr) hex hout
    rw [show (if decide (o.val e ≠ 0#32) = true then a else b) = if o.val e ≠ 0#32 then a else b by
      by_cases hz : o.val e = 0#32 <;> simp [hz]]
    exact hx
  · refine hs_branch ih (Head.of hnf hok hck hP hcr) (far := b) (near := a) (tk := decide (o.val e = 0#32)) (cc := .eq)
      (by rw [Stmt.codeH, hmv]; simp only [if_neg hs]) (fun tgt hPt => go_at (testZero_straight _ _) hpc hA.jump hA.trap hAt.quiet hAt.jump hAt.trap h3 tgt hPt (noPut_append.mpr ⟨srcCode_no _ _ _, rfl⟩)) hAa hAb hKt ?_ hna hoa hob hca hcb
      hcalls (CallRoom.cond_a hcr) (CallRoom.cond_b hcr) hex hout
    rw [show (if decide (o.val e = 0#32) = true then b else a) = if o.val e ≠ 0#32 then a else b by
      by_cases hz : o.val e = 0#32 <;> simp [hz]]
    exact hx

theorem hs_block {f : Nat} (ih : HSim P prog ks ar chk need ovf Gd lim c arr n sp top f)
    (b rest : List Stmt) : HS P prog ks ar chk need ovf Gd lim c arr n sp top (f + 1) (.block b :: rest) := by
  have hnf : fusedHd c.al (.block b :: rest) = false := rfl
  intro e m r e' m' at_ exits ex out s hx hna hok hck hex hout hP hpc hcr hA
  have hok' := hok; have hck' := hck; have hP' := hP
  simp only [Stmt.okHL, Stmt.okH, Bool.and_eq_true] at hok'
  rw [okL_cons hnf, Alloc.okS, Bool.and_eq_true] at hck'
  have hbl := Stmt.liveL_below c.al.dead rest ex out hok'.2 hex hout
  obtain ⟨nb, hnb⟩ : ∃ x, x = (Stmt.codeHL c at_ (0 :: exits) b).length := ⟨_, rfl⟩
  have hcode : Stmt.codeH c at_ exits (.block b) = Stmt.codeHL c at_ ((at_ + nb) :: exits) b := by rw [Stmt.codeH, hnb]
  have hlen : (Stmt.codeHL c at_ ((at_ + nb) :: exits) b).length = nb := by
    rw [hnb]; exact Stmt.codeHL_len c c rfl rfl b _ _ _ _
  rw [codeHL_cons hnf, hcode] at hP'
  rw [Stmt.liveL, Stmt.live] at hA
  dsimp only [execG] at hx
  cases h1 : execG Gd P f top b e m with
  | none => rw [h1] at hx; simp at hx
  | some y =>
  obtain ⟨r1, e1, m1⟩ := y
  rw [h1] at hx
  have hna1 : r1 = .abort → ovf.full := by
    intro h; subst h; simp only [Option.some.injEq, Prod.mk.injEq] at hx; exact hna hx.1.symm
  have hE := ih.2 b e m r1 e1 m1 at_ ((at_ + nb) :: exits) (Stmt.liveL c.al.dead ex out rest :: ex) _ s h1 hna1 hok'.1 hck'.1
    (fun d => by cases d with | zero => exact hbl | succ d => exact hex d) hbl hP'.left hpc hcr.block hA
  rw [hlen] at hE
  have hend : at_ + nb = at_ + (Stmt.codeH c at_ exits (.block b)).length := by rw [hcode, hlen]
  -- `exit 0` is the block's normal end
  have hE' : ∀ r2, (r1 = .done ∨ r1 = .exit 0) ∧ r2 = .done ∨ (∃ d, r1 = .exit (d + 1) ∧ r2 = .exit d) ∨ (∃ v, r1 = .ret v ∧ r2 = .ret v) →
      EndH prog ks ovf Gd c n sp (Stmt.callsL b) at_ nb exits ex (Stmt.liveL c.al.dead ex out rest) r2 e1 m1 s := by
    intro r2 h
    rcases hE with hE | ⟨u, k1, k2, k3, k4, k5⟩
    · exact .inl hE
    · rcases h with ⟨rfl | rfl, rfl⟩ | ⟨d, rfl, rfl⟩ | ⟨v, rfl, rfl⟩
      · exact .inr ⟨u, k1, k2, k3, k4, k5⟩
      · exact .inr ⟨u, k1, k2, k3, k4, trivial⟩
      · exact .inr ⟨u, k1, k2, k3, k4, trivial⟩
      · exact .inr ⟨u, k1, k2, k3, k4, k5⟩
  have fin : ∀ r2, (r1 = .done ∨ r1 = .exit 0) ∧ r2 = .done ∨ (∃ d, r1 = .exit (d + 1) ∧ r2 = .exit d) ∨ (∃ v, r1 = .ret v ∧ r2 = .ret v) →
      (match (some (r2, e1, m1) : Option (Res × (Nat → Word) × (Nat → Half))) with
        | some (.done, e', m') => execG Gd P f top rest e' m'
        | r => r) = some (r, e', m') →
      EndH prog ks ovf Gd c n sp (Stmt.callsL (.block b :: rest)) at_ (Stmt.codeHL c at_ exits (.block b :: rest)).length exits ex out r e' m' s := fun r2 h2 hx2 => hs_part ih (Head.of hnf hok hck hP hcr) (StepsIn.refl s) (.refl false s) (hE' r2 h2)
    (fun h => by simpa only [Stmt.calls] using h) (fun u hu _ _ _ => by rw [← hend, ← hu]; exact StepsIn.refl _) hx2 hna hex hout
  cases r1 with
  | abort =>
    rcases hE with hE | ⟨_, _, _, _, _, k5⟩
    · exact .inl hE
    · exact k5.elim
  | done => exact fin .done (.inl ⟨.inl rfl, rfl⟩) hx
  | exit d =>
    cases d with
    | zero => exact fin .done (.inl ⟨.inr rfl, rfl⟩) hx
    | succ d => exact fin (.exit d) (.inr (.inl ⟨d, rfl, rfl⟩)) hx
  | ret v => exact fin (.ret v) (.inr (.inr ⟨v, rfl, rfl⟩)) hx

/-! ### A comparison and the branch behind it -/

omit [Vspa.Backend.Outs] in
theorem testCmp0_no (al : Alloc) (imm : Binary → Word → Bool) (op : Binary) (x y : Operand) : noPut (testCmp0 al imm op x y) = true := by
  have two : noPut (srcCode al scr0 x ++ (srcCode al scr1 y ++ [.cmp (srcReg al scr0 x) (srcReg al scr1 y), .nop])) = true :=
    noPut_append.mpr ⟨srcCode_no _ _ _, noPut_append.mpr ⟨srcCode_no _ _ _, rfl⟩⟩
  unfold testCmp0
  split
  · split
    · exact noPut_append.mpr ⟨srcCode_no _ _ _, rfl⟩
    · exact two
  · exact two

omit [Vspa.Backend.Outs] in
theorem testCmp_no (al : Alloc) (imm : Binary → Word → Bool) (op : Binary) (x y : Operand) : noPut (testCmp al imm op x y) = true := by
  unfold testCmp
  split
  · exact noPut_append.mpr ⟨srcCode_no _ _ _, rfl⟩
  · exact testCmp0_no _ _ _ _ _

omit [Vspa.Backend.Outs] in
theorem pairTest_no (al : Alloc) (imm : Binary → Word → Bool) (rv : Rvalue) (a b : List Stmt) : noPut (pairTest al imm rv a b).1 = true := by
  unfold pairTest
  split
  · exact testCmp_no _ _ _ _ _
  · rfl

omit [Vspa.Backend.Outs] in
theorem testCmp0_straight (al : Alloc) (imm : Binary → Word → Bool) (op : Binary) (x y : Operand) :
    ∀ o ∈ testCmp0 al imm op x y, o.straight := by
  have hs := fun t o op h => (srcCode_in al t o op h).1
  have one : ∀ v : Word, ∀ o ∈ [Op.cmpi (srcReg al scr0 x) v, .nop], o.straight := by simp [Op.straight]
  have two : ∀ o ∈ srcCode al scr0 x ++ (srcCode al scr1 y ++ [.cmp (srcReg al scr0 x) (srcReg al scr1 y), .nop]), o.straight := by
    intro o h
    rcases List.mem_append.mp h with h | h
    · exact hs _ _ _ h
    · rcases List.mem_append.mp h with h | h
      · exact hs _ _ _ h
      · have : ∀ o ∈ [Op.cmp (srcReg al scr0 x) (srcReg al scr1 y), .nop], o.straight := by simp [Op.straight]
        exact this o h
  unfold testCmp0
  split
  · split
    · intro o h
      rcases List.mem_append.mp h with h | h
      · exact hs _ _ _ h
      · exact one _ o h
    · exact two
  · exact two

omit [Vspa.Backend.Outs] in
theorem testCmp_straight (al : Alloc) (imm : Binary → Word → Bool) (op : Binary) (x y : Operand) :
    ∀ o ∈ testCmp al imm op x y, o.straight := by
  unfold testCmp
  split
  · next n _ =>
    intro o h
    rcases List.mem_append.mp h with h | h
    · exact (srcCode_in al _ _ o h).1
    · have : ∀ o ∈ [Op.btst (srcReg al scr0 x) n, .nop], o.straight := by simp [Op.straight]
      exact this o h
  · exact testCmp0_straight _ _ _ _ _

omit [Vspa.Backend.Outs] in
/-- The test leaves its operands in the flags. -/
theorem testCmp0_ok {al : Alloc} (hal : al.Good) {imm : Binary → Word → Bool} {e : Nat → Word} {s : St} (hq : s.Quiet)
    (op : Binary) (x y : Operand) (hx : ∀ i, x.uses.has i = true → InHome al e s i)
    (hy : ∀ i, y.uses.has i = true → InHome al e s i) :
    let t := runOps (testCmp0 al imm op x y) s
    SameBut (fun r => r = scr0 ∨ r = scr1) (fun _ => False) s t ∧ t.flags = (x.val e, (y.val e : FlagY)) := by
  obtain ⟨h1, v1⟩ := src_ok hq scr0 x hx
  have two : let t := runOps (srcCode al scr0 x ++ (srcCode al scr1 y ++ [.cmp (srcReg al scr0 x) (srcReg al scr1 y), .nop])) s
      SameBut (fun r => r = scr0 ∨ r = scr1) (fun _ => False) s t ∧ t.flags = (x.val e, (y.val e : FlagY)) := by
    intro t
    obtain ⟨h2, v2⟩ := src_ok h1.quiet scr1 y (fun i hi => h1.inHome (hy i hi) fun r hr h => hal.s0 i (by rw [hr, h]))
    have ht : t = runOps [.cmp (srcReg al scr0 x) (srcReg al scr1 y), .nop] (runOps (srcCode al scr1 y) (runOps (srcCode al scr0 x) s)) := by
      show runOps (_ ++ (_ ++ _)) s = _; rw [runOps_append, runOps_append]
    have va : (runOps (srcCode al scr1 y) (runOps (srcCode al scr0 x) s)).g (srcReg al scr0 x) = x.val e := by
      rw [h2.g _ (srcReg_ne x hal.s1 scr_ne), v1]
    obtain ⟨hp, hf⟩ := h2.quiet
    have key : t.Quiet ∧ t.flags = (x.val e, (y.val e : FlagY)) := by
      rw [ht, ← va, ← v2]
      simp [St.Quiet, runOps, step, Backend.exec, age, hp, hf]
    refine ⟨?_, key.2⟩
    have q := key.1
    rw [ht] at q ⊢
    exact ((h1.mono (fun _ h => .inl h) (fun _ h => h)).trans (h2.mono (fun _ h => .inr h) (fun _ h => h))).trans (.of h2.quiet (by opw) q)
  unfold testCmp0
  split
  · split
    · intro t
      rename_i v _
      have ht : t = runOps [.cmpi (srcReg al scr0 x) v, .nop] (runOps (srcCode al scr0 x) s) := runOps_append _ _ _
      obtain ⟨hp, hf⟩ := h1.quiet
      have key : t.Quiet ∧ t.flags = (x.val e, (v : FlagY)) := by
        rw [ht, ← v1]
        simp [St.Quiet, runOps, step, Backend.exec, age, hp, hf]
      refine ⟨?_, key.2⟩
      have q := key.1
      rw [ht] at q ⊢
      exact (h1.mono (fun _ h => .inl h) (fun _ h => h)).trans (.of h1.quiet (by opw) q)
    · exact two
  · exact two

omit [Vspa.Backend.Outs] in
theorem cmpCond_ok {op : Binary} {a b : Operand} (hc : (Rvalue.binary op a b).compares = true) (ht : testBit op b = none) (x y : Word) :
    (cmpCond op).holds x y = decide (apply op x y ≠ 0#32) ∧ (cmpCondN op).holds x y = !decide (apply op x y ≠ 0#32) := by
  have hb : ∀ t : Bool, decide (bit t ≠ 0#32) = t := by decide
  cases op <;> try (simp only [Rvalue.compares, reduceCtorEq] at hc; done)
  case and =>
    cases b <;> simp_all [Rvalue.compares, testBit]
  · exact ⟨(hb _).symm, by rw [show apply .isEqual x y = bit (x == y) from rfl, hb]; rfl⟩
  · exact ⟨(hb _).symm, by rw [show apply .isBelow x y = bit (x.ult y) from rfl, hb]; exact BitVec.ule_eq_not_ult y x⟩
  · exact ⟨(hb _).symm, by rw [show apply .isLess x y = bit (x.slt y) from rfl, hb]; exact BitVec.sle_eq_not_slt⟩

omit [Vspa.Backend.Outs] in
/-- The test with its two conditions: the word that MIR's `rv` has is not zero, or it is. -/
theorem testPair_ok {al : Alloc} (hal : al.Good) {imm : Binary → Word → Bool} {e : Nat → Word} {s : St} (hq : s.Quiet)
    (op : Binary) (x y : Operand) (hc : (Rvalue.binary op x y).compares = true) (hx : ∀ i, x.uses.has i = true → InHome al e s i)
    (hy : ∀ i, y.uses.has i = true → InHome al e s i) :
    let t := runOps (testCmp al imm op x y) s
    SameBut (fun r => r = scr0 ∨ r = scr1) (fun _ => False) s t ∧
      (cmpCond op).on t.flags.1 t.flags.2 = decide (apply op (x.val e) (y.val e) ≠ 0#32) ∧
      (cmpCondN op).on t.flags.1 t.flags.2 = !decide (apply op (x.val e) (y.val e) ≠ 0#32) := by
  intro t
  cases hb : testBit op y with
  | none =>
    have ht : t = runOps (testCmp0 al imm op x y) s := by show runOps (testCmp al imm op x y) s = _; unfold testCmp; rw [hb]
    obtain ⟨h1, h2⟩ := testCmp0_ok hal (imm := imm) hq op x y hx hy
    rw [← ht] at h1 h2
    rw [h2]
    exact ⟨h1, cmpCond_ok hc hb _ _⟩
  | some n =>
    have hop : op = .and ∧ y = .const (1#32 <<< n) := by
      unfold testBit at hb
      split at hb
      · exact ⟨rfl, by rw [bitOf_eq hb]⟩
      · cases hb
    obtain ⟨rfl, rfl⟩ := hop
    obtain ⟨h1, -, X, Y, h3, h4⟩ := bitCode_ok (al := al) hq x n hx
    have ht : t = { runOps (srcCode al scr0 x) s with flags := (X, Y) } := by
      show runOps (testCmp al imm .and x (.const (1#32 <<< n))) s = _
      unfold testCmp; rw [hb]
      simp only [runOps_append]
      exact h3.nop h1.quiet
    rw [ht]
    exact ⟨h1.flags (X, Y), h4, by rw [show cmpCondN .and = condNot .ne from rfl, condNot_on]; exact congrArg (!·) h4⟩

/-- **A comparison and the branch behind it.** `go`: the way from `s` to the two sides, once the test `t` has run. -/
theorem hs_pair {f : Nat} (ih : HSim P prog ks ar chk need ovf Gd lim c arr n sp top f) (hal : c.al.Good)
    (hdf : ∀ l, c.al.fused.has l = true → c.al.dead.has l = false) {l : Nat} {rv : Rvalue}
    {o : Operand} {a b rest : List Stmt} (hfl : c.al.fused.has l = true) (hnm : pairMove c.al c.imm rv a b = none) {e : Nat → Word} {m : Nat → Half} {r : Res}
    {e' : Nat → Word} {m' : Nat → Half} {at_ : Nat} {exits : List Nat} {ex : List LSet} {out : LSet} {s : St}
    (go : ∀ tk : Bool,
      (pairTest c.al c.imm rv a b).2.1.on (runOps (pairTest c.al c.imm rv a b).1 s).flags.1
        (runOps (pairTest c.al c.imm rv a b).1 s).flags.2 = tk →
      (pairTest c.al c.imm rv a b).2.2.on (runOps (pairTest c.al c.imm rv a b).1 s).flags.1
        (runOps (pairTest c.al c.imm rv a b).1 s).flags.2 = !tk →
      (∀ op ∈ (pairTest c.al c.imm rv a b).1, op.straight) →
      (runOps (pairTest c.al c.imm rv a b).1 s).Quiet → (runOps (pairTest c.al c.imm rv a b).1 s).jump = none →
      (runOps (pairTest c.al c.imm rv a b).1 s).trap = false → ∀ tgt : Nat,
      Placed prog at_ ((pairTest c.al c.imm rv a b).1 ++ [.jmpc (pairTest c.al c.imm rv a b).2.1 tgt, .nop, .nop]) →
      StepsIn (ovf.In Gd) ovf.hid prog ks s { runOps (pairTest c.al c.imm rv a b).1 s with
        pc := if tk then tgt else at_ + (pairTest c.al c.imm rv a b).1.length + 3 })
    (hx : execG Gd P (f + 2) top (.assign l rv :: .cond o a b :: rest) e m = some (r, e', m')) (hna : r = .abort → ovf.full)
    (hok : Stmt.okHL ar arr n (.assign l rv :: .cond o a b :: rest) = true)
    (hck : c.al.okL ex out (.assign l rv :: .cond o a b :: rest) = true)
    (hex : ∀ d, Below n (ex.getD d 0)) (hout : Below n out)
    (hP : Placed prog at_ (Stmt.codeHL c at_ exits (.assign l rv :: .cond o a b :: rest)))
    (hcr : CallRoom Gd ovf.hid ks chk need lim sp (.assign l rv :: .cond o a b :: rest))
    (hA : AtH Gd c sp (Stmt.liveL c.al.dead ex out (.assign l rv :: .cond o a b :: rest)) e m s) :
    EndH prog ks ovf Gd c n sp (Stmt.callsL (.assign l rv :: .cond o a b :: rest)) at_
      (Stmt.codeHL c at_ exits (.assign l rv :: .cond o a b :: rest)).length exits ex out r e' m' s := by
  rw [Alloc.okL, if_pos hfl] at hck
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨hcmp, hrr⟩, huse⟩, hbeh⟩, -⟩, hca⟩, hcb⟩, hcrest⟩ := hck
  simp only [Stmt.okHL, Stmt.okH, Bool.and_eq_true] at hok
  obtain ⟨-, ⟨⟨-, hoa⟩, hob⟩, hrest⟩ := hok
  have H : Head prog ks ar chk need ovf Gd lim c arr n sp at_ exits ex out (.assign l rv :: .cond o a b :: rest) rest
      (pairCode c at_ exits rv a b) (Stmt.callsL a || Stmt.callsL b) :=
    ⟨codeHL_pair hfl _ _ _ _ _ _ _, by simp only [Stmt.callsL, Stmt.calls, Bool.false_or], hrest, hcrest, hP, hcr.tail.tail⟩
  have ho : o.uses = LSet.one l := Nat.eq_of_beq_eq_true huse
  have hol : o = .loc l := by
    cases o with
    | const v => have := congrArg (fun S => LSet.has S l) ho; simp [Operand.uses, LSet.has_one, LSet.not_has_zero] at this
    | loc i =>
      have := congrArg (fun S => LSet.has S l) ho
      simp only [Operand.uses, LSet.has_one, decide_true, decide_eq_true_eq] at this
      rw [this]
  subst hol
  cases rv with
  | use o => simp [Rvalue.compares] at hcmp
  | unary op o => simp [Rvalue.compares] at hcmp
  | load w o => simp [Rvalue.compares] at hcmp
  | elem b i => simp [Rvalue.compares] at hcmp
  | elemH x' b i => simp [Rvalue.compares] at hcmp
  | addrOf i => simp [Rvalue.compares] at hcmp
  | binary op x y =>
  -- the value of the comparison
  rw [execG] at hx
  have hv : (Rvalue.binary op x y).evalG Gd e m top = some (apply op (x.val e) (y.val e)) := by
    cases op <;> simp [Rvalue.compares] at hcmp <;> simp [Rvalue.evalG, Rvalue.eval, canApplyB]
  rw [hv] at hx
  simp only at hx
  rw [execG] at hx
  have hl : ∀ v, (Operand.loc l).val (setL e l v) = v := fun v => by simp [Operand.val, setL]
  rw [hl] at hx
  -- what is live
  have hdl : c.al.dead.has l = false := by
    cases hd : c.al.dead.has l with
    | false => rfl
    | true => rw [hdf l hfl] at hd; cases hd
  let B := Stmt.liveL c.al.dead ex (Stmt.liveL c.al.dead ex out rest) a ||| Stmt.liveL c.al.dead ex (Stmt.liveL c.al.dead ex out rest) b
  have hBl : B.has l = false := hbeh
  have hlive : ∀ i, B.has i = true ∨ (Rvalue.binary op x y).uses.has i = true → Held c.al e s i := fun i hi => by
    refine hA.holds i ?_
    rw [Stmt.liveL, Stmt.live, hdl, if_neg Bool.false_ne_true, LSet.has_or]
    rcases hi with hi | hi
    · have hil : i ≠ l := fun h => by rw [h, hBl] at hi; cases hi
      have : LSet.has (Stmt.liveL c.al.dead ex out (.cond (.loc l) a b :: rest)) i = true := by
        rw [Stmt.liveL, Stmt.live, LSet.has_or, show LSet.has (_ ||| _) i = true from hi, Bool.or_true]
      rw [LSet.has_del, this, LSet.has_one]; simp [hil, Ne.symm hil]
    · rw [hi, Bool.or_true]
  obtain ⟨h1, hcc⟩ := testPair_ok hal (imm := c.imm) hA.quiet op x y hcmp
    (fun i hi => (hlive i (.inr (by simp only [Rvalue.uses, LSet.has_or, hi, Bool.true_or]))).inHome (Alloc.rv_reads_home hrr rfl (by simp only [Rvalue.uses, LSet.has_or, hi, Bool.true_or])))
    (fun i hi => (hlive i (.inr (by simp only [Rvalue.uses, LSet.has_or, hi, Bool.or_true]))).inHome (Alloc.rv_reads_home hrr rfl (by simp only [Rvalue.uses, LSet.has_or, hi, Bool.or_true])))
  generalize hv0 : apply op (x.val e) (y.val e) = v at hx hcc
  have hAt : AtH Gd c sp B (setL e l v) m (runOps (testCmp c.al c.imm op x y) s) :=
    ⟨h1.sp.trans hA.sp, h1.quiet, h1.keeps.jump.trans hA.jump, h1.keeps.trap.trans hA.trap, fun i hi => by
      have hil : i ≠ l := fun h => by rw [h, hBl] at hi; cases hi
      have h0 : Held c.al (setL e l v) s i := by
        have := hlive i (.inl hi)
        unfold Held at this ⊢
        rw [show setL e l v i = e i by simp [setL, hil]]; exact this
      refine h1.held h0 (fun r hr h => ?_) fun _ _ h => h
      rcases h with h | h <;> subst h
      · exact hal.s0 i hr
      · exact hal.s1 i hr, fun h hh => (congrFun h1.mem h).trans (hA.agree h hh)⟩
  have hAa := hAt.mono (S := Stmt.liveL c.al.dead ex (Stmt.liveL c.al.dead ex out rest) a) fun i hi => by
    show LSet.has (_ ||| _) i = true; rw [LSet.has_or, hi]; rfl
  have hAb := hAt.mono (S := Stmt.liveL c.al.dead ex (Stmt.liveL c.al.dead ex out rest) b) fun i hi => by
    show LSet.has (_ ||| _) i = true; rw [LSet.has_or, hi, Bool.or_true]
  have hKt : KeepH ovf Gd c n sp false s (runOps (testCmp c.al c.imm op x y) s) :=
    ⟨h1.keeps.rs, fun x _ => h1.a x (fun h => h), fun j hj _ => h1.g j (fun h => h.elim (home_g7 hj).1 (home_g7 hj).2),
      fun h _ _ _ => congrFun h1.mem h⟩
  have hcalls : (Stmt.callsL a || Stmt.callsL b) = false → Stmt.callsL a = false ∧ Stmt.callsL b = false := fun h => by
    simpa only [Bool.or_eq_false_iff] using h
  by_cases hs : farA a b = true
  · have hT : pairTest c.al c.imm (.binary op x y) a b = (testCmp c.al c.imm op x y, cmpCond op, cmpCondN op) := by
      simp only [pairTest, if_pos hs]
    rw [hT] at go
    refine hs_branch ih H (far := a) (near := b) (tk := decide (v ≠ 0#32)) (cc := cmpCond op)
      (by unfold pairCode; rw [hT, hnm]; simp only [if_pos hs]) (go _ hcc.1 hcc.2 (testCmp_straight _ _ _ _ _) hAt.quiet hAt.jump hAt.trap) hAb hAa hKt ?_ hna hob hoa hcb hca
      (fun h => (hcalls h).symm) (CallRoom.cond_b hcr.tail) (CallRoom.cond_a hcr.tail) hex hout
    rw [show (if decide (v ≠ 0#32) = true then a else b) = if v ≠ 0#32 then a else b by by_cases hz : v = 0#32 <;> simp [hz]]
    exact hx
  · have hT : pairTest c.al c.imm (.binary op x y) a b = (testCmp c.al c.imm op x y, cmpCondN op, cmpCond op) := by
      simp only [pairTest, if_neg hs]
    rw [hT] at go
    refine hs_branch ih H (far := b) (near := a) (tk := !decide (v ≠ 0#32)) (cc := cmpCondN op)
      (by unfold pairCode; rw [hT, hnm]; simp only [if_neg hs]) (go _ hcc.2 (by rw [Bool.not_not]; exact hcc.1) (testCmp_straight _ _ _ _ _) hAt.quiet hAt.jump hAt.trap) hAa hAb hKt ?_ hna hoa hob hca hcb
      hcalls (CallRoom.cond_a hcr.tail) (CallRoom.cond_b hcr.tail) hex hout
    rw [show (if (!decide (v ≠ 0#32)) = true then b else a) = if v ≠ 0#32 then a else b by by_cases hz : v = 0#32 <;> simp [hz]]
    exact hx

/-- **A comparison and the branch behind it, as a move.** -/
theorem hs_pairMove {f : Nat} (ih : HSim P prog ks ar chk need ovf Gd lim c arr n sp top f) (hF : FrameAt Gd lim c arr n sp top) (hal : c.al.Good)
    (hdf : ∀ l, c.al.fused.has l = true → c.al.dead.has l = false) {l : Nat} {rv : Rvalue}
    {o : Operand} {a b rest : List Stmt} (hfl : c.al.fused.has l = true) {ops : List Op} (hmv : pairMove c.al c.imm rv a b = some ops) {e : Nat → Word} {m : Nat → Half} {r : Res}
    {e' : Nat → Word} {m' : Nat → Half} {at_ : Nat} {exits : List Nat} {ex : List LSet} {out : LSet} {s : St}
    (hx : execG Gd P (f + 2) top (.assign l rv :: .cond o a b :: rest) e m = some (r, e', m')) (hna : r = .abort → ovf.full)
    (hok : Stmt.okHL ar arr n (.assign l rv :: .cond o a b :: rest) = true)
    (hck : c.al.okL ex out (.assign l rv :: .cond o a b :: rest) = true)
    (hex : ∀ d, Below n (ex.getD d 0)) (hout : Below n out)
    (hP : Placed prog at_ (Stmt.codeHL c at_ exits (.assign l rv :: .cond o a b :: rest)))
    (hcr : CallRoom Gd ovf.hid ks chk need lim sp (.assign l rv :: .cond o a b :: rest))
    (hpc : s.pc = at_)
    (hA : AtH Gd c sp (Stmt.liveL c.al.dead ex out (.assign l rv :: .cond o a b :: rest)) e m s) :
    EndH prog ks ovf Gd c n sp (Stmt.callsL (.assign l rv :: .cond o a b :: rest)) at_
      (Stmt.codeHL c at_ exits (.assign l rv :: .cond o a b :: rest)).length exits ex out r e' m' s := by
  rw [Alloc.okL, if_pos hfl] at hck
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨hcmp, hrr⟩, huse⟩, hbeh⟩, -⟩, hca⟩, hcb⟩, hcrest⟩ := hck
  simp only [Stmt.okHL, Stmt.okH, Bool.and_eq_true] at hok
  obtain ⟨-, ⟨⟨-, hoa⟩, hob⟩, hrest⟩ := hok
  have H : Head prog ks ar chk need ovf Gd lim c arr n sp at_ exits ex out (.assign l rv :: .cond o a b :: rest) rest
      (pairCode c at_ exits rv a b) (Stmt.callsL a || Stmt.callsL b) :=
    ⟨codeHL_pair hfl _ _ _ _ _ _ _, by simp only [Stmt.callsL, Stmt.calls, Bool.false_or], hrest, hcrest, hP, hcr.tail.tail⟩
  have ho : o.uses = LSet.one l := Nat.eq_of_beq_eq_true huse
  have hol : o = .loc l := by
    cases o with
    | const v => have := congrArg (fun S => LSet.has S l) ho; simp [Operand.uses, LSet.has_one, LSet.not_has_zero] at this
    | loc i =>
      have := congrArg (fun S => LSet.has S l) ho
      simp only [Operand.uses, LSet.has_one, decide_true, decide_eq_true_eq] at this
      rw [this]
  subst hol
  cases rv with
  | use o => simp [Rvalue.compares] at hcmp
  | unary op o => simp [Rvalue.compares] at hcmp
  | load w o => simp [Rvalue.compares] at hcmp
  | elem b i => simp [Rvalue.compares] at hcmp
  | elemH x' b i => simp [Rvalue.compares] at hcmp
  | addrOf i => simp [Rvalue.compares] at hcmp
  | binary op x y =>
  -- the value of the comparison
  rw [execG] at hx
  have hv : (Rvalue.binary op x y).evalG Gd e m top = some (apply op (x.val e) (y.val e)) := by
    cases op <;> simp [Rvalue.compares] at hcmp <;> simp [Rvalue.evalG, Rvalue.eval, canApplyB]
  rw [hv] at hx
  simp only at hx
  rw [execG] at hx
  have hl : ∀ v, (Operand.loc l).val (setL e l v) = v := fun v => by simp [Operand.val, setL]
  rw [hl] at hx
  -- what is live
  have hdl : c.al.dead.has l = false := by
    cases hd : c.al.dead.has l with
    | false => rfl
    | true => rw [hdf l hfl] at hd; cases hd
  let B := Stmt.liveL c.al.dead ex (Stmt.liveL c.al.dead ex out rest) a ||| Stmt.liveL c.al.dead ex (Stmt.liveL c.al.dead ex out rest) b
  have hBl : B.has l = false := hbeh
  have hlive : ∀ i, B.has i = true ∨ (Rvalue.binary op x y).uses.has i = true → Held c.al e s i := fun i hi => by
    refine hA.holds i ?_
    rw [Stmt.liveL, Stmt.live, hdl, if_neg Bool.false_ne_true, LSet.has_or]
    rcases hi with hi | hi
    · have hil : i ≠ l := fun h => by rw [h, hBl] at hi; cases hi
      have : LSet.has (Stmt.liveL c.al.dead ex out (.cond (.loc l) a b :: rest)) i = true := by
        rw [Stmt.liveL, Stmt.live, LSet.has_or, show LSet.has (_ ||| _) i = true from hi, Bool.or_true]
      rw [LSet.has_del, this, LSet.has_one]; simp [hil, Ne.symm hil]
    · rw [hi, Bool.or_true]
  have hcrv : pairCode c at_ exits (.binary op x y) a b = ops := by unfold pairCode; rw [hmv]
  -- the test, whichever it is
  have test : ∃ T : List Op × Op × Cond, moveOf c.al T a b = some ops ∧ SameBut Scr NoA s (runOps T.1 s) ∧ (∀ o ∈ T.1 ++ [T.2.1], o.straight) ∧
      noPut (T.1 ++ [T.2.1]) = true ∧ ∃ X Y, Compares (runOps T.1 s) T.2.1 X Y ∧ T.2.2.on X Y = decide (apply op (x.val e) (y.val e) ≠ 0#32) := by
   have hrx : ∀ i, x.uses.has i = true → InHome c.al e s i := fun i hi => (hlive i (.inr (by simp only [Rvalue.uses, LSet.has_or, hi, Bool.true_or]))).inHome (Alloc.rv_reads_home hrr rfl (by simp only [Rvalue.uses, LSet.has_or, hi, Bool.true_or]))
   have hry : ∀ i, y.uses.has i = true → InHome c.al e s i := fun i hi => (hlive i (.inr (by simp only [Rvalue.uses, LSet.has_or, hi, Bool.or_true]))).inHome (Alloc.rv_reads_home hrr rfl (by simp only [Rvalue.uses, LSet.has_or, hi, Bool.or_true]))
   unfold pairMove at hmv
   simp only at hmv
   split at hmv
   · next n hb =>
     have hop : op = .and ∧ y = .const (1#32 <<< n) := by
       unfold testBit at hb
       split at hb
       · exact ⟨rfl, by rw [bitOf_eq hb]⟩
       · cases hb
     obtain ⟨rfl, rfl⟩ := hop
     obtain ⟨h1, h2, h3⟩ := bitCode_ok hA.quiet x n hrx
     exact ⟨_, hmv, h1, h2, noPut_append.mpr ⟨srcCode_no _ _ _, rfl⟩, h3⟩
   split at hmv
   case h_2 => cases hmv
   next cc cc' hco =>
   obtain ⟨hcc, hap⟩ := condPair_ok hco
   obtain ⟨h1, h2, X, Y, h3, h4⟩ := cmpCode_ok hal (imm := c.imm) hA.quiet op hcc x y hrx hry
   refine ⟨_, hmv, h1, h2, by obtain ⟨n1, n2⟩ := cmpCode_no c.al c.imm op cc cc' x y; exact noPut_append.mpr ⟨n1, by simp [noPut, n2]⟩, X, Y, h3, ?_⟩
   rw [h4, hap]; cases cc.holds (x.val e) (y.val e) <;> simp [bit]
  obtain ⟨T, hmv, h1, h2, hnp, X, Y, h3, h4⟩ := test
  generalize apply op (x.val e) (y.val e) = v at hx h4
  have hB : AtH Gd c sp B (setL e l v) m s := ⟨hA.sp, hA.quiet, hA.jump, hA.trap, fun i hi => by
    have hil : i ≠ l := fun h => by rw [h, hBl] at hi; cases hi
    have := hlive i (.inl hi)
    show Held c.al (setL e l v) s i
    unfold Held at this ⊢
    rw [show setL e l v i = e i by simp [setL, hil]]; exact this, hA.agree⟩
  rw [hcrv] at H
  refine hs_move ih hF hal H hmv h1 h2 hnp h3 h4 hpc (hB.mono fun i hi => ?_) (hB.mono fun i hi => ?_) ?_ hna hoa hob hca hcb hex hout
  · show LSet.has (_ ||| _) i = true; rw [LSet.has_or, hi]; rfl
  · show LSet.has (_ ||| _) i = true; rw [LSet.has_or, hi, Bool.or_true]
  · rw [show (if decide (v ≠ 0#32) = true then a else b) = if v ≠ 0#32 then a else b by by_cases hz : v = 0#32 <;> simp [hz]]
    exact hx

/-! ### Loops -/

omit [Vspa.Backend.Outs] in
theorem okS_loop {al : Alloc} {ex : List LSet} {out : LSet} {b : List Stmt} (h : al.okS ex out (.loop b) = true) :
    LSet.sub (Stmt.liveL al.dead ((loopHead fun H => Stmt.liveL al.dead (H :: ex) H b) :: ex) (loopHead fun H => Stmt.liveL al.dead (H :: ex) H b) b)
      (loopHead fun H => Stmt.liveL al.dead (H :: ex) H b) = true ∧
    al.okL ((loopHead fun H => Stmt.liveL al.dead (H :: ex) H b) :: ex) (loopHead fun H => Stmt.liveL al.dead (H :: ex) H b) b = true := by
  unfold Alloc.okS at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact h.1

/-- A loop's software form at `at_`. -/
def oldLoop (c : HCtx) (at_ : Nat) (exits : List Nat) (b : List Stmt) : List Op :=
  Stmt.codeHL c at_ (at_ :: exits) b ++ loopBack at_ (headTest c.al c.imm b) (Stmt.codeHL c at_ (at_ :: exits) b)

variable (P prog ks ar chk need ovf Gd lim c arr n sp top) in
/-- The claim for a loop's software form. A loop never ends normally, so `A` and `L`, the place of the list it stands in, do not matter. -/
def LSim (f : Nat) : Prop :=
  ∀ (b rest : List Stmt) (e : Nat → Word) (m : Nat → Half) (r : Res) (e' : Nat → Word) (m' : Nat → Half) (at_ : Nat) (exits : List Nat)
    (ex : List LSet) (out : LSet) (s : St) (A L : Nat),
    execG Gd P f top (.loop b :: rest) e m = some (r, e', m') → (r = .abort → ovf.full) → Stmt.okHL ar arr n (.loop b :: rest) = true →
    c.al.okL ex out (.loop b :: rest) = true → (∀ d, Below n (ex.getD d 0)) → Below n out →
    Placed prog at_ (oldLoop c at_ exits b) → s.pc = at_ → CallRoom Gd ovf.hid ks chk need lim sp (.loop b :: rest) →
    AtH Gd c sp (Stmt.liveL c.al.dead ex out (.loop b :: rest)) e m s →
    EndH prog ks ovf Gd c n sp (Stmt.callsL (.loop b :: rest)) A L exits ex out r e' m' s

variable (P prog ks ar chk need ovf Gd lim c arr n sp top) in
/-- The claim for a loop whose body starts with a test, entered at its end, where that test stands once more. -/
def BSim (f : Nat) : Prop :=
  ∀ (b rest : List Stmt) (T : List Op × Cond × Cond), headTest c.al c.imm b = some T →
  ∀ (e : Nat → Word) (m : Nat → Half) (r : Res) (e' : Nat → Word) (m' : Nat → Half) (at_ : Nat) (exits : List Nat)
    (ex : List LSet) (out : LSet) (s : St) (A L : Nat),
    execG Gd P f top (.loop b :: rest) e m = some (r, e', m') → (r = .abort → ovf.full) → Stmt.okHL ar arr n (.loop b :: rest) = true →
    c.al.okL ex out (.loop b :: rest) = true → (∀ d, Below n (ex.getD d 0)) → Below n out →
    Placed prog at_ (oldLoop c at_ exits b) →
    s.pc = at_ + (Stmt.codeHL c at_ (at_ :: exits) b).length → CallRoom Gd ovf.hid ks chk need lim sp (.loop b :: rest) →
    AtH Gd c sp (Stmt.liveL c.al.dead ex out (.loop b :: rest)) e m s →
    EndH prog ks ovf Gd c n sp (Stmt.callsL (.loop b :: rest)) A L exits ex out r e' m' s

/-- **A loop**, given how one round of its body ends (`hround`), wherever that round started. -/
theorem hs_round {f : Nat} (ih : HSim P prog ks ar chk need ovf Gd lim c arr n sp top f)
    (bih : BSim P prog ks ar chk need ovf Gd lim c arr n sp top f) (lih : LSim P prog ks ar chk need ovf Gd lim c arr n sp top f) {A L : Nat} {b rest : List Stmt} {e : Nat → Word} {m : Nat → Half} {r : Res}
    {e' : Nat → Word} {m' : Nat → Half} {at_ : Nat} {exits : List Nat} {ex : List LSet} {out : LSet} {s : St}
    (hround : ∀ H r1 e1 m1, H = Stmt.liveL c.al.dead ex out (.loop b :: rest) → execG Gd P f top b e m = some (r1, e1, m1) → (r1 = .abort → ovf.full) →
      Stmt.okHL ar arr n b = true → c.al.okL (H :: ex) H b = true → (∀ d, Below n ((H :: ex).getD d 0)) → Below n H →
      Placed prog at_ (Stmt.codeHL c at_ (at_ :: exits) b) → CallRoom Gd ovf.hid ks chk need lim sp b →
      AtH Gd c sp (Stmt.liveL c.al.dead (H :: ex) H b) e m s →
      EndH prog ks ovf Gd c n sp (Stmt.callsL b) at_ (Stmt.codeHL c at_ (at_ :: exits) b).length (at_ :: exits) (H :: ex) H r1 e1 m1 s)
    (hx : execG Gd P (f + 1) top (.loop b :: rest) e m = some (r, e', m')) (hna : r = .abort → ovf.full)
    (hok : Stmt.okHL ar arr n (.loop b :: rest) = true) (hck : c.al.okL ex out (.loop b :: rest) = true)
    (hex : ∀ d, Below n (ex.getD d 0)) (hout : Below n out)
    (hP : Placed prog at_ (oldLoop c at_ exits b)) (hcr : CallRoom Gd ovf.hid ks chk need lim sp (.loop b :: rest))
    (hA : AtH Gd c sp (Stmt.liveL c.al.dead ex out (.loop b :: rest)) e m s) :
    EndH prog ks ovf Gd c n sp (Stmt.callsL (.loop b :: rest)) A L exits ex out r e' m' s := by
  have hnf : fusedHd c.al (.loop b :: rest) = false := rfl
  have hok' := hok; have hck' := hck; have hP' := hP
  simp only [Stmt.okHL, Stmt.okH, Bool.and_eq_true] at hok'
  rw [okL_cons hnf, Bool.and_eq_true] at hck'
  obtain ⟨hsub, hcb⟩ := okS_loop hck'.1
  obtain ⟨H, hH⟩ : ∃ H, H = loopHead fun H => Stmt.liveL c.al.dead (H :: ex) H b := ⟨_, rfl⟩
  have hlv : Stmt.liveL c.al.dead ex out (.loop b :: rest) = H := by rw [Stmt.liveL, Stmt.live, hH]
  rw [← hH] at hsub hcb
  have hbl : Below n H := by
    rw [← hlv]; exact Stmt.liveL_below c.al.dead _ ex out hok hex hout
  rw [hlv] at hA
  obtain ⟨nb, hnb⟩ : ∃ x, x = (Stmt.codeHL c at_ (at_ :: exits) b).length := ⟨_, rfl⟩
  unfold oldLoop at hP'
  have hPb := (Placed.move hP'.right (by rw [← hnb]) : Placed prog (at_ + nb) (loopBack at_ (headTest c.al c.imm b) _))
  dsimp only [execG] at hx
  cases h1 : execG Gd P f top b e m with
  | none => rw [h1] at hx; simp at hx
  | some y =>
  obtain ⟨r1, e1, m1⟩ := y
  rw [h1] at hx
  have hna1 : r1 = .abort → ovf.full := by
    intro h; subst h; simp only [Option.some.injEq, Prod.mk.injEq] at hx; exact hna hx.1.symm
  have hE := hround H r1 e1 m1 hlv.symm h1 hna1 hok'.1 hcb
    (fun d => by cases d with | zero => exact hbl | succ d => exact hex d) hbl hP'.left hcr.loop
    (hA.mono fun i hi => LSet.sub_spec hsub hi)
  rcases hE with hE | ⟨u, k1, k2, k3, k4, k5⟩
  · exact .inl hE
  have hcl : Stmt.callsL (.loop b :: rest) = false → Stmt.callsL b = false := fun h => by
    simp only [Stmt.callsL, Stmt.calls, Bool.or_eq_false_iff] at h; exact h.1
  -- once more round
  have again : ∀ u' : St, StepsIn (ovf.In Gd) ovf.hid prog ks s u' → u'.pc = at_ → AtH Gd c sp H e1 m1 u' → KeepH ovf Gd c n sp (Stmt.callsL b) s u' →
      execG Gd P f top (.loop b :: rest) e1 m1 = some (r, e', m') → EndH prog ks ovf Gd c n sp (Stmt.callsL (.loop b :: rest)) A L exits ex out r e' m' s := fun u' q1 q2 q3 q4 hx' =>
    EndH.pre ih.1 q1 q4 (lih b rest e1 m1 r e' m' at_ exits ex out u' A L hx' hna hok hck hex hout hP q2 hcr (by rw [hlv]; exact q3))
      fun h => ⟨hcl h, h⟩
  cases r1 with
  | abort => exact k5.elim
  | done =>
    cases hT : headTest c.al c.imm b with
    | some T =>
      exact EndH.pre ih.1 k1 k3 (bih b rest T hT e1 m1 r e' m' at_ exits ex out u A L hx hna hok hck hex hout hP k4 hcr (by rw [hlv]; exact k2))
        fun h => ⟨hcl h, h⟩
    | none =>
      rw [hT] at hPb
      have hPj := (show Placed prog (at_ + nb) [.jmp at_, .nop, .nop] from hPb).three
      refine again { u with pc := at_ } (k1.trans (.jump3 (k4.trans (by simp only [endPc, ← hnb])) hPj.1 hPj.2.1 hPj.2.2 rfl k2.jump k2.trap fun f' => ?_)) rfl (k2.pc _) (k3.pc _) hx
      exact run_jmp prog u _ _ f' (k4.trans (by simp only [endPc, ← hnb])) hPj.1 hPj.2.1 hPj.2.2 k2.quiet k2.jump k2.trap
  | exit d =>
    cases d with
    | zero => exact again u k1 k4 k2 k3 hx
    | succ d =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      exact .inr ⟨u, k1, k2, k3.mono' hcl, k4, trivial⟩
  | ret v =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact .inr ⟨u, k1, k2, k3.mono' hcl, k4, k5⟩

/-- The software form at one more fuel. -/
theorem ls_loop {f : Nat} (ih : HSim P prog ks ar chk need ovf Gd lim c arr n sp top f)
    (bih : BSim P prog ks ar chk need ovf Gd lim c arr n sp top f) (lih : LSim P prog ks ar chk need ovf Gd lim c arr n sp top f) :
    LSim P prog ks ar chk need ovf Gd lim c arr n sp top (f + 1) := by
  intro b rest e m r e' m' at_ exits ex out s A L hx hna hok hck hex hout hP hpc hcr hA
  exact hs_round ih bih lih (fun H r1 e1 m1 _ h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    ih.2 b e m r1 e1 m1 at_ (at_ :: exits) (H :: ex) H s h1 h2 h3 h4 h5 h6 h7 hpc h8 h9) hx hna hok hck hex hout hP hcr hA

omit [Vspa.Backend.Outs] in
theorem headTest_some {al : Alloc} {imm : Binary → Word → Bool} {b : List Stmt} {T : List Op × Cond × Cond}
    (h : headTest al imm b = some T) : ∃ l rv o p q r, b = .assign l rv :: .cond o p q :: r ∧ al.fused.has l = true ∧
      T = pairTest al imm rv p q ∧ pairMove al imm rv p q = none := by
  unfold headTest at h
  split at h
  · split at h
    · next hc =>
      rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
      exact ⟨_, _, _, _, _, _, rfl, hc.1, (Option.some.inj h).symm, hc.2⟩
    · cases h
  · cases h

omit [Vspa.Backend.Outs] in
/-- The jump of a branch is the op behind its test. -/
theorem brCode_jump (at_ : Nat) (t : List Op) (cc : Cond) (exits : List Nat) (far : List Stmt) (near fcode : Nat → List Op) :
    ∃ tgt post, brCode at_ t cc exits far near fcode = (t ++ [.jmpc cc tgt, .nop, .nop]) ++ post := by
  unfold brCode
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, by simp only [List.append_assoc]; rfl⟩

/-- The round that starts at the loop's end. -/
theorem hs_bottom {f : Nat} (ih' : ∀ f', f' ≤ f → HSim P prog ks ar chk need ovf Gd lim c arr n sp top f')
    (bih : BSim P prog ks ar chk need ovf Gd lim c arr n sp top f) (lih : LSim P prog ks ar chk need ovf Gd lim c arr n sp top f) (hal : c.al.Good)
    (hdf : ∀ l, c.al.fused.has l = true → c.al.dead.has l = false) :
    BSim P prog ks ar chk need ovf Gd lim c arr n sp top (f + 1) := by
  intro b rest T hT e m r e' m' at_ exits ex out s A L hx hna hok hck hex hout hP hpc hcr hA
  obtain ⟨l, rv, o, p, q, r0, rfl, hfl, rfl, hnm⟩ := headTest_some hT
  refine hs_round (ih' f (Nat.le_refl f)) bih lih (fun H r1 e1 m1 _ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_) hx hna hok hck hex hout hP hcr hA
  match f, ih', h1 with
  | 0, _, h1 => simp [execG] at h1
  | 1, _, h1 =>
    exfalso; rw [execG] at h1
    split at h1
    · simp [execG] at h1
    · cases h1
  | f + 2, ih', h1 =>
  refine hs_pair (ih' f (by omega)) hal hdf hfl hnm (fun tk g1 g2 g3 g4 g5 g6 tgt hPt => ?_) h1 h2 h3 h4 h5 h6 h7 h8 h9
  have g7 := pairTest_no c.al c.imm rv p q
  have hP' := hP
  unfold oldLoop at hP'
  have hPb := hP'.right
  rw [hT] at hPb
  -- the target at the head
  obtain ⟨tgt', post, hbr⟩ : ∃ tgt' post, Stmt.codeHL c at_ (at_ :: exits) (.assign l rv :: .cond o p q :: r0) =
      ((pairTest c.al c.imm rv p q).1 ++ [.jmpc (pairTest c.al c.imm rv p q).2.1 tgt', .nop, .nop]) ++ post := by
    rw [codeHL_pair hfl]
    unfold pairCode
    simp only [hnm]
    split
    · obtain ⟨x, y, h⟩ := brCode_jump at_ (pairTest c.al c.imm rv p q).1 (pairTest c.al c.imm rv p q).2.1 (at_ :: exits) p
        (fun k => Stmt.codeHL c k (at_ :: exits) q) (fun k => Stmt.codeHL c k (at_ :: exits) p)
      exact ⟨x, y ++ _, by rw [h, List.append_assoc]⟩
    · obtain ⟨x, y, h⟩ := brCode_jump at_ (pairTest c.al c.imm rv p q).1 (pairTest c.al c.imm rv p q).2.1 (at_ :: exits) q
        (fun k => Stmt.codeHL c k (at_ :: exits) p) (fun k => Stmt.codeHL c k (at_ :: exits) q)
      exact ⟨x, y ++ _, by rw [h, List.append_assoc]⟩
  have htgt : tgt' = tgt := by
    have h1 := (show Placed prog at_ (((pairTest c.al c.imm rv p q).1 ++ [.jmpc (pairTest c.al c.imm rv p q).2.1 tgt', .nop, .nop]) ++ post) by
      rw [← hbr]; exact h7).left.right.three.1
    have h2 := hPt.right.three.1
    rw [h1] at h2; cases h2; rfl
  subst htgt
  have hget : (Stmt.codeHL c at_ (at_ :: exits) (.assign l rv :: .cond o p q :: r0))[(pairTest c.al c.imm rv p q).1.length]? =
      some (.jmpc (pairTest c.al c.imm rv p q).2.1 tgt') := by rw [hbr]; simp
  unfold loopBack at hPb
  simp only [hget] at hPb
  rw [← hpc] at hPb
  generalize (pairTest c.al c.imm rv p q).1 = t at *
  have hPt' := hPb.left
  have hPc := (show Placed prog (s.pc + t.length) ([.jmpc (pairTest c.al c.imm rv p q).2.2 (at_ + t.length + 3), .nop, .nop] ++
    [.jmp tgt', .nop, .nop]) from hPb.right)
  have hj1 := hPc.left.three
  have hj2 := hPc.right.three
  have hj : StepsIn (ovf.In Gd) ovf.hid prog ks { runOps t s with pc := s.pc + t.length }
      { runOps t s with pc := if (!tk) then at_ + t.length + 3 else s.pc + t.length + 3 } :=
    .jump3 rfl hj1.1 hj1.2.1 hj1.2.2 rfl g5 g6 fun f' => by
      refine (run_jmpc prog { runOps t s with pc := s.pc + t.length } _ _ _ f' rfl hj1.1 hj1.2.1 hj1.2.2 g4 g5 g6).trans ?_
      simp only [g2]
  refine (StepsIn.seg0 hPt' g3 rfl h9.jump h9.trap g7).trans (hj.trans ?_)
  cases tk with
  | false => exact StepsIn.refl _
  | true =>
    refine .jump3 rfl hj2.1 hj2.2.1 hj2.2.2 rfl g5 g6 fun f' => ?_
    exact run_jmp prog _ _ _ f' rfl hj2.1 hj2.2.1 hj2.2.2 g4 g5 g6

/-! ### Loops in hardware -/

omit [Vspa.Backend.Outs] in
theorem tame_tail {al : Alloc} {imm : Binary → Word → Bool} {l : Nat} {rv : Rvalue} {r : List Stmt}
    (h : tameL al imm (.assign l rv :: r) = true) (hf : cmpHd al (.assign l rv :: r) = false) : tameL al imm r = true := by
  cases r with
  | nil => rfl
  | cons t r' =>
    cases t with
    | cond o a b =>
      simp only [cmpHd] at hf
      rw [tameL, hf] at h; rw [tameL]; exact h
    | _ => rw [tameL] at h <;> first | exact h | (intro _ _ _ _ h; cases h)

omit [Vspa.Backend.Outs] in
theorem adr_notFused {al : Alloc} {q : Nat} {x : A} (h : al.home q = .adr x) : al.fused.has q = false := by
  cases hf : al.fused.has q with
  | false => rfl
  | true => 
    unfold Alloc.home at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h

omit [Vspa.Backend.Outs] in
theorem tame_code {c : HCtx} : ∀ (k : Nat) (ss : List Stmt), ss.length ≤ k → tameL c.al c.imm ss = true →
    (∀ p x p' x', Stmt.codeHL c p x ss = Stmt.codeHL c p' x' ss) ∧ ∀ p x, ∀ op ∈ Stmt.codeHL c p x ss, op.straight := by
  intro k
  induction k with
  | zero =>
    intro ss h _
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp h)
    exact ⟨fun _ _ _ _ => by rw [Stmt.codeHL, Stmt.codeHL], fun _ _ op h => by rw [Stmt.codeHL] at h; cases h⟩
  | succ k IH =>
    intro ss hlen ht
    -- a first part with the code `cs`, then the rest
    have go : ∀ (r : List Stmt) (cs : List Op), r.length ≤ k → tameL c.al c.imm r = true →
        (∀ p x, Stmt.codeHL c p x ss = cs ++ Stmt.codeHL c (p + cs.length) x r) → (∀ op ∈ cs, op.straight) →
        (∀ p x p' x', Stmt.codeHL c p x ss = Stmt.codeHL c p' x' ss) ∧ ∀ p x, ∀ op ∈ Stmt.codeHL c p x ss, op.straight := by
      intro r cs h1 h2 h3 h4
      obtain ⟨i1, i2⟩ := IH r h1 h2
      refine ⟨fun p x p' x' => by rw [h3, h3 p', i1 _ x (p' + cs.length) x'], fun p x op h => ?_⟩
      rw [h3] at h
      rcases List.mem_append.mp h with h | h
      · exact h4 _ h
      · exact i2 _ _ _ h
    match ss with
    | [] => exact ⟨fun _ _ _ _ => by rw [Stmt.codeHL, Stmt.codeHL], fun _ _ op h => by rw [Stmt.codeHL] at h; cases h⟩
    | s :: r =>
    simp only [List.length_cons] at hlen
    have hkn : roundsHd c.al c.imm (s :: r) = none := by
      cases h : roundsHd c.al c.imm (s :: r) with
      | none => rfl
      | some k =>
        obtain ⟨l, rv, b, he, -⟩ := roundsHd_some h
        cases he; simp [tameL] at ht
    cases hnf : fusedHd c.al (s :: r) with
    | true =>
      rcases fusedHd_true hnf with ⟨l, rv, o, a, b, r', rfl, rfl, hfl⟩ | ⟨x, t, r', rfl, hx⟩ | ⟨q, w, b, i, v, r', rfl, rfl, hx⟩
      rotate_left 2
      · refine go r' (storeElem c.al w b i v) (by simp only [List.length_cons] at hlen; omega) ?_ (fun p y => codeHL_idx hx p y) (storeElem_straight _ _ _ _ _)
        have := tame_tail ht rfl
        rw [tameL] at this; exact this
      · rw [tameL, if_pos hfl, Bool.and_eq_true, Option.isSome_iff_exists] at ht
        obtain ⟨⟨ops, hm⟩, ht⟩ := ht
        refine go r' ops (by simp only [List.length_cons] at hlen; omega) ht (fun p x => ?_) (pairMove_straight hm)
        rw [codeHL_pair hfl, show pairCode c p x rv a b = ops by unfold pairCode; simp only [hm]]
      · obtain ⟨w, s', q, r1, -, he, hq, hs⟩ := postHd_some hx
        cases he
        refine go r' (Stmt.codePost c.al x s) (by simp only [List.length_cons] at hlen; omega) ?_ (fun p y => codeHL_post hx p y) ?_
        · have hq' : cmpHd c.al (.assign q (.binary .add (.loc q) (.const w.step)) :: r') = false := by
            unfold cmpHd; split
            · next h => cases h; exact adr_notFused hq
            · rfl
          rcases hs with ⟨l, sx, hsx, rfl⟩ | ⟨v, rfl⟩
          · exact tame_tail (tame_tail ht rfl) hq'
          · rw [tameL] at ht; exact tame_tail ht hq'
        · rcases hs with ⟨l, sx, hsx, rfl⟩ | ⟨v, rfl⟩
          · intro op h; rw [codePost_load hsx] at h; unfold loadPost ldPostAt at h; split at h <;> split at h <;> cases sx <;> revert op <;> simp [nops, Op.straight]
          · intro op h; simp only [Stmt.codePost, storePost] at h
            rcases List.mem_append.mp h with h | h
            · exact (srcCode_in c.al _ _ op h).1
            · cases List.mem_singleton.mp h; cases w <;> rfl
    | false =>
    match s, hnf, hkn, ht with
    | .assign l rv, hnf, hkn, ht =>
      refine go r (assignCode c.al c.imm l rv) (by omega) (tame_tail ht ?_) (fun p x => by rw [codeHL_cons hnf _ _ hkn, Stmt.codeH]) (assignCode_straight _ _ _ _)
      rw [fusedHd, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hnf; exact hnf.1.1
    | .store w p v, hnf, _, ht =>
      exact go r (storeCode c.al w p v) (by omega) (by simpa [tameL] using ht) (fun p x => by rw [codeHL_cons hnf, Stmt.codeH]) (storeCode_straight _ _ _ _)
    | .cond o a b, hnf, _, ht =>
      rw [tameL, Bool.and_eq_true, Option.isSome_iff_exists] at ht
      obtain ⟨⟨ops, hm⟩, ht⟩ := ht
      exact go r ops (by omega) ht (fun p x => by rw [codeHL_cons hnf, show Stmt.codeH c p x (.cond o a b) = ops by rw [Stmt.codeH, hm]])
        (moveOf_straight (wordTest_straight _ _) hm)

omit [Vspa.Backend.Outs] in
/-- What stands behind the test in the software form is the straight code of the body, wherever it stands. -/
theorem hw_body {c : HCtx} {l i d : Nat} {N o : Operand} {a r0 : List Stmt} (hfl : c.al.fused.has l = true)
    (hta : tameL c.al c.imm a = true) (htr : tameL c.al c.imm r0 = true) (p : Nat) (x : List Nat) (q q' : Nat) (y : List Nat) :
    (Stmt.codeHL c p x (.assign l (.binary .isBelow (.loc i) N) :: .cond o a [.exit d] :: r0)).drop
        ((testCmp c.al c.imm .isBelow (.loc i) N).length + 3) = Stmt.codeHL c q y a ++ Stmt.codeHL c q' y r0 := by
  have hne : ∀ d', a ≠ [.exit d'] := fun d' h => by subst h; simp [tameL] at hta
  have hfa : farA a [.exit d] = false := by unfold farA; split <;> simp_all
  have hnm : pairMove c.al c.imm (.binary .isBelow (.loc i) N) a [.exit d] = none := by
    cases h : pairMove c.al c.imm (.binary .isBelow (.loc i) N) a [.exit d] with
    | none => rfl
    | some ops =>
      have := pairMove_soft (by rw [h]; rfl)
      unfold oneSet selectOf opOf twoStep longOf at this; split at this <;> simp_all
  rw [codeHL_pair hfl]
  have e1 : pairCode c p x (.binary .isBelow (.loc i) N) a [.exit d] =
      (testCmp c.al c.imm .isBelow (.loc i) N ++ [.jmpc .hs (x.getD d 0), .nop, .nop]) ++ Stmt.codeHL c q y a := by
    unfold pairCode
    simp only [hnm, hfa, Bool.false_eq_true, if_false, pairTest, brCode, cmpCondN]
    rw [(tame_code _ a (Nat.le_refl _) hta).1 _ x q y]
  rw [e1, (tame_code _ r0 (Nat.le_refl _) htr).1 _ x q' y, List.append_assoc, List.append_assoc,
    show (testCmp c.al c.imm .isBelow (.loc i) N).length + 3 =
      ((testCmp c.al c.imm .isBelow (.loc i) N) ++ [Op.jmpc .hs (x.getD d 0), .nop, .nop]).length by simp, ← List.append_assoc, List.drop_left]

omit [Vspa.Backend.Outs] in
theorem AtH.scr {S : LSet} {e : Nat → Word} {m : Nat → Half} {s t : St} (hal : c.al.Good) (hA : AtH Gd c sp S e m s)
    (h1 : SameBut (fun r => r = scr0 ∨ r = scr1) (fun _ => False) s t) : AtH Gd c sp S e m t ∧ KeepH ovf Gd c n sp false s t :=
  ⟨⟨h1.sp.trans hA.sp, h1.quiet, h1.keeps.jump.trans hA.jump, h1.keeps.trap.trans hA.trap, fun i hi => by
      refine h1.held (hA.holds i hi) (fun r hr h => ?_) fun _ _ h => h
      rcases h with h | h <;> subst h
      · exact hal.s0 i hr
      · exact hal.s1 i hr, fun h hh => (congrFun h1.mem h).trans (hA.agree h hh)⟩,
    ⟨h1.keeps.rs, fun x _ => h1.a x (fun h => h), fun j hj _ => h1.g j (fun h => h.elim (home_g7 hj).1 (home_g7 hj).2),
      fun h _ _ _ => congrFun h1.mem h⟩⟩

omit [Vspa.Backend.Outs] in
theorem AtH.lc {S : LSet} {e : Nat → Word} {m : Nat → Half} {s : St} (h : AtH Gd c sp S e m s) (k : Nat) :
    AtH Gd c sp S e m { s with lc := k } := ⟨h.sp, h.quiet, h.jump, h.trap, h.holds, h.agree⟩

omit [Vspa.Backend.Outs] in
/-- What is live at a comparison and the branch behind it. -/
theorem pair_live (hdf : ∀ l, c.al.fused.has l = true → c.al.dead.has l = false) {l : Nat} (hfl : c.al.fused.has l = true)
    {rv : Rvalue} {o : Operand} {a b rest : List Stmt} {ex : List LSet} {out : LSet}
    (hck : c.al.okL ex out (.assign l rv :: .cond o a b :: rest) = true) :
    o = .loc l ∧ c.al.okL ex (Stmt.liveL c.al.dead ex out rest) a = true ∧ c.al.okL ex out rest = true ∧
      ∀ e m s, AtH Gd c sp (Stmt.liveL c.al.dead ex out (.assign l rv :: .cond o a b :: rest)) e m s →
        (∀ i, rv.uses.has i = true → InHome c.al e s i) ∧
          ∀ v, AtH Gd c sp (Stmt.liveL c.al.dead ex (Stmt.liveL c.al.dead ex out rest) a) (setL e l v) m s := by
  rw [Alloc.okL, if_pos hfl] at hck
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨hcmp, hrr⟩, huse⟩, hbeh⟩, -⟩, hca⟩, hcb⟩, hcrest⟩ := hck
  have ho : o.uses = LSet.one l := Nat.eq_of_beq_eq_true huse
  have hol : o = .loc l := by
    cases o with
    | const v => have := congrArg (fun S => LSet.has S l) ho; simp [Operand.uses, LSet.has_one, LSet.not_has_zero] at this
    | loc i =>
      have := congrArg (fun S => LSet.has S l) ho
      simp only [Operand.uses, LSet.has_one, decide_true, decide_eq_true_eq] at this
      rw [this]
  subst hol
  refine ⟨rfl, hca, hcrest, fun e m s hA => ?_⟩
  have hdl : c.al.dead.has l = false := by
    cases hd : c.al.dead.has l with
    | false => rfl
    | true => rw [hdf l hfl] at hd; cases hd
  let B := Stmt.liveL c.al.dead ex (Stmt.liveL c.al.dead ex out rest) a ||| Stmt.liveL c.al.dead ex (Stmt.liveL c.al.dead ex out rest) b
  have hBl : B.has l = false := hbeh
  have hlive : ∀ i, B.has i = true ∨ rv.uses.has i = true → Held c.al e s i := fun i hi => by
    refine hA.holds i ?_
    rw [Stmt.liveL, Stmt.live, hdl, if_neg Bool.false_ne_true, LSet.has_or]
    rcases hi with hi | hi
    · have hil : i ≠ l := fun h => by rw [h, hBl] at hi; cases hi
      have : LSet.has (Stmt.liveL c.al.dead ex out (.cond (.loc l) a b :: rest)) i = true := by
        rw [Stmt.liveL, Stmt.live, LSet.has_or, show LSet.has (_ ||| _) i = true from hi, Bool.or_true]
      rw [LSet.has_del, this, LSet.has_one]; simp [hil, Ne.symm hil]
    · rw [hi, Bool.or_true]
  refine ⟨fun i hi => (hlive i (.inr hi)).inHome (Alloc.rv_reads_home hrr (by cases rv <;> first | rfl | cases hcmp) hi), fun v => ⟨hA.sp, hA.quiet, hA.jump, hA.trap, fun i hi => ?_, hA.agree⟩⟩
  have hi : B.has i = true := by show LSet.has (_ ||| _) i = true; rw [LSet.has_or, hi]; rfl
  have hil : i ≠ l := fun h => by rw [h, hBl] at hi; cases hi
  have := hlive i (.inl hi)
  show Held c.al (setL e l v) s i
  unfold Held at this ⊢
  rw [show setL e l v i = e i by simp [setL, hil]]; exact this

/-- A panic inside the body with the counter at 0 is one with every counter. -/
theorem PanRun.lift {B tgt : Nat} {ops : List Op} (hP : Placed prog B ops) (hs : ∀ op ∈ ops, op.straight)
    (he : prog[B + ops.length]? = some (.loopEnd tgt)) {o : Pan} {s : St} (hpc : s.pc = B) (hj : s.jump = none) (ht : s.trap = false) :
    PanRun prog ks Gd o { s with lc := 0 } → PanRun prog ks Gd o s := by
  rintro ⟨t, h1, h2, h3, h4, h5⟩
  exact ⟨{ t with lc := s.lc }, lift_lc hP hs he hpc hj ht h1 h3, h2, h3, h4, fun f =>
    ⟨(h5 f).1, (h5 f).2.1, ⟨(h5 f).2.2.rs, (h5 f).2.2.g, (h5 f).2.2.mem⟩⟩⟩

omit [Vspa.Backend.Outs] in
theorem loop_parts {b rest : List Stmt} {ex : List LSet} {out : LSet}
    (hok : Stmt.okHL ar arr n (.loop b :: rest) = true) (hck : c.al.okL ex out (.loop b :: rest) = true)
    (hex : ∀ d, Below n (ex.getD d 0)) (hout : Below n out) :
    ∃ H, H = Stmt.liveL c.al.dead ex out (.loop b :: rest) ∧ Below n H ∧ (∀ d, Below n ((H :: ex).getD d 0)) ∧ Stmt.okHL ar arr n b = true ∧
      c.al.okL (H :: ex) H b = true ∧ ∀ i, (Stmt.liveL c.al.dead (H :: ex) H b).has i = true → H.has i = true := by
  have hnf : fusedHd c.al (.loop b :: rest) = false := rfl
  have hok' := hok; have hck' := hck
  simp only [Stmt.okHL, Stmt.okH, Bool.and_eq_true] at hok'
  rw [okL_cons hnf, Bool.and_eq_true] at hck'
  obtain ⟨hsub, hcb⟩ := okS_loop hck'.1
  obtain ⟨H, hH⟩ : ∃ H, H = loopHead fun H => Stmt.liveL c.al.dead (H :: ex) H b := ⟨_, rfl⟩
  have hlv : Stmt.liveL c.al.dead ex out (.loop b :: rest) = H := by rw [Stmt.liveL, Stmt.live, hH]
  rw [← hH] at hsub hcb
  have hbl : Below n H := by
    rw [← hlv]; exact Stmt.liveL_below c.al.dead _ ex out hok hex hout
  exact ⟨H, hlv.symm, hbl, fun d => by cases d with | zero => exact hbl | succ d => exact hex d, hok'.1, hcb, fun i hi => LSet.sub_spec hsub hi⟩

omit [Vspa.Backend.Outs] in
/-- The rounds that are left when the counter is `x`: the bound `W` is rounded up. -/
def left_ (W x : Word) (t : Nat) : Word := (W - x) >>> t

theorem count_down {x N W : Word} {t : Nat} (ht : t ≤ 10) (hW : W.toNat = N.toNat + (2 ^ t - 1)) (h : x.toNat < N.toNat) :
    (left_ W (x + BitVec.ofNat 32 (2 ^ t)) t).toNat = (left_ W x t).toNat - 1 ∧ 0 < (left_ W x t).toNat ∧
      ((left_ W x t).toNat ≠ 1 ↔ (x + BitVec.ofNat 32 (2 ^ t)).toNat < N.toNat) := by
  have h1 := W.isLt
  have h2 := N.isLt
  simp only [left_, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [Nat.reducePow, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd] at hW ⊢
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- What a hardware loop's body is compiled with (`c1`), and what is live at its start (`K`). -/
structure LoopBody (P : Program) (prog : Array Op) (ks : List (String × (St → St))) (ar : String → Option Nat) (chk : String → Bool)
    (need : String → Nat) (ovf : Pan) (Gd : Nat → Bool) (lim : Word) (c c1 : HCtx) (arr : Bool) (n : Nat) (sp : Word) (top f : Nat)
    (ex : List LSet) (H : LSet) (l d : Nat) (a r0 : List Stmt) (K : LSet) : Prop where
  sim : ∀ f', f' ≤ f → HSim P prog ks ar chk need ovf Gd lim c1 arr n sp top f'
  homes : ∀ j, c1.al.home j = c.al.home j ∨ c1.al.home j = .dead
  same : ∀ j, K.has j = true → c1.al.home j = c.al.home j
  below : Below n K
  ok_a : c1.al.okL (K :: ex) (Stmt.liveL c1.al.dead (K :: ex) K r0) a = true
  ok_r : c1.al.okL (K :: ex) K r0 = true
  live_a : ∀ j, (Stmt.liveL c1.al.dead (K :: ex) (Stmt.liveL c1.al.dead (K :: ex) K r0) a).has j = true → K.has j = true ∧ j ≠ l
  exit : ∀ j, (ex.getD d 0).has j = true → K.has j = true ∧ j ≠ l
  sub : ∀ j, K.has j = true → H.has j = true

theorem loop_body {f : Nat} (hdf : ∀ l, c.al.fused.has l = true → c.al.dead.has l = false)
    (ihc : ∀ i, c.al.fused.has i = false → ∀ f', f' ≤ f → HSim P prog ks ar chk need ovf Gd lim { c with al := c.al.cut i } arr n sp top f')
    (ih' : ∀ f', f' ≤ f → HSim P prog ks ar chk need ovf Gd lim c arr n sp top f')
    {l i d : Nat} {N o : Operand} {a r0 rest : List Stmt} {t : Nat} (hw : hwOk c.al c.imm l i N a r0 t = true) {ex : List LSet} {out : LSet}
    (hok : Stmt.okHL ar arr n (.loop (.assign l (.binary .isBelow (.loc i) N) :: .cond o a [.exit (d + 1)] :: r0) :: rest) = true)
    (hck : c.al.okL ex out (.loop (.assign l (.binary .isBelow (.loc i) N) :: .cond o a [.exit (d + 1)] :: r0) :: rest) = true)
    (hex : ∀ d, Below n (ex.getD d 0)) (hout : Below n out) :
    ∃ K, LoopBody P prog ks ar chk need ovf Gd lim c { c with al := c.al.inLoop i } arr n sp top f ex
      (Stmt.liveL c.al.dead ex out (.loop (.assign l (.binary .isBelow (.loc i) N) :: .cond o a [.exit (d + 1)] :: r0) :: rest)) l d a r0 K ∧
      (c.al.free.has i = true → K.has i = false) := by
  obtain ⟨H, hlv, hbl, hbel, hokb, hckb, hsub⟩ := loop_parts hok hck hex hout
  simp only [hwOk, Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨-, hfl⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hw
  have hdl : c.al.dead.has l = false := hdf l hfl
  -- the test's live sets
  have hckb' := hckb
  rw [Alloc.okL, if_pos hfl] at hckb'
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hckb'
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hbeh⟩, -⟩, hca⟩, -⟩, hcr⟩ := hckb'
  have hbeh' : ∀ j, (Stmt.liveL c.al.dead (H :: ex) (Stmt.liveL c.al.dead (H :: ex) H r0) a).has j = true ∨ (ex.getD d 0).has j = true →
      H.has j = true ∧ j ≠ l := by
    intro j hj
    have hB : LSet.has (Stmt.liveL c.al.dead (H :: ex) (Stmt.liveL c.al.dead (H :: ex) H r0) a |||
        Stmt.liveL c.al.dead (H :: ex) (Stmt.liveL c.al.dead (H :: ex) H r0) [.exit (d + 1)]) j = true := by
      rw [LSet.has_or, Bool.or_eq_true]
      refine hj.imp id fun h => ?_
      rw [Stmt.liveL, Stmt.live]; exact h
    have hjl : j ≠ l := fun h => by rw [h, hbeh] at hB; cases hB
    refine ⟨hsub j ?_, hjl⟩
    rw [Stmt.liveL, Stmt.live, hdl, if_neg Bool.false_ne_true, LSet.has_or, LSet.has_del, LSet.has_one]
    have : LSet.has (Stmt.liveL c.al.dead (H :: ex) H (.cond o a [.exit (d + 1)] :: r0)) j = true := by
      rw [Stmt.liveL, Stmt.live, LSet.has_or, hB, Bool.or_true]
    rw [this]; simp [Ne.symm hjl]
  by_cases hfr : c.al.free.has i = true
  rotate_left
  · have e : c.al.inLoop i = c.al := by unfold Alloc.inLoop; rw [if_neg hfr]
    rw [e, ← hlv]
    exact ⟨H, ⟨ih', fun _ => .inl rfl, fun _ _ => rfl, hbl, hca, hcr, fun j hj => hbeh' j (.inl hj), fun j hj => hbeh' j (.inr hj), fun _ h => h⟩,
      fun h => absurd h hfr⟩
  · have e : c.al.inLoop i = c.al.cut i := by unfold Alloc.inLoop; rw [if_pos hfr]
    rw [e]
    have hnf : fusedHd c.al (.loop (.assign l (.binary .isBelow (.loc i) N) :: .cond o a [.exit (d + 1)] :: r0) :: rest) = false := rfl
    have hck' := hck
    rw [okL_cons hnf, Bool.and_eq_true] at hck'
    have hcut := hck'.1
    rw [Alloc.okS, Bool.and_eq_true, if_pos hfr] at hcut
    replace hcut := hcut.2
    have hH : loopHead (fun H => Stmt.liveL c.al.dead (H :: ex) H (.assign l (.binary .isBelow (.loc i) N) :: .cond o a [.exit (d + 1)] :: r0)) = H := by
      rw [hlv, Stmt.liveL, Stmt.live]
    simp only [hH, Bool.and_eq_true, Bool.not_eq_true'] at hcut
    obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := hcut
    have hK : ∀ j, (H.del (LSet.one l ||| LSet.one i)).has j = true ↔ H.has j = true ∧ j ≠ l ∧ j ≠ i := fun j => by
      rw [LSet.has_del, LSet.has_or, LSet.has_one, LSet.has_one]
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨fun h => ⟨h.1, Ne.symm h.2.1, Ne.symm h.2.2⟩, fun h => ⟨h.1, Ne.symm h.2.1, Ne.symm h.2.2⟩⟩
    refine ⟨H.del (LSet.one l ||| LSet.one i), ⟨ihc i k1, fun j => ?_, fun j hj => Alloc.cut_ne ((hK j).mp hj).2.2, hbl.del _, k4, k5,
      fun j hj => ?_, fun j hj => ?_, fun j hj => by rw [← hlv]; exact ((hK j).mp hj).1⟩,
      fun _ => Bool.eq_false_iff.mpr fun h => ((hK i).mp h).2.2 rfl⟩
    · by_cases hj : j = i
      · subst hj; exact .inr Alloc.cut_self
      · exact .inl (Alloc.cut_ne hj)
    · have := LSet.sub_spec k3 hj
      exact ⟨this, ((hK j).mp this).2.1⟩
    · obtain ⟨h1, h2⟩ := hbeh' j (.inr hj)
      exact ⟨(hK j).mpr ⟨h1, h2, fun h => by rw [h, k2] at hj; cases hj⟩, h2⟩

omit [Vspa.Backend.Outs] in
/-- What is kept with fewer homes is kept. -/
theorem KeepH.homes {c1 : HCtx} (hh : ∀ j, c1.al.home j = c.al.home j ∨ c1.al.home j = .dead) {cl : Bool} {s t : St}
    (h : KeepH ovf Gd c1 n sp cl s t) : KeepH ovf Gd c n sp cl s t :=
  ⟨h.rs, h.a, fun j hj hl => h.g j hj fun l q => (hh l).elim (fun e => hl l (e ▸ q)) (fun e => by rw [e] at q; cases q),
    fun x h1 h2 h3 => h.mem x h1 h2 fun i hi q => (hh i).elim (fun e => h3 i hi (e ▸ q)) (fun e => by rw [e] at q; cases q)⟩

omit [Vspa.Backend.Outs] in
theorem AtH.homes {c1 : HCtx} {S : LSet} (hh : ∀ j, S.has j = true → c1.al.home j = c.al.home j) {e : Nat → Word} {m : Nat → Half} {s : St}
    (h : AtH Gd c sp S e m s) : AtH Gd c1 sp S e m s :=
  ⟨h.sp, h.quiet, h.jump, h.trap, fun j hj => by
    have this : Held c.al e s j := h.holds j hj
    show Held c1.al e s j
    unfold Held at this ⊢; rw [hh j hj]; exact this, h.agree⟩

omit [Vspa.Backend.Outs] in
theorem AtH.setL {S : LSet} {e : Nat → Word} {m : Nat → Half} {s : St} {l : Nat} {v : Word} (hl : ∀ j, S.has j = true → j ≠ l)
    (h : AtH Gd c sp S e m s) : AtH Gd c sp S (setL e l v) m s :=
  ⟨h.sp, h.quiet, h.jump, h.trap, fun j hj => by
    have this : Held c.al e s j := h.holds j hj
    show Held c.al (Mir.setL e l v) s j
    unfold Held at this ⊢
    rw [show Mir.setL e l v j = e j by simp [Mir.setL, hl j hj]]; exact this, h.agree⟩

/-- **The loop's exit**: at `x` with the counter at the bound. -/
theorem exit_end {g : Nat} {l i d : Nat} {N o : Operand} {a r0 rest : List Stmt} {ex : List LSet} {out K S : LSet} {exits : List Nat} {cl : Bool} {A L x : Nat}
    {e : Nat → Word} {m : Nat → Half} {s : St} {r : Res} {e' : Nat → Word} {m' : Nat → Half}
    (hE : ∀ j, (ex.getD d 0).has j = true → K.has j = true ∧ j ≠ l) (hKS : ∀ j, (ex.getD d 0).has j = true → S.has j = true)
    (ho : o = .loc l) (hxd : x = exits.getD d 0) (hpc : s.pc = x) (hA : AtH Gd c sp S e m s)
    (hx : execG Gd P (g + 1) top (.loop (.assign l (.binary .isBelow (.loc i) N) :: .cond o a [.exit (d + 1)] :: r0) :: rest) e m = some (r, e', m'))
    (hlt : ¬ (e i).toNat < (N.val e).toNat) :
    EndH prog ks ovf Gd c n sp cl A L exits ex out r e' m' s := by
  subst ho
  have hv : (Rvalue.binary .isBelow (.loc i) N).evalG Gd e m top = some 0#32 := by
    have : (e i).ult (N.val e) = false := by simpa [BitVec.ult] using hlt
    show some (bit ((e i).ult (N.val e))) = _
    rw [this]; rfl
  match g with
  | 0 => simp [execG] at hx
  | 1 => simp [execG, hv] at hx
  | 2 => simp [execG, hv] at hx
  | g + 3 =>
  have h0 : (Operand.loc l).val (Mir.setL e l 0#32) = 0#32 := by simp [Operand.val, Mir.setL]
  simp only [execG, hv, h0, ne_eq, not_true_eq_false, if_false, Option.some.injEq, Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl, rfl⟩ := hx
  exact .inr ⟨s, StepsIn.refl s, (hA.mono hKS).setL fun j hj => (hE j hj).2, .refl _ s, by rw [hpc, hxd]; rfl, trivial⟩

/-- **The rounds of a loop in hardware.** `s` is at the body's start `B` with the counter at the passes that are left. -/
theorem hw_rounds {f : Nat} (hpn : ovf.full → PanAt ovf lim c n sp) {c1 : HCtx} {K H : LSet}
    {l i d : Nat} {N : Operand} {a r0 rest : List Stmt} (hil : i ≠ l) (hta : tameL c1.al c1.imm a = true) (htr : tameL c1.al c1.imm r0 = true)
    {t : Nat} (hup : ups i (a ++ r0) t = true) (ht : t ≤ 10) (hN : ∀ j, N = .loc j → j ≠ l ∧ (Stmt.writesL a).has j = false ∧ (Stmt.writesL r0).has j = false)
    {ex : List LSet} (LP : LoopBody P prog ks ar chk need ovf Gd lim c c1 arr n sp top f ex H l d a r0 K)
    (hoa : Stmt.okHL ar arr n a = true) (hor : Stmt.okHL ar arr n r0 = true)
    {r : Res} {e' : Nat → Word} {m' : Nat → Half} {exits : List Nat} {out : LSet} {A L x : Nat} (hxd : x = exits.getD d 0)
    (hex : ∀ d, Below n (ex.getD d 0))
    (hcr : CallRoom Gd ovf.hid ks chk need lim sp (.loop (.assign l (.binary .isBelow (.loc i) N) :: .cond (.loc l) a [.exit (d + 1)] :: r0) :: rest))
    {B : Nat} {body : List Op} (hbody : ∀ q q' y, body = Stmt.codeHL c1 q y a ++ Stmt.codeHL c1 q' y r0)
    (hB0 : Placed prog B ((body ++ [.loopEnd B]) ++ [.jmp x, .nop, .nop]))
    (g : Nat) (hg : g ≤ f) (e : Nat → Word) (m : Nat → Half) (s : St) (hpc : s.pc = B) (hW : ((N.up t).val e).toNat = (N.val e).toNat + (2 ^ t - 1))
    (hlc : s.lc = (left_ ((N.up t).val e) (e i) t).toNat)
    (hlt : (e i).toNat < (N.val e).toNat) (hA : AtH Gd c1 sp K e m s)
    (hx : execG Gd P (g + 1) top (.loop (.assign l (.binary .isBelow (.loc i) N) :: .cond (.loc l) a [.exit (d + 1)] :: r0) :: rest) e m = some (r, e', m')) :
    EndH prog ks ovf Gd c n sp (Stmt.callsL (.loop (.assign l (.binary .isBelow (.loc i) N) :: .cond (.loc l) a [.exit (d + 1)] :: r0) :: rest)) A L exits ex out r e' m' s := by
  match g with
  | 0 => simp [execG] at hx
  | 1 =>
    dsimp only [execG] at hx
    simp only [Rvalue.evalG, Rvalue.eval, canApplyB, execG] at hx
    simp at hx
  | g + 2 =>
  have hB := hB0.left
  have hAa := (hA.mono fun j hj => (LP.live_a j hj).1).setL (l := l) (v := 1#32) fun j hj => (LP.live_a j hj).2
  have hbK : ∀ d, Below n ((K :: ex).getD d 0) := fun d => by cases d with | zero => exact LP.below | succ d => exact hex d
  -- the test's value, then the two parts of the body
  rw [execG] at hx
  cases hxb : execG Gd P (g + 2) top (.assign l (.binary .isBelow (.loc i) N) :: .cond (.loc l) a [.exit (d + 1)] :: r0) e m with
  | none => rw [hxb] at hx; cases hx
  | some y =>
  obtain ⟨r1, e1, m1⟩ := y
  rw [hxb] at hx
  rw [execG, show (Rvalue.binary .isBelow (.loc i) N).evalG Gd e m top = some 1#32 by
    have : (e i).ult (N.val e) = true := by simpa [BitVec.ult] using hlt
    show some (bit ((e i).ult (N.val e))) = _
    rw [this]; rfl] at hxb
  simp only at hxb
  rw [execG, show (Operand.loc l).val (Mir.setL e l 1#32) = 1#32 by simp [Operand.val, Mir.setL], if_pos (by decide)] at hxb
  cases hxa : execG Gd P g top a (Mir.setL e l 1#32) m with
  | none => rw [hxa] at hxb; cases hxb
  | some y =>
  obtain ⟨r2, e2, m2⟩ := y
  rw [hxa] at hxb
  have hU0 : UpOk (e i) [(i, 0#32)] (Mir.setL e l 1#32) := fun y hy => by
    rw [List.mem_singleton.mp hy, BitVec.add_zero]; exact if_neg hil
  obtain ⟨rfl, hwa, hU1⟩ := soft_run a (tameL_soft a hta) g hxa hU0
  simp only at hxb
  obtain ⟨rfl, hwr, hU2⟩ := soft_run r0 (tameL_soft r0 htr) g hxb hU1
  have hi1 : e1 i = e i + BitVec.ofNat 32 (2 ^ t) := by
    unfold ups at hup
    rw [List.foldl_append] at hup
    split at hup
    · rename_i v hv; rw [← beq_iff_eq.mp hup]; exact hU2 _ (upsLookup_mem hv)
    · cases hup
  have hN1 : N.val e1 = N.val e := by
    cases N with
    | const v => rfl
    | loc j =>
      obtain ⟨h1, h2, h3⟩ := hN j rfl
      show e1 j = e j
      rw [hwr j h3, hwa j h2]
      exact if_neg h1
  have hN2 : (N.up t).val e1 = (N.up t).val e := by
    cases N with
    | const v => rfl
    | loc j => exact hN1
  simp only at hx
  -- the body's code
  have hsa := tame_code (c := c1) _ a (Nat.le_refl _) hta
  have hsr := tame_code (c := c1) _ r0 (Nat.le_refl _) htr
  have hst : ∀ op ∈ body, op.straight := fun op h => by
    rw [hbody 0 0 []] at h
    exact (List.mem_append.mp h).elim (hsa.2 _ _ op) (hsr.2 _ _ op)
  have hbB := hbody B (B + (Stmt.codeHL c1 B [] a).length) []
  have hend : prog[B + body.length]? = some (.loopEnd B) := by simpa using hB.right 0 (by simp)
  have hPb := hB.left
  rw [hbB] at hPb
  have hcl : Stmt.callsL (.loop (.assign l (.binary .isBelow (.loc i) N) :: .cond (.loc l) a [.exit (d + 1)] :: r0) :: rest) = false →
      Stmt.callsL a = false ∧ Stmt.callsL r0 = false := fun h => by
    simp only [Stmt.callsL, Stmt.calls, Bool.or_eq_false_iff] at h; exact ⟨h.1.2.1.1, h.1.2.2⟩
  have hcrb := hcr.loop
  have hrun := (LP.sim g (by omega)).2 a _ m .done e2 m2 B [] (K :: ex) _ { s with lc := 0 } hxa (fun h => nomatch h) hoa LP.ok_a hbK
    (Stmt.liveL_below c1.al.dead r0 _ _ hor hbK LP.below) hPb.left hpc hcrb.tail.cond_a (hAa.lc 0)
  rcases hrun with hrun | ⟨u1, k1, k2, k3, k4, -⟩
  · exact .inl (PanRun.lift hB.left hst hend hpc hA.jump hA.trap hrun)
  have hrun := (LP.sim g (by omega)).2 r0 _ m2 .done e1 m1 _ [] (K :: ex) K u1 hxb (fun h => nomatch h) hor LP.ok_r hbK LP.below hPb.right k4 hcrb.tail.tail k2
  rcases hrun with hrun | ⟨u2, q1, q2, q3, q4, -⟩
  · exact .inl (PanRun.lift hB.left hst hend hpc hA.jump hA.trap (PanRun.preS k1 (fun q => (k3.homes LP.homes).keep8 (hpn q)) hrun))
  have h1 := lift_lc hB.left hst hend hpc hA.jump hA.trap (k1.trans q1) q2.trap
  have hpc2 : u2.pc = B + body.length := by
    rw [q4, hbB, List.length_append]; simp only [endPc]; omega
  obtain ⟨c1', c2, c3⟩ := count_down ht hW hlt
  have h2 : StepsIn (ovf.In Gd) ovf.hid prog ks s { u2 with pc := if s.lc = 1 then B + body.length + 1 else B, lc := s.lc - 1 } :=
    h1.trans (.ofRun 1 (fun f' => by
      rw [Nat.add_comm]
      exact run_loopEnd { u2 with lc := s.lc } _ f' hpc2 hend q2.quiet q2.jump q2.trap (by rw [show ({ u2 with lc := s.lc } : St).lc = s.lc from rfl, hlc]; exact c2))
      fun i hi => .of_eq (run_stores i _ fun k hk o ho => by
        obtain rfl : k = 0 := by omega
        rw [show Backend.run prog 0 { u2 with lc := s.lc } = { u2 with lc := s.lc } from rfl, show ({ u2 with lc := s.lc } : St).pc = _ from hpc2, hend] at ho
        cases ho; rfl))
  have hK0 : KeepH ovf Gd c n sp (Stmt.callsL (.loop (.assign l (.binary .isBelow (.loc i) N) :: .cond (.loc l) a [.exit (d + 1)] :: r0) :: rest)) s u2 :=
    KeepH.trans (s := s) (t := u1) (KeepH.homes LP.homes ⟨k3.rs, k3.a, k3.g, k3.mem⟩) (q3.homes LP.homes) hcl
  have hA2 : AtH Gd c1 sp K e1 m1 u2 := q2
  by_cases hk : s.lc = 1
  · rw [if_pos hk] at h2
    have hj3 := (Placed.move hB0.right (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) :
      Placed prog (B + body.length + 1) [.jmp x, .nop, .nop]).three
    have h3 := h2.trans (.jump3 rfl hj3.1 hj3.2.1 hj3.2.2 rfl q2.jump q2.trap fun f' => by
      exact run_jmp prog { u2 with pc := B + body.length + 1, lc := s.lc - 1 } _ _ f' rfl hj3.1 hj3.2.1 hj3.2.2 q2.quiet q2.jump q2.trap)
    refine EndH.pre (c1 := Stmt.callsL (.loop (.assign l (.binary .isBelow (.loc i) N) :: .cond (.loc l) a [.exit (d + 1)] :: r0) :: rest)) hpn h3
      ⟨hK0.rs, hK0.a, hK0.g, hK0.mem⟩ ?_ (fun h => ⟨h, h⟩)
    refine exit_end LP.exit (fun j hj => (LP.exit j hj).1) rfl hxd rfl
      (AtH.homes (c := c1) (fun j hj => (LP.same j hj).symm) ⟨hA2.sp, hA2.quiet, hA2.jump, hA2.trap, hA2.holds, hA2.agree⟩) hx ?_
    rw [hN1, hi1]
    exact fun h => c3.mpr h (by rw [← hlc]; exact hk)
  · refine EndH.pre (c1 := Stmt.callsL (.loop (.assign l (.binary .isBelow (.loc i) N) :: .cond (.loc l) a [.exit (d + 1)] :: r0) :: rest)) hpn h2
      ⟨hK0.rs, hK0.a, hK0.g, hK0.mem⟩ ?_ (fun h => ⟨h, h⟩)
    exact hw_rounds hpn hil hta htr hup ht hN LP hoa hor hxd hex hcr hbody hB0 (g + 1) (by omega) e1 m1 _ (by rw [if_neg hk])
      (by rw [hN1, hN2]; exact hW) (by rw [hN2, hi1, c1', ← hlc]) (by rw [hN1, hi1]; exact c3.mp (by rw [← hlc]; exact hk)) ⟨hA2.sp, hA2.quiet, hA2.jump, hA2.trap, hA2.holds, hA2.agree⟩ hx
termination_by g

omit [Vspa.Backend.Outs] in
/-- The distance to the bound. -/
theorem hwDiff_ok {al : Alloc} (hal : al.Good) {e : Nat → Word} {s : St} (hq : s.Quiet) (i : Nat) (N : Operand)
    (hi : InHome al e s i) (hN : ∀ j, N.uses.has j = true → InHome al e s j) :
    SameBut (fun r => r = scr0 ∨ r = scr1) (fun _ => False) s (runOps (hwDiff al i N) s) ∧
      (runOps (hwDiff al i N) s).g scr1 = N.val e - e i := by
  obtain ⟨h1, v1⟩ := src_ok hq scr0 N hN
  obtain ⟨h2, v2⟩ := src_ok h1.quiet scr1 (.loc i) (fun j hj => by
    simp only [Operand.uses, LSet.has_one, decide_eq_true_eq] at hj
    subst hj
    exact h1.inHome hi fun r hr h => hal.s0 i (by rw [hr, h]))
  have va : (runOps (srcCode al scr1 (.loc i)) (runOps (srcCode al scr0 N) s)).g (srcReg al scr0 N) = N.val e := by
    rw [h2.g _ (srcReg_ne N hal.s1 scr_ne), v1]
  have ht : runOps (hwDiff al i N) s = runOps [.alu .sub scr1 (srcReg al scr0 N) (srcReg al scr1 (.loc i))]
      (runOps (srcCode al scr1 (.loc i)) (runOps (srcCode al scr0 N) s)) := by
    unfold hwDiff; rw [runOps_append, runOps_append]
  obtain ⟨hp, hf⟩ := h2.quiet
  have key : (runOps (hwDiff al i N) s).Quiet ∧ (runOps (hwDiff al i N) s).g scr1 = N.val e - e i := by
    rw [ht, ← va, show e i = (Operand.loc i).val e from rfl, ← v2]
    simp [St.Quiet, runOps, step, Backend.exec, age, hp, hf, St.write, Alu.latency, Alu.eval, upd]
  refine ⟨?_, key.2⟩
  have q := key.1
  rw [ht] at q ⊢
  exact ((h1.mono (fun _ h => .inl h) (fun _ h => h)).trans (h2.mono (fun _ h => .inr h) (fun _ h => h))).trans (.of h2.quiet (by opw) q)

omit [Vspa.Backend.Outs] in
theorem hwDiff_straight (al : Alloc) (i : Nat) (N : Operand) : ∀ op ∈ hwDiff al i N, op.straight := by
  intro op h
  simp only [hwDiff, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · exact (srcCode_in al _ _ op h).1
  · exact (srcCode_in al _ _ op h).1
  · subst h; rfl

omit [Vspa.Backend.Outs] in
theorem hwDiff_no (al : Alloc) (i : Nat) (N : Operand) : noPut (hwDiff al i N) = true :=
  noPut_append.mpr ⟨srcCode_no _ _ _, noPut_append.mpr ⟨srcCode_no _ _ _, rfl⟩⟩

/-- The count. -/
theorem hwCount_ok {al : Alloc} (hal : al.Good) {e : Nat → Word} {s : St} (hq : s.Quiet) (i : Nat) (N : Operand) {t : Nat} (ht : t ≤ 10)
    (hi : InHome al e s i) (hN : ∀ j, N.uses.has j = true → InHome al e s j) :
    SameBut (fun r => r = scr0 ∨ r = scr1) (fun _ => False) s (runOps (hwCount al i N t) s) ∧
      (runOps (hwCount al i N t) s).g scr1 = left_ ((N.up t).val e) (e i) t := by
  obtain ⟨h1, v1⟩ := hwDiff_ok hal hq i (N.up t) hi fun j hj => hN j (by cases N <;> first | exact hj | simp [Operand.up, Operand.uses, LSet.has_zero] at hj)
  unfold hwCount
  rw [runOps_append]
  split
  · next h0 => subst h0; exact ⟨h1, by show (runOps (hwDiff al i (N.up 0)) s).g scr1 = _; rw [v1]; simp [left_]⟩
  · obtain ⟨hp, hf⟩ := h1.quiet
    have key : (runOps [.alui .sr scr1 scr1 (BitVec.ofNat 32 t)] (runOps (hwDiff al i (N.up t)) s)).Quiet ∧
        (runOps [.alui .sr scr1 scr1 (BitVec.ofNat 32 t)] (runOps (hwDiff al i (N.up t)) s)).g scr1 = left_ ((N.up t).val e) (e i) t := by
      have h32 : t % 32 = t := by omega
      simp [St.Quiet, runOps, step, Backend.exec, age, hp, hf, St.write, Alu.latency, Alu.eval, upd, left_, ← v1, h32]
    exact ⟨h1.trans (.of h1.quiet (by opw) key.1), key.2⟩

theorem hwCount_straight (al : Alloc) (i : Nat) (N : Operand) (t : Nat) : ∀ op ∈ hwCount al i N t, op.straight := by
  intro op h
  rcases List.mem_append.mp h with h | h
  · exact hwDiff_straight _ _ _ _ h
  · split at h
    · cases h
    · rw [List.mem_singleton.mp h]; rfl

theorem hwCount_no (al : Alloc) (i : Nat) (N : Operand) (t : Nat) : noPut (hwCount al i N t) = true :=
  noPut_append.mpr ⟨hwDiff_no _ _ _, by split <;> rfl⟩

/-- Into a loop in hardware, with the count in `scr1`. -/
theorem hw_enter {f : Nat} (hpn : ovf.full → PanAt ovf lim c n sp) {c1 : HCtx} {K H : LSet}
    {l i d : Nat} {N : Operand} {a r0 rest : List Stmt} (hil : i ≠ l) (hta : tameL c1.al c1.imm a = true) (htr : tameL c1.al c1.imm r0 = true)
    {t : Nat} (hup : ups i (a ++ r0) t = true) (ht : t ≤ 10) (hN : ∀ j, N = .loc j → j ≠ l ∧ (Stmt.writesL a).has j = false ∧ (Stmt.writesL r0).has j = false)
    {ex : List LSet} (LP : LoopBody P prog ks ar chk need ovf Gd lim c c1 arr n sp top f ex H l d a r0 K)
    (hoa : Stmt.okHL ar arr n a = true) (hor : Stmt.okHL ar arr n r0 = true)
    {r : Res} {e' : Nat → Word} {m' : Nat → Half} {exits : List Nat} {out : LSet} {A L x : Nat} (hxd : x = exits.getD d 0)
    (hex : ∀ d, Below n (ex.getD d 0))
    (hcr : CallRoom Gd ovf.hid ks chk need lim sp (.loop (.assign l (.binary .isBelow (.loc i) N) :: .cond (.loc l) a [.exit (d + 1)] :: r0) :: rest))
    {p : Nat} {body : List Op} (hbody : ∀ q q' y, body = Stmt.codeHL c1 q y a ++ Stmt.codeHL c1 q' y r0)
    (hP : Placed prog p ([.nop, .setLoop scr1, .nop] ++ ((body ++ [.loopEnd (p + 3)]) ++ [.jmp x, .nop, .nop])))
    (e : Nat → Word) (m : Nat → Half) (u : St) (hpc : u.pc = p) (hW : ((N.up t).val e).toNat = (N.val e).toNat + (2 ^ t - 1))
    (hg : u.g scr1 = left_ ((N.up t).val e) (e i) t) (hle : (left_ ((N.up t).val e) (e i) t).toNat ≤ 65536)
    (hlt : (e i).toNat < (N.val e).toNat) (hA : AtH Gd c1 sp K e m u)
    (hx : execG Gd P (f + 1) top (.loop (.assign l (.binary .isBelow (.loc i) N) :: .cond (.loc l) a [.exit (d + 1)] :: r0) :: rest) e m = some (r, e', m')) :
    EndH prog ks ovf Gd c n sp (Stmt.callsL (.loop (.assign l (.binary .isBelow (.loc i) N) :: .cond (.loc l) a [.exit (d + 1)] :: r0) :: rest)) A L exits ex out r e' m' u := by
  have h0 : prog[p + 1]? = some (.setLoop scr1) := by simpa using hP.left 1 (by simp)
  have h1 : prog[p + 1 + 1]? = some .nop := by simpa using hP.left 2 (by simp)
  have hP5 : Placed prog p [.nop] := Placed.left (b := [.setLoop scr1, .nop]) hP.left
  have r2 := StepsIn.seg0 (R := ovf.In Gd) (H := ovf.hid) (ks := ks) hP5 (by simp [Op.straight]) hpc hA.jump hA.trap rfl
  rw [show runOps [.nop] u = u from age_quiet u hA.quiet] at r2
  have hpos : 0 < (u.g scr1).toNat := by rw [hg]; exact (count_down ht hW hlt).2.1
  have run3 := r2.trans (.ofRun (ks := ks) 2 (fun f' => by
    rw [Nat.add_comm]
    exact run_setLoop { u with pc := p + 1 } _ f' scr1 rfl h0 h1 hA.quiet hA.jump hA.trap hpos (by rw [hg]; exact hle))
    (setLoop_mem rfl h0 h1 hA.quiet hA.jump hA.trap hpos (by rw [hg]; exact hle)))
  refine EndH.pre (c1 := false) hpn run3 ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ ?_ (fun h => ⟨rfl, h⟩)
  exact hw_rounds hpn hil hta htr hup ht hN LP hoa hor hxd hex hcr hbody
    (Placed.move hP.right (by simp only [List.length_cons, List.length_nil])) f (Nat.le_refl f) e m _ rfl hW
    (by show (u.g scr1).toNat = _; rw [hg]) hlt ((hA.lc _).pc _) hx

/-- **A loop.** -/
theorem hs_loop {f : Nat} (ih' : ∀ f', f' ≤ f → HSim P prog ks ar chk need ovf Gd lim c arr n sp top f')
    (ihc : ∀ i, c.al.fused.has i = false → ∀ f', f' ≤ f → HSim P prog ks ar chk need ovf Gd lim { c with al := c.al.cut i } arr n sp top f')
    (lih' : ∀ f', f' ≤ f + 1 → LSim P prog ks ar chk need ovf Gd lim c arr n sp top f') (hal : c.al.Good)
    (hdf : ∀ l, c.al.fused.has l = true → c.al.dead.has l = false)
    (b rest : List Stmt) : HS P prog ks ar chk need ovf Gd lim c arr n sp top (f + 1) (.loop b :: rest) := by
  intro e m r e' m' at_ exits ex out s hx hna hok hck hex hout hP hpc hcr hA
  have hnf : fusedHd c.al (.loop b :: rest) = false := rfl
  have hP' := hP
  rw [codeHL_cons hnf, Stmt.codeH] at hP'
  have hP0 := hP'.left
  cases hh : hwOf c.al c.imm b with
  | none =>
    have e0 : (loopPre c.al (c.inLoop b).al c.imm at_ exits b fun _ => Stmt.codeHL (c.inLoop b) at_ [] b) = [] := by unfold loopPre; rw [hh]
    have e1 : hwSole c.al c.imm b = false := by unfold hwSole; rw [hh]
    simp only [e0, e1, Bool.false_eq_true, if_false, List.nil_append, List.length_nil, Nat.add_zero] at hP0
    exact lih' (f + 1) (Nat.le_refl _) b rest e m r e' m' _ exits ex out s at_ _ hx hna hok hck hex hout hP0 hpc hcr hA
  | some y =>
  obtain ⟨i, N, d, t⟩ := y
  obtain ⟨l, o, a, r0, rfl, hw⟩ := hwOf_some hh
  obtain ⟨c1, hc1⟩ : ∃ x, x = c.inLoop (.assign l (.binary .isBelow (.loc i) N) :: .cond o a [.exit (d + 1)] :: r0) := ⟨_, rfl⟩
  have hc1' : c1 = { c with al := c.al.inLoop i } := by rw [hc1]; unfold HCtx.inLoop; rw [hh]
  have hw' := hw
  simp only [hwOk, Bool.and_eq_true] at hw'
  obtain ⟨⟨⟨⟨⟨⟨⟨-, hfl⟩, hil⟩, hta⟩, htr⟩, hup⟩, ht⟩, hNb⟩ := hw'
  have ht : t ≤ 10 := Nat.le_of_ble_eq_true ht
  have hil : i ≠ l := fun h => by rw [h, Nat.beq_refl] at hil; cases hil
  have hfl1 : c1.al.fused.has l = true := by rw [hc1', show (c.al.inLoop i).fused = c.al.fused by unfold Alloc.inLoop Alloc.cut; split <;> rfl]; exact hfl
  have hta1 : tameL c1.al c1.imm a = true := by rw [hc1']; exact hta
  have htr1 : tameL c1.al c1.imm r0 = true := by rw [hc1']; exact htr
  obtain ⟨body, hbd⟩ : ∃ body, body = (Stmt.codeHL c1 at_ [] (.assign l (.binary .isBelow (.loc i) N) :: .cond o a [.exit (d + 1)] :: r0)).drop
    ((testCmp c1.al c1.imm .isBelow (.loc i) N).length + 3) := ⟨_, rfl⟩
  have hbody : ∀ q q' y, body = Stmt.codeHL c1 q y a ++ Stmt.codeHL c1 q' y r0 := fun q q' y => hbd.trans (hw_body hfl1 hta1 htr1 _ _ q q' y)
  obtain ⟨x, hxd⟩ : ∃ x, x = exits.getD d 0 := ⟨_, rfl⟩
  have hpre : (loopPre c.al c1.al c.imm at_ exits (.assign l (.binary .isBelow (.loc i) N) :: .cond o a [.exit (d + 1)] :: r0) fun _ =>
      Stmt.codeHL c1 at_ [] (.assign l (.binary .isBelow (.loc i) N) :: .cond o a [.exit (d + 1)] :: r0)) =
      hwPre c.al (testCmp c.al c.imm .isBelow (.loc i) N) body at_ i N t x := by
    unfold loopPre; rw [hh, hbd, hxd, show c1.imm = c.imm by rw [hc1']]
  rw [← hc1, hpre] at hP0
  obtain ⟨tst, htst⟩ : ∃ t, t = testCmp c.al c.imm .isBelow (.loc i) N := ⟨_, rfl⟩
  obtain ⟨bAt, hbAt⟩ : ∃ x, x = at_ + tst.length + 3 + ((hwCount c.al i N t).length + (hwGuard N 0).length + 3) := ⟨_, rfl⟩
  have ha2 : at_ + (hwPre c.al (testCmp c.al c.imm .isBelow (.loc i) N) body at_ i N t x).length = bAt + body.length + 4 := by
    simp only [hwPre, List.length_append, List.length_cons, List.length_nil, hbAt, htst]
    rw [hwGuard_len N _ 0]; omega
  have hPP : Placed prog at_ (hwPre c.al (testCmp c.al c.imm .isBelow (.loc i) N) body at_ i N t x) := by
    split at hP0
    · exact hP0
    · exact hP0.left
  have hPO : ∀ j, N = .loc j → Placed prog (bAt + body.length + 4) (oldLoop c (bAt + body.length + 4) exits
      (.assign l (.binary .isBelow (.loc i) N) :: .cond o a [.exit (d + 1)] :: r0)) := by
    intro j hj
    rw [if_neg (by unfold hwSole; rw [hh, hj]; simp), ha2] at hP0
    have := hP0.right
    rw [ha2] at this; exact this
  clear hbd hpre hP0 hP' hP hc1
  simp only [hwPre] at hPP
  rw [← htst, ← hbAt] at hPP
  -- the locals of the test
  obtain ⟨H, hlv, hbl, hbel, hokb, hckb, hsub⟩ := loop_parts hok hck hex hout
  obtain ⟨ho, -, -, hlive⟩ := pair_live (Gd := Gd) (sp := sp) hdf hfl hckb
  subst ho
  have hin := (hlive e m s ((hlv ▸ hA).mono hsub)).1
  have hi : InHome c.al e s i := hin i (by simp [Rvalue.uses, Operand.uses, LSet.has_or, LSet.has_one])
  have hN : ∀ j, N.uses.has j = true → InHome c.al e s j := fun j hj => hin j (by simp only [Rvalue.uses, LSet.has_or, hj, Bool.or_true])
  have hpn := (ih' f (Nat.le_refl f)).1
  obtain ⟨K, LP, -⟩ := loop_body hdf ihc ih' hw hok hck hex hout
  rw [← hc1'] at LP
  have pre : ∀ {t : St}, StepsIn (ovf.In Gd) ovf.hid prog ks s t → KeepH ovf Gd c n sp false s t → EndH prog ks ovf Gd c n sp _ at_ _ exits ex out r e' m' t →
      EndH prog ks ovf Gd c n sp (Stmt.callsL (.loop (.assign l (.binary .isBelow (.loc i) N) :: .cond (.loc l) a [.exit (d + 1)] :: r0) :: rest)) at_
        (Stmt.codeHL c at_ exits (.loop (.assign l (.binary .isBelow (.loc i) N) :: .cond (.loc l) a [.exit (d + 1)] :: r0) :: rest)).length exits ex out r e' m' s :=
    fun h1 h2 h3 => EndH.pre hpn h1 h2 h3 fun h => ⟨rfl, h⟩
  -- the test
  obtain ⟨t1, t2⟩ := testCmp0_ok hal (imm := c.imm) hA.quiet .isBelow (.loc i) N (fun j hj => by
    simp only [Operand.uses, LSet.has_one, decide_eq_true_eq] at hj; subst hj; exact hi) hN
  rw [show testCmp0 c.al c.imm .isBelow (.loc i) N = testCmp c.al c.imm .isBelow (.loc i) N from rfl, ← htst] at t1 t2
  obtain ⟨A1, K1⟩ := hA.scr (ovf := ovf) (n := n) hal t1
  have hj1 := hPP.left.right.three
  have run1 := (StepsIn.seg0 (R := ovf.In Gd) (H := ovf.hid) (ks := ks) hPP.left.left (by rw [htst]; exact testCmp_straight _ _ _ _ _) hpc hA.jump hA.trap (by rw [htst]; exact testCmp_no _ _ _ _ _)).trans
    (.jump3 rfl hj1.1 hj1.2.1 hj1.2.2 rfl A1.jump A1.trap fun f' => by
      exact run_jmpc prog { runOps tst s with pc := at_ + tst.length } _ _ _ f' rfl hj1.1 hj1.2.1 hj1.2.2 t1.quiet A1.jump A1.trap)
  dsimp only at run1
  by_cases hlt : (e i).toNat < (N.val e).toNat
  rotate_left
  · rw [if_pos (show Cond.on .hs (runOps tst s).flags.1 (runOps tst s).flags.2 = true by rw [t2]; exact decide_eq_true (Nat.le_of_not_lt hlt))] at run1
    refine pre run1 (K1.pc _) (exit_end LP.exit ?_ rfl hxd rfl (A1.pc _) hx fun h => hlt h)
    exact fun j hj => (LP.sub j (LP.exit j hj).1)
  rw [if_neg (show ¬ Cond.on .hs (runOps tst s).flags.1 (runOps tst s).flags.2 = true by rw [t2]; exact fun h => absurd (of_decide_eq_true h) (Nat.not_le_of_lt hlt))] at run1
  -- the count
  have hP2 := Placed.move (q := at_ + tst.length + 3) hPP.right (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  obtain ⟨s1, hs1⟩ : ∃ x, x = ({ runOps tst s with pc := at_ + tst.length + 3 } : St) := ⟨_, rfl⟩
  rw [← hs1] at run1
  have A1' : AtH Gd c sp _ e m s1 := hs1 ▸ A1.pc _
  have K1' : KeepH ovf Gd c n sp false s s1 := hs1 ▸ K1.pc _
  have hsc : ∀ j, c.al.home j ≠ .reg scr0 ∧ c.al.home j ≠ .reg scr1 := fun j => ⟨hal.s0 j, hal.s1 j⟩
  have hom : ∀ {j : Nat}, InHome c.al e s j → InHome c.al e s1 j := fun {j} h => by
    have := t1.inHome h fun r hr h => by 
      rcases h with h | h
      · exact hal.s0 _ (h ▸ hr)
      · exact hal.s1 _ (h ▸ hr)
    rw [hs1]; exact this
  obtain ⟨w1, w2⟩ := hwCount_ok hal A1'.quiet i N ht (hom hi) fun j hj => hom (hN j hj)
  obtain ⟨A2, K2⟩ := A1'.scr (ovf := ovf) (n := n) hal w1
  have run2 := run1.trans (StepsIn.seg0 (ks := ks) hP2.left (hwCount_straight _ _ _ _) (by rw [hs1]) A1'.jump A1'.trap (hwCount_no _ _ _ _))
  have K2' := K1'.trans (cl := false) K2 fun h => ⟨h, h⟩
  obtain ⟨s2, hs2⟩ : ∃ x, x = ({ runOps (hwCount c.al i N t) s1 with pc := at_ + tst.length + 3 + (hwCount c.al i N t).length } : St) := ⟨_, rfl⟩
  rw [← hs2] at run2
  have A2' : AtH Gd c sp _ e m s2 := hs2 ▸ A2.pc _
  have K3' : KeepH ovf Gd c n sp false s s2 := hs2 ▸ K2'.pc _
  have hv2 : s2.g scr1 = left_ ((N.up t).val e) (e i) t := by rw [hs2]; exact w2
  -- into the loop, from a state with a count that fits
  have hW : ((N.up t).val e).toNat = (N.val e).toNat + (2 ^ t - 1) := by
    cases N with
    | const v =>
      have h1 : v.toNat + (2 ^ t - 1) ≤ 65536 := Nat.le_of_ble_eq_true hNb
      show (v + BitVec.ofNat 32 (2 ^ t - 1)).toNat = v.toNat + (2 ^ t - 1)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 ^ t - 1) (by omega), Nat.mod_eq_of_lt (by omega)]
    | loc j =>
      simp only [Bool.and_eq_true] at hNb
      rw [Nat.eq_of_beq_eq_true hNb.1.1.1]; rfl
  have enter : ∀ u : St, StepsIn (ovf.In Gd) ovf.hid prog ks s u → AtH Gd c sp (Stmt.liveL c.al.dead ex out (.loop (.assign l (.binary .isBelow (.loc i) N) :: .cond (.loc l) a [.exit (d + 1)] :: r0) :: rest)) e m u →
      KeepH ovf Gd c n sp false s u → u.g scr1 = left_ ((N.up t).val e) (e i) t → (left_ ((N.up t).val e) (e i) t).toNat ≤ 65536 → u.pc = bAt - 3 →
      EndH prog ks ovf Gd c n sp (Stmt.callsL (.loop (.assign l (.binary .isBelow (.loc i) N) :: .cond (.loc l) a [.exit (d + 1)] :: r0) :: rest)) at_
        (Stmt.codeHL c at_ exits (.loop (.assign l (.binary .isBelow (.loc i) N) :: .cond (.loc l) a [.exit (d + 1)] :: r0) :: rest)).length exits ex out r e' m' s := by
    intro u r1 At Kt hg hle hpt
    have hP3 : Placed prog (bAt - 3) ([.nop, .setLoop scr1, .nop] ++ ((body ++ [.loopEnd bAt]) ++ [.jmp x, .nop, .nop])) :=
      Placed.move hP2.right.right (by rw [hwGuard_len N _ 0]; omega)
    have hokb' := hokb
    simp only [Stmt.okHL, Stmt.okH, Bool.and_eq_true] at hokb'
    refine pre r1 Kt (hw_enter hpn hil hta1 htr1 hup ht (fun j hj => ?_) LP hokb'.2.1.1.2 hokb'.2.2 hxd hex hcr hbody
      (by rw [show bAt - 3 + 3 = bAt by omega]; exact hP3) e m u hpt hW hg hle hlt (AtH.homes LP.same (At.mono LP.sub)) hx)
    subst hj
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hNb
    exact ⟨fun h => absurd hNb.1.1.2 (by rw [h, Nat.beq_refl]; simp), hNb.1.2, hNb.2⟩
  cases N with
  | const v =>
    refine enter s2 run2 A2' K3' hv2 ?_ (by rw [hs2, hbAt]; simp only [hwGuard, List.length_nil]; omega)
    have h1 : v.toNat + (2 ^ t - 1) ≤ 65536 := Nat.le_of_ble_eq_true hNb
    have h2 : (e i).toNat < v.toNat := hlt
    have h3 : (((Operand.const v).up t).val e).toNat = v.toNat + (2 ^ t - 1) := hW
    rw [left_, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    refine Nat.le_trans (Nat.div_le_self _ _) ?_
    rw [BitVec.toNat_sub, h3]; omega
  | loc j =>
    have hPg : Placed prog (at_ + tst.length + 3 + (hwCount c.al i (.loc j) t).length)
        ([.mvi scr0 65536#32, .cmp scr0 scr1, .nop] ++ [.jmpc .lo (bAt + body.length + 4), .nop, .nop]) := hP2.right.left
    have hj3 := hPg.right.three
    obtain ⟨hp, hf⟩ := A2'.quiet
    have key : (runOps [.mvi scr0 65536#32, .cmp scr0 scr1, .nop] s2).Quiet ∧
        (runOps [.mvi scr0 65536#32, .cmp scr0 scr1, .nop] s2).flags = (65536#32, (s2.g scr1 : FlagY)) := by
      have : scr1 ≠ scr0 := by decide
      simp [St.Quiet, runOps, step, Backend.exec, age, hp, hf, St.write, upd, this]
    have sb : SameBut (fun r => r = scr0 ∨ r = scr1) (fun _ => False) s2 (runOps [.mvi scr0 65536#32, .cmp scr0 scr1, .nop] s2) :=
      .of A2'.quiet (by opw) key.1
    have sb' : SameBut (fun r => r = scr0) (fun _ => False) s2 (runOps [.mvi scr0 65536#32, .cmp scr0 scr1, .nop] s2) :=
      .of A2'.quiet (by opw) key.1
    obtain ⟨A3, K3⟩ := A2'.scr (ovf := ovf) (n := n) hal sb
    have run3 := (run2.trans (StepsIn.seg0 (ks := ks) hPg.left (by simp [Op.straight]) (by rw [hs2]) A2'.jump A2'.trap rfl)).trans
      (.jump3 (ks := ks) rfl hj3.1 hj3.2.1 hj3.2.2 rfl A3.jump A3.trap fun f' => by
        exact run_jmpc prog { runOps [.mvi scr0 65536#32, .cmp scr0 scr1, .nop] s2 with pc := _ } _ _ _ f' rfl hj3.1 hj3.2.1 hj3.2.2 key.1 A3.jump A3.trap)
    dsimp only at run3
    have K4 := K3'.trans (cl := false) K3 fun h => ⟨h, h⟩
    by_cases hbig : 65536 < (s2.g scr1).toNat
    · rw [if_pos (show Cond.on .lo (runOps [.mvi scr0 65536#32, .cmp scr0 scr1, .nop] s2).flags.1 (runOps [.mvi scr0 65536#32, .cmp scr0 scr1, .nop] s2).flags.2 = true by
        rw [key.2]; exact decide_eq_true hbig)] at run3
      exact pre run3 (K4.pc _) (lih' (f + 1) (Nat.le_refl _) _ rest e m r e' m' _ exits ex out _ at_ _ hx hna hok hck hex hout (hPO j rfl) rfl hcr (A3.pc _))
    · rw [if_neg (show ¬ Cond.on .lo (runOps [.mvi scr0 65536#32, .cmp scr0 scr1, .nop] s2).flags.1 (runOps [.mvi scr0 65536#32, .cmp scr0 scr1, .nop] s2).flags.2 = true by
        rw [key.2]; exact fun h => hbig (of_decide_eq_true h))] at run3
      refine enter _ run3 (A3.pc _) (K4.pc _) ((sb'.g scr1 (by decide)).trans hv2) (by rw [← hv2]; omega) ?_
      show _ + _ + 3 = _
      rw [hbAt]; simp only [hwGuard, List.length_cons, List.length_nil]; omega

/-- **A counter that starts at a constant, and its loop.** -/
theorem hs_known {f : Nat} (ih' : ∀ f', f' ≤ f → HSim P prog ks ar chk need ovf Gd lim c arr n sp top f')
    (ihc : ∀ i, c.al.fused.has i = false → ∀ f', f' ≤ f → HSim P prog ks ar chk need ovf Gd lim { c with al := c.al.cut i } arr n sp top f')
    (hF : FrameAt Gd lim c arr n sp top) (hal : c.al.Good) (hdf : ∀ l, c.al.fused.has l = true → c.al.dead.has l = false)
    {q : Nat} {rv : Rvalue} {b : List Stmt} {k : Word} (hk : hwRounds c.al c.imm q rv b = some k) :
    HS P prog ks ar chk need ovf Gd lim c arr n sp top (f + 1) [.assign q rv, .loop b] := by
  intro e m r e' m' at_ exits ex out s hx hna hok hck hex hout hP hpc hcr hA
  have hP' := hP
  rw [codeHL_known hk] at hP'
  unfold hwRounds at hk
  split at hk
  rotate_left
  · cases hk
  rename_i k0 i v d t hh
  split at hk
  rotate_left
  · cases hk
  rename_i hc
  cases hk
  simp only [Bool.and_eq_true] at hc
  obtain rfl := Nat.eq_of_beq_eq_true hc.1
  have hkv : k0.toNat < v.toNat := Nat.le_of_ble_eq_true hc.2
  obtain ⟨l, o, a, r0, rfl, hw⟩ := hwOf_some hh
  -- the counter
  have hok' := hok; have hck' := hck
  rw [okL_cons rfl, Bool.and_eq_true] at hck'
  rw [Stmt.okHL, Bool.and_eq_true] at hok'
  obtain ⟨hok1, hokr⟩ := hok'
  simp only [Stmt.okH, Bool.and_eq_true, decide_eq_true_eq] at hok1
  obtain ⟨hln, hrv⟩ := hok1
  have hPr := hP'.right
  obtain ⟨p, hp⟩ : ∃ p, p = at_ + (if c.al.free.has i then [] else Stmt.codeH c at_ exits (.assign i (.use (.const k0)))).length := ⟨_, rfl⟩
  rw [← hp] at hPr
  obtain ⟨L, hL⟩ : ∃ L, L = Stmt.liveL c.al.dead ex out [.loop (.assign l (.binary .isBelow (.loc i) (.const v)) :: .cond o a [.exit (d + 1)] :: r0)] := ⟨_, rfl⟩
  obtain ⟨s1, hpc1, hrun, A1, K1⟩ : ∃ s1 : St, s1.pc = p ∧ StepsIn (ovf.In Gd) ovf.hid prog ks s s1 ∧
      (∀ S : LSet, (∀ j, S.has j = true → L.has j = true) → (c.al.free.has i = true → S.has i = false) → AtH Gd c sp S (setL e i k0) m s1) ∧
      KeepH ovf Gd c n sp false s s1 := by
    by_cases hfr : c.al.free.has i = true
    · -- nobody reads it: it gets no code
      rw [if_pos hfr] at hp
      refine ⟨s, by rw [hpc, hp]; rfl, StepsIn.refl s, fun S hS hi => AtH.setL (fun j hj h => ?_) (hA.mono fun j hj => ?_), KeepH.refl _ _⟩
      · rw [h, hi hfr] at hj; cases hj
      · have hji : i ≠ j := fun h => by rw [← h, hi hfr] at hj; cases hj
        rw [Stmt.liveL, ← hL, Stmt.live]
        split
        · exact hS j hj
        · rw [LSet.has_or, LSet.has_del, LSet.has_one, hS j hj]; simp [hji]
    rw [if_neg hfr] at hp hP'
    obtain ⟨h1, h2⟩ := assign_ok hal (imm := c.imm) hA.quiet (by rw [hA.sp]; exact hF.fits) hA.agree i (.use (.const k0)) hln
      (Stmt.liveL_below _ _ ex out hokr hex hout) (okH_of_okA hrv) hck'.1 (by rw [← Stmt.liveL]; exact hA.holds) (v := k0) rfl
    have hke := h2.keep (ovf := ovf) hF hal hA.sp hln false
    have hrun := straight_run (H := ovf.hid) (ks := ks) hP'.left (by rw [Stmt.codeH]; exact assignCode_straight _ _ _ _) hpc hA.jump hA.trap
      (by rw [Stmt.codeH]; exact assignCode_one _ _ _ _) (by rw [Stmt.codeH]; exact (h2.keep (ovf := ovf.own) hF hal hA.sp hln false).1.same (ih' f (Nat.le_refl f)).1)
    rw [← hp, show Stmt.codeH c at_ exits (.assign i (.use (.const k0))) = assignCode c.al c.imm i (.use (.const k0)) by rw [Stmt.codeH]] at hrun
    have A1 : AtH Gd c sp L (setL e i k0) m { runOps (assignCode c.al c.imm i (.use (.const k0))) s with pc := p } :=
      hL ▸ AtH.pc ⟨h2.sp.trans hA.sp, h2.quiet, h2.keeps.jump.trans hA.jump, h2.keeps.trap.trans hA.trap, h1, fun h hh => (hke.2 h hh).trans (hA.agree h hh)⟩ _
    exact ⟨_, rfl, hrun, fun S hS _ => A1.mono hS, hke.1.pc _⟩
  -- the loop
  match f, ih', ihc, hx with
  | 0, _, _, hx => simp only [execG, Rvalue.evalG, Rvalue.eval] at hx; cases hx
  | f + 1, ih', ihc, hx =>
  have hx : execG Gd P (f + 1) top [.loop (.assign l (.binary .isBelow (.loc i) (.const v)) :: .cond o a [.exit (d + 1)] :: r0)] (setL e i k0) m = some (r, e', m') := by
    rw [execG] at hx; exact hx
  obtain ⟨H, hlv, hbl, hbel, hokb, hckb, hsub⟩ := loop_parts hokr hck'.2 hex hout
  obtain ⟨ho, -, -, -⟩ := pair_live (Gd := Gd) (sp := sp) hdf (by simp only [hwOk, Bool.and_eq_true] at hw; exact hw.1.1.1.1.1.1.2) hckb
  subst ho
  have hw' := hw
  simp only [hwOk, Bool.and_eq_true] at hw'
  obtain ⟨⟨⟨⟨⟨⟨⟨-, hfl⟩, hil⟩, hta⟩, htr⟩, hup⟩, ht⟩, hNb⟩ := hw'
  have ht : t ≤ 10 := Nat.le_of_ble_eq_true ht
  have hil : i ≠ l := fun h => by rw [h, Nat.beq_refl] at hil; cases hil
  have hpn := (ih' f (by omega)).1
  obtain ⟨K, LP, hKi⟩ := loop_body (f := f) hdf (fun j hj g hg => ihc j hj g (by omega)) (fun g hg => ih' g (by omega)) hw hokr hck'.2 hex hout
  obtain ⟨c1, hc1⟩ : ∃ x, x = c.inLoop (.assign l (.binary .isBelow (.loc i) (.const v)) :: .cond (.loc l) a [.exit (d + 1)] :: r0) := ⟨_, rfl⟩
  have hc1' : c1 = { c with al := c.al.inLoop i } := by rw [hc1]; unfold HCtx.inLoop; rw [hh]
  rw [← hc1', ← hL] at LP
  replace A1 := A1 K LP.sub hKi
  have hfl1 : c1.al.fused.has l = true := by rw [hc1', show (c.al.inLoop i).fused = c.al.fused by unfold Alloc.inLoop Alloc.cut; split <;> rfl]; exact hfl
  have hta1 : tameL c1.al c1.imm a = true := by rw [hc1']; exact hta
  have htr1 : tameL c1.al c1.imm r0 = true := by rw [hc1']; exact htr
  obtain ⟨body, hbd⟩ : ∃ body, body = (Stmt.codeHL c1 at_ [] (.assign l (.binary .isBelow (.loc i) (.const v)) :: .cond (.loc l) a [.exit (d + 1)] :: r0)).drop
    ((testCmp c1.al c1.imm .isBelow (.loc i) (.const v)).length + 3) := ⟨_, rfl⟩
  have hbody : ∀ q q' y, body = Stmt.codeHL c1 q y a ++ Stmt.codeHL c1 q' y r0 := fun q q' y => hbd.trans (hw_body hfl1 hta1 htr1 _ _ q q' y)
  unfold loopKnown at hPr
  rw [hh, ← hc1] at hPr
  dsimp only at hPr
  rw [show c.imm = c1.imm by rw [hc1'], ← hbd] at hPr
  have hP1 : Placed prog p [.mvi scr1 ((v + BitVec.ofNat 32 (2 ^ t - 1) - k0) >>> t)] := hPr.left
  have hP2 : Placed prog (p + 1) ([.nop, .setLoop scr1, .nop] ++ ((body ++ [.loopEnd (p + 1 + 3)]) ++ [.jmp (exits.getD d 0), .nop, .nop])) := hPr.right
  -- the count
  obtain ⟨hq1, hq2⟩ := A1.quiet
  obtain ⟨C, hC⟩ : ∃ C, C = (v + BitVec.ofNat 32 (2 ^ t - 1) - k0) >>> t := ⟨_, rfl⟩
  rw [← hC] at hP1
  have key : (runOps [.mvi scr1 C] s1).Quiet ∧ (runOps [.mvi scr1 C] s1).g scr1 = C := by
    simp [St.Quiet, runOps, step, Backend.exec, age, hq1, hq2, St.write, upd]
  have sb : SameBut (fun r => r = scr0 ∨ r = scr1) (fun _ => False) s1 (runOps [.mvi scr1 C] s1) := .of A1.quiet (by opw) key.1
  obtain ⟨A2, K2⟩ := A1.scr (ovf := ovf) (n := n) hal sb
  have run2 := hrun.trans (StepsIn.seg0 (ks := ks) hP1 (by simp [Op.straight]) hpc1 A1.jump A1.trap rfl)
  have he : setL e i k0 i = k0 := by simp [setL]
  have h65 : v.toNat + (2 ^ t - 1) ≤ 65536 := Nat.le_of_ble_eq_true hNb
  have hW : (((Operand.const v).up t).val (setL e i k0)).toNat = ((Operand.const v).val (setL e i k0)).toNat + (2 ^ t - 1) := by
    show (v + BitVec.ofNat 32 (2 ^ t - 1)).toNat = v.toNat + (2 ^ t - 1)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 ^ t - 1) (by omega), Nat.mod_eq_of_lt (by omega)]
  have hCl : C = left_ (((Operand.const v).up t).val (setL e i k0)) (setL e i k0 i) t := by rw [he, hC]; rfl
  have hle : (left_ (((Operand.const v).up t).val (setL e i k0)) (setL e i k0 i) t).toNat ≤ 65536 := by
    rw [he, left_, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    refine Nat.le_trans (Nat.div_le_self _ _) ?_
    have h3 : (((Operand.const v).up t).val (setL e i k0)).toNat = v.toNat + (2 ^ t - 1) := hW
    rw [BitVec.toNat_sub, h3]; omega
  have hokb' := hokb
  simp only [Stmt.okHL, Stmt.okH, Bool.and_eq_true] at hokb'
  refine EndH.pre (c1 := false) hpn run2 (K1.trans (cl := false) (K2.pc _) fun h => ⟨h, h⟩)
    (hw_enter (rest := []) hpn hil hta1 htr1 hup ht (fun j hj => by cases hj) LP hokb'.2.1.1.2 hokb'.2.2 rfl hex hcr.tail hbody hP2 _ m _ rfl hW
      (key.2.trans hCl) hle (by rw [he]; exact hkv) (AtH.homes LP.same (A2.pc _)) hx) (fun h => ⟨rfl, by simpa [Stmt.callsL, Stmt.calls] using h⟩)

/-! ## Calls -/

/-- **A call of a program function**, by its `FnRun` alone. -/
theorem hs_call {f : Nat} (ih : HSim P prog ks ar chk need ovf Gd lim c arr n sp top f)
    (hF : FrameAt Gd lim c arr n sp top) (hHid : ovf.Hid Gd lim sp.toNat)
    (hHs : ∀ m h, ovf.hid m h → ∀ i, i < n → h - h % 2 ≠ slotH sp i - slotH sp i % 2) (hal : c.al.Good)
    (hsmall : prog.size < 2 ^ 32) (hAr : ∀ g ∈ P, ∀ p, ar g.name = some p → g.params = p)
    (hFn : ∀ g ∈ P, ar g.name ≠ none → FnFam P prog ks chk need ovf Gd lim (c.fnAt g.name) arr g f)
    (l : Nat) (name : String) (args : List Operand) (rest : List Stmt) :
    HS P prog ks ar chk need ovf Gd lim c arr n sp top (f + 1) (.call l (.fn name) args :: rest) := by
  have hnf : fusedHd c.al (.call l (.fn name) args :: rest) = false := rfl
  intro e m r e' m' at_ exits ex out s hx hna hok hck hex hout hP hpc hcr hA
  have hok' := hok; have hck' := hck; have hP' := hP
  simp only [Stmt.okHL, Stmt.okH, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨⟨⟨hln, har⟩, hargs⟩, hrest⟩ := hok'
  rw [okL_cons hnf, Bool.and_eq_true] at hck'
  have hbl := Stmt.liveL_below c.al.dead rest ex out hrest hex hout
  dsimp only [execG] at hx
  cases hfind : P.find? (·.name == name) with
  | none => rw [hfind] at hx; simp at hx
  | some g =>
  rw [hfind] at hx
  have hgP : g ∈ P := List.mem_of_find?_eq_some hfind
  have hgn : g.name = name := by simpa using List.find?_some hfind
  cases hp : ar name with
  | none => rw [hp] at har; simp at har
  | some p =>
  rw [hp] at har
  simp only [Bool.and_eq_true, decide_eq_true_eq] at har
  have hpg : g.params = p := hAr g hgP p (by rw [hgn]; exact hp)
  have hpar : g.params ≤ args.length := by rw [hpg]; exact har.1
  have hkp : args.length - 6 ≤ g.params - 6 := by rw [hpg]; rcases har.2 with h | h <;> omega
  let e0 : Nat → Word := fun i => if h : i < args.length then args[i].val e else 0#32
  let top' := calleeTop top g.locals (args.length - 6)
  cases h1 : called (Stmt.takesAddrL g.body) Gd (execG (plus Gd (g.arrAt top')) P f top' g.body e0) m with
  | none => simp only [e0, top'] at h1 hx; rw [h1] at hx; simp at hx
  | some res =>
  obtain ⟨r1, e1, m1⟩ := res
  simp only [e0, top'] at h1 hx; rw [h1] at hx
  have hr1 : r1 = .abort ∨ ∃ v, r1 = .ret v := by
    cases r1 with
    | done => simp at hx
    | exit d => simp at hx
    | abort => exact .inl rfl
    | ret v => exact .inr ⟨v, rfl⟩
  have hna1 : r1 = .abort → ovf.full := by
    intro h; subst h; simp only [Option.some.injEq, Prod.mk.injEq] at hx; exact hna hx.1.symm
  have hc : Stmt.codeH c at_ exits (.call l (.fn name) args) = fnCallCode c.al at_ (c.fnAt name) l args := by rw [Stmt.codeH]
  rw [codeHL_cons hnf, hc] at hP'
  have hPc := hP'.left
  have hAh := hA.holds
  rw [Stmt.liveL] at hAh
  have hfs : Fits s.sp n := by rw [hA.sp]; exact hF.fits
  have hsp2 := hF.room.2
  -- the room for the callee
  have hcall : Room lim sp (calleeNeed chk need (some g.name) (2 * (args.length - 6))) :=
    hcr.head _ _ (by rw [hgn]; simp [Stmt.callsOf])
  have hcall1 := hcall.1
  have hcallA := le_calleeNeed chk need (some g.name) (2 * (args.length - 6))
  obtain ⟨x, hrx, X⟩ := call_pre hal ks prog name l (c.fnAt name) args at_ hPc s hpc hA.quiet hA.jump hA.trap hfs
    (by rw [hA.sp]; omega) (by rw [hA.sp]; exact hF.even) (usesL_below hargs) hck'.1 hAh (W := ovf.In Gd) fun h h1 h2 q w => by
      have p := ih.1 q; have p1 := p.low; have p2 := p.hi; 
      rw [hA.sp] at h1 h2
      rcases w with w | ⟨-, w⟩ <;> omega
  have hxsp : x.sp.toNat = sp.toNat + 2 * (args.length - 6) := by
    rw [X.sp, hA.sp, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 * (args.length - 6)) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have houtX : ∀ h, (ovf.at sp.toNat).Out h → h < s.sp.toNat ∨ s.sp.toNat + 2 * (args.length - 6) ≤ h := fun h hh => by
    rw [hA.sp]
    exact hh.imp id fun q => by have := (ih.1 q.1).hi; have : ovf.hi ≤ h := q.2; omega
  have hneed : chk g.name = false → Room lim x.sp (need g.name) := fun hck => by
    have h := hcall.1; simp [calleeNeed, hck] at h
    exact ⟨by rw [hxsp]; omega, hsp2⟩
  have hPcall : Placed prog (at_ + (passCode c.al args).length) (callOps .soft (at_ + (passCode c.al args).length) (c.fnAt name)) :=
    hPc.right.left
  have hc4 : at_ + (passCode c.al args).length + 4 < 2 ^ 32 := by
    have := Placed.lt_size hPcall (i := 3) (by simp [callOps]); omega
  have hrun := hFn g hgP (by rw [hgn, hp]; simp)
  rw [hgn] at hrun
  have hlow := hF.low
  have hev := hF.even
  have hxAg : ∀ h, Gd h = true → x.mem h = m h := fun h hg =>
    (X.mem h (by have := hF.out h hg; rw [hA.sp]; omega)).trans (hA.agree h hg)
  obtain ⟨m0, e1', m1', h1', hAg0, hm1⟩ := called_on (A := g.arrAt top') h1 (fun ha h => by rw [Fn.arrAt_plain ha])
    (fun h hh => by have := (Fn.arrAt_iff.mp hh).2.1; omega) hxAg
  have key := (hrun.2 top').called (at_ + (passCode c.al args).length) hPcall hc4 x X.pc X.quiet X.jump X.trap
    top' e0 m0 r1 e1' m1' ⟨by rw [hxsp]; omega, hsp2⟩ hneed hAg0
    (by rw [hxsp]; omega) (by rw [hxsp]; omega) (by rw [hxsp]; have : 2 * (g.params - 6) ≤ 2 * (args.length - 6) := by omega
                                                    omega)
    ⟨fun h hg => by have := hF.out h hg; show h < x.sp.toNat ∨ _; rw [hxsp]; omega, fun i hi => by
      have hia : i < args.length := by omega
      simp only [e0, entryArg, dif_pos hia]
      split
      · rename_i hi6
        have hne : wr i ≠ linkReg := by
          intro h; have := congrArg Fin.val h; simp [wr, linkReg] at this; omega
        rw [show upd x.g linkReg (BitVec.ofNat 32 (at_ + (passCode c.al args).length + 4)) (wr i) = x.g (wr i) by simp [upd, hne]]
        exact (X.regs i hia hi6).symm
      · rename_i hi6
        have := X.stack (i - 6) (by omega)
        show _ = readWord x.mem (x.sp.toNat - 2 * (i - 6 + 1))
        rw [hxsp, ← hA.sp, this]
        congr 2; omega, rfl, fun ha => by
      show calleeTop top g.locals _ = 2 * (x.sp.toNat + g.frame.size)
      have hsz : g.frame.size = 2 * (g.locals + 3) := rfl
      rw [hxsp, hF.top ha, calleeTop]
      omega⟩ h1' hr1 hna1 (hHid.up (by rw [hxsp]; omega))
  have hbs : ovf.full → ovf.base ≤ x.sp.toNat := fun q => by have := (ih.1 q).low; rw [hxsp]; omega
  rcases key with hO | ⟨y, hry, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩
  · refine .inl ?_
    obtain ⟨t, t1, t2, t3, t4, t5⟩ := hO
    exact ⟨t, hrx.trans (t1.mono fun h q f w => q f (w.low (o := ovf) (hbs f))), t2, t3, t4, fun q => ⟨(t5 q).1, ⟨Nat.le_trans (hbs q) (t5 q).2.1.1, (t5 q).2.1.2⟩,
      Keep8.trans ⟨X.rs, fun j w => X.g8 j (ovf.free8 j w), fun h hh _ => X.mem h (houtX h (hh.2.low (o := ovf) (ih.1 q).low))⟩ ((t5 q).2.2.low (hbs q))⟩⟩
  cases r1 with
  | done => simp at hx
  | exit d => simp at hx
  | abort => exact b5.elim
  | ret v =>
  simp only at hx
  have hG : ∀ i, (Stmt.liveL c.al.dead ex out rest).has i = true ∨ i = l → c.al.home i = .frame → ∀ h,
      h - h % 2 = slotH s.sp i - slotH s.sp i % 2 → Gd h = false := fun i hi hr h he => by
    cases hg : Gd h with
    | false => rfl
    | true =>
      rw [hA.sp] at he
      exact absurd he (hF.apart h hg i (hi.elim (hbl i) fun h => h ▸ hln) hr)
  obtain ⟨t, hrt, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11⟩ := call_post hal ks prog name l (c.fnAt name) args at_ hPc s y hfs (by rw [hA.sp]; omega) hln hbl
    hck'.1 hAh v b2 b9 b10 b11 (b4.trans X.sp) b5
    (R := (ovf.at sp.toNat).Kept) (fun i hi _ h he => ⟨fun m q => hHs m h q i (hbl i hi) (by rw [← hA.sp]; exact he), .inl (by
      show h < sp.toNat
      have := hF.fits.le; have := hbl i hi; rw [hA.sp] at he; simp only [slotH] at he; omega)⟩)
    (fun h hh hg => (b6 h (hh.low (o := ovf) (by rw [hxsp]; omega)) hg).trans (X.mem h (houtX h hh.2)))
    (fun j hj => (b7 j hj).trans (X.g8 j hj)) hG (W := ovf.In Gd) fun hr h he q w =>
      absurd (by rw [← hA.sp]; exact he) ((ih.1 q).slot h w l hln hr)
  refine hs_seq ih (Head.of hnf hok hck hP hcr) ((hrx.trans (hry.mono fun h q f w => q f (w.low (o := ovf) (hbs f)))).trans hrt) (by rw [t1, hc]) ⟨t7.trans hA.sp, t3, t4, t5, t2, fun h hg => (t10 h hg).trans ((b12 h (by simp only [plus, hg, Bool.true_or])).trans (hm1 h hg))⟩
    ⟨t6.trans (b3.trans X.rs), fun q hq => (t8 q hq).trans ((b8 q hq).trans (congrFun X.a q)), fun j hj hl => ?_, fun h hh hg hns => ?_⟩
    hx hna hex hout
  · rcases hj with hj | ⟨-, h⟩
    · exact t9 j hj (hl l)
    · simp [Stmt.calls] at h
  · exact t11 h hh hg fun hr => by rw [hA.sp]; exact hns l hln hr

/-- **A call of a C routine**, as `ms_foreign`. -/
theorem hs_foreign {f : Nat} (ih : HSim P prog ks ar chk need ovf Gd lim c arr n sp top f)
    (hF : FrameAt Gd lim c arr n sp top) (hHid : ovf.Hid Gd lim sp.toNat)
    (hHs : ∀ m h, ovf.hid m h → ∀ i, i < n → h - h % 2 ≠ slotH sp i - slotH sp i % 2) (hal : c.al.Good) (l : Nat) (g : Mir.Foreign) (args : List Operand) (rest : List Stmt) :
    HS P prog ks ar chk need ovf Gd lim c arr n sp top (f + 1) (.call l (.foreign g) args :: rest) := by
  have hnf : fusedHd c.al (.call l (.foreign g) args :: rest) = false := rfl
  intro e m r e' m' at_ exits ex out s hx hna hok hck hex hout hP hpc hcr hA
  have hok' := hok; have hck' := hck; have hP' := hP
  simp only [Stmt.okHL, Stmt.okH, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨⟨⟨⟨⟨hln, hargs⟩, hlen⟩, h6⟩, h10⟩, hrest⟩ := hok'
  rw [okL_cons hnf, Bool.and_eq_true] at hck'
  have hbl := Stmt.liveL_below c.al.dead rest ex out hrest hex hout
  rw [execG_foreign] at hx
  generalize hsem : g.sem (args.map (·.val e)) m = vw at hx
  obtain ⟨v, ws⟩ := vw
  split at hx
  case isFalse => simp at hx
  rename_i hcond
  obtain ⟨hws, hpre, hrd⟩ := hcond
  obtain ⟨⟨hSR, hFo⟩, hGm⟩ := hcr.headF g (by simp [Stmt.foreignsOf])
  have hpre' : g.pre (args.map (·.val e)) s.mem := hSR.reads.pre _ m s.mem (fun h hh => (hA.agree h (hrd h hh)).symm) hpre
  have hsem' : g.sem (args.map (·.val e)) s.mem = (v, ws) := by
    rw [← hsem]; exact hSR.reads.sem _ s.mem m hpre' (fun h hh => hA.agree h (hrd h hh))
  obtain ⟨eff, hk', hEff⟩ := hFo (args.map (·.val e)) (by simp [hlen]) s hpre'
    ⟨fun h hh => hGm h (hrd h hh), fun w hw => hGm _ (List.all_eq_true.mp hws w (by rw [hsem'] at hw; exact hw))⟩
  have hc : Stmt.codeH c at_ exits (.call l (.foreign g) args) = foreignCode c.al g l args := by rw [Stmt.codeH]
  rw [codeHL_cons hnf, hc] at hP'
  have hAh := hA.holds
  rw [Stmt.liveL] at hAh
  have hAW : ∀ h, Gd h = false → Mir.applyWrites s.mem ws h = s.mem h := fun h hg =>
    applyWrites_other _ _ _ (fun w hw heq => by
      have := List.all_eq_true.mp hws w hw
      rw [heq, hg] at this; exact Bool.noConfusion this)
  obtain ⟨t, hrt, t1, t2, t3, t4, t5, t6, t7, t8, t9, μ, hμ, t10⟩ := foreign_ok hal prog g l args at_ hP'.left eff hk' s hpc hA.quiet
    hA.jump hA.trap (by rw [hA.sp]; exact hF.fits) hln hbl h6 h10 hck'.1 hAh hEff hsem' (W := ovf.In Gd) (hWs := Pan.In.same fun _ h _ hg => hAW h hg)
    (hOut := fun u hm hu x hx => by
      obtain ⟨w, hw, rfl⟩ := hSR.out _ (by simp [hlen]) s.mem hpre' u hm hu x hx
      rw [hsem'] at hw; exact fun _ _ => List.all_eq_true.mp hws w hw)
    (hWl := fun hr h he q w => absurd (by rw [← hA.sp]; exact he) ((ih.1 q).slot h w l hln hr)) (hslot := fun i hi hr => by
      have g0 : ∀ h, h - h % 2 = slotH s.sp i - slotH s.sp i % 2 → Gd h = false := fun h he => by
        cases hg : Gd h with
        | false => rfl
        | true => rw [hA.sp] at he; exact absurd he (hF.apart h hg i (hbl i hi) hr)
      simp only [readWord]
      rw [hAW _ (g0 _ (by omega)), hAW _ (g0 _ (by omega))])
    (hHs := fun i hi _ h he q => hHs _ h q i (hbl i hi) (by rw [← hA.sp]; exact he))
  refine hs_seq ih (Head.of hnf hok hck hP hcr) hrt (by rw [t1, hc]) ⟨t7.trans hA.sp, t3, t4, t5, t2, fun h hg => ?_⟩
    ⟨t6, t8, fun j hj hl => ?_, fun h hh hg hns => ?_⟩ hx hna hex hout
  · have hn : ¬ ovf.hid g.sym h := fun q => by have := (hHid _ h q).2; rw [hg] at this; cases this
    have hw := (hμ h hn).trans (applyWrites_congr s.mem m ws h (hA.agree h hg))
    rw [t10]
    split
    · rw [writeWord_other _ _ _ _ (by rw [hA.sp]; exact hF.apart h hg l hln (by simp_all))]
      exact hw
    · exact hw
  · rcases hj with hj | ⟨-, h⟩
    · exact t9 j hj (hl l)
    · simp [Stmt.calls] at h
  · have hw := (hμ h (hh.1 _)).trans (hAW h hg)
    rw [t10]
    split
    · rw [writeWord_other _ _ _ _ (by rw [hA.sp]; exact hns l hln (by simp_all))]
      exact hw
    · exact hw

/-- **Every statement list the check takes runs on the machine as `execG` says**, with every live local in
its home at every place, if the called functions meet `FnRun` below the fuel. -/
theorem homes_ok (hpn : ovf.full → PanAt ovf lim c n sp) (hF : FrameAt Gd lim c arr n sp top) (hHid : ovf.Hid Gd lim sp.toNat)
    (hHs : ∀ m h, ovf.hid m h → ∀ i, i < n → h - h % 2 ≠ slotH sp i - slotH sp i % 2) (hal : c.al.Good)
    (hdf : ∀ l, c.al.fused.has l = true → c.al.dead.has l = false)
    (hsmall : prog.size < 2 ^ 32) (hAr : ∀ g ∈ P, ∀ p, ar g.name = some p → g.params = p) :
    ∀ f, (∀ f', f' < f → ∀ g ∈ P, ar g.name ≠ none →
      FnFam P prog ks chk need ovf Gd lim (c.fnAt g.name) arr g f') →
    HSim P prog ks ar chk need ovf Gd lim c arr n sp top f := by
  suffices h : ∀ f (c : HCtx), (ovf.full → PanAt ovf lim c n sp) → FrameAt Gd lim c arr n sp top → c.al.Good →
      (∀ l, c.al.fused.has l = true → c.al.dead.has l = false) → (∀ f', f' < f → ∀ g ∈ P, ar g.name ≠ none →
      FnFam P prog ks chk need ovf Gd lim (c.fnAt g.name) arr g f') →
      (∀ f', f' ≤ f → HSim P prog ks ar chk need ovf Gd lim c arr n sp top f') ∧
        BSim P prog ks ar chk need ovf Gd lim c arr n sp top f ∧ ∀ f', f' ≤ f → LSim P prog ks ar chk need ovf Gd lim c arr n sp top f' from
    fun f hFn => (h f c hpn hF hal hdf hFn).1 f (Nat.le_refl f)
  intro f
  induction f with
  | zero =>
    refine fun c hpn _ _ _ _ => ⟨fun f' h => ?_, fun b rest T _ e m r e' m' at_ exits ex out s A L hx => by simp [execG] at hx,
      fun f' h b rest e m r e' m' at_ exits ex out s A L hx => by obtain rfl : f' = 0 := (by omega); simp [execG] at hx⟩
    obtain rfl : f' = 0 := by omega
    refine ⟨hpn, ?_⟩
    intro ss e m r e' m' at_ exits ex out s hx; simp [execG] at hx
  | succ f IH =>
    intro c hpn hF hal hdf hFn
    obtain ⟨ih', bih, lih'⟩ := IH c hpn hF hal hdf fun f' h => hFn f' (by omega)
    -- the same for the body of a loop in hardware, compiled without its counter
    have ihc : ∀ i, c.al.fused.has i = false → ∀ f', f' ≤ f → HSim P prog ks ar chk need ovf Gd lim { c with al := c.al.cut i } arr n sp top f' := fun i hi =>
      have hh : ∀ j, ∀ h, (c.al.cut i).home j = h → h ≠ .dead → c.al.home j = h := fun j h e hd =>
        (c.al.cut_homes i j).elim (fun q => q ▸ e) fun q => absurd (e.symm.trans q) hd
      (IH { c with al := c.al.cut i }
        (fun q => ⟨(hpn q).exit, fun j hj l e => (hpn q).free j hj l (hh l _ e (by simp)), (hpn q).low, (hpn q).hi, (hpn q).top, fun x hx j hj e => (hpn q).slot x hx j hj (hh j _ e (by simp))⟩)
        ⟨hF.fits, hF.room, hF.low, hF.even, fun h hg j hj e => hF.apart h hg j hj (hh j _ e (by simp)), hF.out, hF.top, fun l x e => hF.half l x (hh l _ e (by simp))⟩
        (hal.cut i) (fun l hl => by
          show (c.al.cut i).dead.has l = false
          rw [Alloc.cut_dead, hdf l hl, Bool.false_or, decide_eq_false_iff_not]
          intro e; subst e; rw [show c.al.fused.has i = true from hl] at hi; cases hi) fun f' h => hFn f' (by omega)).1
    have hL : ∀ f', f' ≤ f + 1 → LSim P prog ks ar chk need ovf Gd lim c arr n sp top f' := fun f' h => by
      rcases Nat.lt_or_ge f' (f + 1) with h | h
      · exact lih' f' (by omega)
      · obtain rfl : f' = f + 1 := by omega
        exact ls_loop (ih' f (Nat.le_refl f)) bih (lih' f (Nat.le_refl f))
    refine ⟨fun f' hf' => ?_, hs_bottom ih' bih (lih' f (Nat.le_refl f)) hal hdf, hL⟩
    rcases Nat.lt_or_ge f' (f + 1) with h | h
    · exact ih' f' (by omega)
    obtain rfl : f' = f + 1 := by omega
    have ih := ih' f (Nat.le_refl f)
    refine ⟨hpn, ?_⟩
    intro ss
    cases ss with
    | nil => exact hs_nil
    | cons st rest =>
      cases hnf : fusedHd c.al (st :: rest) with
      | true =>
        rcases fusedHd_true hnf with ⟨l, rv, o, a, b, r0, rfl, rfl, hfl⟩ | ⟨x, t, r0, rfl, hp⟩ | ⟨q, w, b, i, v, r0, rfl, rfl, hfl⟩
        rotate_left 2
        · exact hs_idx ih' hF hal hdf hfl
        rotate_left
        · exact hs_post ih' hF hal hp
        intro e m r e' m' at_ exits ex out s hx hna hok hck hex hout hP hpc hcr hA
        match f, ih', hx with
        | 0, _, hx =>
          exfalso; rw [execG] at hx
          split at hx
          · simp [execG] at hx
          · cases hx
        | f + 1, ih', hx =>
          cases hnm : pairMove c.al c.imm rv a b with
          | some ops => exact hs_pairMove (ih' f (by omega)) hF hal hdf hfl hnm hx hna hok hck hex hout hP hcr hpc hA
          | none =>
          exact hs_pair (ih' f (by omega)) hal hdf hfl hnm (fun tk g1 g2 g3 g4 g5 g6 tgt hPt => go_at g3 hpc hA.jump hA.trap g4 g5 g6 g1 tgt hPt (pairTest_no _ _ _ _ _))
            hx hna hok hck hex hout hP hcr hA
      | false =>
      cases st with
      | assign l rv =>
        cases hkn : roundsHd c.al c.imm (.assign l rv :: rest) with
        | none => exact hs_assign ih hF hal l rv rest hnf hkn
        | some k =>
          obtain ⟨_, _, b, he, hk⟩ := roundsHd_some hkn
          cases he
          exact hs_known ih' ihc hF hal hdf hk
      | store w p v => exact hs_store ih hF hal w p v rest hnf
      | call l g args =>
        cases g with
        | fn name => exact hs_call ih hF hHid hHs hal hsmall hAr (hFn f (by omega)) l name args rest
        | foreign g => exact hs_foreign ih hF hHid hHs hal l g args rest
      | cond o a b => exact hs_cond ih hF hal o a b rest
      | block b => exact hs_block ih b rest
      | loop b => exact hs_loop ih' ihc hL hal hdf b rest
      | exit d => exact hs_exit d rest
      | ret o => exact hs_ret o rest
      | abort => exact hs_abort ih.1 rest

end

end Vspa.Backend.Mir
