/-
A check that finds where a routine stores (docs/PROOFS.md, "Inside a kernel").

The routine is a text without calls, with hardware loops that are not nested. The check follows some registers through the text. At every bundle each of them is
`its value at the entry + a + b * m + s * d`: `m` is the count register at the entry and `d` the number of finished rounds of the loop the bundle is in. `closed` says that a list
of such descriptions (`Node`) covers every way through the text, and `run_node` that then each state of a run has its node. `storesOf` lists the addresses of the stores.
-/
import VspaModel.Proofs.Addr

namespace Vspa.Machine.Walk

/-- `base + a + b * m + s * d`. -/
structure Lin where
  base : Option Reg
  a : Int
  b : Int
  s : Int
  deriving DecidableEq, Repr

/-- A loop count: a number, or `m`. -/
inductive Cnt
  | num (n : Nat)
  | m
  deriving DecidableEq, Repr

structure Node where
  pc : Nat
  /-- Start, last bundle and count of the loop that the bundle is in. -/
  loop : Option (Nat × Nat × Cnt)
  /-- A round of the loop is done already. -/
  late : Bool
  cnt : Option Cnt
  /-- Bundles until the return takes effect. -/
  jump : Option Nat
  regs : List (Reg × Lin)
  /-- A loop with a number as its count that is followed bundle by bundle: start, last bundle, rounds left. It may lie in `loop`. -/
  inner : Option (Nat × Nat × Nat)
  deriving DecidableEq, Repr

/-- What the check is told: the count register, the registers to follow, by how much each grows in a round of the loop that starts at a bundle, and the registers
that scalar loads write. -/
structure Plan where
  count : Option Reg
  regs : List Reg
  grow : List (Nat × Reg × Int)
  /-- The registers that scalar loads write. What is in them is not known, at any place of the text. -/
  late : List Reg := []
  /-- Follow every loop with a number as its count bundle by bundle, and not only those inside another. -/
  unfold : Bool := false

def Lin.val (E : St) (m d : Nat) (l : Lin) : Word :=
  (match l.base with | some r => E.reg r | none => 0#32) + BitVec.ofInt 32 (l.a + l.b * m + l.s * d)

def Cnt.val (m : Nat) : Cnt → Nat
  | .num n => n
  | .m => m

def okReg (r : Reg) : Bool := if r.isA then r.n < 20 else r.n < 12

abbrev Regs := List (Reg × Lin)

def getR (t : Regs) (r : Reg) : Option Lin := t.lookup r
/-- `r` gets the value `l`, or an unknown one. -/
def putR (t : Regs) (r : Reg) (l : Option Lin) : Regs :=
  let u := t.filter fun x => x.1 != r
  match l with
  | some l => (r, l) :: u
  | none => u

def linSrc (t : Regs) : Src → Option Lin
  | .reg r => getR t r
  | .imm v => some ⟨none, v, 0, 0⟩

/-- A sum, if at most one side has a base. -/
def linAdd (x y : Lin) : Option Lin :=
  match x.base, y.base with
  | b, none => some ⟨b, x.a + y.a, x.b + y.b, x.s + y.s⟩
  | none, b => some ⟨b, x.a + y.a, x.b + y.b, x.s + y.s⟩
  | _, _ => none

def linSub (x y : Lin) : Option Lin :=
  match y.base with
  | none => some ⟨x.base, x.a - y.a, x.b - y.b, x.s - y.s⟩
  | some _ => none

def linPost (t : Regs) (x : Option Lin) : PostMod → Option Lin
  | .lines n => x.map fun l => { l with a := l.a + n * 64 }
  | .units n => x.map fun l => { l with a := l.a + n }
  | .reg r neg => do
    let l ← x
    let y ← getR t r
    if neg then linSub l y else linAdd l y

/-- The registers after the memory phase of one op; `c` is what they were before the bundle. No `st.w.br`. -/
def walkMem (c t : Regs) : Instr → Option Regs
  | .stV r pm | .ldV r pm | .ldScalar _ r pm | .stW r pm false => if okReg r then some (putR t r (linPost c (getR c r) pm)) else none
  | .stW _ _ true => none
  | _ => some t

def walkScalar (c : Regs) (t : Regs × Option Cnt) (mr : Option Reg) : Instr → Option (Regs × Option Cnt)
  | .mv d x => if okReg d then some (putR t.1 d (linSrc c x), t.2) else none
  | .add d x y sub => if okReg d then some (putR t.1 d (do
      let a ← linSrc c x
      let b ← linSrc c y
      if sub then linSub a b else linAdd a b), t.2) else none
  | .logic _ d _ _ => if okReg d then some (putR t.1 d none, t.2) else none
  | .setLoop x => match linSrc c x with
    | some ⟨none, .ofNat n, 0, 0⟩ => if n = 0 ∨ 2 ^ 32 ≤ n then none else some (t.1, some (.num n))
    | some ⟨some r, 0, 0, 0⟩ => if some r = mr then some (t.1, some .m) else none
    | _ => none
  | _ => some t

def isFnop (ins : List Instr) : Bool := ins.any (fun | .fnop => true | _ => false)
def isBegin (ins : List Instr) : Bool := ins.any (fun | .loopBegin => true | _ => false)
def isRts (ins : List Instr) : Bool := ins.any (fun | .rts => true | _ => false)

def walkPath (mr : Option Reg) (ins : List Instr) (n : Node) : Option (Regs × Option Cnt) :=
  if isFnop ins then some (n.regs, n.cnt) else do
    let t ← ins.foldlM (walkMem n.regs) n.regs
    ins.foldlM (fun t i => walkScalar n.regs t mr i) (t, n.cnt)

/-- A round ends: `d` becomes `d + 1`. -/
def Lin.back (l : Lin) : Lin := { l with a := l.a - l.s }
/-- The last round ends: `d` was the count less one. -/
def Lin.leave (N : Cnt) (l : Lin) : Lin :=
  match N with
  | .num n => ⟨l.base, l.a + l.s * (n - 1), l.b, 0⟩
  | .m => ⟨l.base, l.a - l.s, l.b + l.s, 0⟩

/-- In a fixed order, so that equal descriptions are equal lists. -/
def norm (q : Plan) (t : Regs) : Regs := q.regs.filterMap fun r => (getR t r).map (r, ·)

abbrev Loop := Option (Nat × Nat × Cnt)

/-- By how much `r` grows in a round of the loop at `pc`. -/
def growOf (q : Plan) (pc : Nat) (r : Reg) : Int := ((q.grow.find? fun g => g.1 == pc && g.2.1 == r).map fun g => g.2.2).getD 0

abbrev Inner := Option (Nat × Nat × Nat)

/-- The loops after the begin of a loop, and what is known of the registers in it. -/
def enter (p : MProg) (q : Plan) (n : Node) (ins : List Instr) (t : Regs) (cnt : Option Cnt) : Option (Loop × Inner × Regs) :=
  if isBegin ins then
    match n.inner with
    | some x => if x.1 = n.pc then some (n.loop, n.inner, t) else none
    | none => match n.loop with
      | none => match cnt, p.loopEnd.lookup n.pc with
        | some N, some e => (match q.unfold, N with
          | true, .num k => some (none, some (n.pc, e, k), t)
          | _, _ => some (some (n.pc, e, N), none, t.map fun x => (x.1, { x.2 with s := growOf q n.pc x.1 })))
        | _, _ => none
      | some l => if l.1 = n.pc then some (some l, none, t) else
        match cnt, p.loopEnd.lookup n.pc with
        | some (.num k), some e => some (some l, some (n.pc, e, k), t)
        | _, _ => none
  else some (n.loop, n.inner, t)

/-- The two loops do not end at one bundle. -/
def apart : Loop → Inner → Bool
  | some l, some i => l.2.1 != i.2.1
  | _, _ => true

def jumpOf (ins : List Instr) (j : Option Nat) : Option Nat :=
  if (!isFnop ins) && isRts ins then some 1 else match j with
    | some (k + 1) => some k
    | _ => none

/-- The nodes after the data path. -/
def after (q : Plan) (pc : Nat) (late : Bool) (cnt : Option Cnt) (jump : Option Nat) (loop : Loop) (inner : Inner) (t : Regs) : List Node :=
  match inner with
  | some (s, e, k) =>
    if e = pc then (if k > 1 then [⟨s, loop, late, cnt, jump, norm q t, some (s, e, k - 1)⟩] else [⟨pc + 1, loop, late, cnt, jump, norm q t, none⟩])
    else [⟨pc + 1, loop, late, cnt, jump, norm q t, inner⟩]
  | none => match loop with
    | some (s, e, N) =>
      if e = pc then [⟨s, loop, true, cnt, jump, norm q (t.map fun x => (x.1, x.2.back)), none⟩, ⟨pc + 1, none, false, cnt, jump, norm q (t.map fun x => (x.1, x.2.leave N)), none⟩]
      else [⟨pc + 1, loop, late, cnt, jump, norm q t, none⟩]
    | none => [⟨pc + 1, none, late, cnt, jump, norm q t, none⟩]

/-- Without the registers that scalar loads write. -/
def drop (q : Plan) (t : Regs) : Regs := if q.late.isEmpty then t else t.filter fun x => !q.late.contains x.1

/-- The nodes after a bundle; none if the return takes effect. -/
def next (p : MProg) (q : Plan) (n : Node) : Option (List Node) :=
  if n.jump = some 0 then some [] else
  match p.code[n.pc]? with
  | none => none
  | some ins => match walkPath q.count ins n with
    | none => none
    | some (t, cnt) => match enter p q n ins (drop q t) cnt with
      | none => none
      | some (loop, inner, t) => if apart loop inner then some (after q n.pc n.late cnt (jumpOf ins n.jump) loop inner t) else none

/-- `ns` covers every way through the text that starts in it, and its bundles have simple scalar ops only. -/
def closed (p : MProg) (q : Plan) (ns : List Node) : Bool :=
  ns.all fun n => (p.code[n.pc]?.getD []).all (simple q.late) && match next p q n with
    | some l => l.all fun x => ns.contains x
    | none => false

/-- The nodes that can be reached. -/
def explore (p : MProg) (q : Plan) : Nat → List Node → List Node → List Node
  | 0, seen, _ => seen
  | _, seen, [] => seen
  | f + 1, seen, n :: todo =>
    if seen.contains n then explore p q f seen todo else explore p q f (n :: seen) ((next p q n).getD [] ++ todo)

/-- The first node of a call: nothing but the entry values. -/
def start (q : Plan) (pc : Nat) : Node := ⟨pc, none, false, none, none, q.regs.map fun r => (r, ⟨some r, 0, 0, 0⟩), none⟩

/-- A store: its address, the count of its loop, whether a round of it is done, and whether it is a word (`st.w`) or a line. -/
abbrev Store := Lin × Option Cnt × Bool × Bool

def storeOf (n : Node) : Instr → Option (Option Store)
  | .stV r _ => some ((getR n.regs r).map fun l => (l, n.loop.map (fun x => x.2.2), n.late, false))
  | .stW r _ false => some ((getR n.regs r).map fun l => (l, n.loop.map (fun x => x.2.2), n.late, true))
  | .stW _ _ true => some none
  | _ => none

/-- The stores. `none`: one whose address is not known. -/
def storesOf (p : MProg) (ns : List Node) : List (Option Store) :=
  (ns.flatMap fun n => ((p.code[n.pc]?).getD []).filterMap (storeOf n)).eraseDups

/-! ## The check is right -/

/-- What the list says of the registers of `c`. -/
def Says (E : St) (m d : Nat) (t : Regs) (c : St) : Prop := ∀ r l, getR t r = some l → c.reg r = l.val E m d

/-- The loop count is as the check says. -/
def CntOk (m : Nat) (n : Option Cnt) (c : St) : Prop := ∀ N, n = some N → c.loopCnt = some (N.val m) ∧ 0 < N.val m

/-- The outer hardware loop is as the check says, with `d` rounds done. -/
def OuterOk (m : Nat) (l : Loop) (d : Nat) (L : List Frame) : Prop :=
  match l with
  | none => d = 0 ∧ L = []
  | some (s, e, N) => d < N.val m ∧ L = [⟨s, e, N.val m - d⟩]

/-- The hardware loops are as the check says. -/
def LoopOk (m : Nat) (l : Loop) (i : Inner) (d : Nat) (L : List Frame) : Prop :=
  match i with
  | none => OuterOk m l d L
  | some (s, e, k) => 0 < k ∧ ∃ O, L = ⟨s, e, k⟩ :: O ∧ OuterOk m l d O

theorem LoopOk.outer {m : Nat} {l : Loop} {i : Inner} {d : Nat} {L : List Frame} (h : LoopOk m l i d L) : ∃ O, OuterOk m l d O := by
  cases i with
  | none => exact ⟨L, h⟩
  | some x => obtain ⟨_, O, _, h⟩ := h; exact ⟨O, h⟩

/-- The state `c` is as the node says: `d` rounds of its loop are done. -/
structure Holds (E : St) (m : Nat) (n : Node) (d : Nat) (c : St) : Prop where
  sa : c.a.size = 20
  sg : c.g.size = 12
  halted : c.halted = false
  pc : c.pc = n.pc
  jump : c.jump = n.jump.map (·, none)
  cnt : CntOk m n.cnt c
  loop : LoopOk m n.loop n.inner d c.loops
  late : n.late = true → 0 < d
  regs : Says E m d n.regs c

instance : LawfulBEq Reg where
  eq_of_beq {a b} h := by
    obtain ⟨i, n⟩ := a; obtain ⟨i', n'⟩ := b
    change (i == i' && n == n') = true at h
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
    rw [h.1, h.2]
  rfl {a} := by
    obtain ⟨i, n⟩ := a
    change (i == i && n == n) = true
    rw [beq_self_eq_true, beq_self_eq_true]; rfl

theorem getR_cons (r r' : Reg) (l : Lin) (t : Regs) : getR ((r, l) :: t) r' = if r' = r then some l else getR t r' := by
  unfold getR
  rw [List.lookup_cons]
  by_cases h : r' = r
  · rw [if_pos h, h, beq_self_eq_true]
  · rw [if_neg h, beq_false_of_ne h]

theorem getR_filter (r r' : Reg) : ∀ (t : Regs), getR (t.filter fun x => x.1 != r) r' = if r' = r then none else getR t r'
  | [] => by unfold getR; rw [List.filter_nil, List.lookup_nil]; split <;> rfl
  | (k, l) :: t => by
    rw [List.filter_cons]
    by_cases hk : k = r
    · subst hk
      rw [if_neg (by simp), getR_filter k r' t, getR_cons]
      split <;> rfl
    · rw [if_pos (by simpa using hk), getR_cons, getR_cons, getR_filter r r' t]
      by_cases h : r' = r
      · rw [if_pos h, if_pos h, if_neg (fun e : r' = k => hk (e.symm.trans h))]
      · rw [if_neg h, if_neg h]

theorem getR_late (D : List Reg) (r : Reg) : ∀ (t : Regs), getR (t.filter fun x => !D.contains x.1) r = if D.contains r then none else getR t r
  | [] => by split <;> rfl
  | (r1, l) :: t => by
    rw [List.filter_cons]
    split
    · next h => rw [getR_cons, getR_late D r t, getR_cons]
                by_cases e : r = r1
                · subst e
                  rw [if_pos rfl, if_pos rfl, if_neg (by intro h'; rw [Bool.not_eq_true'] at h; exact absurd (h'.symm.trans h) (by decide))]
                · rw [if_neg e, if_neg e]
    · next h => rw [getR_late D r t, getR_cons]
                by_cases e : r = r1
                · subst e
                  have : D.contains r = true := by cases hd : D.contains r with
                    | true => rfl
                    | false => exact absurd (show (!D.contains r) = true by rw [hd]; rfl) h
                  rw [if_pos this, if_pos this]
                · rw [if_neg e]

theorem setReg_other (c : St) (r r' : Reg) (v : Word) (h : r' ≠ r) : (c.setReg r v).reg r' = c.reg r' := by
  obtain ⟨a, n⟩ := r; obtain ⟨a', n'⟩ := r'
  have hn : a' = a → n' ≠ n := fun e1 e2 => h (by rw [e1, e2])
  unfold St.setReg St.reg
  cases a <;> cases a' <;> simp only [Bool.false_eq_true, if_true, if_false] <;> try rfl
  all_goals
    have := hn rfl
    simp only [getElem!_def, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm this)]

theorem getR_put (t : Regs) (r r' : Reg) (l : Option Lin) : getR (putR t r l) r' = if r' = r then l else getR t r' := by
  unfold putR
  cases l with
  | none => exact getR_filter r r' t
  | some l => rw [getR_cons, getR_filter]; split <;> rfl

theorem getR_map (f : Reg → Lin → Lin) (r : Reg) : ∀ (t : Regs), getR (t.map fun x => (x.1, f x.1 x.2)) r = (getR t r).map (f r)
  | [] => rfl
  | (k, l) :: t => by
    rw [List.map_cons, getR_cons, getR_cons, getR_map f r t]
    by_cases h : r = k
    · rw [if_pos h, if_pos h, h]; rfl
    · rw [if_neg h, if_neg h]

theorem getR_norm (q : Plan) (t : Regs) (r : Reg) (l : Lin) (h : getR (norm q t) r = some l) : getR t r = some l := by
  unfold norm at h
  revert h
  generalize q.regs = rs
  induction rs with
  | nil => intro h; cases h
  | cons k rs ih =>
    intro h
    rw [List.filterMap_cons] at h
    cases hk : getR t k with
    | none => rw [hk] at h; exact ih h
    | some l' =>
      rw [hk] at h
      have h : getR ((k, l') :: rs.filterMap fun r => (getR t r).map (r, ·)) r = some l := h
      rw [getR_cons] at h
      by_cases e : r = k
      · rw [if_pos e] at h; rw [e, hk]; exact h
      · rw [if_neg e] at h; exact ih h

/-! ### Values -/

theorem ofInt_add (a b : Int) : BitVec.ofInt 32 (a + b) = BitVec.ofInt 32 a + BitVec.ofInt 32 b := BitVec.ofInt_add ..

theorem val_shift (E : St) (m d : Nat) (l : Lin) (k : Int) : ({ l with a := l.a + k } : Lin).val E m d = l.val E m d + BitVec.ofInt 32 k := by
  unfold Lin.val
  dsimp only
  rw [show l.a + k + l.b * m + l.s * d = (l.a + l.b * m + l.s * d) + k by omega, ofInt_add, BitVec.add_assoc]

theorem ofInt_sub' (a b : Int) : BitVec.ofInt 32 (a - b) = BitVec.ofInt 32 a - BitVec.ofInt 32 b := by
  have h : BitVec.ofInt 32 (a - b) + BitVec.ofInt 32 b = BitVec.ofInt 32 a := by rw [← ofInt_add]; congr 1; omega
  rw [← h, BitVec.add_sub_cancel]

theorem linAdd_val (E : St) (m d : Nat) {x y z : Lin} (h : linAdd x y = some z) : z.val E m d = x.val E m d + y.val E m d := by
  have e : (x.a + y.a) + (x.b + y.b) * m + (x.s + y.s) * d = (x.a + x.b * m + x.s * d) + (y.a + y.b * m + y.s * d) := by
    rw [Int.add_mul, Int.add_mul]; omega
  unfold linAdd at h
  unfold Lin.val
  split at h
  · rename_i hy
    cases h
    dsimp only
    rw [hy, e, ofInt_add, BitVec.zero_add, BitVec.add_assoc]
  · rename_i hx hy
    cases h
    dsimp only
    rw [hx, e, ofInt_add, BitVec.zero_add, ← BitVec.add_assoc, ← BitVec.add_assoc]
    congr 1
    exact BitVec.add_comm _ _
  · cases h

theorem linSub_val (E : St) (m d : Nat) {x y z : Lin} (h : linSub x y = some z) : z.val E m d = x.val E m d - y.val E m d := by
  have e : (x.a - y.a) + (x.b - y.b) * m + (x.s - y.s) * d = (x.a + x.b * m + x.s * d) - (y.a + y.b * m + y.s * d) := by
    rw [Int.sub_mul, Int.sub_mul]; omega
  unfold linSub at h
  unfold Lin.val
  split at h
  · rename_i hy
    cases h
    dsimp only
    rw [hy, e, ofInt_sub', BitVec.zero_add, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · cases h

theorem linSrc_val {E : St} {m d : Nat} {t : Regs} {c : St} (h : Says E m d t c) (x : Src) (l : Lin) (hl : linSrc t x = some l) : c.src x = l.val E m d := by
  cases x with
  | reg r => exact h r l hl
  | imm v => cases hl; unfold Lin.val; dsimp only; rw [BitVec.zero_add, Int.zero_mul, Int.zero_mul, Int.add_zero, Int.add_zero]; rfl

theorem linPost_val {E : St} {m d : Nat} {t : Regs} {c : St} (h : Says E m d t c) (r : Reg) (pm : PostMod) (l : Lin) (hl : linPost t (getR t r) pm = some l) :
    postMod c (c.reg r) pm = l.val E m d := by
  cases hr : getR t r with
  | none => rw [hr] at hl; cases pm <;> cases hl
  | some x =>
    rw [hr] at hl
    have hx := h r x hr
    cases pm with
    | lines n => cases hl; rw [val_shift, ← hx]; rfl
    | units n => cases hl; rw [val_shift, ← hx]; rfl
    | reg r' neg =>
      cases hr' : getR t r' with
      | none => simp only [linPost, hr'] at hl; cases hl
      | some y =>
        have hy := h r' y hr'
        simp only [linPost, hr'] at hl
        cases neg with
        | true => rw [linSub_val E m d hl, ← hx, ← hy]; rfl
        | false => rw [linAdd_val E m d hl, ← hx, ← hy]; rfl

/-! ### The data path -/

/-- The control part of `c` and `c'` is the same but for the loop count, and the register files have their sizes. -/
structure Like (c c' : St) : Prop where
  sa : c'.a.size = 20
  sg : c'.g.size = 12
  loops : c'.loops = c.loops
  jump : c'.jump = c.jump

theorem setReg_reg (c : St) (ha : c.a.size = 20) (hg : c.g.size = 12) (r r' : Reg) (v : Word) (hr : okReg r = true) :
    (c.setReg r v).reg r' = if r' = r then v else c.reg r' := by
  obtain ⟨i, n⟩ := r; obtain ⟨i', n'⟩ := r'
  unfold okReg at hr
  unfold St.setReg St.reg
  have key : ∀ (z : Array Word) (w : Nat), n < z.size → (z.set! n v)[w]! = if w = n then v else z[w]! := by
    intro z w hz
    by_cases e : w = n
    · subst e; rw [if_pos rfl]; simp [hz]
    · rw [if_neg e]; rw [Array.set!_eq_setIfInBounds, getElem!_def, getElem!_def, Array.getElem?_setIfInBounds_ne (Ne.symm e)]
  cases i <;> cases i' <;> simp_all

theorem setReg_like {c c' : St} (h : Like c c') (r : Reg) (v : Word) : Like c (c'.setReg r v) := by
  unfold St.setReg
  split
  · exact ⟨by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact h.sa, h.sg, h.loops, h.jump⟩
  · exact ⟨h.sa, by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact h.sg, h.loops, h.jump⟩

theorem says_put {E : St} {m d : Nat} {t : Regs} {c : St} (h : Says E m d t c) (ha : c.a.size = 20) (hg : c.g.size = 12) (r : Reg) (hr : okReg r = true) (l : Option Lin)
    (v : Word) (hv : ∀ x, l = some x → v = x.val E m d) : Says E m d (putR t r l) (c.setReg r v) := by
  intro r' l' hl
  rw [getR_put] at hl
  rw [setReg_reg c ha hg r r' v hr]
  by_cases e : r' = r
  · rw [if_pos e] at hl ⊢; exact hv l' hl
  · rw [if_neg e] at hl ⊢; exact h r' l' hl

theorem mem_says {E : St} {m d : Nat} {r0 : Regs} {c : St} (hc : Says E m d r0 c) : ∀ (ins : List Instr) (t t' : Regs) (u : St), Says E m d t u → Like c u →
    u.loopCnt = c.loopCnt → ins.foldlM (walkMem r0) t = some t' →
    Says E m d t' (ins.foldl (slimMem c) u) ∧ Like c (ins.foldl (slimMem c) u) ∧ (ins.foldl (slimMem c) u).loopCnt = c.loopCnt
  | [], t, t', u, h, k, hl, e => by cases e; exact ⟨h, k, hl⟩
  | i :: ins, t, t', u, h, k, hl, e => by
    rw [List.foldlM_cons] at e
    cases hi : walkMem r0 t i with
    | none => rw [hi] at e; cases e
    | some t1 =>
      rw [hi] at e
      have lc : ∀ (r : Reg) (v : Word), (u.setReg r v).loopCnt = u.loopCnt := fun r v => by unfold St.setReg; split <;> rfl
      have one : Says E m d t1 (slimMem c u i) ∧ Like c (slimMem c u i) ∧ (slimMem c u i).loopCnt = c.loopCnt := by
        cases i
        case stV r pm | ldV r pm | ldScalar _ r pm =>
          simp only [walkMem] at hi
          split at hi
          · rename_i hr
            cases hi
            exact ⟨says_put h k.sa k.sg r hr _ _ fun x hx => linPost_val hc r pm x hx, setReg_like k _ _, (lc _ _).trans hl⟩
          · cases hi
        case stW r pm b =>
          cases b with
          | true => cases hi
          | false =>
            simp only [walkMem] at hi
            split at hi
            · rename_i hr
              cases hi
              exact ⟨says_put h k.sa k.sg r hr _ _ fun x hx => linPost_val hc r pm x hx, setReg_like k _ _, (lc _ _).trans hl⟩
            · cases hi
        all_goals (cases hi; exact ⟨h, k, hl⟩)
      exact mem_says hc ins t1 t' _ one.1 one.2.1 one.2.2 e

theorem scalar_says {E : St} {m d : Nat} {r0 : Regs} {c : St} (hc : Says E m d r0 c) (mr : Option Reg) (hm : ∀ r, mr = some r → (E.reg r).toNat = m) (h0 : 0 < m) :
    ∀ (ins : List Instr) (t t' : Regs × Option Cnt) (u : St), Says E m d t.1 u → Like c u → CntOk m t.2 u →
    ins.foldlM (fun t i => walkScalar r0 t mr i) t = some t' →
    Says E m d t'.1 (ins.foldl (slimScalar c) u) ∧ Like c (ins.foldl (slimScalar c) u) ∧ CntOk m t'.2 (ins.foldl (slimScalar c) u)
  | [], t, t', u, h, k, hl, e => by cases e; exact ⟨h, k, hl⟩
  | i :: ins, t, t', u, h, k, hl, e => by
    rw [List.foldlM_cons] at e
    cases hi : walkScalar r0 t mr i with
    | none => rw [hi] at e; cases e
    | some t1 =>
      rw [hi] at e
      have lc : ∀ (r : Reg) (v : Word), CntOk m t.2 (u.setReg r v) := fun r v => by
        have : (u.setReg r v).loopCnt = u.loopCnt := by unfold St.setReg; split <;> rfl
        intro N hN; rw [this]; exact hl N hN
      have one : Says E m d t1.1 (slimScalar c u i) ∧ Like c (slimScalar c u i) ∧ CntOk m t1.2 (slimScalar c u i) := by
        cases i
        case mv r x =>
          simp only [walkScalar] at hi
          split at hi
          · rename_i hr
            cases hi
            exact ⟨says_put h k.sa k.sg r hr _ _ fun l hx => linSrc_val hc x l hx, setReg_like k _ _, lc _ _⟩
          · cases hi
        case add r x y sub =>
          simp only [walkScalar] at hi
          split at hi
          · rename_i hr
            cases hi
            refine ⟨says_put h k.sa k.sg r hr _ _ fun l hx => ?_, setReg_like k _ _, lc _ _⟩
            cases ha : linSrc r0 x with
            | none => rw [ha] at hx; cases hx
            | some a =>
              cases hb : linSrc r0 y with
              | none => rw [ha, hb] at hx; cases hx
              | some b =>
                rw [ha, hb] at hx
                rw [linSrc_val hc x a ha, linSrc_val hc y b hb]
                cases sub with
                | true => exact (linSub_val E m d hx).symm
                | false => exact (linAdd_val E m d hx).symm
          · cases hi
        case logic op r x y =>
          simp only [walkScalar] at hi
          split at hi
          · rename_i hr
            cases hi
            exact ⟨says_put h k.sa k.sg r hr none _ (fun l hx => by cases hx), setReg_like k _ _, lc _ _⟩
          · cases hi
        case setLoop x =>
          simp only [walkScalar] at hi
          split at hi
          · rename_i n hn
            split at hi
            · cases hi
            · rename_i hlt
              cases hi
              refine ⟨h, ⟨k.sa, k.sg, k.loops, k.jump⟩, fun N hN => ?_⟩
              cases hN
              have := linSrc_val hc x _ hn
              have e : (c.src x).toNat = n := by
                rw [this]; unfold Lin.val; dsimp only
                rw [BitVec.zero_add, Int.zero_mul, Int.zero_mul, Int.add_zero, Int.add_zero]
                show (BitVec.ofInt 32 (n : Int)).toNat = n
                rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
                exact Nat.mod_eq_of_lt (by omega)
              exact ⟨congrArg some e, by show 0 < n; omega⟩
          · rename_i r hn
            split at hi
            · rename_i hr
              cases hi
              refine ⟨h, ⟨k.sa, k.sg, k.loops, k.jump⟩, fun N hN => ?_⟩
              cases hN
              have := linSrc_val hc x _ hn
              have e : (c.src x).toNat = m := by
                rw [this, ← hm r hr.symm]; unfold Lin.val; dsimp only
                rw [Int.zero_mul, Int.zero_mul]
                show (E.reg r + BitVec.ofInt 32 0).toNat = _
                rw [show BitVec.ofInt 32 0 = 0#32 from rfl, BitVec.add_zero]
              exact ⟨congrArg some e, h0⟩
            · cases hi
          · cases hi
        case setBr => cases hi; exact ⟨h, ⟨k.sa, k.sg, k.loops, k.jump⟩, hl⟩
        all_goals (cases hi; exact ⟨h, k, hl⟩)
      exact scalar_says hc mr hm h0 ins t1 t' _ one.1 one.2.1 one.2.2 e

/-! ### A bundle -/

theorem says_norm {E : St} {m d : Nat} {t : Regs} {c : St} (h : Says E m d t c) (q : Plan) : Says E m d (norm q t) c :=
  fun r l hl => h r l (getR_norm q t r l hl)

theorem path_says {E : St} {m d : Nat} {n : Node} {c : St} (q : Plan) (hm : ∀ r, q.count = some r → (E.reg r).toNat = m) (h0 : 0 < m) (h : Holds E m n d c) (ins : List Instr)
    (t : Regs) (cnt : Option Cnt) (hw : walkPath q.count ins n = some (t, cnt)) :
    let u := if isFnop ins then c else slimPath ins c
    Says E m d t u ∧ Like c u ∧ CntOk m cnt u := by
  have k : Like c c := ⟨h.sa, h.sg, rfl, rfl⟩
  unfold walkPath at hw
  cases hf : isFnop ins with
  | true => rw [hf] at hw; cases hw; exact ⟨h.regs, k, h.cnt⟩
  | false =>
    rw [hf] at hw
    simp only [Bool.false_eq_true, if_false] at hw ⊢
    cases ht : ins.foldlM (walkMem n.regs) n.regs with
    | none => rw [ht] at hw; cases hw
    | some t1 =>
      rw [ht] at hw
      obtain ⟨a, b, e⟩ := mem_says h.regs ins _ t1 c h.regs k rfl ht
      exact scalar_says h.regs q.count hm h0 ins (t1, n.cnt) (t, cnt) _ a b (fun N hN => by rw [e]; exact h.cnt N hN) hw

/-- The hardware loops after the begin of a loop. -/
def loops0 (p : MProg) (pc : Nat) (ins : List Instr) (u : St) : List Frame :=
  if isBegin ins && (match u.loops.head? with | some f => f.start != pc | none => true) then
    (⟨pc, (p.loopEnd.lookup pc).getD 0, if u.loopCnt.getD 0 == 0 then 65536 else u.loopCnt.getD 0⟩ : Frame) :: u.loops
  else u.loops

theorem enter_ok {E : St} {m d : Nat} {n : Node} {u : St} (p : MProg) (q : Plan) (ins : List Instr) (t t' : Regs) (cnt : Option Cnt) (loop : Loop) (inner : Inner)
    (hs : Says E m d t u) (hc : CntOk m cnt u) (hl : LoopOk m n.loop n.inner d u.loops) (h : enter p q n ins t cnt = some (loop, inner, t')) :
    LoopOk m loop inner d (loops0 p n.pc ins u) ∧ Says E m d t' u ∧ (n.loop.isSome = true → loop = n.loop) := by
  have grow : ∀ (d : Nat) (l : Lin) (k : Int), d = 0 → ({ l with s := k } : Lin).val E m d = l.val E m d := fun d l k hd => by
    subst hd; unfold Lin.val; dsimp only; rw [Int.natCast_zero, Int.mul_zero, Int.mul_zero]
  unfold enter at h
  unfold loops0
  cases hb : isBegin ins with
  | false =>
    rw [hb] at h
    simp only [Bool.false_eq_true, if_false, Bool.false_and] at h ⊢
    cases h
    exact ⟨hl, hs, fun _ => rfl⟩
  | true =>
    rw [hb] at h
    simp only [if_true, Bool.true_and] at h ⊢
    -- a loop that begins
    have new : ∀ (N : Cnt) (e : Nat) (O : List Frame), (match O.head? with | some f => f.start != n.pc | none => true) = true → cnt = some N → p.loopEnd.lookup n.pc = some e → u.loops = O →
        0 < N.val m ∧ (if (match u.loops.head? with | some f => f.start != n.pc | none => true) = true then
          (⟨n.pc, (p.loopEnd.lookup n.pc).getD 0, if u.loopCnt.getD 0 == 0 then 65536 else u.loopCnt.getD 0⟩ : Frame) :: u.loops else u.loops) = ⟨n.pc, e, N.val m⟩ :: O := by
      intro N e O hO hN he hL
      obtain ⟨c1, c2⟩ := hc N hN
      rw [hL, if_pos hO, he, c1, Option.getD_some, Option.getD_some, if_neg (by rw [beq_iff_eq]; omega)]
      exact ⟨c2, rfl⟩
    cases hi : n.inner with
    | some x =>
      obtain ⟨s, e, k⟩ := x
      rw [hi] at h hl
      obtain ⟨hk, O, hL, hO⟩ := hl
      simp only [] at h
      split at h
      · rename_i hs'
        cases h
        have hs' : s = n.pc := hs'
        refine ⟨?_, hs, fun _ => rfl⟩
        rw [hL]
        show LoopOk m _ _ d (if (s != n.pc) = true then (⟨n.pc, _, _⟩ : Frame) :: ⟨s, e, k⟩ :: O else ⟨s, e, k⟩ :: O)
        rw [if_neg (show ¬ (s != n.pc) = true by rw [hs']; simp)]
        exact ⟨hk, O, rfl, hO⟩
      · cases h
    | none =>
      rw [hi] at h hl
      simp only [] at h
      cases hn : n.loop with
      | none =>
        rw [hn] at h hl
        obtain ⟨hd, hL⟩ := hl
        simp only [] at h
        split at h
        · rename_i N e he
          obtain ⟨c2, c3⟩ := new N e [] rfl rfl he hL
          split at h
          · cases h
            refine ⟨⟨c2, [], c3, hd, rfl⟩, hs, fun h => nomatch h⟩
          · cases h
            refine ⟨?_, ?_, fun h => nomatch h⟩
            · show d < _ ∧ _
              exact ⟨by omega, by rw [c3, hd]; rfl⟩
            · intro r l hr
              rw [getR_map (fun r l => { l with s := growOf q n.pc r })] at hr
              cases hg : getR t r with
              | none => rw [hg] at hr; cases hr
              | some l' => rw [hg] at hr; cases hr; rw [grow d l' _ hd]; exact hs r l' hg
        · cases h
      | some l =>
        obtain ⟨s, e, N⟩ := l
        rw [hn] at h hl
        obtain ⟨hd, hL⟩ := hl
        simp only [] at h
        split at h
        · rename_i hs'
          cases h
          refine ⟨?_, hs, fun _ => rfl⟩
          rw [hL]
          show OuterOk m (some (s, e, N)) d (if (s != n.pc) = true then (⟨n.pc, _, _⟩ : Frame) :: [⟨s, e, N.val m - d⟩] else [⟨s, e, N.val m - d⟩])
          rw [if_neg (show ¬ (s != n.pc) = true by rw [hs']; simp)]
          exact ⟨hd, rfl⟩
        · rename_i hs'
          have hs' : ¬ s = n.pc := hs'
          split at h
          · rename_i k e' he
            cases h
            obtain ⟨c2, c3⟩ := new (.num k) e' [⟨s, e, N.val m - d⟩] (by show (s != n.pc) = true; simpa using hs') rfl he hL
            exact ⟨⟨c2, _, c3, hd, rfl⟩, hs, fun _ => rfl⟩
          · cases h

theorem back_val (E : St) (m d : Nat) (l : Lin) : l.back.val E m (d + 1) = l.val E m d := by
  unfold Lin.val Lin.back
  dsimp only
  congr 2
  rw [Int.natCast_add, Int.mul_add, Int.natCast_one, Int.mul_one]; omega

theorem leave_val (E : St) (m d : Nat) (N : Cnt) (l : Lin) (h : N.val m = d + 1) : (l.leave N).val E m 0 = l.val E m d := by
  unfold Lin.val Lin.leave
  cases N with
  | num n =>
    have h : n = d + 1 := h
    subst h
    dsimp only
    rw [Int.natCast_add, show ((d : Int) + ((1 : Nat) : Int) - 1) = d by omega, Int.zero_mul,
      show l.a + l.s * ↑d + l.b * ↑m + 0 = l.a + l.b * m + l.s * d by omega]
  | m =>
    have h : m = d + 1 := h
    subst h
    dsimp only
    congr 2
    rw [Int.add_mul, Int.zero_mul, Int.natCast_add, Int.mul_add l.s, Int.natCast_one, Int.mul_one]; omega

theorem says_puts {E : St} {m d : Nat} {t : Regs} (q : Plan) : ∀ (ws : List (Reg × Word)) (u : St), (∀ x ∈ ws, q.late.contains x.1 = true) → Says E m d (drop q t) u →
    ∀ {c}, Like c u → Says E m d (drop q t) (puts ws u) ∧ Like c (puts ws u) ∧ (puts ws u).loopCnt = u.loopCnt
  | [], u, _, h, _, k => ⟨h, k, rfl⟩
  | x :: ws, u, hw, h, c, k => by
    have hx := hw x (.head _)
    have lc : (u.setReg x.1 x.2).loopCnt = u.loopCnt := by unfold St.setReg; split <;> rfl
    have h' : Says E m d (drop q t) (u.setReg x.1 x.2) := fun r l hl => by
      have hne : r ≠ x.1 := fun e => by
        subst e
        unfold drop at hl
        rw [if_neg (by intro he; rw [List.isEmpty_iff.mp he] at hx; cases hx), getR_late, hx] at hl
        cases hl
      rw [← h r l hl]
      exact setReg_other u x.1 r x.2 hne
    obtain ⟨a, b, e⟩ := says_puts q ws (u.setReg x.1 x.2) (fun y hy => hw y (.tail _ hy)) h' (setReg_like k _ _)
    exact ⟨a, b, e.trans lc⟩

theorem says_drop {E : St} {m d : Nat} {t : Regs} {c : St} (q : Plan) (h : Says E m d t c) : Says E m d (drop q t) c := fun r l hl => by
  unfold drop at hl
  split at hl
  · exact h r l hl
  · rw [getR_late] at hl
    split at hl
    · cases hl
    · exact h r l hl

/-- Which of the nodes after a bundle comes, with `d` rounds done before it and `d'` after it: behind the last bundle of a loop it is another round, or the end if
this round was the last one. -/
def Goes (m : Nat) (l : List Node) (n' : Node) (d d' : Nat) : Prop :=
  (l = [n'] ∧ d' = d) ∨ ∃ b e s x N, l = [b, e] ∧ b.loop = some (s, x, N) ∧ e.loop = none ∧ ((n' = b ∧ d' = d + 1) ∨ (n' = e ∧ d' = 0 ∧ N.val m = d + 1))

/-- **One bundle**: the routine has returned, or the state after it has the node after it. -/
theorem step_goes {E : St} {m d : Nat} {n : Node} {c : St} (p : MProg) (q : Plan) (hm : ∀ r, q.count = some r → (E.reg r).toNat = m) (h0 : 0 < m) (h : Holds E m n d c)
    (l : List Node) (hn : next p q n = some l) (ws : List (Reg × Word)) (hws : ∀ x ∈ ws, q.late.contains x.1 = true) :
    let v := slimNext p c.pc (p.code[c.pc]?.getD []) (puts ws (if isFnop (p.code[c.pc]?.getD []) then c else slimPath (p.code[c.pc]?.getD []) c))
    (n.jump = some 0 ∧ v.halted = true) ∨ ∃ n' ∈ l, ∃ d', Goes m l n' d d' ∧ Holds E m n' d' v := by
  unfold next at hn
  dsimp only
  rw [h.pc]
  split at hn
  · rename_i hj
    refine .inl ⟨hj, ?_⟩
    have hu : (if isFnop (p.code[n.pc]?.getD []) then c else slimPath (p.code[n.pc]?.getD []) c).jump = c.jump := by
      split
      · rfl
      · unfold slimPath
        have a : ∀ (r : Reg) (v : Word) (t : St), (t.setReg r v).jump = t.jump := fun r v t => by unfold St.setReg; split <;> rfl
        have b : ∀ (l : List Instr) (t : St), (l.foldl (slimMem c) t).jump = t.jump := by
          intro l; induction l with
          | nil => intro t; rfl
          | cons i l ih =>
            intro t; rw [List.foldl_cons, ih]
            cases i <;> first | rfl | exact a _ _ _ | skip
            unfold slimMem; dsimp only; rw [a]; split
            · split <;> rfl
            · rfl
        have e : ∀ (l : List Instr) (t : St), (l.foldl (slimScalar c) t).jump = t.jump := by
          intro l; induction l with
          | nil => intro t; rfl
          | cons i l ih => intro t; rw [List.foldl_cons, ih]; cases i <;> first | rfl | exact a _ _ _
        rw [e, b]
    have hv : ∀ (ws : List (Reg × Word)) (t : St), (puts ws t).jump = t.jump := by
      intro ws; induction ws with
      | nil => exact fun _ => rfl
      | cons x ws ih => intro t; exact (ih (t.setReg x.1 x.2)).trans (by unfold St.setReg; split <;> rfl)
    unfold slimNext
    dsimp only
    show (match (puts ws (if isFnop (p.code[n.pc]?.getD []) then c else slimPath (p.code[n.pc]?.getD []) c)).jump with | some (0, none) => true | _ => false) = true
    rw [hv, hu, h.jump, hj]; rfl
  · rename_i hj
    refine .inr ?_
    cases hc : p.code[n.pc]? with
    | none => rw [hc] at hn; cases hn
    | some ins =>
      rw [hc] at hn
      simp only [] at hn
      cases hw : walkPath q.count ins n with
      | none => rw [hw] at hn; cases hn
      | some x =>
        obtain ⟨t, cnt⟩ := x
        rw [hw] at hn
        simp only [] at hn
        cases he : enter p q n ins (drop q t) cnt with
        | none => rw [he] at hn; cases hn
        | some y =>
          obtain ⟨loop, inner, t'⟩ := y
          rw [he] at hn
          simp only [] at hn
          split at hn
          rotate_left; · cases hn
          rename_i hap
          cases hn
          obtain ⟨a1, a2, a3⟩ := path_says q hm h0 h ins t cnt hw
          rw [Option.getD_some]
          show ∃ n' ∈ _, ∃ d', Goes m _ n' d d' ∧ Holds E m n' d' (slimNext p n.pc ins (puts ws (if isFnop ins then c else slimPath ins c)))
          obtain ⟨a1, a2, e3⟩ := says_puts q ws _ hws (says_drop q a1) a2
          replace a3 : CntOk m cnt (puts ws (if isFnop ins then c else slimPath ins c)) := fun N hN => by rw [e3]; exact a3 N hN
          generalize puts ws (if isFnop ins then c else slimPath ins c) = u at a1 a2 a3 ⊢
          obtain ⟨b1, b2, b3⟩ := enter_ok (n := n) p q ins (drop q t) t' cnt loop inner a1 a3 (by rw [a2.loops]; exact h.loop) he
          -- what does not depend on the loop
          have jmp : (slimNext p n.pc ins u).jump = (jumpOf ins n.jump).map (·, none) := by
            show (if (!isFnop ins) && isRts ins then some (1, none) else match u.jump with | some (n + 1, x) => some (n, x) | _ => none) = _
            rw [a2.jump, h.jump]
            unfold jumpOf
            split
            · rfl
            · cases n.jump with
              | none => rfl
              | some k => cases k <;> rfl
          have hlt : (slimNext p n.pc ins u).halted = false := by
            show (match u.jump with | some (0, none) => true | _ => false) = false
            rw [a2.jump, h.jump]
            cases hk : n.jump with
            | none => rfl
            | some k => cases k with
              | zero => exact absurd hk hj
              | succ k => rfl
          have hpc : (slimNext p n.pc ins u).pc = (popLoops n.pc (loops0 p n.pc ins u)).2.getD (n.pc + 1) := by
            show (match u.jump with | some (0, some x) => x | _ => (popLoops n.pc (loops0 p n.pc ins u)).2.getD (n.pc + 1)) = _
            rw [a2.jump, h.jump]
            cases n.jump with
            | none => rfl
            | some k => cases k <;> rfl
          have hlo : (slimNext p n.pc ins u).loops = (popLoops n.pc (loops0 p n.pc ins u)).1 := rfl
          have mk : ∀ (n' : Node) (d' : Nat), n'.jump = jumpOf ins n.jump → n'.cnt = cnt → (popLoops n.pc (loops0 p n.pc ins u)).2.getD (n.pc + 1) = n'.pc →
              LoopOk m n'.loop n'.inner d' (popLoops n.pc (loops0 p n.pc ins u)).1 → (n'.late = true → 0 < d') → Says E m d' n'.regs u → Holds E m n' d' (slimNext p n.pc ins u) := by
            intro n' d' x1 x2 x3 x4 x5 x6
            exact ⟨a2.sa, a2.sg, hlt, hpc.trans x3, by rw [jmp, x1], by rw [x2]; exact a3, by rw [hlo]; exact x4, x5, x6⟩
          have hlate : n.late = true → 0 < d := h.late
          unfold after
          cases inner with
          | some x =>
            obtain ⟨s, e, k⟩ := x
            obtain ⟨hk, O, c2, c1⟩ := b1
            dsimp only
            by_cases hep : e = n.pc
            · rw [if_pos hep]
              by_cases hlast : k > 1
              · rw [if_pos hlast]
                have e1 : popLoops n.pc (loops0 p n.pc ins u) = (⟨s, e, k - 1⟩ :: O, some s) := by
                  rw [c2]; unfold popLoops; dsimp only; rw [if_pos (beq_iff_eq.mpr hep), if_pos hlast]
                rw [e1] at mk
                exact ⟨_, .head _, d, .inl ⟨rfl, rfl⟩, mk _ _ rfl rfl rfl ⟨by omega, O, rfl, c1⟩ hlate (says_norm b2 q)⟩
              · rw [if_neg hlast]
                have e1 : popLoops n.pc (loops0 p n.pc ins u) = (O, none) := by
                  rw [c2]; unfold popLoops; dsimp only; rw [if_pos (beq_iff_eq.mpr hep), if_neg hlast]
                  cases loop with
                  | none => rw [c1.2]; rfl
                  | some l =>
                    obtain ⟨s', e', N⟩ := l
                    have hne : e' ≠ e := by simpa [apart] using hap
                    rw [c1.2]; unfold popLoops; dsimp only; rw [if_neg (by rw [beq_iff_eq, ← hep]; exact hne)]
                rw [e1] at mk
                exact ⟨_, .head _, d, .inl ⟨rfl, rfl⟩, mk _ _ rfl rfl rfl c1 hlate (says_norm b2 q)⟩
            · rw [if_neg hep]
              have e1 : popLoops n.pc (loops0 p n.pc ins u) = (loops0 p n.pc ins u, none) := by
                rw [c2]; unfold popLoops; dsimp only; rw [if_neg (by rw [beq_iff_eq]; exact hep)]
              rw [e1] at mk
              exact ⟨_, .head _, d, .inl ⟨rfl, rfl⟩, mk _ _ rfl rfl rfl ⟨hk, O, c2, c1⟩ hlate (says_norm b2 q)⟩
          | none =>
          have b1 : OuterOk m loop d (loops0 p n.pc ins u) := b1
          cases loop with
          | none =>
            obtain ⟨c1, c2⟩ := b1
            rw [c2] at mk
            exact ⟨_, .head _, d, .inl ⟨rfl, rfl⟩, mk _ _ rfl rfl rfl ⟨c1, rfl⟩ hlate (says_norm b2 q)⟩
          | some x =>
            obtain ⟨s, e, N⟩ := x
            obtain ⟨c1, c2⟩ := b1
            dsimp only
            by_cases hep : e = n.pc
            · rw [if_pos hep]
              by_cases hlast : N.val m - d > 1
              · have e1 : popLoops n.pc (loops0 p n.pc ins u) = ([⟨s, e, N.val m - d - 1⟩], some s) := by
                  rw [c2]; unfold popLoops; dsimp only; rw [if_pos (beq_iff_eq.mpr hep), if_pos hlast]
                rw [e1] at mk
                refine ⟨_, .head _, d + 1, .inr ⟨_, _, _, _, _, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩, mk _ _ rfl rfl rfl ⟨by omega, by rw [show N.val m - (d + 1) = N.val m - d - 1 by omega]⟩ (fun _ => Nat.succ_pos d) (says_norm ?_ q)⟩
                intro r l hr
                rw [getR_map (fun _ l => l.back)] at hr
                cases hg : getR t' r with
                | none => rw [hg] at hr; cases hr
                | some l' => rw [hg] at hr; cases hr; rw [back_val]; exact b2 r l' hg
              · have e1 : popLoops n.pc (loops0 p n.pc ins u) = ([], none) := by
                  rw [c2]; unfold popLoops; dsimp only; rw [if_pos (beq_iff_eq.mpr hep), if_neg hlast]; rfl
                rw [e1] at mk
                refine ⟨_, .tail _ (.head _), 0, .inr ⟨_, _, _, _, _, rfl, rfl, rfl, .inr ⟨rfl, rfl, by omega⟩⟩, mk _ _ rfl rfl rfl ⟨rfl, rfl⟩ (fun h => nomatch h) (says_norm ?_ q)⟩
                intro r l hr
                rw [getR_map (fun _ l => l.leave N)] at hr
                cases hg : getR t' r with
                | none => rw [hg] at hr; cases hr
                | some l' => rw [hg] at hr; cases hr; rw [leave_val E m d N l' (by omega)]; exact b2 r l' hg
            · rw [if_neg hep]
              have e1 : popLoops n.pc (loops0 p n.pc ins u) = (loops0 p n.pc ins u, none) := by
                rw [c2]; unfold popLoops; dsimp only; rw [if_neg (by rw [beq_iff_eq]; exact hep)]
              rw [e1] at mk
              refine ⟨_, .head _, d, .inl ⟨rfl, rfl⟩, mk _ _ rfl rfl rfl ⟨c1, c2⟩ (fun hl => ?_) (says_norm b2 q)⟩
              exact h.late hl

/-- The same, without the count of the rounds. -/
theorem step_node {E : St} {m d : Nat} {n : Node} {c : St} (p : MProg) (q : Plan) (hm : ∀ r, q.count = some r → (E.reg r).toNat = m) (h0 : 0 < m) (h : Holds E m n d c)
    (l : List Node) (hn : next p q n = some l) (ws : List (Reg × Word)) (hws : ∀ x ∈ ws, q.late.contains x.1 = true) :
    let v := slimNext p c.pc (p.code[c.pc]?.getD []) (puts ws (if isFnop (p.code[c.pc]?.getD []) then c else slimPath (p.code[c.pc]?.getD []) c))
    v.halted = true ∨ ∃ n' ∈ l, ∃ d', Holds E m n' d' v := by
  rcases step_goes p q hm h0 h l hn ws hws with g | ⟨n', hn', d', _, h'⟩
  · exact .inl g.2
  · exact .inr ⟨n', hn', d', h'⟩

/-! ### A run -/

/-- The rounds that a store in a loop of count `N` can be in. -/
def InRound (m : Nat) (N : Option Cnt) (late : Bool) (d : Nat) : Prop :=
  (match N with | none => d = 0 | some N => d < N.val m) ∧ (late = true → 0 < d)

/-- The words of a store to the address `x`: one word, or the line that `x` is in. -/
def Span (word : Bool) (x w : Nat) : Prop :=
  match word with
  | true => w = x / 2
  | false => x / 64 * 32 ≤ w ∧ w < x / 64 * 32 + 32

/-- Every address on the list is in `R` (word addresses). -/
def ListIn (E : St) (m : Nat) (fs : List (Option Store)) (R : Nat → Prop) : Prop :=
  ∀ f ∈ fs, ∃ l N late word, f = some (l, N, late, word) ∧ ∀ d, InRound m N late d → ∀ w, Span word (l.val E m d).toNat w → R w

theorem stores_in {E : St} {m d : Nat} {n : Node} {c : St} {p : MProg} {ns : List Node} (h : Holds E m n d c) (hn : n ∈ ns) {R : Nat → Prop}
    (hR : ListIn E m (storesOf p ns) R) (w : Nat) (hw : ¬ R w) : ∀ i ∈ p.code[c.pc]?.getD [], ¬ storesAt c w i := by
  intro i hi hs
  rw [h.pc] at hi
  have key : ∀ f, storeOf n i = some f → f ∈ storesOf p ns := fun f hf =>
    List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨n, hn, List.mem_filterMap.mpr ⟨i, hi, hf⟩⟩)
  have known : ∀ (r : Reg) (word : Bool), storeOf n i = some ((getR n.regs r).map fun l => (l, n.loop.map (fun x => x.2.2), n.late, word)) →
      Span word (c.reg r).toNat w → False := fun r word hf hs => by
    obtain ⟨l, N, late, word', e, hall⟩ := hR _ (key _ hf)
    cases hg : getR n.regs r with
    | none => rw [hg] at e; cases e
    | some l' =>
      rw [hg] at e
      cases e
      have hv := h.regs r _ hg
      refine hw (hall d ⟨?_, h.late⟩ w (hv ▸ hs))
      obtain ⟨_, this⟩ := h.loop.outer
      cases hl : n.loop with
      | none => rw [hl] at this; exact this.1
      | some x => rw [hl] at this; exact this.1
  cases i
  case stV r pm => exact known r false rfl hs
  case stW r pm b =>
    cases b with
    | false => exact known r true rfl hs
    | true => obtain ⟨_, _, _, _, e, -⟩ := hR _ (key none rfl); cases e
  all_goals exact hs

end Vspa.Machine.Walk

namespace Vspa.Machine

/-- **The stores of a routine lie in `R`** (word addresses), in a run from `s`: there is a property `I` of the states of the run such that with it, memory outside `R` is that of `s`. -/
def StoresIn (p : MProg) (R : Nat → Prop) (s : St) : Prop :=
  ∃ I : St → Prop, I s ∧ ∀ X, I X → (∀ w, ¬ R w → X.dmem.getD w 0#32 = s.dmem.getD w 0#32) ∧
    ∀ Y, step p X = .ok Y → (∀ w, ¬ R w → Y.dmem.getD w 0#32 = s.dmem.getD w 0#32) ∧ (Y.halted = true ∨ I Y)

/-- The value of the count register; 1 if there is none. -/
def Walk.Plan.m (q : Plan) (s : St) : Nat := match q.count with | some r => (s.reg r).toNat | none => 1

open Walk in
/-- **What the check gives.** -/
theorem stores_of_walk (p : MProg) (q : Plan) (ns : List Node) (s : St) (R : Nat → Prop) (ha : s.a.size = 20) (hg : s.g.size = 12) (hh : s.halted = false)
    (hj : s.jump = none) (hl : s.loops = []) (hsl : s.sload = []) (hs : ns.contains (start q s.pc) = true) (hc : closed p q ns = true)
    (h0 : 0 < q.m s) (hR : ListIn (slim s) (q.m s) (storesOf p ns) R) : StoresIn p R s := by
  refine ⟨fun X => (∃ n ∈ ns, ∃ d, Holds (slim s) (q.m s) n d (slim X)) ∧ Late q.late X ∧ ∀ w, ¬ R w → X.dmem.getD w 0#32 = s.dmem.getD w 0#32, ?_, ?_⟩
  · refine ⟨⟨_, List.contains_iff_mem.mp hs, 0, ⟨ha, hg, hh, rfl, hj, (fun N h => nomatch h), ⟨rfl, hl⟩, (fun h => nomatch h), ?_⟩⟩, (fun x hx => by rw [hsl] at hx; cases hx), fun _ _ => rfl⟩
    intro r l h
    have : l = ⟨some r, 0, 0, 0⟩ := by
      revert h
      show getR (q.regs.map fun r => (r, _)) r = some l → _
      generalize q.regs = rs
      induction rs with
      | nil => intro h; cases h
      | cons k rs ih =>
        intro h
        rw [List.map_cons, getR_cons] at h
        by_cases e : r = k
        · rw [if_pos e] at h; cases h; rw [e]
        · rw [if_neg e] at h; exact ih h
    subst this
    unfold Lin.val
    dsimp only
    rw [Int.zero_mul, Int.zero_mul]
    exact (BitVec.add_zero _).symm
  · intro X ⟨⟨n, hn, d, h⟩, hx, hm⟩
    refine ⟨hm, fun Y hY => ?_⟩
    unfold closed at hc
    have hcn := List.all_eq_true.mp hc n hn
    rw [Bool.and_eq_true] at hcn
    obtain ⟨hp, hcn⟩ := hcn
    obtain ⟨⟨ws, hws, a1⟩, a2, a3⟩ := step_late p X Y (by rw [show X.pc = n.pc from h.pc]; exact hp) hx hY
    have hm' : ∀ w, ¬ R w → Y.dmem.getD w 0#32 = s.dmem.getD w 0#32 := fun w hw => (a3 w (stores_in h hn hR w hw)).trans (hm w hw)
    refine ⟨hm', ?_⟩
    cases hnx : next p q n with
    | none => rw [hnx] at hcn; cases hcn
    | some l =>
      rw [hnx] at hcn
      rcases step_node (E := slim s) p q (fun r hr => by unfold Plan.m; rw [hr]; rfl) h0 h l hnx ws hws with g | ⟨n', hn', d', h'⟩
      · exact .inl ((congrArg St.halted a1).trans g)
      · refine .inr ⟨⟨n', List.contains_iff_mem.mp (List.all_eq_true.mp hcn n' hn'), d', ?_⟩, a2, hm'⟩
        exact a1 ▸ h'

open Walk in
/-- **The walk covers the run**: every state of it, before the routine returns, is at one of the nodes. -/
theorem nodes_of_walk (p : MProg) (q : Plan) (ns : List Node) (s : St) (ha : s.a.size = 20) (hg : s.g.size = 12) (hh : s.halted = false)
    (hj : s.jump = none) (hl : s.loops = []) (hsl : s.sload = []) (hs : ns.contains (start q s.pc) = true) (hc : closed p q ns = true) (h0 : 0 < q.m s) :
    ∃ I : St → Prop, I s ∧ ∀ X, I X → (∃ n ∈ ns, ∃ d, Holds (slim s) (q.m s) n d (slim X)) ∧ ∀ Y, step p X = .ok Y → Y.halted = true ∨ I Y := by
  refine ⟨fun X => (∃ n ∈ ns, ∃ d, Holds (slim s) (q.m s) n d (slim X)) ∧ Late q.late X, ?_, ?_⟩
  · refine ⟨⟨_, List.contains_iff_mem.mp hs, 0, ⟨ha, hg, hh, rfl, hj, (fun N h => nomatch h), ⟨rfl, hl⟩, (fun h => nomatch h), ?_⟩⟩, fun x hx => by rw [hsl] at hx; cases hx⟩
    intro r l h
    have : l = ⟨some r, 0, 0, 0⟩ := by
      revert h
      show getR (q.regs.map fun r => (r, _)) r = some l → _
      generalize q.regs = rs
      induction rs with
      | nil => intro h; cases h
      | cons k rs ih =>
        intro h
        rw [List.map_cons, getR_cons] at h
        by_cases e : r = k
        · rw [if_pos e] at h; cases h; rw [e]
        · rw [if_neg e] at h; exact ih h
    subst this
    unfold Lin.val
    dsimp only
    rw [Int.zero_mul, Int.zero_mul]
    exact (BitVec.add_zero _).symm
  · intro X ⟨⟨n, hn, d, h⟩, hx⟩
    refine ⟨⟨n, hn, d, h⟩, fun Y hY => ?_⟩
    unfold closed at hc
    have hcn := List.all_eq_true.mp hc n hn
    rw [Bool.and_eq_true] at hcn
    obtain ⟨hp, hcn⟩ := hcn
    obtain ⟨⟨ws, hws, a1⟩, a2, -⟩ := step_late p X Y (by rw [show X.pc = n.pc from h.pc]; exact hp) hx hY
    cases hnx : next p q n with
    | none => rw [hnx] at hcn; cases hcn
    | some l =>
      rw [hnx] at hcn
      rcases step_node (E := slim s) p q (fun r hr => by unfold Plan.m; rw [hr]; rfl) h0 h l hnx ws hws with g | ⟨n', hn', d', h'⟩
      · exact .inl ((congrArg St.halted a1).trans g)
      · refine .inr ⟨⟨n', List.contains_iff_mem.mp (List.all_eq_true.mp hcn n' hn'), d', ?_⟩, a2⟩
        exact a1 ▸ h'

/-- A text without stores from the entry on. -/
theorem stores_none (p : MProg) (s : St) (hj : s.jump = none) (hl : s.loops = []) (hc : (p.code.toList.drop s.pc).all (·.all noStore) = true) : StoresIn p (fun _ => False) s := by
  refine ⟨fun X => From s.pc X ∧ X.dmem = s.dmem, ⟨⟨Nat.le_refl _, by rw [hl]; exact fun _ h => (nomatch h), by rw [hj]; exact fun _ h => (nomatch h)⟩, rfl⟩, ?_⟩
  intro X ⟨hX, hm⟩
  refine ⟨fun w _ => by rw [hm], fun Y hY => ?_⟩
  cases hins : p.code[X.pc]? with
  | none => unfold step at hY; dsimp only at hY; rw [hins] at hY; cases hY
  | some ins =>
    have hp : ins.all noStore = true := by
      refine List.all_eq_true.mp hc ins (List.mem_iff_getElem?.mpr ⟨X.pc - s.pc, ?_⟩)
      rw [List.getElem?_drop, show s.pc + (X.pc - s.pc) = X.pc by have := hX.pc; omega, Array.getElem?_toList]
      exact hins
    obtain ⟨a, b⟩ := step_calm p s.pc X ins hins hp hX Y hY
    exact ⟨fun w _ => by rw [a, hm], .inr ⟨b, a.trans hm⟩⟩

end Vspa.Machine
