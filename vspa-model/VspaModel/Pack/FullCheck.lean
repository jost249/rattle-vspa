/-
A check that a text is the packed program, and what follows for the run of the text (docs/PROOFS.md, "The
kernels in the run").

`textOk pb N ks sg` compares the scalar text `sg`, as `Machine/Full.lean` decodes it, with the packed program
`pb` of `N` original ops: bundle by bundle the same ops, jumps to the bundles with the right addresses, calls
to the kernels `ks` (segments 1, 2, …), and the conditions of `FullRun.Img`. It is written to be evaluated
by the Lean kernel, and by a compiled program on the text of a file.
-/
import VspaModel.Pack.FullRun
import VspaModel.Backend.CompleteRoutine
import VspaModel.Machine.FullBits

variable [Vspa.Backend.Own]

namespace Vspa.Pack.FullRun
open Vspa.Backend Vspa.Backend.FullStep Vspa.Proofs Vspa.Pack.BlockRun Vspa.Pack.ScalarSim Vspa.Pack.BlockEnd
  Vspa.Pack.ScalarSound Vspa.Pack.PackedMachine
open Vspa.Machine.Full (SOp Tgt)
open Vspa.Machine (Instr)

/-- A bundle of the packed program: its address, its ops without `nop`s. -/
abbrev Row := Nat × List Op

/-- The packed program as a list. `N`: the number of original ops. -/
def flat (pb : PProg) (N : Nat) : List Row :=
  (List.range N).filterMap fun x => (pb.bundle x).map fun b => (x, b.filter notNop)

/-- The writes in flight before the bundle `i`, from `pd` at the first. -/
def pds : List Row → List (G × Nat) → Nat → List (G × Nat)
  | _, pd, 0 => pd
  | [], _, _ + 1 => []
  | r :: l, pd, i + 1 => pds l (aft pd r.2) i

/-! ## The check -/

/-- `jmp gR` in the bundle `r?` finds its register outside `w`. -/
def calm (w : List G) : Option Row → Bool
  | some (_, [.jmpR r]) => !w.contains r
  | _ => true

/-- `Txt.Plain` for the first of the rows. -/
def plainB (pd : List (G × Nat)) (r : Row) (l : List Row) (c : List Instr) (x : List SOp) : Bool :=
  c.isEmpty && matchL r.2 x && clashFree (agePd pd) r.2 && calm (wrOf pd r.2) l.head?

def allStraight (b : List Op) : Bool := b.all straight

/-- The jump goes to the row with the address `t`. -/
def toB (F : List Row) (w : List G) (j t : Nat) : Bool :=
  match F[j]? with
  | some r => Nat.beq r.1 t && calm w (some r)
  | none => false

def allKers : List Ker := Ker.all

/-- `Txt.Jump`: `w` is what the second delay bundle changes, `rs` the registers of all `jmp gR`. -/
def jumpB (F : List Row) (rs : List G) (ks : List Ker) (w : List G) (l : List Row) (c : List Instr) (x : List SOp) :
    Op → Bool
  | .jmp t => c.isEmpty && match x with
    | [.jmp none (.loc 0 j)] => toB F w j t
    | _ => false
  | .jmpc cd t => c.isEmpty && match x with
    | [.jmp (some cd') (.loc 0 j)] => decide (cd' = cd) && toB F w j t
    | _ => false
  | .jmpR r => c.isEmpty && match x with
    | [.jmpR r'] => decide (r' = gR r) && rs.all fun q => !w.contains q
    | _ => false
  | .rts => (match c with | [.rts] => true | _ => false) && x.isEmpty
  | .jsrExt n => c.isEmpty && match x with
    | [.jsr (.loc (s + 1) e)] => match ks[s]? with
      | some k => decide (n = k.sym) && decide (k.spec.labels.lookup k.spec.entry = some e) &&
        (match l with
          | (_, []) :: (_, []) :: (_, b) :: _ => (match b with | [.jmpR _] => false | _ => true)
          | _ => false)
      -- a scalar routine as a segment behind the kernels' (`linkB`, FullPanic.lean)
      | none => allKers.all fun k => !decide (n = k.sym)
    -- a routine that is no kernel: C's panic
    | [.jsr (.ext m)] => decide (m = "_" ++ n) && allKers.all fun k => !decide (n = k.sym)
    | _ => false
  | _ => false

/-- `Txt.Ctl` for the first of the rows, the delay bundles' own checks aside. -/
def ctlB (F : List Row) (rs : List G) (ks : List Ker) (pd : List (G × Nat)) (r : Row) (l : List Row) (c : List Instr)
    (x : List SOp) : Bool :=
  match r.2, l with
  | [op], r1 :: r2 :: _ =>
    let pd2 := aft (aft pd r.2) r1.2
    allStraight r1.2 && allStraight r2.2 && (aft pd2 r2.2).isEmpty && jumpB F rs ks (wrOf pd2 r2.2) l c x op
  | _, _ => false

/-- The bundle `i` is in a loop. -/
def inB (lp : List (Nat × Nat)) (i : Nat) : Bool := lp.any fun p => Nat.ble p.1 i && Nat.ble i p.2

/-- `Txt.Cnt` for the bundle `i`, the first of the rows, but for the loop. The next bundle has to be empty and to pass `plainB`. -/
def cntB (lp : List (Nat × Nat)) (i : Nat) (r : Row) (l : List Row) (cs : List (List Instr)) (x : List SOp) : Bool :=
  match r.2, l, cs with
  | [.setLoop q], (_, []) :: _, c :: _ => (match c with | [.setLoop (.reg q')] => decide (q' = gR q) | _ => false) &&
      x.isEmpty && !inB lp (i + 1) && (lp.lookup (i + 2)).isSome
  | _, _, _ => false

/-- The marks of a bundle of a loop (`marks`): is it the first, is it the last? -/
def marksB (x y : Bool) (c : List Instr) : Bool :=
  match x, y, c with
  | false, false, [] | true, false, [.loopBegin] | false, true, [.loopEnd] | true, true, [.loopBegin, .loopEnd] => true
  | _, _, _ => false

/-- `Txt.InBody` for the first of the rows, `bs` its ops but for the mark. -/
def bodyB1 (pd : List (G × Nat)) (bs : List Op) (l : List Row) (x : List SOp) : Bool :=
  allStraight bs && matchL bs x && clashFree (agePd pd) bs && calm (wrOf pd bs) l.head?

/-- The bundles of a loop, `k` of them behind the first of the rows. `t`: the address of its first bundle, `fst`: is it this one? -/
def bodyB (t : Nat) : Nat → Bool → List Row → List (List Instr) → List (List SOp) → List (G × Nat) → Bool
  | 0, fst, r :: l, c :: _, x :: _, pd => marksB fst true c && (match r.2.getLast? with | some (.loopEnd t') => Nat.beq t' t | _ => false) &&
      bodyB1 pd r.2.dropLast l x && (aft pd r.2).isEmpty
  | k + 1, fst, r :: l, c :: cs, x :: xs, pd => marksB fst false c && bodyB1 pd r.2 l x && bodyB t k false l cs xs (aft pd r.2)
  | _, _, _, _, _, _ => false

/-- `Txt.Loop`. -/
def loopB (F : List Row) (cs : List (List Instr)) (xs : List (List SOp)) (lp : List (Nat × Nat)) (p : Nat × Nat) : Bool :=
  lp.lookup p.1 == some p.2 && Nat.ble p.1 p.2 && match F.drop p.1 with
    | r :: l => bodyB r.1 (p.2 - p.1) true (r :: l) (cs.drop p.1) (xs.drop p.1) (pds F [] p.1)
    | [] => false

/-- Every bundle, from the bundle `i` on, but for those of the loops `lp`. -/
def rowsB (F : List Row) (rs : List G) (ks : List Ker) (lp : List (Nat × Nat)) : Nat → List Row → List (List Instr) →
    List (List SOp) → List (G × Nat) → Bool
  | _, [], _, _, _ => true
  | i, r :: l, c :: cs, x :: xs, pd =>
    (if inB lp i then true else if allStraight r.2 then plainB pd r l c x else
        ctlB F rs ks pd r l c x && !inB lp (i + 1) && !inB lp (i + 2) || cntB lp i r l (c :: cs) x) &&
      rowsB F rs ks lp (i + 1) l cs xs (aft pd r.2)
  | _, _, _, _, _ => false

/-- The address behind each bundle, `N` behind the last. -/
def nextB (pb : PProg) (N : Nat) : List Row → Bool
  | [] => true
  | [r] => Nat.beq (pb.next r.1) N
  | r :: r' :: l => Nat.beq (pb.next r.1) r'.1 && nextB pb N (r' :: l)

/-- The code addresses are those of the packed program. -/
def addrB : List Row → List Nat → Bool
  | [], _ => true
  | r :: l, a :: as => Nat.beq r.1 a && addrB l as
  | _ :: _, [] => false

/-- The registers of all `jmp gR`. -/
def jmpRegs (F : List Row) : List G := F.filterMap fun | (_, [.jmpR r]) => some r | _ => none

/-- The program begins at the address 0, not with a `jmp gR`. -/
def firstB : List Row → Bool
  | r :: _ => Nat.beq r.1 0 && calm (List.finRange 12) (some r)
  | [] => false

/-- **The text `sg` with the kernels `ks` is the packed program `pb`**, and no vector load or store of its own steps an address register (`stillB`). -/
def textOk (pb : PProg) (N : Nat) (ks : List Ker) (sg : Vspa.Machine.Full.Seg) : Bool :=
  (fun F => Vspa.Machine.Full.stillB sg.p && rowsB F (jmpRegs F) ks sg.p.loopEnd 0 F sg.p.code.toList sg.ext.toList [] &&
    sg.p.loopEnd.all (loopB F sg.p.code.toList sg.ext.toList sg.p.loopEnd) && nextB pb N F && addrB F sg.addr.toList &&
    firstB F) (flat pb N)

/-! ## A text for a packed program -/

/-- The operands of the text. -/
def im (w : Word) : Vspa.Machine.Src := .imm w.toNat
def rg (d : G) : Vspa.Machine.Src := .reg (gR d)
def ra (d : A) : Vspa.Machine.Src := .reg (aR d)

/-- The op of a text for an op of the backend. `at_`: the bundle at an address. -/
def encOp (at_ : Nat → Nat) (ks : List Ker) : Op → Option SOp
  | .mv d r => some (.mv (gR d) (rg r))
  | .mvi d v => some (.mv (gR d) (im v))
  | .toA d r => some (.mv (aR d) (rg r))
  | .fromA d r => some (.mv (gR d) (ra r))
  | .mvA d r => some (.mv (aR d) (ra r))
  | .mvLabel d t => some (.mv (gR d) (.imm t))
  | .mvSym d _ v => some (.mv (gR d) (im v))
  | .mvSymA d _ v => some (.mv (aR d) (im v))
  | .alu o d a b => some (.alu o (gR d) (rg a) (rg b))
  | .alui o d a v => some (.alu o (gR d) (rg a) (im v))
  | .aluT o d v => some (.alu o (gR d) (rg d) (im v))
  | .not d r => some (.not (gR d) (rg r))
  | .cmp a b => some (.cmp (rg a) (rg b))
  | .cmpLim a _ v off => some (.cmp (rg a) (im (v - BitVec.ofNat 32 off)))
  | .cmpi a v => some (.cmp (rg a) (im v))
  | .mvc c d r => some (.mvc c (gR d) (rg r))
  | .mvci c d v => some (.mvc c (gR d) (im v))
  | .btst a n => some (.btst (rg a) n)
  | .aluc c o d a b => some (.aluc c o (gR d) (rg a) (rg b))
  | .aluci c o d a v => some (.aluc c o (gR d) (rg a) (im v))
  | .addSp n => some (.addSp n)
  | .subSp n => some (.addSp (-(n : Int)))
  | .fromSp d => some (.fromSp (gR d))
  | .toSp r => some (.toSp (rg r))
  | .ld d b off => some (.ld .word (gR d) (.off (aR b) off))
  | .ldh d b off => some (.ld .half (gR d) (.off (aR b) off))
  | .ldhs d b off => some (.ld .halfS (gR d) (.off (aR b) off))
  | .ldSp d k => some (.ld .word (gR d) (.sp (-(k : Int))))
  | .ldhSp d k => some (.ld .half (gR d) (.sp (-(k : Int))))
  | .ldhsSp d k => some (.ld .halfS (gR d) (.sp (-(k : Int))))
  | .ldPost d b k => some (.ld .word (gR d) (.post (aR b) (.units k)))
  | .ldhPost d b k => some (.ld .half (gR d) (.post (aR b) (.units k)))
  | .ldhsPost d b k => some (.ld .halfS (gR d) (.post (aR b) (.units k)))
  | .st b off r => some (.st false (.off (aR b) off) (gR r))
  | .sth b off r => some (.st true (.off (aR b) off) (gR r))
  | .stSp k r => some (.st false (.sp (-(k : Int))) (gR r))
  | .stSpUp k r => some (.st false (.sp k) (gR r))
  | .stSpA k r => some (.st false (.sp (-(k : Int))) (aR r))
  | .sthSp k r => some (.st true (.sp (-(k : Int))) (gR r))
  | .stPost b k r => some (.st false (.post (aR b) (.units k)) (gR r))
  | .sthPost b k r => some (.st true (.post (aR b) (.units k)) (gR r))
  | .ldx d b i => some (.ld .word (gR d) (.idx (aR b) (gR i) 1))
  | .ldx2 d b i => some (.ld .word (gR d) (.idx (aR b) (gR i) 2))
  | .ldhx d b i => some (.ld .half (gR d) (.idx (aR b) (gR i) 1))
  | .ldhsx d b i => some (.ld .halfS (gR d) (.idx (aR b) (gR i) 1))
  | .sthx b i r => some (.st true (.idx (aR b) (gR i) 1) (gR r))
  | .stx2 b i r => some (.st false (.idx (aR b) (gR i) 2) (gR r))
  | .jmp t => some (.jmp none (.loc 0 (at_ t)))
  | .jmpc c t => some (.jmp (some c) (.loc 0 (at_ t)))
  | .jmpR r => some (.jmpR (gR r))
  | .jsrExt n => match ks.findIdx? fun k => decide (n = k.sym) with
    | some s => (ks[s]?.bind fun k => k.spec.labels.lookup k.spec.entry).map fun e => .jsr (.loc (s + 1) e)
    -- the scalar routines are the segments behind the kernels': `rattle_panic` (FullPanic.lean), `rattle_complete` (FullWake.lean)
    | none => some (.jsr (if n = Mir.panicSym then .loc (ks.length + 1) 0 else if n = completeSym then .loc (ks.length + 2) 0 else .ext ("_" ++ n)))
  | _ => none

/-- **A text that is the packed program**, with the entry label `name`. -/
def textOf (pb : PProg) (N : Nat) (ks : List Ker) (name : String) : Vspa.Machine.Full.Seg :=
  let F := flat pb N
  let at_ := fun t => F.findIdx fun r => Nat.beq r.1 t
  -- the loops: each ends at a `loopEnd`, which names its first bundle
  let lp := F.zipIdx.filterMap fun (r, i) => match r.2.getLast? with | some (.loopEnd t) => some (at_ t, i) | _ => none
  { p := { file := name, bundles := #[], labels := [(name, 0)], loopEnd := lp
           code := (F.zipIdx.map fun (r, i) => match r.2 with
             | [.rts] => [Instr.rts]
             | [.setLoop q] => [Instr.setLoop (rg q)]
             | _ => (if (lp.lookup i).isSome then [Instr.loopBegin] else []) ++
                 match r.2.getLast? with | some (.loopEnd _) => [Instr.loopEnd] | _ => []).toArray }
    ext := (F.map fun r => r.2.filterMap (encOp at_ ks)).toArray
    addr := (F.map (·.1)).toArray }

/-! ## It is sound -/

/-- The program of the text `sg` and the kernels `ks`, and more segments `tl` behind them. `Full.link` makes programs of
this form. -/
def progOf (sg : Vspa.Machine.Full.Seg) (I : Image) (ks : List Ker) (tl : List Vspa.Machine.Full.Seg := []) :
    Vspa.Machine.Full.Prog :=
  { segs := sg :: ((ks.map fun k => Vspa.Machine.Full.kernelSeg (I.prog k)) ++ tl) }

theorem sym_ne (k : Ker) : k.sym ≠ Mir.panicSym := k.sym_ne_of (by decide) (by decide)

def txtOf (pb : PProg) (N : Nat) (sg : Vspa.Machine.Full.Seg) (I : Image) (ks : List Ker) (tl : List Vspa.Machine.Full.Seg := []) : Txt where
  P := progOf sg I ks tl
  sg := sg
  n := (flat pb N).length
  ad i := ((flat pb N)[i]?.map (·.1)).getD N
  bun i := ((flat pb N)[i]?.map (·.2)).getD []
  pd i := pds (flat pb N) [] i

omit [Vspa.Backend.Own] in
theorem pds_succ : ∀ (l : List Row) (pd : List (G × Nat)) (i : Nat) (r : Row), l[i]? = some r →
    pds l pd (i + 1) = aft (pds l pd i) r.2
  | [], _, _, _, h => by simp at h
  | r :: l, pd, 0, r', h => by
    have : r = r' := by simpa using h
    subst this; cases l <;> rfl
  | r :: l, pd, i + 1, r', h => pds_succ l (aft pd r.2) i r' (by simpa using h)

/-- What `rowsB` says of the bundle `j + i`. -/
theorem rowsB_at {F : List Row} {rs : List G} {ks : List Ker} {lp : List (Nat × Nat)} : ∀ (l : List Row) (j : Nat) (cs : List (List Instr))
    (xs : List (List SOp)) (pd : List (G × Nat)), rowsB F rs ks lp j l cs xs pd = true → ∀ (i : Nat) (r : Row), l[i]? = some r →
    ∃ c x, cs[i]? = some c ∧ xs[i]? = some x ∧
      (if inB lp (j + i) then true else if allStraight r.2 then plainB (pds l pd i) r (l.drop (i + 1)) c x
        else ctlB F rs ks (pds l pd i) r (l.drop (i + 1)) c x && !inB lp (j + i + 1) && !inB lp (j + i + 2) || cntB lp (j + i) r (l.drop (i + 1)) (cs.drop i) x) = true
  | [], _, _, _, _, _, i, r, h => by simp at h
  | r0 :: l, _, [], _, _, h, _, _, _ => by cases h
  | r0 :: l, _, _ :: _, [], _, h, _, _, _ => by cases h
  | r0 :: l, j, c :: cs, x :: xs, pd, h, i, r, hi => by
    rw [rowsB, Bool.and_eq_true] at h
    cases i with
    | zero =>
      have : r0 = r := by simpa using hi
      subst this
      exact ⟨c, x, rfl, rfl, h.1⟩
    | succ i =>
      have := rowsB_at l (j + 1) cs xs _ h.2 i r (by simpa using hi)
      rw [show j + 1 + i = j + (i + 1) by omega] at this
      exact this

omit [Vspa.Backend.Own] in
theorem marksB_ok {x y : Bool} {c : List Instr} (h : marksB x y c = true) : c = marks x y := by
  unfold marksB at h
  split at h <;> first | rfl | cases h

omit [Vspa.Backend.Own] in
/-- What `bodyB` says of the bundle `j` behind the first. -/
theorem bodyB_at {t : Nat} : ∀ (k : Nat) (fst : Bool) (l : List Row) (cs : List (List Instr)) (xs : List (List SOp)) (pd : List (G × Nat)),
    bodyB t k fst l cs xs pd = true → ∀ j, j ≤ k → ∃ r c x bs, l[j]? = some r ∧ cs[j]? = some c ∧ xs[j]? = some x ∧
      c = marks (fst && j == 0) (j == k) ∧ r.2 = bs ++ (if j = k then [.loopEnd t] else []) ∧
      bodyB1 (pds l pd j) bs (l.drop (j + 1)) x = true ∧ (j = k → aft (pds l pd j) r.2 = [])
  | _, _, [], _, _, _, h, _, _ => by unfold bodyB at h; split at h <;> simp_all
  | _, _, _ :: _, [], _, _, h, _, _ => by unfold bodyB at h; split at h <;> simp_all
  | _, _, _ :: _, _ :: _, [], _, h, _, _ => by unfold bodyB at h; split at h <;> simp_all
  | 0, fst, r :: l, c :: cs, x :: xs, pd, h, j, hj => by
    obtain rfl : j = 0 := by omega
    simp only [bodyB, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨r, c, x, r.2.dropLast, rfl, rfl, rfl, ?_, ?_, h3, fun _ => h4⟩
    · rw [marksB_ok h1]; simp
    · split at h2
      · next t' ht =>
        obtain ⟨hne, e⟩ := List.getLast?_eq_some_iff.mp ht
        have : t' = t := Nat.eq_of_beq_eq_true h2
        subst this
        rw [e]; simp
      · cases h2
  | k + 1, fst, r :: l, c :: cs, x :: xs, pd, h, j, hj => by
    simp only [bodyB, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    cases j with
    | zero =>
      refine ⟨r, c, x, r.2, rfl, rfl, rfl, ?_, by simp, h2, fun h => by omega⟩
      rw [marksB_ok h1]; simp
    | succ j =>
      obtain ⟨r', c', x', bs, a1, a2, a3, a4, a5, a6, a7⟩ := bodyB_at k false l cs xs _ h3 j (by omega)
      refine ⟨r', c', x', bs, by simpa using a1, by simpa using a2, by simpa using a3, ?_, ?_, a6, fun h => a7 (by omega)⟩
      · rw [a4]; simp
      · rw [a5]; simp

omit [Vspa.Backend.Own] in
theorem lookup_mem {l : List (Nat × Nat)} {x y : Nat} (h : l.lookup x = some y) : (x, y) ∈ l := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    rw [List.lookup_cons] at h
    split at h
    · next e => injection h with h; subst h; rw [show x = a by simpa using e]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

omit [Vspa.Backend.Own] in
theorem pds_drop : ∀ (l : List Row) (pd : List (G × Nat)) (b i : Nat), b < l.length → pds (l.drop b) (pds l pd b) i = pds l pd (b + i)
  | [], _, _, _, h => by simp at h
  | r :: l, pd, 0, i, _ => by simp [pds]
  | r :: l, pd, b + 1, i, h => by
    rw [show b + 1 + i = (b + i) + 1 by omega]
    exact pds_drop l (aft pd r.2) b i (by simpa using h)

omit [Vspa.Backend.Own] in
theorem nextB_at {pb : PProg} {N : Nat} : ∀ (l : List Row), nextB pb N l = true → ∀ (i : Nat) (r : Row), l[i]? = some r →
    pb.next r.1 = (l[i + 1]?.map (·.1)).getD N
  | [], _, i, r, h => by simp at h
  | [r0], h, i, r, hi => by
    cases i with
    | zero => have : r0 = r := by simpa using hi
              subst this; exact Nat.eq_of_beq_eq_true h
    | succ i => simp at hi
  | r0 :: r1 :: l, h, i, r, hi => by
    rw [nextB, Bool.and_eq_true] at h
    cases i with
    | zero => have : r0 = r := by simpa using hi
              subst this; exact Nat.eq_of_beq_eq_true h.1
    | succ i => simpa using nextB_at (r1 :: l) h.2 i r (by simpa using hi)

omit [Vspa.Backend.Own] in
theorem addrB_at : ∀ (l : List Row) (as : List Nat), addrB l as = true → ∀ (i : Nat) (r : Row), l[i]? = some r → as[i]? = some r.1
  | [], _, _, i, r, h => by simp at h
  | r0 :: l, [], h, _, _, _ => by cases h
  | r0 :: l, a :: as, h, i, r, hi => by
    rw [addrB, Bool.and_eq_true] at h
    cases i with
    | zero => have : r0 = r := by simpa using hi
              subst this; simp [Nat.eq_of_beq_eq_true h.1]
    | succ i => simpa using addrB_at l as h.2 i r (by simpa using hi)

omit [Vspa.Backend.Own] in
theorem flat_mem {pb : PProg} {N x : Nat} {ops : List Op} (h : (x, ops) ∈ flat pb N) :
    x < N ∧ ∃ b, pb.bundle x = some b ∧ b.filter notNop = ops := by
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.mp h
  cases hb : pb.bundle y with
  | none => rw [hb] at e; cases e
  | some b =>
    rw [hb] at e
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨List.mem_range.mp hy, b, hb, rfl⟩

omit [Vspa.Backend.Own] in
theorem flat_sorted (pb : PProg) (N : Nat) : (flat pb N).Pairwise fun a b => a.1 < b.1 := by
  unfold flat
  rw [List.pairwise_filterMap]
  refine List.pairwise_lt_range.imp ?_
  intro a b hab x hx y hy
  cases ha : pb.bundle a with
  | none => rw [ha] at hx; cases hx
  | some => cases hb : pb.bundle b with
    | none => rw [hb] at hy; cases hy
    | some => rw [ha] at hx; rw [hb] at hy; cases hx; cases hy; exact hab

omit [Vspa.Backend.Own] in
theorem idxOf_sorted : ∀ (l : List Row) (as : List Nat), (l.Pairwise fun a b => a.1 < b.1) → addrB l as = true →
    ∀ (i : Nat) (r : Row), l[i]? = some r → as.idxOf? r.1 = some i
  | [], _, _, _, i, r, h => by simp at h
  | r0 :: l, [], _, h, _, _, _ => by cases h
  | r0 :: l, a :: as, hp, h, i, r, hi => by
    rw [addrB, Bool.and_eq_true] at h
    have ha : r0.1 = a := Nat.eq_of_beq_eq_true h.1
    rw [List.idxOf?_cons]
    cases i with
    | zero => have : r0 = r := by simpa using hi
              subst this; simp [ha]
    | succ i =>
      have hi : l[i]? = some r := by simpa using hi
      have hlt := (List.pairwise_cons.mp hp).1 r (List.mem_of_getElem? hi)
      rw [if_neg (by simp; omega), idxOf_sorted l as (List.pairwise_cons.mp hp).2 h.2 i r hi]; rfl

omit [Vspa.Backend.Own] in
theorem idxOf_toList (A : Array Nat) (x : Nat) : A.idxOf? x = A.toList.idxOf? x := by
  obtain ⟨l⟩ := A; simp

omit [Vspa.Backend.Own] in
theorem calm_ok {w : List G} {o : Option Row} (h : calm w o = true) (r : G) (hr : (o.map (·.2)).getD [] = [.jmpR r]) :
    r ∉ w := by
  rcases o with _ | ⟨a, b⟩
  · cases hr
  · have : b = [.jmpR r] := hr
    subst this
    simpa [calm] using h

omit [Vspa.Backend.Own] in
theorem allStraight_ok {b : List Op} (h : allStraight b = true) : ∀ op ∈ b, straight op = true := List.all_eq_true.mp h

omit [Vspa.Backend.Own] in
theorem jmpRegs_mem {F : List Row} {j : Nat} {r : G} (h : (F[j]?.map (·.2)).getD [] = [.jmpR r]) : r ∈ jmpRegs F := by
  cases hj : F[j]? with
  | none => rw [hj] at h; cases h
  | some x =>
    obtain ⟨a, b⟩ := x
    rw [hj] at h
    have : b = [.jmpR r] := h
    subst this
    exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hj, rfl⟩

theorem textOk_still {pb : PProg} {N : Nat} {ks : List Ker} {sg : Vspa.Machine.Full.Seg} (h : textOk pb N ks sg = true) : Vspa.Machine.Full.still sg.p = true := by
  unfold textOk at h
  simp only [Bool.and_eq_true] at h
  exact Vspa.Machine.Full.still_of h.1.1.1.1.1

theorem textOk_img {pb : PProg} {N : Nat} {ks : List Ker} {sg : Vspa.Machine.Full.Seg} (h : textOk pb N ks sg = true)
    (hN : ∀ x, N ≤ x → pb.bundle x = none) (I : Image) (tl : List Vspa.Machine.Full.Seg := []) : Img (txtOf pb N sg I ks tl) pb I := by
  unfold textOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, h1⟩, h0⟩, h2⟩, h3⟩, -⟩ := h
  have get : ∀ i, i < (flat pb N).length → ∃ r, (flat pb N)[i]? = some r := fun i hi => ⟨_, List.getElem?_eq_getElem hi⟩
  have lt : ∀ {i : Nat} {r : Row}, (flat pb N)[i]? = some r → i < (flat pb N).length := fun h => (List.getElem?_eq_some_iff.mp h).1
  have adE : ∀ {i : Nat} {r : Row}, (flat pb N)[i]? = some r → (txtOf pb N sg I ks tl).ad i = r.1 := fun h => by
    unfold txtOf; simp only [h]; rfl
  have bunE : ∀ {i : Nat} {r : Row}, (flat pb N)[i]? = some r → (txtOf pb N sg I ks tl).bun i = r.2 := fun h => by
    unfold txtOf; simp only [h]; rfl
  have pdE : ∀ {i : Nat} {r : Row}, (flat pb N)[i]? = some r → (txtOf pb N sg I ks tl).pd (i + 1) = aft ((txtOf pb N sg I ks tl).pd i) r.2 :=
    fun h => pds_succ _ _ _ _ h
  have head : ∀ i, ((flat pb N).drop (i + 1)).head? = (flat pb N)[i + 1]? := fun i => List.head?_drop
  have plain : ∀ i r, (flat pb N)[i]? = some r → inB sg.p.loopEnd i = false → allStraight r.2 = true → (txtOf pb N sg I ks tl).Plain i := by
    intro i r hi hin hs
    obtain ⟨c, x, hc, hx, hb⟩ := rowsB_at _ _ _ _ _ h1 i r hi
    rw [Nat.zero_add, hin, if_neg (by simp), if_pos hs] at hb
    simp only [plainB, Bool.and_eq_true, List.isEmpty_iff] at hb
    obtain ⟨⟨⟨rfl, b2⟩, b3⟩, b4⟩ := hb
    refine ⟨lt hi, by rw [bunE hi]; exact allStraight_ok hs, ?_, ?_, by rw [bunE hi]; exact b3, ?_⟩
    · show sg.p.code[i]? = _; rw [← hc, Array.getElem?_toList]
    · rw [bunE hi]
      show matchL _ (sg.ext[i]?.getD []) = true
      rw [← Array.getElem?_toList, hx]; exact b2
    · intro q _ hq
      rw [bunE hi]
      rw [head] at b4
      exact calm_ok b4 q hq
  have to : ∀ {i j t : Nat} {w : List G}, toB (flat pb N) w j t = true →
      w = wrOf ((txtOf pb N sg I ks tl).pd (i + 2)) ((txtOf pb N sg I ks tl).bun (i + 2)) →
      j < (txtOf pb N sg I ks tl).n ∧ (txtOf pb N sg I ks tl).ad j = t ∧ (txtOf pb N sg I ks tl).To i j := by
    intro i j t w hb hw
    unfold toB at hb
    cases hj : (flat pb N)[j]? with
    | none => rw [hj] at hb; cases hb
    | some r =>
      rw [hj] at hb
      simp only [Bool.and_eq_true] at hb
      refine ⟨lt hj, by rw [adE hj]; exact Nat.eq_of_beq_eq_true hb.1, fun q hq => ?_⟩
      rw [← hw]; refine calm_ok hb.2 q ?_
      rw [bunE hj] at hq; exact hq
  have loop : ∀ b e, (b, e) ∈ sg.p.loopEnd → (txtOf pb N sg I ks tl).Loop b e := by
    intro b e hm
    have h := List.all_eq_true.mp h0 _ hm
    unfold loopB at h
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
    obtain ⟨⟨k1, k2⟩, k3⟩ := h
    split at k3
    rotate_left
    · cases k3
    next r l hr =>
    have hb : (flat pb N)[b]? = some r := by rw [← List.head?_drop, hr]; rfl
    rw [← hr] at k3
    have A := bodyB_at _ _ _ _ _ _ k3
    refine ⟨k1, k2, ?_, ?_, ?_⟩
    · obtain ⟨r', _, _, _, a1, -⟩ := A (e - b) (Nat.le_refl _)
      rw [List.getElem?_drop, show b + (e - b) = e by omega] at a1
      exact lt a1
    · intro i lo hi
      obtain ⟨r', c, x, bs, a1, a2, a3, a4, a5, a6, a7⟩ := A (i - b) (by omega)
      rw [List.getElem?_drop, show b + (i - b) = i by omega] at a1 a2 a3
      rw [pds_drop _ _ _ _ (lt hb), show b + (i - b) = i by omega] at a6
      simp only [bodyB1, Bool.and_eq_true] at a6
      obtain ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩ := a6
      have x1 : (i - b == 0) = (i == b) := by rw [Bool.eq_iff_iff]; simp; omega
      have x2 : (i - b == e - b) = (i == e) := by rw [Bool.eq_iff_iff]; simp; omega
      have x3 : (i - b = e - b) = (i = e) := by apply propext; omega
      refine ⟨bs, ?_, allStraight_ok s1, ?_, ?_, s3, ?_⟩
      · rw [bunE a1, a5, adE hb]; simp only [x3]
      · show sg.p.code[i]? = _
        rw [← Array.getElem?_toList, a2, a4, x1, x2, Bool.true_and]
      · show matchL _ (sg.ext[i]?.getD []) = true
        rw [← Array.getElem?_toList, a3]; exact s2
      · intro q _ hq
        rw [List.drop_drop, List.head?_drop, show b + (i - b + 1) = i + 1 by omega] at s4
        exact calm_ok s4 q hq
    · obtain ⟨r', _, _, _, a1, _, _, _, _, _, a7⟩ := A (e - b) (Nat.le_refl _)
      rw [List.getElem?_drop, show b + (e - b) = e by omega] at a1
      have a7 := a7 rfl
      rw [pds_drop _ _ _ _ (lt hb), show b + (e - b) = e by omega] at a7
      rw [bunE a1]; exact a7
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨r, hr⟩ := get i hi
    obtain ⟨-, b, hb, hf⟩ := flat_mem (List.mem_of_getElem? hr)
    exact ⟨b, by rw [adE hr]; exact hb, by rw [bunE hr]; exact hf⟩
  · intro x b hb
    have hx : x < N := Nat.lt_of_not_le fun hc => by rw [hN x hc] at hb; cases hb
    have hm : (x, b.filter notNop) ∈ flat pb N :=
      List.mem_filterMap.mpr ⟨x, List.mem_range.mpr hx, by rw [hb]; rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    exact ⟨i, lt hi, adE hi⟩
  · show pb.bundle (((flat pb N)[(flat pb N).length]?.map (·.1)).getD N) = none
    rw [List.getElem?_eq_none (Nat.le_refl _)]; exact hN _ (Nat.le_refl _)
  · intro i j hi hj e
    obtain ⟨r, hr⟩ := get i hi
    obtain ⟨q, hq⟩ := get j hj
    rw [adE hr, adE hq] at e
    have a := idxOf_sorted _ _ (flat_sorted pb N) h3 i r hr
    have b := idxOf_sorted _ _ (flat_sorted pb N) h3 j q hq
    rw [e, b] at a; injection a with a; exact a.symm
  · intro i hi
    obtain ⟨r, hr⟩ := get i hi
    rw [adE hr]; exact nextB_at _ h2 i r hr
  · intro i hi
    obtain ⟨r, hr⟩ := get i hi
    rw [adE hr]
    have a := idxOf_sorted _ _ (flat_sorted pb N) h3 i r hr
    have a' : sg.addr.idxOf? r.1 = some i := (idxOf_toList _ _).trans a
    show ((sg :: _).zipIdx.findSome? _) = _
    rw [List.zipIdx_cons, List.findSome?_cons]
    simp only [a', Option.map_some]
  · intro i hi x hx
    obtain ⟨r, hr⟩ := get i (by have : i + 1 < (flat pb N).length := hi; omega)
    rw [pdE hr]; rw [bunE hr] at hx; exact hx
  · intro i hi
    obtain ⟨r, hr⟩ := get i hi
    cases hin : inB sg.p.loopEnd i with
    | true =>
      obtain ⟨⟨b, e⟩, hm, hbe⟩ := List.any_eq_true.mp hin
      simp only [Bool.and_eq_true, Nat.ble_eq] at hbe
      exact .inr (.inr ⟨b, e, loop b e hm, hbe.1, hbe.2⟩)
    | false =>
    by_cases hs : allStraight r.2 = true
    · exact .inl (.inl (plain i r hr hin hs))
    · obtain ⟨c, x, hc, hx, hb⟩ := rowsB_at _ _ _ _ _ h1 i r hr
      rw [Nat.zero_add, hin, if_neg (by simp), if_neg hs, Bool.or_eq_true] at hb
      rcases hb with hb | hb
      rotate_left
      · refine .inr (.inl ?_)
        unfold cntB at hb
        split at hb
        · next q a l' c0 cs' ho hl hcs =>
          simp only [Bool.and_eq_true, List.isEmpty_iff] at hb
          simp only [Bool.not_eq_true', Option.isSome_iff_exists] at hb
          obtain ⟨⟨⟨b1, b2⟩, b3⟩, e, b4⟩ := hb
          have g1 : (flat pb N)[i + 1]? = some (a, []) := by rw [← List.head?_drop, hl]; rfl
          have hcc : c = c0 := by
            have : (sg.p.code.toList.drop i)[0]? = some c0 := by rw [hcs]; rfl
            rw [List.getElem?_drop, Nat.add_zero, hc] at this
            injection this
          subst hcc b2
          split at b1
          · next q' =>
            have b1 := of_decide_eq_true b1
            subst b1
            refine ⟨q, by rw [bunE hr, ho], ?_, ?_, plain _ _ g1 b3 rfl, bunE g1, e, loop _ _ (lookup_mem b4)⟩
            · show sg.p.code[i]? = _; rw [← Array.getElem?_toList]; exact hc
            · show sg.ext[i]?.getD [] = _; rw [← Array.getElem?_toList, hx]; rfl
          · cases b1
        · cases hb
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
      obtain ⟨⟨hb, n1⟩, n2⟩ := hb
      refine .inl (.inr ?_)
      unfold ctlB at hb
      split at hb
      · next op r1 r2 l' ho hl =>
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hb
        obtain ⟨⟨⟨s1, s2⟩, hla⟩, hj⟩ := hb
        have g1 : (flat pb N)[i + 1]? = some r1 := by
          rw [← List.head?_drop, hl]; rfl
        have g2 : (flat pb N)[i + 2]? = some r2 := by
          have : ((flat pb N).drop (i + 1))[1]? = some r2 := by rw [hl]; rfl
          rwa [List.getElem?_drop] at this
        have p2 : (txtOf pb N sg I ks tl).pd (i + 2) = aft (aft (pds (flat pb N) [] i) r.2) r1.2 := by
          rw [pdE g1, pdE hr]; rfl
        have hcd : (txtOf pb N sg I ks tl).sg.p.code[i]? = some c := by
          show sg.p.code[i]? = _; rw [← hc, Array.getElem?_toList]
        have hxt : (txtOf pb N sg I ks tl).sg.ext[i]?.getD [] = x := by
          show sg.ext[i]?.getD [] = _; rw [← Array.getElem?_toList, hx]; rfl
        have hw : wrOf (aft (aft (pds (flat pb N) [] i) r.2) r1.2) r2.2 =
            wrOf ((txtOf pb N sg I ks tl).pd (i + 2)) ((txtOf pb N sg I ks tl).bun (i + 2)) := by rw [p2, bunE g2]
        refine ⟨op, by rw [bunE hr, ho], plain _ _ g1 n1 s1, plain _ _ g2 n2 s2, by rw [p2, bunE g2]; exact hla, ?_⟩
        unfold jumpB at hj
        split at hj
        · simp only [Bool.and_eq_true, List.isEmpty_iff] at hj
          obtain ⟨rfl, hj⟩ := hj
          split at hj
          · obtain ⟨a, b, c⟩ := to hj hw
            exact .jmp a b hcd hxt c
          · cases hj
        · simp only [Bool.and_eq_true, List.isEmpty_iff] at hj
          obtain ⟨rfl, hj⟩ := hj
          split at hj
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
            obtain ⟨rfl, hj⟩ := hj
            obtain ⟨a, b, c⟩ := to hj hw
            exact .jmpc a b hcd hxt c
          · cases hj
        · simp only [Bool.and_eq_true, List.isEmpty_iff] at hj
          obtain ⟨rfl, hj⟩ := hj
          split at hj
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
            obtain ⟨rfl, hj⟩ := hj
            refine .jmpR hcd hxt fun j _ q hq => ?_
            rw [← hw]
            simpa using List.all_eq_true.mp hj q (jmpRegs_mem hq)
          · cases hj
        · simp only [Bool.and_eq_true, List.isEmpty_iff] at hj
          obtain ⟨hj, rfl⟩ := hj
          split at hj
          · exact .rts hcd hxt
          · cases hj
        · simp only [Bool.and_eq_true, List.isEmpty_iff] at hj
          obtain ⟨rfl, hj⟩ := hj
          split at hj
          · next s e =>
            split at hj
            · next k hk =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
              obtain ⟨⟨rfl, he⟩, hj⟩ := hj
              rw [hl] at hj
              split at hj
              · next a1 a2 a3 b l3 e3 =>
                injection e3 with e4 e5
                injection e5 with e6 e7
                subst e4 e6 e7
                have g3 : (flat pb N)[i + 3]? = some (a3, b) := by
                  have : ((flat pb N).drop (i + 1))[2]? = some (a3, b) := by rw [hl]; rfl
                  rwa [List.getElem?_drop] at this
                refine .call (k := k) hcd hxt ?_ ?_ (bunE g1) (bunE g2) (lt g3) fun q hq => ?_
                · show (sg :: _)[s + 1]? = _
                  rw [List.getElem?_cons_succ, List.getElem?_append_left (by
                    rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp hk).1), List.getElem?_map, hk]; rfl
                · have := I.ok k
                  rw [show (I.prog k).labels = k.spec.labels from congrArg (fun x => x.2.1) this]; exact he
                · rw [bunE g3] at hq
                  have : b = [.jmpR q] := hq
                  subst this; cases hj
              · cases hj
            · refine .other fun k => ?_
              have := List.all_eq_true.mp hj k (Ker.mem_all k)
              simpa using this
          · simp only [Bool.and_eq_true] at hj
            refine .other fun k => ?_
            have := List.all_eq_true.mp hj.2 k (Ker.mem_all k)
            simpa using this
          · cases hj
        · cases hj
      · cases hb

/-! ## The theorem on the text alone -/

/-- **The state at C's call**, for the program at `sg`'s first bundle: no scalar state but `Full.St`. -/
structure Called (F : FSt) : Prop where
  core : Core F.m
  sload : F.m.sload = []
  inflight : F.m.inflight = []
  mjump : F.m.jump = none
  mhalted : F.m.halted = false
  flagsP : F.flagsP = none
  rs : F.rs = []
  jump : F.jump = none
  out : F.out = none
  halted : F.halted = false
  below : 1 ≤ F.below
  depth : F.below < 16

omit [Vspa.Backend.Own] in
/-- After a reset the kernels' premises hold, whatever the registers, `sp` and memory are; the control
registers are not yet as code needs them. -/
theorem reset_rest {a g : Array Word} (ha : a.size = 20) (hg : g.size = 12) (dmem : Std.HashMap Nat Word) (sp : Word) :
    Fresh (Vspa.Machine.Full.reset a g dmem sp).m ∧ AuReady (Vspa.Machine.Full.reset a g dmem sp).m ∧
      (Vspa.Machine.Full.reset a g dmem sp).m.cregD 22 = 1 ∧ (Vspa.Machine.Full.reset a g dmem sp).m.cregD 4 = 0 := by
  refine ⟨⟨ha, hg, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [Vspa.Machine.Full.reset], by simp [Vspa.Machine.Full.reset]⟩,
    ⟨.inl rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · show (({} : Std.HashMap Nat Nat).insert 22 1).getD 22 0 = 1; rw [Std.HashMap.getD_insert]; rfl
  · show (({} : Std.HashMap Nat Nat).insert 22 1).getD 4 0 = 0; rw [Std.HashMap.getD_insert]; simp

/-- The scalar machine's state for `F`, at the op 0. The return addresses are `N`, outside the program. -/
def scalarOf (N : Nat) (F : FSt) : Backend.St where
  g i := F.m.g[i.val]!
  a i := F.m.a[i.val]!
  mem := Vspa.Machine.Full.halfAt F.m
  flags := F.flags
  sp := F.sp
  rs := List.replicate F.below N

omit [Vspa.Backend.Own] in
theorem half_two (x : Word) : x.extractLsb' 16 16 ++ x.extractLsb' 0 16 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  split
  · rw [BitVec.getLsbD_extractLsb']; simp [*]
  · rw [BitVec.getLsbD_extractLsb', show 16 + (i - 16) = i by omega]
    simp; omega

omit [Vspa.Backend.Own] in
theorem scalarOf_match {F : FSt} (h : Called F) (N : Nat) : Match (scalarOf N F) F where
  regs := ⟨h.core.a_size, h.core.g_size, fun _ => rfl, fun _ => rfl, fun w => by
    rw [readWord_two]
    unfold scalarOf
    dsimp only
    unfold Vspa.Machine.Full.halfAt
    rw [if_neg (by omega), if_pos (by omega), show (2 * w + 1) / 2 = w by omega, show 2 * w / 2 = w by omega, half_two]⟩
  pend := ⟨fun x hx => (nomatch hx), h.sload⟩
  flying l hl := by rw [h.inflight] at hl; cases hl
  sp := rfl
  flags := rfl
  flagsP := h.flagsP

/-- The scalar state and the machine at C's call. -/
theorem called_at {pb : PProg} {N : Nat} {ks : List Ker} {sg : Vspa.Machine.Full.Seg} (hT : textOk pb N ks sg = true) (I : Image) (tl : List Vspa.Machine.Full.Seg)
    (F : FSt) (h : Called F) :
    At (txtOf pb N sg I ks tl) (N :: List.replicate (F.below - 1) N) { F with seg := 0, m := { F.m with pc := 0 } } (scalarOf N F) 0 ∧
      Idle (N :: List.replicate (F.below - 1) N) { F with seg := 0, m := { F.m with pc := 0 } } (scalarOf N F) := by
  obtain ⟨r0, hr0, e0, c0⟩ : ∃ r, (flat pb N)[0]? = some r ∧ r.1 = 0 ∧ calm (List.finRange 12) (some r) = true := by
    unfold textOk at hT
    simp only [Bool.and_eq_true] at hT
    have h0 := hT.2
    cases hh : (flat pb N) with
    | nil => rw [hh] at h0; cases h0
    | cons r l =>
      rw [hh, firstB, Bool.and_eq_true] at h0
      exact ⟨r, rfl, Nat.eq_of_beq_eq_true h0.1, h0.2⟩
  have hbase : (scalarOf N F).rs = N :: List.replicate (F.below - 1) N := by
    show List.replicate F.below N = _
    rw [← List.replicate_succ]; congr 1; have := h.below; omega
  let F0 : FSt := { F with seg := 0, m := { F.m with pc := 0 } }
  have m0 : Match (scalarOf N F) F0 := (scalarOf_match h N).ctl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have a0 : At (txtOf pb N sg I ks tl) (N :: List.replicate (F.below - 1) N) F0 (scalarOf N F) 0 := {
    lt := (List.getElem?_eq_some_iff.mp hr0).1
    seg := rfl, pc := rfl
    spc := by show 0 = ((flat pb N)[0]?.map (·.1)).getD N; rw [hr0]; exact e0.symm
    trap := rfl, data := m0, core := (h.core.pc 0 F.m.halted).nl, out := h.out, halted := h.halted, mhalted := h.mhalted
    below := by show F.below = _; have := h.below; simp; omega
    rs := h.rs
    among := fun x hx => (nomatch hx)
    early := fun r hr => by
      refine absurd (List.mem_finRange r) (calm_ok c0 r ?_)
      rw [← hr0]; exact hr }
  have w0 : Idle (N :: List.replicate (F.below - 1) N) F0 (scalarOf N F) := ⟨rfl, h.jump, h.mjump, hbase, rfl, h.core.loops⟩
  exact ⟨a0, w0⟩

/-- From C's call of the text to its return, for whatever `G` proves of the run between the two. -/
theorem run_from {pb : PProg} {N : Nat} {ks : List Ker} {sg : Vspa.Machine.Full.Seg} (hT : textOk pb N ks sg = true) (I : Image) (tl : List Vspa.Machine.Full.Seg)
    (F : FSt) (h : Called F) {V : FSt → Prop} (Post : Backend.St → Prop) {name : String} (hn : sg.p.labels.lookup name = some 0)
    (G : (scalarOf N F).rs = N :: List.replicate (F.below - 1) N →
      At (txtOf pb N sg I ks tl) (N :: List.replicate (F.below - 1) N) { F with seg := 0, m := { F.m with pc := 0 } } (scalarOf N F) 0 →
      Idle (N :: List.replicate (F.below - 1) N) { F with seg := 0, m := { F.m with pc := 0 } } (scalarOf N F) →
      ∃ t F', Through (progOf sg I ks tl) V { F with seg := 0, m := { F.m with pc := 0 } } F' ∧
        Fin N (List.replicate (F.below - 1) N) F' t ∧ Post t) :
    ∃ F' t n, (∀ fuel, n ≤ fuel → Vspa.Machine.Full.run (progOf sg I ks tl) name F fuel = .ok F') ∧
      Through (progOf sg I ks tl) V { F with seg := 0, m := { F.m with pc := 0 } } F' ∧ Fin N (List.replicate (F.below - 1) N) F' t ∧ Post t := by
  have hbase : (scalarOf N F).rs = N :: List.replicate (F.below - 1) N := by
    show List.replicate F.below N = _
    rw [← List.replicate_succ]; congr 1; have := h.below; omega
  obtain ⟨a0, w0⟩ := called_at hT I tl F h
  obtain ⟨t, F', r, f, p⟩ := G hbase a0 w0
  obtain ⟨n, hn'⟩ := r.reach.fuel f.halted f.core.fault
  refine ⟨F', t, n + 1, fun fuel hf => ?_, r, f, p⟩
  have e : (progOf sg I ks tl).entry name = some (0, 0) := by
    show ((sg :: _).zipIdx.findSome? _) = _
    rw [List.zipIdx_cons, List.findSome?_cons]
    simp only [hn, Option.map_some]
  have := hn' (fuel - (n + 1))
  rw [show n + 1 + (fuel - (n + 1)) = fuel by omega] at this
  unfold Vspa.Machine.Full.run; rw [e]; exact this

end Vspa.Pack.FullRun
