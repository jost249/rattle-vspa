/-
Running a routine on an AU pipeline the caller left behind (docs/PROOFS.md, "Stale AU records").

A routine's first `rmad`, `wr` and `ld.<Rmode>` run before its own records exist and read the
caller's: the newest snapshot of each port, the newest V record, the data register. Their values
only reach VRA registers that the routine overwrites before it reads them, but `cbv` cannot run
the code that picks them: `newestSnap` and `find?` over a symbolic list, a `match` on a symbolic
`Prec` or `Option`. The lemmas here restate those three steps so that the choice stays inside
the data:

* `auOp_rmad`: an `rmad` never fails; its sources (`auSrc`), lanes, `Vprec` and notes are terms.
* `doWr_straight`: `wr.straight` fails only on a `cmad` record; the written register is a word
  function of the record, whatever its `Vprec`.
* `ldR_normal`: `ld.normal` writes the data register's line or, without one, an unknown line.

They are equations about the machine as it is, proved from its definitions. A prologue proof
turns them on with `attribute [local cbv_eval]`, for the bundles that read the caller's records
only (`CopyFree.lean`), and makes the functions of those records `cbv_opaque` there; the loop-body
lemmas do not use them.
-/
import VspaModel.Proofs.Ror

namespace Vspa.Proofs

open Vspa Vspa.Machine
open Vspa.Arith.Lane (Prec rmad wrConv)

/-! ## `rmad` -/

/-- The source `rmad` reads from a port with snapshot list `l`: its newest snapshot at least two
bundles old, or the dummy source. -/
def auSrc (l : List Snap) (vp : Prec) : Snap :=
  match newestSnap l with
  | some sn => sn
  | none => ⟨0, zeroLanes, Array.replicate nLanes true, vp⟩

/-- The lanes of `rmad` on sources `a b c`. -/
def auLanes (a b c : Snap) : Lanes :=
  (List.range nLanes).toArray.map fun i => rmad a.v[i]! b.v[i]! c.v[i]!

def auFlags (a b c : Snap) : Array Bool :=
  (List.range nLanes).toArray.map fun i => a.u[i]! || b.u[i]! || c.u[i]!

/-- The `Vprec` of the newest of the sources `a b c`. -/
def auVp (a b c : Snap) : Prec :=
  let srcs := (((#[] : Array Snap).push a).push b).push c
  (srcs.foldl (fun (x : Snap) sn => if sn.age ≤ x.age then sn else x) srcs[0]!).vprec

def auMsg (pc p : Nat) : String :=
  s!"pc {pc}: AU op without an rd on S{p} ≥ 2 bundles earlier (unknown source)"

def auNotes (l0 l1 l2 : List Snap) (vp : Prec) (pc : Nat) : Array String :=
  (((#[] : Array String) ++ (if (newestSnap l0).isNone then #[auMsg pc 0] else #[])) ++
    (if (newestSnap l1).isNone then #[auMsg pc 1] else #[]) ++
    (if (newestSnap l2).isNone then #[auMsg pc 2] else #[])) ++
  (if auVp (auSrc l0 vp) (auSrc l1 vp) (auSrc l2 vp) != vp then
    #[s!"pc {pc}: a set.prec changes Vprec between the rd and the op"]
   else #[])

/-- `notes ++ auNotes …`. `Array.append` loops over its second argument, which `cbv` cannot do
for a symbolic array; this keeps the append one atom (`append_auNotes`). -/
def auNotesApp (notes : Array String) (l0 l1 l2 : List Snap) (vp : Prec) (pc : Nat) : Array String :=
  notes ++ auNotes l0 l1 l2 vp pc

theorem append_auNotes (notes : Array String) (l0 l1 l2 : List Snap) (vp : Prec) (pc : Nat) :
    notes ++ auNotes l0 l1 l2 vp pc = auNotesApp notes l0 l1 l2 vp pc := rfl

/-- What `rmad` returns at bundle `pc` from the snapshot lists `l0 l1 l2` and `Vprec` `vp`
(`auOp_rmad`). The arguments are the state's fields, so `cbv` evaluates them before it reaches
the functions that are opaque to it. -/
def auOpRmad (l0 l1 l2 : List Snap) (vp : Prec) (pc : Nat) : M (OpRes × Array String) :=
  .ok (⟨0, auLanes (auSrc l0 vp) (auSrc l1 vp) (auSrc l2 vp), .real, auVp (auSrc l0 vp) (auSrc l1 vp) (auSrc l2 vp),
      pc, auFlags (auSrc l0 vp) (auSrc l1 vp) (auSrc l2 vp)⟩, auNotes l0 l1 l2 vp pc)

theorem auOp_rmad (s : St) (pc : Nat) :
    auOp s .rmad pc = auOpRmad s.snaps[0]! s.snaps[1]! s.snaps[2]! s.vPrec pc := by
  unfold auOp auOpRmad auNotes auVp auSrc auLanes auFlags
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', show ([:3] : Std.Legacy.Range).size = 3 from rfl,
    show List.range' 0 3 1 = [0, 1, 2] from rfl, List.forIn_cons, List.forIn_nil]
  cases h0 : newestSnap s.snaps[0]! <;> cases h1 : newestSnap s.snaps[1]! <;>
    cases h2 : newestSnap s.snaps[2]! <;>
    simp only [Option.isNone_none, Option.isNone_some, pure_bind, if_true, if_false,
      Bool.false_eq_true, Array.empty_append] <;>
    split <;> rfl

/-! ## Writing one VRA register as a map -/

/-- `v` with the entries `i` of block `R` (blocks of `B` entries) below `k` replaced by `f`. -/
def blockMap {α : Type} [Inhabited α] (v : Array α) (B R k : Nat) (f : Nat → α) : Array α :=
  ((List.range v.size).map fun i => if i / B = R ∧ i % B < k then f (i % B) else v[i]!).toArray

theorem blockMap_size {α : Type} [Inhabited α] (v : Array α) (B R k : Nat) (f : Nat → α) :
    (blockMap v B R k f).size = v.size := by simp [blockMap]

theorem blockMap_get {α : Type} [Inhabited α] (v : Array α) (B R k : Nat) (f : Nat → α) (i : Nat)
    (hi : i < v.size) : (blockMap v B R k f)[i]! = if i / B = R ∧ i % B < k then f (i % B) else v[i]! := by
  rw [getElem!_pos _ i (by rw [blockMap_size]; exact hi)]
  simp [blockMap]

theorem blockMap_zero {α : Type} [Inhabited α] (v : Array α) (B R : Nat) (f : Nat → α) :
    blockMap v B R 0 f = v := by
  apply Array.ext
  · exact blockMap_size _ _ _ _ _
  · intro i h1 h2
    have := blockMap_get v B R 0 f i h2
    rw [getElem!_pos _ i h1, getElem!_pos _ i h2] at this
    rw [this]; simp

theorem blockMap_set {α : Type} [Inhabited α] (v : Array α) (B R k : Nat) (f : Nat → α) (hk : k < B) :
    (blockMap v B R k f).set! (R * B + k) (f k) = blockMap v B R (k + 1) f := by
  have hB : 0 < B := by omega
  apply Array.ext
  · simp [Array.set!_eq_setIfInBounds, blockMap_size]
  · intro i h1 h2
    have hi : i < v.size := by rw [blockMap_size] at h2; exact h2
    have e2 := blockMap_get v B R (k + 1) f i hi
    rw [getElem!_pos _ i h2] at e2
    rw [e2]
    simp only [Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds (by rw [blockMap_size]; exact hi)]
    have e1 := blockMap_get v B R k f i hi
    rw [getElem!_pos _ i (by rw [blockMap_size]; exact hi)] at e1
    rw [e1]
    by_cases h : R * B + k = i
    · subst h
      have : (R * B + k) / B = R := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hk]; simp
      have : (R * B + k) % B = k := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
      simp_all
    · rw [if_neg h]
      have hiB : i = i / B * B + i % B := (Nat.div_add_mod' i B).symm
      by_cases h3 : i / B = R
      · have : i % B ≠ k := by intro e; apply h; rw [hiB, h3, e]
        by_cases h4 : i % B < k
        · simp [h3, h4, show i % B < k + 1 by omega]
        · simp [h3, h4, show ¬ i % B < k + 1 by omega]
      · simp [h3]

/-- Word `j` of block `R` with the flags of its two halves. -/
def pairStep (R : Nat) (x : Nat → Word) (g : Nat → Bool) (t : St) (j : Nat) : St :=
  { t with
    vra := t.vra.set! (R * 32 + j) (x j)
    vraU := (t.vraU.set! (R * 64 + 2 * j) (g (2 * j))).set! (R * 64 + 2 * j + 1) (g (2 * j + 1)) }

/-- `k` word writes into block `R`. -/
theorem pair_fold (s : St) (R : Nat) (x : Nat → Word) (g : Nat → Bool) (k : Nat) (hk : k ≤ 32) :
    (List.range k).foldl (pairStep R x g) s =
      { s with vra := blockMap s.vra 32 R k x, vraU := blockMap s.vraU 64 R (2 * k) g } := by
  induction k with
  | zero => simp only [List.range_zero, List.foldl_nil, Nat.mul_zero, blockMap_zero]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, pairStep]
    have e1 := blockMap_set s.vra 32 R k x (by omega)
    have e2 := blockMap_set s.vraU 64 R (2 * k) g (by omega)
    have e3 := blockMap_set s.vraU 64 R (2 * k + 1) g (by omega)
    rw [← Nat.add_assoc] at e3
    rw [e1, e2, e3, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]

/-- A line of word writes into register `r` (`wr` of a `single` result, `ld.normal`). -/
theorem setVraWord_fold (s : St) (r : Nat) (x : Nat → Word) (u : Nat → Bool) :
    (List.range lineWords).foldl (fun t i => t.setVraWord r i (x i) (u i)) s =
      { s with vra := blockMap s.vra 32 (r % 8) 32 x,
               vraU := blockMap s.vraU 64 (r % 8) 64 (fun h => u (h / 2)) } := by
  rw [show lineWords = 32 from rfl,
    foldl_range_congr _ (pairStep (r % 8) x (fun h => u (h / 2))) 32 s (fun t j hj => by
      simp only [St.setVraWord, pairStep, Nat.mod_eq_of_lt hj, show 2 * j / 2 = j by omega,
        show (2 * j + 1) / 2 = j by omega]),
    pair_fold s (r % 8) x _ 32 (by omega)]

/-- The word two halfwords make. -/
def mergeHalves (lo hi : BitVec 16) : Word := lo.setWidth 32 ||| (hi.setWidth 32 <<< 16)

theorem mergeHalves_lo (lo hi : BitVec 16) : (mergeHalves lo hi).setWidth 16 = lo := by
  unfold mergeHalves; ext i hi'; simp

theorem mergeHalves_hi (lo hi : BitVec 16) : ((mergeHalves lo hi) >>> 16).setWidth 16 = hi := by
  unfold mergeHalves; ext i hi'
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft]
  simp [show ¬ 16 + i < 16 by omega, show 16 + i < 32 by omega, show 16 + i - 16 = i by omega]
  rw [BitVec.getLsbD_eq_getElem hi']
  simp; omega

/-- A line of halfword writes into register `r` (`wr` of a half-precision result). -/
theorem setVraHalf_fold (s : St) (r : Nat) (y : Nat → BitVec 16) (u : Nat → Bool) :
    (List.range nLanes).foldl (fun t i => t.setVraHalf r i (y i) (u i)) s =
      { s with vra := blockMap s.vra 32 (r % 8) 32 (fun j => mergeHalves (y (2 * j)) (y (2 * j + 1))),
               vraU := blockMap s.vraU 64 (r % 8) 64 u } := by
  rw [show nLanes = 2 * 32 from rfl, foldl_range_double,
    foldl_range_congr _ (pairStep (r % 8) (fun j => mergeHalves (y (2 * j)) (y (2 * j + 1))) u) 32 s
      (fun t j hj => by
        have := setVraHalf_pair t r j hj (mergeHalves (y (2 * j)) (y (2 * j + 1))) (u (2 * j)) (u (2 * j + 1))
        rw [mergeHalves_lo, mergeHalves_hi] at this
        rw [this]; rfl),
    pair_fold s (r % 8) _ u 32 (by omega)]

/-! ## `wr.straight` -/

/-- Word `j` that `wr.straight` writes from the record `o`, whatever its `Vprec`. -/
def wrWordAny (o : OpRes) (j : Nat) : Word :=
  match o.vprec with
  | .single => o.v[j]!
  | p => mergeHalves ((wrConv p o.v[2 * j]!).setWidth 16) ((wrConv p o.v[2 * j + 1]!).setWidth 16)

/-- Flag of halfword `h` that `wr.straight` writes from `o`. -/
def wrFlagAny (o : OpRes) (h : Nat) : Bool :=
  match o.vprec with
  | .single => o.u[h / 2]!
  | _ => o.u[h]!

/-- What `wr.straight` does (`doWr_straight`). -/
def doWrS (s : St) (ops : List OpRes) (r pc : Nat) : M St :=
  match ops.find? (fun o => 4 ≤ o.age) with
  | none => .ok ((List.range lineWords).foldl (fun t i => t.setVraWord r i 0#32 true)
      { s with notes := s.notes.push s!"pc {pc}: wr before any AU op (unknown V)" })
  | some o =>
    if o.kind == .cplx then throw s!"pc {pc}: wr.straight of a cmad result (odd lanes undefined)"
    else .ok { s with vra := blockMap s.vra 32 (r % 8) 32 (wrWordAny o),
                      vraU := blockMap s.vraU 64 (r % 8) 64 (wrFlagAny o) }

theorem doWr_straight (s : St) (ops : List OpRes) (r pc : Nat) :
    doWr s ops .straight r pc = doWrS s ops r pc := by
  unfold doWrS
  unfold doWr
  cases ops.find? (fun o => 4 ≤ o.age) with
  | none => rfl
  | some o =>
    rcases o with ⟨a, v, k, p, l, u⟩
    cases p <;> cases k <;>
      simp only [setVraWord_fold, setVraHalf_fold] <;> rfl

/-! ## `ld.normal` -/

/-- Word `j` of the line `ld.<Rmode>` commits: the data register's, or an unknown word. -/
def ldWord (d : Option Landing) (j : Nat) : Word :=
  match d with
  | some l => l.line[j]!
  | none => (Array.replicate lineWords 0#32)[j]!

/-- Flag of halfword `h` of that line. -/
def ldFlag (d : Option Landing) (h : Nat) : Bool :=
  match d with
  | some l => l.lineU[h / 2]!
  | none => (Array.replicate lineWords true)[h / 2]!

def ldNotes (notes : Array String) (d : Option Landing) (pc : Nat) : Array String :=
  match d with
  | some _ => notes
  | none => notes.push s!"pc {pc}: ld.<Rmode> before any ld landed (unknown line)"

theorem ldR_normal (c : Ctx) (ins : List Instr) (t : St) (r : Nat) :
    phaseVra c ins t (.ldR .normal r) =
      .ok { t with vra := blockMap t.vra 32 (r % 8) 32 (ldWord c.s0.dataReg),
                   vraU := blockMap t.vraU 64 (r % 8) 64 (ldFlag c.s0.dataReg),
                   notes := ldNotes t.notes c.s0.dataReg c.pc } := by
  unfold phaseVra
  cases c.s0.dataReg <;> simp only [commitLd, setVraWord_fold, ldNotes] <;> rfl

end Vspa.Proofs
