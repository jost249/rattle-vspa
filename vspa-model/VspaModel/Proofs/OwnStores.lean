/-
The check of AddrCheck.lean for a text that is not ours (docs/OWN_KERNELS.md, "What the check takes").

A project says where its kernel writes (`Area`: a pointer register and a length), and `okAreas` finds out by evaluation whether every store of the text lies there, for every
value of the registers and every number of rounds. `areas_ok` is the theorem. What the check follows (`Plan`) is found by `guess`, which nobody has to trust: with a wrong plan
the check says no. `complaints` says why a text is refused; it is for the reader of the message only.
-/
import VspaModel.Proofs.KernelStores

namespace Vspa.Machine.Walk

/-- Where a kernel writes: from the pointer that is in `ptr` at the entry on, `n + k * m` units, with `m` the value of the count register. A unit is a line (64 half-words), and
then the pointer is at the start of one; or a word. -/
structure Area where
  ptr : Reg
  lines : Bool
  n : Nat
  k : Nat
  deriving DecidableEq, Repr

def Area.unit (a : Area) : Nat := if a.lines then 64 else 2

/-- `0 ≤ A + B * m + S * d` in every round, for every count from 1 on. The left side is linear in `d`, so the first and the last round are enough. -/
def posB (A B S : Int) (N : Option Cnt) (late : Bool) : Bool :=
  let lo : Int := if late then 1 else 0
  match N with
  | none => decide (0 ≤ A + B) && decide (0 ≤ B)
  | some (.num n) => decide (0 ≤ B) && (decide (0 ≤ A + B + S * lo) && decide (0 ≤ A + B + S * ((n : Int) - 1)))
  | some .m => decide (0 ≤ B) && (decide (0 ≤ A + B * (lo + 1) + S * lo) && (decide (0 ≤ B + S) && decide (0 ≤ (A - S) + (B + S) * (lo + 1))))

theorem mul_mono {a b c : Int} (h : 0 ≤ a) (hbc : b ≤ c) : a * b ≤ a * c := Int.mul_le_mul_of_nonneg_left hbc h

/-- A linear function between two points is not below both ends. -/
theorem lin_between (X S : Int) {lo d hi : Int} (h1 : lo ≤ d) (h2 : d ≤ hi) (a : 0 ≤ X + S * lo) (b : 0 ≤ X + S * hi) : 0 ≤ X + S * d := by
  by_cases hs : 0 ≤ S
  · have := mul_mono hs h1; omega
  · have := mul_mono (show 0 ≤ -S by omega) h2
    rw [Int.neg_mul, Int.neg_mul] at this; omega

theorem posB_ok {A B S : Int} {N : Option Cnt} {late : Bool} (h : posB A B S N late = true) {m d : Nat} (hm : 0 < m) (hd : InRound m N late d) :
    0 ≤ A + B * m + S * d := by
  obtain ⟨h1, h2⟩ := hd
  unfold posB at h
  have hlo : (if late then (1 : Int) else 0) ≤ d := by
    cases late with
    | true => have := h2 rfl; simp only [if_true]; omega
    | false => simp only [Bool.false_eq_true, if_false]; omega
  generalize (if late then (1 : Int) else 0) = lo at h hlo
  cases N with
  | none =>
    obtain rfl : d = 0 := h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have := mul_mono h.2 (show (1 : Int) ≤ m by omega)
    rw [Int.mul_one] at this
    show 0 ≤ A + B * m + S * ((0 : Nat) : Int)
    rw [Int.natCast_zero, Int.mul_zero]; omega
  | some N =>
    cases N with
    | num n =>
      have h1 : d < n := h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨b, c1, c2⟩ := h
      have := mul_mono b (show (1 : Int) ≤ m by omega)
      rw [Int.mul_one] at this
      exact lin_between _ S hlo (show (d : Int) ≤ n - 1 by omega) (by omega) (by omega)
    | m =>
      have h1 : d < m := h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨b, c1, c2, c3⟩ := h
      have e1 := mul_mono b (show lo + 1 ≤ (m : Int) by omega)
      have e2 := mul_mono c2 (show lo + 1 ≤ (m : Int) by omega)
      refine lin_between _ S hlo (show (d : Int) ≤ m - 1 by omega) (by omega) ?_
      rw [Int.add_mul B S (m : Int)] at e2
      rw [Int.mul_sub, Int.mul_one]; omega

/-- The store lies in the area: from the pointer on, and not behind the end. A line has to be one of the area's. -/
def Area.fits (a : Area) : Store → Bool
  | (l, N, late, word) =>
    l.base == some a.ptr &&
    ((word || a.lines) && (decide (l.a % 2 = 0 ∧ l.b % 2 = 0 ∧ l.s % 2 = 0) &&
      (posB l.a l.b l.s N late && posB (a.unit * a.n - 2 - l.a) (a.unit * a.k - l.b) (-l.s) N late)))

/-- The words of the area. -/
def Area.words (a : Area) (s : St) (m w : Nat) : Prop := (s.reg a.ptr).toNat / 2 ≤ w ∧ w < (s.reg a.ptr).toNat / 2 + a.unit / 2 * (a.n + a.k * m)

/-- What the caller has to give of the area: the pointer is at the start of a unit, and the area ends in the address space. -/
structure Area.Fine (a : Area) (s : St) (m : Nat) : Prop where
  align : (s.reg a.ptr).toNat % a.unit = 0
  range : (s.reg a.ptr).toNat + a.unit * (a.n + a.k * m) < 2 ^ 32

theorem even_lin {a b s : Int} (h : a % 2 = 0 ∧ b % 2 = 0 ∧ s % 2 = 0) (m d : Int) : (a + b * m + s * d) % 2 = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : (b * m) % 2 = 0 := by rw [Int.mul_emod, h2, Int.zero_mul]; rfl
  have e2 : (s * d) % 2 = 0 := by rw [Int.mul_emod, h3, Int.zero_mul]; rfl
  omega

theorem fits_ok {a : Area} {l : Lin} {N : Option Cnt} {late word : Bool} (h : a.fits (l, N, late, word) = true) {s : St} {m d : Nat} (hf : a.Fine s m)
    (hm : 0 < m) (hd : InRound m N late d) {w : Nat} (hw : Span word (l.val (slim s) m d).toNat w) : a.words s m w := by
  obtain ⟨base, A, B, S⟩ := l
  unfold Area.fits at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hb, hk, he, p1, p2⟩ := h
  obtain rfl : base = some a.ptr := eq_of_beq hb
  have q1 := posB_ok p1 hm hd
  have q2 := posB_ok p2 hm hd
  have ev := even_lin he m d
  have e2 : (a.unit : Int) * a.n - 2 - A + (a.unit * a.k - B) * m + -S * d = a.unit * (a.n + a.k * m) - 2 - (A + B * m + S * d) := by
    rw [Int.sub_mul, Int.neg_mul, Int.mul_add, Int.mul_assoc]; omega
  rw [e2] at q2
  generalize hv : A + B * m + S * d = v at q1 q2 ev
  obtain ⟨v, rfl⟩ := Int.eq_ofNat_of_zero_le q1
  have hr := hf.range
  have hlen : (a.unit : Int) * (a.n + a.k * m) = ((a.unit * (a.n + a.k * m) : Nat) : Int) := by push_cast; rfl
  rw [hlen] at q2
  have val : ((⟨some a.ptr, A, B, S⟩ : Lin).val (slim s) m d).toNat = (s.reg a.ptr).toNat + v := by
    unfold Lin.val
    dsimp only
    rw [hv, BitVec.ofInt_natCast, BitVec.toNat_add, BitVec.toNat_ofNat, slim_reg]
    omega
  rw [val] at hw
  have al := hf.align
  unfold Area.words
  unfold Area.unit at *
  cases hl : a.lines with
  | true =>
    simp only [hl, if_true] at *
    generalize a.n + a.k * m = z at *
    cases word with
    | true => have hw : w = _ := hw; omega
    | false => obtain ⟨w1, w2⟩ := hw; omega
  | false =>
    simp only [hl, Bool.false_eq_true, if_false] at *
    generalize a.n + a.k * m = z at *
    cases word with
    | true => have hw : w = _ := hw; omega
    | false => simp at hk

/-- **What is evaluated for a text**: every way through it is followed, and every store lies in one of the areas. -/
def okAreas (code : Array (List Instr)) (le : List (Nat × Nat)) (q : Plan) (pc : Nat) (as : List Area) : Bool :=
  let ns := Vspa.Proofs.nodesOf code le q pc
  ns.contains (start q pc) && (closed (Vspa.Proofs.bareProg code le) q ns &&
    (storesOf (Vspa.Proofs.bareProg code le) ns).all fun f => match f with | some f => as.any (·.fits f) | none => false)

open Vspa.Proofs in
/-- **The stores of a text that passes lie in its areas**, at every bundle of every run. -/
theorem areas_ok {p : MProg} {code : Array (List Instr)} {le : List (Nat × Nat)} {q : Plan} {pc : Nat} {s : St} {as : List Area}
    (h : Entered p code le pc s) (hk : okAreas code le q pc as = true) {R : Nat → Prop} (h0 : 0 < q.m s) (hf : ∀ a ∈ as, a.Fine s (q.m s))
    (hR : ∀ a ∈ as, ∀ w, a.words s (q.m s) w → R w) : StoresIn p R s := by
  unfold okAreas at hk
  rw [Bool.and_eq_true, Bool.and_eq_true] at hk
  obtain ⟨h2, h3, h4⟩ := hk
  refine stores_of_walk p q (nodesOf code le q pc) s R h.a_size h.g_size h.halted h.jump h.loops h.sload (by rw [h.pc]; exact h2) ?_ h0 ?_
  · rw [(walk_bare p q _).1, h.code, h.loopEnd]; exact h3
  · rw [(walk_bare p q _).2, h.code, h.loopEnd]
    intro f hm
    have := List.all_eq_true.mp h4 f hm
    cases f with
    | none => cases this
    | some f =>
      obtain ⟨a, ha, hfit⟩ := List.any_eq_true.mp this
      obtain ⟨l, N, late, word⟩ := f
      exact ⟨l, N, late, word, rfl, fun d hd w hw => hR a ha w (fits_ok hfit (hf a ha) h0 hd hw)⟩

/-- A text without any store needs no areas, and may do anything else. -/
def okNone (code : Array (List Instr)) (pc : Nat) : Bool := (code.toList.drop pc).all (·.all noStore)

open Vspa.Proofs in
theorem none_in {p : MProg} {code : Array (List Instr)} {le : List (Nat × Nat)} {pc : Nat} {s : St} (h : Entered p code le pc s) (hk : okNone code pc = true)
    (R : Nat → Prop) : StoresIn p R s := by
  obtain ⟨S, s0, hS⟩ := stores_none p s h.jump h.loops (by rw [h.pc, h.code]; exact hk)
  exact ⟨S, s0, fun X hX => ⟨fun w _ => (hS X hX).1 w id, fun Y hY => ⟨fun w _ => ((hS X hX).2 Y hY).1 w id, ((hS X hX).2 Y hY).2⟩⟩⟩

/-! ## The plan -/

/-- The registers that the stores and the loop counts depend on. -/
def follows (code : List (List Instr)) : List Reg :=
  let all := code.flatten
  let src : Src → List Reg := fun | .reg r => [r] | .imm _ => []
  let first := all.flatMap fun | .stV r _ | .stW r _ _ => [r] | .setLoop x => src x | _ => []
  let more := fun (l : List Reg) => all.foldl (fun l i =>
    let new := match i with
      | .mv d x => if l.contains d then src x else []
      | .add d x y _ => if l.contains d then src x ++ src y else []
      | .stV r (.reg q _) | .ldV r (.reg q _) | .ldScalar _ r (.reg q _) | .stW r (.reg q _) _ => if l.contains r then [q] else []
      | _ => []
    new.foldl (fun l r => if l.contains r then l else l ++ [r]) l) l
  more (more (more (more first.eraseDups)))

/-- One way through the text, each loop twice: by how much the registers grow is seen in its first round. -/
def tour (p : MProg) (q : Plan) : Nat → Node → List (Nat × Regs) → Plan
  | 0, _, _ => q
  | f + 1, n, seen =>
    let ins := p.code[n.pc]?.getD []
    let count := ins.findSome? fun | .setLoop x => (match linSrc n.regs x with | some ⟨some r, 0, 0, 0⟩ => some r | _ => none) | _ => none
    if q.count.isNone && count.isSome then { q with count := count } else
    let seen := if isBegin ins && n.loop.isNone then (n.pc, n.regs) :: seen else seen
    match next p q n with
    | some (b :: l :: _) =>
      if q.grow.any (·.1 == b.pc) then tour p q f l seen else
      let old := (seen.lookup b.pc).getD []
      { q with grow := (q.regs.filterMap fun r => match getR old r, getR b.regs r with
          | some x, some y => if x.base = y.base ∧ x.b = y.b ∧ x.s = 0 then some (b.pc, r, y.a - x.a) else none
          | _, _ => none) ++ (b.pc, ⟨true, 99⟩, 0) :: q.grow }
    | some [x] => tour p q f x seen
    | _ => q

/-- A plan for the text from `pc` on. Every pass of `tour` adds the count or one loop. -/
def guess (code : Array (List Instr)) (le : List (Nat × Nat)) (pc : Nat) : Plan :=
  let p := Vspa.Proofs.bareProg code le
  let n := 2 * code.size + 10
  (List.range (le.length + 2)).foldl (fun q _ => tour p q n (start q pc) []) ⟨none, follows (code.toList.drop pc), [], ((code.toList.drop pc).flatten.filterMap fun | .ldScalar d _ _ => some d | _ => none).eraseDups, false⟩

/-! ## Why a text is refused -/

def cause (p : MProg) (q : Plan) (n : Node) : Option String :=
  match p.code[n.pc]? with
  | none => some "the way leaves the text"
  | some ins =>
    if !ins.all (simple q.late) then some "it has a division, an IP register, or reads the NCO's phase; the check does not follow these" else
    if ins.any (fun | .stW _ _ true => true | _ => false) then some "a store with a bit-reversed address" else
    match walkPath q.count ins n with
    | none => some "a loop count that is neither a number nor a register as it was at the entry"
    | some (t, cnt) => match enter p q n ins t cnt with
      | none => some (if n.inner.isSome then "a third hardware loop inside two others" else
          if n.loop.isSome then "a hardware loop inside another whose count is not a number in the text" else "a hardware loop without a count or without an end")
      | some (l, i, _) => if apart l i then none else some "a hardware loop that ends together with the one around it"

/-- One line for each reason. -/
def complaints (code : Array (List Instr)) (le : List (Nat × Nat)) (q : Plan) (pc : Nat) (as : List Area) : List String :=
  let p := Vspa.Proofs.bareProg code le
  let ns := Vspa.Proofs.nodesOf code le q pc
  let c := ns.filterMap fun n => (cause p q n).map fun w => s!"bundle {n.pc - pc}: {w}"
  let s := ns.flatMap fun n => (p.code[n.pc]?.getD []).filterMap fun i => match storeOf n i with
    | some none => some s!"bundle {n.pc - pc}: a store whose address is not a pointer of the entry plus a number"
    | some (some f) => if as.any (·.fits f) then none else some s!"bundle {n.pc - pc}: a store that can lie outside the output"
    | none => none
  if c.isEmpty && s.isEmpty && !okAreas code le q pc as then ["the registers do not grow by the same amount in every round"] else (c ++ s).eraseDups

end Vspa.Machine.Walk
