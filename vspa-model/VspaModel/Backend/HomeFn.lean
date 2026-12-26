/-
A whole function whose locals have homes (docs/REGALLOC.md): its code (`Fn.codeH`: stack check, frame, saves,
parameters to their homes, body, restores, return), and that it meets `FnRun` (`home_run`), the contract
`Fn.code` meets. So a program may mix both (`Linked`).
-/
import VspaModel.Backend.HomeStmts

variable [Vspa.Backend.Outs]

namespace Vspa.Backend.Mir

open Vspa.Backend

/-! ## The code -/

/-- `g8`, `g9`, …: the registers a function saves before it uses them. -/
def gk (j : Nat) : G := wr (8 + j)

def saveCode : List (Nat × Nat) → List Op
  | [] => []
  | (j, k) :: r => .stSp (2 * (k + 2)) (gk j) :: saveCode r

def restoreCode : List (Nat × Nat) → List Op
  | [] => []
  | (j, k) :: r => (.ldSp (gk j) (2 * (k + 2)) :: nops 3) ++ restoreCode r

/-- Parameter `6 + j`, from the word the caller left below the frame. -/
def fetchCode (size j : Nat) (d : G) : List Op :=
  [.fromSp scr0, .alui .sub scr0 scr0 (BitVec.ofNat 32 (size + 2 * (j + 1))), .toA ta scr0, .ld d ta 0] ++ nops 3

/-- Parameter `i` to its home. -/
def paramCode (al : Alloc) (size i : Nat) (dir : Nat → Option A := fun _ => none) : List Op :=
  match al.home i with
  | .adr x => if i < 6 then (match dir i with
      | some y => [.mvA x y, .nop]  -- as long as the other
      | none => [.alui .sr scr0 (wr i) 1#32, .toA x scr0]) else []
  | .reg r => if i < 6 then (if r = wr i then [] else [.mv r (wr i)]) else fetchCode size (i - 6) r
  | .frame => if i < 6 then [.stSp (2 * (i + 2)) (wr i)] else fetchCode size (i - 6) scr0 ++ [.stSp (2 * (i + 2)) scr0]
  | _ => []

def paramsCode (al : Alloc) (size : Nat) (k i : Nat) (dir : Nat → Option A := fun _ => none) : List Op := match k with
  | 0 => []
  | k + 1 => paramCode al size i dir ++ paramsCode al size k (i + 1) dir

/-- The function's code at `at_`, with the arguments `Fn.code` has, and the allocation. -/
def Fn.codeH (al : Alloc) (imm : Binary → Word → Bool) (fnAt : String → Nat) (f : Fn) (at_ : Nat) (panicAt : Nat := 0)
    (lim : Word := stackLim) (ovfAt : Nat := 0) (ck : Bool := true) : List Op :=
  let fr : Frame := { f.frame with params := 0 }
  let pro := prologue .soft fr ++ (saveCode al.saves ++ paramsCode al fr.size f.params 0)
  let bodyAt := at_ + chkLen ck + pro.length
  let c0 : HCtx := { al, imm, fnAt, retAt := 0, panicAt }
  let n := (Stmt.codeHL c0 bodyAt [] f.body).length
  chkCode ck fr lim ovfAt f.maxA ++ (pro ++ (Stmt.codeHL { c0 with retAt := bodyAt + n } bodyAt [] f.body ++
    ((restoreCode al.saves ++ exitTail .soft fr) ++ returnOps .soft)))

/-- **The check for one function**, beside the ones on its stack need: `Alloc.ok`, the fragment, stack
arrays named as dead, no parameter read that is dead or in the flags, each parameter in a register of its own.
And `g8` is no home: the entry stub keeps C's `sp` there, and the panic exit needs it. -/
def Fn.homesOk (ar : String → Option Nat) (arr : Bool) (al : Alloc) (f : Fn) : Bool :=
  Nat.beq (al.inReg 8) 0 && LSet.sub (Stmt.liveL al.dead [] 0 f.body &&& al.inAdrs) (2 ^ 6 - 1) && al.ok f && LSet.disj (Stmt.liveL al.dead [] 0 f.body) al.fused && Stmt.okHL ar arr f.locals f.body && Nat.ble f.params f.locals &&
  LSet.sub al.arrays al.dead && (!Stmt.takesAddrL f.body || LSet.sub f.arrSet al.arrays) && LSet.disj (Stmt.liveL al.dead [] 0 f.body) al.dead &&
  (List.range f.params).all fun i => (List.range f.params).all fun j => Nat.beq i j || !(match al.home i, al.home j with
    | .reg r, .reg q => Nat.beq r.val q.val
    | .adr x, .adr y => Nat.beq x.val y.val
    | _, _ => false)

/-! ## What the check gives -/

omit [Vspa.Backend.Outs] in
theorem disjAll_ones : ∀ (L : List (Nat × Nat)) (T : LSet), disjAll T (L.map fun p => LSet.one p.2) = true →
    (∀ p ∈ L, T.has p.2 = false) ∧ L.Pairwise fun p q => p.2 ≠ q.2
  | [], _, _ => ⟨fun _ h => (nomatch h), .nil⟩
  | p :: L, T, h => by
    simp only [List.map_cons, disjAll, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := disjAll_ones L _ h.2
    have hp : T.has p.2 = false := by
      cases ht : T.has p.2 with
      | false => rfl
      | true => have := LSet.disj_spec h.1 ht; simp [LSet.has_one] at this
    refine ⟨fun q hq => ?_, .cons (fun q hq he => ?_) h2⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      · have := h1 q hq; rw [LSet.has_or, Bool.or_eq_false_iff] at this; exact this.1
    · have := h1 q hq; rw [LSet.has_or, Bool.or_eq_false_iff, he] at this; simp [LSet.has_one] at this

omit [Vspa.Backend.Outs] in
theorem paramsOk_spec {al : Alloc} {np : Nat} : ∀ (k i : Nat), al.paramsOk np k i = true → ∀ j, i ≤ j → j < i + k →
    ∀ r, al.home j = .reg r → r.val ≤ j ∨ np ≤ r.val
  | 0, _, _, _, h1, h2, _, _ => by omega
  | k + 1, i, h, j, h1, h2, r, hr => by
    rw [Alloc.paramsOk, Bool.and_eq_true] at h
    by_cases hj : j = i
    · subst hj; have h := h.1; rw [hr] at h
      simpa only [Bool.or_eq_true, Nat.ble_eq] using h
    · exact paramsOk_spec k (i + 1) h.2 j (by omega) (by omega) r hr

/-- What the proof uses of `Fn.homesOk`. -/
structure HomesOk (ar : String → Option Nat) (arr : Bool) (al : Alloc) (f : Fn) : Prop where
  good : al.Good
  fused : ∀ l, al.fused.has l = true → al.dead.has l = false
  frag : Stmt.okHL ar arr f.locals f.body = true
  params : f.params ≤ f.locals
  body : al.okL [] 0 f.body = true
  live : ∀ i, (Stmt.liveL al.dead [] 0 f.body).has i = true → i < f.params ∧ al.dead.has i = false ∧ al.fused.has i = false ∧ ∀ x, al.home i = .adr x → i < 6
  move : ∀ i, i < f.params → i < 6 → ∀ r, al.home i = .reg r → r.val ≤ i ∨ min f.params 6 ≤ r.val
  apart : ∀ i j, i < f.params → j < f.params → i ≠ j → ∀ r, al.home i = .reg r → al.home j ≠ .reg r
  apartA : ∀ i j, i < f.params → j < f.params → i ≠ j → ∀ x, al.home i = .adr x → al.home j ≠ .adr x
  ring : ∀ i x, al.home i = .adr x → 4 ≤ x.val ∧ x ≠ ta
  link : Stmt.callsL f.body = false → ∀ l, al.home l ≠ .reg linkReg
  saves : ∀ p ∈ al.saves, p.1 < 4 ∧ p.2 < f.locals ∧ al.home p.2 ≠ .frame ∧ al.arrays.has p.2 = false
  slots : al.saves.Pairwise fun p q => p.2 ≠ q.2
  saved : ∀ j, j < 4 → (∃ n, (j, n) ∈ al.saves) ∨ ∀ l, al.home l ≠ .reg (gk j)
  arrays : ∀ i, al.arrays.has i = true → al.home i = .dead
  no8 : ∀ l, al.home l ≠ .reg 8
  /-- Every local that may belong to a stack array is one the allocation knows as such. -/
  isArr : Stmt.takesAddrL f.body = true → ∀ l, l < f.locals → f.isArr l = true → al.arrays.has l = true

omit [Vspa.Backend.Outs] in
theorem lookup_mem : ∀ (L : List (Nat × Nat)) (j n : Nat), L.lookup j = some n → (j, n) ∈ L
  | [], _, _, h => by simp at h
  | (a, b) :: L, j, n, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hh; cases h; rw [eq_of_beq hh]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem L j n h)

omit [Vspa.Backend.Outs] in
theorem homesOk_spec {ar : String → Option Nat} {arr : Bool} {al : Alloc} {f : Fn} (h : f.homesOk ar arr al = true) :
    HomesOk ar arr al f := by
  simp only [Fn.homesOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h8r, hna⟩, hok⟩, hfu⟩, hfr⟩, hpl⟩, hsub⟩, hia⟩, hdj⟩, hap⟩ := h
  have good := Alloc.good_of_ok hok
  simp only [Alloc.ok, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, hrg⟩ := hok
  simp only [Alloc.savesOk, Bool.and_eq_true] at h7
  obtain ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩ := h7
  refine ⟨good, fun l hl => ?_, hfr, Nat.ble_eq.mp hpl, h11, fun i hi => ⟨?_, LSet.disj_spec hdj hi, LSet.disj_spec hfu hi,
    fun x hx => by
      have := LSet.sub_spec hna (i := i) (by rw [LSet.has_and, hi, Alloc.inAdrs_has hx]; rfl)
      unfold LSet.has at this; rw [Nat.testBit_two_pow_sub_one] at this; exact of_decide_eq_true this⟩, fun i hi h6 r hr => ?_,
    fun i j hi hj hij r hr hq => ?_, fun i j hi hj hij r hr hq => ?_, fun i x hx => ?_, fun hc l hl => ?_, fun p hp => ?_, (disjAll_ones _ _ s3).2, fun j hj => ?_, fun i hi => ?_, fun l hl => ?_, fun ha l hl hi => ?_⟩
  rotate_right
  · simp only [ha, Bool.not_true, Bool.false_or] at hia
    exact LSet.sub_spec hia ((Fn.arrSet_has f l).trans hi)
  rotate_right
  · have := Alloc.home_reg hl
    rw [show (8 : G).val = 8 from rfl, Nat.eq_of_beq_eq_true h8r, LSet.not_has_zero] at this; cases this
  · cases hd : al.dead.has l with
    | false => rfl
    | true => rw [LSet.disj_spec h5 hd] at hl; cases hl
  · have := LSet.sub_spec h10 hi
    simpa [LSet.has, Nat.testBit_two_pow_sub_one] using this
  · exact paramsOk_spec _ _ h8 i (Nat.zero_le _) (by omega) r hr
  · have := List.all_eq_true.mp (List.all_eq_true.mp hap i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
    rw [hr, hq] at this
    simp only [Nat.beq_refl, Bool.not_true, Bool.or_false] at this
    exact hij (Nat.eq_of_beq_eq_true this)
  · have := List.all_eq_true.mp (List.all_eq_true.mp hap i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
    rw [hr, hq] at this
    simp only [Nat.beq_refl, Bool.not_true, Bool.or_false] at this
    exact hij (Nat.eq_of_beq_eq_true this)
  · obtain ⟨h1, h2⟩ := Alloc.home_adr hx
    refine ⟨Classical.byContradiction fun h => ?_, fun h => by rw [h] at h1; exact absurd h1 (by decide)⟩
    unfold Alloc.inAdr at h2
    have hlt := has_getD_zero _ _ _ h2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at h2
    have := List.all_eq_true.mp hrg al.adrs[x.val] (List.mem_iff_getElem?.mpr ⟨x.val, by
      rw [List.getElem?_take, if_pos (by omega), List.getElem?_eq_getElem hlt]⟩)
    rw [Nat.eq_of_beq_eq_true this, LSet.not_has_zero] at h2; cases h2
  · rw [hc, Bool.or_false] at h4
    have := Alloc.home_reg hl
    rw [show linkReg.val = 7 from rfl, Nat.eq_of_beq_eq_true h4, LSet.not_has_zero] at this; cases this
  · have := List.all_eq_true.mp s2 p hp
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    obtain ⟨⟨⟨⟨a1, a2⟩, -⟩, a4⟩, a5⟩ := this
    refine ⟨Nat.blt_eq.mp a1, Nat.blt_eq.mp a2, fun hh => ?_, a4⟩
    rw [hh] at a5; cases a5
  · have := List.all_eq_true.mp s1 j (List.mem_range.mpr hj)
    rw [Bool.or_eq_true] at this
    rcases this with h | h
    · refine .inr fun l hl => ?_
      have := Alloc.home_reg hl
      rw [show (gk j).val = 8 + j from wr_val _ (by omega), Nat.eq_of_beq_eq_true h, LSet.not_has_zero] at this; cases this
    · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h
      exact .inl ⟨n, lookup_mem _ _ _ hn⟩
  · exact good.dead i (LSet.sub_spec hsub hi)

/-! ## The entry -/

omit [Vspa.Backend.Outs] in
theorem gk_val {j : Nat} (h : j < 4) : (gk j).val = 8 + j := wr_val _ (by omega)

omit [Vspa.Backend.Outs] in
/-- **The saves.** -/
theorem save_ok {n : Nat} : ∀ (L : List (Nat × Nat)) (s : St), s.Quiet → 4 * (n + 2) ≤ 2 * s.sp.toNat → (∀ p ∈ L, p.2 < n) →
    L.Pairwise (fun p q => p.2 ≠ q.2) →
    ∃ m', runOps (saveCode L) s = { s with mem := m' } ∧
      (∀ h, (∀ p ∈ L, h - h % 2 ≠ slotH s.sp p.2 - slotH s.sp p.2 % 2) → m' h = s.mem h) ∧
      ∀ p ∈ L, readWord m' (slotH s.sp p.2) = s.g (gk p.1)
  | [], s, _, _, _, _ => ⟨s.mem, rfl, fun _ _ => rfl, fun _ h => (nomatch h)⟩
  | (j, k) :: L, s, hq, hf, hn, hp => by
    let s1 : St := { s with mem := writeWord s.mem (slotH s.sp k) (s.g (gk j)) }
    have h1 : step s (.stSp (2 * (k + 2)) (gk j)) = s1 := by
      simp only [step, Backend.exec, age_quiet s hq, s1, slotH]
    cases hp with
    | cons hk hp =>
    obtain ⟨m', e1, e2, e3⟩ := save_ok L s1 hq hf (fun p h => hn p (List.mem_cons_of_mem _ h)) hp
    refine ⟨m', ?_, fun h hh => ?_, fun p h => ?_⟩
    · show runOps (saveCode L) (step s _) = _; rw [h1, e1]
    · rw [e2 h fun p hp => hh p (List.mem_cons_of_mem _ hp)]
      exact writeWord_other _ _ _ _ (hh (j, k) List.mem_cons_self)
    · rcases List.mem_cons.mp h with rfl | h
      · have hl := hf
        have hk1 := hn (j, k) List.mem_cons_self
        have hkeep : ∀ a, a - a % 2 = slotH s.sp k - slotH s.sp k % 2 → m' a = s1.mem a := fun a ha => e2 a fun p hp => by
          rw [ha]; have := hn p (List.mem_cons_of_mem _ hp)
          exact slot_ne s.sp k p.2 (hk p hp) (by omega) (by omega)
        show readWord m' (slotH s.sp k) = _
        have hrw : readWord m' (slotH s.sp k) = readWord s1.mem (slotH s.sp k) := by
          simp only [readWord]; rw [hkeep _ (by omega), hkeep _ (by omega)]
        rw [hrw]; exact readWord_writeWord _ _ _
      · exact e3 p h

/-- **One parameter in its home.** -/
structure Moved (al : Alloc) (i : Nat) (v : Word) (s t : St) : Prop where
  quiet : t.Quiet
  sp : t.sp = s.sp
  a : ∀ x, x ≠ ta → al.home i ≠ .adr x → t.a x = s.a x
  valA : ∀ x, al.home i = .adr x → i < 6 → Halves (t.a x) v
  g : ∀ r, r ≠ scr0 → al.home i ≠ .reg r → t.g r = s.g r
  val : ∀ r, al.home i = .reg r → t.g r = v
  mem : t.mem = if al.home i = .frame then writeWord s.mem (slotH s.sp i) v else s.mem
  keeps : Keeps s t

omit [Vspa.Backend.Outs] in
theorem fetch_ok {s : St} (hq : s.Quiet) (size j : Nat) (d : G) (h1 : size + 2 * (j + 1) ≤ s.sp.toNat) (h2 : s.sp.toNat < 2 ^ 31) :
    let t := runOps (fetchCode size j d) s
    t.Quiet ∧ t.sp = s.sp ∧ (∀ x, x ≠ ta → t.a x = s.a x) ∧ (∀ r, r ≠ scr0 → r ≠ d → t.g r = s.g r) ∧
      t.g d = readWord s.mem (s.sp.toNat - size - 2 * (j + 1)) ∧ t.mem = s.mem ∧ Keeps s t := by
  intro t
  obtain ⟨hp, hf⟩ := hq
  have ha : (s.sp - BitVec.ofNat 32 (size + 2 * (j + 1))).toNat = s.sp.toNat - size - 2 * (j + 1) := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := size + 2 * (j + 1)) (by omega)]; omega
  have hmod : (s.sp.toNat - size - 2 * (j + 1)) % 2147483648 = s.sp.toNat - size - 2 * (j + 1) := Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, fun x hx => ?_, fun r h1 h2 => ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp [t, fetchCode, nops, St.Quiet, runOps, step, Backend.exec, age, St.write, upd, Alu.latency, Alu.eval, St.addr, hp, hf, *]

/-- Where parameter `i` lies halved already, and its home. -/
def halved (al : Alloc) (dir : Nat → Option A) (i : Nat) : Option (A × A) := match al.home i, dir i with
  | .adr x, some y => some (x, y)
  | _, _ => none

omit [Vspa.Backend.Outs] in
theorem param_ok {al : Alloc} (hal : al.Good) {s : St} (hq : s.Quiet) {size np : Nat} (i : Nat) (hi : i < np)
    (h1 : size + 2 * (np - 6) ≤ s.sp.toNat) (h2 : s.sp.toNat < 2 ^ 31) {dir : Nat → Option A} {v : Word}
    (hv : halved al dir i = none → (if i < 6 then s.g (wr i) else readWord s.mem (s.sp.toNat - size - 2 * (i - 6 + 1))) = v)
    (hh : ∀ x y, halved al dir i = some (x, y) → Halves (s.a y) v) :
    Moved al i v s (runOps (paramCode al size i dir) s) := by
  have hq0 := hq
  obtain ⟨hp, hf⟩ := hq
  unfold paramCode
  cases hr : al.home i with
  | dead =>
    exact ⟨hq0, rfl, fun _ _ _ => rfl, fun x h => (by rw [hr] at h; cases h), fun _ _ _ => rfl, fun r h => (by rw [hr] at h; cases h), by rw [hr]; rfl, Keeps.refl s⟩
  | fused =>
    exact ⟨hq0, rfl, fun _ _ _ => rfl, fun x h => (by rw [hr] at h; cases h), fun _ _ _ => rfl, fun r h => (by rw [hr] at h; cases h), by rw [hr]; rfl, Keeps.refl s⟩
  | adr x =>
    dsimp only
    by_cases h6 : i < 6
    · rw [if_pos h6]
      cases hd : dir i with
      | some y =>
        have hs : runOps [.mvA x y, .nop] s = { s with a := upd s.a x (s.a y) } := by
          simp [runOps, step, Backend.exec, age, hp, hf]
        dsimp only; rw [hs]
        exact ⟨hq0, rfl, fun z _ h => by simp [upd, show z ≠ x from fun h' => h (by rw [hr, h'])],
          fun z h _ => by rw [hr] at h; cases h; simp only [upd, if_true]; exact hh x y (by unfold halved; rw [hr, hd]),
          fun _ _ _ => rfl, fun r h => (by rw [hr] at h; cases h), by rw [hr]; rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      | none =>
        have hv := hv (by unfold halved; rw [hr, hd])
        rw [if_pos h6] at hv
        have hs : runOps [.alui .sr scr0 (wr i) 1#32, .toA x scr0] s = { s with g := upd s.g scr0 (v >>> 1), a := upd s.a x (v >>> 1) } := by
          simp [runOps, step, Backend.exec, age, St.write, upd, hp, hf, Alu.latency, Alu.eval, hv]
        dsimp only; rw [hs]
        exact ⟨hq0, rfl, fun z _ h => by simp [upd, show z ≠ x from fun h' => h (by rw [hr, h'])],
          fun z h _ => by rw [hr] at h; cases h; simp only [upd, if_true]; exact Halves.shift v,
          fun q h _ => by simp [upd, h], fun r h => (by rw [hr] at h; cases h), by rw [hr]; rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · rw [if_neg h6]
      exact ⟨hq0, rfl, fun _ _ _ => rfl, fun x _ h => absurd h h6, fun _ _ _ => rfl, fun r h => (by rw [hr] at h; cases h), by rw [hr]; rfl, Keeps.refl s⟩
  | reg r =>
    obtain rfl := hv (by unfold halved; rw [hr])
    dsimp only
    by_cases h6 : i < 6
    · rw [if_pos h6, if_pos h6]
      by_cases he : r = wr i
      · rw [if_pos he]
        exact ⟨hq0, rfl, fun _ _ _ => rfl, fun x h => (by rw [hr] at h; cases h), fun _ _ _ => rfl, fun q h => by rw [hr] at h; cases h; rw [he]; rfl, by rw [hr]; rfl, Keeps.refl s⟩
      · rw [if_neg he]
        have hs : runOps [.mv r (wr i)] s = { s with g := upd s.g r (s.g (wr i)) } := by
          simp [runOps, step, Backend.exec, age, St.write, hp, hf]
        rw [hs]
        exact ⟨hq0, rfl, fun _ _ _ => rfl, fun x h => (by rw [hr] at h; cases h), fun q _ h => by simp [upd, show q ≠ r from fun h' => h (by rw [hr, h'])],
          fun q h => by rw [hr] at h; cases h; simp [upd], by rw [hr]; rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · rw [if_neg h6, if_neg h6]
      obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := fetch_ok hq0 size (i - 6) r (by omega) h2
      exact ⟨k1, k2, fun x h _ => k3 x h, fun x h => (by rw [hr] at h; cases h), fun q a b => k4 q a fun h => b (by rw [hr, h]), fun q h => by rw [hr] at h; cases h; exact k5, by rw [hr, k6]; rfl, k7⟩
  | frame =>
    obtain rfl := hv (by unfold halved; rw [hr])
    dsimp only
    by_cases h6 : i < 6
    · rw [if_pos h6, if_pos h6]
      have hs : runOps [.stSp (2 * (i + 2)) (wr i)] s = { s with mem := writeWord s.mem (slotH s.sp i) (s.g (wr i)) } := by
        simp only [runOps, step, Backend.exec, age_quiet s hq0, slotH]
      rw [hs]
      exact ⟨hq0, rfl, fun _ _ _ => rfl, fun x h => (by rw [hr] at h; cases h), fun _ _ _ => rfl, fun r h => (by rw [hr] at h; cases h), by rw [hr]; simp, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · rw [if_neg h6, if_neg h6, runOps_append]
      obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := fetch_ok hq0 size (i - 6) scr0 (by omega) h2
      generalize runOps (fetchCode size (i - 6) scr0) s = u at k1 k2 k3 k4 k5 k6 k7
      have hs : runOps [.stSp (2 * (i + 2)) scr0] u = { u with mem := writeWord u.mem (slotH u.sp i) (u.g scr0) } := by
        simp only [runOps, step, Backend.exec, age_quiet u k1, slotH]
      rw [hs]
      exact ⟨k1, k2, fun x h _ => k3 x h, fun x h => (by rw [hr] at h; cases h), fun q a _ => k4 q a a, fun r h => (by rw [hr] at h; cases h), by rw [hr]; simp [k2, k5, k6], ⟨k7.1, k7.2, k7.3, k7.4, k7.5⟩⟩

/-- Local `i` is in its home, if it has one. -/
def Arrived (al : Alloc) (e : Nat → Word) (s : St) (i : Nat) : Prop :=
  (∀ r, al.home i = .reg r → s.g r = e i) ∧ (al.home i = .frame → readWord s.mem (slotH s.sp i) = e i) ∧
    ∀ x, al.home i = .adr x → i < 6 → Halves (s.a x) (e i)

omit [Vspa.Backend.Outs] in
/-- **All parameters in their homes**, one after the other. -/
theorem params_ok {al : Alloc} (hal : al.Good) {n np size : Nat} {e : Nat → Word} (hnp : np ≤ n)
    (hmove : ∀ i, i < np → i < 6 → ∀ r, al.home i = .reg r → r.val ≤ i ∨ min np 6 ≤ r.val)
    (hap : ∀ i j, i < np → j < np → i ≠ j → ∀ r, al.home i = .reg r → al.home j ≠ .reg r)
    (hapA : ∀ i j, i < np → j < np → i ≠ j → ∀ x, al.home i = .adr x → al.home j ≠ .adr x) (hring : ∀ i x, al.home i = .adr x → 4 ≤ x.val ∧ x ≠ ta)
    (hsz : size = 2 * (n + 3)) {dir : Nat → Option A} (hdir : ∀ i y, dir i = some y → y.val < 4) :
    ∀ (k i : Nat) (s : St), i + k = np → s.Quiet → Fits s.sp n → size + 2 * (np - 6) ≤ s.sp.toNat → s.sp.toNat < 2 ^ 31 →
    (∀ j, j < i → Arrived al e s j) → (∀ j, i ≤ j → j < np → j < 6 → halved al dir j = none → s.g (wr j) = e j) →
    (∀ j x y, i ≤ j → j < np → halved al dir j = some (x, y) → j < 6 ∧ Halves (s.a y) (e j)) →
    (∀ j, j < np → 6 ≤ j → readWord s.mem (s.sp.toNat - size - 2 * (j - 6 + 1)) = e j) →
    let t := runOps (paramsCode al size k i dir) s
    (∀ j, j < np → Arrived al e t j) ∧ t.Quiet ∧ t.sp = s.sp ∧ (∀ x, x ≠ ta → (∀ j, j < np → al.home j ≠ .adr x) → t.a x = s.a x) ∧ Keeps s t ∧
      (∀ r, r ≠ scr0 → (∀ j, al.home j ≠ .reg r) → t.g r = s.g r) ∧
      ∀ h, (∀ j, j < n → al.home j = .frame → h - h % 2 ≠ slotH s.sp j - slotH s.sp j % 2) → t.mem h = s.mem h := by
  intro k
  induction k with
  | zero =>
    intro i s hk hq _ _ _ ha _ _ _
    exact ⟨fun j hj => ha j (by omega), hq, rfl, fun _ _ _ => rfl, Keeps.refl s, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | succ k ih =>
    intro i s hk hq hf hs1 hs2 ha hr hA hm
    have M := param_ok hal hq (size := size) (np := np) i (by omega) hs1 hs2 (dir := dir) (v := e i) (fun h => by
      split
      · exact hr i (Nat.le_refl i) (by omega) ‹_› h
      · exact hm i (by omega) (by omega)) (fun x y h => (hA i x y (Nat.le_refl i) (by omega) h).2)
    have hl := hf.le
    intro t
    have ht : t = runOps (paramsCode al size k (i + 1) dir) (runOps (paramCode al size i dir) s) := runOps_append _ _ _
    generalize runOps (paramCode al size i dir) s = u at M ht
    have hmem : ∀ h, (al.home i = .frame → h - h % 2 ≠ slotH s.sp i - slotH s.sp i % 2) → u.mem h = s.mem h := fun h hh => by
      rw [M.mem]; split
      · exact writeWord_other _ _ _ _ (hh ‹_›)
      · rfl
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := ih (i + 1) u (by omega) M.quiet (by rw [M.sp]; exact hf)
      (by rw [M.sp]; exact hs1) (by rw [M.sp]; exact hs2)
      (fun j hj => by
        by_cases hji : j = i
        · subst hji
          refine ⟨M.val, fun h => ?_, M.valA⟩
          rw [M.mem, if_pos h, M.sp]; exact readWord_writeWord _ _ _
        · have hA := ha j (by omega)
          refine ⟨fun r h => ?_, fun h => ?_, fun x h h6 => ?_⟩
          rotate_right
          · rw [M.a x (hring j x h).2 (hapA j i (by omega) (by omega) hji x h)]; exact hA.2.2 x h h6
          · rw [M.g r (fun h' => hal.s0 j (by rw [h, h'])) (hap j i (by omega) (by omega) hji r h)]; exact hA.1 r h
          · rw [← hA.2.1 h, M.sp]
            have hne := slot_ne s.sp j i hji (by omega) (by omega)
            simp only [readWord]
            rw [hmem _ (fun _ => by omega), hmem _ (fun _ => by omega)])
      (fun j h1 h2 h3 h4 => by
        have hjv := wr_val j (by omega)
        rw [M.g (wr j) (fun h => by have := congrArg Fin.val h; rw [hjv] at this; have h6 : scr0.val = 6 := rfl; omega) (fun h => by
          have := hmove i (by omega) (by omega) _ h
          rw [hjv] at this; omega)]
        exact hr j (by omega) h2 h3 h4)
      (fun j x y h1 h2 h3 => by
        have h4 := hA j x y (by omega) h2 h3
        have hy : dir j = some y := by
          unfold halved at h3; split at h3
          · next h => cases h3; exact h
          · cases h3
        have hy := hdir j y hy
        rw [M.a y (fun h => by rw [h] at hy; exact absurd hy (by decide)) (fun h => by have := (hring i y h).1; omega)]
        exact h4)
      (fun j h1 h2 => by
        rw [M.sp, ← hm j h1 h2]
        simp only [readWord]
        rw [hmem _ (fun _ => by simp only [slotH]; omega), hmem _ (fun _ => by simp only [slotH]; omega)])
    rw [← ht] at b1 b2 b3 b4 b5 b6 b7
    refine ⟨b1, b2, b3.trans M.sp, fun x hx hh => (b4 x hx hh).trans (M.a x hx (hh i (by omega))), M.keeps.trans b5,
      fun r h1 h2 => (b6 r h1 h2).trans (M.g r h1 (h2 i)), fun h hh => ?_⟩
    rw [b7 h (by rw [M.sp]; exact hh)]
    exact hmem h fun hr => hh i (by omega) hr

/-! ## The exit -/

omit [Vspa.Backend.Outs] in
theorem restore_ok : ∀ (L : List (Nat × Nat)) (s : St), s.Quiet →
    ∃ g', runOps (restoreCode L) s = { s with g := g' } ∧ (∀ r, (∀ p ∈ L, gk p.1 ≠ r) → g' r = s.g r) ∧
      ∀ g0 : G → Word, (∀ p ∈ L, readWord s.mem (slotH s.sp p.2) = g0 (gk p.1)) → ∀ p ∈ L, g' (gk p.1) = g0 (gk p.1)
  | [], s, _ => ⟨s.g, rfl, fun _ _ => rfl, fun _ _ _ h => (nomatch h)⟩
  | (j, k) :: L, s, hq => by
    let s1 : St := { s with g := upd s.g (gk j) (readWord s.mem (slotH s.sp k)) }
    have h1 : runOps (.ldSp (gk j) (2 * (k + 2)) :: nops 3) s = s1 := by
      obtain ⟨hp, hf⟩ := hq
      obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap⟩ := s
      simp only at hp hf; subst hp hf
      simp [nops, runOps, step, Backend.exec, age, St.write, slotH, s1]
    obtain ⟨g', e1, e2, e3⟩ := restore_ok L s1 hq
    refine ⟨g', ?_, fun r hr => ?_, fun g0 hg p hp => ?_⟩
    · show runOps (_ ++ _) s = _; rw [runOps_append, h1, e1]
    · rw [e2 r fun p hp => hr p (List.mem_cons_of_mem _ hp)]
      have := hr (j, k) List.mem_cons_self
      simp [s1, upd, Ne.symm this]
    · by_cases hin : ∃ q ∈ L, gk q.1 = gk p.1
      · obtain ⟨q, hq', he⟩ := hin
        rw [← he]; exact e3 g0 (fun q hq => hg q (List.mem_cons_of_mem _ hq)) q hq'
      · rcases List.mem_cons.mp hp with rfl | hp
        · rw [e2 _ fun q hq h => hin ⟨q, hq, h⟩, ← hg (j, k) List.mem_cons_self]
          simp [s1, upd]
        · exact absurd ⟨p, hp, rfl⟩ hin

omit [Vspa.Backend.Outs] in
/-- The frame given back, the return address in `g7`. -/
theorem tail_ok (fr : Frame) (s : St) (hq : s.Quiet) (hb : (s.sp - BitVec.ofNat 32 fr.size).toNat < 2 ^ 19) :
    runOps (exitTail .soft fr) s = { s with
      sp := s.sp - BitVec.ofNat 32 fr.size
      g := if fr.leaf then s.g else upd s.g linkReg (readWord s.mem (s.sp.toNat - linkHalf)) } := by
  obtain ⟨hp, hf⟩ := hq
  obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap⟩ := s
  simp only at hp hf hb; subst hp hf
  cases hl : fr.leaf <;> simp [exitTail, hl, nops, runOps, step, Backend.exec, age, St.write, cutSp_of hb]

omit [Vspa.Backend.Outs] in
theorem straightL {L : List Op} (h : L.all Op.straight = true) : ∀ op ∈ L, op.straight := List.all_eq_true.mp h

omit [Vspa.Backend.Outs] in
theorem saveCode_straight : ∀ (L : List (Nat × Nat)), ∀ op ∈ saveCode L, op.straight
  | [], _, h => nomatch h
  | (j, k) :: L, op, h => by
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact saveCode_straight L op h

omit [Vspa.Backend.Outs] in
theorem restoreCode_straight : ∀ (L : List (Nat × Nat)), ∀ op ∈ restoreCode L, op.straight
  | [], _, h => nomatch h
  | (j, k) :: L, op, h => by
    rcases List.mem_append.mp h with h | h
    · have : ∀ op ∈ Op.ldSp (gk j) (2 * (k + 2)) :: nops 3, op.straight := by simp [nops, Op.straight]
      exact this op h
    · exact restoreCode_straight L op h

omit [Vspa.Backend.Outs] in
theorem paramCode_straight (al : Alloc) (size i : Nat) (dir : Nat → Option A := fun _ => none) : ∀ op ∈ paramCode al size i dir, op.straight := by
  unfold paramCode fetchCode
  repeat' split
  all_goals simp [nops, Op.straight]

omit [Vspa.Backend.Outs] in
theorem paramsCode_straight (al : Alloc) (size : Nat) : ∀ (k i : Nat) (dir : Nat → Option A := fun _ => none), ∀ op ∈ paramsCode al size k i dir, op.straight
  | 0, _, _, _, h => nomatch h
  | k + 1, i, dir, op, h => by
    rcases List.mem_append.mp h with h | h
    · exact paramCode_straight al size i dir op h
    · exact paramsCode_straight al size k (i + 1) dir op h

omit [Vspa.Backend.Outs] in
theorem exitTail_straight (fr : Frame) : ∀ op ∈ exitTail .soft fr, op.straight := by
  cases hl : fr.leaf <;> simp [exitTail, hl, Op.straight]

/-! ### Where it stores -/

omit [Vspa.Backend.Outs] in
theorem saveCode_put {W : Nat → Prop} {sp : Nat} : ∀ (L : List (Nat × Nat)),
    (∀ p ∈ L, ∀ h, h - h % 2 = sp - 2 * (p.2 + 2) - (sp - 2 * (p.2 + 2)) % 2 → W h) → ∀ op ∈ saveCode L, op.straight ∧ op.movesSp = false ∧ SpPut W sp op
  | [], _, _, h => nomatch h
  | (j, k) :: L, hW, op, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨rfl, rfl, fun _ => ⟨_, _, .inl ⟨rfl, hW _ (List.mem_cons_self ..)⟩⟩⟩
    · exact saveCode_put L (fun p hp => hW p (List.mem_cons_of_mem _ hp)) op h

omit [Vspa.Backend.Outs] in
theorem restoreCode_no : ∀ (L : List (Nat × Nat)), noPut (restoreCode L) = true
  | [] => rfl
  | (_, _) :: L => noPut_append.mpr ⟨rfl, restoreCode_no L⟩

omit [Vspa.Backend.Outs] in
theorem paramCode_put {W : Nat → Prop} {sp : Nat} (al : Alloc) (size i : Nat)
    (hW : ∀ h, h - h % 2 = sp - 2 * (i + 2) - (sp - 2 * (i + 2)) % 2 → W h) : ∀ op ∈ paramCode al size i, op.straight ∧ op.movesSp = false ∧ SpPut W sp op := by
  have fc : ∀ d, ∀ op ∈ fetchCode size (i - 6) d, op.straight ∧ op.movesSp = false ∧ SpPut W sp op := fun d op h => by
    have : op.straight ∧ op.movesSp = false ∧ op.stores = false := by
      revert op; simp [fetchCode, nops, Op.straight, Op.movesSp, Op.stores]
    exact ⟨this.1, this.2.1, fun h => by rw [this.2.2] at h; cases h⟩
  have st : ∀ r, Op.straight (.stSp (2 * (i + 2)) r) ∧ Op.movesSp (.stSp (2 * (i + 2)) r) = false ∧ SpPut W sp (.stSp (2 * (i + 2)) r) :=
    fun r => ⟨rfl, rfl, fun _ => ⟨_, _, .inl ⟨rfl, hW⟩⟩⟩
  intro op h
  unfold paramCode at h
  split at h
  · split at h
    · dsimp only at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact ⟨rfl, rfl, fun h => nomatch h⟩
    · cases h
  · split at h
    · split at h
      · cases h
      · cases List.mem_singleton.mp h; exact ⟨rfl, rfl, fun h => nomatch h⟩
    · exact fc _ op h
  · split at h
    · cases List.mem_singleton.mp h; exact st _
    · rcases List.mem_append.mp h with h | h
      · exact fc _ op h
      · cases List.mem_singleton.mp h; exact st _
  · cases h

omit [Vspa.Backend.Outs] in
theorem paramsCode_put {W : Nat → Prop} {sp : Nat} (al : Alloc) (size n : Nat)
    (hW : ∀ i, i < n → ∀ h, h - h % 2 = sp - 2 * (i + 2) - (sp - 2 * (i + 2)) % 2 → W h) :
    ∀ (k i : Nat), i + k ≤ n → ∀ op ∈ paramsCode al size k i, op.straight ∧ op.movesSp = false ∧ SpPut W sp op
  | 0, _, _, _, h => nomatch h
  | k + 1, i, hk, op, h => by
    rcases List.mem_append.mp h with h | h
    · exact paramCode_put al size i (hW i (by omega)) op h
    · exact paramsCode_put al size n hW k (i + 1) (by omega) op h

/-! ## The function -/

/-- What a function with homes may rely on at its entry: `Gd` meets the free stack at most in the words of its
stack arrays, the arguments are in place, and with arrays `top` is its frame's address. -/
def CalledH (Gd : Nat → Bool) (lim : Word) (al : Alloc) (arr : Bool) (g : Fn) (s : St) (top : Nat) (e : Nat → Word) : Prop :=
  (∀ h, Gd h = true → h < s.sp.toNat ∨ lim.toNat ≤ h ∨ ∃ i, i < g.locals ∧ al.arrays.has i = true ∧
    h - h % 2 = slotH (s.sp + BitVec.ofNat 32 g.frame.size) i - slotH (s.sp + BitVec.ofNat 32 g.frame.size) i % 2) ∧
  ArgsAt g s e ∧ (arr = true → top = 2 * (s.sp + BitVec.ofNat 32 g.frame.size).toNat)

/-- The proof of `g` needs that it touches the data memory only: an address lives halved in an `a` register, or it calls a C routine. -/
def _root_.Vspa.Backend.Mir.Fn.OnData (al : Alloc) (g : Fn) : Prop := (∃ l x, al.home l = .adr x) ∨ Stmt.foreignsOfL g.body ≠ []

/-- A function compiled by `Fn.codeH`, with what its proof needs. -/
structure HomeFn (H : String → Nat → Prop) (prog : Array Op) (ks : List (String × (St → St))) (fnAt : String → Nat)
    (panicAt : Nat) (ar : String → Option Nat) (lim : Word) (ovf : Nat)
    (chk : String → Bool) (need : String → Nat) (al : Alloc) (imm : Binary → Word → Bool) (arr : Bool) (g : Fn) : Prop where
  placed : Placed prog (fnAt g.name) (g.codeH al imm fnAt (fnAt g.name) panicAt lim ovf (chk g.name))
  ok : g.homesOk ar arr al = true
  needAt : NeedAt chk need g
  fits : g.frame.size + g.maxA ≤ lim.toNat
  foreign : ∀ x ∈ Stmt.foreignsOfL g.body, FOkH H ks x

section
variable {P : Program} {prog : Array Op} {ks : List (String × (St → St))} {fnAt : String → Nat}
  {ar : String → Option Nat} {chk : String → Bool} {need : String → Nat} {ovf : Nat}
  {Gd : Nat → Bool} {lim : Word}

/-- The entry check, where there is one: passed, or the run is at `ovf`. -/
theorem chk_run {R : Nat → Prop} {H : String → Nat → Prop} (ck : Bool) (fr : Frame) (F extra : Nat) (hP : Placed prog F (chkCode ck fr lim ovf extra)) (s : St)
    (hpc : s.pc = F) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false) :
    (∃ t, StepsIn R H prog ks s t ∧ t.jump = none ∧ t.trap = false ∧ t.pc = ovf ∧ t.Quiet ∧ t.sp = s.sp ∧ t.rs = s.rs ∧ t.mem = s.mem ∧ ∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∨ ∃ s3, StepsIn R H prog ks s s3 ∧ s3.pc = F + chkLen ck ∧ s3.Quiet ∧ s3.jump = none ∧ s3.trap = false ∧
      s3.sp = s.sp ∧ s3.mem = s.mem ∧ s3.a = s.a ∧ s3.rs = s.rs ∧ (∀ r, r ≠ 6 → s3.g r = s.g r) ∧
      (ck = true → (lim - BitVec.ofNat 32 (fr.size + extra)).ult s.sp = false) := by
  cases ck with
  | false =>
    exact .inr ⟨s, StepsIn.refl s, by simp [chkLen, hpc], hq, hj, ht, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun h => Bool.noConfusion h⟩
  | true =>
    have hrun := check_run prog fr lim ovf F hP s hpc hq hj ht
    have hin : StepsIn R H prog ks s (checked s fr lim ovf F extra) :=
      .segJump (pre := [.fromSp 6, .cmpLim 6 limitSym lim (fr.size + extra), .nop]) (op := .jmpc .hi ovf) hP (by simp [Op.straight]) rfl rfl hpc hj ht rfl hrun
    cases hc : (lim - BitVec.ofNat 32 (fr.size + extra)).ult s.sp with
    | true => exact .inl ⟨_, hin, hj, ht, by simp [checked, hc], hq, rfl, rfl, rfl, fun j hj8 => by
        have : j ≠ 6 := fun h => by rw [h] at hj8; exact absurd hj8 (by decide)
        simp [checked, upd, this]⟩
    | false =>
      exact .inr ⟨_, hin, by simp [checked, hc, chkLen], hq, hj, ht, rfl, rfl, rfl, rfl,
        fun r hr => by simp [checked, upd, hr], fun _ => rfl⟩

/-- **A function with homes meets `FnRunA`**, if the called functions do below the fuel. What `E` says of the entry is at least `CalledH`;
and what `Gd` has beyond the caller's guard `Go` is in the function's own frame. `R` is what follows if that frame fits; only then
does the body run, and only then the premises on `Gd` and on the called functions are needed. -/
theorem home_runA {R : Prop} {o : Pan} {arr : Bool} {Go : Nat → Bool} {E : St → Nat → (Nat → Word) → Prop} {f panicAt : Nat} (hpa : o.full → panicAt = o.exit) (hhi : o.full → lim.toNat ≤ o.hi) (hsmall : prog.size < 2 ^ 32) (hl : lim.toNat < 2 ^ 19)
    (hAr : ∀ g ∈ P, ∀ p, ar g.name = some p → g.params = p)
    (hFn : R → ∀ f', f' < f → ∀ g ∈ P, ar g.name ≠ none →
      FnFam P prog ks chk need o Gd lim (fnAt g.name) arr g f')
    {al : Alloc} {imm : Binary → Word → Bool} (g : Fn)
    (C : HomeFn o.hid prog ks fnAt panicAt ar lim o.ovf chk need al imm arr g)
    (hfree : ∀ j, o.free j → ∀ l, al.home l ≠ .reg j) (hHalf : R → g.OnData al → InData Gd)
    (hR : ∀ s top e, s.sp.toNat + g.frame.size ≤ lim.toNat → E s top e → R)
    (hE : ∀ s top e, s.sp.toNat ≤ lim.toNat → E s top e → CalledH Gd lim al arr g s top e)
    (hGo : ∀ s top e, s.sp.toNat ≤ lim.toNat → E s top e → ∀ h, Go h = false → Gd h = true → s.sp.toNat ≤ h ∧ h < s.sp.toNat + g.frame.size) :
    FnRunA P prog ks chk need o Gd Go lim (fnAt g.name) g E f := by
  intro s top e m r e1 m1 hpc hq hj ht hra hst hneed hAg hsb hev hstk hE' hx hr hna hHid
  have hGoF := hGo s top e hst.1 hE'
  obtain ⟨hGd, hargs, htop⟩ := hE s top e hst.1 hE'
  have K := homesOk_spec C.ok
  let F := fnAt g.name
  let fr : Frame := { g.frame with params := 0 }
  have hsize : g.frame.size = 2 * (g.locals + 3) := rfl
  let sv := saveCode al.saves ++ paramsCode al fr.size g.params 0
  let bodyAt := F + chkLen (chk g.name) + (prologue .soft fr ++ sv).length
  let c0 : HCtx := { al, imm, fnAt, retAt := 0, panicAt }
  let c : HCtx := { c0 with retAt := bodyAt + (Stmt.codeHL c0 bodyAt [] g.body).length }
  have hlen0 : (Stmt.codeHL c0 bodyAt [] g.body).length = (Stmt.codeHL c bodyAt [] g.body).length :=
    Stmt.codeHL_len c0 c rfl rfl g.body _ _ _ _
  have hP : Placed prog F (chkCode (chk g.name) fr lim o.ovf g.maxA ++ ((prologue .soft fr ++ sv) ++
      (Stmt.codeHL c bodyAt [] g.body ++ ((restoreCode al.saves ++ exitTail .soft fr) ++ returnOps .soft)))) := C.placed
  have hP2 := hP.right
  rw [chkCode_length _ _ _ _ g.maxA] at hP2
  -- the check
  rcases chk_run (ks := ks) (R := (o.at s.sp.toNat).In Go) (H := o.hid) (chk g.name) fr F g.maxA hP.left s hpc hq hj ht with
    hO | ⟨s3, r3, p3, q3, j3, t3, sp3, m3, a3, rs3, g3, hfit⟩
  · obtain ⟨t, t1, t2, t3, t4, t5⟩ := hO
    exact .inl ⟨t, t1, t2, t3, .inl t4, fun _ => ⟨t5.1, by rw [t5.2.1]; exact ⟨Nat.le_refl _, by have := hhi ‹_›; have := hst.1; show s.sp.toNat ≤ o.hi; omega⟩, t5.2.2.1, fun j q => t5.2.2.2.2 j (o.free8 j q),
      fun h _ _ => congrFun t5.2.2.2.1 h⟩⟩
  have hroom := (room_body (ks := ks) (Gd := fun _ => false) (sp := s.sp) C.needAt C.fits (fun x hx => ⟨C.foreign x hx, fun _ h => by cases h⟩) hl hneed hfit).1
  have hr1 := hroom.1
  have hrR : R := hR s top e (by omega) hE'
  replace hFn := hFn hrR
  replace hHalf := hHalf hrR
  have hcalls := (room_body (ks := ks) (sp := s.sp) C.needAt C.fits (fun x hx => ⟨C.foreign x hx, hHalf (.inr (List.ne_nil_of_mem hx))⟩) hl hneed hfit).2
  let sp := s.sp + BitVec.ofNat 32 g.frame.size
  have hsp : sp.toNat = s.sp.toNat + g.frame.size := by
    show (s.sp + BitVec.ofNat 32 g.frame.size).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := g.frame.size) (by omega), Nat.mod_eq_of_lt (by omega)]
  have hfits : Fits sp g.locals := ⟨by omega, by omega⟩
  have hcut : cutSp (s.sp + BitVec.ofNat 32 g.frame.size) = s.sp + BitVec.ofNat 32 g.frame.size :=
    cutSp_of (by show sp.toNat < _; omega)
  -- the frame, with the return address in it
  let mL := if g.frame.leaf then s.mem else writeWord s.mem (sp.toNat - linkHalf) (s.g linkReg)
  have hpro : runOps (prologue .soft fr) s3 = { s3 with sp := sp, mem := mL } := by
    have hsl : savesLink .soft fr = !g.frame.leaf := by simp [savesLink, fr]
    unfold prologue
    rw [hsl]
    show runOps (.addSp g.frame.size :: ([] ++ storeLink (!g.frame.leaf))) s3 = _
    have h1 : step s3 (.addSp g.frame.size) = { s3 with sp := sp } := by
      simp only [step, Backend.exec, age_quiet s3 q3, sp, sp3, hcut]
    cases hlf : g.frame.leaf with
    | true => simp only [mL, hlf, storeLink, runOps, h1, Bool.not_true]; rw [← m3]; rfl
    | false =>
      simp only [mL, hlf, storeLink, runOps, h1, Bool.not_false, List.nil_append, if_true, Bool.false_eq_true, if_false]
      simp only [step, Backend.exec, age_quiet { s3 with sp := sp } q3]
      rw [m3, g3 linkReg (by decide)]
  have hmL : ∀ h, h < sp.toNat - 2 ∨ sp.toNat ≤ h → mL h = s.mem h := fun h hh => by
    simp only [mL]; split
    · rfl
    · exact writeWord_other _ _ _ _ (by simp only [linkHalf]; omega)
  -- what a C routine may write unseen is off the frame and off `Gd`
  have hHidG : o.Hid Gd lim sp.toNat := fun m h hh => ⟨(hHid m h hh).1.imp (fun q => by omega) id, by
    cases hd : Gd h with
    | false => rfl
    | true => have := hGoF h (hHid m h hh).2 hd; have := (hHid m h hh).1; omega⟩
  have hHs : ∀ m h, o.hid m h → ∀ i, i < g.locals → h - h % 2 ≠ slotH sp i - slotH sp i % 2 := fun m h hh i hi => by
    have := (hHid m h hh).1; simp only [slotH]; omega
  have hOff : ∀ h, s.sp.toNat ≤ h → h < sp.toNat → ∀ m, ¬ o.hid m h := fun h h1 h2 m hh => by have := (hHid m h hh).1; omega
  -- the saves
  obtain ⟨mS, eS, oS, wS⟩ := save_ok (n := g.locals) al.saves { s3 with sp := sp, mem := mL } q3 hfits.le
    (fun p hp => (K.saves p hp).2.1) K.slots
  simp only at eS oS wS
  -- the parameters
  have hlo : ∀ h, (o.at s.sp.toNat).Out h → h < s.sp.toNat ∨ sp.toNat ≤ h := fun h q =>
    q.imp id fun q => by have := hhi q.1; have q2 : o.hi ≤ h := q.2; omega
  have hOG : ∀ h, (o.at s.sp.toNat).Out h → Go h = false → Gd h = false := fun h hh hg => by
    cases hd : Gd h with
    | false => rfl
    | true => have := hGoF h hg hd; have := hlo h hh; omega
  have hlowS : ∀ h, h < s.sp.toNat ∨ sp.toNat ≤ h → mS h = s.mem h := fun h hh => by
    rw [oS h fun p hp => by have := (K.saves p hp).2.1; simp only [slotH]; omega, hmL h (by omega)]
  have par := params_ok (al := al) K.good (n := g.locals) (np := g.params) (size := g.frame.size) (e := e) K.params K.move K.apart K.apartA K.ring hsize (dir := fun _ => none) (fun _ _ h => nomatch h)
    g.params 0 { s3 with sp := sp, mem := mS } (Nat.zero_add _) q3 hfits (by show _ ≤ sp.toNat; omega) (by show sp.toNat < _; omega)
    (fun j hj => absurd hj (Nat.not_lt_zero _))
    (fun j _ h2 h3 _ => by
      show s3.g (wr j) = _
      rw [g3 _ (fun h => by have := congrArg Fin.val h; rw [wr_val _ (by omega)] at this; have h6 : ((6 : G) : Nat) = 6 := rfl; omega),
        hargs j h2, entryArg, if_pos h3])
    (fun j x y _ _ h => by unfold halved at h; split at h <;> simp_all)
    (fun j h1 h2 => by
      show readWord mS (sp.toNat - _ - _) = _
      rw [hargs j h1, entryArg, if_neg (by omega), show sp.toNat - g.frame.size - 2 * (j - 6 + 1) = s.sp.toNat - 2 * (j - 6 + 1) by omega]
      simp only [readWord]
      rw [hlowS _ (by omega), hlowS _ (by omega)])
  have hrunE : runOps (prologue .soft fr ++ sv) s3 = runOps (paramsCode al g.frame.size g.params 0) { s3 with sp := sp, mem := mS } := by
    rw [runOps_append, hpro]; show runOps (_ ++ _) _ = _; rw [runOps_append, eS]
  have hstE : ∀ op ∈ prologue .soft fr ++ sv, op.straight := fun op h => by
    rcases List.mem_append.mp h with h | h
    · exact prologue_straight .soft fr op h
    · rcases List.mem_append.mp h with h | h
      · exact saveCode_straight _ op h
      · exact paramsCode_straight _ _ _ _ _ op h
  have hrunE' := StepsIn.seg (R := (o.at s.sp.toNat).In Go) (H := o.hid) (ks := ks) hP2.left hstE p3 j3 t3 (fun k _ => by
    -- the frame is claimed first, then every store is in it
    have hW : ∀ k, 2 ≤ k → k ≤ g.frame.size → ∀ h, h - h % 2 = sp.toNat - k - (sp.toNat - k) % 2 → (o.at s.sp.toNat).In Go h :=
      fun k hk1 hk2 h he q w => by have := hlo h w; omega
    have hcode : prologue .soft fr ++ sv = .addSp g.frame.size :: (storeLink (savesLink .soft fr) ++ sv) := rfl
    rw [hcode]
    cases k with
    | zero => exact .refl _
    | succ k =>
      rw [List.take_succ_cons]
      have h1 : step s3 (.addSp g.frame.size) = { s3 with sp := sp } := by
        simp only [step, Backend.exec, age_quiet s3 q3, sp, sp3, hcut]
      show SameOut _ s3.mem (runOps _ (step s3 _)).mem
      rw [h1]
      refine spPuts_mem (storeLink (savesLink .soft fr) ++ sv) { s3 with sp := sp } (fun op h => ?_) k
      rcases List.mem_append.mp h with h | h
      · unfold storeLink at h; split at h
        · cases List.mem_singleton.mp h
          exact ⟨rfl, rfl, fun _ => ⟨_, _, .inl ⟨rfl, hW _ (by decide) (by simp only [linkHalf]; omega)⟩⟩⟩
        · cases h
      · rcases List.mem_append.mp h with h | h
        · exact saveCode_put (W := (o.at s.sp.toNat).In Go) (sp := sp.toNat) al.saves (fun p hp => hW _ (by omega) (by have := (K.saves p hp).2.1; omega)) op h
        · exact paramsCode_put (W := (o.at s.sp.toNat).In Go) (sp := sp.toNat) al _ g.locals (fun i hi => hW _ (by omega) (by omega)) g.params 0 (by have := K.params; omega) op h)
  rw [hrunE] at hrunE'
  simp only at par
  generalize runOps (paramsCode al g.frame.size g.params 0) { s3 with sp := sp, mem := mS } = B at par hrunE'
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := par
  let B' : St := { B with pc := bodyAt }
  have hrunB : StepsIn ((o.at s.sp.toNat).In Go) o.hid prog ks s B' := r3.trans hrunE'
  -- the words of the frame that the body leaves alone
  have hGdf : ∀ h, Gd h = true → s.sp.toNat ≤ h → h < sp.toNat → ∃ i, i < g.locals ∧ al.arrays.has i = true ∧
      h - h % 2 = slotH sp i - slotH sp i % 2 := fun h hg h1 h2 => by
    rcases hGd h hg with h' | h' | h'
    · omega
    · omega
    · exact h'
  have hslot : ∀ i j, i < g.locals → j < g.locals → i ≠ j → slotH sp i - slotH sp i % 2 ≠ slotH sp j - slotH sp j % 2 :=
    fun i j hi hj hij => slot_ne sp i j hij (by omega) (by omega)
  have hsave : ∀ p ∈ al.saves, ∀ h, h - h % 2 = slotH sp p.2 - slotH sp p.2 % 2 → Gd h = false ∧
      ∀ i, i < g.locals → al.home i = .frame → h - h % 2 ≠ slotH sp i - slotH sp i % 2 := fun p hp h he => by
    obtain ⟨-, k2, k3, k4⟩ := K.saves p hp
    refine ⟨?_, fun i hi hr => ?_⟩
    · cases hg : Gd h with
      | false => rfl
      | true =>
        obtain ⟨i, hi, ha, he'⟩ := hGdf h hg (by simp only [slotH] at he; omega) (by simp only [slotH] at he; omega)
        have hip : i = p.2 := Classical.byContradiction fun hne => hslot i p.2 hi k2 hne (he'.symm.trans he)
        rw [hip, k4] at ha; cases ha
    · rw [he]; exact hslot p.2 i k2 hi fun h => k3 (h ▸ hr)
  have hlink : ∀ h, h - h % 2 = sp.toNat - 2 - (sp.toNat - 2) % 2 → Gd h = false ∧
      ∀ i, i < g.locals → h - h % 2 ≠ slotH sp i - slotH sp i % 2 := fun h he => by
    have hne : ∀ i, i < g.locals → h - h % 2 ≠ slotH sp i - slotH sp i % 2 := fun i hi => by simp only [slotH]; omega
    refine ⟨?_, hne⟩
    cases hg : Gd h with
    | false => rfl
    | true =>
      obtain ⟨i, hi, -, he'⟩ := hGdf h hg (by omega) (by omega)
      exact absurd he' (hne i hi)
  have hFr : FrameAt Gd lim c arr g.locals sp top := ⟨hfits, ⟨by omega, hl⟩, by omega, by omega, fun h hg i hi hr he => by
      rcases Nat.lt_or_ge h s.sp.toNat with h' | h'
      · simp only [slotH] at he; omega
      · obtain ⟨j, hj', ha, he'⟩ := hGdf h hg h' (by simp only [slotH] at he; omega)
        have hij : i = j := Classical.byContradiction fun hne => hslot i j hi hj' hne (he.symm.trans he')
        rw [hij, K.arrays j ha] at hr; exact Home.noConfusion hr,
    fun h hg => by
      rcases hGd h hg with h' | h' | ⟨i, hi, -, he⟩
      · exact .inl (by omega)
      · exact .inr h'
      · exact .inl (by have he : h - h % 2 = slotH sp i - slotH sp i % 2 := he
                       simp only [slotH] at he; omega), htop, fun l x h => hHalf (.inl ⟨l, x, h⟩)⟩
  have hBm : ∀ h, Gd h = true → B.mem h = m h := fun h hg => by
    rw [b7 h fun j hj' hr => hFr.apart h hg j hj' hr, oS h fun p hp he => by rw [(hsave p hp h he).1] at hg; cases hg]
    refine (hmL h ?_).trans (hAg h hg)
    rcases Nat.lt_or_ge h (sp.toNat - 2) with h' | h'
    · exact .inl h'
    · refine .inr (Classical.byContradiction fun hc => ?_)
      rw [(hlink h (by omega)).1] at hg; cases hg
  have hA : AtH Gd c sp (Stmt.liveL c.al.dead [] 0 g.body) e m B' := ⟨b3, b2, b5.jump.trans j3, b5.trap.trans t3, fun i hi => by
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
          · rw [k3, if_neg Bool.false_ne_true] at hr; split at hr <;> exact Home.noConfusion hr, hBm⟩
  have hpn : (o.at s.sp.toNat).full → PanAt (o.at s.sp.toNat) lim c g.locals sp := fun q =>
    ⟨hpa q, hfree, by show s.sp.toNat ≤ sp.toNat; omega, hhi q, by have := hhi q; show sp.toNat ≤ o.hi; omega, fun h hh i hi _ => by
      have := hlo h hh
      simp only [slotH]; omega⟩
  -- the body
  have hbody := homes_ok (P := P) (prog := prog) (ks := ks) (chk := chk) (need := need) (ovf := o.at s.sp.toNat) (Gd := Gd) (c := c)
    (sp := sp) (top := top) hpn hFr hHidG hHs K.good K.fused hsmall hAr f hFn |>.2 g.body e m r e1 m1 bodyAt [] [] 0 B' hx
    hna K.frag K.body (fun d => by simp only [List.getD_nil]; exact Below.zero _) (Below.zero _) hP2.right.left rfl hcalls hA
  rcases hbody with hO | ⟨T, rT, AT, KT, pT, vT⟩
  · exact .inl (PanRun.preS hrunB (fun q => ⟨b5.rs.trans rs3, fun j w => by
      have w8 := o.free8 j w
      have w6 : j ≠ 6 := fun h => by rw [h] at w8; exact absurd w8 (by decide)
      exact (b6 j w6 ((hpn q).free j w)).trans (g3 j w6), fun h hh _ =>
      (b7 h fun i hi _ => by have := hlo h hh.2; simp only [slotH]; omega).trans (hlowS h (hlo h hh.2))⟩) (PanRun.guard hOG hO))
  have hrv : ∃ v, r = .ret v := hr.resolve_left fun h => by subst h; exact vT
  obtain ⟨v, rfl⟩ := hrv
  -- the exit
  have hPx := hP2.right.right
  rw [← hlen0] at hPx
  have hpT : T.pc = bodyAt + (Stmt.codeHL c0 bodyAt [] g.body).length := pT
  obtain ⟨gR, eR, oR, wR⟩ := restore_ok al.saves T AT.quiet
  have hstX : ∀ op ∈ restoreCode al.saves ++ exitTail .soft fr, op.straight := fun op h => by
    rcases List.mem_append.mp h with h | h
    · exact restoreCode_straight _ op h
    · exact exitTail_straight fr op h
  have hrunX := StepsIn.seg0 (R := (o.at s.sp.toNat).In Go) (H := o.hid) (ks := ks) hPx.left hstX hpT AT.jump AT.trap
    (noPut_append.mpr ⟨restoreCode_no _, by cases hl : fr.leaf <;> simp [exitTail, hl, noPut, Op.stores]⟩)
  rw [runOps_append, eR, tail_ok fr { T with g := gR } AT.quiet (by
    show (T.sp - BitVec.ofNat 32 g.frame.size).toNat < _; rw [AT.sp]
    show (s.sp + BitVec.ofNat 32 g.frame.size - BitVec.ofNat 32 g.frame.size).toNat < _
    rw [BitVec.add_sub_cancel]; omega)] at hrunX
  have hTsp := AT.sp
  -- the saved registers and the return address
  have hBS : ∀ h, Gd h = false → (o.at sp.toNat).Kept h → (∀ i, i < g.locals → al.home i = .frame → h - h % 2 ≠ slotH sp i - slotH sp i % 2) →
      T.mem h = mS h := fun h hg hh hn => (KT.mem h hh hg hn).trans (b7 h hn)
  have hsvW : ∀ p ∈ al.saves, readWord T.mem (slotH T.sp p.2) = s.g (gk p.1) := fun p hp => by
    have k1 := K.saves p hp
    have hw := wS p hp
    rw [hTsp]
    have e8 := gk_val k1.1
    rw [show s.g (gk p.1) = s3.g (gk p.1) from (g3 _ fun h => by rw [h] at e8; have h6 : ((6 : G) : Nat) = 6 := rfl; omega).symm, ← hw]
    have k := fun h he => hsave p hp h he
    simp only [readWord]
    rw [hBS _ (k _ (by omega)).1 ⟨hOff _ (by simp only [slotH]; omega) (by simp only [slotH]; omega), .inl (by simp only [slotH]; show _ < sp.toNat; omega)⟩ (k _ (by omega)).2,
      hBS _ (k _ (by omega)).1 ⟨hOff _ (by simp only [slotH]; omega) (by simp only [slotH]; omega), .inl (by simp only [slotH]; show _ < sp.toNat; omega)⟩ (k _ (by omega)).2]
  have hg8 : ∀ j : G, 8 ≤ j.val → gR j = s.g j := fun j hj8 => by
    have hjk : j = gk (j.val - 8) := Fin.ext (by rw [gk_val (by have := j.isLt; omega)]; omega)
    by_cases hin : ∃ p ∈ al.saves, gk p.1 = j
    · obtain ⟨p, hp, rfl⟩ := hin
      exact wR s.g hsvW p hp
    · rw [oR j fun p hp h => hin ⟨p, hp, h⟩]
      have hno : ∀ l, al.home l ≠ .reg j := by
        rcases K.saved (j.val - 8) (by have := j.isLt; omega) with ⟨n, hn⟩ | h
        · exact absurd ⟨_, hn, hjk.symm⟩ hin
        · rw [hjk]; exact h
      rw [KT.g j (.inl hj8) hno]
      show B.g j = _
      rw [b6 j (fun h => by subst h; revert hj8; decide) hno]
      exact g3 j fun h => by subst h; revert hj8; decide
  have hno7 : ∀ p ∈ al.saves, gk p.1 ≠ linkReg := fun p hp h => by
    have := congrArg Fin.val h; rw [gk_val (K.saves p hp).1] at this; have h7 : linkReg.val = 7 := rfl; omega
  have hlk : (if fr.leaf then gR else upd gR linkReg (readWord T.mem (T.sp.toNat - linkHalf))) linkReg = s.g linkReg := by
    show (if g.frame.leaf then gR else _) linkReg = _
    cases hlf : g.frame.leaf with
    | true =>
      have hc : Stmt.callsL g.body = false := by simpa [Fn.frame] using hlf
      rw [if_pos rfl, oR _ hno7, KT.g linkReg (.inr ⟨rfl, hc⟩) (K.link hc)]
      show B.g linkReg = _
      rw [b6 linkReg (by decide) (K.link hc)]
      exact g3 linkReg (by decide)
    | false =>
      rw [if_neg (by simp)]
      simp only [upd, if_true]
      have k := hlink
      have hmS : ∀ h, h - h % 2 = sp.toNat - 2 - (sp.toNat - 2) % 2 → T.mem h = mL h := fun h he => by
        rw [hBS h (k h he).1 ⟨hOff _ (by omega) (by omega), .inl (by show _ < sp.toNat; omega)⟩ fun i hi _ => (k h he).2 i hi]
        exact oS h fun p hp => (k h he).2 p.2 (K.saves p hp).2.1
      rw [hTsp]
      have : readWord T.mem (sp.toNat - linkHalf) = readWord mL (sp.toNat - linkHalf) := by
        simp only [readWord, linkHalf]
        rw [hmS _ (by omega), hmS _ (by omega)]
      rw [this]
      simp only [mL, hlf, Bool.false_eq_true, if_false]
      exact readWord_writeWord _ _ _
  have hsub : T.sp - BitVec.ofNat 32 fr.size = s.sp := by rw [hTsp]; exact BitVec.add_sub_cancel _ _
  -- the return
  have hP3 := hPx.right.three
  let gX := if fr.leaf then gR else upd gR linkReg (readWord T.mem (T.sp.toNat - linkHalf))
  refine .inr ⟨{ T with sp := s.sp, g := gX, pc := (s.g linkReg).toNat }, (hrunB.trans (rT.mono (Pan.In.guard hOG))).trans (hrunX.trans (.jump3 rfl hP3.1 hP3.2.1 hP3.2.2 rfl AT.jump AT.trap fun f' => ?_)), rfl,
    KT.rs.trans (b5.rs.trans rs3), rfl, ?_, fun h hh hg => ?_, fun j hj' => ?_, fun x hx => ?_, AT.quiet, AT.jump, AT.trap, AT.agree⟩
  · refine (run_jmpR prog { T with sp := T.sp - BitVec.ofNat 32 fr.size, g := gX, pc := _ } _ f' linkReg rfl hP3.1 hP3.2.1 hP3.2.2 AT.quiet AT.jump AT.trap (by show retOk prog (gX linkReg).toNat = true; rw [show gX linkReg = _ from hlk]; exact hra)).trans ?_
    show Backend.run prog f' { T with sp := T.sp - BitVec.ofNat 32 fr.size, g := gX, pc := (gX linkReg).toNat } = _
    rw [show gX linkReg = _ from hlk, hsub]
  · show (if fr.leaf then gR else _) (wr 0) = v
    have h0 : gR (wr 0) = v := (oR _ fun p hp h => by
      have := congrArg Fin.val h; rw [gk_val (K.saves p hp).1] at this; have h7 : (wr 0).val = 0 := rfl; omega).trans vT
    split
    · exact h0
    · simp only [upd, show wr 0 ≠ linkReg by decide, if_false]; exact h0
  · show T.mem h = _
    rw [hBS h (hOG h hh.2 hg) (hh.low (o := o) (by omega)) fun i hi _ => by have := hlo h hh.2; simp only [slotH]; omega]
    exact hlowS h (hlo h hh.2)
  · show (if fr.leaf then gR else _) j = _
    split
    · exact hg8 j hj'
    · simp only [upd, show j ≠ linkReg from fun h => by subst h; revert hj'; decide, if_false]; exact hg8 j hj'
  · exact (KT.a x hx).trans ((b4 x (a12_ne_ta x hx) (fun j _ h => by have := (Alloc.home_adr h).1; omega)).trans (congrFun a3 x))

/-- With one guard. -/
theorem home_runP {o : Pan} {arr : Bool} {f panicAt : Nat} (hpa : o.full → panicAt = o.exit) (hhi : o.full → lim.toNat ≤ o.hi) (hsmall : prog.size < 2 ^ 32) (hl : lim.toNat < 2 ^ 19)
    (hAr : ∀ g ∈ P, ∀ p, ar g.name = some p → g.params = p)
    (hFn : ∀ f', f' < f → ∀ g ∈ P, ar g.name ≠ none →
      FnFam P prog ks chk need o Gd lim (fnAt g.name) arr g f')
    {al : Alloc} {imm : Binary → Word → Bool} (g : Fn)
    (C : HomeFn o.hid prog ks fnAt panicAt ar lim o.ovf chk need al imm arr g)
    (hfree : ∀ j, o.free j → ∀ l, al.home l ≠ .reg j) (hHalf : g.OnData al → InData Gd) :
    FnRunP P prog ks chk need o Gd lim (fnAt g.name) g (CalledH Gd lim al arr g) f :=
  home_runA (R := True) hpa hhi hsmall hl hAr (fun _ => hFn) g C hfree (fun _ => hHalf) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ h => h) fun _ _ _ _ _ h h1 h2 => by rw [h1] at h2; cases h2

/-- **Every called function of a program of functions with homes**, stack arrays included, at every fuel and for every guard. -/
theorem home_fam {o : Pan} {arr : Bool} {panicAt : Nat} (hpa : o.full → panicAt = o.exit) (hhi : o.full → lim.toNat ≤ o.hi)
    (hsmall : prog.size < 2 ^ 32) (hl : lim.toNat < 2 ^ 19) (hAr : ∀ g ∈ P, ∀ p, ar g.name = some p → g.params = p) {H : Prop}
    (hP : ∀ g ∈ P, ar g.name ≠ none → ∃ al imm, HomeFn o.hid prog ks fnAt panicAt ar lim o.ovf chk need al imm arr g ∧
      (∀ j, o.free j → ∀ l, al.home l ≠ .reg j) ∧ (g.OnData al → H)) :
    ∀ f (Gd : Nat → Bool), (H → Small Gd lim) → ∀ g ∈ P, ar g.name ≠ none →
      FnFam P prog ks chk need o Gd lim (fnAt g.name) arr g f := by
  intro f
  induction f using Nat.strongRecOn with
  | _ f ih =>
    intro Gd hGt g hg hne
    obtain ⟨al, imm, C, hfree, hH⟩ := hP g hg hne
    have K := homesOk_spec C.ok
    have hsz : g.frame.size = 2 * (g.locals + 3) := rfl
    have hfit := C.fits
    refine ⟨fun ha => ?_, fun t0 => ?_⟩
    · cases h : arr with
      | true => rfl
      | false => have := K.frag; rw [h] at this; rw [noAddr_of_okH this] at ha; cases ha
    -- its arrays are in the data memory if its frame fits
    have isArr : ∀ x, g.arrAt t0 x = true → arr = true := fun x hx => by
      cases h' : arr with
      | true => rfl
      | false => have := K.frag; rw [h'] at this; have := noAddr_of_okH this; rw [(Fn.arrAt_iff.mp hx).1] at this; cases this
    have hG1 : (arr = true → t0 ≤ 2 * lim.toNat) → H → Small (plus Gd (g.arrAt t0)) lim := fun h1 h => ⟨fun x hx => by
      simp only [plus, Bool.or_eq_true] at hx
      rcases hx with hx | hx
      · exact (hGt h).guard x hx
      · have := h1 (isArr x hx)
        have := (hGt h).lim
        obtain ⟨-, -, i, -, -, h3⟩ := Fn.arrAt_iff.mp hx
        omega, (hGt h).lim⟩
    -- a word of an array: its local, and where it is
    have word : ∀ (s : St) h, t0 = 2 * (s.sp.toNat + g.frame.size) → g.arrAt t0 h = true → ∃ i, i < g.locals ∧ al.arrays.has i = true ∧
        h / 2 = (s.sp.toNat + g.frame.size - 2 * (i + 2)) / 2 := fun s h ht hh => by
      obtain ⟨h1, -, i, h2, h3, h4⟩ := Fn.arrAt_iff.mp hh
      exact ⟨i, h2, K.isArr h1 i h2 h3, by omega⟩
    refine home_runA (R := arr = true → t0 ≤ 2 * lim.toNat) hpa hhi hsmall hl hAr (fun r f' hf' => ih f' hf' _ (hG1 r)) g C hfree
      (fun r h => (hG1 r (hH h)).guard) (fun s top e hfit hC ha => by have := hC.2.2.2 ha; omega) ?_ ?_
    · rintro s top e hsl ⟨hG, hargs, rfl, ht⟩
      have hsp : (s.sp + BitVec.ofNat 32 g.frame.size).toNat = s.sp.toNat + g.frame.size := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := g.frame.size) (by omega), Nat.mod_eq_of_lt (by omega)]
      refine ⟨fun h hh => ?_, hargs, fun ha => by rw [hsp]; exact ht ha⟩
      simp only [plus, Bool.or_eq_true] at hh
      rcases hh with hh | hh
      · exact (hG h hh).imp id .inl
      · have ha : arr = true := by
          cases h' : arr with
          | true => rfl
          | false => have := K.frag; rw [h'] at this; have := noAddr_of_okH this; rw [(Fn.arrAt_iff.mp hh).1] at this; cases this
        obtain ⟨i, h1, h2, h3⟩ := word s h (ht ha) hh
        exact .inr (.inr ⟨i, h1, h2, by simp only [slotH]; rw [hsp]; omega⟩)
    · rintro s top e - ⟨-, -, rfl, ht⟩ h h1 hh
      simp only [plus, h1, Bool.false_or] at hh
      have ha : arr = true := by
        cases h' : arr with
        | true => rfl
        | false => have := K.frag; rw [h'] at this; have := noAddr_of_okH this; rw [(Fn.arrAt_iff.mp hh).1] at this; cases this
      obtain ⟨i, h2, -, h3⟩ := word s h (ht ha) hh
      omega

/-- **A function with homes meets `FnRun`**, if the called functions do below the fuel. -/
theorem home_run {arr : Bool} {f panicAt : Nat} (hsmall : prog.size < 2 ^ 32) (hl : lim.toNat < 2 ^ 19)
    (hAr : ∀ g ∈ P, ∀ p, ar g.name = some p → g.params = p)
    (hFn : ∀ f', f' < f → ∀ g ∈ P, ar g.name ≠ none →
      FnFam P prog ks chk need (Pan.only ovf) Gd lim (fnAt g.name) arr g f')
    {al : Alloc} {imm : Binary → Word → Bool} (g : Fn)
    (C : HomeFn noHid prog ks fnAt panicAt ar lim ovf chk need al imm arr g)
    (hHalf : g.OnData al → InData Gd) :
    FnRun P prog ks chk need ovf Gd lim (fnAt g.name) g (CalledH Gd lim al arr g) f :=
  (home_runP (o := Pan.only ovf) (fun h => h.elim) (fun h => h.elim) hsmall hl hAr hFn g C (fun _ h => h.elim) hHalf).toFnRun

/-- A called function with homes, in a program without stack arrays: the right side of `Linked.fn`. -/
theorem home_linked {f panicAt : Nat} (hsmall : prog.size < 2 ^ 32) (hl : lim.toNat < 2 ^ 19)
    (hAr : ∀ g ∈ P, ∀ p, ar g.name = some p → g.params = p) (hNA : ∀ g ∈ P, ar g.name ≠ none → Stmt.takesAddrL g.body = false) {al : Alloc} {imm : Binary → Word → Bool} (g : Fn)
    (C : HomeFn noHid prog ks fnAt panicAt ar lim ovf chk need al imm false g)
    (hHalf : g.OnData al → InData Gd)
    (hFn : ∀ f', f' < f → ∀ g ∈ P, ar g.name ≠ none →
      FnRun P prog ks chk need ovf Gd lim (fnAt g.name) g (Called Gd lim g) f') :
    FnRun P prog ks chk need ovf Gd lim (fnAt g.name) g (Called Gd lim g) f :=
  fun s top e m v e1 m1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hE hx =>
    home_run hsmall hl hAr (fun f' h g hg ha => FnFam.of_plain (hNA g hg ha) (hFn f' h g hg ha).toP) g C hHalf s top e m v e1 m1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      ⟨fun h hg => (hE.1 h hg).imp id .inl, hE.2, fun h => Bool.noConfusion h⟩ hx

end

end Vspa.Backend.Mir
