/-
Symbolic execution of the machine (docs/PROOFS.md).

Recipe: concrete control, symbolic data.
* The program is a literal (`Proofs/Programs/*.lean`, linked to the source by `*_load`).
* The state is `{ s with <control fields> := <constants>, a := #[…], g := #[…] }`: every
  field that decides control flow is a constant, the data (`s.dmem`, `s.vra`, register values)
  stays symbolic.
* `cbv` (Lean's proof-producing call-by-value evaluator) runs the bundles. The operations on
  symbolic data below are `cbv_opaque`, so they stay as atoms instead of being unfolded into
  their implementation; ground arguments are still computed.
* The machine never branches on data (data-dependent faults only enter `St.fault`), so the run
  evaluates to `.ok <state>` up to the final `match fault`, whose conditions (alignment, …)
  are discharged once with `simp` from the preconditions; a second `cbv` finishes.
-/
import VspaModel.Machine.Run

namespace Vspa.Proofs

open Vspa Vspa.Machine

/-! ## What `cbv` must not unfold -/

attribute [cbv_opaque] Std.HashMap.getD Std.HashMap.contains Std.HashSet.contains
  BitVec.toNat BitVec.add BitVec.and Nat.mod Nat.div Array.get!Internal

attribute [cbv_opaque] Std.HashMap.insert Std.HashSet.insert Std.HashSet.erase brAddr Nat.mul Nat.add

/- The NCO state (`St.nco`) only flows through kernels without NCO ops: `landNco` and `age`
apply these to it every bundle; kept opaque, the field stays a closed term that no proof reads. -/
attribute [cbv_opaque] Nco.land Nco.age

/-- A literal increment is a number again (`set.loop` counts, …). -/
@[cbv_eval] theorem toNat_ofFin_lit (x : Fin (2 ^ 32)) : BitVec.toNat (BitVec.ofFin x) = x.val := rfl

/-- The bit-reversal latch (`St.br`) is read right after it was written. -/
@[cbv_eval] theorem hashMap_getElem?_insert_self {β : Type} (m : Std.HashMap Nat β) (k : Nat) (v : β) :
    (m.insert k v)[k]? = some v := Std.HashMap.getElem?_insert_self

/-- An array as the literal of its first `n` entries (the normal form of the VRA for `cbv`). -/
def lit {α : Type} [Inhabited α] (A : Array α) (n : Nat) : Array α :=
  ((List.range n).map (fun i => A[i]!)).toArray

theorem lit_eq {α : Type} [Inhabited α] (A : Array α) (n : Nat) (h : A.size = n) : lit A n = A := by
  subst h; apply Array.ext
  · simp [lit]
  · intro i h1 h2; simp [lit] at h1 ⊢; simp [getElem!_pos, h2]

/-- Reading a literal array (the register files after normalisation) still evaluates. -/
@[cbv_eval] theorem get!Internal_mk {α : Type} [Inhabited α] (l : List α) (i : Nat) :
    (Array.mk l).get!Internal i = l[i]! := by
  rw [Array.get!Internal_eq_getElem!, List.getElem!_toArray]

/-- Post-increments fold: `(x + c₁) + c₂ = x + (c₁ + c₂)` for literal increments, so a pointer
after n steps is `base + n·step`. -/
@[cbv_eval] theorem add_lit_lit (x : Word) (a b : Fin (2 ^ 32)) :
    BitVec.add (BitVec.add x (BitVec.ofFin a)) (BitVec.ofFin b) = BitVec.add x (BitVec.ofFin (a + b)) := by
  show x + BitVec.ofFin a + BitVec.ofFin b = x + BitVec.ofFin (a + b)
  rw [BitVec.add_assoc]; rfl

/-! ## Normal form of the initial state -/

theorem Array.eq_lit12 {α : Type} [Inhabited α] (A : Array α) (h : A.size = 12) :
    A = #[A[0]!, A[1]!, A[2]!, A[3]!, A[4]!, A[5]!, A[6]!, A[7]!, A[8]!, A[9]!, A[10]!, A[11]!] := by
  rcases A with ⟨l⟩
  simp only [List.size_toArray] at h
  match l, h with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11], _ => rfl

theorem Array.eq_lit3 {α : Type} [Inhabited α] (A : Array α) (h : A.size = 3) :
    A = #[A[0]!, A[1]!, A[2]!] := by
  rcases A with ⟨l⟩
  simp only [List.size_toArray] at h
  match l, h with
  | [x0, x1, x2], _ => rfl

theorem Array.eq_lit20 {α : Type} [Inhabited α] (A : Array α) (h : A.size = 20) :
    A = #[A[0]!, A[1]!, A[2]!, A[3]!, A[4]!, A[5]!, A[6]!, A[7]!, A[8]!, A[9]!, A[10]!, A[11]!,
          A[12]!, A[13]!, A[14]!, A[15]!, A[16]!, A[17]!, A[18]!, A[19]!] := by
  rcases A with ⟨l⟩
  simp only [List.size_toArray] at h
  match l, h with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19], _ => rfl

/-- A state at a routine entry: nothing in flight, no loop, no pending jump, no fault, the
register files of their fixed sizes. (The bundle counter `k` is free: pipeline timing is
relative, see `Snap.age`.) -/
structure Fresh (s : St) : Prop where
  a_size   : s.a.size = 20
  g_size   : s.g.size = 12
  snaps_size : s.snaps.size = 3
  halted   : s.halted = false
  jump     : s.jump = none
  loops    : s.loops = []
  sload    : s.sload = []
  inflight : s.inflight = []
  fault    : s.fault = none
  /-- The VRA has its architectural size (8 registers of 32 words, 512 halfword flags). -/
  vra_size : s.vra.size = 256
  vraU_size : s.vraU.size = 512

/-- The normal form that `cbv` can run: control constants, literal register files. -/
def freshSt (s : St) (pc : Nat) : St :=
  { s with pc := pc, halted := false, jump := none, loops := [], sload := [], inflight := [],
           fault := none,
           a := #[s.a[0]!, s.a[1]!, s.a[2]!, s.a[3]!, s.a[4]!, s.a[5]!, s.a[6]!, s.a[7]!, s.a[8]!,
                  s.a[9]!, s.a[10]!, s.a[11]!, s.a[12]!, s.a[13]!, s.a[14]!, s.a[15]!, s.a[16]!,
                  s.a[17]!, s.a[18]!, s.a[19]!],
           g := #[s.g[0]!, s.g[1]!, s.g[2]!, s.g[3]!, s.g[4]!, s.g[5]!, s.g[6]!, s.g[7]!, s.g[8]!,
                  s.g[9]!, s.g[10]!, s.g[11]!],
           snaps := #[s.snaps[0]!, s.snaps[1]!, s.snaps[2]!] }

theorem Fresh.eq {s : St} (h : Fresh s) (pc : Nat) : { s with pc := pc } = freshSt s pc := by
  have ha := Array.eq_lit20 s.a h.a_size
  have hg := Array.eq_lit12 s.g h.g_size
  have hn := Array.eq_lit3 s.snaps h.snaps_size
  rcases s with ⟨a, g, creg, vra, vraU, rag, sprec, auPrec, vPrec, mode, snaps, ops, inflight, sload,
    dataReg, dmem, dmemU, loops, br, rot, loopCnt, pc0, k, jump, halted, notes, fault, nco⟩
  obtain ⟨_, _, _, hh, hj, hl, hs, hi, hf, _, _⟩ := h
  simp only at hh hj hl hs hi hf ha hg hn
  subst hh hj hl hs hi hf
  simp only [freshSt]
  rw [← ha, ← hg, ← hn]

/-- The entries of `arr` below `n` whose index is not in `clob`, in index order: what a
routine that may write only the registers `clob` keeps (stated as a list so that a symbolic
run closes it with `rfl`). -/
def kept (clob : List Nat) (n : Nat) (arr : Array Word) : List Word :=
  ((List.range n).filter (fun i => !clob.contains i)).map (arr[·]!)

theorem kept_get {clob : List Nat} {n : Nat} {x y : Array Word} (h : kept clob n x = kept clob n y)
    (i : Nat) (hi : i < n) (hc : i ∉ clob) : x[i]! = y[i]! := by
  unfold kept at h
  rw [List.map_inj_left] at h
  apply h
  simp [List.mem_filter, hi, hc]

/-- `run` of a program whose labels are known starts with `runFuel` at the entry. -/
theorem run_eq (p : MProg) (entry : String) (s : St) (e : Nat) (h : p.labels.lookup entry = some e)
    (fuel : Nat) : run p entry s fuel = runFuel p fuel { s with pc := e } := by
  simp [run, h]

/-- An `Except.map` result gives the run's final state. -/
theorem Except.exists_of_map {α β : Type} {e : Except String α} {f : α → β} {b : β}
    (h : e.map f = .ok b) : ∃ t, e = .ok t ∧ f t = b := by
  cases e with
  | error m => simp [Except.map] at h
  | ok t => exact ⟨t, rfl, by simpa [Except.map] using h⟩

/-! ## Pointer arithmetic: the facts the fault conditions and the loaded addresses need -/

/-- An even base plus an increment that does not wrap keeps the increment's parity. -/
theorem addr_mod2 (x c : Word) (hx : x.toNat % 2 = 0) (hc : x.toNat + c.toNat < 2 ^ 32) :
    Nat.mod (BitVec.toNat (BitVec.add x c)) 2 = Nat.mod c.toNat 2 := by
  show (x + c).toNat % 2 = c.toNat % 2
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hc]
  omega

/-- The word address of `base + c` for an even base and an even, non-wrapping increment. -/
theorem addr_div2 (x c : Word) (hx : x.toNat % 2 = 0) (hc : x.toNat + c.toNat < 2 ^ 32)
    (he : Nat.mod c.toNat 2 = 0) :
    Nat.div (BitVec.toNat (BitVec.add x c)) 2 = Nat.div x.toNat 2 + Nat.div c.toNat 2 := by
  show (x + c).toNat / 2 = x.toNat / 2 + c.toNat / 2
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hc]
  have : c.toNat % 2 = 0 := he
  omega

/-! ## Runs in pieces: `steps` and the loop lemma

`runFuel` checks `halted` before each bundle. `steps p n` runs exactly `n` bundles and fails if
the routine had already returned, so a run splits into pieces (prologue, one loop iteration,
epilogue) that are proved one at a time and glued with `runFuel_of_steps`. -/

/-- Exactly `n` bundles, none of them after the routine has returned. -/
def steps (p : MProg) : Nat → St → M St
  | 0, s => pure s
  | n + 1, s => if s.halted then throw "halted" else step p s >>= steps p n

theorem steps_zero (p : MProg) (s : St) : steps p 0 s = .ok s := rfl

theorem steps_add (p : MProg) (m n : Nat) (s : St) :
    steps p (m + n) s = steps p m s >>= steps p n := by
  induction m generalizing s with
  | zero => simp [steps]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [steps]
    split
    · rfl
    · cases step p s with
      | error e => rfl
      | ok t => exact ih t

theorem steps_trans {p : MProg} {m n : Nat} {s t u : St}
    (h1 : steps p m s = .ok t) (h2 : steps p n t = .ok u) : steps p (m + n) s = .ok u := by
  rw [steps_add, h1]; exact h2

/-- A run that has done `n` bundles continues from where they left the state. -/
theorem runFuel_of_steps {p : MProg} {n : Nat} {s t : St} (h : steps p n s = .ok t) (f : Nat) :
    runFuel p (n + f) s = runFuel p f t := by
  induction n generalizing s with
  | zero => cases h; simp
  | succ n ih =>
    simp only [steps] at h
    split at h
    · cases h
    · rename_i hh
      cases hs : step p s with
      | error e => rw [hs] at h; cases h
      | ok s1 =>
        rw [hs] at h
        rw [show n + 1 + f = (n + f) + 1 by omega]
        simp only [runFuel, hh, hs, Bool.false_eq_true, if_false]
        exact ih h

/-- A returned routine without a fault ends the run with its state. -/
theorem runFuel_halted (p : MProg) (f : Nat) (t : St) (hh : t.halted = true) (hf : t.fault = none) :
    runFuel p (f + 1) t = .ok t := by
  simp [runFuel, hh, hf]; rfl

/-- **The loop lemma.** If one iteration (`L` bundles) takes the invariant of iteration `i` to
that of `i + 1` for every `i < N`, then `i` iterations take `I 0` to `I i`. -/
theorem iterate {p : MProg} {I : Nat → St → Prop} {L N : Nat}
    (h : ∀ i, i < N → ∀ t, I i t → ∃ t', steps p L t = .ok t' ∧ I (i + 1) t') :
    ∀ i, i ≤ N → ∀ t, I 0 t → ∃ t', steps p (i * L) t = .ok t' ∧ I i t' := by
  intro i
  induction i with
  | zero => intro _ t ht; exact ⟨t, by rw [Nat.zero_mul]; rfl, ht⟩
  | succ i ih =>
    intro hi t ht
    obtain ⟨t1, h1, hI1⟩ := ih (by omega) t ht
    obtain ⟨t2, h2, hI2⟩ := h i (by omega) t1 hI1
    exact ⟨t2, by rw [Nat.succ_mul]; exact steps_trans h1 h2, hI2⟩

end Vspa.Proofs
