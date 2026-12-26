/-
Filling a stack array by lines (docs/BACKEND.md): a MIR → MIR pass for `[k; n]`.

`FromRattle` writes `[k; n]` as a loop over the words, about 50 bundles each. Where the array
starts at a line, `n` is a multiple of 32 and `k` is a known constant, `Fn.fill` lets that loop
write the last line only and copies it down with the proved kernel `Mir.copy` (`pf_copy_sx`), each
copy as long as what is filled so far. Down, not up: the kernel reads a few lines past its source,
so its source has to lie behind its destination (`CpPre.disjoint`).

What is known of the locals (`Facts`: a constant, or a multiple of 128) is collected in one pass over
the statements before the loop. The locals that the loop leaves behind get the same values as before.

`fill_exec`: wherever the guarded interpreter `execG` gives the old program a result, it gives the
new one the same result, locals and memory. The guard matters: it says that the kernel's
precondition holds at each of the new calls, not only that its meaning fits.
-/
import VspaModel.Backend.Driver
import VspaModel.Backend.ProgPass
import VspaModel.Backend.KernelSem
import VspaModel.Proofs.CopyWord

namespace Vspa.Backend.Mir

open Vspa.Backend
open Vspa.Proofs (copyWord)

/-! ## What is known of the locals -/

inductive Fact where
  | const (k : Word)
  /-- A multiple of 128: a byte address where a line starts. -/
  | line
  deriving Repr, DecidableEq

def Fact.Holds : Fact → Word → Prop
  | .const k, v => v = k
  | .line, v => v.toNat % 128 = 0

abbrev Facts := List (Nat × Fact)

def Facts.Hold (F : Facts) (e : Nat → Word) : Prop := ∀ x ∈ F, x.2.Holds (e x.1)

def Facts.drop (F : Facts) (l : Nat) : Facts := F.filter (·.1 != l)

/-- What is known of a value. -/
def Rvalue.facts (F : Facts) : Rvalue → List Fact
  | .use (.const k) => [.const k]
  | .use (.loc a) => (F.filter (·.1 == a)).map (·.2)
  | .binary .and _ (.const k) => if k.toNat % 128 = 0 then [.line] else []
  | _ => []

/-- What is known after a statement. -/
def Stmt.facts (F : Facts) : Stmt → Facts
  | .assign l rv => (rv.facts F).map (l, ·) ++ F.drop l
  | .store .. => F
  | .call l _ _ => F.drop l
  | _ => []

/-! ## The loop, and what takes its place -/

/-- A fill loop: `n` words `v` from the byte address `b` on, `i` counts, `t`, `o`, `q` are its temporaries. -/
structure FillLoop where
  (b v i t o q n : Nat)

def FillLoop.body (s : FillLoop) : List Stmt :=
  [.assign s.t (.binary .isBelow (.loc s.i) (.const (BitVec.ofNat 32 s.n))),
   .cond (.loc s.t) [] [.exit 1],
   .assign s.o (.binary .shiftLeft (.loc s.i) (.const 2#32)),
   .assign s.q (.binary .add (.loc s.b) (.loc s.o)),
   .store .bits32 (.loc s.q) (.loc s.v),
   .assign s.i (.binary .add (.loc s.i) (.const 1#32))]

/-- The loop of `body`, if it is one. -/
def fillLoopOf : List Stmt → Option FillLoop
  | [.loop [.assign t (.binary .isBelow (.loc i) (.const n)), .cond (.loc t1) [] [.exit 1],
      .assign o (.binary .shiftLeft (.loc i1) (.const c2)), .assign q (.binary .add (.loc b) (.loc o1)),
      .store .bits32 (.loc q1) (.loc v), .assign i2 (.binary .add (.loc i3) (.const c1))]] =>
    if t1 = t ∧ i1 = i ∧ c2 = 2#32 ∧ o1 = o ∧ q1 = q ∧ i2 = i ∧ i3 = i ∧ c1 = 1#32 then
      some ⟨b, v, i, t, o, q, n.toNat⟩
    else none
  | _ => none

theorem fillLoopOf_eq {ss : List Stmt} {s : FillLoop} (h : fillLoopOf ss = some s) :
    ss = [.loop s.body] := by
  unfold fillLoopOf at h
  split at h
  · split at h
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hc
      simp only [Option.some.injEq] at h
      subst h
      simp [FillLoop.body]
    · simp at h
  · simp at h

/-- What the pass asks for. -/
def FillLoop.ok (s : FillLoop) (F : Facts) (k : Word) : Bool :=
  decide ([s.b, s.v, s.i, s.t, s.o, s.q].Nodup) &&
  (decide ((s.b, Fact.line) ∈ F) && decide ((s.v, Fact.const k) ∈ F) && decide ((s.i, Fact.const 0#32) ∈ F)) &&
  (decide (s.n % 32 = 0) && decide (64 ≤ s.n) && decide (s.n ≤ 2 ^ 20)) &&
  (decide (k.setWidth 16 ≠ 0x8000#16) && decide ((k >>> 16).setWidth 16 ≠ 0x8000#16))

/-- The constant that `v` is known to be. -/
def Facts.constOf (F : Facts) (v : Nat) : Option Word :=
  F.findSome? fun
    | (l, .const k) => if l = v then some k else none
    | _ => none

/-- (The addresses are in `v` and `i`, not in the loop's other locals: `t` is then only a comparison's result, `q` only an address
and `o` read by nobody else, which is what makes the loop short.) `lo` lines are missing at the front, the `h` after them are filled: copies until none is
missing, each as long as fits (`fuel` ≥ `lo` is enough). -/
def FillLoop.copies (s : FillLoop) : Nat → Nat → Nat → List Stmt
  | 0, _, _ => []
  | fuel + 1, lo, h =>
    if lo = 0 then [] else
    let c := min h lo
    [.assign s.v (.binary .add (.loc s.b) (.const (BitVec.ofNat 32 (128 * (lo - c))))),
     .assign s.i (.binary .add (.loc s.b) (.const (BitVec.ofNat 32 (128 * lo)))),
     .call s.i (.foreign Mir.copy) [.loc s.v, .loc s.i, .const (BitVec.ofNat 32 c)]] ++
    s.copies fuel (lo - c) (h + c)

/-- The last line by the loop, the others by copies; then `i` and `v` as the loop leaves them. -/
def FillLoop.code (s : FillLoop) (k : Word) : List Stmt :=
  .assign s.i (.use (.const (BitVec.ofNat 32 (s.n - 32)))) :: .block [.loop s.body] ::
    (s.copies (s.n / 32) (s.n / 32 - 1) 1 ++
    [.assign s.i (.use (.const (BitVec.ofNat 32 s.n))), .assign s.v (.use (.const k))])

/-- The replacement for `block body`, where the pass takes it. -/
def fillOf (F : Facts) (body : List Stmt) : Option (FillLoop × Word) :=
  match fillLoopOf body with
  | none => none
  | some s => match F.constOf s.v with
    | none => none
    | some k => if s.ok F k then some (s, k) else none

mutual
def Stmt.fill (F : Facts) : Stmt → List Stmt
  | .block b => match fillOf F b with
    | some (s, k) => s.code k
    | none => [.block (Stmt.fillL F b)]
  | .cond o a b => [.cond o (Stmt.fillL F a) (Stmt.fillL F b)]
  | .loop b => [.loop (Stmt.fillL [] b)]
  | s => [s]
def Stmt.fillL (F : Facts) : List Stmt → List Stmt
  | [] => []
  | s :: rest => s.fill F ++ Stmt.fillL (s.facts F) rest
end

def Fn.fill (f : Fn) : Fn := f.keep { f with body := Stmt.fillL [] f.body }

mutual
def Stmt.callsCopy : Stmt → Bool
  | .call _ (.foreign g) _ => g.sym == Mir.copy.sym
  | .cond _ a b => Stmt.callsCopyL a || Stmt.callsCopyL b
  | .block b => Stmt.callsCopyL b
  | .loop b => Stmt.callsCopyL b
  | _ => false
def Stmt.callsCopyL : List Stmt → Bool
  | [] => false
  | s :: rest => s.callsCopy || Stmt.callsCopyL rest
end

/-- The pass on a program. -/
def Program.fill (P : Program) : Program := P.map Fn.fill

/-- A program calls the copy kernel. -/
def Program.callsCopy (P : Program) : Bool := P.any (Stmt.callsCopyL ·.body)

/-! ## A program without such a loop stays as it is -/

theorem Stmt.callsCopyL_append (a b : List Stmt) :
    Stmt.callsCopyL (a ++ b) = (Stmt.callsCopyL a || Stmt.callsCopyL b) := by
  induction a with
  | nil => simp [Stmt.callsCopyL]
  | cons s a ih => simp [Stmt.callsCopyL, ih, Bool.or_assoc]

theorem FillLoop.code_calls (s : FillLoop) (k : Word) (h : 64 ≤ s.n) : Stmt.callsCopyL (s.code k) = true := by
  obtain ⟨f, hf⟩ : ∃ f, s.n / 32 = f + 1 := ⟨s.n / 32 - 1, by omega⟩
  have hc : Stmt.callsCopyL (s.copies (s.n / 32) (s.n / 32 - 1) 1) = true := by
    rw [hf, FillLoop.copies, if_neg (by omega)]
    simp [Stmt.callsCopyL, Stmt.callsCopy]
  simp only [FillLoop.code, Stmt.callsCopyL, Stmt.callsCopyL_append, hc, Bool.true_or, Bool.or_true]

theorem fillOf_ge {F : Facts} {b : List Stmt} {s : FillLoop} {k : Word}
    (h : fillOf F b = some (s, k)) : 64 ≤ s.n := by
  unfold fillOf at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · rename_i hok
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [FillLoop.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
        exact hok.1.2.1.2
      · simp at h

mutual
theorem Stmt.fill_same (F : Facts) : ∀ s : Stmt, Stmt.callsCopyL (s.fill F) = false → s.fill F = [s]
  | .block b => by
    intro h
    unfold Stmt.fill at h ⊢
    split at h
    · rename_i s k hs
      rw [s.code_calls _ (fillOf_ge hs)] at h; simp at h
    · simp only [Stmt.callsCopyL, Stmt.callsCopy, Bool.or_false] at h
      simp only [Stmt.fillL_same F b h]
  | .cond o a b => by
    intro h
    simp only [Stmt.fill, Stmt.callsCopyL, Stmt.callsCopy, Bool.or_false, Bool.or_eq_false_iff] at h
    simp only [Stmt.fill, Stmt.fillL_same F a h.1, Stmt.fillL_same F b h.2]
  | .loop b => by
    intro h
    simp only [Stmt.fill, Stmt.callsCopyL, Stmt.callsCopy, Bool.or_false] at h
    simp only [Stmt.fill, Stmt.fillL_same [] b h]
  | .assign .. | .store .. | .call .. | .exit .. | .ret .. | .abort => fun _ => by simp only [Stmt.fill]
theorem Stmt.fillL_same (F : Facts) :
    ∀ ss : List Stmt, Stmt.callsCopyL (Stmt.fillL F ss) = false → Stmt.fillL F ss = ss
  | [] => fun _ => rfl
  | s :: rest => by
    intro h
    simp only [Stmt.fillL, Stmt.callsCopyL_append, Bool.or_eq_false_iff] at h
    simp only [Stmt.fillL, Stmt.fill_same F s h.1, Stmt.fillL_same _ rest h.2, List.singleton_append]
end

/-- **No call of the copy kernel after the pass, no change by it.** So a program that does not need
the kernel gets the code it had without the pass. -/
theorem fill_same {P : Program} (h : P.fill.callsCopy = false) : P.fill = P := by
  simp only [Program.callsCopy, Program.fill, List.any_map, List.any_eq_false,
    Function.comp_apply] at h
  unfold Program.fill
  rw [List.map_congr_left (g := id), List.map_id]
  intro f hf
  have hb := h f hf
  revert hb
  exact Fn.keep_cases (C := fun x => ¬ Stmt.callsCopyL x.body = true → x = id f) (fun _ => rfl) fun _ hb => by
    simp only [Stmt.fillL_same [] f.body (by simpa using hb), id]

/-! ## Facts are sound -/

theorem Facts.drop_hold {F : Facts} {e : Nat → Word} (h : F.Hold e) (l : Nat) (v : Word) :
    (F.drop l).Hold (setL e l v) := by
  intro x hx
  simp only [Facts.drop, List.mem_filter, bne_iff_ne] at hx
  simp only [setL, if_neg hx.2]
  exact h x hx.1

theorem land_line (x : Word) {k : Word} (hk : k.toNat % 128 = 0) : (x &&& k).toNat % 128 = 0 := by
  rw [BitVec.toNat_and, show (128 : Nat) = 2 ^ 7 from rfl, Nat.and_mod_two_pow,
    show k.toNat % 2 ^ 7 = 0 from hk, Nat.and_zero]

theorem Rvalue.facts_hold {G : Nat → Bool} {F : Facts} {e : Nat → Word} (h : F.Hold e)
    {m : Nat → Half} {top : Nat} {rv : Rvalue} {v : Word} (hv : rv.evalG G e m top = some v) :
    ∀ f ∈ rv.facts F, f.Holds v := by
  intro f hf
  have hv := Rvalue.evalG_eval hv
  unfold Rvalue.facts at hf
  split at hf
  · simp only [Rvalue.eval, Operand.val, Option.some.injEq] at hv
    simp only [List.mem_singleton] at hf
    subst hf; exact hv.symm
  · simp only [Rvalue.eval, Operand.val, Option.some.injEq] at hv
    subst hv
    simp only [List.mem_map, List.mem_filter, beq_iff_eq] at hf
    obtain ⟨x, ⟨hx, rfl⟩, rfl⟩ := hf
    exact h x hx
  · split at hf
    · rename_i hk
      simp only [List.mem_singleton] at hf
      subst hf
      simp only [Rvalue.eval, canApplyB, if_true, Option.some.injEq, apply, Operand.val] at hv
      subst hv
      exact land_line _ hk
    · simp at hf
  · simp at hf

theorem facts_assign {G : Nat → Bool} {F : Facts} {e : Nat → Word} (h : F.Hold e)
    {m : Nat → Half} {top l : Nat} {rv : Rvalue} {v : Word} (hv : rv.evalG G e m top = some v) :
    ((Stmt.assign l rv).facts F).Hold (setL e l v) := by
  intro x hx
  simp only [Stmt.facts, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨f, hf, rfl⟩ | hx
  · simp only [setL, if_true]; exact Rvalue.facts_hold h hv f hf
  · exact Facts.drop_hold h l v x hx

/-! ## The filled memory -/

/-- `m` with word `k` in the words `lo … hi − 1` from the (even) half-word `H` on. -/
def filled (m : Nat → Half) (H lo hi : Nat) (k : Word) : Nat → Half := fun h =>
  if H + 2 * lo ≤ h ∧ h < H + 2 * hi then
    (if h % 2 = 0 then k.extractLsb' 0 16 else k.extractLsb' 16 16)
  else m h

theorem filled_none (m : Nat → Half) (H lo : Nat) (k : Word) : filled m H lo lo k = m := by
  funext h; unfold filled; rw [if_neg (by omega)]

theorem filled_store (m : Nat → Half) (H lo j : Nat) (k : Word) (hH : H % 2 = 0) (hj : lo ≤ j) :
    writeWord (filled m H lo j k) (H + 2 * j) k = filled m H lo (j + 1) k := by
  funext h
  simp only [writeWord, updMem, filled, show (H + 2 * j) % 2 = 0 by omega, Nat.sub_zero]
  repeat' split
  all_goals first | rfl | (exfalso; omega)

theorem filled_read (m : Nat → Half) (H lo hi : Nat) (k : Word) (hH : H % 2 = 0) (j : Nat)
    (h1 : lo ≤ j) (h2 : j < hi) : readWord (filled m H lo hi k) (H + 2 * j) = k := by
  refine Eq.trans ?_ (readWord_writeWord m (H + 2 * j) k)
  have e0 : (H + 2 * j) % 2 = 0 := by omega
  refine readWord_congr _ _ _ e0 ?_ ?_
  · simp only [filled, writeWord, updMem, e0, Nat.sub_zero, if_true]
    rw [if_pos (by omega), if_neg (by omega)]
  · simp only [filled, writeWord, updMem, e0, Nat.sub_zero, if_true]
    rw [if_pos (by omega), if_neg (by omega)]

theorem filled_copy (m : Nat → Half) (H lo lo' hi : Nat) (k : Word) (hH : H % 2 = 0)
    (h1 : lo' ≤ lo) (h2 : lo ≤ hi) (N : Nat) (hN : lo' + N = lo) :
    applyWrites (filled m H lo hi k)
      ((List.range N).flatMap fun g => wordWrites (H + 2 * lo' + 2 * g) k) = filled m H lo' hi k := by
  rw [applyWrites_words _ _ (by omega)]
  funext h
  simp only [filled]
  repeat' split
  all_goals first | rfl | (exfalso; omega)

/-! ## The loop -/

set_option linter.unusedSimpArgs false

section
variable {G : Nat → Bool} {P : Program} {top : Nat} {s : FillLoop} {k B : Word}

/-- `e` with other values in the loop's own locals. -/
def FillLoop.Agree (s : FillLoop) (e0 e : Nat → Word) : Prop :=
  ∀ x, x ≠ s.i → x ≠ s.t → x ≠ s.o → x ≠ s.q → e x = e0 x

theorem fillLines_ofNat_ult (i n : Nat) (hi : i < 2 ^ 32) (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 i).ult (BitVec.ofNat 32 n) = decide (i < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hn]

/-- One round, and that it needs its word in the guard. -/
theorem fillLines_round (hd : [s.b, s.v, s.i, s.t, s.o, s.q].Nodup) (hn : s.n < 2 ^ 32)
    (e : Nat → Word) (m : Nat → Half) (j : Nat) (hj : j < s.n) (hi : e s.i = BitVec.ofNat 32 j) :
    (wordOk G (elemH (e s.b) j) = true →
      ∃ e', execG G P 12 top s.body e m =
          some (.done, e', writeWord m (elemH (e s.b) j) (e s.v)) ∧ s.Agree e e' ∧
        e' s.i = BitVec.ofNat 32 (j + 1) ∧ e' s.o = BitVec.ofNat 32 j <<< 2 ∧
        e' s.q = e s.b + BitVec.ofNat 32 j <<< 2) ∧
    (wordOk G (elemH (e s.b) j) = false → ∀ f, execG G P f top s.body e m = none) := by
  obtain ⟨b, v, i, t, o, q, n⟩ := s
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hd
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9⟩, ⟨h10, h11, h12⟩, ⟨h13, h14⟩, h15⟩ := hd
  simp only at hi hj hn
  have hu : (BitVec.ofNat 32 j).ult (BitVec.ofNat 32 n) = true := by
    rw [fillLines_ofNat_ult _ _ (by omega) hn]; simpa using hj
  have hs : ∀ x : Word, x + 1#32 = x + 1#32 := fun _ => rfl
  have hsucc : BitVec.ofNat 32 j + 1#32 = BitVec.ofNat 32 (j + 1) := by simp [BitVec.ofNat_add]
  constructor
  · intro hG
    have hG' : wordOk G ((e b + BitVec.ofNat 32 j <<< 2).toNat / 2) = true := hG
    refine ⟨setL (setL (setL (setL e t 1#32) o (BitVec.ofNat 32 j <<< 2)) q (e b + BitVec.ofNat 32 j <<< 2)) i
      (BitVec.ofNat 32 (j + 1)), ?_, ?_, ?_, ?_, ?_⟩
    · simp [execG, FillLoop.body, Rvalue.evalG, Rvalue.eval, Operand.val, setL, apply, bit,
        canApplyB, hi, hu, storeOk, storeEffect, elemH, hG', hsucc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
        h11, h12, h13, h14, h15, Ne.symm h10, Ne.symm h11, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15,
        -BitVec.toNat_add, -BitVec.toNat_shiftLeft]
    · intro x a1 a2 a3 a4; simp only at a1 a2 a3 a4; simp [setL, a1, a2, a3, a4]
    · simp [setL]
    · simp [setL, Ne.symm h11, h15]
    · simp [setL, Ne.symm h12]
  · intro hG f
    have hG' : wordOk G ((e b + BitVec.ofNat 32 j <<< 2).toNat / 2) = false := hG
    rcases f with _ | _ | _ | _ | _ | f <;>
      simp [execG, FillLoop.body, Rvalue.evalG, Rvalue.eval, Operand.val, setL, apply, bit,
        canApplyB, hi, hu, storeOk, hG', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
        h11, h12, h13, h14, h15, Ne.symm h10, Ne.symm h11, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15,
        -BitVec.toNat_add, -BitVec.toNat_shiftLeft]
    all_goals (cases f <;> simp [execG, hG', -BitVec.toNat_add, -BitVec.toNat_shiftLeft])

/-- The test after the last round. -/
theorem fillLines_end (hn : s.n < 2 ^ 32)
    (e : Nat → Word) (m : Nat → Half) (hi : e s.i = BitVec.ofNat 32 s.n) :
    execG G P 12 top s.body e m = some (.exit 1, setL e s.t 0#32, m) := by
  have hu : (BitVec.ofNat 32 s.n).ult (BitVec.ofNat 32 s.n) = false := by
    rw [fillLines_ofNat_ult _ _ hn hn]; simp
  simp [execG, FillLoop.body, Rvalue.evalG, Rvalue.eval, Operand.val, setL, apply, bit,
    canApplyB, hi, hu]

/-- What the loop leaves in its own locals. -/
def FillLoop.After (s : FillLoop) (B : Word) (e : Nat → Word) : Prop :=
  e s.i = BitVec.ofNat 32 s.n ∧ e s.t = 0#32 ∧ e s.o = BitVec.ofNat 32 (s.n - 1) <<< 2 ∧
    e s.q = B + BitVec.ofNat 32 (s.n - 1) <<< 2

theorem after_unique {e0 e1 e2 : Nat → Word} (h1 : s.Agree e0 e1) (h2 : s.Agree e0 e2)
    (a1 : s.After B e1) (a2 : s.After B e2) : e1 = e2 := by
  funext x
  by_cases hi : x = s.i
  · subst hi; rw [a1.1, a2.1]
  by_cases ht : x = s.t
  · subst ht; rw [a1.2.1, a2.2.1]
  by_cases ho : x = s.o
  · subst ho; rw [a1.2.2.1, a2.2.2.1]
  by_cases hq : x = s.q
  · subst hq; rw [a1.2.2.2, a2.2.2.2]
  rw [h1 x hi ht ho hq, h2 x hi ht ho hq]

/-- The loop from round `j` on, every word from there in the guard. -/
theorem fillLines_loop (hd : [s.b, s.v, s.i, s.t, s.o, s.q].Nodup) (hn : s.n < 2 ^ 32)
    (e0 : Nat → Word) (hB : e0 s.b = B) (hv : e0 s.v = k) (m : Nat → Half) (lo : Nat)
    (hw : B.toNat + 4 * s.n ≤ 2 ^ 32) (hal : B.toNat % 4 = 0) :
    ∀ r j e, j + r = s.n → lo ≤ j → s.Agree e0 e → e s.i = BitVec.ofNat 32 j →
      (∀ g, j ≤ g → g < s.n → wordOk G (elemH B g) = true) →
      (r = 0 → e s.o = BitVec.ofNat 32 (s.n - 1) <<< 2 ∧ e s.q = B + BitVec.ofNat 32 (s.n - 1) <<< 2) →
      ∃ e', Runs G P top [.loop s.body] e (filled m (B.toNat / 2) lo j k)
          (.exit 0, e', filled m (B.toNat / 2) lo s.n k) ∧ s.Agree e0 e' ∧ s.After B e' := by
  have hdd := hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hdd
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9⟩, ⟨h10, h11, h12⟩, ⟨h13, h14⟩, h15⟩ := hdd
  intro r
  induction r with
  | zero =>
    intro j e hj hlo ha hi _ hz
    obtain rfl : j = s.n := by omega
    obtain ⟨ho, hq⟩ := hz rfl
    refine ⟨setL e s.t 0#32, .of (execG_loop_exit1 (fillLines_end hn e _ hi)), ?_, ?_, ?_, ?_, ?_⟩
    · intro x a1 a2 a3 a4; simp only [setL, if_neg a2]; exact ha x a1 a2 a3 a4
    · simp only [setL, if_neg h10]; exact hi
    · simp only [setL, if_true]
    · simp only [setL, if_neg (Ne.symm h13)]; exact ho
    · simp only [setL, if_neg (Ne.symm h14)]; exact hq
  | succ r ih =>
    intro j e hj hlo ha hi hG _
    have hb : e s.b = B := by rw [ha _ h2 h3 h4 h5, hB]
    have hvv : e s.v = k := by rw [ha _ h6 h7 h8 h9, hv]
    obtain ⟨e1, hx, ha1, hi1, ho1, hq1⟩ :=
      (fillLines_round (G := G) (P := P) (top := top) hd hn e (filled m (B.toNat / 2) lo j k) j (by omega) hi).1
        (by rw [hb]; exact hG j (Nat.le_refl _) (by omega))
    rw [hb, hvv, elemH_eq B j (by omega), filled_store _ _ _ _ _ (by omega) hlo] at hx
    obtain ⟨e', ⟨f0, hr⟩, h⟩ := ih (j + 1) e1 (by omega) (by omega)
      (fun x a1 a2 a3 a4 => by rw [ha1 x a1 a2 a3 a4, ha x a1 a2 a3 a4]) hi1
      (fun g g1 g2 => hG g (by omega) g2)
      (fun hz => by
        have : s.n - 1 = j := by omega
        rw [this]; exact ⟨ho1, by rw [hq1, hb]⟩)
    refine ⟨e', ⟨f0 + 13, fun f hf => ?_⟩, h⟩
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hx' := execG_add (f' - 12) _ _ _ _ _ _ hx
    rw [show 12 + (f' - 12) = f' by omega] at hx'
    rw [execG_loop_done hx']
    exact hr f' (by omega)

/-- If the loop has a result, every word it stores is in the guard. -/
theorem fill_needs (hd : [s.b, s.v, s.i, s.t, s.o, s.q].Nodup) (hn : s.n < 2 ^ 32) :
    ∀ f j e m x, e s.b = B → e s.i = BitVec.ofNat 32 j →
      execG G P f top [.loop s.body] e m = some x →
      ∀ g, j ≤ g → g < s.n → wordOk G (elemH B g) = true := by
  have hdd := hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hdd
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, _, _, _, _⟩ := hdd
  intro f
  induction f with
  | zero => intro j e m x _ _ h; simp [execG] at h
  | succ f ih =>
    intro j e m x hb hi h g hg1 hg2
    have hr := fillLines_round (G := G) (P := P) (top := top) hd hn e m j (by omega) hi
    rw [hb] at hr
    cases hw : wordOk G (elemH B j) with
    | false => rw [show execG G P (f + 1) top [.loop s.body] e m = none by
        simp only [execG, hr.2 hw f]] at h; simp at h
    | true =>
      obtain ⟨e1, hx, ha, hi1, _, _⟩ := hr.1 hw
      by_cases hgj : g = j
      · rw [hgj]; exact hw
      have h' := execG_add 12 _ _ _ _ _ _ h
      have hx' := execG_add f _ _ _ _ _ _ hx
      rw [show f + 1 + 12 = (12 + f) + 1 by omega, execG_loop_done hx'] at h'
      -- the same run with less fuel
      cases hy : execG G P f top s.body e m with
      | none => simp only [execG, hy] at h; simp at h
      | some y =>
        have hy' := execG_add 12 _ _ _ _ _ _ hy
        rw [show f + 12 = 12 + f by omega, hx'] at hy'
        simp only [Option.some.injEq] at hy'
        subst hy'
        rw [execG_loop_done hy] at h
        exact ih (j + 1) e1 _ x (by rw [ha _ h2 h3 h4 h5, hb]) hi1 h g (by omega) hg2

/-! ## The copies -/

theorem half_of_word {n : Nat} (hw : B.toNat + 4 * n ≤ 2 ^ 32) (hal : B.toNat % 128 = 0)
    (hG : ∀ g, g < n → wordOk G (elemH B g) = true) :
    ∀ h, B.toNat / 2 ≤ h → h < B.toNat / 2 + 2 * n → G h = true := by
  intro h h1 h2
  have := hG ((h - B.toNat / 2) / 2) (by omega)
  rw [elemH_eq B _ (by omega), wordOk, Bool.and_eq_true,
    show (B.toNat / 2 + 2 * ((h - B.toNat / 2) / 2)) % 2 = 0 by omega, Nat.sub_zero] at this
  rcases Nat.mod_two_eq_zero_or_one h with h0 | h0
  · rw [show h = B.toNat / 2 + 2 * ((h - B.toNat / 2) / 2) by omega]; exact this.1
  · rw [show h = B.toNat / 2 + 2 * ((h - B.toNat / 2) / 2) + 1 by omega]; exact this.2

/-- One copy: lines `lo … lo + c − 1` to `lo − c … lo − 1`. -/
theorem fill_copy {n L : Nat} (hn : n = 32 * L) (hL : L ≤ 65536)
    (hw : B.toNat + 4 * n ≤ 2 ^ 32) (hal : B.toNat % 128 = 0)
    (hG : ∀ g, g < n → wordOk G (elemH B g) = true) (hk : copyWord k = k)
    (m : Nat → Half) (lo c : Nat) (hc : 0 < c) (hcl : c ≤ lo) (hch : lo + c ≤ L)
    (l f : Nat) (rest : List Stmt) (e : Nat → Word) (o q : Operand)
    (ho : o.val e = B + BitVec.ofNat 32 (128 * (lo - c))) (hq : q.val e = B + BitVec.ofNat 32 (128 * lo)) :
    execG G P (f + 1) top (.call l (.foreign Mir.copy) [o, q, .const (BitVec.ofNat 32 c)] :: rest) e
        (filled m (B.toNat / 2) (32 * lo) n k) =
      execG G P f top rest e (filled m (B.toNat / 2) (32 * (lo - c)) n k) := by
  have hcn : (BitVec.ofNat 32 c).toNat = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hy : (B + BitVec.ofNat 32 (128 * (lo - c))).toNat = B.toNat + 128 * (lo - c) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 128 * (lo - c)) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hx : (B + BitVec.ofNat 32 (128 * lo)).toNat = B.toNat + 128 * lo := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 128 * lo) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hh := half_of_word hw hal hG
  generalize hY : B + BitVec.ofNat 32 (128 * (lo - c)) = Y at ho hy
  generalize hX : B + BitVec.ofNat 32 (128 * lo) = X at hq hx
  have hs : (Mir.copy.sem [Y, X, BitVec.ofNat 32 c] (filled m (B.toNat / 2) (32 * lo) n k)).2 =
      (List.range (32 * c)).flatMap fun g => wordWrites (B.toNat / 2 + 2 * (32 * (lo - c)) + 2 * g) k := by
    show (List.range (32 * (BitVec.ofNat 32 c).toNat)).flatMap (fun g => wordWrites (Y.toNat / 2 + 2 * g)
      (copyWord (readWord _ (X.toNat / 2 + 2 * g)))) = _
    rw [hcn]
    refine flatMap_range_congr _ _ _ fun g hg => ?_
    rw [hy, hx, show (B.toNat + 128 * lo) / 2 + 2 * g = B.toNat / 2 + 2 * (32 * lo + g) by omega,
      filled_read _ _ _ _ _ (by omega) _ (by omega) (by omega), hk,
      show (B.toNat + 128 * (lo - c)) / 2 + 2 * g = B.toNat / 2 + 2 * (32 * (lo - c)) + 2 * g by omega]
  have hpre : copyPreB [Y, X, BitVec.ofNat 32 c] := by
    have e1 : (X >>> 1).toNat = B.toNat / 2 + 64 * lo := by rw [toNat_shr1, hx]; omega
    have e2 : (Y >>> 1).toNat = B.toNat / 2 + 64 * (lo - c) := by rw [toNat_shr1, hy]; omega
    refine ⟨?_, by show Y.toNat % 2 = 0; omega, by show X.toNat % 2 = 0; omega⟩
    show Vspa.Proofs.CpPre (X >>> 1) (Y >>> 1) (BitVec.ofNat 32 c).toNat
    rw [hcn]
    exact { n_pos := hc, x_align := by omega, y_align := by omega, x_range := by omega,
            y_range := by omega, disjoint := .inr (by omega), n_le := by omega }
  have hm : [o, q, Operand.const (BitVec.ofNat 32 c)].map (·.val e) = [Y, X, BitVec.ofNat 32 c] := by
    show [o.val e, q.val e, _] = _
    rw [ho, hq]; rfl
  rw [execG_foreign, hm, if_pos]
  · rw [hs, filled_copy m (B.toNat / 2) (32 * lo) (32 * (lo - c)) n k (by omega) (by omega) (by omega)
      (32 * c) (by omega)]
    rfl
  · refine ⟨?_, hpre, ?_⟩
    · rw [hs, List.all_eq_true]
      intro x hx
      obtain ⟨g, hg, hx⟩ := List.mem_flatMap.mp hx
      have hg := List.mem_range.mp hg
      simp only [wordWrites, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hh _ (by omega) (by omega)
      · exact hh _ (by omega) (by omega)
    · intro h hr
      have hr : X.toNat / 2 ≤ h ∧ h < X.toNat / 2 + 64 * (BitVec.ofNat 32 c).toNat := hr
      rw [hcn, hx] at hr
      exact hh _ (by omega) (by omega)

theorem fill_copies (hd : [s.b, s.v, s.i, s.t, s.o, s.q].Nodup) {L : Nat} (hn : s.n = 32 * L)
    (hL : L ≤ 65536) (hw : B.toNat + 4 * s.n ≤ 2 ^ 32) (hal : B.toNat % 128 = 0)
    (hG : ∀ g, g < s.n → wordOk G (elemH B g) = true) (hk : copyWord k = k) (m : Nat → Half) :
    ∀ fuel lo h e, lo ≤ fuel → 0 < h → lo + h = L → e s.b = B →
      ∃ e', Runs G P top (s.copies fuel lo h) e (filled m (B.toNat / 2) (32 * lo) s.n k)
          (.done, e', filled m (B.toNat / 2) 0 s.n k) ∧ ∀ x, x ≠ s.i → x ≠ s.v → e' x = e x := by
  have hdd := hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hdd
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9⟩, ⟨h10, h11, h12⟩, ⟨h13, h14⟩, h15⟩ := hdd
  intro fuel
  induction fuel with
  | zero =>
    intro lo h e hlo _ _ _
    obtain rfl : lo = 0 := by omega
    exact ⟨e, .of (f := 1) (by simp [FillLoop.copies, execG]), fun _ _ _ => rfl⟩
  | succ fuel ih =>
    intro lo h e hlo hh hs hb
    by_cases h0 : lo = 0
    · subst h0
      exact ⟨e, .of (f := 1) (by simp [FillLoop.copies, execG]), fun _ _ _ => rfl⟩
    have hc : 0 < min h lo := by omega
    let e1 := setL (setL e s.v (B + BitVec.ofNat 32 (128 * (lo - min h lo)))) s.i
      (B + BitVec.ofNat 32 (128 * lo))
    have hx : execG G P 4 top
        [.assign s.v (.binary .add (.loc s.b) (.const (BitVec.ofNat 32 (128 * (lo - min h lo))))),
         .assign s.i (.binary .add (.loc s.b) (.const (BitVec.ofNat 32 (128 * lo)))),
         .call s.i (.foreign Mir.copy) [.loc s.v, .loc s.i, .const (BitVec.ofNat 32 (min h lo))]] e
        (filled m (B.toNat / 2) (32 * lo) s.n k) =
        some (.done, e1, filled m (B.toNat / 2) (32 * (lo - min h lo)) s.n k) := by
      have step : ∀ (f : Nat) (l : Nat) (v : Word) (rest : List Stmt) (e : Nat → Word) (m : Nat → Half),
          e s.b = B → execG G P (f + 1) top (.assign l (.binary .add (.loc s.b) (.const v)) :: rest) e m =
            execG G P f top rest (setL e l (B + v)) m := by
        intro f l v rest e m hb
        simp only [execG, Rvalue.evalG, Rvalue.eval, Operand.val, canApplyB, if_true, apply, hb]
      rw [step _ _ _ _ _ _ hb, step _ _ _ _ _ _ (by simp only [setL, if_neg h1]; exact hb)]
      rw [fill_copy hn hL hw hal hG hk m lo (min h lo) hc (by omega) (by omega) s.i 1 [] e1 (.loc s.v)
        (.loc s.i) (by simp [Operand.val, e1, setL, h6]) (by simp [Operand.val, e1, setL])]
      simp only [execG]
    obtain ⟨e', hr, ha⟩ := ih (lo - min h lo) (h + min h lo) e1 (by omega) (by omega) (by omega)
      (by simp only [e1, setL, if_neg h1, if_neg h2]; exact hb)
    refine ⟨e', ?_, ?_⟩
    · rw [FillLoop.copies, if_neg h0]
      exact (Runs.of hx).append hr
    · intro x a1 a2
      rw [ha x a1 a2]; simp only [e1, setL, if_neg a1, if_neg a2]

/-! ## The loop and its replacement -/

theorem shl2 (x : Nat) (h : x < 2 ^ 30) : BitVec.ofNat 32 x <<< 2 = BitVec.ofNat 32 (4 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (a := x) (by omega), Nat.mul_comm]

/-- **The replacement.** Where the old loop has a result, it is `exit 0`, and the new code ends with
the same locals and memory. `hTop`: the last word of the address space is not in the guard, so
the array does not wrap around it. -/
theorem fill_ok {P' : Program} (hTop : G (2 ^ 31 - 2) = false) {F : Facts} (hok : s.ok F k = true)
    {e : Nat → Word} (hF : F.Hold e) {m : Nat → Half} {f : Nat} {x : Res × (Nat → Word) × (Nat → Half)}
    (hx : execG G P f top [.loop s.body] e m = some x) :
    ∃ e' m', x = (.exit 0, e', m') ∧ Runs G P' top (s.code k) e m (.done, e', m') := by
  simp only [FillLoop.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hd, ⟨hFb, hFv⟩, hFi⟩, ⟨hn1, hn2⟩, hn3⟩, hk1, hk2⟩ := hok
  have hdd := hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hdd
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9⟩, ⟨h10, h11, h12⟩, ⟨h13, h14⟩, h15⟩ := hdd
  have hk : copyWord k = k := Vspa.Proofs.copyWord_id k hk1 hk2
  have hal : (e s.b).toNat % 128 = 0 := hF _ hFb
  have hv : e s.v = k := hF _ hFv
  have hi : e s.i = BitVec.ofNat 32 0 := hF _ hFi
  have hn : s.n < 2 ^ 32 := by omega
  have hneed := fill_needs (B := e s.b) hd hn f 0 e m x rfl hi hx
  have hlt := (e s.b).isLt
  have hw : (e s.b).toNat + 4 * s.n ≤ 2 ^ 32 := by
    refine Classical.byContradiction fun hc => ?_
    have hg := hneed ((2 ^ 32 - 4 - (e s.b).toNat) / 4) (Nat.zero_le _) (by omega)
    rw [elemH_eq _ _ (by omega), show (e s.b).toNat / 2 + 2 * ((2 ^ 32 - 4 - (e s.b).toNat) / 4) = 2 ^ 31 - 2
      by omega, wordOk, Bool.and_eq_true] at hg
    rw [show 2 ^ 31 - 2 - (2 ^ 31 - 2) % 2 = 2 ^ 31 - 2 from rfl, hTop] at hg
    simp at hg
  have hG : ∀ g, g < s.n → wordOk G (elemH (e s.b) g) = true := fun g hg => hneed g (Nat.zero_le _) hg
  -- the old loop
  obtain ⟨e1, hr1, ha1, hA1⟩ := fillLines_loop (G := G) (P := P) (top := top) hd hn e rfl hv m 0 hw (by omega) s.n 0 e
    (by omega) (Nat.le_refl _) (fun _ _ _ _ _ => rfl) hi (fun g _ hg => hG g hg) (by omega)
  rw [filled_none] at hr1
  obtain ⟨f1, hr1⟩ := hr1
  have hxe : x = (.exit 0, e1, filled m ((e s.b).toNat / 2) 0 s.n k) := by
    have a := execG_add f1 _ _ _ _ _ _ hx
    rw [hr1 (f + f1) (by omega)] at a
    exact (Option.some.inj a).symm
  refine ⟨e1, _, hxe, ?_⟩
  -- the new code: the last line
  let e2 := setL e s.i (BitVec.ofNat 32 (s.n - 32))
  obtain ⟨e3, hr3, ha3, hA3⟩ := fillLines_loop (G := G) (P := P') (top := top) (s := s) (k := k) (B := e s.b) hd hn e2
    (by simp only [e2, setL, if_neg h2]) (by simp only [e2, setL, if_neg h6]; exact hv) m (s.n - 32) hw (by omega)
    32 (s.n - 32) e2 (by omega) (Nat.le_refl _) (fun _ _ _ _ _ => rfl) (by simp only [e2, setL, if_true])
    (fun g _ hg => hG g hg) (by omega)
  rw [filled_none] at hr3
  -- the copies
  obtain ⟨e4, hr4, ha4⟩ := fill_copies (G := G) (P := P') (top := top) (L := s.n / 32) hd (by omega) (by omega)
    hw hal hG hk m (s.n / 32) (s.n / 32 - 1) 1 e3 (by omega) (by omega) (by omega)
    (by rw [ha3 _ h2 h3 h4 h5]; simp only [e2, setL, if_neg h2])
  rw [show 32 * (s.n / 32 - 1) = s.n - 32 by omega] at hr4
  -- `i` and `v` again
  let e5 := setL (setL e4 s.i (BitVec.ofNat 32 s.n)) s.v k
  have h5x : execG G P' 3 top [.assign s.i (.use (.const (BitVec.ofNat 32 s.n))), .assign s.v (.use (.const k))] e4
      (filled m ((e s.b).toNat / 2) 0 s.n k) = some (.done, e5, filled m ((e s.b).toNat / 2) 0 s.n k) := by
    simp only [execG, Rvalue.evalG, Rvalue.eval, Operand.val]
    rfl
  have he3 : s.Agree e e3 := fun x a1 a2 a3 a4 => by
    rw [ha3 x a1 a2 a3 a4]; simp only [e2, setL, if_neg a1]
  have he5 : e5 = e3 := by
    funext x
    by_cases x1 : x = s.v
    · subst x1; simp only [e5, setL, if_true]; rw [he3 _ h6 h7 h8 h9, hv]
    by_cases x2 : x = s.i
    · subst x2; simp only [e5, setL, if_neg x1, if_true]; exact hA3.1.symm
    simp only [e5, setL, if_neg x1, if_neg x2]; exact ha4 x x2 x1
  have he1 : e5 = e1 := he5.trans (after_unique (s := s) (B := e s.b) (e0 := e) he3 ha1 hA3 hA1)
  rw [← he1]
  have hall : Runs G P' top (.block [.loop s.body] :: (s.copies (s.n / 32) (s.n / 32 - 1) 1 ++
      [.assign s.i (.use (.const (BitVec.ofNat 32 s.n))), .assign s.v (.use (.const k))])) e2 m
      (.done, e5, filled m ((e s.b).toNat / 2) 0 s.n k) := .block0 hr3 (hr4.append (.of h5x))
  exact Runs.append (xs := [.assign s.i (.use (.const (BitVec.ofNat 32 (s.n - 32))))])
    (.of (f := 2) (by simp only [execG, Rvalue.evalG, Rvalue.eval, Operand.val]; rfl)) hall
end

/-! ## Bodies and programs -/

theorem fillOf_some {F : Facts} {b : List Stmt} {s : FillLoop} {k : Word} (h : fillOf F b = some (s, k)) :
    b = [.loop s.body] ∧ s.ok F k = true := by
  unfold fillOf at h
  split at h
  · simp at h
  · rename_i s' hs
    split at h
    · simp at h
    · split at h
      · rename_i hok
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨fillLoopOf_eq hs, hok⟩
      · simp at h

theorem Runs.cons {G : Nat → Bool} {P : Program} {top : Nat} {s : Stmt} {rest rest' : List Stmt}
    {e e1 : Nat → Word} {m m1 : Nat → Half} {r : Res × (Nat → Word) × (Nat → Half)}
    (h : ∀ f, execG G P (f + 1) top (s :: rest) e m = execG G P f top rest' e1 m1)
    (hr : Runs G P top rest' e1 m1 r) : Runs G P top (s :: rest) e m r := by
  obtain ⟨f0, hr⟩ := hr
  refine ⟨f0 + 1, fun f hf => ?_⟩
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  rw [h]; exact hr f' (by omega)

theorem fill_exec_map (G : Nat → Bool) (hTop : G (2 ^ 31 - 2) = false) (P : Program) :
    ∀ f F top ss e m r, F.Hold e → execG G P f top ss e m = some r →
      Runs G (P) top (Stmt.fillL F ss) e m r := by
  intro f
  induction f with
  | zero => intro F top ss e m r _ h; simp [execG] at h
  | succ f ih =>
  intro F top ss e m r hF h
  have h0 : ∀ e, Facts.Hold [] e := fun e x hx => by simp at hx
  cases ss with
  | nil => simp only [execG] at h; exact .of (f := 1) (by simpa only [Stmt.fillL, execG] using h)
  | cons s rest =>
  cases s with
  | assign l rv =>
    simp only [execG] at h
    simp only [Stmt.fillL, Stmt.fill, List.singleton_append]
    cases hv : rv.evalG G e m top with
    | none => rw [hv] at h; simp at h
    | some v =>
      rw [hv] at h
      exact .cons (fun f => by simp only [execG, hv]) (ih _ _ _ _ _ _ (facts_assign hF hv) h)
  | store w p v =>
    simp only [execG] at h
    simp only [Stmt.fillL, Stmt.fill, List.singleton_append]
    split at h
    · rename_i hs
      have hr := ih _ _ _ _ _ _ hF h
      exact .cons (rest' := Stmt.fillL F rest) (fun f => by simp only [execG, hs, if_true]; rfl) hr
    · simp at h
  | call l g args =>
    simp only [Stmt.fillL, Stmt.fill, List.singleton_append]
    cases g with
    | foreign g =>
      simp only [execG] at h
      split at h
      · rename_i hs
        refine .cons (fun f => by rw [execG_foreign, if_pos hs]) (ih _ _ _ _ _ _ ?_ h)
        unfold Foreign.put
        split
        · exact Facts.drop_hold hF l _
        · exact fun x hx => hF x (List.mem_filter.mp hx).1
      · simp at h
    | fn name =>
      simp only [execG] at h
      cases hf : P.find? (·.name == name) with
      | none => rw [hf] at h; simp at h
      | some fn =>
      rw [hf] at h; simp only at h
      cases hc : called (Stmt.takesAddrL fn.body) G (execG (plus G (fn.arrAt (calleeTop top fn.locals (args.length - 6)))) P f (calleeTop top fn.locals (args.length - 6)) fn.body
          (fun i => if h : i < args.length then args[i].val e else 0#32)) m with
      | none => rw [hc] at h; simp at h
      | some y =>
      rw [hc] at h
      have hc' := called_more hc
      obtain ⟨r1, e1, m1⟩ := y
      cases r1 with
      | ret v => exact .callG hf hc' (ih _ _ _ _ _ _ (Facts.drop_hold hF l v) h)
      | abort => simp only [Option.some.injEq] at h; subst h; exact .callAbort hf hc'
      | done => simp at h
      | exit d => simp at h
  | cond o a b =>
    simp only [execG] at h
    simp only [Stmt.fillL, Stmt.fill, List.singleton_append]
    cases hc : execG G P f top (if o.val e ≠ 0#32 then a else b) e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    have hc' := ih F _ _ _ _ _ hF hc
    rw [show Stmt.fillL F (if o.val e ≠ 0#32 then a else b) =
      if o.val e ≠ 0#32 then Stmt.fillL F a else Stmt.fillL F b by split <;> rfl] at hc'
    obtain ⟨fc, hc'⟩ := hc'
    obtain ⟨r1, e1, m1⟩ := y
    cases r1 with
    | done =>
      obtain ⟨fr, hr⟩ := ih [] _ _ _ _ _ (h0 _) h
      refine ⟨fc + fr + 1, fun f' hf1 => ?_⟩
      obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
      simp only [execG, hc' f'' (by omega)]; exact hr f'' (by omega)
    | _ =>
      refine ⟨fc + 1, fun f' hf1 => ?_⟩
      obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
      simp only [execG, hc' f'' (by omega)]; exact h
  | block b =>
    simp only [execG] at h
    simp only [Stmt.fillL, Stmt.fill]
    cases hc : execG G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    cases hw : fillOf F b with
    | some sk =>
      obtain ⟨s, k⟩ := sk
      obtain ⟨rfl, hok⟩ := fillOf_some hw
      obtain ⟨e', m', rfl, hn⟩ := fill_ok (P' := P) hTop hok hF hc
      exact hn.append (ih [] _ _ _ _ _ (h0 _) h)
    | none =>
    simp only [List.singleton_append]
    have hc' := ih F _ _ _ _ _ hF hc
    obtain ⟨r1, e1, m1⟩ := y
    cases r1 with
    | done => exact .blockDone hc' (ih [] _ _ _ _ _ (h0 _) h)
    | exit d => cases d with
      | zero => exact .block0 hc' (ih [] _ _ _ _ _ (h0 _) h)
      | succ d => simp only [Option.some.injEq] at h; subst h; exact .blockOut hc'
    | _ =>
      obtain ⟨fc, hc'⟩ := hc'
      refine ⟨fc + 1, fun f' hf1 => ?_⟩
      obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
      simp only [execG, hc' f'' (by omega)]; exact h
  | loop b =>
    simp only [execG] at h
    simp only [Stmt.fillL, Stmt.fill, List.singleton_append]
    cases hc : execG G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    obtain ⟨fc, hc'⟩ := ih [] _ _ _ _ _ (h0 _) hc
    obtain ⟨r1, e1, m1⟩ := y
    have again : ∀ d, (d = Res.done ∨ d = .exit 0) → execG G P f top (.loop b :: rest) e1 m1 = some r →
        (∀ f, fc ≤ f → execG G (P) f top (Stmt.fillL [] b) e m = some (d, e1, m1)) →
        Runs G (P) top (.loop (Stmt.fillL [] b) :: Stmt.fillL [] rest) e m r := by
      intro d hd h hc'
      obtain ⟨fr, hr⟩ := ih [] _ _ _ _ _ (h0 _) h
      simp only [Stmt.fillL, Stmt.fill, List.singleton_append] at hr
      refine ⟨fc + fr + 1, fun f' hf1 => ?_⟩
      obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
      rcases hd with rfl | rfl <;> simp only [execG, hc' f'' (by omega)] <;> exact hr f'' (by omega)
    cases r1 with
    | done => exact again _ (.inl rfl) h hc'
    | exit d => cases d with
      | zero => exact again _ (.inr rfl) h hc'
      | succ d =>
        refine ⟨fc + 1, fun f' hf1 => ?_⟩
        obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
        simp only [execG, hc' f'' (by omega)]; exact h
    | _ =>
      refine ⟨fc + 1, fun f' hf1 => ?_⟩
      obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
      simp only [execG, hc' f'' (by omega)]; exact h
  | exit d => exact .of (f := 1) (by simpa only [Stmt.fillL, Stmt.fill, List.singleton_append, execG] using h)
  | ret o => exact .of (f := 1) (by simpa only [Stmt.fillL, Stmt.fill, List.singleton_append, execG] using h)
  | abort => exact .of (f := 1) (by simpa only [Stmt.fillL, Stmt.fill, List.singleton_append, execG] using h)

/-- **The pass keeps every run of a call.** Where the guarded interpreter gives a call in the old
program a result, it gives the call in the new one the same result, locals and memory. `hTop`:
the last word of the address space is not in the guard (DMEM is far below it). -/
theorem fill_exec (G : Nat → Bool) (hTop : G (2 ^ 31 - 2) = false) (P : Program) (f top l : Nat)
    (g : Callee) (args : List Operand) (e : Nat → Word) (m : Nat → Half)
    (r : Res × (Nat → Word) × (Nat → Half)) (h : execG G P f top [.call l g args] e m = some r) :
    ∃ f', execG G P.fill f' top [.call l g args] e m = some r := by
  obtain ⟨f0, h'⟩ := prog_pass (F := Fn.fill) (K := fun G => G (2 ^ 31 - 2) = false) (fun _ => Fn.keep_name _ _) (fun _ => Fn.keeps_keep _ _)
    (fun _ g top h => plus_last h g top) false (by simp) (fun g G top e m x hG _ hx => ⟨x.2.1, Fn.keep_cases
      (C := fun g => Runs G (P.map Fn.fill) top g.body e m x) hx fun _ => by
        obtain ⟨k, hx⟩ := hx
        exact fill_exec_map G hG _ k [] top _ e m x (fun x hx => by simp at hx) (hx k (Nat.le_refl _))⟩) f G top _ e m r hTop (by simp) h
  exact ⟨f0, h' f0 (Nat.le_refl _)⟩

end Vspa.Backend.Mir
