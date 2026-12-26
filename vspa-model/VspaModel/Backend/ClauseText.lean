/-
A kernel's clause as data (docs/PROOFS.md, "The kernels' two texts"). `ClauseText` has a meaning in Lean, which is proved to be
the kernel's contract (`copyText_req`, `copyText_ok`, the same for the others), and a text in Rattle and AnTT (`rattle`, `antt`).
`tests/clauses` prints the text and has the crate that declares the kernels compared with it.

What is trusted in between: that the printers below write what `Need.Holds`, `ClauseText.Ok` and `ClauseText.Returns` mean. They are short for that.
-/
import VspaModel.Backend.Driver
import VspaModel.Backend.TranslationStmts
import VspaModel.Backend.KernelClauses
import VspaModel.Backend.IselProofs
import VspaModel.Proofs.CopyWord

namespace Vspa.Backend
open Vspa.Proofs

/-- A number in a clause: a literal, or an argument, an address in bytes or an integer. -/
inductive Num where
  | num (n : Nat)
  | arg (i : Nat)
  | add (a b : Num)
  | mul (a b : Num)

inductive Need where
  | lt (a b : Num)
  | le (a b : Num)
  /-- `a % m` is 0. -/
  | dvd (a : Num) (m : Nat)
  | or (c d : Need)

def Num.eval (v : List Word) : Num → Nat
  | .num n => n
  | .arg i => (v.getD i 0#32).toNat
  | .add a b => a.eval v + b.eval v
  | .mul a b => a.eval v * b.eval v

def Need.Holds (v : List Word) : Need → Prop
  | .lt a b => a.eval v < b.eval v
  | .le a b => a.eval v ≤ b.eval v
  | .dvd a m => a.eval v % m = 0
  | .or c d => c.Holds v ∨ d.Holds v

/-- What a kernel leaves in a block, in the words that the blocks (by their place in the clause) held before. -/
inductive Made where
  /-- the first `n` lines of block `src`, copied -/
  | copied (n : Num) (src : Nat)
  /-- word `rev10 g` is word `g` of block `src` -/
  | reversed (src : Nat)
  /-- `f`, a function called `name` in the crate's specs, of the arguments `args` and the blocks `srcs`. That the two functions are one is
  tested on some words (`namedAntt`), not proved, unless the clause brings the equations (`Equations`). -/
  | named (name : String) (args srcs : List Nat) (f : List Word → List (List Word) → List Word)

def Made.eval (v : List Word) (bs : List (List Word)) : Made → List Word
  | .copied n src => ((bs.getD src []).take (32 * n.eval v)).map copyWord
  | .reversed src => (List.range 1024).map fun g => (bs.getD src []).getD (rev10 g) 0#32
  | .named _ args srcs f => f (args.map (v.getD · 0#32)) (srcs.map (bs.getD · []))

/-- What a kernel returns. -/
inductive Sum where
  /-- twice the sum of the low 15 bits of the 32 words of block `src` -/
  | low (src : Nat)
  /-- `f`, a function called `name` in the crate's specs, of block `src` -/
  | named (name : String) (src : Nat) (f : List Word → Word)

def Sum.eval (bs : List (List Word)) : Sum → Word
  | .low src => sumLo2Spec fun i => (bs.getD src []).getD i 0#32
  | .named _ src f => f (bs.getD src [])

/-- `count` words from argument `arg` on. The kernel may load all of them. `left`: what they are afterwards, if they change. -/
structure Block where
  ghost : String
  arg : Nat
  count : Num
  left : Option Made

/-- The AnTT that says of the functions which a clause names (`Made.named`, `Sum.named`) what Lean's definitions say of `f`: the equations, each by `refl`. -/
structure Equations where
  /-- the module of `vspa` that has the functions, and the letter for it in `says` -/
  module : String
  short : String
  names : List String
  says : List String

structure ClauseText where
  /-- the symbol that is linked, the function's name in Rattle, and the record of the premises -/
  link : String
  name : String
  record : String
  /-- the arguments in their order; a `true` is a pointer. The premises are about the first `about`. -/
  args : List (String × Bool)
  about : Nat
  req : List (String × Need)
  /-- What the record gets behind the arguments, where it is one for several kernels: its premises with these numbers are `req`. -/
  given : List Num := []
  /-- Premises that are not in the record: one `requires` more, behind the lengths. -/
  also : List Need := []
  blocks : List Block
  /-- a word, or nothing -/
  result : Option Sum := none
  /-- whether `kernel_code` has a code for the kernel, whose test is compared with the premises (`codeAntt`) -/
  code : Bool := true
  /-- the file of `kernel_code/src` with that code -/
  codeIn : String := "Kernels"
  /-- where the named functions are not only tried -/
  equations : Option Equations := none
  /-- The numbers for which a named function is tried (`namedAntt`): the last arguments. -/
  tries : List (List Nat) := [[1], [2]]

namespace ClauseText

def Req (c : ClauseText) (v : List Word) : Prop := ∀ f ∈ c.req, f.2.Holds v
def Also (c : ClauseText) (v : List Word) : Prop := ∀ f ∈ c.also, f.Holds v

/-- The `k` words at byte address `p`. -/
def words (m : Nat → Half) (p : Word) (k : Nat) : List Word := (List.range k).map fun g => readWord m (p.toNat / 2 + 2 * g)

def _root_.Vspa.Backend.Block.at (b : Block) (v : List Word) (m : Nat → Half) : List Word := words m (v.getD b.arg 0#32) (b.count.eval v)

/-- Half-word `a` is outside block `b`. -/
def _root_.Vspa.Backend.Block.Out (b : Block) (v : List Word) (a : Nat) : Prop :=
  a < (v.getD b.arg 0#32).toNat / 2 ∨ (v.getD b.arg 0#32).toNat / 2 + 2 * b.count.eval v ≤ a

/-- No two blocks share memory: the `∗` between a Rattle clause's `requires*`. -/
def Apart (c : ClauseText) (v : List Word) : Prop := c.blocks.Pairwise fun b d => ∀ a, b.Out v a ∨ d.Out v a

/-- What the clause ensures, and that the rest of the memory stays as it was, which a Rattle clause doesn't say: its caller keeps it. -/
structure Ok (c : ClauseText) (v : List Word) (m m' : Nat → Half) : Prop where
  left : ∀ b ∈ c.blocks, b.at v m' = (b.left.map (Made.eval v (c.blocks.map (·.at v m)))).getD (b.at v m)
  rest : ∀ a, (∀ b ∈ c.blocks, b.left.isSome → b.Out v a) → m' a = m a

/-- What the clause ensures of the returned word `r`. -/
def Returns (c : ClauseText) (v : List Word) (m : Nat → Half) (r : Word) : Prop :=
  ∀ s, c.result = some s → r = s.eval (c.blocks.map (·.at v m))

end ClauseText

/-- `pf_copy_sx(y, x, n)`: `n` lines of 32 words; it loads five lines more. -/
def copyText : ClauseText where
  link := kernelSym copyKernel
  name := "copy_kernel"
  record := "CopyReq"
  args := [("y", true), ("x", true), ("n", false)]
  about := 3
  req := [
    ("pos", .lt (.num 0) (.arg 2)),
    ("bound", .le (.arg 2) (.num 65536)),
    ("x_line", .dvd (.arg 1) 128),
    ("y_line", .dvd (.arg 0) 128),
    ("apart", .or (.le (.add (.arg 1) (.mul (.num 128) (.add (.arg 2) (.num 5)))) (.arg 0))
      (.le (.add (.arg 0) (.mul (.num 128) (.arg 2))) (.arg 1)))]
  blocks := [
    ⟨"into", 0, .mul (.num 32) (.arg 2), some (.copied (.arg 2) 1)⟩,
    ⟨"from", 1, .mul (.num 32) (.add (.arg 2) (.num 5)), none⟩]

/-- `pf_bitrev_sx(dst, src)` -/
def bitrevText : ClauseText where
  link := kernelSym bitrevKernel
  name := "bitrev_kernel"
  record := "BitrevReq"
  args := [("dst", true), ("src", true)]
  about := 2
  req := [
    ("dst_block", .dvd (.arg 0) 4096),
    ("src_line", .dvd (.arg 1) 128),
    ("apart", .or (.le (.add (.arg 1) (.num 4096)) (.arg 0)) (.le (.add (.arg 0) (.num 4096)) (.arg 1)))]
  blocks := [⟨"into", 0, .num 1024, some (.reversed 1)⟩, ⟨"from", 1, .num 1024, none⟩]

/-- `pf_sum_lo2_sx(line)` -/
def sumLo2Text : ClauseText where
  link := kernelSym sumLo2Kernel
  name := "sum_lo2_kernel"
  record := "SumLo2Req"
  args := [("line", true)]
  about := 1
  req := [("aligned", .dvd (.arg 0) 4)]
  blocks := [⟨"words", 0, .num 32, none⟩]
  result := some (.low 0)

/-! ## The premises are the contracts' -/

theorem sumLo2Text_aligned (line : Word) : sumLo2Text.Req [line] ↔ line.toNat % 4 = 0 :=
  ⟨fun h => h _ (.head _), fun h f hf => by
    simp only [sumLo2Text, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf
    exact h⟩

theorem sumLo2Text_req (line : Word) (m : Nat → Half) : sumLo2Text.Req [line] ↔ Mir.sumLo2.pre [line] m :=
  (sumLo2Text_aligned line).trans (sumLo2Req_iff line)

theorem copyText_CopyReq (y x n : Word) : copyText.Req [y, x, n] ↔ CopyReq y x n := by
  constructor
  · intro h
    exact ⟨h _ (.head _), h _ (.tail _ (.head _)), h _ (.tail _ (.tail _ (.head _))), h _ (.tail _ (.tail _ (.tail _ (.head _)))),
      h _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩ f hf
    simp only [copyText, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5

theorem bitrevText_BitrevReq (dst src : Word) : bitrevText.Req [dst, src] ↔ BitrevReq dst src := by
  constructor
  · intro h
    exact ⟨h _ (.head _), h _ (.tail _ (.head _)), h _ (.tail _ (.tail _ (.head _)))⟩
  · rintro ⟨h1, h2, h3⟩ f hf
    simp only [bitrevText, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3

/-- **The text's premises are the proved contract's**, no more and no less. -/
theorem copyText_req (y x n : Word) (m : Nat → Half) : copyText.Req [y, x, n] ↔ Mir.copy.pre [y, x, n] m :=
  (copyText_CopyReq y x n).trans (copyReq_iff y x n)

theorem bitrevText_req (dst src : Word) :
    bitrevText.Req [dst, src] ↔ Pre (dst >>> 1) (src >>> 1) ∧ dst.toNat % 2 = 0 ∧ src.toNat % 2 = 0 :=
  (bitrevText_BitrevReq dst src).trans (bitrevReq_iff dst src)

/-! ## The kernels do what the texts ensure -/

theorem readWord_same (m m' : Nat → Half) (h : Nat) (he : h % 2 = 0) (h0 : m' h = m h) (h1 : m' (h + 1) = m (h + 1)) :
    readWord m' h = readWord m h := readWord_congr m' m h he h0 h1

/-- A block that no write reached. -/
theorem words_kept (m m' : Nat → Half) (p : Word) (hp : p.toNat % 4 = 0) (k : Nat)
    (h : ∀ a, p.toNat / 2 ≤ a → a < p.toNat / 2 + 2 * k → m' a = m a) : ClauseText.words m' p k = ClauseText.words m p k :=
  List.map_congr_left fun g hg => by
    have hg := List.mem_range.mp hg
    exact readWord_same m m' _ (by omega) (h _ (by omega) (by omega)) (h _ (by omega) (by omega))

theorem words_getD (m : Nat → Half) (p : Word) (k g : Nat) (hg : g < k) :
    (ClauseText.words m p k).getD g 0#32 = readWord m (p.toNat / 2 + 2 * g) := by
  unfold ClauseText.words
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hg]
  rfl

set_option maxRecDepth 20000 in
/-- **`pf_copy_sx` does what the text ensures**, where its premises hold. `Mir.copy.sem` is `copyKernel.post` (`copy_sem_ok`). -/
theorem copyText_ok (m : Nat → Half) (y x n : Word) (h : copyText.Req [y, x, n]) :
    copyText.Ok [y, x, n] m (Mir.applyWrites m (Mir.copy.sem [y, x, n] m).2) := by
  have h := (copyText_CopyReq y x n).mp h
  have hy := h.y_line
  have hx := h.x_line
  have ha := h.apart
  obtain ⟨hr, ho⟩ := words_spec m (y.toNat / 2) (by omega)
    (fun g => copyWord (readWord m (x.toNat / 2 + 2 * g))) (32 * n.toNat)
  refine ⟨?_, fun a h => ho a (h _ (.head _) rfl)⟩
  intro b hb
  simp only [copyText, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · show (List.range (32 * n.toNat)).map _ = (((List.range (32 * (n.toNat + 5))).map _).take (32 * n.toNat)).map copyWord
    rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega), List.map_map]
    exact List.map_congr_left fun g hg => hr g (List.mem_range.mp hg)
  · exact words_kept _ _ x (by omega) (32 * (n.toNat + 5)) fun a h1 h2 => ho a (by omega)

/-- The words `v g` written to the places `rev10 g`. -/
theorem scatter_spec (m : Nat → Half) (d : Nat) (hd : d % 2 = 0) (v : Nat → Word) (N : Nat) (hN : N ≤ 1024) :
    (∀ g, g < N → readWord (Mir.applyWrites m ((List.range N).flatMap fun g => Mir.wordWrites (d + 2 * rev10 g) (v g))) (d + 2 * rev10 g) = v g) ∧
    ∀ a, (∀ g, g < N → a < d + 2 * rev10 g ∨ d + 2 * rev10 g + 2 ≤ a) →
      Mir.applyWrites m ((List.range N).flatMap fun g => Mir.wordWrites (d + 2 * rev10 g) (v g)) a = m a := by
  induction N with
  | zero => exact ⟨fun g hg => absurd hg (by omega), fun a _ => rfl⟩
  | succ N ih =>
    obtain ⟨hr, ho⟩ := ih (by omega)
    have one := words_spec (Mir.applyWrites m ((List.range N).flatMap fun g => Mir.wordWrites (d + 2 * rev10 g) (v g)))
      (d + 2 * rev10 N) (by omega) (fun _ => v N) 1
    rw [List.range_succ, List.flatMap_append, applyWrites_append]
    refine ⟨fun g hg => ?_, fun a ha => ?_⟩
    · by_cases e : g = N
      · subst e; exact one.1 0 (by omega)
      · have hne : rev10 g ≠ rev10 N := fun c => e (rev10_inj (by omega) (by omega) c)
        rw [← hr g (by omega)]
        exact readWord_same _ _ _ (by omega) (one.2 _ (by omega)) (one.2 _ (by omega))
    · rw [← ho a fun g hg => ha g (by omega)]
      exact one.2 a (by have := ha N (by omega); omega)

set_option maxRecDepth 20000 in
/-- **`Mir.bitrev`, which the translation takes for the call, does what the text ensures**. -/
theorem bitrevText_ok (m : Nat → Half) (dst src : Word) (h : bitrevText.Req [dst, src]) :
    bitrevText.Ok [dst, src] m (Mir.applyWrites m (Mir.bitrev.sem [dst, src] m).2) := by
  have h := (bitrevText_BitrevReq dst src).mp h
  have hd := h.dst_block
  have hs := h.src_line
  have ha := h.apart
  obtain ⟨hr, ho⟩ := scatter_spec m (dst.toNat / 2) (by omega) (fun g => readWord m (src.toNat / 2 + 2 * g)) 1024 (by omega)
  have ho' : ∀ a, a < dst.toNat / 2 ∨ dst.toNat / 2 + 2048 ≤ a →
      Mir.applyWrites m (Mir.bitrev.sem [dst, src] m).2 a = m a := fun a h => ho a fun g hg => by have := rev10_lt hg; omega
  have b1 : ClauseText.words (Mir.applyWrites m (Mir.bitrev.sem [dst, src] m).2) dst 1024 =
      (List.range 1024).map fun g => (ClauseText.words m src 1024).getD (rev10 g) 0#32 :=
    List.map_congr_left fun g hg => by
      have hg := List.mem_range.mp hg
      have e := hr (rev10 g) (rev10_lt hg)
      rw [rev10_rev10_all g hg] at e
      exact e.trans (words_getD m src 1024 (rev10 g) (rev10_lt hg)).symm
  refine ⟨?_, fun a h => ho' a (h _ (.head _) rfl)⟩
  intro b hb
  simp only [bitrevText, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact b1
  · exact words_kept _ _ src (by omega) 1024 fun a h1 h2 => ho' a (by omega)

set_option maxRecDepth 20000 in
theorem bitrev_mem (o t : Nat → Word) (dst src : Word) (h : BitrevReq dst src)
    (hr : ∀ g, g < 1024 → t (dst.toNat / 4 + rev10 g) = o (src.toNat / 4 + g))
    (ho : ∀ x, x < dst.toNat / 4 ∨ dst.toNat / 4 + 1024 ≤ x → t x = o x) :
    halves t = Mir.applyWrites (halves o) (Mir.bitrev.sem [dst, src] (halves o)).2 := by
  have hd := h.dst_block
  have hs := h.src_line
  obtain ⟨hr', ho'⟩ := scatter_spec (halves o) (dst.toNat / 2) (by omega) (fun g => readWord (halves o) (src.toNat / 2 + 2 * g)) 1024 (by omega)
  have key : (fun w => readWord (Mir.applyWrites (halves o) (Mir.bitrev.sem [dst, src] (halves o)).2) (2 * w)) = t := by
    funext w
    by_cases c : w < dst.toNat / 4 ∨ dst.toNat / 4 + 1024 ≤ w
    · rw [ho w c, ← readWord_halves o w]
      exact readWord_same _ _ _ (by omega) (ho' _ fun g hg => by have := rev10_lt hg; omega)
        (ho' _ fun g hg => by have := rev10_lt hg; omega)
    · have hj : w - dst.toNat / 4 < 1024 := by omega
      have hb := rev10_rev10_all _ hj
      have hl := rev10_lt hj
      have e := hr' (rev10 (w - dst.toNat / 4)) hl
      have e2 := hr (rev10 (w - dst.toNat / 4)) hl
      rw [hb] at e e2
      rw [show dst.toNat / 4 + (w - dst.toNat / 4) = w by omega] at e2
      rw [show dst.toNat / 2 + 2 * (w - dst.toNat / 4) = 2 * w by omega] at e
      rw [e2, ← readWord_halves o, show 2 * (src.toNat / 4 + rev10 (w - dst.toNat / 4)) =
        src.toNat / 2 + 2 * rev10 (w - dst.toNat / 4) by omega]
      exact e
  rw [← key]
  exact halves_readWord _

/-- **`bitrevKernel`'s postcondition is that meaning**: the memory after a run of the machine code is `Mir.bitrev`'s. -/
theorem bitrev_sem_ok (v t : View) (dst src : Word) (hd : v.a 0 = dst >>> 1) (hs : v.a 1 = src >>> 1) (h : BitrevReq dst src)
    (hp : bitrevKernel.post v t) :
    halves t.mem = Mir.applyWrites (halves v.mem) (Mir.bitrev.sem [dst, src] (halves v.mem)).2 := by
  obtain ⟨hr, ho, -⟩ := hp
  rw [hd, toNat_shr1, Nat.div_div_eq_div_mul] at hr ho
  rw [hs, toNat_shr1, Nat.div_div_eq_div_mul] at hr
  exact bitrev_mem v.mem t.mem dst src h hr ho

set_option maxRecDepth 20000 in
/-- **`pf_sum_lo2_sx` does what the text ensures**: it returns the sum, and changes nothing. `Mir.sumLo2.sem` is `sumLo2Kernel.post`
(`sumLo2_sem_ok`). -/
theorem sumLo2Text_ok (m : Nat → Half) (line : Word) :
    sumLo2Text.Ok [line] m (Mir.applyWrites m (Mir.sumLo2.sem [line] m).2) ∧
      sumLo2Text.Returns [line] m (Mir.sumLo2.sem [line] m).1 := by
  refine ⟨⟨fun b hb => ?_, fun _ _ => rfl⟩, fun s hs => ?_⟩
  · simp only [sumLo2Text, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    rfl
  · cases hs
    exact sumLo2Spec_congr _ _ fun i hi => (words_getD m line 32 i hi).symm

/-- The sum in numbers, as the generated AnTT file has it. -/
def lowSum : List Nat → Nat
  | [] => 0
  | w :: rest => w % 2 ^ 15 + lowSum rest

theorem lowSum_append (a b : List Nat) : lowSum (a ++ b) = lowSum a + lowSum b := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons w a ih => show _ + lowSum (a ++ b) = _; rw [ih]; exact (Nat.add_assoc _ _ _).symm

theorem sum_toNat (ws : List Word) (h : ws.length = 32) :
    (Sum.eval [ws] (.low 0)).toNat = 2 * lowSum (ws.map BitVec.toNat) := by
  have go : ∀ k, k ≤ ws.length →
      (List.range k).foldl (fun acc i => acc + (ws.getD i 0#32).toNat % 2 ^ 15) 0 = lowSum ((ws.take k).map BitVec.toNat) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have e : ws.getD k 0#32 = ws[k] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
      rw [List.range_succ, List.foldl_append, ih (by omega), List.take_succ_eq_append_getElem hk, List.map_append, lowSum_append]
      show _ + (ws.getD k 0#32).toNat % 2 ^ 15 = _ + (ws[k].toNat % 2 ^ 15 + 0)
      rw [e, Nat.add_zero]
  show (sumLo2Spec fun i => ws.getD i 0#32).toNat = _
  have e := go 32 (by omega)
  rw [List.take_of_length_le (by omega)] at e
  rw [sumLo2Spec_toNat, e]

/-! ## Words in numbers -/

/-- A half-word that the unit copied: 0x8000 becomes 0. The generated AnTT file proves the same of its `copy_word`. -/
def flushed (h : Nat) : Nat := if h = 0x8000 then 0 else h

theorem flush0_toNat (h : Half) : (flush0 h).toNat = flushed h.toNat := by
  unfold flush0 flushed
  by_cases e : h = 0x8000#16
  · subst e; rfl
  · have e' : ¬h.toNat = 0x8000 := fun c => e (BitVec.eq_of_toNat_eq c)
    rw [if_neg e, if_neg e']

/-- `copyWord` in numbers, as the generated AnTT file has it. -/
theorem copyWord_toNat (w : Word) :
    (copyWord w).toNat = flushed (w.toNat % 2 ^ 16) + flushed (w.toNat / 2 ^ 16) * 2 ^ 16 := by
  have hw := w.isLt
  have e : copyWord w = flush0 ((w >>> 16).setWidth 16) ++ flush0 (w.setWidth 16) := by
    unfold copyWord
    rw [cpHalf_eq, cpHalf_eq]
    generalize flush0 (w.setWidth 16) = a
    generalize flush0 ((w >>> 16).setWidth 16) = b
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append]
    by_cases c : i < 16
    · simp [c, hi]
    · have := BitVec.getLsbD_of_ge a i (by omega)
      simp [c, hi, this]
      omega
  rw [e, BitVec.toNat_append, flush0_toNat, flush0_toNat]
  have e1 : (w.setWidth 16).toNat = w.toNat % 2 ^ 16 := by simp
  have e2 : ((w >>> 16).setWidth 16).toNat = w.toNat / 2 ^ 16 := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  rw [e1, e2]
  have hlt : flushed (w.toNat % 2 ^ 16) < 2 ^ 16 := by unfold flushed; split <;> omega
  rw [← Nat.shiftLeft_add_eq_or_of_lt hlt, Nat.shiftLeft_eq, Nat.add_comm]

/-- A word of `ClauseText.words` in the bytes at its address, the lowest first. The generated AnTT file proves the same of the bytes that
Rattle's semantics reads as a `u32`. -/
theorem word_bytes (m : Nat → Half) (p : Word) (hp : p.toNat % 4 = 0) (g : Nat) :
    (readWord m (p.toNat / 2 + 2 * g)).toNat =
      (byteView m (p.toNat + 4 * g)).toNat + (byteView m (p.toNat + 4 * g + 1)).toNat * 2 ^ 8 +
        (byteView m (p.toNat + 4 * g + 2)).toNat * 2 ^ 16 + (byteView m (p.toNat + 4 * g + 3)).toNat * 2 ^ 24 := by
  unfold readWord byteView
  dsimp only
  generalize hh : p.toNat / 2 + 2 * g = h
  rw [show h - h % 2 = h by omega, show (p.toNat + 4 * g) / 2 = h by omega, show (p.toNat + 4 * g) % 2 = 0 by omega,
    show (p.toNat + 4 * g + 1) / 2 = h by omega, show (p.toNat + 4 * g + 1) % 2 = 1 by omega,
    show (p.toNat + 4 * g + 2) / 2 = h + 1 by omega, show (p.toNat + 4 * g + 2) % 2 = 0 by omega,
    show (p.toNat + 4 * g + 3) / 2 = h + 1 by omega, show (p.toNat + 4 * g + 3) % 2 = 1 by omega]
  have a := (m h).isLt
  have b := (m (h + 1)).isLt
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [← Nat.shiftLeft_add_eq_or_of_lt a, Nat.shiftLeft_eq]
  omega

/-! ## The texts -/

/-- `names`: how the arguments are written. A sum is in brackets inside a product. -/
def Num.text (names : List String) : Num → String
  | .num n => toString n
  | .arg i => names.getD i "?"
  | .add a b => s!"{a.text names} + {b.text names}"
  | .mul (.add a b) c => s!"({a.text names} + {b.text names}) * {factor c}"
  | .mul a b => s!"{a.text names} * {factor b}"
where
  /-- As the right side of a product, or as an argument. -/
  factor
  | .add a b => s!"({a.text names} + {b.text names})"
  | .mul a b => s!"({Num.text names (.mul a b)})"
  | t => t.text names

def Need.text (names : List String) : Need → String
  | .lt a b => s!"{a.text names} < {b.text names}"
  | .le a b => s!"{a.text names} ≤ {b.text names}"
  | .dvd a m => s!"({a.text names}) % {m} ≡ 0"
  | .or c d => s!"({c.text names}) ⊎ ({d.text names})"

/-- The same as a test, a `Bool` of AnTT. -/
def Need.test (names : List String) : Need → String
  | .lt a b => s!"ltb {Num.text.factor names a} {Num.text.factor names b}"
  | .le a b => s!"leb {side a} {side b}"
  | .dvd a m => s!"eqb ({a.text names} % {m}) 0"
  | .or c d => s!"({c.test names} || {d.test names})"
where side
  | .num n => toString n
  | .arg i => names.getD i "?"
  | t => s!"({t.text names})"

/-- `ghosts`: how the blocks are written. -/
def Made.text (names ghosts : List String) : Made → String
  | .copied n src => s!"specs.copied {n.text names} {ghosts.getD src "?"}"
  | .reversed src => s!"specs.reversed {ghosts.getD src "?"}"
  | .named name args srcs _ => s!"specs.{name} {" ".intercalate (args.map (names.getD · "?") ++ srcs.map (ghosts.getD · "?"))}"

def Sum.text (ghosts : List String) : Sum → String
  | .low src => s!"specs.sum_lo2 {ghosts.getD src "?"}"
  | .named name src _ => s!"specs.{name} {ghosts.getD src "?"}"

namespace ClauseText

/-- The declaration in Rattle. A block that the kernel only reads is lent: the caller gives a `share` of its bytes `held`, which spell the
words, and gets the same back. So the clause says that the words are there, and are there afterwards, as `words_at` says it of the
blocks that are written, for which the caller has to own them whole. Where several blocks are lent, the two ghosts are named after the
pointers: `share_a`, `held_a`. -/
def rattle (c : ClauseText) : String :=
  let names := c.args.map (·.1)
  let ghosts := c.blocks.map (·.ghost)
  let writes := fun i => c.blocks.any fun b => b.arg == i && b.left.isSome
  let types := c.args.zipIdx.map fun ((n, p), i) => s!"{n}: {if !p then "u32" else if writes i then "*mut u32" else "*const u32"}"
  let at' := (c.args.take c.about).map fun (n, p) => if p then n ++ ".address" else n
  let given := c.given.map (Num.text.factor names)
  let ptr := fun (b : Block) => names.getD b.arg "?"
  let tag := fun (b : Block) => if (c.blocks.filter (·.left.isNone)).length ≤ 1 then "" else "_" ++ ptr b
  let lent := fun (b : Block) => s!"specs.lent_at {ptr b} share{tag b} {b.ghost} held{tag b}"
  String.intercalate "\n" ([
    "#[total]",
    s!"#[link_name = \"{c.link}\"]",
    s!"pub fn {c.name}({", ".intercalate types}){if c.result.isSome then " -> u32" else ""}"] ++
    (c.blocks.flatMap fun b => (if b.left.isNone then [s!"    ghost share{tag b}: \{ specs.Share }", s!"    ghost held{tag b}: \{ specs.Bytes }"] else []) ++
      [s!"    ghost {b.ghost}: \{ List ℕ }"]) ++
    [s!"    requires \{ specs.{c.record} {" ".intercalate (at' ++ given)} }"] ++
    (c.blocks.map fun b => s!"    requires \{ length {b.ghost} ≡ {b.count.text names} }") ++
    (if c.also.isEmpty then [] else [s!"    requires \{ {" × ".intercalate (c.also.map (Need.text names))} }"]) ++
    (c.blocks.map fun b => s!"    requires* \{ {if b.left.isNone then lent b else s!"specs.words_at {ptr b} {b.ghost}"} }") ++
    (c.result.toList.map fun s => s!"    ensures \{ result ≡ {s.text ghosts} }") ++
    (c.blocks.map fun b => s!"    ensures* \{ {match b.left with
      | none => lent b
      | some t => s!"specs.words_at {ptr b} ({t.text names ghosts})"} }")) ++ ";"

/-- Words to try a kernel's function on: every fourth has a half that is 0, the largest or the smallest number. -/
def tryWords (seed count : Nat) : List Word :=
  ((List.range count).foldl (fun (x, out) i =>
    let x := (x * 1664525 + 1013904223) % 2 ^ 32
    let y := x / 2 ^ 12 ^^^ x * 2 ^ 11 % 2 ^ 32
    let edge := [0, 0x7fff, 0x8000, 0x8001, 0xffff, 1].getD (i / 4 % 6) 0
    (x, (if i % 8 == 3 then y / 2 ^ 16 * 2 ^ 16 + edge else if i % 8 == 7 then edge * 2 ^ 16 + y % 2 ^ 16 else y) :: out)) (seed, [])).2.reverse.map (BitVec.ofNat 32)

/-- `name` of the crate's specs gives the words of `f`, for the last arguments in `tries`. clauses.py puts the names of the definitions for `ARITHMETIC`. -/
def namedAntt (c : ClauseText) (name : String) (args srcs : List Nat) (f : List Word → List (List Word) → List Word) : List String :=
  let list := fun (ws : List Word) => s!"[ {", ".intercalate (ws.map fun w => toString w.toNat)} ]"
  ["-- Some words, tried. That the function is Lean's is not proved."] ++ c.tries.zipIdx.flatMap fun (last, i) =>
    let n := i + 1
    let v := (List.replicate (c.args.length - last.length) 0#32) ++ last.map (BitVec.ofNat 32)
    let bs := srcs.map fun i => tryWords (1000 * n + i) (((c.blocks[i]?.map Block.count).getD (Num.num 0)).eval v)
    let vs := args.map (v.getD · 0#32)
    ["", s!"pub tried_{n} : {name} {" ".intercalate (vs.map (fun w => toString w.toNat) ++ bs.map list)}", s!"    ≡ {list (f vs bs)}", "unfolding ARITHMETIC", s!"tried_{n} = refl"]

/-- The AnTT that says of the names in `Made.text` and `Sum.text` what `Made.eval` and `Sum.eval` say of Lean's: the names it needs, and its declarations. -/
def madeAntt (c : ClauseText) : List String × List String :=
  if let some e := c.equations then (e.names, e.says)
  else if c.result matches some (.low ..) then (["sum_lo2"], [
    "pub sum_lo2_same : (words : List ℕ) → sum_lo2 words ≡ K.sum_lo2 words",
    "sum_lo2_same words = refl",
    "",
    "-- `lowSum`",
    "abbrev pub low_sum : List ℕ → ℕ",
    "low_sum [] = 0",
    "low_sum (w ∷ rest) = w % 2 ^ 15 + low_sum rest",
    "",
    "pub lo_sum_is : (words : List ℕ) → K.lo_sum words ≡ low_sum words",
    "unfolding K.lo_sum",
    "lo_sum_is [] = refl",
    "lo_sum_is (w ∷ rest) = ap (λ n. w % 2 ^ 15 + n) (lo_sum_is rest)",
    "",
    "-- `sum_toNat`",
    "pub sum_lo2_is : (words : List ℕ) → length words ≡ 32 → K.sum_lo2 words ≡ 2 * low_sum words",
    "sum_lo2_is words long = K.sum_lo2-no_wrap words (omega long) ∙ omega (lo_sum_is words)"])
  else if let some (name, args, srcs, f) := c.blocks.findSome? (fun b => match b.left with | some (.named name args srcs f) => some (name, args, srcs, f) | _ => none) then
    ([name], c.namedAntt name args srcs f)
  else if c.blocks.any (fun b => b.left matches some (.copied ..)) then (["copied"], [
    "pub copied_words : (n : ℕ) (from : List ℕ) → copied n from ≡ map copy_word (take (32 * n) from)",
    "copied_words n from = refl",
    "",
    "abbrev pub flushed : ℕ → ℕ",
    "flushed h = cond (eqb h 0x8000) 0 h",
    "",
    "pub copy_word_is : (w : ℕ) → w < 2 ^ 32 → copy_word w ≡ flushed (w % 2 ^ 16) + flushed (w / 2 ^ 16) * 2 ^ 16",
    "unfolding copy_word",
    "copy_word_is w lt =",
    "    let hi_lt : w / 2 ^ 16 < 2 ^ 16 = omega in",
    "    let hi : w / 2 ^ 16 % 2 ^ 16 ≡ w / 2 ^ 16 = mod-eq_of_lt hi_lt in",
    "    let a : cp_half (w % 2 ^ 16) ≡ flushed (w % 2 ^ 16) = cp_half-flush (w % 2 ^ 16) (mod-lt w (two-pow-pos 16)) in",
    "    let b : cp_half (w / 2 ^ 16) ≡ flushed (w / 2 ^ 16) = cp_half-flush (w / 2 ^ 16) hi_lt in",
    "    rw (hi, a, b) refl"])
  else if c.blocks.any (fun b => b.left matches some (.reversed ..)) then (["reversed"], [
    "pub reversed_same : (from : List ℕ) → reversed from ≡ K.reversed from",
    "reversed_same from = refl",
    "",
    "pub reversed_words : (from : List ℕ) → K.reversed from ≡ map (λ g. get_or from (rev10 g) 0) (upto 0 1024)",
    "unfolding K.reversed",
    "reversed_words from = refl",
    "",
    "pub rev10_is : map rev10 (upto 0 1024) ≡",
    s!"    [ {", ".intercalate ((List.range 1024).map fun g => toString (rev10 g))} ]",
    "unfolding rev10 rev_go upto",
    "rev10_is = refl"])
  else ([], [])

/-- The AnTT that says of the kernel's code (`kernel_code/src`) that its test is the premises, one by one, and that it faults where
the test fails. So a program none of whose runs faults meets the premises at each call. -/
def codeAntt (c : ClauseText) : List String :=
  if !c.code then [] else
  let stem := c.name.replace "_kernel" ""
  let about := c.args.take c.about
  let names := about.map (·.1)
  let binds := c.args.map fun (n, p) => if p then s!"({n} : Pointer)" else s!"(t_{n} : IntTy) ({n} : ℕ)"
  let values := c.args.map fun (n, p) => if p then s!"ptr {n}" else s!"int t_{n} (pos {n})"
  let bound := c.args.map fun (n, p) => if p then n else s!"t_{n} {n}"
  let at' := about.map fun (n, p) => if p then n ++ ".address" else n
  let computes := c.madeAntt.1
  let from' := (c.equations.map (·.short)).getD "K"
  let given := " ".intercalate (computes.map fun f => s!"{from'}.{f}")
  [ "",
    s!"pub test_is : ({" ".intercalate names} : ℕ)",
    s!"    → Code.{stem}_asks {" ".intercalate names}",
    s!"      ≡ ({" && ".intercalate (c.req.map (·.2.test names))})",
    s!"test_is {" ".intercalate names} = refl",
    "",
    s!"pub faults_else : {" ".intercalate binds} (result : Concrete) → Code.{stem}_asks {" ".intercalate at'} ≡ false",
    s!"    → Code.{stem}_code {given} [ {", ".intercalate values} ] result ≡ node fault",
    s!"unfolding Code.{stem}_code",
    s!"faults_else {" ".intercalate bound} result fails = rw fails refl"]

/-- An AnTT module that checks only if the crate's record of premises and the functions of its `ensures` (module `Specs`) are the text's,
its `copy_word` does what `copyWord_toNat` says of `copyWord`, and the kernel's code faults where the premises fail (`codeAntt`). -/
def antt (c : ClauseText) : String :=
  let names := (c.args.take c.about).map (·.1)
  let all := " ".intercalate names
  let asks := " ".intercalate (c.record :: names ++ c.given.map (Num.text.factor names))
  let fields (r : String) := "; ".intercalate (c.req.map fun (f, _) => s!"{f} = {r}.{f}")
  let (made, says) := c.madeAntt
  String.intercalate "\n" ([
    "-- Generated from Lean's `ClauseText` (VspaModel/Backend/ClauseText.lean).",
    s!"from VspaClauses.Specs use {", ".intercalate (c.record :: made)}",
    "from vspa.Vspa.Kernels use copy_word, cp_half, cp_half-flush, rev10, rev_go, upto",
    "use vspa.Vspa.Kernels as K"] ++
    (c.equations.toList.map fun e => s!"use {e.module} as {e.short}") ++ [
    "use vspa.Vspa.Ops as O",
    "use vspa.Vspa.F32 as S",
    s!"use VspaCode.{c.codeIn} as Code",
    "from Prim.Native.Nat use bit_and, bit_xor, min, suc, zero, ℕ, ◌%◌, ◌*◌, ◌+◌, ◌-◌, ◌/◌, ◌<◌, ◌^◌, ◌≤◌",
    "from native.Bool use eqb, leb, ltb",
    "from native.List use drop, get_or, length, set, take",
    "from native.Nat use mod-eq_of_lt, mod-lt",
    "from native.Bits use two-pow-pos",
    "from std.Bool use cond, false, true, xor, ◌&&◌, ◌||◌",
    "from RattleLanguage.Bytes use from_list, read_number",
    "from RattleLanguage.Layout.Scalars use int_layout",
    "from RattleIntegers.Integer use pos",
    "from RattleLanguage.Syntax use IntTy, u32",
    "from RattleLanguage.Types use Concrete",
    "from RattleTrees.Node use fault",
    "from RattleTrees.Tree use node",
    "from RattleLanguage.Target use Target, little_endian",
    "from RattleLanguage.Value use Pointer, Provenance, byte, from_bits, int, ptr",
    "from std.List use List, [], map, ◌++◌, ◌∷◌",
    "from RattleLanguage.Options use bind",
    "from std.Option use some",
    "from std.Logic use ◌⊎◌",
    "from std.Path use ap, refl, ◌∙◌, ◌≡◌",
    "",
    s!"pub record Asked ({all} : ℕ) : Type 0 where"] ++
    (c.req.map fun (f, p) => s!"  pub {f} : {p.text names}") ++ [
    "",
    s!"pub no_less : ({all} : ℕ) → {asks} → Asked {all}",
    s!"no_less {all} r = record \{ {fields "r"} }",
    "",
    s!"pub no_more : ({all} : ℕ) → Asked {all} → {asks}",
    s!"no_more {all} r = record \{ {fields "r"} }",
    ""] ++ says ++ c.codeAntt ++ [
    "",
    "-- The bytes that Rattle's semantics decodes as a `u32`, as `word_bytes` says of Lean's words.",
    "pub word_bytes : (a b c d : ℕ) (p : Provenance)",
    "    → read_number little_endian 4 (from_list [ byte a p, byte b p, byte c p, byte d p ])",
    "      ≡ some (a + b * 2 ^ 8 + c * 2 ^ 16 + d * 2 ^ 24)",
    "word_bytes a b c d p = ap some omega",
    "",
    "pub u32_bytes : (t : Target) → t.endianness ≡ little_endian → (a b c d : ℕ) (p : Provenance)",
    "    → (int_layout t u32).decode (from_list [ byte a p, byte b p, byte c p, byte d p ])",
    "      ≡ some (int u32 (from_bits u32 (a + b * 2 ^ 8 + c * 2 ^ 16 + d * 2 ^ 24)))",
    "u32_bytes t little a b c d p =",
    "    ap (λ order. bind (read_number order 4 (from_list [ byte a p, byte b p, byte c p, byte d p ])) λ n. some (int u32 (from_bits u32 n))) little",
    "    ∙ ap (λ o. bind o λ n. some (int u32 (from_bits u32 n))) (word_bytes a b c d p)",
    ""])

end ClauseText

/-- The kernels that have a text here. -/
def clauseTexts : List ClauseText := [copyText, bitrevText, sumLo2Text]

end Vspa.Backend
