/-
The clause of a line kernel for its Rattle declaration, from the same description as its proof (docs/PROOFS.md, "Line kernels"): `LineKernel.clause` is a `ClauseText`, with theorems that
its premises are the kernel's (`clause_pre`) and that the kernel does what it ensures (`clause_ok`). `LineCrate.lib` writes the crate `rattle/kernel_NAME` around it;
`tests/clauses` compares the declaration.

The premises say nothing of where the buffers lie. That they lie in the data memory, which the chip's address registers need, is a condition on the image (`InDataMemory`).
-/
import VspaModel.Backend.ClauseText
import VspaModel.Backend.LineKernel

namespace Vspa.Backend
open Vspa.Machine.Lines (Shape Buf Env)
open Mir (argN applyWrites)

namespace LineKernel
variable (k : LineKernel)

/-- `unit * n + more`, where `n` is the argument with the number `l`. -/
def linesNum (l unit more : Nat) : Num :=
  if unit = 0 then .num more else
  let r : Num := if unit = 1 then .arg l else .mul (.num unit) (.arg l)
  if more = 0 then r else .add r (.num more)

theorem linesNum_eval (v : List Word) (l unit more : Nat) : (linesNum l unit more).eval v = unit * argN v l + more := by
  unfold linesNum argN
  split
  · next h => subst h; simp [Num.eval]
  · split <;> split <;> rename_i h1 h2 <;> simp [Num.eval, h1, h2]

/-- The lines of an input and of the output, as numbers of the clause. -/
def bufNum (bf : Buf) : Num := linesNum (k.nb + 1) (if bf.fixed then 0 else k.shape.unit) bf.ahead
def outNum : Num := linesNum (k.nb + 1) k.shape.outU k.shape.rest

theorem bufNum_eval (v : List Word) (bf : Buf) : (k.bufNum bf).eval v = bf.lines k.shape (k.rounds v) := by
  unfold bufNum Buf.lines rounds
  rw [linesNum_eval]
  split <;> simp

theorem outNum_eval (v : List Word) : k.outNum.eval v = k.shape.lines (k.rounds v) := linesNum_eval ..

/-- The premises about input `b`: at the start of a line, and apart from the output. That an input may also be the output (`Buf.over`) is not in the clause: Rattle lends the one and wants
the other whole. -/
def bufNeeds (ins : List String) (b : Nat) (bf : Buf) : List (String × Need) :=
  let x := ins.getD b "?"
  [(x ++ "_line", .dvd (.arg (b + 1)) 128),
   (x ++ "_apart", .or (.le (.add (.arg (b + 1)) (.mul (.num 128) (k.bufNum bf))) (.arg 0)) (.le (.add (.arg 0) (.mul (.num 128) k.outNum)) (.arg (b + 1))))]

/-- The lines of the inputs, by the words of the blocks. -/
def blockEnv (bs : List (List Word)) : Env := fun b i w => (bs.getD b []).getD (32 * i + w) 0#32

/-- The words of the output, by the words of the inputs. -/
def made (v : List Word) (bs : List (List Word)) : List Word :=
  let n := (v.getD 0 0#32).toNat
  (List.range (32 * k.shape.lines n)).map fun g => k.el (blockEnv bs) (k.shape.at n (g / 32)) (g % 32)

/-- `NAME_kernel(y, a, b, …, n)` with the premises `LinesReq` of `rattle/line_kernels` (`LinesReq1`, `LinesReq3` for one input and for three), which gets the numbers of lines, and the function `NAME n from_a …` of the words. -/
def clause (name : String) (out : String := "y") (ins : List String := ["a", "b", "c", "d", "e"]) : ClauseText where
  link := kernelSym k.spec
  name := name ++ "_kernel"
  record := if k.nb = 1 then "LinesReq1" else if k.nb = 3 then "LinesReq3" else "LinesReq"
  given := k.outNum :: k.shape.bufs.map k.bufNum
  args := (out, true) :: (List.range k.nb).map (fun b => (ins.getD b "?", true)) ++ [("n", false)]
  about := k.nb + 2
  req := [("pos", .lt (.num 0) (.arg (k.nb + 1))), ("bound", .le (.arg (k.nb + 1)) (.num 65536)), (out ++ "_line", .dvd (.arg 0) 128)] ++
    k.shape.bufs.zipIdx.flatMap fun (bf, b) => k.bufNeeds ins b bf
  blocks := ⟨"into", 0, .mul (.num 32) k.outNum, some (.named name [k.nb + 1] ((List.range k.nb).map (· + 1)) k.made)⟩ ::
    k.shape.bufs.zipIdx.map fun (bf, b) => ⟨if k.nb = 1 then "from" else "from_" ++ ins.getD b "?", b + 1, .mul (.num 32) (k.bufNum bf), none⟩
  code := false

variable {k} {name out : String} {ins : List String} {v : List Word}

theorem clause_buf (h : (k.clause name out ins).Req v) (b : Nat) (bf : Buf) (hb : k.shape.bufs[b]? = some bf) :
    argN v (b + 1) % 128 = 0 ∧ (argN v (b + 1) + 128 * bf.lines k.shape (k.rounds v) ≤ argN v 0 ∨ argN v 0 + 128 * k.shape.lines (k.rounds v) ≤ argN v (b + 1)) := by
  have hz : (bf, b) ∈ k.shape.bufs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hb
  have H : ∀ f ∈ k.bufNeeds ins b bf, f.2.Holds v := fun f hf => h f (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hz, hf⟩))
  have h1 := H _ (.head _)
  have h2 := H _ (.tail _ (.head _))
  simp only [Need.Holds, Num.eval, bufNum_eval, outNum_eval] at h1 h2
  exact ⟨h1, h2⟩

theorem clause_says (h : (k.clause name out ins).Req v) : k.Says v := by
  have h0 := h _ (List.mem_append_left _ (.head _))
  have h1 := h _ (List.mem_append_left _ (.tail _ (.head _)))
  have h2 := h _ (List.mem_append_left _ (.tail _ (.tail _ (.head _))))
  simp only [Need.Holds, Num.eval] at h0 h1 h2
  exact ⟨⟨h0, h1⟩, h2, fun b bf hb => (clause_buf h b bf hb).imp id .inr⟩

/-- **Where the clause's premises hold, the kernel's do.** -/
theorem clause_pre (h : (k.clause name out ins).Req v) (m : Nat → Half) : k.g.pre v m := by
  obtain ⟨h1, h2, h3⟩ := clause_says h
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact h1
  rcases List.mem_cons.mp hc with rfl | hc
  · exact h2
  obtain ⟨b, hb, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨bf, hbf⟩ : ∃ bf, k.shape.bufs[b]? = some bf := ⟨_, List.getElem?_eq_getElem (List.mem_range.mp hb)⟩
  obtain ⟨g1, g2⟩ := clause_buf h b bf hbf
  unfold bufConds at hc
  rw [hbf] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact g1
  · have e1 : 128 * bf.lines k.shape (k.rounds v) = 128 * bf.ahead + (if bf.fixed then 0 else 128 * k.shape.unit) * k.rounds v := by
      unfold Buf.lines
      split
      · rw [Nat.zero_mul, Nat.add_zero]
      · rw [Nat.mul_add, Nat.mul_assoc, Nat.add_comm]
    have e2 : 128 * k.shape.lines (k.rounds v) = 128 * k.shape.rest + 128 * k.shape.outU * k.rounds v := by
      unfold Shape.lines; rw [Nat.mul_add, Nat.add_comm, Nat.mul_assoc]
    rw [e1, e2] at g2
    exact .inr g2

/-- The kernel's function of the blocks is that of the memory. -/
theorem made_eq (m : Nat → Half) (g : Nat) (hg : g < 32 * k.shape.lines (k.rounds v)) (bs : List (List Word))
    (hbs : ∀ b bf, k.shape.bufs[b]? = some bf → bs.getD b [] = ClauseText.words m (v.getD (b + 1) 0#32) (32 * bf.lines k.shape (k.rounds v))) :
    k.el (blockEnv bs) (k.shape.at (k.rounds v) (g / 32)) (g % 32) = k.el (callEnv v m) (k.shape.at (k.rounds v) (g / 32)) (g % 32) := by
  refine k.sees (k.rounds v) _ _ (fun b bf i w hb hi hw => ?_) _ _ (by omega) (Nat.mod_lt _ (by decide))
  unfold blockEnv callEnv
  rw [hbs b bf hb, words_getD _ _ _ _ (by omega)]
  rfl

/-- **The kernel does what the clause ensures**, where the clause's premises hold. -/
theorem clause_ok (m : Nat → Half) (h : (k.clause name out ins).Req v) :
    (k.clause name out ins).Ok v m (Mir.applyWrites m (k.g.sem v m).2) := by
  have hs := clause_says h
  have h0 : argN v 0 % 128 = 0 := hs.out
  have e : Mir.applyWrites m (k.g.sem v m).2 = _ := applyWrites_words m (argN v 0 / 2) (by omega)
    (fun g => k.el (callEnv v m) (k.shape.at (k.rounds v) (g / 32)) (g % 32)) (32 * k.shape.lines (k.rounds v))
  rw [e]
  have same : ∀ a, (a < argN v 0 / 2 ∨ argN v 0 / 2 + 2 * (32 * k.shape.lines (k.rounds v)) ≤ a) → (fun h => if argN v 0 / 2 ≤ h ∧ h < argN v 0 / 2 + 2 * (32 * k.shape.lines (k.rounds v)) then
      (if h % 2 = 0 then (k.el (callEnv v m) (k.shape.at (k.rounds v) ((h - argN v 0 / 2) / 2 / 32)) ((h - argN v 0 / 2) / 2 % 32)).extractLsb' 0 16
        else (k.el (callEnv v m) (k.shape.at (k.rounds v) ((h - argN v 0 / 2) / 2 / 32)) ((h - argN v 0 / 2) / 2 % 32)).extractLsb' 16 16) else m h) a = m a :=
    fun a ha => if_neg (by omega)
  constructor
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · show ClauseText.words _ (v.getD 0 0#32) (32 * k.outNum.eval v) = k.made _ _
      unfold ClauseText.words made
      rw [outNum_eval]
      refine List.map_congr_left fun g hg => ?_
      have hg := List.mem_range.mp hg
      refine (readWord_words m _ (by omega) (fun g => k.el (callEnv v m) (k.shape.at (k.rounds v) (g / 32)) (g % 32)) _ g hg).trans ?_
      refine (made_eq m g hg _ fun b bf hb => ?_).symm
      have hlt : b < k.nb := (List.getElem?_eq_some_iff.mp hb).1
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_range hlt]
      show (((k.clause name out ins).blocks.map (·.at v m)).getD (b + 1) []) = _
      unfold clause
      simp only [List.map_cons, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_zipIdx, hb, Option.map_some, Option.getD_some,
        Function.comp_apply, Nat.zero_add]
      show ClauseText.words m (v.getD (b + 1) 0#32) (32 * (k.bufNum bf).eval v) = _
      rw [bufNum_eval, List.getD_eq_getElem?_getD]
    · obtain ⟨⟨bf, i⟩, hz, rfl⟩ := List.mem_map.mp hb
      have hbf : k.shape.bufs[i]? = some bf := List.mem_zipIdx_iff_getElem?.mp hz
      obtain ⟨g1, g2⟩ := clause_buf h i bf hbf
      show ClauseText.words _ (v.getD (i + 1) 0#32) (32 * (k.bufNum bf).eval v) = ClauseText.words _ (v.getD (i + 1) 0#32) (32 * (k.bufNum bf).eval v)
      rw [bufNum_eval]
      unfold argN at g1 g2 same h0
      exact words_kept _ _ _ (by omega) _ fun a h1 h2 => same a (by omega)
  · intro a ha
    have := ha _ (.head _) rfl
    refine same a ?_
    have : a < argN v 0 / 2 ∨ argN v 0 / 2 + 2 * (32 * k.outNum.eval v) ≤ a := this
    rwa [outNum_eval] at this

end LineKernel

end Vspa.Backend
