/-
The clause of a line kernel with a second count (Backend/CountKernel.lean): that of `LineKernel.clause`, with the count as the last argument, a `requires` for the numbers that it may be, and the
kernel's function with the count behind `n`. Premises and result are carried over from the `LineKernel` for the count of the call.
-/
import VspaModel.Backend.CountKernel
import VspaModel.Backend.Formula

namespace Vspa.Backend
open Vspa.Machine.Lines (Shape Buf Env)
open Mir (argN applyWrites)

namespace CountKernel
variable (k : CountKernel)

/-- The kernel for the least count: its lines are those of each count. -/
def least : LineKernel := k.line k.lo (Nat.le_refl _) k.range.1

/-- The words of the output, by the two counts and the words of the inputs. -/
def made (v : List Word) (bs : List (List Word)) : List Word :=
  let n := (v.getD 0 0#32).toNat
  (List.range (32 * k.frame.lines n)).map fun g => k.el (v.getD 1 0#32).toNat (LineKernel.blockEnv bs) (k.frame.at n (g / 32)) (g % 32)

/-- `NAME_kernel(y, a, b, …, n, t)`. -/
def clause (name : String) (out : String := "y") (ins : List String := ["a", "b", "c", "d", "e"]) : ClauseText :=
  let c := k.least.clause name out ins
  { c with
    link := kernelSym k.spec
    args := c.args ++ [("t", false)]
    also := [.le (.num k.lo) (.arg (k.nb + 2)), .le (.arg (k.nb + 2)) (.num k.hi)]
    blocks := match c.blocks with
      | b :: rest => { b with left := some (.named name [k.nb + 1, k.nb + 2] ((List.range k.nb).map (· + 1)) k.made) } :: rest
      | [] => []
    tries := [[1, k.lo], [2, k.hi]] }

variable {k} {name out : String} {ins : List String} {v : List Word}

theorem clause_also (h : (k.clause name out ins).Also v) : k.lo ≤ k.taps v ∧ k.taps v ≤ k.hi :=
  ⟨h _ (.head _), h _ (.tail _ (.head _))⟩

/-- For each count, the clause has the premises of that count's `LineKernel`. -/
theorem clause_req (t : Nat) (h : k.lo ≤ t) (h' : t ≤ k.hi) : (k.clause name out ins).req = ((k.line t h h').clause name out ins).req := by
  show (k.least.clause name out ins).req = _
  obtain ⟨w, e⟩ := k.shapes t h h'
  obtain ⟨w0, e0⟩ := k.shapes k.lo (Nat.le_refl _) k.range.1
  unfold least LineKernel.clause LineKernel.bufNeeds LineKernel.outNum LineKernel.bufNum LineKernel.nb
  rw [e, e0]
  rfl

/-- And its blocks, but for the function of the words that are written. -/
theorem clause_blocks (t : Nat) (h : k.lo ≤ t) (h' : t ≤ k.hi) : ∃ count rest, (∀ b ∈ rest, b.left = none) ∧
    (k.clause name out ins).blocks = ⟨"into", 0, count, some (.named name [k.nb + 1, k.nb + 2] ((List.range k.nb).map (· + 1)) k.made)⟩ :: rest ∧
    ((k.line t h h').clause name out ins).blocks = ⟨"into", 0, count, some (.named name [k.nb + 1] ((List.range k.nb).map (· + 1)) (k.line t h h').made)⟩ :: rest := by
  obtain ⟨w, e⟩ := k.shapes t h h'
  obtain ⟨w0, e0⟩ := k.shapes k.lo (Nat.le_refl _) k.range.1
  refine ⟨.mul (.num 32) (k.line t h h').outNum, ((k.line t h h').clause name out ins).blocks.tail, ?_, ?_, by rw [← k.nb_eq h h']; rfl⟩
  · intro b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    rfl
  · unfold clause least LineKernel.clause LineKernel.outNum LineKernel.bufNum LineKernel.nb
    dsimp only
    rw [e, e0]
    rfl

theorem made_line (t : Nat) (h : k.lo ≤ t) (h' : t ≤ k.hi) (n x : Word) (hx : x.toNat = t) (bs : List (List Word)) : k.made [n, x] bs = (k.line t h h').made [n] bs := by
  obtain ⟨w, e⟩ := k.shapes t h h'
  unfold made LineKernel.made
  rw [e, k.means t h h', ← hx]
  rfl

/-- **Where the clause's premises hold, the kernel's do.** -/
theorem clause_pre (h : (k.clause name out ins).Req v) (h2 : (k.clause name out ins).Also v) (m : Nat → Half) : k.g.pre v m := by
  obtain ⟨a, b⟩ := clause_also h2
  refine (k.pre_eq a b v m).mpr ⟨LineKernel.clause_pre (name := name) (out := out) (ins := ins) ?_ m, a, b⟩
  unfold ClauseText.Req
  rw [← clause_req _ a b]
  exact h

/-- **The kernel does what the clause ensures**, where the clause's premises hold. -/
theorem clause_ok (m : Nat → Half) (h : (k.clause name out ins).Req v) (h2 : (k.clause name out ins).Also v) :
    (k.clause name out ins).Ok v m (applyWrites m (k.g.sem v m).2) := by
  obtain ⟨a, b⟩ := clause_also h2
  have H : ((k.line _ a b).clause name out ins).Ok v m (applyWrites m ((k.line _ a b).g.sem v m).2) := by
    refine LineKernel.clause_ok m ?_
    unfold ClauseText.Req
    rw [← clause_req _ a b]
    exact h
  rw [k.sem_eq a b v m rfl]
  obtain ⟨count, rest, hr, e1, e2⟩ := clause_blocks (name := name) (out := out) (ins := ins) _ a b
  obtain ⟨l, r⟩ := H
  rw [e2] at l r
  constructor
  · rw [e1]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · refine (l _ (.head _)).trans (made_line _ a b _ _ rfl _).symm
    · have := l c (.tail _ hc)
      rw [hr c hc] at this ⊢
      exact this
  · rw [e1]
    intro x hx
    refine r x fun c hc => ?_
    rcases List.mem_cons.mp hc with rfl | hc
    · have := hx _ (.head _) rfl
      exact fun _ => this
    · exact hx c (.tail _ hc)

end CountKernel
end Vspa.Backend
