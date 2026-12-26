/-
Runs over calls of known kernels, as a relation (`Steps`): stretches of `run` (the Lean machine,
which traps at a `jsrExt`) and hops over the call of a kernel whose effect on the scalar state is
known (`ks`, by the symbol `jsrExt` names). It is the relational form of `runK`
(`KernelRun.lean`): the statement proofs compose it (`Steps.trans`), and `Steps.toRunK`
(`KernelSteps.lean`) gives `runK` back for the final statements.

A hop does not look at the return stack, which has 16 entries: a call with all of them in use stops the chip. `Steps` is for the proofs
inside a program. The runs of the final statements ask for a free entry at every call: `runK`, `StepsM`, and packed
`StepsP` and `StepsMP`. The theorems that lead there (`toRunK`, `steps_machine`, `packed_steps`) have the premise for it. The compiled code has
no `jsr` to its own functions, so the premise is about the entries in use when C calls.
-/
import VspaModel.Backend.Scalar

namespace Vspa.Backend

/-- The state after the hop over a kernel call, from the state `t` at which `run` trapped on the
`jsrExt`: its two delay ops, then the kernel's effect, then control after them (as `runK`). -/
def hopState (eff : St → St) (t : St) : St :=
  { eff (runOps [.nop, .nop] { t with trap := false, jump := none }) with pc := t.pc + 2 }

/-- Outside `R` the memories are equal. -/
def SameOut (R : Nat → Prop) (m m' : Nat → Half) : Prop := ∀ x, ¬ R x → m' x = m x

namespace SameOut

variable {R R' : Nat → Prop} {a b c : Nat → Half}

theorem refl (m : Nat → Half) : SameOut R m m := fun _ _ => rfl

theorem trans (h : SameOut R a b) (h' : SameOut R b c) : SameOut R a c := fun x hx => (h' x hx).trans (h x hx)

theorem symm (h : SameOut R a b) : SameOut R b a := fun x hx => (h x hx).symm

theorem mono (h : SameOut R a b) (hR : ∀ x, R x → R' x) : SameOut R' a b := fun x hx => h x fun q => hx (hR x q)

theorem of_eq (h : b = a) : SameOut R a b := fun _ _ => by rw [h]

/-- With no address outside, there is nothing to say. -/
theorem all : SameOut (fun _ => True) a b := fun _ hx => (hx trivial).elim

end SameOut

/-- `n` lines of 32 words from the half-word address `Y` on. -/
def linesH (Y : Word) (n x : Nat) : Prop := Y.toNat ≤ x ∧ x < Y.toNat + 64 * n

/-- The symbols of the kernels that are proved here. -/
def knownNames : List String := ["pf_sum_lo2_sx", "pf_copy_sx", "pf_copybits_sx", "pf_bitrev_sx", "pf_add_sx", "pf_mul_sx"]

/-- Names that no kernel of a project may have: those above, and the two of the platform (`panicSym`, `completeSym`). -/
def takenNames : List String := knownNames ++ ["rattle_panic", "rattle_complete"]

/-- The outputs of a project's own kernels (`FullKernel`, docs/OWN_KERNELS.md), by symbol and state at the entry. An argument of all that follows; our own programs have
none (`Own.none`). -/
class Outs where
  names : List String
  out : String → St → Nat → Prop
  free : names.all (fun n => !takenNames.contains n) = true
  regs : ∀ {name : String} {u v : St}, u.a = v.a → u.g = v.g → u.mem = v.mem → ∀ x, out name u x → out name v x

variable [O : Outs]

/-- **The output of a kernel**, by its symbol and the state at its entry: the half-words that its machine code may store to, whatever the values are
(`Proofs/KernelStores.lean`). For any other routine nothing is said. -/
def outAt (name : String) (u : St) (x : Nat) : Prop :=
  if name = "pf_copy_sx" ∨ name = "pf_copybits_sx" ∨ name = "pf_add_sx" ∨ name = "pf_mul_sx" then linesH (u.a 0) (u.g 0).toNat x
  else if name = "pf_bitrev_sx" then linesH (u.a 0) 32 x
  else if name ∈ O.names then O.out name u x
  else False

theorem outAt_regs {name : String} {u v : St} (ha : u.a = v.a) (hg : u.g = v.g) (hm : u.mem = v.mem) (x : Nat) (h : outAt name u x) : outAt name v x := by
  unfold outAt at h ⊢
  rw [ha, hg] at h
  split at h
  · rw [if_pos (by assumption)]; exact h
  rw [if_neg (by assumption)]
  split at h
  · rw [if_pos (by assumption)]; exact h
  rw [if_neg (by assumption)]
  split at h
  · rw [if_pos (by assumption)]; exact O.regs ha hg hm x h
  · exact h.elim

theorem Outs.not_taken {n : String} (h : n ∈ O.names) : n ∉ takenNames := fun q => by
  have := List.all_eq_true.mp O.free n h
  rw [List.contains_iff_mem.mpr q] at this; cases this

/-- The output of a kernel of the project. -/
theorem outAt_own {n : String} (h : n ∈ O.names) (u : St) (x : Nat) : outAt n u x ↔ O.out n u x := by
  have h' := Outs.not_taken h
  simp only [takenNames, knownNames, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at h'
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := h'
  unfold outAt
  rw [if_neg (by rintro (h | h | h | h) <;> contradiction), if_neg h4, if_pos h]

/-- A name that is no kernel's, but maybe a project's. -/
def noKer (name : String) : Bool := !["pf_copy_sx", "pf_copybits_sx", "pf_add_sx", "pf_mul_sx", "pf_bitrev_sx"].contains name

theorem outAt_no {name : String} (h : noKer name = true) (hO : name ∉ O.names) (u : St) (x : Nat) : ¬ outAt name u x := by
  simp only [noKer, List.contains_cons, List.contains_nil, Bool.or_false, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold outAt
  rw [if_neg (by rintro (h | h | h | h) <;> contradiction), if_neg h5, if_neg hO]
  exact id

/-- The platform's routines and `pf_sum_lo2_sx` have no output. -/
theorem outAt_taken {name : String} (h : noKer name = true) (ht : takenNames.contains name = true) (u : St) (x : Nat) : ¬ outAt name u x :=
  outAt_no h (fun q => Outs.not_taken q (List.contains_iff_mem.mp ht)) u x

/-- **A call seen from outside**: memory outside `O` is the same behind it, and its output `o` lies in `O`. The second does not follow from the first: a
routine could store the value that is there. It is what the states inside a kernel need. -/
structure HopOk (O o : Nat → Prop) (m m' : Nat → Half) : Prop where
  same : SameOut O m m'
  out : ∀ x, o x → O x

omit O in
theorem HopOk.mono {O O' o : Nat → Prop} {m m' : Nat → Half} (h : HopOk O o m m') (hO : ∀ x, O x → O' x) : HopOk O' o m m' :=
  ⟨h.same.mono hO, fun x q => hO x (h.out x q)⟩

/-- `s` runs to `t`: stretches of `run`, and hops over calls of kernels in `ks`. On the way, at every op, memory outside `R` stays as it
is, and over a call of `name` memory outside `R` and `H name`, where the output of a kernel lies too. So what is in `H` alone is written by a called routine or not at all. -/
inductive StepsIn (R : Nat → Prop) (H : String → Nat → Prop) (prog : Array Op) (ks : List (String × (St → St))) : St → St → Prop
  | refl (s : St) : StepsIn R H prog ks s s
  | run {s u t : St} (j : Nat) (h : ∀ f, run prog (j + f) s = run prog f u)
      (hm : ∀ i, i ≤ j → SameOut R s.mem (Backend.run prog i s).mem)
      (rest : StepsIn R H prog ks u t) : StepsIn R H prog ks s t
  | hop {s t : St} {name : String} {eff : St → St} (htr : s.trap = true)
      (hop : prog[s.pc - 1]? = some (.jsrExt name)) (hk : ks.lookup name = some eff)
      (hm : HopOk (fun x => R x ∨ H name x) (outAt name (runOps [.nop, .nop] { s with trap := false, jump := none })) s.mem (hopState eff s).mem)
      (rest : StepsIn R H prog ks (hopState eff s) t) : StepsIn R H prog ks s t

/-- A run that may write anywhere. -/
abbrev Steps := StepsIn (fun _ => True) fun _ _ => False

namespace StepsIn

variable {R R' : Nat → Prop} {H H' : String → Nat → Prop} {prog : Array Op} {ks : List (String × (St → St))}

theorem trans {s u t : St} (h1 : StepsIn R H prog ks s u) (h2 : StepsIn R H prog ks u t) :
    StepsIn R H prog ks s t := by
  induction h1 with
  | refl => exact h2
  | run j h hm _ ih => exact .run j h hm (ih h2)
  | hop htr hop hk hm _ ih => exact .hop htr hop hk hm (ih h2)

theorem mono' (hR : ∀ x, R x → R' x) (hH : ∀ n x, H n x → R' x ∨ H' n x) {s t : St} (h : StepsIn R H prog ks s t) : StepsIn R' H' prog ks s t := by
  induction h with
  | refl s => exact .refl s
  | run j h hm _ ih => exact .run j h (fun i hi => (hm i hi).mono hR) ih
  | hop htr hop hk hm _ ih => exact .hop htr hop hk (hm.mono fun x h => h.elim (fun h => .inl (hR x h)) (hH _ x)) ih

theorem mono (hR : ∀ x, R x → R' x) {s t : St} (h : StepsIn R H prog ks s t) : StepsIn R' H prog ks s t := h.mono' hR fun _ _ => .inr

theorem ofRun {s t : St} (j : Nat) (h : ∀ f, Backend.run prog (j + f) s = Backend.run prog f t)
    (hm : ∀ i, i ≤ j → SameOut R s.mem (Backend.run prog i s).mem) : StepsIn R H prog ks s t :=
  .run j h hm (.refl t)

/-- Without `R`. -/
theorem any {s t : St} (h : StepsIn R H prog ks s t) : Steps prog ks s t := h.mono' (fun _ _ => trivial) fun _ _ _ => .inl trivial

/-- Memory at the end is memory at the start outside `R` and `H`. -/
theorem same {s t : St} (h : StepsIn R H prog ks s t) : SameOut (fun x => R x ∨ ∃ n, H n x) s.mem t.mem := by
  induction h with
  | refl s => exact .refl _
  | run j h hm _ ih => exact (((hm j (Nat.le_refl _)).mono fun _ => .inl).trans (.of_eq (by rw [show Backend.run prog j _ = _ from h 0]; rfl))).trans ih
  | hop _ _ _ hm _ ih => exact (hm.same.mono fun _ h => h.imp id fun h => ⟨_, h⟩).trans ih

end StepsIn

namespace Steps

variable {prog : Array Op} {ks : List (String × (St → St))}

theorem refl (s : St) : Steps prog ks s s := StepsIn.refl s

theorem run {s u t : St} (j : Nat) (h : ∀ f, Backend.run prog (j + f) s = Backend.run prog f u) (rest : Steps prog ks u t) :
    Steps prog ks s t := StepsIn.run j h (fun _ _ => .all) rest

theorem hop {s t : St} {name : String} {eff : St → St} (htr : s.trap = true)
    (hop : prog[s.pc - 1]? = some (.jsrExt name)) (hk : ks.lookup name = some eff)
    (rest : Steps prog ks (hopState eff s) t) : Steps prog ks s t := StepsIn.hop htr hop hk ⟨fun _ hx => (hx (.inl trivial)).elim, fun _ _ => .inl trivial⟩ rest

theorem trans {s u t : St} (h1 : Steps prog ks s u) (h2 : Steps prog ks u t) :
    Steps prog ks s t := StepsIn.trans h1 h2

/-- A stretch of `run`. -/
theorem ofRun {s t : St} (j : Nat) (h : ∀ f, Backend.run prog (j + f) s = Backend.run prog f t) :
    Steps prog ks s t :=
  run j h (refl t)

/-- A stretch of `run` before. -/
theorem pre {s u t : St} (j : Nat) (h : ∀ f, Backend.run prog (j + f) s = Backend.run prog f u)
    (h2 : Steps prog ks u t) : Steps prog ks s t :=
  run j h h2

end Steps

end Vspa.Backend
