/-
Layer 2 and 3 of docs/TRANSLATION.md on the machine: the driver's code of a statement list
(`Stmt.codeL`) against `Mir.exec`, for statements over locals with calls of program functions
and with checks (`abort`), proved by induction on `exec`'s fuel. A call is the callee's whole
function (`callGen_soft_ok`), whose body is the same claim at the fuel the call has left, so
the induction covers any call depth, recursion included.

The `Ctl` route of `TranslationProofs.lean` (layers 1 and 2 for call-free code) does not reach
here: a body with calls or checks has no `Ctl`. This file goes from statements to the machine
directly; its cases follow `ctl_ok`.
-/
import VspaModel.Backend.TranslationProofs
import VspaModel.Backend.TranslationCalls
import VspaModel.Backend.TranslationExecG
import VspaModel.Backend.TranslationParams
import VspaModel.Backend.TranslationForeign
import VspaModel.Backend.InData

variable [Vspa.Backend.Outs]

namespace Vspa.Backend.Mir

open Vspa.Backend

/-! ## The fragment with calls and checks -/

/-- Rvalues that read locals, and memory as a 32-bit load. -/
def Rvalue.okR (n : Nat) : Rvalue → Bool
  | .use o => o.ok n
  | .unary _ o => o.ok n
  | .binary _ a b | .elem a b => a.ok n && b.ok n
  | .load .bits32 p => p.ok n
  | .load _ _ | .elemH .. => false
  | .addrOf _ => false

mutual
/-- `Stmt.ok` plus calls of program functions (operand arguments, at least as many as the
callee's parameters, and more than six only when exactly as many: `ar` gives the arity of the
functions that may be called), and `abort`. -/
def Stmt.okC (ar : String → Option Nat) (n k : Nat) : Stmt → Bool
  | .assign l rv => decide (l < n) && rv.okR n
  | .cond o a b => o.ok n && Stmt.okCL ar n k a && Stmt.okCL ar n k b
  | .block b => Stmt.okCL ar n (k + 1) b
  | .loop b => Stmt.okCL ar n (k + 1) b
  | .exit d => decide (d < k)
  | .ret o => o.ok n
  | .store w p v => (match w with | .bits32 => true | _ => false) && p.ok n && v.ok n
  | .call l (.fn name) args => decide (l < n) &&
      (match ar name with
        | some p => decide (p ≤ args.length) && decide (args.length ≤ 6 ∨ args.length = p)
        | none => false) && args.all (·.ok n)
  | .call l (.foreign g) args => decide (l < n) && args.all (·.ok n) &&
      decide (args.length = g.kinds.length) &&
      decide ((cInts (g.kinds.zip (args.map Operand.expr))).length ≤ 6) &&
      decide ((cPtrs (g.kinds.zip (args.map Operand.expr))).length ≤ 10)
  | .abort => true
def Stmt.okCL (ar : String → Option Nat) (n k : Nat) : List Stmt → Bool
  | [] => true
  | s :: r => Stmt.okC ar n k s && Stmt.okCL ar n k r
end

omit [Vspa.Backend.Outs] in
mutual
theorem noAddr_okC {ar : String → Option Nat} {n : Nat} : ∀ {k : Nat} (s : Stmt), Stmt.okC ar n k s = true → s.takesAddr = false
  | _, .assign _ rv, h => by cases rv <;> first | rfl | simp [Stmt.okC, Rvalue.okR] at h
  | _, .cond _ a b, h => by
    simp only [Stmt.okC, Bool.and_eq_true] at h
    simp only [Stmt.takesAddr, noAddr_of_okC h.1.2, noAddr_of_okC h.2, Bool.or_self]
  | _, .block _, h => by simp only [Stmt.okC] at h; simp only [Stmt.takesAddr, noAddr_of_okC h]
  | _, .loop _, h => by simp only [Stmt.okC] at h; simp only [Stmt.takesAddr, noAddr_of_okC h]
  | _, .store .., _ | _, .call .., _ | _, .exit _, _ | _, .ret _, _ | _, .abort, _ => rfl
/-- The fragment of `Fn.code` takes no local's address. -/
theorem noAddr_of_okC {ar : String → Option Nat} {n : Nat} : ∀ {k : Nat} {ss : List Stmt}, Stmt.okCL ar n k ss = true → Stmt.takesAddrL ss = false
  | _, [], _ => rfl
  | _, s :: r, h => by
    simp only [Stmt.okCL, Bool.and_eq_true] at h
    simp only [Stmt.takesAddrL, noAddr_okC s h.1, noAddr_of_okC h.2, Bool.or_self]
end

/-! ## Memory below the frame -/

/-- `mm'` differs from `mm` below the frame's top `sp` only in the words of slots `0 … n`. Above
`sp` are the frames of callees, which may change. -/
def Low (sp : Word) (n : Nat) (mm mm' : Nat → Half) : Prop :=
  ∀ h, h < sp.toNat → (∀ i, i ≤ n → h - h % 2 ≠ slotH sp i - slotH sp i % 2) → mm' h = mm h

omit [Vspa.Backend.Outs] in
theorem Low.refl (sp : Word) (n : Nat) (mm : Nat → Half) : Low sp n mm mm := fun _ _ _ => rfl

omit [Vspa.Backend.Outs] in
theorem Low.trans {sp : Word} {n : Nat} {a b c : Nat → Half} (h1 : Low sp n a b)
    (h2 : Low sp n b c) : Low sp n a c := fun h hl hh => (h2 h hl hh).trans (h1 h hl hh)

omit [Vspa.Backend.Outs] in
theorem Only.low {sp : Word} {n : Nat} {a b : Nat → Half} (h : Only sp n a b) : Low sp n a b :=
  fun h' _ hh => h h' hh

/-- `mm'` differs from `mm` below `sp` only in the slots `0 … n` and in the guarded region `Gd`,
where memory follows `Mir.exec`'s (its stores and kernel writes, `execG`). -/
def LowG (Gd : Nat → Bool) (sp : Word) (n : Nat) (mm mm' : Nat → Half) : Prop :=
  ∀ h, h < sp.toNat → Gd h = false → (∀ i, i ≤ n → h - h % 2 ≠ slotH sp i - slotH sp i % 2) →
    mm' h = mm h

omit [Vspa.Backend.Outs] in
theorem LowG.trans {Gd : Nat → Bool} {sp : Word} {n : Nat} {a b c : Nat → Half}
    (h1 : LowG Gd sp n a b) (h2 : LowG Gd sp n b c) : LowG Gd sp n a c :=
  fun h hl hg hh => (h2 h hl hg hh).trans (h1 h hl hg hh)

omit [Vspa.Backend.Outs] in
theorem Low.toG {Gd : Nat → Bool} {sp : Word} {n : Nat} {a b : Nat → Half} (h : Low sp n a b) :
    LowG Gd sp n a b := fun h' hl _ hh => h h' hl hh

/-! ## Needs and lengths -/

omit [Vspa.Backend.Outs] in
theorem Operand.expr_need (o : Operand) : o.expr.need ≤ 2 := by
  cases o <;> simp [Operand.expr, Expr.need]

omit [Vspa.Backend.Outs] in
theorem Rvalue.expr_need {n : Nat} (rv : Rvalue) (h : rv.ok n = true) : rv.expr.need ≤ 3 := by
  cases rv with
  | use o => exact Nat.le_trans (Operand.expr_need o) (by omega)
  | unary op o => exact Nat.le_trans (Operand.expr_need o) (by omega)
  | binary op a b =>
    have := Operand.expr_need a; have := Operand.expr_need b
    simp only [Rvalue.expr, Expr.need]; omega
  | load w p => simp [Rvalue.ok] at h
  | elem b i => simp [Rvalue.ok] at h
  | elemH x b i => simp [Rvalue.ok] at h
  | addrOf l => simp [Rvalue.ok] at h

omit [Vspa.Backend.Outs] in
theorem setLocal_need (l : Nat) (x : Expr) (h : x.need ≤ 4) : (setLocal l x).need ≤ 5 := by
  simp only [setLocal, Cmd.need, Expr.need]; omega

omit [Vspa.Backend.Outs] in
mutual
theorem Stmt.code_len (c c' : Ctx) (hl : c.link = c'.link) (hr : c.retSlot = c'.retSlot)
    (s : Stmt) : ∀ (at_ at' : Nat) (ex ex' : List Nat),
    (Stmt.code c at_ ex s).length = (Stmt.code c' at' ex' s).length := by
  intro at_ at' ex ex'
  match s with
  | .assign .. => rfl
  | .store .. => rfl
  | .call l (.fn name) args =>
    simp only [Stmt.code, callCode, hl, List.length_append]
    cases c'.link <;> simp [callOps]
  | .call l (.foreign g) args => rfl
  | .cond o a b =>
    simp only [Stmt.code, List.length_append, testCode_length]
    rw [Stmt.codeL_len c c' hl hr a _ (at' + (into o.expr 0).length + 6) ex ex',
      Stmt.codeL_len c c' hl hr b _ (at' + (into o.expr 0).length + 6 +
        (Stmt.codeL c' (at' + (into o.expr 0).length + 6) ex' a).length + 3) ex ex']
    simp
  | .block b =>
    simp only [Stmt.code]
    exact Stmt.codeL_len c c' hl hr b _ _ _ _
  | .loop b =>
    simp only [Stmt.code, List.length_append]
    rw [Stmt.codeL_len c c' hl hr b at_ at' _ _]
    rfl
  | .exit d => rfl
  | .ret o => simp only [Stmt.code, hr, List.length_append]; rfl
  | .abort => rfl
theorem Stmt.codeL_len (c c' : Ctx) (hl : c.link = c'.link) (hr : c.retSlot = c'.retSlot)
    (ss : List Stmt) : ∀ (at_ at' : Nat) (ex ex' : List Nat),
    (Stmt.codeL c at_ ex ss).length = (Stmt.codeL c' at' ex' ss).length := by
  intro at_ at' ex ex'
  match ss with
  | [] => rfl
  | s :: r =>
    simp only [Stmt.codeL, List.length_append]
    rw [Stmt.code_len c c' hl hr s at_ at' ex ex',
      Stmt.codeL_len c c' hl hr r _ (at' + (Stmt.code c' at' ex' s).length) ex ex']
end

omit [Vspa.Backend.Outs] in
theorem codeL_cons (c : Ctx) (at_ : Nat) (exits : List Nat) (s : Stmt) (r : List Stmt) :
    Stmt.codeL c at_ exits (s :: r) =
      Stmt.code c at_ exits s ++ Stmt.codeL c (at_ + (Stmt.code c at_ exits s).length) exits r :=
  rfl

/-! ## Loads

`Mir.exec` keeps locals apart from memory; the machine keeps its frames in memory. The two
memories agree on the halves of a guard `Gd` below the frames (the program's own buffers) and
differ above. `execG Gd` (`TranslationExecG.lean`) is `Mir.exec` where a load must read halves in
`Gd`. -/

omit [Vspa.Backend.Outs] in
theorem Rvalue.expr_needR {n : Nat} (rv : Rvalue) (h : rv.okR n = true) : rv.expr.need ≤ 3 := by
  cases rv with
  | use o => exact Nat.le_trans (Operand.expr_need o) (by omega)
  | unary op o => exact Nat.le_trans (Operand.expr_need o) (by omega)
  | binary op a b =>
    have := Operand.expr_need a; have := Operand.expr_need b
    simp only [Rvalue.expr, Expr.need]; omega
  | load w p =>
    cases w with
    | bits32 => have := Operand.expr_need p; simp only [Rvalue.expr, Expr.need]; omega
    | _ => simp [Rvalue.okR] at h
  | elem b i =>
    have := Operand.expr_need b; have := Operand.expr_need i
    simp only [Rvalue.expr, Expr.need]; omega
  | elemH x b i => simp [Rvalue.okR] at h
  | addrOf l => simp [Rvalue.okR] at h

omit [Vspa.Backend.Outs] in
/-- An rvalue with a load, on the machine: the load reads halves in `Gd`, where the machine's
memory is `Mir.exec`'s. -/
theorem Rvalue.expr_evalG {sp : Word} {n : Nat} {Gd : Nat → Bool} {e : Nat → Word}
    {mm m : Nat → Half} {top : Nat} (hf : Fits sp n) (hh : Holds sp n e mm)
    (hA : ∀ h, Gd h = true → mm h = m h)
    (rv : Rvalue) (hr : rv.okR n = true) {v : Word} (hv : rv.evalG Gd e m top = some v) :
    rv.expr.eval sp mm = some v := by
  cases rv with
  | load w p =>
    cases w with
    | bits32 =>
      simp only [Rvalue.okR] at hr
      simp only [Rvalue.evalG] at hv
      split at hv
      · rename_i hw
        simp only [wordOk, Bool.and_eq_true] at hw
        simp only [Rvalue.eval, Option.some.injEq] at hv; subst hv
        simp only [Rvalue.expr, Expr.eval, Operand.expr_eval hf hh p hr, Option.map_some,
          loadValue, Option.some.injEq]
        simp only [readWord]
        rw [hA _ hw.1, hA _ hw.2]
      · simp at hv
    | _ => simp [Rvalue.okR] at hr
  | elem b i =>
    simp only [Rvalue.okR, Bool.and_eq_true] at hr
    simp only [Rvalue.evalG] at hv
    split at hv
    · rename_i hw
      simp only [wordOk, Bool.and_eq_true] at hw
      simp only [Rvalue.eval, Option.some.injEq] at hv; subst hv
      have he : (Rvalue.elem b i).expr.eval sp mm = some (loadValue mm .bits32 (elemAddr (b.val e) (i.val e))) := by
        simp only [Rvalue.expr, Expr.eval, Operand.expr_eval hf hh b hr.1, Operand.expr_eval hf hh i hr.2]; rfl
      rw [he]
      simp only [loadValue, Option.some.injEq]
      simp only [readWord]
      rw [hA _ hw.1, hA _ hw.2]
    · simp at hv
  | elemH x b i => simp [Rvalue.okR] at hr
  | addrOf l => simp [Rvalue.okR] at hr
  | use o =>
    rw [Rvalue.expr_eval hf hh m top _ (by simpa [Rvalue.okR, Rvalue.ok] using hr)]; exact hv
  | unary op o =>
    rw [Rvalue.expr_eval hf hh m top _ (by simpa [Rvalue.okR, Rvalue.ok] using hr)]; exact hv
  | binary op a b =>
    rw [Rvalue.expr_eval hf hh m top _ (by simpa [Rvalue.okR, Rvalue.ok] using hr)]; exact hv

omit [Vspa.Backend.Outs] in
/-- On `Gd`, under the frame, memory stays `Mir.exec`'s. -/
theorem agree_low {Gd : Nat → Bool} {n : Nat} {sp : Word} {m a b : Nat → Half}
    (hA : ∀ h, Gd h = true → a h = m h)
    (hlo : ∀ h, Gd h = true → h + 2 * (n + 2) + 2 ≤ sp.toNat) (hL : Low sp n a b) :
    ∀ h, Gd h = true → b h = m h :=
  fun h hh => (hL h (by have := hlo h hh; omega)
    (fun i hi => by have := hlo h hh; simp only [slotH]; omega)).trans (hA h hh)

omit [Vspa.Backend.Outs] in
/-- Agreement on `Gd` survives a change of the slots only, when `Gd` lies below the frame or at
or above the limit. -/
theorem agree_only {Gd : Nat → Bool} {n : Nat} {sp lim : Word} {m a b : Nat → Half}
    (hf : Fits sp n) (hsl : sp.toNat ≤ lim.toNat) (hA : ∀ h, Gd h = true → a h = m h)
    (hlo : ∀ h, Gd h = true → h + 2 * (n + 2) + 2 ≤ sp.toNat ∨ lim.toNat ≤ h) (hO : Only sp n a b) :
    ∀ h, Gd h = true → b h = m h :=
  fun h hh => (hO h (fun i hi => by have := hlo h hh; have := hf.le; simp only [slotH]; omega)).trans
    (hA h hh)

/-! ## The claim -/

/-- Room on the stack: `n` half-words above `sp` stay at or below the stack limit `lim`, a DMEM
address (below `2³¹`). Every function's entry check (`stackCheck`) passes under it. -/
def Room (lim sp : Word) (n : Nat) : Prop := sp.toNat + n ≤ lim.toNat ∧ lim.toNat < 2 ^ 19

omit [Vspa.Backend.Outs] in
/-- Room for a frame of `size`: the entry check passes. -/
theorem fit_of_room {lim sp : Word} {size n : Nat} (h : Room lim sp n) (hs : size ≤ n) :
    (lim - BitVec.ofNat 32 size).ult sp = false := by
  obtain ⟨h1, h2⟩ := h
  have : ¬ ((lim - BitVec.ofNat 32 size).toNat < sp.toNat) := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have : size < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt this]; omega
  simpa [BitVec.ult] using this

omit [Vspa.Backend.Outs] in
/-- A passed entry check gives the room for the frame. -/
theorem room_of_fit {lim sp : Word} {size : Nat} (h : (lim - BitVec.ofNat 32 size).ult sp = false)
    (hs : size ≤ lim.toNat) (hl : lim.toNat < 2 ^ 19) : Room lim sp size := by
  refine ⟨?_, hl⟩
  have h' : ¬ ((lim - BitVec.ofNat 32 size).toNat < sp.toNat) := by simpa [BitVec.ult] using h
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at h'
  have : size < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt this] at h'
  omega

omit [Vspa.Backend.Outs] in
theorem le_calleeNeed (chk : String → Bool) (need : String → Nat) (c : Option String) (a : Nat) :
    a ≤ calleeNeed chk need c a := by
  cases c with
  | none => simp [calleeNeed]
  | some n => simp only [calleeNeed]; split <;> omega

mutual
/-- The C routines a statement calls. -/
def Stmt.foreignsOf : Stmt → List Mir.Foreign
  | .call _ (.foreign g) _ => [g]
  | .cond _ a b => Stmt.foreignsOfL a ++ Stmt.foreignsOfL b
  | .block b => Stmt.foreignsOfL b
  | .loop b => Stmt.foreignsOfL b
  | _ => []
def Stmt.foreignsOfL : List Stmt → List Mir.Foreign
  | [] => []
  | s :: r => s.foreignsOf ++ Stmt.foreignsOfL r
end

/-- The arguments of kind `k` among `vals`, in order (`cPtrs`, `cInts` on values). -/
def kindVals (k : CArg) (kinds : List CArg) (vals : List Word) : List Word :=
  ((kinds.zip vals).filter (·.1 == k)).map (·.2)

/-- The output of the kernel `g` (`outAt`) is where its meaning writes. -/
def OutIn (g : Mir.Foreign) : Prop := ∀ vals : List Word, vals.length = g.kinds.length → ∀ m, g.pre vals m →
  ∀ u : St, u.mem = m → ArgRegs (kindVals .ptr g.kinds vals) (kindVals .int g.kinds vals) u → ∀ x, outAt g.sym u x → ∃ w ∈ (g.sem vals m).2, w.1 = x

/-- What is asked of the meaning itself. -/
structure SemOk (g : Mir.Foreign) : Prop where
  reads : g.SemReads
  out : OutIn g

/-- What a call reads and writes lies in the data memory. A call from a program meets that: `execG` lets it through only if it reads and writes in the guard, and the guard is a part
of the data memory (`InData`). So a kernel's pointers lie there, and stepping them past the end of a buffer stays far below 2 ^ `Target.addrBits` (`Ker.InData`). -/
structure Foreign.InMem (g : Mir.Foreign) (vals : List Word) (m : Nat → Half) : Prop where
  reads : ∀ h, g.reads vals h → h < Target.dataHalves
  writes : ∀ w ∈ (g.sem vals m).2, w.1 < Target.dataHalves

/-- **A C routine whose effect is known** (the seam ForeignOK, docs/TRANSLATION.md): its
precondition and meaning read only `reads` (`SemReads`), it writes where the machine code stores (`OutIn`), and for arguments and a memory that meet the precondition, with all that it touches in the data memory (`InMem`), the effect
`ks` names for its symbol meets `EffOk`: from the registers the call sets, the state after the
hop is `CallEff` of the meaning. -/
def FOk (ks : List (String × (St → St))) (g : Mir.Foreign) : Prop :=
  SemOk g ∧ ∀ vals : List Word, vals.length = g.kinds.length → ∀ s : St, g.pre vals s.mem → g.InMem vals s.mem →
    ∃ eff, ks.lookup g.sym = some eff ∧
      EffOk g eff vals (kindVals .ptr g.kinds vals) (kindVals .int g.kinds vals) s

/-- `EffOk`, but the routine may also write in `H`: its contract then holds with the memory `μ` that differs there. -/
def EffOkH (H : Nat → Prop) (g : Mir.Foreign) (eff : St → St) (vals qs vs : List Word) (s : St) : Prop :=
  ∀ u, CallPre { s with pc := u.pc } u → ArgRegs qs vs u →
    ∃ μ, (∀ h, ¬ H h → (eff (kentry u)).mem h = μ h) ∧ CallEff g vals { s with pc := u.pc } { eff (kentry u) with mem := μ } ∧
      (eff (kentry u)).jump = none ∧ (eff (kentry u)).trap = false

/-- `FOk`, but the routine may also write in `H`, which its meaning `g` does not say. -/
def FOkH (H : String → Nat → Prop) (ks : List (String × (St → St))) (g : Mir.Foreign) : Prop :=
  SemOk g ∧ ∀ vals : List Word, vals.length = g.kinds.length → ∀ s : St, g.pre vals s.mem → g.InMem vals s.mem →
    ∃ eff, ks.lookup g.sym = some eff ∧
      EffOkH (H g.sym) g eff vals (kindVals .ptr g.kinds vals) (kindVals .int g.kinds vals) s

/-- Nothing is hidden. -/
abbrev noHid : String → Nat → Prop := fun _ _ => False

/-- Every C routine the functions of `P` call is `FOkH`. -/
def ForeignsOkH (H : String → Nat → Prop) (ks : List (String × (St → St))) (P : Program) : Prop :=
  ∀ f ∈ P, ∀ g ∈ Stmt.foreignsOfL f.body, FOkH H ks g

theorem FOk.toH {ks : List (String × (St → St))} {g : Mir.Foreign} (h : FOk ks g) (H : String → Nat → Prop) : FOkH H ks g :=
  ⟨h.1, fun vals a s b i => let ⟨eff, k, q⟩ := h.2 vals a s b i
    ⟨eff, k, fun u c d => ⟨_, fun _ _ => rfl, (q u c d).1, (q u c d).2⟩⟩⟩

theorem FOkH.plain {ks : List (String × (St → St))} {g : Mir.Foreign} (h : FOkH noHid ks g) : FOk ks g :=
  ⟨h.1, fun vals a s b i => let ⟨eff, k, q⟩ := h.2 vals a s b i
    ⟨eff, k, fun u c d => by
      obtain ⟨μ, e, x, y⟩ := q u c d
      obtain rfl : (eff (kentry u)).mem = μ := funext fun h => e h id
      exact ⟨x, y⟩⟩⟩

/-- Every C routine the functions of `P` call is `FOk`. -/
def ForeignsOk (ks : List (String × (St → St))) (P : Program) : Prop :=
  ∀ f ∈ P, ∀ g ∈ Stmt.foreignsOfL f.body, FOk ks g

omit [Vspa.Backend.Outs] in
theorem evalAll_kinds {sp : Word} {n : Nat} {e : Nat → Word} {mm : Nat → Half} (hf : Fits sp n)
    (hH : Holds sp n e mm) (k : CArg) : ∀ (kinds : List CArg) (args : List Operand),
    (∀ o ∈ args, o.ok n = true) →
    EvalAll sp mm (((kinds.zip (args.map Operand.expr)).filter (·.1 == k)).map (·.2))
      (kindVals k kinds (args.map (·.val e)))
  | [], _, _ => by simp [kindVals]; exact .nil
  | _ :: _, [], _ => by simp [kindVals]; exact .nil
  | k0 :: ks, o :: os, ho => by
    have ih := evalAll_kinds hf hH k ks os (fun o' h' => ho o' (List.mem_cons_of_mem _ h'))
    simp only [List.map_cons, List.zip_cons_cons, List.filter_cons, kindVals] at ih ⊢
    split
    · exact .cons (Operand.expr_eval hf hH o (ho o List.mem_cons_self)) ih
    · exact ih

omit [Vspa.Backend.Outs] in
theorem kinds_need (kinds : List CArg) (args : List Operand) (k : CArg) :
    ∀ x ∈ ((kinds.zip (args.map Operand.expr)).filter (·.1 == k)).map (·.2), x.need ≤ 2 := by
  intro x hx
  obtain ⟨⟨k', x'⟩, hm, rfl⟩ := List.mem_map.mp hx
  have hz := List.of_mem_zip (List.mem_filter.mp hm).1
  obtain ⟨o, _, ho⟩ := List.mem_map.mp hz.2
  rw [← ho]; exact Operand.expr_need o

omit [Vspa.Backend.Outs] in
theorem applyWrites_other (m : Nat → Half) (ws : List (Nat × Half)) (h : Nat)
    (hw : ∀ w ∈ ws, w.1 ≠ h) : Mir.applyWrites m ws h = m h := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    show Mir.applyWrites (updMem m w.1 w.2) ws h = m h
    rw [ih _ (fun w' h' => hw w' (List.mem_cons_of_mem _ h'))]
    simp only [updMem]
    rw [if_neg (Ne.symm (hw w List.mem_cons_self))]

omit [Vspa.Backend.Outs] in
theorem applyWrites_congr (a b : Nat → Half) (ws : List (Nat × Half)) (h : Nat) (hab : a h = b h) :
    Mir.applyWrites a ws h = Mir.applyWrites b ws h := by
  induction ws generalizing a b with
  | nil => exact hab
  | cons w ws ih =>
    show Mir.applyWrites (updMem a w.1 w.2) ws h = Mir.applyWrites (updMem b w.1 w.2) ws h
    exact ih _ _ (by simp only [updMem]; split <;> simp_all)

theorem ForeignsOk.of_nil {ks : List (String × (St → St))} {P : Program}
    (h : ∀ f ∈ P, Stmt.foreignsOfL f.body = []) : ForeignsOk ks P :=
  fun f hf g hg => by rw [h f hf] at hg; exact absurd hg List.not_mem_nil

/-- Room for every call of `ss` above `sp` (docs/BACKEND.md): its stack arguments and, for
a callee that does not check its own frame, that callee's static need (`calleeNeed`). And what a call of a C routine relies on. -/
def CallRoom (Gd : Nat → Bool) (H : String → Nat → Prop) (ks : List (String × (St → St))) (chk : String → Bool) (need : String → Nat)
    (lim sp : Word) (ss : List Stmt) : Prop :=
  (∀ c a, (c, a) ∈ Stmt.callsOfL ss → Room lim sp (calleeNeed chk need c a)) ∧
    ∀ g ∈ Stmt.foreignsOfL ss, FOkH H ks g ∧ InData Gd

section
variable {Gd : Nat → Bool} {H : String → Nat → Prop} {ks : List (String × (St → St))} {chk : String → Bool} {need : String → Nat} {lim sp : Word}

theorem CallRoom.tail {st : Stmt} {rest : List Stmt} (h : CallRoom Gd H ks chk need lim sp (st :: rest)) :
    CallRoom Gd H ks chk need lim sp rest :=
  ⟨fun c a hm => h.1 c a (by simp only [Stmt.callsOfL, List.mem_append]; exact Or.inr hm),
    fun g hg => h.2 g (by simp only [Stmt.foreignsOfL, List.mem_append]; exact Or.inr hg)⟩

theorem CallRoom.head {st : Stmt} {rest : List Stmt} (h : CallRoom Gd H ks chk need lim sp (st :: rest)) :
    ∀ c a, (c, a) ∈ st.callsOf → Room lim sp (calleeNeed chk need c a) :=
  fun c a hm => h.1 c a (by simp only [Stmt.callsOfL, List.mem_append]; exact Or.inl hm)

theorem CallRoom.headF {st : Stmt} {rest : List Stmt} (h : CallRoom Gd H ks chk need lim sp (st :: rest)) :
    ∀ g ∈ st.foreignsOf, FOkH H ks g ∧ InData Gd :=
  fun g hg => h.2 g (by simp only [Stmt.foreignsOfL, List.mem_append]; exact Or.inl hg)

theorem CallRoom.cond_a {o : Operand} {a b rest : List Stmt}
    (h : CallRoom Gd H ks chk need lim sp (.cond o a b :: rest)) : CallRoom Gd H ks chk need lim sp a :=
  ⟨fun c x hm => h.head c x (by simp only [Stmt.callsOf, List.mem_append]; exact Or.inl hm),
    fun g hg => h.headF g (by simp only [Stmt.foreignsOf, List.mem_append]; exact Or.inl hg)⟩

theorem CallRoom.cond_b {o : Operand} {a b rest : List Stmt}
    (h : CallRoom Gd H ks chk need lim sp (.cond o a b :: rest)) : CallRoom Gd H ks chk need lim sp b :=
  ⟨fun c x hm => h.head c x (by simp only [Stmt.callsOf, List.mem_append]; exact Or.inr hm),
    fun g hg => h.headF g (by simp only [Stmt.foreignsOf, List.mem_append]; exact Or.inr hg)⟩

theorem CallRoom.block {b rest : List Stmt} (h : CallRoom Gd H ks chk need lim sp (.block b :: rest)) :
    CallRoom Gd H ks chk need lim sp b :=
  ⟨fun c x hm => h.head c x (by simp only [Stmt.callsOf]; exact hm),
    fun g hg => h.headF g (by simp only [Stmt.foreignsOf]; exact hg)⟩

theorem CallRoom.loop {b rest : List Stmt} (h : CallRoom Gd H ks chk need lim sp (.loop b :: rest)) :
    CallRoom Gd H ks chk need lim sp b :=
  ⟨fun c x hm => h.head c x (by simp only [Stmt.callsOf]; exact hm),
    fun g hg => h.headF g (by simp only [Stmt.foreignsOf]; exact hg)⟩

/-- **The room of a function's frame and calls.** An unchecked function has its static need
above `sp` (`NeedAt.frame`, `NeedAt.calls`); a checked one has passed its entry check over
`size + maxA`, and calls only checked functions (`NeedAt.closed`), so each call takes only its
stack arguments (`Fn.le_maxA`). -/
theorem room_body {g : Fn} (hNA : NeedAt chk need g) (hfits : g.frame.size + g.maxA ≤ lim.toNat)
    (hF : ∀ x ∈ Stmt.foreignsOfL g.body, FOkH H ks x ∧ InData Gd)
    (hl : lim.toNat < 2 ^ 19) (hneed : chk g.name = false → Room lim sp (need g.name))
    (hfit : chk g.name = true → (lim - BitVec.ofNat 32 (g.frame.size + g.maxA)).ult sp = false) :
    Room lim sp g.frame.size ∧ CallRoom Gd H ks chk need lim (sp + BitVec.ofNat 32 g.frame.size) g.body := by
  cases hck : chk g.name with
  | false =>
    have hU := (hneed hck).1
    have hfr := hNA.frame hck
    have hsz : (sp + BitVec.ofNat 32 g.frame.size).toNat = sp.toNat + g.frame.size := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := g.frame.size) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    refine ⟨⟨by omega, hl⟩, fun c a hm => ?_, hF⟩
    have := hNA.calls hck c a hm
    exact ⟨by rw [hsz]; omega, hl⟩
  | true =>
    have hR := (room_of_fit (hfit hck) hfits hl).1
    have hsz : (sp + BitVec.ofNat 32 g.frame.size).toNat = sp.toNat + g.frame.size := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := g.frame.size) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    refine ⟨⟨by omega, hl⟩, fun c a hm => ?_, hF⟩
    have ha := Fn.le_maxA hm
    have hcn : calleeNeed chk need c a = a := by
      cases c with
      | none => simp [calleeNeed]
      | some n => simp [calleeNeed, hNA.closed hck n a hm]
    rw [hcn]; exact ⟨by rw [hsz]; omega, hl⟩

end

/-- Where a statement list's code ends, by how the list ended. -/
def endPc (at_ len retAt : Nat) (exits : List Nat) : Res → Nat
  | .done => at_ + len
  | .exit d => exits.getD d 0
  | .ret _ => retAt
  | .abort => 0

section
variable (P : Program) (prog : Array Op) (ks : List (String × (St → St))) (fnAt : String → Nat)
  (ar : String → Option Nat)
  (chk : String → Bool) (need : String → Nat) (ovf : Nat)
  (Gd : Nat → Bool) (lim : Word)

/-- The claim for one statement list at one fuel: if `Mir.exec` runs it to an end that is not a
panic, its code, placed at `at_` with exit targets `exits` and run from a quiet state whose frame
holds the locals, gets to where the list ends. There the frame holds the new locals, memory
below the frame differs only in its slots and in the guarded region `Gd`, which holds
`Mir.exec`'s memory, `sp`, `g8`–`g11`, `a12`–`a19`
and the return stack are kept (and `g7` too if the list has no call), and a `ret v` has left `v`
in the result slot. The frames of the calls lie above `sp`: below the stack limit `lim` there is
room for each call's stack arguments and, for a callee that does not check, its static need
(`CallRoom`). Or the run reaches `ovf`, the stack-overflow panic of a checked callee
(`OvfRun`). -/
def MS (f : Nat) (ss : List Stmt) : Prop :=
  ∀ (top : Nat) (e : Nat → Word) (m : Nat → Half) (r : Res) (e' : Nat → Word) (m' : Nat → Half)
    (n k : Nat) (c : Ctx) (at_ : Nat) (exits : List Nat) (s : St),
    execG Gd P f top ss e m = some (r, e', m') → r ≠ .abort → Stmt.okCL ar n k ss = true →
    k ≤ exits.length → c.link = .soft → c.fnAt = fnAt → c.retSlot = n →
    Placed prog at_ (Stmt.codeL c at_ exits ss) → s.pc = at_ → Fits s.sp n →
    Room lim s.sp 0 → CallRoom Gd noHid ks chk need lim s.sp ss → s.Quiet → s.jump = none → s.trap = false →
    Holds s.sp n e s.mem → (∀ h, Gd h = true → s.mem h = m h) →
    (∀ h, Gd h = true → h + 2 * (n + 2) + 2 ≤ s.sp.toNat ∨ lim.toNat ≤ h) →
    SpOk s.sp → s.sp.toNat % 2 = 0 →
    OvfRun prog ks ovf s ∨ ∃ t, Steps prog ks s t ∧ Holds s.sp n e' t.mem ∧
      LowG Gd s.sp n s.mem t.mem ∧ (∀ h, Gd h = true → t.mem h = m' h) ∧ KeptA 8 s t ∧ (Stmt.callsL ss = false → KeptA 7 s t) ∧
      t.pc = endPc at_ (Stmt.codeL c at_ exits ss).length c.retAt exits r ∧
      (∀ d, r = .exit d → d < k) ∧ (∀ v, r = .ret v → readWord t.mem (slotH s.sp n) = v)

def MSim (f : Nat) : Prop := ∀ ss, MS P prog ks fnAt ar chk need ovf Gd lim f ss

end

/-! ## The cases -/

section
variable {P : Program} {prog : Array Op} {ks : List (String × (St → St))} {fnAt : String → Nat}
  {ar : String → Option Nat}
  {chk : String → Bool} {need : String → Nat} {ovf : Nat}
  {Gd : Nat → Bool} {lim : Word}

/-- A statement that ended normally, then the rest of the list. -/
theorem ms_seq {f : Nat} (ih : MSim P prog ks fnAt ar chk need ovf Gd lim f) {top : Nat} {e1 e' : Nat → Word}
    {m m' : Nat → Half} {r : Res} {n k : Nat} {c : Ctx} {at_ : Nat} {exits : List Nat}
    {st : Stmt} {rest : List Stmt} {s t : St}
    (hrun : Steps prog ks s t)
    (hpc : t.pc = at_ + (Stmt.code c at_ exits st).length)
    (hH : Holds s.sp n e1 t.mem) (hL : LowG Gd s.sp n s.mem t.mem) (hK : KeptA 8 s t)
    (hK7 : st.calls = false → KeptA 7 s t)
    (hx : execG Gd P f top rest e1 m = some (r, e', m')) (hna : r ≠ .abort)
    (hok : Stmt.okCL ar n k rest = true) (hk : k ≤ exits.length) (hl : c.link = .soft)
    (hfa : c.fnAt = fnAt) (hn : c.retSlot = n)
    (hP : Placed prog at_ (Stmt.codeL c at_ exits (st :: rest))) (hf : Fits s.sp n)
    (hst : Room lim s.sp 0) (hcr : CallRoom Gd noHid ks chk need lim s.sp rest) (hAg : ∀ h, Gd h = true → t.mem h = m h)
    (hlo : ∀ h, Gd h = true → h + 2 * (n + 2) + 2 ≤ s.sp.toNat ∨ lim.toNat ≤ h)
    (hsk : SpOk s.sp) (hev : s.sp.toNat % 2 = 0) :
    OvfRun prog ks ovf s ∨ ∃ t, Steps prog ks s t ∧ Holds s.sp n e' t.mem ∧
      LowG Gd s.sp n s.mem t.mem ∧ (∀ h, Gd h = true → t.mem h = m' h) ∧ KeptA 8 s t ∧
      (Stmt.callsL (st :: rest) = false → KeptA 7 s t) ∧
      t.pc = endPc at_ (Stmt.codeL c at_ exits (st :: rest)).length c.retAt exits r ∧
      (∀ d, r = .exit d → d < k) ∧ (∀ v, r = .ret v → readWord t.mem (slotH s.sp n) = v) := by
  rw [codeL_cons] at hP
  have hsp := hK.sp
  rcases ih rest top e1 m r e' m' n k c _ exits t hx hna hok hk hl hfa hn hP.right hpc
      (by rw [hsp]; exact hf) (by rw [hsp]; exact hst) (by rw [hsp]; exact hcr) hK.quiet hK.jump hK.trap
      (by rw [hsp]; exact hH) hAg (by rw [hsp]; exact hlo)
        (by rw [hsp]; exact hsk) (by rw [hsp]; exact hev) with
    hO | ⟨u, hrun2, hH2, hL2, hm2, hK2, hK72, hpc2, hd2, hv2⟩
  · exact Or.inl (OvfRun.preS hrun hO)
  rw [hsp] at hH2 hL2 hv2
  refine Or.inr ⟨u, hrun.trans hrun2, hH2, hL.trans hL2, hm2,
    (hK.trans hK2).mono (by omega), fun hc => ?_, ?_, hd2, hv2⟩
  · simp only [Stmt.callsL, Bool.or_eq_false_iff] at hc
    exact ((hK7 hc.1).trans (hK72 hc.2)).mono (by omega)
  · rw [hpc2, codeL_cons]
    cases r <;> simp only [endPc, List.length_append, Nat.add_assoc]

theorem ms_nil {f : Nat} : MS P prog ks fnAt ar chk need ovf Gd lim (f + 1) [] := by
  intro top e m r e' m' n k c at_ exits s hx _ _ _ _ _ _ _ hpc _ _ _ hq hj ht hH hAg hlo hsk hev
  simp only [execG, Option.some.injEq, Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl, rfl⟩ := hx
  exact Or.inr ⟨s, Steps.refl s, hH, fun _ _ _ _ => rfl, hAg, (Kept.refl s hq hj ht 8).toA,
    fun _ => (Kept.refl s hq hj ht 7).toA, by simp [endPc, hpc, Stmt.codeL], fun _ h => Res.noConfusion h,
    fun _ h => Res.noConfusion h⟩

theorem ms_abort {f : Nat} (rest : List Stmt) : MS P prog ks fnAt ar chk need ovf Gd lim (f + 1) (.abort :: rest) := by
  intro top e m r e' m' n k c at_ exits s hx hna
  simp only [execG, Option.some.injEq, Prod.mk.injEq] at hx
  exact absurd hx.1.symm hna

theorem ms_exit {f : Nat} (d : Nat) (rest : List Stmt) :
    MS P prog ks fnAt ar chk need ovf Gd lim (f + 1) (.exit d :: rest) := by
  intro top e m r e' m' n k c at_ exits s hx _ hok hk _ _ _ hP hpc _ _ _ hq hj ht hH hAg hlo hsk hev
  simp only [execG, Option.some.injEq, Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl, rfl⟩ := hx
  simp only [Stmt.okCL, Stmt.okC, Bool.and_eq_true, decide_eq_true_eq] at hok
  rw [codeL_cons] at hP
  have hj3 := (show Placed prog at_ [.jmp (exits.getD d 0), .nop, .nop] from hP.left).three
  refine Or.inr ⟨{ s with pc := exits.getD d 0 }, Steps.ofRun 3 fun f' => by
      rw [Nat.add_comm]; exact run_jmp prog s at_ _ f' hpc hj3.1 hj3.2.1 hj3.2.2 hq hj ht,
    hH, fun _ _ _ _ => rfl, hAg, (Kept.refl s hq hj ht 8).toA.pc _, fun _ => (Kept.refl s hq hj ht 7).toA.pc _,
    rfl, fun d' h => by { cases h; exact hok.1 }, fun _ h => Res.noConfusion h⟩

theorem ms_ret {f : Nat} (o : Operand) (rest : List Stmt) :
    MS P prog ks fnAt ar chk need ovf Gd lim (f + 1) (.ret o :: rest) := by
  intro top e m r e' m' n k c at_ exits s hx _ hok hk _ _ hn hP hpc hfit hst _ hq hj ht hH hAg hlo hsk hev
  simp only [execG, Option.some.injEq, Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl, rfl⟩ := hx
  simp only [Stmt.okCL, Stmt.okC, Bool.and_eq_true] at hok
  rw [codeL_cons] at hP
  have hset := setLocal_eval hfit s.mem n (Nat.le_refl n) _ _ (Operand.expr_eval hfit hH o hok.1)
  let cc : Ctl := .seq (.cmd (setLocal n o.expr)) (.exit 0)
  have hPc : Placed prog at_ (ctlCode at_ [c.retAt] cc) := by
    have := hP.left; simp only [Stmt.code, hn] at this; exact this
  have hneed : cc.need ≤ 5 := by
    simp only [cc, Ctl.need]; have := setLocal_need n o.expr (by have := Operand.expr_need o; omega)
    omega
  obtain ⟨j, t, hrun, hm, hpct, hK⟩ := ctl_ok prog s.sp hsk 2 cc at_ [c.retAt] s
    (.exit 0 (writeWord s.mem (slotH s.sp n) (o.val e))) (by omega) hPc hpc rfl hq hj ht
    (by simp [cc, Ctl.eval, hset]) (by simp [Out.Scoped])
  refine Or.inr ⟨t, Steps.ofRun j hrun, by rw [hm]; exact Holds.setRet hfit hH _,
    by rw [hm]; exact (Only.write s.sp n s.mem n (Nat.le_refl n) _).low.toG,
    by rw [hm]; exact agree_only hfit (by have := hst.1; omega) hAg hlo (Only.write s.sp n s.mem n (Nat.le_refl n) _),
    hK.toA.mono (by omega), fun _ => hK.toA.mono (by omega), by rw [hpct]; rfl, fun _ h => Res.noConfusion h,
    fun v h => by { cases h; rw [hm]; exact readWord_writeWord _ _ _ }⟩

theorem ms_assign {f : Nat} (ih : MSim P prog ks fnAt ar chk need ovf Gd lim f) (l : Nat) (rv : Rvalue)
    (rest : List Stmt) : MS P prog ks fnAt ar chk need ovf Gd lim (f + 1) (.assign l rv :: rest) := by
  intro top e m r e' m' n k c at_ exits s hx hna hok hk hl hfa hn hP hpc hfit hst hcr hq hj ht hH hAg hlo hsk hev
  simp only [Stmt.okCL, Stmt.okC, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hln, hrv⟩, hrest⟩ := hok
  simp only [execG] at hx
  cases hv : rv.evalG Gd e m top with
  | none => rw [hv] at hx; simp at hx
  | some v =>
  rw [hv] at hx; simp only at hx
  have hx1 := Rvalue.expr_evalG hfit hH hAg rv hrv hv
  have hset := setLocal_eval hfit s.mem l (by omega) _ v hx1
  have hP' := hP
  rw [codeL_cons] at hP'
  have hPc : Placed prog at_ (ctlCode at_ exits (.cmd (setLocal l rv.expr))) := hP'.left
  have hneed : (Ctl.cmd (setLocal l rv.expr)).need ≤ 5 :=
    setLocal_need l rv.expr (by have := Rvalue.expr_needR rv hrv; omega)
  obtain ⟨j, t, hrun, hm, hpct, hK⟩ := ctl_ok prog s.sp hsk 1 (.cmd (setLocal l rv.expr)) at_ exits s
    (.done (writeWord s.mem (slotH s.sp l) v)) (by omega) hPc hpc rfl hq hj ht
    (by simp [Ctl.eval, hset]) trivial
  exact ms_seq ih (Steps.ofRun j hrun) hpct (by rw [hm]; exact Holds.set hfit hH l hln v)
    (by rw [hm]; exact (Only.write s.sp n s.mem l (by omega) v).low.toG) (hK.toA.mono (by omega))
    (fun _ => hK.toA.mono (by omega)) hx hna hrest hk hl hfa hn hP hfit hst (CallRoom.tail hcr)
    (by rw [hm]; exact agree_only hfit (by have := hst.1; omega) hAg hlo (Only.write s.sp n s.mem l (by omega) v))
    hlo hsk hev


omit [Vspa.Backend.Outs] in
theorem writeWord_congr {m1 m2 : Nat → Half} {a h : Nat} {x : Word} (hm : m1 h = m2 h) :
    writeWord m1 a x h = writeWord m2 a x h := by
  simp only [writeWord, updMem]
  by_cases h1 : h = a - a % 2 + 1
  · simp [h1]
  · by_cases h2 : h = a - a % 2
    · simp [h1, h2]
    · simp [h1, h2, hm]

/-- **A 32-bit store through a pointer.** `execG` lets it through only when both halves of the
word are in the guarded region `Gd`, which lies below the frame: the frame's slots stay, memory
outside `Gd` stays, and on `Gd` the machine's memory follows `Mir.exec`'s store. -/
theorem ms_store {f : Nat} (ih : MSim P prog ks fnAt ar chk need ovf Gd lim f) (w : Width)
    (p v : Operand) (rest : List Stmt) :
    MS P prog ks fnAt ar chk need ovf Gd lim (f + 1) (.store w p v :: rest) := by
  intro top e m r e' m' n k c at_ exits s hx hna hok hk hl hfa hn hP hpc hfit hst hcr hq hj ht hH hAg hlo hsk hev
  cases w with
  | bits8 => simp [Stmt.okCL, Stmt.okC] at hok
  | bits16 => simp [Stmt.okCL, Stmt.okC] at hok
  | bits32 =>
  simp only [Stmt.okCL, Stmt.okC, Bool.and_eq_true, Bool.true_and] at hok
  obtain ⟨⟨hp, hv⟩, hrest⟩ := hok
  simp only [execG] at hx
  by_cases hso : storeOk Gd .bits32 (p.val e) = true
  · rw [if_pos hso] at hx
    simp only [storeOk, wordOk, Bool.and_eq_true] at hso
    obtain ⟨hg0, hg1⟩ := hso
    let a := (p.val e).toNat / 2
    have hlo0 := hlo _ hg0
    have hpe := Operand.expr_eval hfit hH p hp
    have hve := Operand.expr_eval hfit hH v hv
    have hP' := hP
    rw [codeL_cons] at hP'
    have hPc : Placed prog at_ (ctlCode at_ exits (.cmd (.store .bits32 p.expr v.expr))) := hP'.left
    have hneed : (Ctl.cmd (.store .bits32 p.expr v.expr)).need ≤ 5 := by
      have := Operand.expr_need p; have := Operand.expr_need v
      simp only [Ctl.need, Cmd.need]; omega
    obtain ⟨j, t, hrun, hm, hpct, hK⟩ := ctl_ok prog s.sp hsk 1 (.cmd (.store .bits32 p.expr v.expr))
      at_ exits s (.done (storeEffect s.mem .bits32 (p.val e) (v.val e))) (by omega) hPc hpc rfl hq hj ht
      (by simp [Ctl.eval, Cmd.eval, hpe, hve]) trivial
    have hmw : t.mem = writeWord s.mem a (v.val e) := by rw [hm]; rfl
    have hl2 := hfit.le
    have hsl := hst.1
    refine ms_seq ih (Steps.ofRun j hrun) hpct ?_ ?_ (hK.toA.mono (by omega)) (fun _ => hK.toA.mono (by omega)) hx hna hrest
      hk hl hfa hn hP hfit hst (CallRoom.tail hcr) ?_ hlo hsk hev
    · intro i hi
      rw [hmw, readWord_writeWord_ne _ _ _ _ (by simp only [slotH]; omega)]
      exact hH i hi
    · intro h hh hg hns
      rw [hmw, writeWord_other _ _ _ _ (by
        intro heq
        have : h = a - a % 2 ∨ h = a - a % 2 + 1 := by omega
        rcases this with h1 | h1
        · rw [h1, hg0] at hg; exact Bool.noConfusion hg
        · rw [h1, hg1] at hg; exact Bool.noConfusion hg)]
    · intro h hg
      rw [hmw]
      exact writeWord_congr (hAg h hg)
  · rw [if_neg hso] at hx; simp at hx

omit [Vspa.Backend.Outs] in
theorem Placed.move {prog : Array Op} {p q : Nat} {a : List Op} (h : Placed prog p a) (e : p = q) :
    Placed prog q a := e ▸ h

/-- One branch of a `cond`: from `T` at the branch's code (reached from `s` by the test), the
branch runs as `ih` says; when it ends normally, `hjmp` takes control to the end of the `cond`. -/
theorem ms_branch {f : Nat} (ih : MSim P prog ks fnAt ar chk need ovf Gd lim f) {top : Nat} {e e' : Nat → Word}
    {m m' : Nat → Half} {r : Res} {n k : Nat} {c : Ctx} {at_ bAt j0 : Nat} {exits : List Nat}
    {st : Stmt} {rest br : List Stmt} {s T : St}
    (hrun0 : ∀ f', Backend.run prog (j0 + f') s = Backend.run prog f' T) (hTpc : T.pc = bAt)
    (hTm : T.mem = s.mem) (hK0 : KeptA 7 s T)
    (hPb : Placed prog bAt (Stmt.codeL c bAt exits br))
    (hjmp : ∀ u : St, u.pc = bAt + (Stmt.codeL c bAt exits br).length → u.Quiet →
      u.jump = none → u.trap = false → ∃ j3 u', (∀ f', Backend.run prog (j3 + f') u =
        Backend.run prog f' u') ∧ u'.pc = at_ + (Stmt.code c at_ exits st).length ∧
        u'.mem = u.mem ∧ Kept 0 u u')
    (hcalls : st.calls = false → Stmt.callsL br = false)
    (hx : (match execG Gd P f top br e m with
      | some (.done, e', m') => execG Gd P f top rest e' m'
      | r => r) = some (r, e', m'))
    (hna : r ≠ .abort) (hokb : Stmt.okCL ar n k br = true) (hok : Stmt.okCL ar n k rest = true)
    (hk : k ≤ exits.length) (hl : c.link = .soft) (hfa : c.fnAt = fnAt) (hn : c.retSlot = n)
    (hP : Placed prog at_ (Stmt.codeL c at_ exits (st :: rest))) (hf : Fits s.sp n)
    (hst : Room lim s.sp 0) (hcrb : CallRoom Gd noHid ks chk need lim s.sp br)
    (hcr : CallRoom Gd noHid ks chk need lim s.sp rest) (hH : Holds s.sp n e s.mem)
    (hAg : ∀ h, Gd h = true → s.mem h = m h) (hlo : ∀ h, Gd h = true → h + 2 * (n + 2) + 2 ≤ s.sp.toNat ∨ lim.toNat ≤ h)
    (hsk : SpOk s.sp) (hev : s.sp.toNat % 2 = 0) :
    OvfRun prog ks ovf s ∨ ∃ t, Steps prog ks s t ∧ Holds s.sp n e' t.mem ∧
      LowG Gd s.sp n s.mem t.mem ∧ (∀ h, Gd h = true → t.mem h = m' h) ∧ KeptA 8 s t ∧
      (Stmt.callsL (st :: rest) = false → KeptA 7 s t) ∧
      t.pc = endPc at_ (Stmt.codeL c at_ exits (st :: rest)).length c.retAt exits r ∧
      (∀ d, r = .exit d → d < k) ∧ (∀ v, r = .ret v → readWord t.mem (slotH s.sp n) = v) := by
  have hTsp := hK0.sp
  cases h1 : execG Gd P f top br e m with
  | none => rw [h1] at hx; simp at hx
  | some res =>
  obtain ⟨r1, e1, m1⟩ := res
  rw [h1] at hx
  have hna1 : r1 ≠ .abort := by
    intro h; subst h; simp only [Option.some.injEq, Prod.mk.injEq] at hx; exact hna hx.1.symm
  rcases ih br top e m r1 e1 m1 n k c bAt exits T h1 hna1 hokb hk hl hfa hn hPb hTpc
      (by rw [hTsp]; exact hf) (by rw [hTsp]; exact hst) (by rw [hTsp]; exact hcrb) hK0.quiet hK0.jump hK0.trap
      (by rw [hTsp, hTm]; exact hH) (by rw [hTm]; exact hAg) (by rw [hTsp]; exact hlo)
        (by rw [hTsp]; exact hsk) (by rw [hTsp]; exact hev) with
    hO | ⟨u, hrun1, hH1, hL1, hm1, hK1, hK71, hpc1, hd1, hv1⟩
  · exact Or.inl (OvfRun.pre hrun0 hO)
  rw [hTsp] at hH1 hL1 hv1
  rw [hTm] at hL1
  have hrun01 : Steps prog ks s u := Steps.pre j0 hrun0 hrun1
  have hK01 : KeptA 8 s u := (hK0.trans hK1).mono (by omega)
  have hK701 : Stmt.callsL (st :: rest) = false → KeptA 7 s u := fun hc => by
    simp only [Stmt.callsL, Bool.or_eq_false_iff] at hc
    exact (hK0.trans (hK71 (hcalls hc.1))).mono (by omega)
  cases r1 with
  | abort => exact absurd rfl hna1
  | done =>
    simp only at hx
    obtain ⟨j3, u', hrun3, hpc3, hm3, hK3⟩ := hjmp u hpc1 hK1.quiet hK1.jump hK1.trap
    exact ms_seq ih (t := u')
      (hrun01.trans (Steps.ofRun j3 hrun3)) hpc3 (by rw [hm3]; exact hH1)
      (by rw [hm3]; exact hL1) ((hK01.trans hK3.toA).mono (by omega))
      (fun hc => ((hK0.trans (hK71 (hcalls hc))).trans hK3.toA).mono (by omega))
      hx hna hok hk hl hfa hn hP hf hst hcr (by rw [hm3]; exact hm1) hlo hsk hev
  | exit d =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact Or.inr ⟨u, hrun01, hH1, hL1, hm1, hK01, hK701, hpc1, hd1, fun _ h => Res.noConfusion h⟩
  | ret v =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact Or.inr ⟨u, hrun01, hH1, hL1, hm1, hK01, hK701, hpc1, fun _ h => Res.noConfusion h, hv1⟩

theorem ms_cond {f : Nat} (ih : MSim P prog ks fnAt ar chk need ovf Gd lim f) (o : Operand) (a b rest : List Stmt) :
    MS P prog ks fnAt ar chk need ovf Gd lim (f + 1) (.cond o a b :: rest) := by
  intro top e m r e' m' n k c at_ exits s hx hna hok hk hl hfa hn hP hpc hfit hst hcr hq hj ht hH hAg hlo hsk hev
  simp only [Stmt.okCL, Stmt.okC, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨ho, ha⟩, hb⟩, hrest⟩ := hok
  obtain ⟨thenAt, hthen⟩ : ∃ x, x = at_ + (into o.expr 0).length + 6 := ⟨_, rfl⟩
  obtain ⟨elseAt, helse⟩ : ∃ x, x = thenAt + (Stmt.codeL c thenAt exits a).length + 3 := ⟨_, rfl⟩
  have hcode : Stmt.code c at_ exits (.cond o a b) = testCode o.expr elseAt ++
      Stmt.codeL c thenAt exits a ++ [.jmp (elseAt + (Stmt.codeL c elseAt exits b).length), .nop,
        .nop] ++ Stmt.codeL c elseAt exits b := by
    subst hthen helse; rfl
  have hlen : (Stmt.code c at_ exits (.cond o a b)).length =
      elseAt + (Stmt.codeL c elseAt exits b).length - at_ := by
    rw [hcode]; simp only [List.length_append, testCode_length, List.length_cons,
      List.length_nil]; omega
  have hP' := hP
  rw [codeL_cons, hcode] at hP'
  have hPt : Placed prog at_ (testCode o.expr elseAt) := hP'.left.left.left.left
  have hPa : Placed prog thenAt (Stmt.codeL c thenAt exits a) :=
    Placed.move hP'.left.left.left.right (by rw [testCode_length, hthen]; omega)
  have hPj : Placed prog (thenAt + (Stmt.codeL c thenAt exits a).length)
      [.jmp (elseAt + (Stmt.codeL c elseAt exits b).length), .nop, .nop] :=
    Placed.move hP'.left.left.right (by simp only [List.length_append, testCode_length]; omega)
  have hPb : Placed prog elseAt (Stmt.codeL c elseAt exits b) :=
    Placed.move hP'.left.right (by simp [testCode_length]; omega)
  have hv := Operand.expr_eval hfit hH o ho
  obtain ⟨T, hrunT, hmT, hpcT, hKT⟩ := test_run prog o.expr elseAt at_
    (by have := Operand.expr_need o; omega) hPt s hpc hq hsk hj ht _ hv
  have hKT7 : KeptA 7 s T := hKT.toA.mono (by have := Operand.expr_need o; omega)
  have hcalls := fun (hc : (Stmt.cond o a b).calls = false) => by
    simp only [Stmt.calls, Bool.or_eq_false_iff] at hc; exact hc
  dsimp only [execG] at hx
  by_cases hvz : o.val e ≠ 0#32
  · rw [if_pos hvz] at hx
    rw [if_pos hvz] at hpcT
    refine ms_branch ih hrunT (by rw [hpcT, testCode_length]; omega) hmT hKT7 hPa ?_
      (fun hc => (hcalls hc).1) hx hna ha hrest hk hl hfa hn hP hfit hst (CallRoom.cond_a hcr) (CallRoom.tail hcr) hH hAg hlo hsk hev
    intro u hu hq' hj' ht'
    have hj3 := hPj.three
    refine ⟨3, { u with pc := elseAt + (Stmt.codeL c elseAt exits b).length }, fun f' => by
      rw [Nat.add_comm]; exact run_jmp prog u _ _ f' hu hj3.1 hj3.2.1 hj3.2.2 hq' hj' ht',
      by simp only; omega, rfl, (Kept.refl u hq' hj' ht' 0).pc _⟩
  · rw [if_neg hvz] at hx
    rw [if_neg hvz] at hpcT
    refine ms_branch ih hrunT hpcT hmT hKT7 hPb ?_
      (fun hc => (hcalls hc).2) hx hna hb hrest hk hl hfa hn hP hfit hst (CallRoom.cond_b hcr) (CallRoom.tail hcr) hH hAg hlo hsk hev
    intro u hu hq' hj' ht'
    exact ⟨0, u, fun f' => by rw [Nat.zero_add], by rw [hu]; omega, rfl, Kept.refl u hq' hj' ht' 0⟩

/-- A `block` or a `loop` body: the claim for its list, with the extra exit target. -/
theorem ms_body {f : Nat} (ih : MSim P prog ks fnAt ar chk need ovf Gd lim f) {top : Nat} {e e1 : Nat → Word}
    {m m1 : Nat → Half} {r1 : Res} {n k : Nat} {c : Ctx} {at_ : Nat} {exits : List Nat}
    {b : List Stmt} {s : St} (x : Nat)
    (h1 : execG Gd P f top b e m = some (r1, e1, m1)) (hna : r1 ≠ .abort)
    (hok : Stmt.okCL ar n (k + 1) b = true) (hk : k ≤ exits.length) (hl : c.link = .soft)
    (hfa : c.fnAt = fnAt) (hn : c.retSlot = n)
    (hP : Placed prog at_ (Stmt.codeL c at_ (x :: exits) b)) (hpc : s.pc = at_) (hf : Fits s.sp n)
    (hst : Room lim s.sp 0) (hcr : CallRoom Gd noHid ks chk need lim s.sp b) (hq : s.Quiet) (hj : s.jump = none)
    (ht : s.trap = false) (hH : Holds s.sp n e s.mem) (hAg : ∀ h, Gd h = true → s.mem h = m h)
    (hlo : ∀ h, Gd h = true → h + 2 * (n + 2) + 2 ≤ s.sp.toNat ∨ lim.toNat ≤ h)
    (hsk : SpOk s.sp) (hev : s.sp.toNat % 2 = 0) :
    OvfRun prog ks ovf s ∨ ∃ t, Steps prog ks s t ∧ Holds s.sp n e1 t.mem ∧
      LowG Gd s.sp n s.mem t.mem ∧ (∀ h, Gd h = true → t.mem h = m1 h) ∧ KeptA 8 s t ∧ (Stmt.callsL b = false → KeptA 7 s t) ∧
      t.pc = endPc at_ (Stmt.codeL c at_ (x :: exits) b).length c.retAt (x :: exits) r1 ∧
      (∀ d, r1 = .exit d → d < k + 1) ∧
      (∀ v, r1 = .ret v → readWord t.mem (slotH s.sp n) = v) :=
  ih b top e m r1 e1 m1 n (k + 1) c at_ (x :: exits) s h1 hna hok (by simp; omega) hl hfa hn hP
    hpc hf hst hcr hq hj ht hH hAg hlo hsk hev

theorem ms_block {f : Nat} (ih : MSim P prog ks fnAt ar chk need ovf Gd lim f) (b rest : List Stmt) :
    MS P prog ks fnAt ar chk need ovf Gd lim (f + 1) (.block b :: rest) := by
  intro top e m r e' m' n k c at_ exits s hx hna hok hk hl hfa hn hP hpc hfit hst hcr hq hj ht hH hAg hlo hsk hev
  simp only [Stmt.okCL, Stmt.okC, Bool.and_eq_true] at hok
  obtain ⟨hb, hrest⟩ := hok
  obtain ⟨nb, hnb⟩ : ∃ x, x = (Stmt.codeL c at_ (0 :: exits) b).length := ⟨_, rfl⟩
  have hcode : Stmt.code c at_ exits (.block b) = Stmt.codeL c at_ ((at_ + nb) :: exits) b := by
    subst hnb; rfl
  have hlen : (Stmt.codeL c at_ ((at_ + nb) :: exits) b).length = nb := by
    rw [hnb]; exact Stmt.codeL_len c c rfl rfl b _ _ _ _
  have hP' := hP
  rw [codeL_cons, hcode] at hP'
  dsimp only [execG] at hx
  cases h1 : execG Gd P f top b e m with
  | none => rw [h1] at hx; simp at hx
  | some res =>
  obtain ⟨r1, e1, m1⟩ := res
  rw [h1] at hx
  have hna1 : r1 ≠ .abort := by
    intro h; subst h; simp only [Option.some.injEq, Prod.mk.injEq] at hx; exact hna hx.1.symm
  rcases ms_body ih (at_ + nb) h1 hna1 hb hk hl hfa hn hP'.left hpc hfit hst (CallRoom.block hcr) hq hj ht
    hH hAg hlo hsk hev with hO | ⟨u, hrun1, hH1, hL1, hm1, hK1, hK71, hpc1, hd1, hv1⟩
  · exact Or.inl hO
  have hK71' : (Stmt.block b).calls = false → KeptA 7 s u := fun hc => hK71 (by simpa [Stmt.calls] using hc)
  have hend : at_ + nb = at_ + (Stmt.code c at_ exits (.block b)).length := by rw [hcode, hlen]
  cases r1 with
  | abort => exact absurd rfl hna1
  | done =>
    simp only at hx
    exact ms_seq ih hrun1 (by rw [hpc1]; simp only [endPc, hlen]; exact hend) hH1 hL1 hK1 hK71' hx
      hna hrest hk hl hfa hn hP hfit hst (CallRoom.tail hcr) hm1 hlo hsk hev
  | exit d =>
    cases d with
    | zero =>
      simp only at hx
      exact ms_seq ih hrun1 (by rw [hpc1]; exact hend) hH1 hL1 hK1 hK71' hx
        hna hrest hk hl hfa hn hP hfit hst (CallRoom.tail hcr) hm1 hlo hsk hev
    | succ d =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      refine Or.inr ⟨u, hrun1, hH1, hL1, hm1, hK1, fun hc => hK71' (by
        simp only [Stmt.callsL, Bool.or_eq_false_iff] at hc; exact hc.1), ?_, ?_,
        fun _ h => Res.noConfusion h⟩
      · rw [hpc1]; rfl
      · intro d' h; cases h; have := hd1 (d + 1) rfl; omega
  | ret v =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact Or.inr ⟨u, hrun1, hH1, hL1, hm1, hK1, fun hc => hK71' (by
      simp only [Stmt.callsL, Bool.or_eq_false_iff] at hc; exact hc.1), hpc1,
      fun _ h => Res.noConfusion h, hv1⟩

theorem ms_loop {f : Nat} (ih : MSim P prog ks fnAt ar chk need ovf Gd lim f) (b rest : List Stmt) :
    MS P prog ks fnAt ar chk need ovf Gd lim (f + 1) (.loop b :: rest) := by
  intro top e m r e' m' n k c at_ exits s hx hna hok hk hl hfa hn hP hpc hfit hst hcr hq hj ht hH hAg hlo hsk hev
  have hokl := hok
  simp only [Stmt.okCL, Stmt.okC, Bool.and_eq_true] at hok
  obtain ⟨hb, hrest⟩ := hok
  obtain ⟨nb, hnb⟩ : ∃ x, x = (Stmt.codeL c at_ (0 :: exits) b).length := ⟨_, rfl⟩
  have hcode : Stmt.code c at_ exits (.loop b) =
      Stmt.codeL c at_ ((at_ + nb) :: exits) b ++ [.jmp at_, .nop, .nop] := by
    subst hnb; rfl
  have hlen : (Stmt.codeL c at_ ((at_ + nb) :: exits) b).length = nb := by
    rw [hnb]; exact Stmt.codeL_len c c rfl rfl b _ _ _ _
  have hP' := hP
  rw [codeL_cons, hcode] at hP'
  have hPj : Placed prog (at_ + nb) [.jmp at_, .nop, .nop] :=
    Placed.move hP'.left.right (by rw [hlen])
  dsimp only [execG] at hx
  cases h1 : execG Gd P f top b e m with
  | none => rw [h1] at hx; simp at hx
  | some res =>
  obtain ⟨r1, e1, m1⟩ := res
  rw [h1] at hx
  have hna1 : r1 ≠ .abort := by
    intro h; subst h; simp only [Option.some.injEq, Prod.mk.injEq] at hx; exact hna hx.1.symm
  rcases ms_body ih (at_ + nb) h1 hna1 hb hk hl hfa hn hP'.left.left hpc hfit hst (CallRoom.loop hcr) hq hj ht
    hH hAg hlo hsk hev with hO | ⟨u, hrun1, hH1, hL1, hm1, hK1, hK71, hpc1, hd1, hv1⟩
  · exact Or.inl hO
  have hcb : Stmt.callsL (.loop b :: rest) = false → Stmt.callsL b = false := fun hc => by
    simp only [Stmt.callsL, Stmt.calls, Bool.or_eq_false_iff] at hc; exact hc.1
  -- once round: back to the loop's start, and the loop's list again
  have again : u.pc = at_ + nb → execG Gd P f top (.loop b :: rest) e1 m1 = some (r, e', m') →
      OvfRun prog ks ovf s ∨ ∃ t, Steps prog ks s t ∧
        Holds s.sp n e' t.mem ∧ LowG Gd s.sp n s.mem t.mem ∧ (∀ h, Gd h = true → t.mem h = m' h) ∧ KeptA 8 s t ∧
        (Stmt.callsL (.loop b :: rest) = false → KeptA 7 s t) ∧
        t.pc = endPc at_ (Stmt.codeL c at_ exits (.loop b :: rest)).length c.retAt exits r ∧
        (∀ d, r = .exit d → d < k) ∧ (∀ v, r = .ret v → readWord t.mem (slotH s.sp n) = v) := by
    intro hu hx'
    have hj3 := hPj.three
    let u' : St := { u with pc := at_ }
    have hrun3 : ∀ f', Backend.run prog (3 + f') u = Backend.run prog f' u' := fun f' => by
      rw [Nat.add_comm]; exact run_jmp prog u _ _ f' hu hj3.1 hj3.2.1 hj3.2.2 hK1.quiet hK1.jump
        hK1.trap
    have hsp : u'.sp = s.sp := hK1.sp
    rcases ih (.loop b :: rest) top e1 m1 r e' m' n k c at_ exits u' hx' hna hokl hk hl hfa hn hP rfl
        (by rw [hsp]; exact hfit) (by rw [hsp]; exact hst) (by rw [hsp]; exact hcr) hK1.quiet hK1.jump hK1.trap
        (by rw [hsp]; exact hH1) hm1 (by rw [hsp]; exact hlo)
        (by rw [hsp]; exact hsk) (by rw [hsp]; exact hev) with
      hO | ⟨w, hrun2, hH2, hL2, hm2, hK2, hK72, hpc2, hd2, hv2⟩
    · exact Or.inl (OvfRun.preS (hrun1.trans (Steps.ofRun 3 hrun3)) hO)
    rw [hsp] at hH2 hL2 hv2
    have hKu : KeptA 8 s u' := hK1.pc at_
    exact Or.inr ⟨w, hrun1.trans (Steps.pre 3 hrun3 hrun2),
      hH2, hL1.trans hL2, hm2, (hKu.trans hK2).mono (by omega),
      fun hc => (((hK71 (hcb hc)).pc at_).trans (hK72 hc)).mono (by omega), hpc2, hd2, hv2⟩
  cases r1 with
  | abort => exact absurd rfl hna1
  | done => simp only at hx; exact again (by rw [hpc1]; simp only [endPc, hlen]) hx
  | exit d =>
    cases d with
    | zero => simp only at hx; exact again (by rw [hpc1]; rfl) hx
    | succ d =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      refine Or.inr ⟨u, hrun1, hH1, hL1, hm1, hK1, fun hc => hK71 (hcb hc), ?_, ?_,
        fun _ h => Res.noConfusion h⟩
      · rw [hpc1]; rfl
      · intro d' h; cases h; have := hd1 (d + 1) rfl; omega
  | ret v =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact Or.inr ⟨u, hrun1, hH1, hL1, hm1, hK1, fun hc => hK71 (hcb hc), hpc1,
      fun _ h => Res.noConfusion h, hv1⟩


/-! ## Calls -/

/-- A function's result does not depend on the starting values of its locals above the
parameters: MIR reads no local before it writes it. `Mir.exec` starts them at 0, the machine with
whatever its frame holds. -/
def Indep (Gd : Nat → Bool) (P : Program) (g : Fn) : Prop :=
  ∀ f top (e e' : Nat → Word) m r e1 m1, execG Gd P f top g.body e m = some (r, e1, m1) →
    (∀ i, i < g.params → e' i = e i) → ∃ e1', execG Gd P f top g.body e' m = some (r, e1', m1)

/-- The compiled program: each function of `P` placed at `fnAt` of its name as the driver compiles
it (soft linkage, checking the stack against `lim`, overflowing to `ovf`), in the fragment, with at most six parameters, `ar` its arity, frames of at most
`S` half-words, its result independent of its locals' starting values. -/
structure Layout (P : Program) (prog : Array Op) (fnAt : String → Nat) (panicAt : Nat)
    (ar : String → Option Nat) (Gd : Nat → Bool) (lim : Word) (ovf : Nat) (chk : String → Bool)
    (need : String → Nat) (lo : Nat) : Prop where
  placed : ∀ g ∈ P, Placed prog (fnAt g.name)
    (g.code .soft fnAt (fnAt g.name) panicAt lim ovf (chk g.name))
  ok : ∀ g ∈ P, Stmt.okCL ar g.locals 0 g.body = true
  params : ∀ g ∈ P, g.params ≤ g.locals
  arity : ∀ g ∈ P, ∀ p, ar g.name = some p → g.params = p
  /-- The static need (docs/BACKEND.md): `compile` checks it (`needOk_of`). -/
  needAt : ∀ g ∈ P, NeedAt chk need g
  /-- Every frame with its largest stack-argument area is below the limit, so that the entry
  check's `lim − (size + maxA)` does not wrap. -/
  fits : ∀ g ∈ P, g.frame.size + g.maxA ≤ lim.toNat
  /-- The guarded region `Gd` (where stores and kernel writes may go) lies outside the stack region
  `[lo, lim)`: no store reaches a frame. -/
  stack : ∀ h, Gd h = true → h < lo ∨ lim.toNat ≤ h
  indep : ∀ g ∈ P, ar g.name ≠ none → Indep Gd P g
  /-- A program that calls a C routine touches the data memory only. -/
  data : ∀ g ∈ P, Stmt.foreignsOfL g.body ≠ [] → InData Gd
  small : prog.size < 2 ^ 32

omit [Vspa.Backend.Outs] in
/-- A function's code with at most six parameters: the stack check, prologue, body, epilogue,
the body's `ret` going to the epilogue. -/
theorem Fn.code_soft (fnAt : String → Nat) (g : Fn) (F panicAt : Nat) (lim : Word) (ovf : Nat)
    (chk : String → Bool)
    (hp : g.params ≤ 6) :
    ∃ cb : Ctx, cb.link = .soft ∧ cb.fnAt = fnAt ∧ cb.retSlot = g.locals ∧
      cb.retAt = F + chkLen (chk g.name) + (prologue .soft g.frame).length +
        (Stmt.codeL cb (F + chkLen (chk g.name) + (prologue .soft g.frame).length) [] g.body).length ∧
      g.code .soft fnAt F panicAt lim ovf (chk g.name) = chkCode (chk g.name) g.frame lim ovf g.maxA ++ (prologue .soft g.frame ++
        Stmt.codeL cb (F + chkLen (chk g.name) + (prologue .soft g.frame).length) [] g.body ++
        epilogue .soft g.frame (Operand.loc g.locals).expr) := by
  have hcopies : (List.range (g.params - 6)).flatMap (fun j =>
      cmdCode (setLocal (6 + j) (stackParam g.frame j))) = [] := by
    rw [show g.params - 6 = 0 by omega]; rfl
  refine ⟨{ link := .soft, fnAt, retAt := F + chkLen (chk g.name) + (prologue .soft g.frame).length +
      (Stmt.codeL { link := .soft, fnAt, retAt := 0, retSlot := g.locals, panicAt }
        (F + chkLen (chk g.name) + (prologue .soft g.frame).length) [] g.body).length, retSlot := g.locals, panicAt },
    rfl, rfl, rfl, ?_, ?_⟩
  · show _ + _ = _ + _
    congr 1
    apply Stmt.codeL_len <;> rfl
  · simp only [Fn.code, hcopies, List.append_nil, List.append_assoc]

omit [Vspa.Backend.Outs] in
/-- A function's code with any number of parameters: the stack check, the prologue, the copies
of the stack parameters (`copiesCmd`), the body, the epilogue. -/
theorem Fn.code_soft' (fnAt : String → Nat) (g : Fn) (F panicAt : Nat) (lim : Word) (ovf : Nat)
    (chk : String → Bool) :
    ∃ cb : Ctx, cb.link = .soft ∧ cb.fnAt = fnAt ∧ cb.retSlot = g.locals ∧
      cb.retAt = F + chkLen (chk g.name) + (prologue .soft g.frame).length +
        (cmdCode (copiesCmd g.frame (g.params - 6))).length +
        (Stmt.codeL cb (F + chkLen (chk g.name) + (prologue .soft g.frame).length +
          (cmdCode (copiesCmd g.frame (g.params - 6))).length) [] g.body).length ∧
      g.code .soft fnAt F panicAt lim ovf (chk g.name) = chkCode (chk g.name) g.frame lim ovf g.maxA ++ (prologue .soft g.frame ++
        (cmdCode (copiesCmd g.frame (g.params - 6)) ++
          Stmt.codeL cb (F + chkLen (chk g.name) + (prologue .soft g.frame).length +
            (cmdCode (copiesCmd g.frame (g.params - 6))).length) [] g.body) ++
        epilogue .soft g.frame (Operand.loc g.locals).expr) := by
  have hcp := copies_code g.frame (g.params - 6)
  let B := F + chkLen (chk g.name) + (prologue .soft g.frame ++ cmdCode (copiesCmd g.frame (g.params - 6))).length
  refine ⟨{ link := .soft, fnAt, retAt := B +
      (Stmt.codeL { link := .soft, fnAt, retAt := 0, retSlot := g.locals, panicAt } B [] g.body).length, retSlot := g.locals, panicAt }, rfl, rfl, rfl, ?_, ?_⟩
  · show B + _ = (F + chkLen (chk g.name) + (prologue .soft g.frame).length +
      (cmdCode (copiesCmd g.frame (g.params - 6))).length) + _
    congr 1
    · simp only [B, List.length_append]; omega
    · apply Stmt.codeL_len <;> rfl
  · simp only [Fn.code, hcp, List.append_assoc, B, List.length_append, Nat.add_assoc]

/-- The locals a function starts with: parameter `i < 6` from register `i`, parameter `i ≥ 6`
from stack word `i − 6` below the frame whose top is `sp`, the rest whatever the frame holds. -/
def argLocals (R : G → Word) (mem : Nat → Half) (sp : Word) (size params : Nat) (i : Nat) : Word :=
  if i < params then (if i < 6 then R (wr i) else readWord mem (stackH sp size (i - 6)))
  else readWord mem (slotH sp i)

omit [Vspa.Backend.Outs] in
theorem argLocals_le6 (R : G → Word) (mem : Nat → Half) (sp : Word) (size params : Nat)
    (h : params ≤ 6) : argLocals R mem sp size params =
      fun i => if i < params then R (wr i) else readWord mem (slotH sp i) := by
  funext i
  simp only [argLocals]
  split
  · rw [if_pos (by omega)]
  · rfl

omit [Vspa.Backend.Outs] in
theorem evalAll_ops {sp : Word} {n : Nat} {e : Nat → Word} {mm : Nat → Half} (hf : Fits sp n)
    (hh : Holds sp n e mm) :
    ∀ args : List Operand, args.all (·.ok n) = true →
      EvalAll sp mm (args.map Operand.expr) (args.map (·.val e))
  | [], _ => .nil
  | a :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact .cons (Operand.expr_eval hf hh a h.1) (evalAll_ops hf hh as h.2)

omit [Vspa.Backend.Outs] in
theorem slot_eval {sp : Word} {n : Nat} (hf : Fits sp n) (mm : Nat → Half) :
    (Operand.loc n).expr.eval sp mm = some (readWord mm (slotH sp n)) := by
  simp only [Operand.expr, Expr.eval, Option.map_some, loadValue]
  rw [frame_half sp n hf.lt (by have := hf.le; omega)]

omit [Vspa.Backend.Outs] in
theorem Placed.lt_size {prog : Array Op} {p : Nat} {ops : List Op} (h : Placed prog p ops)
    {i : Nat} (hi : i < ops.length) : p + i < prog.size := by
  have := h i hi
  rcases Nat.lt_or_ge (p + i) prog.size with h' | h'
  · exact h'
  · rw [Array.getElem?_eq_none h'] at this; simp at this

/-! ## What a call relies on

`FnRun` is the contract between a call and the code at the callee's address: at fuel `f`, from the
entry, with the arguments in place, the code does what `execG` says of the body. A call uses only
this, so code from another compiler path may stand at a function's address if it meets `FnRun`
(`Linked`). -/

/-- Argument `i` at a function's entry: a register, or a word below `sp`. -/
def entryArg (s : St) (i : Nat) : Word :=
  if i < 6 then s.g (wr i) else readWord s.mem (s.sp.toNat - 2 * (i - 6 + 1))

/-- The locals start with the arguments; nothing is said of the others. -/
def ArgsAt (g : Fn) (s : St) (e : Nat → Word) : Prop := ∀ i, i < g.params → e i = entryArg s i

/-- `Gd` lies outside the stack above `sp`. -/
def GdOut (Gd : Nat → Bool) (lim : Word) (s : St) : Prop :=
  ∀ h, Gd h = true → h < s.sp.toNat ∨ lim.toNat ≤ h

/-- What a called function may rely on at its entry: `Gd` is outside its frame, and the arguments are in place. -/
def Called (Gd : Nat → Bool) (lim : Word) (g : Fn) (s : St) (_top : Nat) (e : Nat → Word) : Prop :=
  GdOut Gd lim s ∧ ArgsAt g s e

/-- **The code at `F` is the function `g`, at fuel `f`**: from its entry with the return address in
`g7`, if `execG` runs the body to `ret v` from locals `e` and a frame address `top` that `E` allows, the machine comes back with `v` in
`g0`, `Gd` as `execG` left it, and the rest of memory below `sp`, `sp`, the return stack, `g8`–`g11`
and `a12`–`a19` as before. Or a stack check failed (`OvfRun`). Runs that abort or have no result
are not spoken of. For a called function `E` is `Called`. The program's entry function may have another `E`,
one where `Gd` holds stack arrays of its own frame. -/
def FnRun (P : Program) (prog : Array Op) (ks : List (String × (St → St))) (chk : String → Bool)
    (need : String → Nat) (ovf : Nat) (Gd : Nat → Bool) (lim : Word) (F : Nat) (g : Fn)
    (E : St → Nat → (Nat → Word) → Prop) (f : Nat) : Prop :=
  ∀ (s : St) (top : Nat) (e : Nat → Word) (m : Nat → Half) (v : Word) (e1 : Nat → Word) (m1 : Nat → Half),
    s.pc = F → s.Quiet → s.jump = none → s.trap = false → retOk prog (s.g linkReg).toNat = true →
    Room lim s.sp 0 → (chk g.name = false → Room lim s.sp (need g.name)) →
    (∀ h, Gd h = true → s.mem h = m h) →
    spMax ≤ s.sp.toNat → s.sp.toNat % 2 = 0 → 2 * (g.params - 6) ≤ s.sp.toNat → E s top e →
    execG Gd P f top g.body e m = some (.ret v, e1, m1) →
    OvfRun prog ks ovf s ∨ ∃ t, Steps prog ks s t ∧
      t.pc = (s.g linkReg).toNat ∧ t.rs = s.rs ∧ t.sp = s.sp ∧ t.g (wr 0) = v ∧
      (∀ h, h < s.sp.toNat → Gd h = false → t.mem h = s.mem h) ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ (∀ x : A, 12 ≤ x.val → t.a x = s.a x) ∧
      t.Quiet ∧ t.jump = none ∧ t.trap = false ∧ (∀ h, Gd h = true → t.mem h = m1 h)

/-- A call of `F` with the soft linkage, `mv g7, c+4; jmp F; nop; nop` at `c`. -/
theorem FnRun.called {P : Program} {prog : Array Op} {ks : List (String × (St → St))} {chk : String → Bool}
    {need : String → Nat} {ovf : Nat} {Gd : Nat → Bool} {lim : Word} {F : Nat} {g : Fn}
    {E : St → Nat → (Nat → Word) → Prop} {f : Nat} (h : FnRun P prog ks chk need ovf Gd lim F g E f)
    (c : Nat) (hC : Placed prog c (callOps .soft c F)) (hc4 : c + 4 < 2 ^ 32)
    (s : St) (hc : s.pc = c) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (top : Nat) (e : Nat → Word) (m : Nat → Half) (v : Word) (e1 : Nat → Word) (m1 : Nat → Half)
    (hst : Room lim s.sp 0) (hneed : chk g.name = false → Room lim s.sp (need g.name))
    (hAg : ∀ h, Gd h = true → s.mem h = m h) (hsb : spMax ≤ s.sp.toNat)
    (hev : s.sp.toNat % 2 = 0) (hstk : 2 * (g.params - 6) ≤ s.sp.toNat)
    (hE : E { s with g := upd s.g linkReg (BitVec.ofNat 32 (c + 4)), pc := F } top e)
    (hx : execG Gd P f top g.body e m = some (.ret v, e1, m1)) :
    OvfRun prog ks ovf s ∨ ∃ t, Steps prog ks s t ∧
      t.pc = c + 4 ∧ t.rs = s.rs ∧ t.sp = s.sp ∧ t.g (wr 0) = v ∧
      (∀ h, h < s.sp.toNat → Gd h = false → t.mem h = s.mem h) ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ (∀ x : A, 12 ≤ x.val → t.a x = s.a x) ∧
      t.Quiet ∧ t.jump = none ∧ t.trap = false ∧ (∀ h, Gd h = true → t.mem h = m1 h) := by
  let S4 : St := { s with g := upd s.g linkReg (BitVec.ofNat 32 (c + 4)), pc := F }
  have hcall := callOps_soft_run prog c F hC s hc hq hj ht
  have hlk : (S4.g linkReg).toNat = c + 4 := by simp [S4, upd]; omega
  rcases h S4 top e m v e1 m1 rfl hq hj ht (by rw [hlk]; exact retOk_call hC) hst hneed hAg hsb hev hstk hE hx with
    hO | ⟨t, hrun, hpc, hrs, hsp, hv0, hlow, hg, ha, hqt, hjt, htt, hm1⟩
  · exact Or.inl (OvfRun.pre hcall hO)
  refine Or.inr ⟨t, Steps.pre 4 hcall hrun, by rw [hpc, hlk], hrs, hsp, hv0, hlow, fun j hj' => ?_, ha, hqt, hjt, htt, hm1⟩
  rw [hg j hj']
  have : j ≠ linkReg := by intro e; rw [e] at hj'; exact absurd hj' (by decide)
  simp [S4, upd, this]

/-- A function compiled by `Fn.code`, with what its proof needs. -/
structure CodeFn (P : Program) (prog : Array Op) (ks : List (String × (St → St))) (fnAt : String → Nat)
    (panicAt : Nat) (ar : String → Option Nat) (Gd : Nat → Bool) (lim : Word) (ovf : Nat)
    (chk : String → Bool) (need : String → Nat) (g : Fn) : Prop where
  placed : Placed prog (fnAt g.name) (g.code .soft fnAt (fnAt g.name) panicAt lim ovf (chk g.name))
  ok : Stmt.okCL ar g.locals 0 g.body = true
  params : g.params ≤ g.locals
  needAt : NeedAt chk need g
  fits : g.frame.size + g.maxA ≤ lim.toNat
  foreign : ∀ x ∈ Stmt.foreignsOfL g.body, FOk ks x
  data : Stmt.foreignsOfL g.body ≠ [] → InData Gd

/-- A function's body from the end of its prologue: from a frame on top of `base` whose
parameters came from the registers `G` and whose other slots hold what `mem0` held, the body runs
to the epilogue, keeping what `funGen_soft_ok` needs, with `Mir.exec`'s result in the result
slot and memory below `base` as in `mem0`. -/
theorem body_ok_of {f panicAt : Nat} (ih : MSim P prog ks fnAt ar chk need ovf Gd lim f)
    (g : Fn) (C : CodeFn P prog ks fnAt panicAt ar Gd lim ovf chk need g)
    (cb : Ctx) (F : Nat) (hcl : cb.link = .soft) (hcf : cb.fnAt = fnAt) (hcs : cb.retSlot = g.locals)
    (hcr : cb.retAt = F + chkLen (chk g.name) + (prologue .soft g.frame).length +
      (cmdCode (copiesCmd g.frame (g.params - 6))).length +
      (Stmt.codeL cb (F + chkLen (chk g.name) + (prologue .soft g.frame).length +
        (cmdCode (copiesCmd g.frame (g.params - 6))).length) [] g.body).length)
    (hPb : Placed prog (F + chkLen (chk g.name) + (prologue .soft g.frame).length)
      (cmdCode (copiesCmd g.frame (g.params - 6)) ++
        Stmt.codeL cb (F + chkLen (chk g.name) + (prologue .soft g.frame).length +
          (cmdCode (copiesCmd g.frame (g.params - 6))).length) [] g.body))
    (base : Word) (mem0 : Nat → Half) (G : G → Word)
    (hbase : Room lim base g.frame.size)
    (hcalls : CallRoom Gd noHid ks chk need lim (base + BitVec.ofNat 32 g.frame.size) g.body) (top : Nat) (m m1 : Nat → Half)
    (hAg0 : ∀ h, Gd h = true → mem0 h = m h) (hlob : ∀ h, Gd h = true → h < base.toNat ∨ lim.toNat ≤ h) (hsb : spMax ≤ base.toNat)
    (hbev : base.toNat % 2 = 0)
    (hstk : 2 * (g.params - 6) ≤ base.toNat)
    (vR : Word) (e1 : Nat → Word)
    (hx : execG Gd P f top g.body (argLocals G mem0 (base + BitVec.ofNat 32 g.frame.size)
      g.frame.size g.params) m = some (.ret vR, e1, m1))
    (Pst : St) (hPpc : Pst.pc = F + chkLen (chk g.name) + (prologue .soft g.frame).length)
    (hPsp : Pst.sp = base + BitVec.ofNat 32 g.frame.size)
    (hPmem : Pst.mem = entryMem (savesLink .soft g.frame) mem0 Pst.sp G g.frame.params)
    (hPq : Pst.Quiet) (hPj : Pst.jump = none) (hPt : Pst.trap = false) :
    OvfRun prog ks ovf Pst ∨ ∃ T, Steps prog ks Pst T ∧
      T.pc = F + chkLen (chk g.name) + (prologue .soft g.frame).length +
        (cmdCode (copiesCmd g.frame (g.params - 6))).length +
        (Stmt.codeL cb (F + chkLen (chk g.name) + (prologue .soft g.frame).length +
          (cmdCode (copiesCmd g.frame (g.params - 6))).length) [] g.body).length ∧
      KeptA (if g.frame.leaf then 7 else 8) Pst T ∧
      (g.frame.leaf = false → readWord T.mem (Pst.sp.toNat - linkHalf) =
        readWord (entryMem true mem0 Pst.sp G g.frame.params) (Pst.sp.toNat - linkHalf)) ∧
      (Operand.loc g.locals).expr.eval Pst.sp T.mem = some vR ∧
      (∀ h, h < base.toNat → Gd h = false → T.mem h = mem0 h) ∧ (∀ h, Gd h = true → T.mem h = m1 h) := by
  have hpl := C.params
  have hb1 := hbase.1
  have hb2 := hbase.2
  have hframe : g.frame.params = min g.params 6 := rfl
  have hsize : g.frame.size = 2 * (g.locals + 3) := rfl
  have hPst.spn : Pst.sp.toNat = base.toNat + g.frame.size := by
    rw [hPsp, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := g.frame.size) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hfitF : Fits Pst.sp g.locals := ⟨by rw [hPst.spn]; omega, by rw [hPst.spn, hsize]; omega⟩
  have hstF : Room lim Pst.sp 0 := ⟨by rw [hPst.spn]; omega, hb2⟩
  have hskP : SpOk Pst.sp := ⟨by rw [hPst.spn]; omega, by rw [hPst.spn]; omega⟩
  -- below the frame, the entry memory is the caller's
  have hlowP : ∀ h, h < base.toNat ∨ Pst.sp.toNat ≤ h → Pst.mem h = mem0 h := by
    intro h hh
    rw [hPmem]
    unfold entryMem
    have hpo := paramMem_only mem0 Pst.sp G g.locals g.frame.params (by rw [hframe]; omega)
    split
    · rw [writeWord_other _ _ _ _ (by rw [hPst.spn]; simp only [linkHalf]; omega)]
      exact hpo h (fun i hi => by simp only [slotH]; rw [hPst.spn, hsize]; omega)
    · exact hpo h (fun i hi => by simp only [slotH]; rw [hPst.spn, hsize]; omega)
  have hent : ∀ i, i ≤ g.locals → readWord Pst.mem (slotH Pst.sp i) =
      if i < g.frame.params then G (wr i) else readWord mem0 (slotH Pst.sp i) := by
    intro i hi
    rw [hPmem]
    have hpm := paramMem_slot mem0 Pst.sp G g.locals hfitF g.frame.params
      (by rw [hframe]; omega) i hi
    unfold entryMem
    split
    · rw [readWord_writeWord_ne _ _ _ _ (by simp only [slotH, linkHalf]; have := hfitF.le; omega), hpm]
    · rw [hpm]
  -- the copies of the stack parameters
  obtain ⟨j1, P2, hrun1, hm2, hpc2, hK2⟩ := copies_run prog g.frame g.locals (g.params - 6) _ hsize hPb.left Pst
    hPpc hPq hPj hPt hskP hfitF (by omega) (by rw [hPst.spn]; omega)
  have hsp2 : P2.sp = Pst.sp := hK2.sp
  let e0' : Nat → Word := argLocals G mem0 Pst.sp g.frame.size g.params
  have hH0 : Holds P2.sp g.locals e0' P2.mem := by
    intro i hi
    rw [hsp2, hm2, hsize]
    rw [copiesMem_slot Pst.mem Pst.sp g.locals hfitF (g.params - 6) (by omega)
      (by rw [hPst.spn, hsize] at *; omega) i (by omega)]
    simp only [e0', argLocals]
    by_cases hc : 6 ≤ i ∧ i < 6 + (g.params - 6)
    · rw [if_pos hc, if_pos (by omega), if_neg (by omega), hsize]
      simp only [readWord, stackH]
      rw [hlowP _ (by rw [hPst.spn, hsize]; omega), hlowP _ (by rw [hPst.spn, hsize]; omega)]
    · rw [if_neg hc, hent i (by omega), hframe]
      by_cases hp : i < g.params
      · rw [if_pos (by omega), if_pos hp, if_pos (by omega)]
      · rw [if_neg (by omega), if_neg hp]
  have hx1 : execG Gd P f top g.body e0' m = some (.ret vR, e1, m1) := by rw [← hx]; simp only [e0', hPsp]
  have hlow2 : ∀ h, h < base.toNat ∨ Pst.sp.toNat ≤ h → P2.mem h = mem0 h := by
    intro h hh
    rw [hm2, hsize]
    rcases hh with hh | hh
    · rw [copiesMem_below _ _ g.locals h (by rw [hPst.spn, hsize]; omega) (g.params - 6) (by omega)]
      exact hlowP h (Or.inl hh)
    · rw [copiesMem_only _ _ _ h (g.params - 6) (fun i hi1 hi2 => by
        simp only [slotH]; rw [hPst.spn, hsize] at *; omega)]
      exact hlowP h (Or.inr hh)
  rcases ih g.body top e0' m (.ret vR) e1 m1 g.locals 0 cb _ [] P2 hx1
      (fun h => Res.noConfusion h) (C.ok) (Nat.le_refl 0) hcl hcf hcs hPb.right
      (by rw [hpc2]) (by rw [hsp2]; exact hfitF) (by rw [hsp2]; exact hstF) (by rw [hsp2, hPsp]; exact hcalls) hK2.quiet
      hK2.jump hK2.trap hH0
      (fun h hh => by rw [hlow2 h (by have := hlob h hh; rw [hPst.spn]; omega)]; exact hAg0 h hh)
      (fun h hh => by have := hlob h hh; rw [hsp2, hPst.spn, hsize]; omega)
      (by rw [hsp2]; exact hskP) (by rw [hsp2, hPst.spn, hsize]; omega) with
    hO | ⟨T, hrunT, hHT, hLT, hmT, hK8, hK7, hpcT, _, hvT⟩
  · exact Or.inl (OvfRun.pre hrun1 hO)
  rw [hsp2] at hLT hvT
  have hT : ∀ h, h < Pst.sp.toNat → Gd h = false →
      (∀ i, i ≤ g.locals → h - h % 2 ≠ slotH Pst.sp i - slotH Pst.sp i % 2) →
      T.mem h = P2.mem h := hLT
  have hGf : ∀ h, base.toNat ≤ h → h < Pst.sp.toNat → Gd h = false := fun h hh hh2 => by
    cases hg : Gd h
    · rfl
    · exact absurd (hlob h hg) (by rw [hPst.spn] at hh2; omega)
  refine Or.inr ⟨T, Steps.pre j1 hrun1 hrunT, ?_, ?_, ?_, ?_, ?_, hmT⟩
  · rw [hpcT]; simp only [endPc]; rw [hcr]
  · split
    · exact (hK2.toA.trans (hK7 (by simpa [Fn.frame] using ‹g.frame.leaf = true›))).mono (by omega)
    · exact (hK2.toA.trans hK8).mono (by omega)
  · intro hlf
    have hsv : savesLink .soft g.frame = true := by simp [savesLink, hlf]
    rw [hsv] at hPmem
    rw [← hPmem]
    have hl2 := hfitF.le
    have hc : ∀ h, Pst.sp.toNat - 2 - (Pst.sp.toNat - 2) % 2 ≤ h → h ≤ Pst.sp.toNat - 2 - (Pst.sp.toNat - 2) % 2 + 1 →
        P2.mem h = Pst.mem h := by
      intro h h1 h2
      rw [hm2]
      exact copiesMem_only _ _ _ h (g.params - 6) (fun i hi1 hi2 => by simp only [slotH]; omega)
    simp only [readWord, linkHalf]
    rw [hT (Pst.sp.toNat - 2 - (Pst.sp.toNat - 2) % 2 + 1) (by omega) (hGf _ (by omega) (by omega))
        (fun i hi => by simp only [slotH]; omega),
      hT (Pst.sp.toNat - 2 - (Pst.sp.toNat - 2) % 2) (by omega) (hGf _ (by omega) (by omega))
        (fun i hi => by simp only [slotH]; omega),
      hc _ (by omega) (by omega), hc _ (by omega) (by omega)]
  · rw [slot_eval hfitF, hvT vR rfl]
  · intro h hh hg
    rw [hT h (by rw [hPst.spn]; omega) hg (fun i hi => by simp only [slotH]; rw [hPst.spn, hsize]; omega)]
    exact hlow2 h (Or.inl hh)

/-- **A function compiled by `Fn.code` meets `FnRun`**, from the locals its frame has at the entry. -/
theorem code_run {f panicAt : Nat} (ih : MSim P prog ks fnAt ar chk need ovf Gd lim f) (hl : lim.toNat < 2 ^ 19)
    (g : Fn) (C : CodeFn P prog ks fnAt panicAt ar Gd lim ovf chk need g) :
    FnRun P prog ks chk need ovf Gd lim (fnAt g.name) g
      (fun s _ e => GdOut Gd lim s ∧
        e = argLocals s.g s.mem (s.sp + BitVec.ofNat 32 g.frame.size) g.frame.size g.params) f := by
  intro s top e m v e1 m1 hpc hq hj ht hra hst hneed hAg hsb hev hstk he hx
  obtain ⟨hlob, rfl⟩ := he
  let F := fnAt g.name
  obtain ⟨cb, hcl, hcf, hcs, hcr, hgcode⟩ := Fn.code_soft' fnAt g F panicAt lim ovf chk
  let cps := cmdCode (copiesCmd g.frame (g.params - 6))
  have hF : Placed prog F (chkCode (chk g.name) g.frame lim ovf g.maxA ++ (prologue .soft g.frame ++
      (cps ++ Stmt.codeL cb (F + chkLen (chk g.name) + (prologue .soft g.frame).length + cps.length) [] g.body) ++
      epilogue .soft g.frame (Operand.loc g.locals).expr)) := by
    rw [← hgcode]; exact C.placed
  have hF6 : Placed prog (F + chkLen (chk g.name)) (prologue .soft g.frame ++
      (cps ++ Stmt.codeL cb (F + chkLen (chk g.name) + (prologue .soft g.frame).length + cps.length) [] g.body) ++
      epilogue .soft g.frame (Operand.loc g.locals).expr) := by
    have := hF.right; rwa [chkCode_length _ _ _ _ g.maxA] at this
  let kneed := if g.frame.leaf then 7 else 8
  have hNA := C.needAt
  -- the frame and its calls, from the need or from the passed check
  have hroomB := fun hfit' => room_body (sp := s.sp) hNA C.fits (fun x hx => ⟨(C.foreign x hx).toH noHid, C.data (List.ne_nil_of_mem hx)⟩) hl hneed hfit'
  rcases funGenC_soft_ok (ks := ks) prog F (s.g linkReg).toNat g.frame
      (cps ++ Stmt.codeL cb (F + chkLen (chk g.name) + (prologue .soft g.frame).length + cps.length) [] g.body)
      (Operand.loc g.locals).expr kneed (by simp only [kneed]; split <;> omega)
      (by simp [Operand.expr, Expr.need])
      (fun hlf => ⟨by simp [kneed, hlf], by simp [Operand.expr, Expr.need]⟩)
      (Nat.min_le_right _ _) lim ovf (chk g.name) hF s hpc hq
      ⟨C.fits, hl⟩ hsb (fun hck => fit_of_room (hneed hck) (hNA.frame hck)) hj ht rfl hra
      (fun mm v' => v' = v ∧ (∀ h, h < s.sp.toNat → Gd h = false → mm h = s.mem h) ∧
        (∀ h, Gd h = true → mm h = m1 h))
      (fun hck Pst hPpc hPsp hPmem hPq hPj hPt => by
        obtain ⟨hroom, hcalls⟩ := hroomB hck
        rcases body_ok_of (ks := ks) ih g C cb F hcl hcf hcs hcr hF6.left.right
            s.sp s.mem s.g hroom hcalls top m m1 hAg hlob hsb hev hstk v e1 hx
            Pst hPpc hPsp (by rw [hPmem, hPsp]) hPq hPj hPt with
          hO | ⟨T, a1, a2, a3, a4, a5, a6, a7⟩
        · exact Or.inl hO
        exact Or.inr ⟨T, v, a1, by rw [a2]; simp only [cps, List.length_append, Nat.add_assoc], a3, fun h => by rw [← hPsp]; exact a4 h,
          by rw [← hPsp]; exact a5, rfl, a6, a7⟩) with
    hO | ⟨m1M, v1, ⟨hv1, hlow, hm1⟩, t, hrun, hpct, hrs, hsp, hm, hv0, hg, ha, hqt, hjt, htt⟩
  · exact Or.inl hO
  subst hv1
  exact Or.inr ⟨t, hrun, hpct, hrs, hsp, hv0, fun h hh hg => by rw [hm]; exact hlow h hh hg, hg, ha, hqt, hjt, htt,
    fun h hg => by rw [hm]; exact hm1 h hg⟩

/-- The same from any locals with the arguments in place, if the result does not depend on the others. -/
theorem code_run_args {f panicAt : Nat} (ih : MSim P prog ks fnAt ar chk need ovf Gd lim f) (hl : lim.toNat < 2 ^ 19)
    (g : Fn) (C : CodeFn P prog ks fnAt panicAt ar Gd lim ovf chk need g) (hI : Indep Gd P g) :
    FnRun P prog ks chk need ovf Gd lim (fnAt g.name) g (Called Gd lim g) f := by
  intro s top e m v e1 m1 hpc hq hj ht hra hst hneed hAg hsb hev hstk he hx
  obtain ⟨hlob, he⟩ := he
  by_cases hroom : chk g.name = true ∨ Room lim s.sp g.frame.size
  case neg =>
    exact absurd (Or.inr (by
      have hck : chk g.name = false := by cases h : chk g.name <;> simp_all
      have := hneed hck; have := C.needAt.frame hck
      exact ⟨by have := (hneed hck).1; omega, hl⟩)) hroom
  have hsz := C.fits
  have hstkA : ∀ i, 6 ≤ i → i < g.params →
      stackH (s.sp + BitVec.ofNat 32 g.frame.size) g.frame.size (i - 6) = s.sp.toNat - 2 * (i - 6 + 1) := by
    intro i _ _
    have h1 := hst.1
    simp only [stackH]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := g.frame.size) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨e1', hx'⟩ := hI f top e
    (argLocals s.g s.mem (s.sp + BitVec.ofNat 32 g.frame.size) g.frame.size g.params) m _ e1 m1 hx (by
      intro i hi
      rw [he i hi]
      simp only [argLocals, entryArg, if_pos hi]
      split
      · rfl
      · rw [hstkA i (by omega) hi])
  exact code_run ih hl g C s top _ m v e1' m1 hpc hq hj ht hra hst hneed hAg hsb hev hstk ⟨hlob, rfl⟩ hx'

/-- **A call of a program function**, by its `FnRun` alone. -/
theorem ms_call {f : Nat} (ih : MSim P prog ks fnAt ar chk need ovf Gd lim f)
    (hsmall : prog.size < 2 ^ 32) (hAr : ∀ g ∈ P, ∀ p, ar g.name = some p → g.params = p)
    (hNA : ∀ g ∈ P, ar g.name ≠ none → Stmt.takesAddrL g.body = false)
    (hFn : ∀ g ∈ P, ar g.name ≠ none → FnRun P prog ks chk need ovf Gd lim (fnAt g.name) g (Called Gd lim g) f) (l : Nat) (name : String) (args : List Operand)
    (rest : List Stmt) : MS P prog ks fnAt ar chk need ovf Gd lim (f + 1) (.call l (.fn name) args :: rest) := by
  intro top e m r e' m' n k c at_ exits s hx hna hok hk hl hfa hn hP hpc hfit hst hcrm hq hj ht hH hAg hlo hsk hev
  simp only [Stmt.okCL, Stmt.okC, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hln, har⟩, hargs⟩, hrest⟩ := hok
  have hstL := hst.2
  dsimp only [execG] at hx
  cases hfind : P.find? (·.name == name) with
  | none => rw [hfind] at hx; simp at hx
  | some g =>
  rw [hfind] at hx
  have hgP : g ∈ P := List.mem_of_find?_eq_some hfind
  have hgn : g.name = name := by simpa using List.find?_some hfind
  cases hp : ar name with
  | none => rw [hp] at har; simp at har
  | some p =>
  rw [hp] at har
  simp only [Bool.and_eq_true, decide_eq_true_eq] at har
  have hpg : g.params = p := hAr g hgP p (by rw [hgn]; exact hp)
  have hpar : g.params ≤ args.length := by rw [hpg]; exact har.1
  have hkp : args.length - 6 ≤ g.params - 6 := by rw [hpg]; rcases har.2 with h | h <;> omega
  let e0 : Nat → Word := fun i => if h : i < args.length then args[i].val e else 0#32
  have hna0 := hNA g hgP (by rw [hgn, hp]; simp)
  simp only [execG_plain hna0] at hx
  cases h1 : execG Gd P f (calleeTop top g.locals (args.length - 6)) g.body e0 m with
  | none => simp only [e0] at h1; rw [h1] at hx; simp at hx
  | some res =>
  obtain ⟨r1, e1, m1⟩ := res
  have h1' := h1; simp only [e0] at h1'; rw [h1'] at hx
  cases r1 with
  | done => simp at hx
  | exit d => simp at hx
  | abort =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hx; exact absurd hx.1.symm hna
  | ret vR =>
  simp only at hx
  -- the code
  let argsE := args.map Operand.expr
  let home : Expr := .frame (slot l)
  let F := fnAt name
  let kk := (argsE.drop 6).length
  have hkk : kk = args.length - 6 := by simp [kk, argsE]
  have hdropE : argsE.drop 6 = (args.drop 6).map Operand.expr := by simp [argsE]
  have htakeE : argsE.take 6 = (args.take 6).map Operand.expr := by simp [argsE]
  have hcode : Stmt.code c at_ exits (.call l (.fn name) args) = callCode .soft at_ F argsE home := by
    simp only [Stmt.code, hl, hfa]; rfl
  have hP' := hP
  rw [codeL_cons, hcode] at hP'
  have hPc : Placed prog at_ (callCode .soft at_ F argsE home) := hP'.left
  -- the stack arguments, above `sp`
  have hdall : (args.drop 6).all (·.ok n) = true := by
    rw [List.all_eq_true] at hargs ⊢; intro x hx; exact hargs x (List.mem_of_mem_drop hx)
  have htall : (args.take 6).all (·.ok n) = true := by
    rw [List.all_eq_true] at hargs ⊢; intro x hx; exact hargs x (List.mem_of_mem_take hx)
  obtain ⟨ms, hms, hmsk, hmsr⟩ := stackMem_ops (N := kk) hfit hev (args.drop 6) 0 s.mem hH hdall
    (by simp [hkk])
  have hmsb : ∀ h, h < s.sp.toNat → ms h = s.mem h := fun h hh => hmsk h (Or.inl hh)
  have hHms : Holds s.sp n e ms := by
    intro i hi
    have hl2 := hfit.le
    rw [← hH i hi]
    simp only [readWord]
    rw [hmsb (slotH s.sp i - slotH s.sp i % 2 + 1) (by simp only [slotH]; omega),
      hmsb (slotH s.sp i - slotH s.sp i % 2) (by simp only [slotH]; omega)]
  let vs := (args.take 6).map (·.val e)
  have hvs : EvalAll s.sp ms (argsE.take 6) vs := by
    rw [htakeE]; exact evalAll_ops hfit hHms (args.take 6) htall
  -- the callee's frame, above the stack arguments
  let base := s.sp + BitVec.ofNat 32 (2 * kk)
  -- the room the caller has for this call
  have hcall : Room lim s.sp (calleeNeed chk need (some g.name) (2 * kk)) :=
    hcrm.head _ _ (by rw [hgn, hkk]; simp [Stmt.callsOf])
  have hcall1 := hcall.1
  have hcallA := le_calleeNeed chk need (some g.name) (2 * kk)
  have hbase : base.toNat = s.sp.toNat + 2 * kk := by
    simp only [base, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := 2 * kk) (by omega), Nat.mod_eq_of_lt (by omega)]
  -- an unchecked callee: its need, from the caller's room
  have hroomU : chk g.name = false → Room lim base (need g.name) := fun hck => by
    have h := hcall.1; simp [calleeNeed, hck] at h
    exact ⟨by rw [hbase]; omega, hstL⟩
  have hc4 : at_ + (passStack (argsE.drop 6).length (argsE.drop 6) 0 ++ passArgs (argsE.take 6) 0 ++
      pushSp (2 * (argsE.drop 6).length)).length + 4 < 2 ^ 32 := by
    have hlt := Placed.lt_size hPc (i := (passStack (argsE.drop 6).length (argsE.drop 6) 0 ++
      passArgs (argsE.take 6) 0 ++ pushSp (2 * (argsE.drop 6).length)).length + 3)
      (by simp [callCode, callOps]; omega)
    omega
  have hneedE : ∀ x ∈ argsE.drop 6, x.need ≤ 2 := by
    intro x hx
    have := List.mem_of_mem_drop hx
    simp only [argsE, List.mem_map] at this
    obtain ⟨a, _, rfl⟩ := this
    exact Operand.expr_need a
  have hrun := hFn g hgP (by rw [hgn, hp]; simp)
  rw [show fnAt g.name = F by simp [F, hgn]] at hrun
  have hs1 : (s.sp + BitVec.ofNat 32 (2 * (argsE.drop 6).length)).toNat < 2 ^ 19 := by
    rw [show (argsE.drop 6).length = kk by omega, hbase]; omega
  have key := callAny_soft_ok (ks := ks) prog at_ F argsE home (by simp [home, Expr.need])
      (fun x hx => by have := hneedE x hx; omega)
      (fun i hi => by
        have hi6 : i < 6 ∧ i < args.length := by
          simp only [argsE, List.length_take, List.length_map] at hi; omega
        have : (argsE.take 6)[i] = args[i].expr := by simp [argsE]
        rw [this]; have := Operand.expr_need args[i]; omega)
      (fun x hx => by have := hneedE x hx; omega)
      ovf hPc s hpc hq hsk hs1 hj ht ms vs ((s.sp <<< 1) - BitVec.ofNat 32 (slot l))
      (fun mm v => v = vR ∧ (∀ h, h < s.sp.toNat → Gd h = false → mm h = s.mem h) ∧
        (∀ h, Gd h = true → mm h = m1 h))
      (by show stackMem s.sp kk (argsE.drop 6) 0 s.mem = some ms; rw [hdropE]; exact hms)
      hvs
  rcases key (by
    intro S hSpc hSq hSj hSt hSsp hSm hra hSl hSg
    have hSsp' : S.sp.toNat = s.sp.toNat + 2 * kk := by rw [hSsp]; exact hbase
    have hSb : S.sp = base := hSsp
    have hlk := (congrArg BitVec.toNat hSl).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hc4))
    rcases hrun S (calleeTop top g.locals (args.length - 6)) e0 m vR e1 m1 hSpc hSq hSj hSt
        (by rw [hlk]; exact hra) ⟨by rw [hSsp']; omega, hstL⟩ (fun hck => by rw [hSb]; exact hroomU hck)
        (fun h hh => by rw [hSm, hmsk h (by have := hlo h hh; omega)]; exact hAg h hh)
        (by rw [hSsp']; have := hsk.1; omega) (by rw [hSsp']; omega) (by rw [hSsp']; omega)
        ⟨fun h hh => by have := hlo h hh; rw [hSsp']; omega, by
          intro i hi
          have hia : i < args.length := by omega
          simp only [e0, entryArg, dif_pos hia]
          split
          · rename_i hi6
            have hne : wr i ≠ linkReg := by
              intro h; have := congrArg Fin.val h; simp [wr, linkReg] at this; omega
            have hwi : ((wr i : G) : Nat) = i := by simp [wr]; omega
            rw [hSg i (by simp [vs]; omega)]
            simp [argRegs, hne, hwi, vs, hia, hi6]
          · rename_i hi6
            have hr := hmsr (i - 6) (by simp; omega)
            rw [hSm, hSsp', show s.sp.toNat + 2 * kk - 2 * (i - 6 + 1) =
              s.sp.toNat + (2 * kk - 2 * (0 + (i - 6) + 1)) by omega, hr]
            simp only [List.getElem_drop]
            congr 2; omega⟩ h1 with
      hO | ⟨t, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩
    · exact Or.inl hO
    refine Or.inr ⟨t.mem, vR, ⟨rfl, fun h hh hg => ?_, b12⟩, t, b1, by rw [b2, hlk], b3, b4, rfl, b5, b7, b8, b9, b10, b11⟩
    rw [b6 h (by rw [hSsp']; omega) hg, hSm]; exact hmsb h hh)
    (fun _ => rfl) with
    hO | ⟨m1M, v1, ⟨hv1, hlow1, hm1⟩, t, hrun, hpct, hmt, hspt, hrst, hqt, hjt, htt, hgt, hat⟩
  · exact Or.inl hO
  -- after the call
  subst hv1
  have hd : ((s.sp <<< 1) - BitVec.ofNat 32 (slot l)).toNat / 2 = slotH s.sp l :=
    frame_half s.sp l hfit.lt (by have := hfit.le; omega)
  have hmt' : t.mem = writeWord m1M (slotH s.sp l) v1 := by rw [hmt]; simp only [storeEffect, hd]
  have hGf : ∀ h, s.sp.toNat < h + 2 * (n + 2) + 2 → h < lim.toNat → Gd h = false := fun h hh hh2 => by
    cases hg : Gd h
    · rfl
    · exact absurd (hlo h hg) (by omega)
  have hHm : Holds s.sp n e m1M := by
    intro i hi
    have hl2 := hfit.le
    rw [← hH i hi]
    simp only [readWord]
    rw [hlow1 (slotH s.sp i - slotH s.sp i % 2 + 1) (by simp only [slotH]; omega)
        (hGf _ (by simp only [slotH]; omega) (by simp only [slotH]; have := hst.1; omega)),
      hlow1 (slotH s.sp i - slotH s.sp i % 2) (by simp only [slotH]; omega)
        (hGf _ (by simp only [slotH]; omega) (by simp only [slotH]; have := hst.1; omega))]
  have hK : KeptA 8 s t := ⟨hspt, hgt, hat, hqt, hjt, htt, hrst⟩
  have hx' : execG Gd P f top rest (setL e l v1) m1 = some (r, e', m') := hx
  exact ms_seq ih (st := .call l (.fn name) args) hrun
    (by rw [hpct, hcode]) (by rw [hmt']; exact Holds.set hfit hHm l hln v1)
    (by
      rw [hmt']
      intro h hh hg hns
      rw [writeWord_other _ _ _ _ (hns l (by omega))]
      exact hlow1 h hh hg)
    hK (fun hc => by simp [Stmt.calls] at hc) hx' hna hrest hk hl hfa hn hP hfit hst (CallRoom.tail hcrm)
    (fun h hg => by
      have := hlo h hg; have := hfit.le; have := hst.1
      rw [hmt', writeWord_other _ _ _ _ (by simp only [slotH]; omega)]
      exact hm1 h hg) hlo hsk hev


/-- **A call of a C routine** (docs/TRANSLATION.md). `execG` lets it through only when its
precondition holds and it reads and writes only in `Gd`; the routine is `FOk` (`CallRoom`), so the
machine hops over its effect (`foreign_steps`). Its meaning on the machine's memory is the one on
`Mir.exec`'s (`SemReads`, the reads are in `Gd`), its writes land in `Gd`, and with a result the
code stores it in the destination's slot. -/
theorem ms_foreign {f : Nat} (ih : MSim P prog ks fnAt ar chk need ovf Gd lim f) (l : Nat)
    (g : Mir.Foreign) (args : List Operand) (rest : List Stmt) :
    MS P prog ks fnAt ar chk need ovf Gd lim (f + 1) (.call l (.foreign g) args :: rest) := by
  intro top e m r e' m' n k c at_ exits s hx hna hok hk hl hfa hn hP hpc hfit hst hcr hq hj ht hH hAg hlo hsk hev
  simp only [Stmt.okCL, Stmt.okC, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hln, hargs⟩, hlen⟩, h6⟩, hpn⟩, hrest⟩ := hok
  rw [execG_foreign] at hx
  generalize hsem : g.sem (args.map (·.val e)) m = vw at hx
  obtain ⟨v, ws⟩ := vw
  split at hx
  case isFalse => simp at hx
  rename_i hcond
  obtain ⟨hws, hpre, hrd⟩ := hcond
  obtain ⟨hFk, hGm⟩ := hcr.headF g (by simp [Stmt.foreignsOf])
  obtain ⟨hSR, hFo⟩ := hFk.plain
  have hvl : (args.map (·.val e)).length = g.kinds.length := by simp [hlen]
  have hpre' : g.pre (args.map (·.val e)) s.mem := hSR.reads.pre _ m s.mem (fun h hh => (hAg h (hrd h hh)).symm) hpre
  have hsem' : g.sem (args.map (·.val e)) s.mem = (v, ws) := by
    rw [← hsem]; exact hSR.reads.sem _ s.mem m hpre' (fun h hh => hAg h (hrd h hh))
  obtain ⟨eff, hk', hEff⟩ := hFo _ hvl s hpre' ⟨fun h hh => hGm h (hrd h hh), fun w hw => hGm _ (List.all_eq_true.mp hws w (by rw [hsem'] at hw; exact hw))⟩
  have hP' := hP
  rw [codeL_cons] at hP'
  have hPc : Placed prog at_
      (callC g.sym (g.kinds.zip (args.map Operand.expr)) (.frame (slot l)) g.result) := hP'.left
  have hpE := evalAll_kinds hfit hH .ptr g.kinds args hargs
  have hiE := evalAll_kinds hfit hH .int g.kinds args hargs
  obtain ⟨t, hrun, hpct, hmt, hKt⟩ := foreign_steps (ks := ks) prog g
    (g.kinds.zip (args.map Operand.expr)) (.frame (slot l)) (by simp [Expr.need]) at_ h6 hPc eff hk'
    s hpc hq hj ht hsk _ _ hpE hiE hpn
    (fun x hx => by have := kinds_need g.kinds args .ptr x hx; omega)
    (fun i hi => by
      have := kinds_need g.kinds args .int _ (List.getElem_mem hi)
      have : i < 6 := by omega
      omega)
    (args.map (·.val e)) _ (fun mm => frame_eval s.sp mm l) hEff
  rw [hsem'] at hmt
  simp only at hmt
  have hsl := hst.1
  have hfl := hfit.le
  -- the guarded region holds no slot half
  have hslot : ∀ h, Gd h = true → ∀ i, i ≤ n → h - h % 2 ≠ slotH s.sp i - slotH s.sp i % 2 := by
    intro h hg i hi heq
    have := hlo h hg
    simp only [slotH] at heq
    omega
  have hAW : ∀ h, Gd h = false → Mir.applyWrites s.mem ws h = s.mem h := fun h hg =>
    applyWrites_other _ _ _ (fun w hw heq => by
      have := List.all_eq_true.mp hws w hw
      rw [heq, hg] at this; exact Bool.noConfusion this)
  have hHW : Holds s.sp n e (Mir.applyWrites s.mem ws) := by
    intro i hi
    rw [← hH i hi]
    simp only [readWord]
    have hg0 : Gd (slotH s.sp i - slotH s.sp i % 2) = false := by
      cases hg : Gd (slotH s.sp i - slotH s.sp i % 2)
      · rfl
      · exact absurd (by omega) (hslot _ hg i (by omega))
    have hg1 : Gd (slotH s.sp i - slotH s.sp i % 2 + 1) = false := by
      cases hg : Gd (slotH s.sp i - slotH s.sp i % 2 + 1)
      · rfl
      · exact absurd (by omega) (hslot _ hg i (by omega))
    rw [hAW _ hg0, hAW _ hg1]
  have hd := frame_half s.sp l hfit.lt (by omega)
  cases hres : g.result with
  | false =>
    rw [hres] at hmt
    simp only [Bool.false_eq_true, if_false] at hmt
    have hput : g.put e l v = e := by simp [Mir.Foreign.put, hres]
    rw [hput] at hx
    refine ms_seq ih hrun hpct (by rw [hmt]; exact hHW) ?_ hKt
      (fun hc => by simp [Stmt.calls] at hc) hx hna hrest hk hl hfa hn hP hfit hst (CallRoom.tail hcr)
      ?_ hlo hsk hev
    · intro h _ hg _; rw [hmt]; exact hAW h hg
    · intro h hg; rw [hmt]; exact applyWrites_congr _ _ _ _ (hAg h hg)
  | true =>
    rw [hres] at hmt
    simp only [if_true] at hmt
    have hput : g.put e l v = setL e l v := by simp [Mir.Foreign.put, hres]
    rw [hput] at hx
    have hmt' : t.mem = writeWord (Mir.applyWrites s.mem ws) (slotH s.sp l) v := by
      rw [hmt, ← hd]; rfl
    refine ms_seq ih hrun hpct (by rw [hmt']; exact Holds.set hfit hHW l hln v) ?_ hKt
      (fun hc => by simp [Stmt.calls] at hc) hx hna hrest hk hl hfa hn hP hfit hst (CallRoom.tail hcr)
      ?_ hlo hsk hev
    · intro h _ hg hns
      rw [hmt', writeWord_other _ _ _ _ (hns l (by omega))]
      exact hAW h hg
    · intro h hg
      rw [hmt', writeWord_other _ _ _ _ (hslot h hg l (by omega))]
      exact applyWrites_congr _ _ _ _ (hAg h hg)

/-- **The statement-level theorem, for given callees**: if the called functions meet `FnRun` below the
fuel, every statement list of the fragment runs on the machine as `execG` says. -/
theorem stmts_of (hsmall : prog.size < 2 ^ 32) (hAr : ∀ g ∈ P, ∀ p, ar g.name = some p → g.params = p)
    (hNA : ∀ g ∈ P, ar g.name ≠ none → Stmt.takesAddrL g.body = false) :
    ∀ f, (∀ f', f' < f → ∀ g ∈ P, ar g.name ≠ none →
      FnRun P prog ks chk need ovf Gd lim (fnAt g.name) g (Called Gd lim g) f') →
    MSim P prog ks fnAt ar chk need ovf Gd lim f := by
  intro f
  induction f with
  | zero => intro _ ss top e m r e' m' n k c at_ exits s hx; simp [execG] at hx
  | succ f ih =>
    intro hFn ss
    have ih := ih fun f' h => hFn f' (by omega)
    cases ss with
    | nil => exact ms_nil
    | cons st rest =>
      cases st with
      | assign l rv => exact ms_assign ih l rv rest
      | store w p v => exact ms_store ih w p v rest
      | call l g args =>
        cases g with
        | fn name => exact ms_call ih hsmall hAr hNA (hFn f (by omega)) l name args rest
        | foreign g => exact ms_foreign ih l g args rest
      | cond o a b => exact ms_cond ih o a b rest
      | block b => exact ms_block ih b rest
      | loop b => exact ms_loop ih b rest
      | exit d => exact ms_exit d rest
      | ret o => exact ms_ret o rest
      | abort => exact ms_abort rest

/-- **A program whose called functions come from any compiler path.** Each is compiled by `Fn.code`, or
its code meets `FnRun` as soon as the called functions do at every smaller fuel. -/
structure Linked (P : Program) (prog : Array Op) (ks : List (String × (St → St))) (fnAt : String → Nat)
    (panicAt : Nat) (ar : String → Option Nat) (Gd : Nat → Bool) (lim : Word) (ovf : Nat)
    (chk : String → Bool) (need : String → Nat) : Prop where
  small : prog.size < 2 ^ 32
  low : lim.toNat < 2 ^ 19
  arity : ∀ g ∈ P, ∀ p, ar g.name = some p → g.params = p
  noAddr : ∀ g ∈ P, ar g.name ≠ none → Stmt.takesAddrL g.body = false
  fn : ∀ g ∈ P, ar g.name ≠ none →
    (CodeFn P prog ks fnAt panicAt ar Gd lim ovf chk need g ∧ Indep Gd P g) ∨
    ∀ f, (∀ f', f' < f → ∀ g' ∈ P, ar g'.name ≠ none →
        FnRun P prog ks chk need ovf Gd lim (fnAt g'.name) g' (Called Gd lim g') f') →
      FnRun P prog ks chk need ovf Gd lim (fnAt g.name) g (Called Gd lim g) f

/-- **Every called function of a linked program does what `execG` says of it**, at every fuel. -/
theorem Linked.runs {panicAt : Nat} (K : Linked P prog ks fnAt panicAt ar Gd lim ovf chk need) :
    ∀ f, ∀ g ∈ P, ar g.name ≠ none →
      FnRun P prog ks chk need ovf Gd lim (fnAt g.name) g (Called Gd lim g) f := by
  intro f
  induction f using Nat.strongRecOn with
  | _ f ih =>
    intro g hg ha
    rcases K.fn g hg ha with ⟨C, hI⟩ | h
    · exact code_run_args (stmts_of K.small K.arity K.noAddr f ih) K.low g C hI
    · exact h f ih

theorem Linked.stmts {panicAt : Nat} (K : Linked P prog ks fnAt panicAt ar Gd lim ovf chk need) (f : Nat) :
    MSim P prog ks fnAt ar chk need ovf Gd lim f := stmts_of K.small K.arity K.noAddr f fun f' _ => K.runs f'

theorem Layout.code {panicAt lo : Nat} (L : Layout P prog fnAt panicAt ar Gd lim ovf chk need lo)
    (hFP : ForeignsOk ks P) (g : Fn) (hg : g ∈ P) : CodeFn P prog ks fnAt panicAt ar Gd lim ovf chk need g :=
  ⟨L.placed g hg, L.ok g hg, L.params g hg, L.needAt g hg, L.fits g hg, hFP g hg, L.data g hg⟩

/-- A program compiled by `Fn.code` alone. -/
theorem Layout.linked {panicAt lo : Nat} (L : Layout P prog fnAt panicAt ar Gd lim ovf chk need lo)
    (hFP : ForeignsOk ks P) (hl : lim.toNat < 2 ^ 19) : Linked P prog ks fnAt panicAt ar Gd lim ovf chk need :=
  ⟨L.small, hl, L.arity, fun g hg _ => noAddr_of_okC (L.ok g hg), fun g hg ha => Or.inl ⟨L.code hFP g hg, L.indep g hg ha⟩⟩

/-- **The statement-level theorem.** For every fuel, every statement list of the fragment runs on
the machine as `Mir.exec` says (`MS`), calls of program functions included. -/
theorem stmts_ok {panicAt lo : Nat} (L : Layout P prog fnAt panicAt ar Gd lim ovf chk need lo)
    (hFP : ForeignsOk ks P) (hl : lim.toNat < 2 ^ 19) :
    ∀ f, MSim P prog ks fnAt ar chk need ovf Gd lim f := (L.linked hFP hl).stmts

/-- **A function of the program, called with the soft linkage** (docs/TRANSLATION.md, layer 3).
`g` and every function it calls are compiled as `L` says; `mv g7, c+4; jmp F; nop; nop` is at
`c`. Its locals start as `argLocals`: the arguments `g0`… for the first six parameters, the
caller's stack words below `sp` for the others (`stackH`), and, above them, whatever its frame
holds. If `Mir.exec` runs its body to `ret v`, the machine run from a quiet state at `c` comes
back to `c + 4` with `v` in `g0`. Memory below `sp` is as before (the callees' frames are above
it), and `sp`, the return stack, `g8`–`g11` and `a12`–`a19` are kept. The
stack has room for `fuel` frames of at most `S` half-words above the callee's. -/
theorem fn_soft_ok {panicAt lo : Nat} (L : Layout P prog fnAt panicAt ar Gd lim ovf chk need lo)
    (hFP : ForeignsOk ks P) (g : Fn) (hgP : g ∈ P)
    (c : Nat) (hC : Placed prog c (callOps .soft c (fnAt g.name))) (hc4 : c + 4 < 2 ^ 32)
    (s : St) (hc : s.pc = c) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (fuel top : Nat) (m : Nat → Half) (v : Word) (e1 : Nat → Word) (m1 : Nat → Half)
    (hst : Room lim s.sp 0) (hneed : chk g.name = false → Room lim s.sp (need g.name))
    (hAg : ∀ h, Gd h = true → s.mem h = m h) (hlo : lo ≤ s.sp.toNat) (hsb : spMax ≤ s.sp.toNat)
    (hev : s.sp.toNat % 2 = 0) (hstk : 2 * (g.params - 6) ≤ s.sp.toNat)
    (hx : execG Gd P fuel top g.body (argLocals s.g s.mem (s.sp + BitVec.ofNat 32 g.frame.size)
      g.frame.size g.params) m = some (.ret v, e1, m1)) :
    OvfRun prog ks ovf s ∨ ∃ t, Steps prog ks s t ∧
      t.pc = c + 4 ∧ t.rs = s.rs ∧ t.sp = s.sp ∧ t.g (wr 0) = v ∧
      (∀ h, h < s.sp.toNat → Gd h = false → t.mem h = s.mem h) ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ (∀ x : A, 12 ≤ x.val → t.a x = s.a x) ∧
      t.Quiet ∧ t.jump = none ∧ t.trap = false ∧ (∀ h, Gd h = true → t.mem h = m1 h) := by
  refine FnRun.called (code_run (stmts_ok (ks := ks) L hFP hst.2 fuel) hst.2 g (L.code hFP g hgP)) c hC hc4 s hc hq hj ht
    top _ m v e1 m1 hst hneed hAg hsb hev hstk
    ⟨fun h hh => by have := L.stack h hh; show h < s.sp.toNat ∨ _; omega, rfl⟩ ?_
  rw [← hx]; congr 1; funext i
  simp only [argLocals]
  split
  · split
    · have hne : wr i ≠ linkReg := by
        intro h; have := congrArg Fin.val h; simp [wr, linkReg] at this; omega
      simp [upd, hne]
    · rfl
  · rfl
end

end Vspa.Backend.Mir
