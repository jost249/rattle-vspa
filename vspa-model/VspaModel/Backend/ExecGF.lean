/-
`execG`, fast: the guarded interpreter of the translation proof (`TranslationExecG.lean`) on
`execF`'s locals and memory (`Mir.lean`), for the in-bounds test of Test.lean ("in-bounds"):
every load, store and kernel read and write of a case's run stays in the guard `G`, and every
kernel's precondition holds. Step for step `execF` with `execG`'s checks; those of a kernel call
(`pre`, `reads`, Props in `Mir.Foreign`) as `kernelCallOk`, a Bool copy for `pf_sum_lo2_sx`,
`pf_copy_sx`, `pf_copybits_sx`, `pf_bitrev_sx`, `pf_add_sx` and `pf_mul_sx`. (`execG` decides them classically and does not run.)
-/
import VspaModel.Backend.TranslationExecG

namespace Vspa.Backend.Mir

open Vspa.Backend

/-- `Rvalue.evalG` on `execF`'s locals and memory. -/
def Rvalue.evalGF (G : Nat → Bool) (e : FLoc) (m : FMem) (top : Nat) (rv : Rvalue) : Option Word :=
  match rv with
  | .load .bits32 p => if wordOk G ((p.valF e).toNat / 2) then rv.evalF e m top else none
  | .load _ p => if G ((p.valF e).toNat / 2) then rv.evalF e m top else none
  | .elem b i => if wordOk G ((elemAddr (b.valF e) (i.valF e)).toNat / 2) then rv.evalF e m top else none
  | .elemH _ b i => if G ((halfAddr (b.valF e) (i.valF e)).toNat / 2) then rv.evalF e m top else none
  | _ => rv.evalF e m top

/-- `AdPre` (which is also `MuPre`) on byte addresses, and `twoReads` in `G`: the call `(y, x, b, n)` of `pf_add_sx` or `pf_mul_sx`. -/
def twoCallOk (G : Nat → Bool) (y x b n : Nat) : Bool :=
  decide (0 < n) && x / 2 % 64 == 0 && b / 2 % 64 == 0 && y / 2 % 64 == 0 && decide (x / 2 + 64 * (n + 5) < 2 ^ 32) &&
    decide (b / 2 + 64 * (n + 5) < 2 ^ 32) && decide (y / 2 + 64 * (n + 1) < 2 ^ 32) &&
    decide (x / 2 / 2 + 32 * (n + 4) ≤ y / 2 / 2 ∨ y / 2 / 2 + 32 * n ≤ x / 2 / 2) &&
    decide (b / 2 / 2 + 32 * (n + 4) ≤ y / 2 / 2 ∨ y / 2 / 2 + 32 * n ≤ b / 2 / 2) && decide (n ≤ 65536) &&
    y % 2 == 0 && x % 2 == 0 && b % 2 == 0 &&
    (List.range (64 * n)).all (fun j => G (x / 2 + j)) && (List.range (64 * n)).all (fun j => G (b / 2 + j))

/-- `copyPreB`, `sumLo2PreB`, … and the reads `copyReads`, `sumLo2Reads`, … in
`G`, as Bool, for a call of `g` with `vals`; `false` for any other routine (its reads are not
known). -/
def kernelCallOk (G : Nat → Bool) (g : Foreign) (vals : List Word) : Bool :=
  let a (i : Nat) := (vals.getD i 0#32).toNat
  let inG (lo n : Nat) := (List.range n).all fun j => G (lo + j)
  if g.sym == Mir.sumLo2.sym then
    a 0 % 4 == 0 && decide (a 0 / 2 + 64 ≤ 2 ^ 32) && inG (a 0 / 2) 64
  else if g.sym == Mir.copy.sym then
    let X := a 1 / 2; let Y := a 0 / 2; let n := a 2
    decide (0 < n) && X % 64 == 0 && Y % 64 == 0 && decide (X + 64 * (n + 6) < 2 ^ 32) &&
      decide (Y + 64 * (n + 1) < 2 ^ 32) &&
      decide (X / 2 + 32 * (n + 5) ≤ Y / 2 ∨ Y / 2 + 32 * n ≤ X / 2) && decide (n ≤ 65536) &&
      a 0 % 2 == 0 && a 1 % 2 == 0 && inG (a 1 / 2) (64 * n)
  else if g.sym == Mir.copybits.sym then
    let X := a 1 / 2; let Y := a 0 / 2; let n := a 2
    decide (0 < n) && X % 64 == 0 && Y % 64 == 0 && decide (X + 64 * n < 2 ^ 32) && decide (Y + 64 * n < 2 ^ 32) &&
      decide (X / 2 + 32 * n ≤ Y / 2 ∨ Y / 2 + 32 * n ≤ X / 2) && decide (n ≤ 65536) &&
      a 0 % 2 == 0 && a 1 % 2 == 0 && inG (a 1 / 2) (64 * n)
  else if g.sym == Mir.bitrev.sym then
    let A := a 0 / 2; let X := a 1 / 2
    A % 2048 == 0 && decide (A + 2048 + 64 < 2 ^ 32) && X % 64 == 0 && decide (X + 64 * 33 < 2 ^ 32) &&
      decide (X / 2 + 1024 ≤ A / 2 ∨ A / 2 + 1024 ≤ X / 2) && a 0 % 2 == 0 && a 1 % 2 == 0 && inG (a 1 / 2) 2048
  else if g.sym == Mir.vecAdd.sym || g.sym == Mir.vecMul.sym then twoCallOk G (a 0) (a 1) (a 2) (a 3)
  else false

def execGF (G : Nat → Bool) (prog : Program) :
    Nat → Nat → List Stmt → FLoc → FMem → Option (Res × FLoc × FMem)
  | 0, _, _, _, _ => none
  | _ + 1, _, [], e, m => some (.done, e, m)
  | f + 1, top, s :: rest, e, m =>
    match s with
    | .assign l rv => match rv.evalGF G e m top with
      | some v => execGF G prog f top rest (e.set l v) m
      | none => none
    | .store w p v =>
      if storeOk G w (p.valF e) then
        execGF G prog f top rest e (m.write (storeWrites m.view w (p.valF e) (v.valF e)))
      else none
    | .call l (.fn name) args => match prog.find? (·.name == name) with
      | none => none
      | some fn =>
        let e0 : FLoc := (args.map (·.valF e)).toArray
        -- `execG` wants to know that the callee's result does not depend on what its stack arrays held; that is no test of one run
        if Stmt.takesAddrL fn.body then none else
        match execGF G prog f (calleeTop top fn.locals (args.length - 6)) fn.body e0 m with
        | some (.ret v, _, m') => execGF G prog f top rest (e.set l v) m'
        | some (.abort, _, m') => some (.abort, e, m')
        | _ => none
    | .call l (.foreign g) args =>
      let (v, ws) := g.sem (args.map (·.valF e)) m.view
      if ws.all (fun w => G w.1) && kernelCallOk G g (args.map (·.valF e)) then
        execGF G prog f top rest (if g.result then e.set l v else e) (m.write ws)
      else none
    | .cond o a b => match execGF G prog f top (if o.valF e ≠ 0#32 then a else b) e m with
      | some (.done, e', m') => execGF G prog f top rest e' m'
      | r => r
    | .block b => match execGF G prog f top b e m with
      | some (.done, e', m') | some (.exit 0, e', m') => execGF G prog f top rest e' m'
      | some (.exit (d + 1), e', m') => some (.exit d, e', m')
      | r => r
    | .loop b => match execGF G prog f top b e m with
      | some (.done, e', m') | some (.exit 0, e', m') => execGF G prog f top (.loop b :: rest) e' m'
      | some (.exit (d + 1), e', m') => some (.exit d, e', m')
      | r => r
    | .exit d => some (.exit d, e, m)
    | .ret o => some (.ret (o.valF e), e, m)
    | .abort => some (.abort, e, m)

/-- Whether calling `name` with `args` under the guard `G` has a result (`execGF`; a panic is a
result). -/
def runsGF (G : Nat → Bool) (prog : Program) (fuel : Nat) (name : String) (args : List Word)
    (m : Nat → Half) : Bool :=
  (execGF G prog fuel stackTop0 [.call 0 (.fn name) (args.map .const)] #[] ⟨m, {}⟩).isSome

/-- Whether calling `name` has a result at all (`execF`): the in-bounds test asks `execGF` only
where this holds. -/
def runsF (prog : Program) (fuel : Nat) (name : String) (args : List Word) (m : Nat → Half) : Bool :=
  (execF prog fuel stackTop0 [.call 0 (.fn name) (args.map .const)] #[] ⟨m, {}⟩).isSome

/-- Whether a statement list takes a local's address (`addrOf`: a stack array). Such code is
outside the fragment of the translation proof, whose guard holds no frame. -/
partial def Stmt.usesAddrOf : List Stmt → Bool
  | [] => false
  | s :: rest => (match s with
      | .assign _ (.addrOf _) => true
      | .cond _ a b => Stmt.usesAddrOf a || Stmt.usesAddrOf b
      | .block b | .loop b => Stmt.usesAddrOf b
      | _ => false) || Stmt.usesAddrOf rest

/-- Whether a statement list calls a routine other than the kernels `kernelCallOk` knows. -/
partial def Stmt.otherForeign : List Stmt → Bool
  | [] => false
  | s :: rest => (match s with
      | .call _ (.foreign g) _ =>
        !(g.sym == Mir.sumLo2.sym || g.sym == Mir.copy.sym || g.sym == Mir.copybits.sym ||
          g.sym == Mir.bitrev.sym || g.sym == Mir.vecAdd.sym || g.sym == Mir.vecMul.sym)
      | .cond _ a b => Stmt.otherForeign a || Stmt.otherForeign b
      | .block b | .loop b => Stmt.otherForeign b
      | _ => false) || Stmt.otherForeign rest

def Program.otherForeign (prog : Program) : Bool := prog.any (Stmt.otherForeign ·.body)

/-- Whether some function of `prog` takes a local's address. -/
def Program.usesAddrOf (prog : Program) : Bool := prog.any (Stmt.usesAddrOf ·.body)

end Vspa.Backend.Mir
