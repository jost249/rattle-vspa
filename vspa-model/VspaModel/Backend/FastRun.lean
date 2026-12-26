/-
The Lean run of `Scalar.lean` (`run`, `runK`), fast enough for programs that run millions of ops
(Test.lean's big cases: the bit reversal and the line copy against the proved kernels). For the
ISS test only; nothing is proved about it.

It takes the very same `step`, op by op. The state's registers and memory are functions, and
every write puts one more closure around them, so a read costs as many steps as there were
writes. After each op this run puts the same functions back in a flat form: the registers as an
array, the memory as the starting memory under a hash map of the half-words written so far
(`written` says which an op can write; their values are read from the state `step` gave). The
state is thus unchanged as a function, only its representation, and the test checks `runKF`
against `runK` on every whole case where both can run.

A call of a kernel goes on with the kernel's effect, as in `runK`: `sumLo2Eff`, and for
`pf_bitrev_sx` and `pf_copy_sx` the meaning `Mir.bitrev`/`Mir.copy` takes from their contracts,
with the registers the contracts let them change poisoned.
-/
import VspaModel.Backend.Mir

namespace Vspa.Backend.FastRun

open Vspa.Backend

/-- A state, with the memory it started from and the half-words written since. -/
structure FS where
  s : St
  base : Nat → Half
  over : Std.HashMap Nat Half := {}

def FS.init (s : St) : FS := { s, base := s.mem }

/-- The registers as arrays, built once per op. They must be values, not functions: Lean
compiles a definition whose type ends in a function type with that function's argument too
(eta-expanded), so a `flatG g : G → Word` would build its array again on every read, and the
registers of op `n` would cost 12ⁿ reads. -/
@[noinline] def tabulate (n : Nat) (f : Nat → Word) : Array Word := (Array.range n).map f

@[noinline] def tabG (g : G → Word) : Array Word :=
  tabulate 12 fun i => if h : i < 12 then g ⟨i, h⟩ else 0#32

@[noinline] def tabA (a : A → Word) : Array Word :=
  tabulate 20 fun i => if h : i < 20 then a ⟨i, h⟩ else 0#32

/-- The half-words op `op` can write, from the state `s` it reads (`Scalar.exec`). -/
def written (s : St) (op : Op) : List Nat :=
  let word := fun (h : Nat) => [h - h % 2, h - h % 2 + 1]
  match op with
  | .st b off _ => word (s.addr b off)
  | .sth b off _ => [s.addr b off]
  | .stSp k _ => word (s.sp.toNat - k)
  | .stSpUp k _ => word (s.sp.toNat + k)
  | .sthSp k _ => [s.sp.toNat - k]
  | .stSpA k _ => word (s.sp.toNat - k)
  | .stPost b _ _ => word (s.addr b 0)
  | .sthPost b _ _ => [s.addr b 0]
  | .sthx b i _ => [s.idx b i 1]
  | .stx2 b i _ => word (s.idx b i 2)
  | _ => []

/-- `t` in flat form, with the half-words `ws` (address, value) written. The old memory closure
(which holds the map) is dropped before the map changes, so the map is updated in place, not
copied. -/
def FS.flat (base : Nat → Half) (over : Std.HashMap Nat Half) (t : St) (ws : List (Nat × Half)) :
    FS :=
  let ga := tabG t.g
  let aa := tabA t.a
  let t := { t with g := fun i => ga[i.val]!, a := fun i => aa[i.val]!, mem := base }
  let over := ws.foldl (fun o (h, v) => o.insert h v) over
  { base, over, s := { t with mem := fun h => (over.get? h).getD (base h) } }

/-- `run`, op by op, flattening after each. -/
def runF (prog : Array Op) : Nat → FS → FS
  | 0, f => f
  | fuel + 1, f =>
    let s := f.s
    if s.trap then f else
    match prog[s.pc]? with
    | none => f
    | some op =>
      let pend := s.jump
      let s0 := { s with jump := none }
      let t := step s0 op
      let t := match pend with
        | some j => { t with jump := some j }
        | none => t
      let ws := (written s0 op).map fun h => (h, t.mem h)
      let ⟨_, base, over⟩ := f
      runF prog fuel (FS.flat base over (advance t) ws)

/-- The registers a kernel may change, poisoned (as `sumLo2Eff`). -/
def clobber (s : St) (as gs : List Nat) : St :=
  { s with a := fun i => if i.val ∈ as then poison else s.a i,
           g := fun i => if i.val ∈ gs then poison else s.g i,
           flags := (poison, poison) }

/-- `pf_bitrev_sx(a0, a1)` and `pf_copy_sx(a0, a1, g0)`: the state after, and the half-words
written. Their `Foreign` meanings take Rattle byte addresses. -/
def bitrevF (s : St) : St × List (Nat × Half) :=
  let byte := fun (w : Word) => BitVec.ofNat 32 (2 * w.toNat)
  let (_, ws) := Mir.bitrev.sem [byte (s.a 0), byte (s.a 1)] s.mem
  (clobber s Vspa.Proofs.bitrevClobA [], ws)

def copyF (s : St) : St × List (Nat × Half) :=
  let byte := fun (w : Word) => BitVec.ofNat 32 (2 * w.toNat)
  let (_, ws) := Mir.copy.sem [byte (s.a 0), byte (s.a 1), s.g 0] s.mem
  (clobber s [0, 1] [], ws)

/-- `pf_copybits_sx(a0, a1, g0)`. -/
def copybitsF (s : St) : St × List (Nat × Half) :=
  let byte := fun (w : Word) => BitVec.ofNat 32 (2 * w.toNat)
  let (_, ws) := Mir.copybits.sem [byte (s.a 0), byte (s.a 1), s.g 0] s.mem
  (clobber s Vspa.Proofs.copybitsKernel.clobA [], ws)

/-- `pf_add_sx` and `pf_mul_sx(a0, a1, a2, g0)`. -/
def twoF (f : Mir.Foreign) (s : St) : St × List (Nat × Half) :=
  let byte := fun (w : Word) => BitVec.ofNat 32 (2 * w.toNat)
  let (_, ws) := f.sem [byte (s.a 0), byte (s.a 1), byte (s.a 2), s.g 0] s.mem
  (clobber s [0, 1, 2] [], ws)

def kernels : List (String × (St → St × List (Nat × Half))) :=
  [(kernelSym Vspa.Proofs.sumLo2Kernel, fun s => (sumLo2Eff s, [])),
   (kernelSym Vspa.Proofs.bitrevKernel, bitrevF),
   (kernelSym Vspa.Proofs.copyKernel, copyF),
   (kernelSym Vspa.Proofs.copybitsKernel, copybitsF),
   (kernelSym Vspa.Proofs.addKernel, twoF Mir.vecAdd),
   (kernelSym Vspa.Proofs.mulKernel, twoF Mir.vecMul)]

/-- `runK`, fast. A kernel's writes land at once (its effect writes nothing else). -/
def runKF (prog : Array Op) (fuel : Nat) : Nat → FS → FS
  | 0, f => runF prog fuel f
  | n + 1, f =>
    let f := runF prog fuel f
    let t := f.s
    if t.trap then
      match prog[t.pc - 1]? with
      | some (.jsrExt name) =>
        match kernels.lookup name with
        | some eff =>
          if 16 ≤ t.rs.length then f else
          let u := runOps [.nop, .nop] { t with trap := false, jump := none }
          let (u', ws) := eff u
          let ⟨_, base, over⟩ := f
          runKF prog fuel n (FS.flat base over { u' with pc := t.pc + 2 } ws)
        | none => f
      | _ => f
    else f

end Vspa.Backend.FastRun
