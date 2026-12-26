/-
The dependence model against the machine: the scalar VCPU of the backend (docs/PACK.md).

`sem` gives every straight-line op of `Backend.Scalar` its footprint: the resources it reads
(`rds`), the ones it may write with their latencies (`wrs`), and what it writes from what it
read (`outs`). The latency is the bundle from which a read sees the write, counted from the
op's own bundle: 1 for a write the next op sees, 2 for `cmp`, 4 for `ld`/`ldh`/`ldh.s`/`mpy`, 7
for `div`/`mod`/`div.s`/`mod.s`.

* `sem_lawful`: the footprint is a `Timed.Sem.Lawful` semantics (writes declared, results
  depend only on declared reads, latencies ≥ 1, one write per resource).
* `exec_eq`: the machine's step of one op is exactly "apply `outs` of what it read": every
  write goes where `wrs` says, with the latency `wrs` says (`St.write` with `L − 1` ops of delay,
  the flags through `flagsP`), and nothing else changes. The one side condition is that the ops
  that read memory or `sp` and write it again (stores, `add sp`) find them as before their
  bundle; the packer's constraints give that (no op reads a resource that an earlier op of its
  own bundle writes).

`Deps.effOf` must name at least these reads and writes with these latencies for the text of
every op; `vspa-isel-test` checks that on every op it emits (`depsCheck`).
-/
import VspaModel.Backend.Scalar
import VspaModel.Pack.Timed

namespace Vspa.Pack.ScalarSound
open Vspa.Backend Vspa.Pack.Timed

/-- Resources of the scalar VCPU. -/
inductive R where
  | g (r : G) | a (r : A) | mem | flags | sp
  deriving DecidableEq, Repr

inductive Val where
  | w (x : Word) | m (f : Nat → Half) | fl (x : Word × FlagY)

def Val.word : Val → Word | .w x => x | _ => 0
def Val.mem : Val → (Nat → Half) | .m f => f | _ => fun _ => 0
def Val.flags : Val → Word × FlagY | .fl x => x | _ => (0, (0 : Word))

/-- A resource's value in a machine state. -/
def get : R → St → Val
  | .g r, s => .w (s.g r)
  | .a r, s => .w (s.a r)
  | .mem, s => .m s.mem
  | .flags, s => .fl s.flags
  | .sp, s => .w s.sp

/-- Ops without control flow (no jump, call, return). -/
def straight : Op → Bool
  | .jmp _ | .jmpc _ _ | .jsr _ | .rts | .jmpR _ | .jsrExt _ | .setLoop _ | .loopEnd _ => false
  | _ => true

def outs : Op → (R → Val) → List (R × Val × Nat)
  | .nop, _ => []
  | .mv d r, rd => [(.g d, .w (rd (.g r)).word, 1)]
  | .mvi d v, _ => [(.g d, .w v, 1)]
  | .alu o d x y, rd => [(.g d, .w (o.eval (rd (.g x)).word (rd (.g y)).word), o.latency + 1)]
  | .alui o d x v, rd => [(.g d, .w (o.eval (rd (.g x)).word v), o.latency + 1)]
  | .not d r, rd => [(.g d, .w (~~~ (rd (.g r)).word), 1)]
  | .cmp x y, rd => [(.flags, .fl ((rd (.g x)).word, (rd (.g y)).word), 2)]
  | .mvc c d r, rd =>
    if c.on (rd .flags).flags.1 (rd .flags).flags.2 then [(.g d, .w (rd (.g r)).word, 1)] else []
  | .toA d r, rd => [(.a d, .w (rd (.g r)).word, 1)]
  | .fromA d r, rd => [(.g d, .w (rd (.a r)).word, 1)]
  | .ld d b off, rd => [(.g d, .w (readWord (rd .mem).mem (((rd (.a b)).word.toNat + off) % 2 ^ 31)), 4)]
  | .ldh d b off, rd =>
    [(.g d, .w (((rd .mem).mem (((rd (.a b)).word.toNat + off) % 2 ^ 31)).setWidth 32), 4)]
  | .st b off r, rd =>
    [(.mem, .m (writeWord (rd .mem).mem (((rd (.a b)).word.toNat + off) % 2 ^ 31) (rd (.g r)).word), 1)]
  | .sth b off r, rd =>
    [(.mem, .m (updMem (rd .mem).mem (((rd (.a b)).word.toNat + off) % 2 ^ 31) ((rd (.g r)).word.setWidth 16)), 1)]
  | .addSp n, rd => [(.sp, .w (cutSp ((rd .sp).word + BitVec.ofNat 32 n)), 1)]
  | .subSp n, rd => [(.sp, .w (cutSp ((rd .sp).word - BitVec.ofNat 32 n)), 1)]
  | .fromSp d, rd => [(.g d, .w (rd .sp).word, 1)]
  | .ldSp d k, rd => [(.g d, .w (readWord (rd .mem).mem ((rd .sp).word.toNat - k)), 4)]
  | .stSp k r, rd =>
    [(.mem, .m (writeWord (rd .mem).mem ((rd .sp).word.toNat - k) (rd (.g r)).word), 1)]
  | .stSpUp k r, rd =>
    [(.mem, .m (writeWord (rd .mem).mem ((rd .sp).word.toNat + k) (rd (.g r)).word), 1)]
  | .mvLabel d t, _ => [(.g d, .w (BitVec.ofNat 32 t), 1)]
  | .cmpLim x _ v off, rd => [(.flags, .fl ((rd (.g x)).word, v - BitVec.ofNat 32 off), 2)]
  | .toSp r, rd => [(.sp, .w (cutSp (rd (.g r)).word), 1)]
  | .cmpi x v, rd => [(.flags, .fl ((rd (.g x)).word, v), 2)]
  | .mvci c d v, rd =>
    if c.on (rd .flags).flags.1 (rd .flags).flags.2 then [(.g d, .w v, 1)] else []
  | .btst x n, rd =>
    [(.flags, .fl ((rd .flags).flags.1, ⟨(rd .flags).flags.2.y, some ((rd (.g x)).word &&& (1#32 <<< n))⟩), 2)]
  | .aluc c o d x y, rd =>
    if c.on (rd .flags).flags.1 (rd .flags).flags.2 then [(.g d, .w (o.alu.eval (rd (.g x)).word (rd (.g y)).word), 1)] else []
  | .aluci c o d x v, rd =>
    if c.on (rd .flags).flags.1 (rd .flags).flags.2 then [(.g d, .w (o.alu.eval (rd (.g x)).word v), 1)] else []
  | .aluT o d v, rd => [(.g d, .w (o.eval (rd (.g d)).word v), o.latency + 1)]
  | .ldhs d b off, rd =>
    [(.g d, .w (((rd .mem).mem (((rd (.a b)).word.toNat + off) % 2 ^ 31)).signExtend 32), 4)]
  | .ldhSp d k, rd => [(.g d, .w (((rd .mem).mem ((rd .sp).word.toNat - k)).setWidth 32), 4)]
  | .ldhsSp d k, rd => [(.g d, .w (((rd .mem).mem ((rd .sp).word.toNat - k)).signExtend 32), 4)]
  | .sthSp k r, rd =>
    [(.mem, .m (updMem (rd .mem).mem ((rd .sp).word.toNat - k) ((rd (.g r)).word.setWidth 16)), 1)]
  | .stSpA k r, rd =>
    [(.mem, .m (writeWord (rd .mem).mem ((rd .sp).word.toNat - k) (rd (.a r)).word), 1)]
  | .mvA d r, rd => [(.a d, .w (rd (.a r)).word, 1)]
  | .mvSym d _ v, _ => [(.g d, .w v, 1)]
  | .mvSymA d _ v, _ => [(.a d, .w v, 1)]
  | .ldPost d b k, rd => [(.g d, .w (readWord (rd .mem).mem (((rd (.a b)).word.toNat + 0) % 2 ^ 31)), 4),
      (.a b, .w (stepA (rd (.a b)).word k), 1)]
  | .ldhPost d b k, rd => [(.g d, .w (((rd .mem).mem (((rd (.a b)).word.toNat + 0) % 2 ^ 31)).setWidth 32), 4),
      (.a b, .w (stepA (rd (.a b)).word k), 1)]
  | .ldhsPost d b k, rd => [(.g d, .w (((rd .mem).mem (((rd (.a b)).word.toNat + 0) % 2 ^ 31)).signExtend 32), 4),
      (.a b, .w (stepA (rd (.a b)).word k), 1)]
  | .stPost b k r, rd =>
    [(.mem, .m (writeWord (rd .mem).mem (((rd (.a b)).word.toNat + 0) % 2 ^ 31) (rd (.g r)).word), 1),
     (.a b, .w (stepA (rd (.a b)).word k), 1)]
  | .sthPost b k r, rd =>
    [(.mem, .m (updMem (rd .mem).mem (((rd (.a b)).word.toNat + 0) % 2 ^ 31) ((rd (.g r)).word.setWidth 16)), 1),
     (.a b, .w (stepA (rd (.a b)).word k), 1)]
  | .ldx d b i, rd => [(.g d, .w (readWord (rd .mem).mem (((rd (.a b)).word.toNat + 1 * (rd (.g i)).word.toNat) % 2 ^ 31)), 4)]
  | .ldx2 d b i, rd => [(.g d, .w (readWord (rd .mem).mem (((rd (.a b)).word.toNat + 2 * (rd (.g i)).word.toNat) % 2 ^ 31)), 4)]
  | .ldhx d b i, rd => [(.g d, .w (((rd .mem).mem (((rd (.a b)).word.toNat + 1 * (rd (.g i)).word.toNat) % 2 ^ 31)).setWidth 32), 4)]
  | .ldhsx d b i, rd => [(.g d, .w (((rd .mem).mem (((rd (.a b)).word.toNat + 1 * (rd (.g i)).word.toNat) % 2 ^ 31)).signExtend 32), 4)]
  | .sthx b i r, rd =>
    [(.mem, .m (updMem (rd .mem).mem (((rd (.a b)).word.toNat + 1 * (rd (.g i)).word.toNat) % 2 ^ 31) ((rd (.g r)).word.setWidth 16)), 1)]
  | .stx2 b i r, rd =>
    [(.mem, .m (writeWord (rd .mem).mem (((rd (.a b)).word.toNat + 2 * (rd (.g i)).word.toNat) % 2 ^ 31) (rd (.g r)).word), 1)]
  | _, _ => []

def rds : Op → List R
  | .mv _ r => [.g r]
  | .alu _ _ x y => [.g x, .g y]
  | .alui _ _ x _ => [.g x]
  | .not _ r => [.g r]
  | .cmp x y => [.g x, .g y]
  | .mvc _ _ r => [.flags, .g r]
  | .toA _ r => [.g r]
  | .fromA _ r => [.a r]
  | .ld _ b _ => [.mem, .a b]
  | .ldh _ b _ => [.mem, .a b]
  | .st b _ r => [.mem, .a b, .g r]
  | .sth b _ r => [.mem, .a b, .g r]
  | .addSp _ => [.sp]
  | .subSp _ => [.sp]
  | .fromSp _ => [.sp]
  | .ldSp _ _ => [.mem, .sp]
  | .stSp _ r => [.mem, .sp, .g r]
  | .stSpUp _ r => [.mem, .sp, .g r]
  | .cmpLim x _ _ _ => [.g x]
  | .toSp r => [.g r]
  | .cmpi x _ => [.g x]
  | .mvci _ _ _ => [.flags]
  | .btst x _ => [.flags, .g x]
  | .aluc _ _ _ x y => [.flags, .g x, .g y]
  | .aluci _ _ _ x _ => [.flags, .g x]
  | .aluT _ d _ => [.g d]
  | .ldhs _ b _ => [.mem, .a b]
  | .ldhSp _ _ | .ldhsSp _ _ => [.mem, .sp]
  | .sthSp _ r => [.mem, .sp, .g r]
  | .stSpA _ r => [.mem, .sp, .a r]
  | .mvA _ r => [.a r]
  | .ldPost _ b _ | .ldhPost _ b _ | .ldhsPost _ b _ => [.mem, .a b]
  | .stPost b _ r | .sthPost b _ r => [.mem, .a b, .g r]
  | .ldx _ b i | .ldx2 _ b i | .ldhx _ b i | .ldhsx _ b i => [.mem, .a b, .g i]
  | .sthx b i r | .stx2 b i r => [.mem, .a b, .g i, .g r]
  | _ => []

def wrs : Op → List (R × Nat)
  | .mv d _ | .mvi d _ | .not d _ | .mvc _ d _ | .fromA d _ | .fromSp d | .mvLabel d _
  | .mvci _ d _ | .aluc _ _ d _ _ | .aluci _ _ d _ _ | .mvSym d _ _ => [(.g d, 1)]
  | .alu o d _ _ | .alui o d _ _ | .aluT o d _ => [(.g d, o.latency + 1)]
  | .cmp _ _ | .cmpLim _ _ _ _ | .cmpi _ _ | .btst _ _ => [(.flags, 2)]
  | .toA d _ | .mvA d _ | .mvSymA d _ _ => [(.a d, 1)]
  | .ld d _ _ | .ldh d _ _ | .ldSp d _ | .ldhs d _ _ | .ldhSp d _ | .ldhsSp d _
  | .ldx d _ _ | .ldx2 d _ _ | .ldhx d _ _ | .ldhsx d _ _ => [(.g d, 4)]
  | .sthx _ _ _ | .stx2 _ _ _ | .st _ _ _ | .sth _ _ _ | .stSp _ _ | .stSpUp _ _ | .sthSp _ _ | .stSpA _ _ => [(.mem, 1)]
  | .addSp _ | .subSp _ | .toSp _ => [(.sp, 1)]
  | .ldPost d b _ | .ldhPost d b _ | .ldhsPost d b _ => [(.g d, 4), (.a b, 1)]
  | .stPost b _ _ | .sthPost b _ _ => [(.mem, 1), (.a b, 1)]
  | _ => []

/-- What an op reads with every write before it: `btst` leaves the carry and the overflow of the last `cmp`, also of one whose flags nobody sees yet. -/
def now : Op → List R
  | .btst _ _ => [.flags]
  | _ => []

def sem : Sem Op R Val := { outs, rds, wrs, now }

theorem sem_lawful : sem.Lawful where
  outs_wrs := by
    intro op rd e he
    cases op <;> simp only [sem, outs, wrs, List.mem_cons, List.not_mem_nil, or_false] at he ⊢ <;>
      (try split at he) <;> (try rcases he with rfl | rfl) <;> simp_all
  outs_rds := by
    intro op rd rd' h
    cases op <;> simp only [sem, rds, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h <;> simp only [sem, outs] <;> simp_all
  lat_pos := by
    intro op r L h
    cases op <;> simp only [sem, wrs, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at h <;> (try rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩) <;> omega
  outs_nodup := by
    intro op rd
    cases op <;> simp only [sem, outs] <;> (try split) <;> simp

/-! ## The machine step is the footprint -/

/-- One write onto the machine state, with its latency: a register write `L − 1` ops in flight
(`St.write`), the flags through `flagsP` (one op in flight: latency 2), the rest at once. -/
def put (t : St) : R × Val × Nat → St
  | (.g d, v, L) => t.write d v.word (L - 1)
  | (.a d, v, _) => { t with a := upd t.a d v.word }
  | (.mem, v, _) => { t with mem := v.mem }
  | (.flags, v, _) => { t with flagsP := some (v.flags.1, v.flags.2, 1) }
  | (.sp, v, _) => { t with sp := v.word }

def putAll (t : St) (es : List (R × Val × Nat)) : St := es.foldl put t

/-- **The step of one op is its footprint.** `exec s t op` (read `s`, write onto `t`) puts the
writes `outs` computes from the values `s` holds, and changes nothing else. -/
theorem exec_eq (s t : St) (op : Op) (hs : straight op = true)
    (hmem : R.mem ∈ rds op → t.mem = s.mem) (hsp : R.sp ∈ rds op → t.sp = s.sp)
    (hfl : R.flags ∈ now op → t.flags = s.flags) :
    exec s t op = putAll t (outs op (fun r => get r s)) := by
  cases op
  case addSp n =>
    have h := hsp (by simp [rds])
    simp only [exec, outs, putAll, put, get, Val.word, List.foldl_cons, List.foldl_nil, h]
  case subSp n =>
    have h := hsp (by simp [rds])
    simp only [exec, outs, putAll, put, get, Val.word, List.foldl_cons, List.foldl_nil, h]
  case btst x n =>
    have h := hfl (by simp [now])
    simp only [exec, outs, putAll, put, get, Val.word, Val.flags, List.foldl_cons, List.foldl_nil, h]
  case mvc c d r =>
    by_cases h : c.on s.flags.1 s.flags.2 = true <;>
      simp [exec, outs, putAll, get, Val.flags, h, List.foldl_cons, put, Val.word]
  case mvci c d v =>
    by_cases h : c.on s.flags.1 s.flags.2 = true <;>
      simp [exec, outs, putAll, get, Val.flags, h, List.foldl_cons, put, Val.word]
  case aluc c o d x y =>
    by_cases h : c.on s.flags.1 s.flags.2 = true <;>
      simp [exec, outs, putAll, get, Val.flags, h, List.foldl_cons, put, Val.word]
  case aluci c o d x v =>
    by_cases h : c.on s.flags.1 s.flags.2 = true <;>
      simp [exec, outs, putAll, get, Val.flags, h, List.foldl_cons, put, Val.word]
  all_goals (simp only [straight] at hs; try contradiction)
  all_goals
    simp only [rds, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, or_true,
      forall_const] at hmem hsp
    simp only [exec, outs, putAll, put, get, Val.word, Val.mem, Val.flags, List.foldl_cons,
      List.foldl_nil, St.addr, St.idx, Nat.add_sub_cancel, St.write_a]
    try rw [hmem]

end Vspa.Pack.ScalarSound
