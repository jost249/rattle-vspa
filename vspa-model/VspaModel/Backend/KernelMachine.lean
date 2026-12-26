/-
The joint run: Rattle's scalar code and the kernels' own machine runs (docs/PROOFS.md, "The
kernels in the run").

`Steps prog ks` (`Steps.lean`) goes on over a kernel call with a function of the scalar state, and
the theorems about `bk3_fib` take for it the functions of `knownKernels`, which put a fixed value
into every register the kernel may change. A real kernel leaves there what its run leaves, and that
depends on AU state the scalar model does not have.

`StepsM` runs both machines. A scalar op steps the scalar state `s`; the kernel machine's state `m`
gets the registers and the written word of `s`, and is one bundle older (`tick`, a `Gap` of one
bundle); a scalar load also brings its line to the vector load data register. A call of a kernel is `Machine.run` of its text on `m`. Nothing is assumed about the
kernel's effect: it is what the machine model computes.

`steps_machine`: what is proved for every choice of the kernels' effects that meets their contracts
holds for this run. The choice of the effects is `Oracle.joint_of_all`.
-/
import VspaModel.Backend.Oracle
import VspaModel.Backend.FullKernel
import VspaModel.Backend.Steps
import VspaModel.Backend.KernelSteps
import VspaModel.Backend.CopybitsCall
import VspaModel.Backend.VecCall
import VspaModel.Proofs.Chain
import VspaModel.Proofs.SumLo2Rest
import VspaModel.Proofs.BitrevRest

namespace Vspa.Backend

open Vspa.Proofs

abbrev MSt := Vspa.Machine.St

/-! ## One scalar op on both machines -/

/-- The word address an op writes, and whether it writes the whole word. -/
def Op.writes (s : St) : Op → Option (Nat × Bool)
  | .st b off _ => some (s.addr b off / 2, true)
  | .sth b off _ => some (s.addr b off / 2, false)
  | .stSp k _ => some ((s.sp.toNat - k) / 2, true)
  | .stSpUp k _ => some ((s.sp.toNat + k) / 2, true)
  | .stSpA k _ => some ((s.sp.toNat - k) / 2, true)
  | .sthSp k _ => some ((s.sp.toNat - k) / 2, false)
  | .stPost b _ _ => some (s.addr b 0 / 2, true)
  | .sthPost b _ _ => some (s.addr b 0 / 2, false)
  | .sthx b i _ => some (s.idx b i 1 / 2, false)
  | .stx2 b i _ => some (s.idx b i 2 / 2, true)
  | _ => none

/-- The registers of the scalar state `s` in the kernel machine. -/
def withRegs (s : St) (m : MSt) : MSt := { m with a := Array.ofFn s.a, g := Array.ofFn s.g }

/-- The word at `w` as in the scalar state. A half-word write leaves an unknown word unknown. -/
def withWord (s : St) : Option (Nat × Bool) → MSt → MSt
  | none, m => m
  | some (w, full), m =>
    { m with dmem := m.dmem.insert w (readWord s.mem (2 * w)),
             dmemU := if full then m.dmemU.erase w else
               if m.memWordU w then m.dmemU.insert w else m.dmemU }

/-- The half-word address an op loads from. -/
def Op.loads (s : St) : Op → Option Nat
  | .ld _ b off | .ldh _ b off | .ldhs _ b off => some (s.addr b off)
  | .ldSp _ k | .ldhSp _ k | .ldhsSp _ k => some (s.sp.toNat - k)
  | .ldPost _ b _ | .ldhPost _ b _ | .ldhsPost _ b _ => some (s.addr b 0)
  | .ldx _ b i | .ldhx _ b i | .ldhsx _ b i => some (s.idx b i 1)
  | .ldx2 _ b i => some (s.idx b i 2)
  | _ => none

/-- What a scalar load puts in flight for the vector load data register: the whole line of the
address, and its offset (`Machine.phaseMem`, docs/RULES.md T3-scalar-ld-data). -/
def ldLine (m : MSt) : Option Nat → List Vspa.Machine.Landing
  | none => []
  | some ha => [⟨3, (m.memLine ha).1, ha % Vspa.Machine.lineHalves, (m.memLine ha).2⟩]

/-- One bundle older, as in `Machine.step`: loads that are due land, a new one goes in flight,
everything ages. -/
def older (ld : Option Nat) (m : MSt) : MSt :=
  Vspa.Machine.age { Vspa.Machine.landData m with
    k := m.k + 1, vHist := m.vHist.push m.vPrec,
    inflight := (Vspa.Machine.landData m).inflight ++ ldLine m ld }

/-- `older` written out, for the loads `i` in flight and the data register `d` it leaves. -/
def olderW (m : MSt) (i : List Vspa.Machine.Landing) (d : Option Vspa.Machine.Landing) : MSt :=
  { m with k := m.k + 1, vHist := m.vHist.push m.vPrec, dataReg := d
           snaps := m.snaps.map (·.map fun sn => { sn with age := sn.age + 1 })
           ops := m.ops.map fun o => { o with age := o.age + 1 }
           inflight := i.map fun l => { l with due := l.due - 1 }
           sload := m.sload.map fun (d, dn, v) => (d - 1, dn, v)
           nco := m.nco.age }

theorem older_eq (ld : Option Nat) (m : MSt) :
    ∃ d, older ld m = olderW m (m.inflight.filter (fun l => !(l.due == 0)) ++ ldLine m ld) d := by
  unfold older Vspa.Machine.landData
  rw [List.partition_eq_filter_filter]
  exact ⟨_, rfl⟩

/-- The kernel machine over one bundle with the scalar op `op`, which takes the scalar state from
`s` to `s'`: registers and the written word follow `s'`, everything else is one
bundle older; behind a scalar load its line is in flight. -/
def tick (op : Op) (s s' : St) (m : MSt) : MSt := withWord s' (op.writes s) (withRegs s' (older (op.loads s) m))

theorem ofFn_get {n : Nat} (f : Fin n → Word) (i : Nat) :
    (Array.ofFn f)[i]! = if h : i < n then f ⟨i, h⟩ else 0#32 := by
  by_cases h : i < n
  · rw [dif_pos h, getElem!_pos _ _ (by simpa using h)]; simp
  · rw [dif_neg h, getElem!_neg _ _ (by simpa using h)]; rfl

theorem stands_iff (m : MSt) (s : St) : Stands m s ↔
    (∀ i, m.a[i]! = if h : i < 20 then s.a ⟨i, h⟩ else 0#32) ∧
    (∀ i, m.g[i]! = if h : i < 12 then s.g ⟨i, h⟩ else 0#32) ∧
    ∀ w, m.memWord w = readWord s.mem (2 * w) := by
  constructor
  · intro h
    unfold Stands at h
    exact ⟨fun i => congrFun (congrArg View.a h) i, fun i => congrFun (congrArg View.g h) i,
      fun w => congrFun (congrArg View.mem h) w⟩
  · rintro ⟨h1, h2, h3⟩
    show (⟨fun i => m.a[i]!, fun i => m.g[i]!, m.memWord, fun _ => false⟩ : View) = ⟨_, _, _, _⟩
    rw [funext h1, funext h2, funext h3]

theorem withWord_eq (s : St) (o : Option (Nat × Bool)) (m : MSt) : withWord s o m =
    { m with dmem := (withWord s o m).dmem, dmemU := (withWord s o m).dmemU } := by
  match o with
  | none => rfl
  | some (_, _) => rfl

section
variable (s : St) (m : MSt) (i : List Vspa.Machine.Landing) (d : Option Vspa.Machine.Landing)

theorem older_dmem : (withRegs s (olderW m i d)).dmem = m.dmem := by
  dsimp only [withRegs, olderW]
theorem older_dmemU : (withRegs s (olderW m i d)).dmemU = m.dmemU := by
  dsimp only [withRegs, olderW]

theorem older_mem (w : Nat) : (withRegs s (olderW m i d)).memWord w = m.memWord w := by
  unfold Vspa.Machine.St.memWord; rw [older_dmem]
end

theorem withWord_mem (s : St) (o : Option (Nat × Bool)) (m : MSt) (w : Nat) :
    (withWord s o m).memWord w = if o.map (·.1) = some w then readWord s.mem (2 * w) else m.memWord w := by
  match o with
  | none => simp [withWord]
  | some (x, b) =>
    show (m.dmem.insert x _).getD w 0#32 = _
    rw [Std.HashMap.getD_insert]
    by_cases e : x = w
    · subst e; simp
    · simp [e]; rfl

theorem withWord_memU (s : St) (o : Option (Nat × Bool)) (m : MSt) (w : Nat)
    (hw : o.map (·.1) ≠ some w) : (withWord s o m).memWordU w = m.memWordU w := by
  match o with
  | none => rfl
  | some (x, b) =>
    have hne : x ≠ w := fun h => hw (by rw [h]; rfl)
    have h1 : (m.dmem.insert x (readWord s.mem (2 * x))).contains w = m.dmem.contains w := by
      rw [Std.HashMap.contains_insert]; simp [hne]
    have h2 : (if b = true then m.dmemU.erase x else if m.memWordU x then m.dmemU.insert x
        else m.dmemU).contains w = m.dmemU.contains w := by
      split
      · rw [Std.HashSet.contains_erase]; simp [hne]
      · split
        · rw [Std.HashSet.contains_insert]; simp [hne]
        · rfl
    show (!(m.dmem.insert x (readWord s.mem (2 * x))).contains w || (if b = true then m.dmemU.erase x
      else if m.memWordU x then m.dmemU.insert x else m.dmemU).contains w) = _
    rw [h1, h2]; rfl

/-- What a scalar op leaves in memory outside the word it writes. -/
theorem op_mem (s : St) (op : Op) (w : Nat) (h : (op.writes s).map (·.1) ≠ some w) :
    readWord (step s op).mem (2 * w) = readWord s.mem (2 * w) := by
  have hw : ∀ (d : G) (v : Word) (n : Nat), ((age s).write d v n).mem = s.mem := by
    intro d v n; unfold St.write; split <;> rfl
  cases op with
  | st b off r =>
    simp only [Op.writes, Option.map_some, ne_eq, Option.some.injEq] at h
    exact Mir.readWord_writeWord_ne _ _ _ _ (by omega)
  | stSp k r =>
    simp only [Op.writes, Option.map_some, ne_eq, Option.some.injEq] at h
    exact Mir.readWord_writeWord_ne _ _ _ _ (by omega)
  | stSpUp k r =>
    simp only [Op.writes, Option.map_some, ne_eq, Option.some.injEq] at h
    exact Mir.readWord_writeWord_ne _ _ _ _ (by omega)
  | stSpA k r =>
    simp only [Op.writes, Option.map_some, ne_eq, Option.some.injEq] at h
    exact Mir.readWord_writeWord_ne _ _ _ _ (by omega)
  | stPost b k r =>
    simp only [Op.writes, Option.map_some, ne_eq, Option.some.injEq] at h
    exact Mir.readWord_writeWord_ne _ _ _ _ (by omega)
  | sthSp k r =>
    simp only [Op.writes, Option.map_some, ne_eq, Option.some.injEq] at h
    show readWord (updMem s.mem (s.sp.toNat - k) _) (2 * w) = _
    simp only [readWord, updMem]
    rw [if_neg (by omega), if_neg (by omega)]
  | sthPost b k r =>
    simp only [Op.writes, Option.map_some, ne_eq, Option.some.injEq] at h
    show readWord (updMem s.mem (s.addr b 0) _) (2 * w) = _
    simp only [readWord, updMem]
    rw [if_neg (by omega), if_neg (by omega)]
  | stx2 b i r =>
    simp only [Op.writes, Option.map_some, ne_eq, Option.some.injEq] at h
    exact Mir.readWord_writeWord_ne _ _ _ _ (by omega)
  | sthx b i r =>
    simp only [Op.writes, Option.map_some, ne_eq, Option.some.injEq] at h
    show readWord (updMem s.mem (s.idx b i 1) _) (2 * w) = _
    simp only [readWord, updMem]
    rw [if_neg (by omega), if_neg (by omega)]
  | sth b off r =>
    simp only [Op.writes, Option.map_some, ne_eq, Option.some.injEq] at h
    show readWord (updMem s.mem (s.addr b off) _) (2 * w) = _
    simp only [readWord, updMem]
    rw [if_neg (by omega), if_neg (by omega)]
  | mvc c d r => simp only [step, exec]; split <;> first | rw [hw] | rfl
  | mvci c d v => simp only [step, exec]; split <;> first | rw [hw] | rfl
  | aluc c o d x y => simp only [step, exec]; split <;> first | rw [hw] | rfl
  | aluci c o d x v => simp only [step, exec]; split <;> first | rw [hw] | rfl
  | jmpc c t => simp only [step, exec]; split <;> rfl
  | jsr t => simp only [step, exec]; split <;> rfl
  | rts => simp only [step, exec]; split <;> rfl
  | setLoop r => simp only [step, exec]; split <;> rfl
  | loopEnd t => simp only [step, exec]; repeat' split
                 all_goals rfl
  | _ => simp only [step, exec] <;> first | rw [hw] | rfl

/-- What the kernel machine must be at any point between the kernels: it shows the scalar state,
its control state is at rest, and its AU state is one a routine may start from. A line may be in
flight behind a scalar load, and then the load's own result is, too: the scalar state is not quiet.
So at a kernel's entry nothing is in flight (`Inv.entry`). -/
structure Inv (s : St) (m : MSt) : Prop where
  stands : Stands m s
  fresh : Fresh { m with inflight := [] }
  ready : AuReady m
  flying : ∀ l ∈ m.inflight, ∃ p ∈ s.pending, l.due + 1 ≤ p.2.2

theorem Inv.entry {s : St} {m : MSt} (h : Inv s m) (hq : s.Quiet) : Fresh m := by
  have F := h.fresh
  have e : m.inflight = [] := by
    cases hi : m.inflight with
    | nil => rfl
    | cons l r =>
      obtain ⟨p, hp, -⟩ := h.flying l (by rw [hi]; exact List.mem_cons_self ..)
      rw [hq.1] at hp; cases hp
  exact ⟨F.a_size, F.g_size, F.snaps_size, F.halted, F.jump, F.loops, F.sload, e, F.fault, F.vra_size, F.vraU_size⟩

/-- At a point where nothing is in flight. -/
theorem Inv.mk' {s : St} {m : MSt} (h1 : Stands m s) (h2 : Fresh m) (h3 : AuReady m) : Inv s m :=
  ⟨h1, ⟨h2.a_size, h2.g_size, h2.snaps_size, h2.halted, h2.jump, h2.loops, h2.sload, rfl, h2.fault, h2.vra_size,
    h2.vraU_size⟩, h3, fun l hl => by rw [h2.inflight] at hl; cases hl⟩

theorem Inv.congr {s t : St} {m : MSt} (h : Inv s m) (ha : t.a = s.a) (hg : t.g = s.g)
    (hm : t.mem = s.mem) (hp : t.pending = s.pending) : Inv t m := by
  refine ⟨?_, h.fresh, h.ready, by rw [hp]; exact h.flying⟩
  rw [stands_iff, ha, hg, hm]; exact (stands_iff _ _).mp h.stands

/-- `tick` is a scalar gap of one bundle: the kernels' theorems about what may come between two
of them apply to it. -/
theorem tick_gap (op : Op) (s s' : St) (m : MSt) :
    Gap (fun w => (op.writes s).map (·.1) = some w) 1 m (tick op s s' m) := by
  obtain ⟨d, hd⟩ := older_eq (op.loads s) m
  constructor
  case mem => intro w hw; unfold tick; rw [hd]; rw [withWord_mem, if_neg hw]; exact older_mem _ _ _ _ _
  case memU =>
    intro w hw; unfold tick; rw [hd]; rw [withWord_memU _ _ _ _ hw]
    unfold Vspa.Machine.St.memWordU; rw [older_dmem, older_dmemU]
  case nco => unfold tick; rw [hd]; rw [withWord_eq]; dsimp only [withRegs, olderW, ncoAgeN]
  all_goals (unfold tick; rw [hd]; rw [withWord_eq]; dsimp only [withRegs, olderW])

/-- A register write in flight stays there until it is due, and a load's goes in flight. -/
theorem op_pending (s : St) (op : Op) :
    (∀ p ∈ s.pending, 2 ≤ p.2.2 → (p.1, p.2.1, p.2.2 - 1) ∈ (step s op).pending) ∧
      (∀ a, op.loads s = some a → ∃ p ∈ (step s op).pending, p.2.2 = 3) := by
  have ha : ∀ p ∈ s.pending, 2 ≤ p.2.2 → (p.1, p.2.1, p.2.2 - 1) ∈ (age s).pending := by
    intro p hp h2
    show _ ∈ (s.pending.filter _).map _
    exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true (show 1 < p.2.2 by omega)⟩, rfl⟩
  have hw : ∀ d v n x, x ∈ (age s).pending → x ∈ ((age s).write d v n).pending := by
    intro d v n x hx; unfold St.write; split
    · exact hx
    · exact List.mem_append_left _ hx
  have h3 : ∀ d v, ∃ p ∈ ((age s).write d v 3).pending, p.2.2 = 3 := by
    intro d v; exact ⟨(d, v, 3), List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
  refine ⟨fun p hp h2 => ?_, fun a hl => ?_⟩
  · have h := ha p hp h2
    cases op <;> simp only [step, exec] <;> (repeat' split) <;> first | exact h | exact hw _ _ _ _ h
  · cases op <;> first | exact h3 _ _ | cases hl

theorem tick_inv {s s' : St} {m : MSt} (op : Op) (h : Inv s m) (ha : s'.a = (step s op).a)
    (hg : s'.g = (step s op).g) (hm : s'.mem = (step s op).mem)
    (hp : s'.pending = (step s op).pending) : Inv s' (tick op s s' m) := by
  have F := h.fresh
  obtain ⟨d, hd⟩ := older_eq (op.loads s) m
  refine ⟨?_, ?_, (tick_gap op s s' m).ready h.ready, ?_⟩
  · rw [stands_iff]
    refine ⟨fun i => ?_, fun i => ?_, fun w => ?_⟩
    · unfold tick; rw [hd]; rw [withWord_eq]; dsimp only [withRegs]; exact ofFn_get _ _
    · unfold tick; rw [hd]; rw [withWord_eq]; dsimp only [withRegs]; exact ofFn_get _ _
    · unfold tick; rw [hd]
      rw [withWord_mem]
      split
      · rfl
      · next hw => rw [hm, op_mem s op w hw]; rw [older_mem]; exact ((stands_iff _ _).mp h.stands).2.2 w
  · unfold tick; rw [hd]; rw [withWord_eq]
    dsimp only [withRegs, olderW]
    exact { a_size := by simp, g_size := by simp,
            snaps_size := by simp [F.snaps_size],
            halted := F.halted, jump := F.jump, loops := F.loops,
            sload := by show List.map _ m.sload = []; rw [F.sload]; rfl,
            inflight := rfl,
            fault := F.fault, vra_size := F.vra_size, vraU_size := F.vraU_size }
  · have e : (tick op s s' m).inflight = (m.inflight.filter (fun l => !(l.due == 0)) ++ ldLine m (op.loads s)).map
        fun l => { l with due := l.due - 1 } := by
      unfold tick; rw [hd, withWord_eq]; dsimp only [withRegs, olderW]
    rw [e, hp]
    intro l hl
    obtain ⟨P1, P2⟩ := op_pending s op
    obtain ⟨l0, h0, rfl⟩ := List.mem_map.mp hl
    rcases List.mem_append.mp h0 with h0 | h0
    · obtain ⟨h1, h2⟩ := List.mem_filter.mp h0
      have h2 : l0.due ≠ 0 := by simpa using h2
      obtain ⟨p, hp1, hp2⟩ := h.flying l0 h1
      exact ⟨_, P1 p hp1 (by omega), by show l0.due - 1 + 1 ≤ p.2.2 - 1; omega⟩
    · cases hl' : op.loads s with
      | none => rw [hl'] at h0; cases h0
      | some a =>
        rw [hl'] at h0
        cases List.mem_singleton.mp h0
        obtain ⟨p, hp1, hp2⟩ := P2 a hl'
        exact ⟨p, hp1, by show 3 - 1 + 1 ≤ p.2.2; omega⟩

/-! ## The kernels -/

/-- The kernels Rattle code calls: the six of this repository, and those of the project (`Own`, by their place in the list). -/
inductive Ker [O : Own]
  | sumLo2 | copy | copybits | bitrev | vecAdd | vecMul
  | own (i : Fin O.list.length)
  deriving DecidableEq

variable [O : Own]

namespace Ker

def spec : Ker → KernelSpec
  | sumLo2 => sumLo2Kernel
  | copy => copyKernel
  | copybits => copybitsKernel
  | bitrev => bitrevKernel
  | vecAdd => addKernel
  | vecMul => mulKernel
  | own i => O.list[i].spec

def sym (k : Ker) : String := kernelSym k.spec

/-- The effect on the scalar state, as `knownKernels` has it: right in all the contract fixes. -/
def eff : Ker → St → St
  | sumLo2 => sumLo2Eff
  | copy => copyEff
  | copybits => copybitsEff
  | bitrev => bitrevEff
  | vecAdd => vecAddEff
  | vecMul => vecMulEff
  | own i => O.list[i].eff

/-- The call has a result. -/
def result : Ker → Bool
  | sumLo2 => true
  | own i => O.list[i].g.result
  | _ => false

/-- The precondition at the kernel's entry. -/
def pre : Ker → St → Prop
  | sumLo2, s => (s.a 0).toNat % 2 = 0 ∧ (s.a 0).toNat + 64 ≤ 2 ^ 32
  | copy, s => CpPre (s.a 1) (s.a 0) (s.g 0).toNat
  | copybits, s => CbPre (s.a 1) (s.a 0) (s.g 0).toNat
  | bitrev, s => Vspa.Proofs.Pre (s.a 0) (s.a 1)
  | vecAdd, s => AdPre (s.a 1) (s.a 2) (s.a 0) (s.g 0).toNat
  | vecMul, s => MuPre (s.a 1) (s.a 2) (s.a 0) (s.g 0).toNat
  | own i, s => O.list[i].pre s

theorem sym_own (i : Fin O.list.length) : (own i).sym = O.list[i].g.sym := O.list[i].sym

/-- The name of a kernel of the project is not one of those taken. -/
theorem own_free (i : Fin O.list.length) : (own i).sym ∉ takenNames := by
  rw [sym_own]; exact Outs.not_taken (O := Own.outs) (List.mem_map.mpr ⟨_, List.getElem_mem i.isLt, rfl⟩)

/-- The symbols of the six as they are written down. -/
def known : Ker → Option String
  | sumLo2 => some "pf_sum_lo2_sx"
  | copy => some "pf_copy_sx"
  | copybits => some "pf_copybits_sx"
  | bitrev => some "pf_bitrev_sx"
  | vecAdd => some "pf_add_sx"
  | vecMul => some "pf_mul_sx"
  | own _ => none

theorem sym_known {k : Ker} {n : String} (h : k.known = some n) : k.sym = n ∧ n ∈ knownNames := by
  cases k <;> cases h
  · exact ⟨Mir.kernelSym_sumLo2, by decide⟩
  · exact ⟨Mir.kernelSym_copy, by decide⟩
  · exact ⟨Mir.kernelSym_copybits, by decide⟩
  · exact ⟨Mir.kernelSym_bitrev, by decide⟩
  · exact ⟨Mir.kernelSym_vecAdd, by decide⟩
  · exact ⟨Mir.kernelSym_vecMul, by decide⟩

theorem own_of {k : Ker} (h : k.known = none) : ∃ i, k = own i := by
  cases k <;> first | exact ⟨_, rfl⟩ | cases h

/-- No kernel has the name of a routine of the platform. -/
theorem sym_ne_of (k : Ker) {n : String} (h1 : takenNames.contains n = true) (h2 : knownNames.contains n = false) : k.sym ≠ n := by
  intro e
  cases hk : k.known with
  | none => obtain ⟨i, rfl⟩ := own_of hk; exact own_free i (e ▸ List.contains_iff_mem.mp h1)
  | some m => obtain ⟨a, b⟩ := sym_known hk; rw [← e, a, List.contains_iff_mem.mpr b] at h2; cases h2

theorem known_inj {k l : Ker} {n : String} (hk : k.known = some n) (hl : l.known = some n) : k = l := by
  cases k <;> cases hk <;> cases l <;> first | rfl | exact absurd hl (by simp [known])

theorem sym_inj {k l : Ker} (h : k.sym = l.sym) : k = l := by
  cases hk : k.known with
  | some n =>
    obtain ⟨a, b⟩ := sym_known hk
    cases hl : l.known with
    | some m => obtain ⟨a', -⟩ := sym_known hl; exact known_inj hk (by rw [hl, ← a', ← h, a])
    | none => obtain ⟨i, rfl⟩ := own_of hl; exact absurd (List.mem_append_left _ (by rw [← h, a]; exact b)) (own_free i)
  | none =>
    obtain ⟨i, rfl⟩ := own_of hk
    cases hl : l.known with
    | some m => obtain ⟨a', b'⟩ := sym_known hl; exact absurd (List.mem_append_left _ (by rw [h, a']; exact b')) (own_free i)
    | none =>
      obtain ⟨j, rfl⟩ := own_of hl
      rw [sym_own, sym_own] at h; exact congrArg _ (Own.inj h)

/-- All kernels. -/
def all : List Ker := [.sumLo2, .copy, .copybits, .bitrev, .vecAdd, .vecMul] ++ (List.finRange O.list.length).map .own

theorem mem_all (k : Ker) : k ∈ all := by
  unfold all
  cases k <;> first
    | (refine List.mem_append_left _ ?_; simp; done)
    | exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩)

end Ker

/-- The states `x` the contract of `k` allows after a call at `u` (its entry, the two delay ops
done): memory, the result and what the calling convention keeps are fixed; every other register
and the flags are free. -/
structure CallOk (k : Ker) (u x : St) : Prop where
  quiet : x.Quiet
  sp : x.sp = u.sp
  rs : x.rs = u.rs
  jump : x.jump = none
  trap : x.trap = false
  pc : x.pc = u.pc + 2
  mem : x.mem = (k.eff u).mem
  res : k.result = true → x.g 0 = (k.eff u).g 0
  g8 : ∀ j : G, 8 ≤ j.val → x.g j = u.g j
  a12 : ∀ i : A, 12 ≤ i.val → x.a i = u.a i

/-- **The buffers of a call lie in the data memory**, by the registers at the kernel's entry (`Mir.Foreign.InMem`). `Ker.Room` follows: behind such a buffer there is room for
every step of the kernel's address registers. -/
def Ker.InData (k : Ker) (u : St) : Prop := match k with
  | .sumLo2 => (u.a 0).toNat + 64 ≤ Target.dataHalves
  | .copy | .copybits => (u.a 0).toNat + 64 * (u.g 0).toNat ≤ Target.dataHalves ∧ (u.a 1).toNat + 64 * (u.g 0).toNat ≤ Target.dataHalves
  | .vecAdd | .vecMul => (u.a 0).toNat + 64 * (u.g 0).toNat ≤ Target.dataHalves ∧ (u.a 1).toNat + 64 * (u.g 0).toNat ≤ Target.dataHalves ∧
      (u.a 2).toNat + 64 * (u.g 0).toNat ≤ Target.dataHalves
  | .bitrev => (u.a 0).toNat + 2048 ≤ Target.dataHalves ∧ (u.a 1).toNat + 2048 ≤ Target.dataHalves
  | .own i => O.list[i].g.InMem (O.list[i].vals u) u.mem

/-- The state at the kernel's first bundle meets its contract's premises, and the buffers lie in the data memory. -/
structure CallPreM (c : Ker × St) : Prop where
  quiet : c.2.Quiet
  jump : c.2.jump = none
  trap : c.2.trap = false
  pre : c.1.pre c.2
  data : c.1.InData c.2

theorem Ker.eff_ok (k : Ker) (u : St) (h : CallPreM (k, u)) :
    CallOk k u { k.eff u with pc := u.pc + 2 } := by
  have hq := h.quiet; have hj := h.jump; have ht := h.trap
  cases k
  · refine ⟨hq, rfl, rfl, hj, ht, rfl, rfl, fun _ => rfl, fun j hj => ?_, fun i hi => ?_⟩
    · exact (if_neg (by omega)).trans (if_neg (by simp [sumLo2ClobG]; omega))
    · exact if_neg (by omega)
  · refine ⟨hq, rfl, rfl, hj, ht, rfl, rfl, fun h => (nomatch h), fun j hj => ?_, fun i hi => ?_⟩
    · show (if j.val ∈ ([] : List Nat) then poison else u.g j) = _
      exact if_neg List.not_mem_nil
    · exact if_neg (by simp; omega)
  · refine ⟨hq, rfl, rfl, hj, ht, rfl, rfl, fun h => (nomatch h), fun j hj => ?_, fun i hi => ?_⟩
    · show (if j.val ∈ ([] : List Nat) then poison else u.g j) = _
      exact if_neg List.not_mem_nil
    · exact if_neg (by simp [copybitsKernel]; omega)
  · refine ⟨hq, rfl, rfl, hj, ht, rfl, rfl, fun h => (nomatch h), fun j hj => ?_, fun i hi => ?_⟩
    · show (if j.val ∈ ([] : List Nat) then poison else u.g j) = _
      exact if_neg List.not_mem_nil
    · exact if_neg (by simp [bitrevKernel, bitrevClobA]; omega)
  · refine ⟨hq, rfl, rfl, hj, ht, rfl, rfl, fun h => (nomatch h), fun j hj => ?_, fun i hi => ?_⟩
    · show (if j.val ∈ ([] : List Nat) then poison else u.g j) = _
      exact if_neg List.not_mem_nil
    · exact if_neg (by simp [addKernel]; omega)
  · refine ⟨hq, rfl, rfl, hj, ht, rfl, rfl, fun h => (nomatch h), fun j hj => ?_, fun i hi => ?_⟩
    · show (if j.val ∈ ([] : List Nat) then poison else u.g j) = _
      exact if_neg List.not_mem_nil
    · exact if_neg (by simp [mulKernel]; omega)
  · refine ⟨hq, rfl, rfl, hj, ht, rfl, rfl, fun _ => rfl, fun j hj => ?_, fun _ _ => rfl⟩
    show (if _ then upd u.g 0 _ else u.g) j = _
    split
    · exact if_neg (by intro h; rw [h] at hj; exact absurd hj (by decide))
    · rfl

/-! ## The real call -/

/-- The assembled kernels: a program with the decoded text of each. -/
structure Image where
  prog : Ker → Vspa.Machine.MProg
  ok : ∀ k, ((prog k).code, (prog k).labels, (prog k).loopEnd) = (k.spec.code, k.spec.labels, k.spec.loopEnd)

/-- The proved texts themselves. The files the assembler reads load to them (`*_load`). -/
def Image.texts : Image where
  prog k := ⟨"", #[], k.spec.code, k.spec.labels, k.spec.loopEnd⟩
  ok _ := rfl

/-- **Each kernel leaves the machine as the next one needs it.** For `pf_copy_sx`
this is part of the contract (`rest`), for `pf_sum_lo2_sx` and `pf_bitrev_sx` it is `sumLo2_keeps_ready` and
`bitrev_keeps_ready`, for `pf_copybits_sx` it is in `copybits_contract`. -/
theorem Image.rests (I : Image) (k : Ker) (m t : MSt) (hf : Fresh m) (ha : AuReady m)
    (hp : k.spec.pre m.view) (h : Vspa.Machine.run (I.prog k) k.spec.entry m = .ok t) :
    Fresh { t with halted := false } ∧ AuReady t := by
  cases k
  · obtain ⟨t', h', -, -, -, hsl, -⟩ := sumLo2Kernel_holds _ (I.ok .sumLo2) m hf (fun _ => ha) hp
    have e : t = t' := by injection h.symm.trans h'
    subst e
    exact sumLo2_keeps_ready _ (I.ok .sumLo2) m hf ha hp.1 hp.2 t h (run_fault h) hsl
  · obtain ⟨t', h', -, -, -, hsl, hr⟩ := copyKernel_holds _ (I.ok .copy) m hf (fun _ => ha) hp
    have e : t = t' := by injection h.symm.trans h'
    subst e
    exact ⟨(hr rfl).fresh (run_fault h) hsl, (hr rfl).ready⟩
  · obtain ⟨t', h', -, -, -, -, -, -, -, -, -, hF, hr, -⟩ := copybits_contract _ (I.ok .copybits) m hf hp
    have e : t = t' := by injection h.symm.trans h'
    subst e
    exact ⟨hF, hr ha⟩
  · exact bitrev_keeps_ready _ (I.ok .bitrev) m hf ha hp t h
  · obtain ⟨t', h', -, -, -, hsl, hr⟩ := addKernel_holds _ (I.ok .vecAdd) m hf (fun _ => ha) hp
    have e : t = t' := by injection h.symm.trans h'
    subst e
    exact ⟨(hr rfl).fresh (run_fault h) hsl, (hr rfl).ready⟩
  · obtain ⟨t', h', -, -, -, hsl, hr⟩ := mulKernel_holds _ (I.ok .vecMul) m hf (fun _ => ha) hp
    have e : t = t' := by injection h.symm.trans h'
    subst e
    exact ⟨(hr rfl).fresh (run_fault h) hsl, (hr rfl).ready⟩
  · next i =>
    exact O.list[i].rest _ (I.ok (.own i)) m t hf ha hp h

/-- The scalar state after the kernel's return: registers and memory from the kernel machine, the
flags `fl` (the scalar flags after a kernel are unspecified), control after the delay ops. -/
def backSt (u : St) (t : MSt) (fl : Word × FlagY) : St :=
  { u.afterKernel t.view fl with pc := u.pc + 2 }

theorem spec_pre (k : Ker) {u : St} {m : MSt} (h : Inv u m) (hp : k.pre u) : k.spec.pre m.view := by
  obtain ⟨h1, h2, h3⟩ := (stands_iff _ _).mp h.stands
  have a0 : m.view.a 0 = u.a 0 := h1 0
  have a1 : m.view.a 1 = u.a 1 := h1 1
  have a2 : m.view.a 2 = u.a 2 := h1 2
  have g0 : m.view.g 0 = u.g 0 := h2 0
  have g1 : m.view.g 1 = u.g 1 := h2 1
  have g2 : m.view.g 2 = u.g 2 := h2 2
  have hm : m.view.mem = fun w => readWord u.mem (2 * w) := funext h3
  cases k
  · show (m.view.a 0).toNat % 2 = 0 ∧ (m.view.a 0).toNat + 64 ≤ 2 ^ 32
    rw [a0]; exact hp
  · show CpPre (m.view.a 1) (m.view.a 0) (m.view.g 0).toNat
    rw [a0, a1, g0]; exact hp
  · show CbPre (m.view.a 1) (m.view.a 0) (m.view.g 0).toNat
    rw [a0, a1, g0]; exact hp
  · show Vspa.Proofs.Pre (m.view.a 0) (m.view.a 1)
    rw [a0, a1]; exact hp
  · show AdPre (m.view.a 1) (m.view.a 2) (m.view.a 0) (m.view.g 0).toNat
    rw [a0, a1, a2, g0]; exact hp
  · show MuPre (m.view.a 1) (m.view.a 2) (m.view.a 0) (m.view.g 0).toNat
    rw [a0, a1, a2, g0]; exact hp
  · next i =>
    rw [show m.view = { u.kview with memU := m.view.memU } by rw [← h.stands]]
    exact O.list[i].fits _ _ _ hp

/-- **A real call.** From joint states that match, with the kernel's premises met: its run on the
machine model returns, the scalar state after it is one the contract allows, and the states match
again. -/
theorem real_call (I : Image) (k : Ker) (u : St) (m : MSt) (h : Inv u m)
    (hp : CallPreM (k, u)) :
    ∃ t, Vspa.Machine.run (I.prog k) k.spec.entry m = .ok t ∧ ∀ fl,
      CallOk k u (backSt u t fl) ∧ Inv (backSt u t fl) { t with halted := false } := by
  have hf := h.entry hp.quiet; have hq := hp.quiet; have hj := hp.jump; have ht := hp.trap
  have key : ∃ t, Vspa.Machine.run (I.prog k) k.spec.entry m = .ok t ∧ ∀ fl,
      (k.eff u).mem = (u.afterKernel t.view fl).mem ∧
      (∀ i : G, 8 ≤ i.val ∨ (k.result = true ∧ i = 0) → (k.eff u).g i = (u.afterKernel t.view fl).g i) ∧
      (∀ i : A, 12 ≤ i.val → (k.eff u).a i = (u.afterKernel t.view fl).a i) := by
    have hold : k.spec.Holds := by
      cases k <;> first | exact sumLo2Kernel_holds | exact copyKernel_holds | exact copybitsKernel_holds | exact bitrevKernel_holds | exact addKernel_holds | exact mulKernel_holds | exact FullKernel.holds _
    obtain ⟨t', hr', -⟩ := hold (I.prog k) (I.ok k) m hf (fun _ => h.ready)
      (spec_pre k h hp.pre)
    refine ⟨t', hr', fun fl => ?_⟩
    cases k
    · obtain ⟨t, hr, H⟩ := sumLo2Eff_ok _ (I.ok .sumLo2) u m hf h.stands hp.pre.1 hp.pre.2
      have et : t' = t := by injection hr'.symm.trans hr
      subst et
      obtain ⟨e0, e1, e2, e3, -⟩ := H fl
      refine ⟨e1, fun i hi => ?_, fun i hi => e3 i (fun h => by subst h; simp at hi)⟩
      rcases hi with hi | ⟨-, rfl⟩
      · exact e2 i (by simp [sumLo2ClobG]; omega)
      · exact e0
    · obtain ⟨t, hr, H⟩ := copyEff_ok _ (I.ok .copy) u m hf h.ready h.stands hp.pre
      have et : t' = t := by injection hr'.symm.trans hr
      subst et
      obtain ⟨e1, e2, e3, -⟩ := H fl
      exact ⟨e1, fun i _ => e2 i, fun i hi => e3 i (by simp [copyKernel]; omega)⟩
    · obtain ⟨t, hr, H⟩ := copybitsEff_ok _ (I.ok .copybits) u m hf h.ready h.stands hp.pre
      have et : t' = t := by injection hr'.symm.trans hr
      subst et
      obtain ⟨e1, e2, e3, -⟩ := H fl
      exact ⟨e1, fun i _ => e2 i, fun i hi => e3 i (by simp [copybitsKernel]; omega)⟩
    · obtain ⟨t, hr, H⟩ := bitrevEff_ok _ (I.ok .bitrev) u m hf h.ready h.stands hp.pre
      have et : t' = t := by injection hr'.symm.trans hr
      subst et
      obtain ⟨e1, e2, e3, -⟩ := H fl
      exact ⟨e1, fun i _ => e2 i, fun i hi => e3 i (by simp [bitrevKernel, bitrevClobA]; omega)⟩
    · obtain ⟨t, hr, H⟩ := vecAddEff_ok _ (I.ok .vecAdd) u m hf h.ready h.stands hp.pre
      have et : t' = t := by injection hr'.symm.trans hr
      subst et
      obtain ⟨e1, e2, e3, -⟩ := H fl
      exact ⟨e1, fun i _ => e2 i, fun i hi => e3 i (by simp [addKernel]; omega)⟩
    · obtain ⟨t, hr, H⟩ := vecMulEff_ok _ (I.ok .vecMul) u m hf h.ready h.stands hp.pre
      have et : t' = t := by injection hr'.symm.trans hr
      subst et
      obtain ⟨e1, e2, e3, -⟩ := H fl
      exact ⟨e1, fun i _ => e2 i, fun i hi => e3 i (by simp [mulKernel]; omega)⟩
    · next i =>
      obtain ⟨t, hr, H⟩ := O.list[i].run _ (I.ok (.own i)) u m hf h.ready h.stands hp.pre
      have et : t' = t := by injection hr'.symm.trans hr
      subst et
      obtain ⟨e1, e2, e3, e4⟩ := H fl
      exact ⟨e1, fun j hj => hj.elim (e3 j) fun ⟨h1, h2⟩ => h2 ▸ e2 h1, e4⟩
  obtain ⟨t, hr, H⟩ := key
  obtain ⟨F, A⟩ := I.rests k m t hf h.ready (spec_pre k h hp.pre) hr
  refine ⟨t, hr, fun fl => ?_⟩
  obtain ⟨e1, e2, e3⟩ := H fl
  have E := k.eff_ok u hp
  refine ⟨⟨⟨rfl, rfl⟩, rfl, rfl, hj, ht, rfl, e1.symm, fun hk => (e2 0 (.inr ⟨hk, rfl⟩)).symm,
    fun j hj => (e2 j (.inl hj)).symm.trans (E.g8 j hj), fun i hi => (e3 i hi).symm.trans (E.a12 i hi)⟩,
    .mk' ?_ F ⟨A.ops, A.mode_size, A.sign1, A.sign2, A.sprec_size⟩⟩
  rw [stands_iff]
  refine ⟨fun i => ?_, fun i => ?_, fun w => (readWord_halves t.memWord w).symm⟩
  · by_cases hi : i < 20
    · rw [dif_pos hi]; rfl
    · rw [dif_neg hi]; exact getElem!_neg _ _ (by rw [show t.a.size = 20 from F.a_size]; exact hi)
  · by_cases hi : i < 12
    · rw [dif_pos hi]; rfl
    · rw [dif_neg hi]; exact getElem!_neg _ _ (by rw [show t.g.size = 12 from F.g_size]; exact hi)

/-! ## The joint run -/

/-- The kernel machine over the `jsr`'s two delay ops. -/
def kentryM (s : St) (m : MSt) : MSt :=
  let s0 : St := { s with trap := false, jump := none }
  tick .nop (step s0 .nop) (kentry s) (tick .nop s0 (step s0 .nop) m)

/-- The kernel machine beside one op of the scalar run. A register jump to no return address stops
the scalar run with a trap (`badJump`); then the kernel machine stays as it is. -/
def tick1 (prog : Array Op) (op : Op) (s : St) (m : MSt) : MSt :=
  if badJump prog s op then m else tick op s (run prog 1 s) m

/-- **The run of Rattle code and its kernels, each on its machine model.** `fl` gives the scalar
flags after a kernel, which no contract fixes. -/
inductive StepsM (prog : Array Op) (I : Image) (fl : Ker → St → MSt → Word × FlagY) :
    St → MSt → St → MSt → Prop
  | refl (s : St) (m : MSt) : StepsM prog I fl s m s m
  /-- One scalar op. -/
  | op {s t : St} {m n : MSt} {op : Op} (ht : s.trap = false) (ho : prog[s.pc]? = some op)
      (rest : StepsM prog I fl (run prog 1 s) (tick1 prog op s m) t n) : StepsM prog I fl s m t n
  /-- A kernel: the scalar run stopped at its `jsr` (`trap`), and an entry of the return stack is free; the delay ops, then the
  kernel's text on the kernel machine from its entry to its return. -/
  | call {s t : St} {m n r : MSt} (k : Ker) (ht : s.trap = true)
      (ho : prog[s.pc - 1]? = some (.jsrExt k.sym)) (hd : s.rs.length < 16)
      (hr : Vspa.Machine.run (I.prog k) k.spec.entry (kentryM s m) = .ok r)
      (rest : StepsM prog I fl (backSt (kentry s) r (fl k (kentry s) (kentryM s m)))
        { r with halted := false } t n) : StepsM prog I fl s m t n

/-- The scalar machine stopped: no trap, no op at its `pc`. -/
def Stopped (prog : Array Op) (t : St) : Prop := t.trap = false ∧ prog[t.pc]? = none

omit O in
theorem run_add (prog : Array Op) : ∀ (i j : Nat) (s : St), run prog (i + j) s = run prog j (run prog i s)
  | 0, j, s => by rw [Nat.zero_add]; rfl
  | i + 1, j, s => by
    rw [show i + 1 + j = (i + j) + 1 by omega]
    by_cases ht : s.trap = true
    · rw [run_trapped' prog s ht, run_trapped' prog s ht, run_trapped' prog s ht]
    · cases ho : prog[s.pc]? with
      | none =>
        have : ∀ f, run prog f s = s := run_stay prog s ho
        rw [this, this, this]
      | some op =>
        by_cases hb : badJump prog s op = true
        · have h1 : ∀ f, run prog (f + 1) s = stopped prog s := fun f => by
            rw [run, if_neg ht, ho]; exact if_pos hb
          rw [h1, h1, run_trapped' prog _ rfl]
        · simp only [run, ht, ho, hb, Bool.false_eq_true, if_false]
          exact run_add prog i j _
where
  run_trapped' (prog : Array Op) (s : St) (h : s.trap = true) : ∀ f, run prog f s = s
    | 0 => rfl
    | f + 1 => by simp [run, h]
  run_stay (prog : Array Op) (s : St) (hn : prog[s.pc]? = none) : ∀ f, run prog f s = s
    | 0 => rfl
    | f + 1 => by simp [run, hn]

omit O in
theorem run1 (prog : Array Op) (s : St) (op : Op) (ht : s.trap = false) (ho : prog[s.pc]? = some op)
    (hb : badJump prog s op = false) :
    (run prog 1 s).a = (step s op).a ∧ (run prog 1 s).g = (step s op).g ∧
      (run prog 1 s).mem = (step s op).mem ∧ (run prog 1 s).pending = (step s op).pending := by
  have adv : ∀ x : St, (advance x).a = x.a ∧ (advance x).g = x.g ∧ (advance x).mem = x.mem ∧
      (advance x).pending = x.pending := by
    intro x; unfold advance; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hw : ∀ d v n, St.write { age s with jump := none } d v n = { (age s).write d v n with jump := none } := by
    intro d v n; unfold St.write; split <;> rfl
  have hj : ∃ j, step { s with jump := none } op = { step s op with jump := j } := by
    cases op with
    | mvc c d r =>
      simp only [step, exec]
      split
      · exact ⟨none, hw _ _ _⟩
      · exact ⟨none, rfl⟩
    | mvci c d v =>
      simp only [step, exec]
      split
      · exact ⟨none, hw _ _ _⟩
      · exact ⟨none, rfl⟩
    | aluc c o d x y =>
      simp only [step, exec]
      split
      · exact ⟨none, hw _ _ _⟩
      · exact ⟨none, rfl⟩
    | aluci c o d x v =>
      simp only [step, exec]
      split
      · exact ⟨none, hw _ _ _⟩
      · exact ⟨none, rfl⟩
    | ldPost d b k =>
      exact ⟨none, congrArg (fun t : St => { t with a := upd t.a b (stepA (s.a b) k) }) (hw _ _ _)⟩
    | ldhPost d b k =>
      exact ⟨none, congrArg (fun t : St => { t with a := upd t.a b (stepA (s.a b) k) }) (hw _ _ _)⟩
    | ldhsPost d b k =>
      exact ⟨none, congrArg (fun t : St => { t with a := upd t.a b (stepA (s.a b) k) }) (hw _ _ _)⟩
    | jmpc c t => simp only [step, exec]; split <;> exact ⟨_, rfl⟩
    | jsr t => simp only [step, exec]; split <;> exact ⟨_, rfl⟩
    | rts => simp only [step, exec]; split <;> exact ⟨_, rfl⟩
    | setLoop r => simp only [step, exec]; split <;> exact ⟨none, rfl⟩
    | loopEnd t => simp only [step, exec]; repeat' split
                   all_goals first | exact ⟨none, rfl⟩ | exact ⟨_, rfl⟩
    | _ => first | exact ⟨_, rfl⟩ | exact ⟨none, hw _ _ _⟩
  obtain ⟨j, hj⟩ := hj
  have hr : ∃ x : St, run prog 1 s = advance x ∧ x.a = (step { s with jump := none } op).a ∧
      x.g = (step { s with jump := none } op).g ∧ x.mem = (step { s with jump := none } op).mem ∧
      x.pending = (step { s with jump := none } op).pending := by
    unfold run
    rw [if_neg (by simp [ht]), ho]
    refine ⟨_, if_neg (by rw [hb]; exact Bool.false_ne_true), ?_⟩
    split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨x, hx, x1, x2, x3, x4⟩ := hr
  obtain ⟨a1, a2, a3, a4⟩ := adv x
  rw [hx, a1, a2, a3, a4, x1, x2, x3, x4, hj]
  exact ⟨rfl, rfl, rfl, rfl⟩

omit O in
theorem tick1_inv {prog : Array Op} {s : St} {m : MSt} {op : Op} (h : Inv s m) (ht : s.trap = false)
    (ho : prog[s.pc]? = some op) : Inv (run prog 1 s) (tick1 prog op s m) := by
  unfold tick1
  by_cases hb : badJump prog s op = true
  · have h1 : run prog 1 s = stopped prog s := by
      rw [run, if_neg (by simp [ht]), ho]; exact if_pos hb
    rw [if_pos hb, h1]; exact h.congr rfl rfl rfl rfl
  · rw [if_neg hb]
    obtain ⟨r1, r2, r3, r4⟩ := run1 prog s op ht ho (by simpa using hb)
    exact tick_inv op h r1 r2 r3 r4

omit O in
theorem kentryM_inv {s : St} {m : MSt} (h : Inv s m) : Inv (kentry s) (kentryM s m) :=
  tick_inv _ (tick_inv _ (h.congr rfl rfl rfl rfl) rfl rfl rfl rfl) rfl rfl rfl rfl

/-- `j` ops of the scalar machine, with the kernel machine beside it. -/
def runJ (prog : Array Op) : Nat → St → MSt → MSt
  | 0, _, m => m
  | j + 1, s, m =>
    if s.trap then m else
    match prog[s.pc]? with
    | none => m
    | some op => runJ prog j (run prog 1 s) (tick1 prog op s m)

theorem runJ_ok (prog : Array Op) (I : Image) (fl : Ker → St → MSt → Word × FlagY) :
    ∀ (j : Nat) (s : St) (m : MSt), Inv s m → Inv (run prog j s) (runJ prog j s m) ∧
      ∀ t n, StepsM prog I fl (run prog j s) (runJ prog j s m) t n → StepsM prog I fl s m t n
  | 0, _, _, h => ⟨h, fun _ _ h => h⟩
  | j + 1, s, m, h => by
    unfold runJ
    by_cases ht : s.trap = true
    · rw [if_pos ht, run_add.run_trapped' prog s ht]; exact ⟨h, fun _ _ h => h⟩
    · rw [if_neg ht]
      have ht' : s.trap = false := by simpa using ht
      cases ho : prog[s.pc]? with
      | none => rw [run_add.run_stay prog s ho]; exact ⟨h, fun _ _ h => h⟩
      | some op =>
        obtain ⟨i1, i2⟩ := runJ_ok prog I fl j _ _ (tick1_inv h ht' ho)
        rw [show j + 1 = 1 + j by omega, run_add]
        exact ⟨i1, fun t n hs => .op ht' ho (i2 t n hs)⟩

/-! ## From every effect to the machine's -/

/-- No external call in a call's delay slots (the backend puts `nop`s there). -/
def DelayOk (prog : Array Op) : Prop :=
  ∀ i n n', prog[i]? = some (.jsrExt n) →
    prog[i + 1]? ≠ some (.jsrExt n') ∧ prog[i + 2]? ≠ some (.jsrExt n')

def Calls (prog : Array Op) (s : St) (c : Ker × St) : Prop :=
  ∃ j y, run prog j s = y ∧ y.trap = true ∧ prog[y.pc - 1]? = some (.jsrExt c.1.sym) ∧ kentry y = c.2

def Stops (prog : Array Op) (s t : St) : Prop := ∃ j, run prog j s = t ∧ Stopped prog t

omit O in
theorem run_fix {prog : Array Op} {s y z : St} {i j : Nat} (h1 : run prog i s = y) (h2 : run prog j s = z)
    (hy : ∀ f, run prog f y = y) (hz : ∀ f, run prog f z = z) : y = z := by
  rw [← hy j, ← h1, ← run_add, Nat.add_comm, run_add, h2, hz]

theorem calls_det (prog : Array Op) (s : St) (c c' : Ker × St) (h : Calls prog s c) (h' : Calls prog s c') :
    c = c' := by
  obtain ⟨i, y, a1, a2, a3, a4⟩ := h
  obtain ⟨j, z, b1, b2, b3, b4⟩ := h'
  have e := run_fix a1 b1 (run_add.run_trapped' prog y a2) (run_add.run_trapped' prog z b2)
  subst e
  rw [a3] at b3
  have hk : c.1.sym = c'.1.sym := by injection b3 with h; injection h
  exact Prod.ext (Ker.sym_inj hk) (a4.symm.trans b4)

theorem stops_calls (prog : Array Op) (s t : St) (c : Ker × St) (h : Stops prog s t) : ¬ Calls prog s c := by
  obtain ⟨i, a1, a2, a3⟩ := h
  rintro ⟨j, z, b1, b2, -, -⟩
  have e := run_fix a1 b1 (run_add.run_stay prog t a3) (run_add.run_trapped' prog z b2)
  subst e; rw [a2] at b2; cases b2

open Classical in
/-- The effect of a kernel that does `e` where its premises are met, and stops elsewhere. -/
noncomputable def effOf (e : Ker × St → St) (k : Ker) (u : St) : St :=
  if CallPreM (k, u) then e (k, u) else { u with trap := true }

noncomputable def ksOf (e : Ker × St → St) : List (String × (St → St)) := Ker.all.map fun k => (k.sym, effOf e k)

theorem ksOf_lookup (e : Ker × St → St) (k : Ker) : (ksOf e).lookup k.sym = some (effOf e k) := by
  unfold ksOf
  have hk := Ker.mem_all k
  revert hk
  induction Ker.all with
  | nil => intro h; cases h
  | cons l r ih =>
    intro h
    rw [List.map_cons, List.lookup_cons]
    by_cases e : k = l
    · rw [e, beq_self_eq_true]
    · rw [beq_false_of_ne fun h => e (Ker.sym_inj h)]
      exact ih ((List.mem_cons.mp h).resolve_left e)

theorem ksOf_mem (e : Ker × St → St) (n : String) (f : St → St) (h : (ksOf e).lookup n = some f) :
    ∃ k : Ker, n = k.sym ∧ f = effOf e k := by
  unfold ksOf at h
  revert h
  induction Ker.all with
  | nil => intro h; cases h
  | cons l r ih =>
    intro h
    rw [List.map_cons, List.lookup_cons] at h
    split at h
    · next hb => exact ⟨l, eq_of_beq hb, by cases h; rfl⟩
    · exact ih h

/-- After a stop at a call whose premises fail nothing ends well. -/
theorem trapped_stuck {prog : Array Op} {ks : List (String × (St → St))} {s t : St}
    (h : Steps prog ks s t) (ht : s.trap = true) (hn : ∀ n, prog[s.pc - 1]? ≠ some (.jsrExt n)) :
    t.trap = true := by
  induction h with
  | refl => exact ht
  | @run s u t j hj _ _ ih =>
    have e : s = u := by have := hj 0; rwa [run_add.run_trapped' prog s ht] at this
    subst e; exact ih ht hn
  | hop _ hop _ _ _ _ => exact absurd hop (hn _)

omit O in
theorem kentry_pc (y : St) : (kentry y).pc = y.pc := rfl

theorem Steps.toRuns {prog : Array Op} (hD : DelayOk prog) {e : Ker × St → St}
    (he : ∀ c, CallPreM c → CallOk c.1 c.2 (e c)) {s t : St} (h : Steps prog (ksOf e) s t)
    (hs : Stopped prog t) : Oracle.Runs (Calls prog) (Stops prog) CallPreM e s t := by
  induction h with
  | refl s => exact .done ⟨0, rfl, hs⟩
  | @run s u t j hj _ _ ih =>
    cases ih hs with
    | done h => obtain ⟨i, h1, h2⟩ := h; exact .done ⟨j + i, by rw [hj]; exact h1, h2⟩
    | call h hp rest =>
      obtain ⟨i, y, h1, h2⟩ := h
      exact .call ⟨j + i, y, by rw [hj]; exact h1, h2⟩ hp rest
  | @hop y t name eff htr hop hk _ hrest ih =>
    obtain ⟨k, rfl, rfl⟩ := ksOf_mem e _ _ hk
    by_cases hp : CallPreM (k, kentry y)
    · refine .call (c := (k, kentry y)) ⟨0, y, rfl, htr, hop, rfl⟩ hp ?_
      have E : hopState (effOf e k) y = e (k, kentry y) := by
        show { effOf e k (kentry y) with pc := y.pc + 2 } = _
        rw [show effOf e k (kentry y) = e (k, kentry y) from if_pos hp]
        have := (he _ hp).pc
        rw [show (k, kentry y).2.pc = y.pc from rfl] at this
        rw [← this]
      rw [← E]; exact ih hs
    · exfalso
      have E : hopState (effOf e k) y = { kentry y with trap := true, pc := y.pc + 2 } := by
        show { effOf e k (kentry y) with pc := y.pc + 2 } = _
        rw [show effOf e k (kentry y) = { kentry y with trap := true } from if_neg hp]
      rw [E] at hrest
      have := trapped_stuck hrest rfl (fun n hn => by
        have hn : prog[y.pc + 2 - 1]? = some (.jsrExt n) := hn
        by_cases h0 : y.pc = 0
        · rw [h0] at hop hn; exact (hD 0 _ n hop).1 hn
        · refine (hD (y.pc - 1) _ n hop).2 ?_
          rw [show y.pc - 1 + 2 = y.pc + 2 - 1 by omega]; exact hn)
      rw [hs.1] at this; cases this

/-- **From every effect to the machine's.** Let `s` and `m` match (`Inv`: same registers and
memory, the kernel machine at rest with an AU state a routine may start from). If for every choice
of the kernels' effects that meets their contracts the scalar run ends well (in a state where the
machine stops), then the joint run ends well, in matching states. An entry of the return stack is free at the start (`hd`). -/
theorem steps_machine {prog : Array Op} (hD : DelayOk prog) (hN : NoJsr prog) (I : Image)
    (fl : Ker → St → MSt → Word × FlagY) (s : St) (m : MSt) (h0 : Inv s m) (hd : s.rs.length < 16) (Post : St → Prop)
    (H : ∀ e : Ker × St → St, (∀ c, CallPreM c → CallOk c.1 c.2 (e c)) →
      ∃ t, Steps prog (ksOf e) s t ∧ Stopped prog t ∧ Post t) :
    ∃ t n, StepsM prog I fl s m t n ∧ Stopped prog t ∧ Inv t n ∧ Post t := by
  classical
  -- the kernel machine up to the kernel's entry
  let adv : St → MSt → MSt := fun x m =>
    if h : ∃ j, (run prog j x).trap = true then
      kentryM (run prog h.choose x) (runJ prog h.choose x m) else m
  -- the kernel's own run
  let real : Ker × St → MSt → St × MSt := fun c m =>
    if h : CallPreM c ∧ Inv c.2 m then
      let r := (real_call I c.1 c.2 m h.2 h.1).choose
      (backSt c.2 r (fl c.1 c.2 m), { r with halted := false })
    else (c.2, m)
  have entry : ∀ x m c, Calls prog x c → ∃ j, adv x m = kentryM (run prog j x) (runJ prog j x m) ∧
      (run prog j x).trap = true ∧ prog[(run prog j x).pc - 1]? = some (.jsrExt c.1.sym) ∧
      kentry (run prog j x) = c.2 := by
    rintro x m c ⟨i, y, h1, h2, h3, h4⟩
    have hx : ∃ j, (run prog j x).trap = true := ⟨i, by rw [h1]; exact h2⟩
    have e : run prog hx.choose x = y := run_fix rfl h1
      (run_add.run_trapped' prog _ hx.choose_spec) (run_add.run_trapped' prog y h2)
    exact ⟨hx.choose, dif_pos hx, hx.choose_spec, by rw [e]; exact h3, by rw [e]; exact h4⟩
  have hadv : ∀ x m c, Inv x m → Calls prog x c → Inv c.2 (adv x m) := by
    intro x m c hi hc
    obtain ⟨j, e1, -, -, e4⟩ := entry x m c hc
    rw [e1, ← e4]; exact kentryM_inv (runJ_ok prog I fl j x m hi).1
  have hreal : ∀ c m, Inv c.2 m → Inv (real c m).1 (real c m).2 := by
    intro c m hi
    show Inv (dite _ _ _ : St × MSt).1 (dite _ _ _ : St × MSt).2
    split
    · next h => exact ((real_call I c.1 c.2 m h.2 h.1).choose_spec.2 _).2
    · exact hi
  obtain ⟨t, hJ, hP⟩ := Oracle.joint_of_all (Pre := CallPreM) (calls_det prog) (stops_calls prog)
    (fun c x => CallOk c.1 c.2 x) Inv (fun c m => Inv c.2 m)
    (fun c => { c.1.eff c.2 with pc := c.2.pc + 2 }) (fun c hc => c.1.eff_ok c.2 hc) adv real hadv hreal
    (fun c m hi hp => by
      show CallOk _ _ (dite _ _ _ : St × MSt).1
      rw [dif_pos ⟨hp, hi⟩]
      exact ((real_call I c.1 c.2 m hi hp).choose_spec.2 _).1)
    (fun t => Stopped prog t ∧ Post t) s m h0
    (fun e he => let ⟨t, h1, h2, h3⟩ := H e he; ⟨t, h1.toRuns hD he h2, h2, h3⟩)
  have conv : ∀ x m t, Oracle.Joint (Calls prog) (Stops prog) CallPreM adv real x m t → Inv x m →
      x.rs.length < 16 → ∃ n, StepsM prog I fl x m t n ∧ Inv t n := by
    intro x m t h
    induction h with
    | @done x m t h =>
      intro hi _
      obtain ⟨j, h1, -⟩ := h
      obtain ⟨k1, k2⟩ := runJ_ok prog I fl j x m hi
      rw [h1] at k1 k2
      exact ⟨_, k2 _ _ (.refl _ _), k1⟩
    | @call x m c t h hp _ ih =>
      intro hi hx
      have hc := hadv x m c hi h
      obtain ⟨j, e1, e2, e3, e4⟩ := entry x m c h
      have hj16 : (run prog j x).rs.length < 16 := Nat.lt_of_le_of_lt (run_rs hN j x) hx
      have hrs : (real c (adv x m)).1.rs = c.2.rs := by
        show (dite _ _ _ : St × MSt).1.rs = _
        rw [dif_pos ⟨hp, hc⟩]; rfl
      obtain ⟨n, r1, r2⟩ := ih (hreal c _ hc) (by rw [hrs, ← e4]; exact hj16)
      have er : real c (adv x m) = (backSt c.2 (real_call I c.1 c.2 _ hc hp).choose (fl c.1 c.2 (adv x m)),
          { (real_call I c.1 c.2 _ hc hp).choose with halted := false }) := dif_pos ⟨hp, hc⟩
      have hr := (real_call I c.1 c.2 _ hc hp).choose_spec.1
      generalize (real_call I c.1 c.2 _ hc hp).choose = r at er hr
      rw [er] at r1
      refine ⟨n, (runJ_ok prog I fl j x m hi).2 _ _ (.call (r := r) c.1 e2 e3 hj16 ?_ ?_), r2⟩
      · rw [← e1]; exact hr
      · rw [← e1, e4]; exact r1
  obtain ⟨n, h1, h2⟩ := conv s m t hJ h0 hd
  exact ⟨t, n, h1, hP.1, h2, hP.2⟩

/-! ## The effects meet what the translation asks of a kernel -/

/-- From `knownKernels` to any effects that meet the contracts. -/
theorem effOk_of (k : Ker) (g : Mir.Foreign) (hres : g.result = true → k.result = true)
    (e : Ker × St → St) (he : ∀ c, CallPreM c → CallOk c.1 c.2 (e c)) (vals qs vs : List Word) (s : St)
    (h : EffOk g k.eff vals qs vs s) (hpre : ∀ u : St, u.Quiet → u.mem = s.mem → ArgRegs qs vs u → k.pre (kentry u) ∧ k.InData (kentry u)) :
    EffOk g (effOf e k) vals qs vs s := by
  intro u hu har
  obtain ⟨hc, hj, ht⟩ := h u hu har
  have ek := kentry_eq u hu.quiet
  have hp : CallPreM (k, kentry u) := by
    refine ⟨?_, ?_, ?_, (hpre u hu.quiet hu.mem har).1, (hpre u hu.quiet hu.mem har).2⟩
    · show (kentry u).Quiet; rw [ek]; exact hu.quiet
    · show (kentry u).jump = none; rw [ek]
    · show (kentry u).trap = false; rw [ek]
  have C := he _ hp
  have E := k.eff_ok (kentry u) hp
  rw [show effOf e k (kentry u) = e (k, kentry u) from if_pos hp]
  exact ⟨⟨C.quiet, C.sp.trans (E.sp.symm.trans hc.sp), C.rs.trans (E.rs.symm.trans hc.rs),
    C.mem.trans hc.mem, fun hr => (C.res (hres hr)).trans (hc.res hr),
    fun j hj => (C.g8 j hj).trans ((E.g8 j hj).symm.trans (hc.g8 j hj)),
    fun x hx => (C.a12 x hx).trans ((E.a12 x hx).symm.trans (hc.a12 x hx))⟩, C.jump, C.trap⟩

omit O in
theorem kentry_regs (u : St) (hq : u.Quiet) : (kentry u).a = u.a ∧ (kentry u).g = u.g := by
  rw [kentry_eq u hq]; exact ⟨rfl, rfl⟩

namespace Mir

variable {e : Ker × St → St} (he : ∀ c, CallPreM c → CallOk c.1 c.2 (e c))
include he

omit he [Own] in
/-- The last half-word of `n > 0` lines tells where they end. -/
theorem lines_end {y : Word} {n : Nat} (hn : 0 < n) (h : ∀ x, linesH y n x → x < Target.dataHalves) : y.toNat + 64 * n ≤ Target.dataHalves := by
  have := h (y.toNat + 64 * n - 1) ⟨by omega, by omega⟩; omega

omit he in
/-- What the code of a call stores to is in the data memory if what the meaning writes is. -/
theorem out_inMem {g : Mir.Foreign} (ho : OutIn g) {vals : List Word} {m : Nat → Half} (hl : vals.length = g.kinds.length) (hp : g.pre vals m) (hI : g.InMem vals m)
    {u : St} (hm : u.mem = m) (har : ArgRegs (kindVals .ptr g.kinds vals) (kindVals .int g.kinds vals) u) (x : Nat) (hx : outAt g.sym u x) : x < Target.dataHalves := by
  obtain ⟨w, hw, rfl⟩ := ho vals hl m hp u hm har x hx; exact hI.writes w hw

theorem sumLo2_fokM : FOk (ksOf e) Mir.sumLo2 := by
  refine ⟨⟨sumLo2_semReads, sumLo2_outIn⟩, fun vals hl s hpre hI => ⟨effOf e .sumLo2, ksOf_lookup e .sumLo2, ?_⟩⟩
  match vals, hl with
  | [q], _ =>
    refine effOk_of .sumLo2 _ (fun _ => rfl) e he _ _ _ s (sumLo2_effOk q s) fun u hq _ har => ?_
    have har : ArgRegs [q] [] u := har
    show (((kentry u).a 0).toNat % 2 = 0 ∧ ((kentry u).a 0).toNat + 64 ≤ 2 ^ 32) ∧ ((kentry u).a 0).toNat + 64 ≤ Target.dataHalves
    have h0 : u.a 0 = q >>> 1 := har.1 0 (by simp) 0 rfl
    have hp : q.toNat % 4 = 0 ∧ q.toNat / 2 + 64 ≤ 2 ^ 32 := hpre
    have hr : q.toNat / 2 + 63 < Target.dataHalves := hI.reads _ (show q.toNat / 2 ≤ _ ∧ _ < q.toNat / 2 + 64 from ⟨by omega, by omega⟩)
    rw [(kentry_regs u hq).1, h0, toNat_shr1]; omega

theorem copy_fokM : FOk (ksOf e) Mir.copy := by
  refine ⟨⟨copy_semReads, copy_outIn⟩, fun vals hl s hpre hI => ⟨effOf e .copy, ksOf_lookup e .copy, ?_⟩⟩
  match vals, hl with
  | [y, x, n], hl =>
    refine effOk_of .copy _ (fun h => absurd h (by decide)) e he _ _ _ s (copy_effOk y x n hpre s)
      fun u hq hm har => ?_
    have hO := out_inMem copy_outIn hl hpre hI hm har
    have har : ArgRegs [y, x] [n] u := har
    have h0 : u.a 0 = y >>> 1 := har.1 0 (by simp) 0 rfl
    have h1 : u.a 1 = x >>> 1 := har.1 1 (by simp) 1 rfl
    have h2 : u.g 0 = n := har.2 0 (by simp)
    show CpPre ((kentry u).a 1) ((kentry u).a 0) ((kentry u).g 0).toNat ∧
      ((kentry u).a 0).toNat + 64 * ((kentry u).g 0).toNat ≤ _ ∧ ((kentry u).a 1).toNat + 64 * ((kentry u).g 0).toNat ≤ _
    rw [(kentry_regs u hq).1, (kentry_regs u hq).2]
    have np : 0 < n.toNat := hpre.1.n_pos
    have hX : x.toNat / 2 + 64 * n.toNat - 1 < Target.dataHalves :=
      hI.reads _ (show x.toNat / 2 ≤ _ ∧ _ < x.toNat / 2 + 64 * n.toNat from ⟨by omega, by omega⟩)
    refine ⟨by rw [h0, h1, h2]; exact hpre.1, lines_end (by rw [h2]; exact np) hO, ?_⟩
    rw [h1, h2, toNat_shr1]; omega

theorem copybits_fokM : FOk (ksOf e) Mir.copybits := by
  refine ⟨⟨copybits_semReads, copybits_outIn⟩, fun vals hl s hpre hI => ⟨effOf e .copybits, ksOf_lookup e .copybits, ?_⟩⟩
  match vals, hl with
  | [y, x, n], hl =>
    refine effOk_of .copybits _ (fun h => absurd h (by decide)) e he _ _ _ s (copybits_effOk y x n hpre s)
      fun u hq hm har => ?_
    have hO := out_inMem copybits_outIn hl hpre hI hm har
    have har : ArgRegs [y, x] [n] u := har
    have h0 : u.a 0 = y >>> 1 := har.1 0 (by simp) 0 rfl
    have h1 : u.a 1 = x >>> 1 := har.1 1 (by simp) 1 rfl
    have h2 : u.g 0 = n := har.2 0 (by simp)
    show CbPre ((kentry u).a 1) ((kentry u).a 0) ((kentry u).g 0).toNat ∧
      ((kentry u).a 0).toNat + 64 * ((kentry u).g 0).toNat ≤ _ ∧ ((kentry u).a 1).toNat + 64 * ((kentry u).g 0).toNat ≤ _
    rw [(kentry_regs u hq).1, (kentry_regs u hq).2]
    have np : 0 < n.toNat := hpre.1.n_pos
    have hX : x.toNat / 2 + 64 * n.toNat - 1 < Target.dataHalves :=
      hI.reads _ (show x.toNat / 2 ≤ _ ∧ _ < x.toNat / 2 + 64 * n.toNat from ⟨by omega, by omega⟩)
    refine ⟨by rw [h0, h1, h2]; exact hpre.1, lines_end (by rw [h2]; exact np) hO, ?_⟩
    rw [h1, h2, toNat_shr1]; omega

theorem bitrev_fokM : FOk (ksOf e) Mir.bitrev := by
  refine ⟨⟨bitrev_semReads, bitrev_outIn⟩, fun vals hl s hpre hI => ⟨effOf e .bitrev, ksOf_lookup e .bitrev, ?_⟩⟩
  match vals, hl with
  | [y, x], hl =>
    refine effOk_of .bitrev _ (fun h => absurd h (by decide)) e he _ _ _ s (bitrev_effOk y x hpre s)
      fun u hq hm har => ?_
    have hO := out_inMem bitrev_outIn hl hpre hI hm har
    have har : ArgRegs [y, x] [] u := har
    have h0 : u.a 0 = y >>> 1 := har.1 0 (by simp) 0 rfl
    have h1 : u.a 1 = x >>> 1 := har.1 1 (by simp) 1 rfl
    show Vspa.Proofs.Pre ((kentry u).a 0) ((kentry u).a 1) ∧ ((kentry u).a 0).toNat + 2048 ≤ _ ∧ ((kentry u).a 1).toNat + 2048 ≤ _
    rw [(kentry_regs u hq).1]
    have hX : x.toNat / 2 + 2047 < Target.dataHalves := hI.reads _ (show x.toNat / 2 ≤ _ ∧ _ < x.toNat / 2 + 2048 from ⟨by omega, by omega⟩)
    refine ⟨by rw [h0, h1]; exact hpre.1, lines_end (n := 32) (by decide) hO, ?_⟩
    rw [h1, toNat_shr1]; omega

theorem vecAdd_fokM : FOk (ksOf e) Mir.vecAdd := by
  refine ⟨⟨vecAdd_semReads, vecAdd_outIn⟩, fun vals hl s hpre hI => ⟨effOf e .vecAdd, ksOf_lookup e .vecAdd, ?_⟩⟩
  match vals, hl with
  | [y, x, b, n], hl =>
    refine effOk_of .vecAdd _ (fun h => absurd h (by decide)) e he _ _ _ s (vecAdd_effOk y x b n hpre s)
      fun u hq hm har => ?_
    have hO := out_inMem vecAdd_outIn hl hpre hI hm har
    have har : ArgRegs [y, x, b] [n] u := har
    have h0 : u.a 0 = y >>> 1 := har.1 0 (by simp) 0 rfl
    have h1 : u.a 1 = x >>> 1 := har.1 1 (by simp) 1 rfl
    have h2 : u.a 2 = b >>> 1 := har.1 2 (by simp) 2 rfl
    have h3 : u.g 0 = n := har.2 0 (by simp)
    show AdPre ((kentry u).a 1) ((kentry u).a 2) ((kentry u).a 0) ((kentry u).g 0).toNat ∧ ((kentry u).a 0).toNat + 64 * ((kentry u).g 0).toNat ≤ _ ∧
      ((kentry u).a 1).toNat + 64 * ((kentry u).g 0).toNat ≤ _ ∧ ((kentry u).a 2).toNat + 64 * ((kentry u).g 0).toNat ≤ _
    rw [(kentry_regs u hq).1, (kentry_regs u hq).2]
    have np : 0 < n.toNat := hpre.1.n_pos
    have hX : x.toNat / 2 + 64 * n.toNat - 1 < Target.dataHalves :=
      hI.reads _ (.inl (show x.toNat / 2 ≤ _ ∧ _ < x.toNat / 2 + 64 * n.toNat from ⟨by omega, by omega⟩))
    have hB : b.toNat / 2 + 64 * n.toNat - 1 < Target.dataHalves :=
      hI.reads _ (.inr (show b.toNat / 2 ≤ _ ∧ _ < b.toNat / 2 + 64 * n.toNat from ⟨by omega, by omega⟩))
    refine ⟨by rw [h0, h1, h2, h3]; exact hpre.1, lines_end (by rw [h3]; exact np) hO, ?_, ?_⟩
    · rw [h1, h3, toNat_shr1]; omega
    · rw [h2, h3, toNat_shr1]; omega

theorem vecMul_fokM : FOk (ksOf e) Mir.vecMul := by
  refine ⟨⟨vecMul_semReads, vecMul_outIn⟩, fun vals hl s hpre hI => ⟨effOf e .vecMul, ksOf_lookup e .vecMul, ?_⟩⟩
  match vals, hl with
  | [y, x, b, n], hl =>
    refine effOk_of .vecMul _ (fun h => absurd h (by decide)) e he _ _ _ s (vecMul_effOk y x b n hpre s)
      fun u hq hm har => ?_
    have hO := out_inMem vecMul_outIn hl hpre hI hm har
    have har : ArgRegs [y, x, b] [n] u := har
    have h0 : u.a 0 = y >>> 1 := har.1 0 (by simp) 0 rfl
    have h1 : u.a 1 = x >>> 1 := har.1 1 (by simp) 1 rfl
    have h2 : u.a 2 = b >>> 1 := har.1 2 (by simp) 2 rfl
    have h3 : u.g 0 = n := har.2 0 (by simp)
    show MuPre ((kentry u).a 1) ((kentry u).a 2) ((kentry u).a 0) ((kentry u).g 0).toNat ∧ ((kentry u).a 0).toNat + 64 * ((kentry u).g 0).toNat ≤ _ ∧
      ((kentry u).a 1).toNat + 64 * ((kentry u).g 0).toNat ≤ _ ∧ ((kentry u).a 2).toNat + 64 * ((kentry u).g 0).toNat ≤ _
    rw [(kentry_regs u hq).1, (kentry_regs u hq).2]
    have np : 0 < n.toNat := hpre.1.n_pos
    have hX : x.toNat / 2 + 64 * n.toNat - 1 < Target.dataHalves :=
      hI.reads _ (.inl (show x.toNat / 2 ≤ _ ∧ _ < x.toNat / 2 + 64 * n.toNat from ⟨by omega, by omega⟩))
    have hB : b.toNat / 2 + 64 * n.toNat - 1 < Target.dataHalves :=
      hI.reads _ (.inr (show b.toNat / 2 ≤ _ ∧ _ < b.toNat / 2 + 64 * n.toNat from ⟨by omega, by omega⟩))
    refine ⟨by rw [h0, h1, h2, h3]; exact hpre.1, lines_end (by rw [h3]; exact np) hO, ?_, ?_⟩
    · rw [h1, h3, toNat_shr1]; omega
    · rw [h2, h3, toNat_shr1]; omega

/-- **A kernel of the project is one as the translation proof wants it.** -/
theorem own_fokM (i : Fin O.list.length) : FOk (ksOf e) O.list[i].g := by
  have hk := O.list[i].sym
  refine ⟨⟨O.list[i].reads, fun vals hl m hp u hm har x hx => ?_⟩, fun vals hl s hpre hI => ⟨effOf e (.own i), ?_, ?_⟩⟩
  · rw [← hm] at hp ⊢
    exact O.list[i].out_in ⟨hl, har, hp⟩ ((Own.outAt i u x).mp hx)
  · rw [← hk]; exact ksOf_lookup e (.own i)
  · refine effOk_of (.own i) _ id e he _ _ _ s (fun u hu har => ?_) fun u hq hm har => ?_
    · exact O.list[i].call_eff hu ⟨hl, har, by rw [show u.mem = s.mem from hu.mem]; exact hpre⟩
    · rw [kentry_eq u hq]
      have hA : Argued O.list[i].g vals { u with trap := false, jump := none } := ⟨hl, har, by rw [show ({ u with trap := false, jump := none } : St).mem = s.mem from hm]; exact hpre⟩
      refine ⟨O.list[i].pre_of hA, ?_⟩
      show O.list[i].g.InMem (O.list[i].vals _) u.mem
      rw [O.list[i].vals_eq hA, hm]; exact hI

end Mir

/-- The joint run is deterministic: it stops in one state. -/
theorem StepsM.stop_unique {prog : Array Op} {I : Image} {fl : Ker → St → MSt → Word × FlagY}
    {s t u : St} {m n r : MSt} (h : StepsM prog I fl s m t n) (h' : StepsM prog I fl s m u r)
    (ht : Stopped prog t) (hu : Stopped prog u) : t = u ∧ n = r := by
  induction h with
  | refl s m =>
    cases h' with
    | refl => exact ⟨rfl, rfl⟩
    | op _ ho _ => rw [ht.2] at ho; cases ho
    | call _ h _ _ _ _ => rw [ht.1] at h; cases h
  | op h1 h2 _ ih =>
    cases h' with
    | refl => rw [hu.2] at h2; cases h2
    | op _ h2' r => rw [h2] at h2'; cases h2'; exact ih r ht
    | call _ h _ _ _ _ => rw [h1] at h; cases h
  | call k h1 h2 _ h3 _ ih =>
    cases h' with
    | refl => rw [hu.1] at h1; cases h1
    | op h _ _ => rw [h1] at h; cases h
    | call k' _ h2' _ h3' r =>
      rw [h2] at h2'
      have hk : k = k' := Ker.sym_inj (by injection h2' with h; injection h)
      subst hk
      rw [h3] at h3'; cases h3'
      exact ih r ht

end Vspa.Backend
