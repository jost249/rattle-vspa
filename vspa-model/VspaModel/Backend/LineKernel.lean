/-
A kernel from its description (docs/PROOFS.md, "Line kernels"): text, shape and one formula for an element give a `FullKernel` (docs/OWN_KERNELS.md), with contract, meaning for the caller,
conditions of the call and stores.

The routine is `void f(out, in0, in1, …, n)`: the pointers in `a0`, `a1`, … at the start of a line, the number of rounds in `g0`.
-/
import VspaModel.Backend.FullKernel
import VspaModel.Backend.CopyClause
import VspaModel.Proofs.LineLanes
import VspaModel.Proofs.LineText

namespace Vspa.Backend
open Vspa.Proofs Mir
open Vspa.Machine (MProg Reg)
open Vspa.Machine.Lines (Shape Buf Env wantW accepts Room CountOk)

/-- How far the steps of a line kernel may go behind its pointers: 16 lines behind the lines that the shape counts. In half-words. -/
def _root_.Vspa.Machine.Lines.Shape.reaches (sh : Shape) : List Vspa.Machine.Walk.Reach :=
  ⟨sh.out, 1024 + 64 * sh.rest, 64 * sh.outU⟩ :: sh.bufs.map fun b => ⟨b.ptr, 1024 + 64 * b.ahead, if b.fixed then 0 else 64 * sh.unit⟩

/-- There is a line behind every pointer. -/
def _root_.Vspa.Machine.Lines.Shape.allUsed (sh : Shape) : Bool :=
  decide (0 < sh.outU + sh.rest) && sh.bufs.all fun b => if b.fixed then decide (0 < b.ahead) else decide (0 < sh.unit + b.ahead)

/-- What an author gives. The proofs that are `by decide +kernel` run the checks. -/
structure LineKernel where
  source : String
  prog : MProg
  entry : String
  pc : Nat
  /-- For the check of the lines (`line_plan_of%`) and for that of the stores (`plan_of%`). -/
  plan : Vspa.Machine.Walk.Plan
  splan : Vspa.Machine.Walk.Plan
  shape : Shape
  /-- Word `j` of line `i` of the output, from the lines of the inputs. For a sum (`Shape.sum`) `i` is the number of lines that are added up. -/
  el : Env → Nat → Nat → Word
  label : prog.labels.lookup entry = some pc
  taken : accepts prog.code prog.loopEnd plan pc shape = true
  /-- `el` is what the shape's terms say. -/
  word : ∀ e i j, j < 32 → wantW (e.withSum shape.sum) shape i j = el e i j
  /-- `el` looks only at the lines that the contract lets it see. -/
  sees : ∀ (n : Nat) (e e' : Env), (∀ b bf i w, shape.bufs[b]? = some bf → i < bf.lines shape n → w < 32 → e b i w = e' b i w) →
    ∀ i j, i < shape.lines n → j < 32 → el e (shape.at n i) j = el e' (shape.at n i) j
  stored : Vspa.Machine.Walk.okAreas prog.code prog.loopEnd splan pc [⟨⟨true, 0⟩, true, shape.rest, shape.outU⟩] = true
  /-- Every step of a pointer stays near its buffer: then it fits the chip's address registers for every buffer in the data memory (`FullKernel.steps`). -/
  stepped : (Vspa.Machine.Walk.okSteps prog.code prog.loopEnd plan pc shape.reaches && shape.allUsed) = true := by decide +kernel
  counts : plan.count = some ⟨false, 0⟩ ∧ splan.count = some ⟨false, 0⟩
  ptrs : shape.out = ⟨true, 0⟩ ∧ shape.bufs.map (·.ptr) = (List.range shape.bufs.length).map fun b => ⟨true, b + 1⟩
  /-- Few pointers, caller-saved registers, and buffers that end in the address space. -/
  small : (decide (shape.bufs.length ≤ 5) && shape.clob.all (fun r => if r.isA then decide (r.n < 12) else decide (r.n < 8)) &&
    decide (shape.outU * 65536 + shape.rest ≤ 2 ^ 24) && shape.bufs.all fun b => decide (shape.unit * 65536 + b.ahead ≤ 2 ^ 24)) = true
  /-- No bundle sets control register 4, 15 or 22; or `okModes` follows the FFT switches in 15. -/
  modes : Vspa.Machine.Modes.keeps prog.code = true ∨ Vspa.Machine.Walk.okModes prog.code prog.loopEnd plan pc = true

namespace LineKernel
variable (k : LineKernel)

/-- Pointers of the call. -/
def nb : Nat := k.shape.bufs.length

theorem small' : k.nb ≤ 5 ∧ (∀ r ∈ k.shape.clob, if r.isA then r.n < 12 else r.n < 8) ∧ k.shape.outU * 65536 + k.shape.rest ≤ 2 ^ 24 ∧
    ∀ b ∈ k.shape.bufs, k.shape.unit * 65536 + b.ahead ≤ 2 ^ 24 := by
  have h := k.small
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, fun r hr => ?_, h3, h4⟩
  have := h2 r hr
  split at this <;> rename_i e <;> simpa [e] using this

theorem ptr_of {b : Nat} {bf : Buf} (h : k.shape.bufs[b]? = some bf) : bf.ptr = ⟨true, b + 1⟩ := by
  have hb : b < k.shape.bufs.length := (List.getElem?_eq_some_iff.mp h).1
  have := congrArg (·[b]?) k.ptrs.2
  simp only [List.getElem?_map, h, List.getElem?_range hb, Option.map_some] at this
  exact Option.some.inj this

theorem lines_small {n : Nat} (hn : n ≤ 65536) : k.shape.lines n ≤ 2 ^ 24 ∧ ∀ b ∈ k.shape.bufs, b.lines k.shape n ≤ 2 ^ 24 := by
  obtain ⟨-, -, h3, h4⟩ := k.small'
  have hm : k.shape.unit * n ≤ k.shape.unit * 65536 := Nat.mul_le_mul_left _ hn
  have ho : k.shape.outU * n ≤ k.shape.outU * 65536 := Nat.mul_le_mul_left _ hn
  refine ⟨by unfold Shape.lines; omega, fun b hb => ?_⟩
  have := h4 b hb
  unfold Buf.lines
  split <;> omega

/-! ## The contract in the registers -/

/-- The precondition, on addresses of half words: at the start of a line, and each input apart from the output or, where the shape allows it, the same. -/
structure Pre (a : Nat → Word) (n : Nat) : Prop where
  pos : 0 < n
  le : n ≤ 65536
  out : (a 0).toNat % 64 = 0 ∧ (a 0).toNat + 64 * k.shape.lines n ≤ 2 ^ 32
  bufs : ∀ b bf, k.shape.bufs[b]? = some bf → (a (b + 1)).toNat % 64 = 0 ∧ (a (b + 1)).toNat + 64 * bf.lines k.shape n ≤ 2 ^ 32 ∧
    ((bf.over = true ∧ bf.fixed = false ∧ a (b + 1) = a 0) ∨ (a (b + 1)).toNat + 64 * bf.lines k.shape n ≤ (a 0).toNat ∨
      (a 0).toNat + 64 * k.shape.lines n ≤ (a (b + 1)).toNat)

/-- The lines of the inputs, by a memory of words. -/
def lineEnv (a : Nat → Word) (mem : Nat → Word) : Env := fun b i w => mem ((a (b + 1)).toNat / 2 + 32 * i + w)

def spec : KernelSpec where
  code := k.prog.code
  labels := k.prog.labels
  loopEnd := k.prog.loopEnd
  entry := k.entry
  nA := k.nb + 1
  nG := 1
  clobA := (k.shape.clob.filter (·.isA)).map (·.n)
  clobG := (k.shape.clob.filter (!·.isA)).map (·.n)
  pre v := k.Pre v.a (v.g 0).toNat
  post v w :=
    (∀ g, g < 32 * k.shape.lines (v.g 0).toNat → w.mem ((v.a 0).toNat / 2 + g) = k.el (lineEnv v.a v.mem) (k.shape.at (v.g 0).toNat (g / 32)) (g % 32)) ∧
    ∀ x, (x < (v.a 0).toNat / 2 ∨ (v.a 0).toNat / 2 + 32 * k.shape.lines (v.g 0).toNat ≤ x) → w.mem x = v.mem x
  args_ok := ⟨Nat.succ_le_succ k.small'.1, by decide⟩
  clob_ok := by
    have h := k.small'.2.1
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_map, List.mem_filter]
    constructor
    · rintro _ ⟨r, ⟨hr, e⟩, rfl⟩; have := h r hr; rwa [if_pos e] at this
    · rintro _ ⟨r, ⟨hr, e⟩, rfl⟩; have := h r hr; rwa [if_neg (by simpa using e)] at this
  pre_args := fun v w ha hg _ _ h => by
    have e0 := ha 0 (Nat.succ_pos _)
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [hg 0 (by decide)] at h1 h2 h3 h4
    rw [e0] at h3
    refine ⟨h1, h2, h3, fun b bf hb => ?_⟩
    have := h4 b bf hb
    rw [e0, ha (b + 1) (Nat.succ_lt_succ (List.getElem?_eq_some_iff.mp hb).1)] at this
    exact this
  idle := true
  rest := true

theorem holds : k.spec.Holds := by
  intro p hp s hs hau hpre
  obtain ⟨file, bundles, code, labels, le⟩ := p
  cases hp
  obtain ⟨h1, h2, h3, h4⟩ := hpre
  have eo : s.reg k.shape.out = s.a[0]! := by rw [k.ptrs.1]; rfl
  have eb : ∀ b bf, k.shape.bufs[b]? = some bf → s.reg bf.ptr = s.a[b + 1]! := fun b bf h => by rw [k.ptr_of h]; rfl
  obtain ⟨t, t1, t2, t3, t4, t5, t6, -, -, t9⟩ := Vspa.Machine.Lines.run_lines ⟨file, bundles, k.prog.code, k.prog.labels, k.prog.loopEnd⟩ k.plan k.shape k.entry k.pc k.label k.taken s hs (hau rfl)
    (s.g[0]!).toNat ⟨fun r hr => by rw [k.counts.1] at hr; cases hr; rfl, h1, h2⟩
    ⟨by rw [eo]; exact h3, fun b hb => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hb
      rw [eb i b hi, eo]; exact h4 i b hi⟩ k.spec.clobA k.spec.clobG (fun r hr => by
      rw [List.contains_iff_mem]
      cases e : r.isA with
      | true => rw [if_pos rfl]; exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, e⟩, rfl⟩
      | false => rw [if_neg (by decide)]; exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by rw [e]; rfl⟩, rfl⟩)
  rw [eo] at t2 t3
  refine ⟨t, t1, ⟨fun g hg => (t2 g hg).trans ?_, t3⟩, t4, t5, t6, fun _ => t9⟩
  have hg : g < 32 * k.shape.lines (s.g[0]!).toNat := hg
  unfold Vspa.Machine.Lines.env
  rw [k.word _ _ _ (Nat.mod_lt _ (by decide))]
  refine k.sees (s.g[0]!).toNat _ _ (fun b bf i w hb _ _ => ?_) _ _ (by omega) (Nat.mod_lt _ (by decide))
  unfold Vspa.Machine.Lines.lineEnv lineEnv
  rw [hb, Option.getD_some, eb b bf hb]
  rfl

/-! ## The meaning for the caller, with byte addresses -/

/-- Line `i` of input `b`, by a memory of half words. -/
def callEnv (args : List Word) (m : Nat → Half) : Env := fun b i w => readWord m (argN args (b + 1) / 2 + 2 * (32 * i + w))

/-- The number of rounds, the last argument. -/
def rounds (args : List Word) : Nat := argN args (k.nb + 1)

/-- What input `b` asks for. -/
def bufConds (b : Nat) : List CallCond := match k.shape.bufs[b]? with
  | none => []
  | some bf =>
    let same := bf.over && !bf.fixed
    let r := if bf.fixed then 0 else 128 * k.shape.unit
    [{ name := s!"line{b + 1}", says := s!"input {b} starts at a line", form := .argMul (b + 1) 128 },
     { name := s!"apart{b + 1}", says := s!"input {b}, with the {bf.ahead} lines that are read ahead, and the output have no byte in common{if same then ", or start at one address" else ""}",
       form := .apartBy same (k.nb + 1) (b + 1) (128 * bf.ahead) r 0 (128 * k.shape.rest) (128 * k.shape.outU) }]

def conds : List CallCond :=
  { name := "count", says := "there is a round, and not more than 65536", form := .argIn (k.nb + 1) 1 65536 } ::
  { name := "line0", says := "the output starts at a line", form := .argMul 0 128 } :: (List.range k.nb).flatMap k.bufConds

def g : Mir.Foreign where
  sym := kernelSym k.spec
  kinds := List.replicate (k.nb + 1) .ptr ++ [.int]
  pre args m := ∀ c ∈ k.conds, c.form.holds args m
  reads args h := ∃ b bf, k.shape.bufs[b]? = some bf ∧ argN args (b + 1) / 2 ≤ h ∧ h < argN args (b + 1) / 2 + 64 * bf.lines k.shape (k.rounds args)
  result := false
  sem args m := (0#32, (List.range (32 * k.shape.lines (k.rounds args))).flatMap fun g => wordWrites (argN args 0 / 2 + 2 * g) (k.el (callEnv args m) (k.shape.at (k.rounds args) (g / 32)) (g % 32)))

/-- `pre`, in numbers. -/
structure Says (vals : List Word) : Prop where
  count : 1 ≤ k.rounds vals ∧ k.rounds vals ≤ 65536
  out : argN vals 0 % 128 = 0
  bufs : ∀ b bf, k.shape.bufs[b]? = some bf → argN vals (b + 1) % 128 = 0 ∧
    (((bf.over && !bf.fixed) = true ∧ argN vals (b + 1) = argN vals 0) ∨ argN vals (b + 1) + 128 * bf.lines k.shape (k.rounds vals) ≤ argN vals 0 ∨
      argN vals 0 + 128 * k.shape.lines (k.rounds vals) ≤ argN vals (b + 1))

theorem says {vals : List Word} {m : Nat → Half} (h : k.g.pre vals m) : k.Says vals := by
  refine ⟨h _ (List.mem_cons_self ..), h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun b bf hb => ?_⟩
  have hlt : b < k.nb := (List.getElem?_eq_some_iff.mp hb).1
  have H : ∀ c ∈ k.bufConds b, c.form.holds vals m := fun c hc =>
    h c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨b, List.mem_range.mpr hlt, hc⟩)))
  unfold bufConds at H
  rw [hb] at H
  refine ⟨H _ (List.mem_cons_self ..), ?_⟩
  have := H _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  dsimp only [CallForm.holds] at this
  change ((bf.over && !bf.fixed) = true ∧ _) ∨ _ + (_ + _ * k.rounds vals) ≤ _ ∨ _ + (_ + _ * k.rounds vals) ≤ _ at this
  rw [Nat.mul_assoc 128] at this
  have e1 : 128 * bf.lines k.shape (k.rounds vals) = 128 * bf.ahead + (if bf.fixed then 0 else 128 * k.shape.unit) * k.rounds vals := by
    unfold Buf.lines
    split
    · rw [Nat.zero_mul, Nat.add_zero]
    · rw [Nat.mul_add, Nat.mul_assoc, Nat.add_comm]
  have e2 : 128 * k.shape.lines (k.rounds vals) = 128 * k.shape.rest + 128 * (k.shape.outU * k.rounds vals) := by unfold Shape.lines; rw [Nat.mul_add, Nat.add_comm]
  rw [e1, e2]
  exact this

theorem flatMap_same {α β : Type} {l : List α} {f f' : α → List β} (h : ∀ x ∈ l, f x = f' x) : l.flatMap f = l.flatMap f' := by
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left h]

theorem ptrVals : ∀ (n : Nat) (vals : List Word), vals.length = n + 1 →
    (kindVals .ptr (List.replicate n .ptr ++ [.int]) vals = vals.take n) ∧ kindVals .int (List.replicate n .ptr ++ [.int]) vals = [vals.getD n 0#32]
  | 0, [v], _ => ⟨rfl, rfl⟩
  | n + 1, v :: vs, h => by
    obtain ⟨h1, h2⟩ := ptrVals n vs (Nat.succ.inj h)
    refine ⟨?_, h2⟩
    show v :: kindVals .ptr (List.replicate n .ptr ++ [.int]) vs = _
    rw [h1]; rfl

/-- The registers of the call. -/
theorem argued {vals : List Word} {u : St} (h : Argued k.g vals u) :
    (∀ i, i ≤ k.nb → (u.kview.a i).toNat = argN vals i / 2) ∧ (u.kview.g 0).toNat = k.rounds vals ∧ k.Says vals := by
  have hl : vals.length = (k.nb + 1) + 1 := by rw [h.len]; simp [g]
  obtain ⟨e1, e2⟩ := ptrVals (k.nb + 1) vals hl
  have hr : ArgRegs (kindVals .ptr (List.replicate (k.nb + 1) .ptr ++ [.int]) vals) (kindVals .int (List.replicate (k.nb + 1) .ptr ++ [.int]) vals) u := h.regs
  rw [e1, e2] at hr
  have h5 := k.small'.1
  refine ⟨fun i hi => ?_, ?_, k.says h.pre⟩
  · have hi' : i < (vals.take (k.nb + 1)).length := by rw [List.length_take]; omega
    have := hr.1 i hi' ⟨i, by omega⟩ rfl
    show (if h : i < 20 then u.a ⟨i, h⟩ else 0#32).toNat = _
    rw [dif_pos (by omega), this, toNat_shr1, List.getElem_take]
    unfold argN
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  · exact congrArg BitVec.toNat (hr.2 0 Nat.one_pos)

/-- The memory that the contract sees is the caller's. -/
theorem env_eq {vals : List Word} {u : St} (h : Argued k.g vals u) (mem : Nat → Word) (hm : ∀ w, mem w = readWord u.mem (2 * w)) (n i j : Nat) (hi : i < k.shape.lines n) (hj : j < 32) :
    k.el (lineEnv u.kview.a mem) (k.shape.at n i) j = k.el (callEnv vals u.mem) (k.shape.at n i) j := by
  obtain ⟨h1, -, h3⟩ := k.argued h
  refine k.sees n _ _ (fun b bf i w hb _ _ => ?_) i j hi hj
  have hlt : b < k.nb := (List.getElem?_eq_some_iff.mp hb).1
  unfold lineEnv callEnv
  rw [hm, h1 (b + 1) (by omega)]
  have := (h3.bufs b bf hb).1
  congr 1
  omega

theorem full_pre {vals : List Word} {u : St} (h : Argued k.g vals u) : k.Pre u.kview.a (u.kview.g 0).toNat := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := k.argued h
  obtain ⟨s1, s2⟩ := k.lines_small h3.2
  have lt : ∀ i, argN vals i < 2 ^ 32 := fun i => (vals.getD i 0#32).isLt
  have l0 := lt 0
  have e0 := h1 0 (Nat.zero_le _)
  rw [h2]
  refine ⟨h3.1, h3.2, by rw [e0]; omega, fun b bf hb => ?_⟩
  have hlt : b < k.nb := (List.getElem?_eq_some_iff.mp hb).1
  have eb := h1 (b + 1) (by omega)
  have l1 := lt (b + 1)
  have := s2 bf (List.mem_of_getElem? hb)
  obtain ⟨c1, c2⟩ := h5 b bf hb
  rw [e0, eb]
  refine ⟨by omega, by omega, ?_⟩
  rcases c2 with ⟨c3, c4⟩ | c | c
  · rw [Bool.and_eq_true] at c3
    exact .inl ⟨c3.1, by simpa using c3.2, BitVec.eq_of_toNat_eq (by rw [e0, eb, c4])⟩
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (by omega))

/-- **The kernel, as a program's theorem takes it.** -/
def full : FullKernel where
  g := k.g
  spec := k.spec
  source := k.source
  sym := rfl
  holds := k.holds
  rest := rest_of_spec k.holds rfl
  reads := ⟨fun args m m' _ h c hc => by
      have h := h c hc
      revert hc h
      unfold conds bufConds
      simp only [List.mem_cons, List.mem_flatMap]
      rintro (rfl | rfl | ⟨b, -, hc⟩) h
      · exact h
      · exact h
      · split at hc
        · cases hc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> exact h, fun args m m' hpre h => by
      have hs := k.says hpre
      show ((0#32 : Word), _) = (0#32, _)
      refine congrArg _ (flatMap_same fun g hg => ?_)
      rw [List.mem_range] at hg
      refine congrArg _ (k.sees (k.rounds args) _ _ (fun b bf i w hb hi hw => ?_) _ _ (by omega) (Nat.mod_lt _ (by decide)))
      have := (hs.bufs b bf hb).1
      unfold callEnv
      refine readWord_congr _ _ _ (by omega) (h _ ⟨b, bf, hb, by omega, by omega⟩) (h _ ⟨b, bf, hb, by omega, by omega⟩)⟩
  even := fun vals m h p hp => by
    have hs := k.says h
    unfold kindVals at hp
    obtain ⟨⟨c, q⟩, hc, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hz, hk⟩ := List.mem_filter.mp hc
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hz
    obtain ⟨z1, z2⟩ := List.getElem?_zip_eq_some.mp hi
    have e : q.toNat = argN vals i := by unfold argN; rw [List.getD_eq_getElem?_getD, z2]; rfl
    have hle : i ≤ k.nb := by
      refine Nat.le_of_not_lt fun hlt => ?_
      have : (List.replicate (k.nb + 1) CArg.ptr ++ [.int])[i]? = some c := z1
      rw [List.getElem?_append_right (by rw [List.length_replicate]; omega)] at this
      have hc := List.mem_singleton.mp (List.mem_of_getElem? this)
      rw [hc] at hk; cases hk
    show q.toNat % 2 = 0
    rw [e]
    cases i with
    | zero => have := hs.out; omega
    | succ b =>
      have := (hs.bufs b _ (List.getElem?_eq_getElem (show b < k.shape.bufs.length from hle))).1
      omega
  few := by
    have := k.small'.1
    simp only [g, List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
  fits := fun vals u unk h => k.full_pre h
  does := fun vals u unk w h hw => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := k.argued h
    refine ⟨fun i => ?_, fun h => nomatch h⟩
    obtain ⟨w1, w2⟩ := hw
    have e0 : ({ u.kview with memU := unk } : View).a 0 = u.kview.a 0 := rfl
    have w1 : ∀ g, g < 32 * k.shape.lines (u.kview.g 0).toNat → w.mem ((u.kview.a 0).toNat / 2 + g) = k.el (lineEnv u.kview.a u.kview.mem) (k.shape.at (u.kview.g 0).toNat (g / 32)) (g % 32) := w1
    have w2 : ∀ x, (x < (u.kview.a 0).toNat / 2 ∨ (u.kview.a 0).toNat / 2 + 32 * k.shape.lines (u.kview.g 0).toNat ≤ x) → w.mem x = readWord u.mem (2 * x) := w2
    rw [h1 0 (Nat.zero_le _), h2] at w1 w2
    show _ = readWord (applyWrites u.mem ((List.range (32 * k.shape.lines (k.rounds vals))).flatMap fun g => wordWrites (argN vals 0 / 2 + 2 * g) (k.el (callEnv vals u.mem) (k.shape.at (k.rounds vals) (g / 32)) (g % 32)))) (2 * i)
    rw [applyWrites_words _ _ (by omega)]
    by_cases hi : argN vals 0 / 2 / 2 ≤ i ∧ i < argN vals 0 / 2 / 2 + 32 * k.shape.lines (k.rounds vals)
    · have := w1 (i - argN vals 0 / 2 / 2) (by omega)
      rw [show argN vals 0 / 2 / 2 + (i - argN vals 0 / 2 / 2) = i by omega] at this
      rw [this, k.env_eq h u.kview.mem (fun _ => rfl) (k.rounds vals) _ _ (by omega) (Nat.mod_lt _ (by decide))]
      have e : 2 * i = argN vals 0 / 2 + 2 * (i - argN vals 0 / 2 / 2) := by omega
      rw [e]
      exact (readWord_words u.mem _ (by omega) (fun g => k.el (callEnv vals u.mem) (k.shape.at (k.rounds vals) (g / 32)) (g % 32)) _ (i - argN vals 0 / 2 / 2) (by omega)).symm
    · rw [w2 i (by omega)]
      refine readWord_congr _ _ _ (by omega) ?_ ?_ <;> exact (if_neg (by omega)).symm
  modes := k.modes.imp id fun hm => modes_given k.plan k.pc k.label hm fun vals u h => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := k.argued h
    have ec : countOf k.plan u = k.rounds vals := by unfold countOf; rw [k.counts.1]; exact h2
    rw [ec]; exact h3.1
  conds := k.conds
  covers := fun _ _ h => h
  stores := stores_checked k.splan _ k.pc k.label k.stored fun vals u h => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := k.argued h
    obtain ⟨s1, -⟩ := k.lines_small h3.2
    have l0 : argN vals 0 < 2 ^ 32 := (vals.getD 0 0#32).isLt
    have ec : countOf k.splan u = k.rounds vals := by unfold countOf; rw [k.counts.2]; exact h2
    have ea : (argOf u ⟨true, 0⟩).toNat = argN vals 0 / 2 := h1 0 (Nat.zero_le _)
    rw [ec]
    refine ⟨h3.1, fun a ha => ?_⟩
    obtain rfl := List.mem_singleton.mp ha
    have el : k.shape.rest + k.shape.outU * k.rounds vals = k.shape.lines (k.rounds vals) := Nat.add_comm _ _
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · show (argOf u ⟨true, 0⟩).toNat % 64 = 0; rw [ea]; omega
    · show (argOf u ⟨true, 0⟩).toNat + 64 * (k.shape.rest + k.shape.outU * k.rounds vals) < _; rw [ea, el]; omega
    · have hi : i < 64 / 2 * (k.shape.rest + k.shape.outU * k.rounds vals) := hi
      rw [el, show 64 / 2 = 32 from rfl] at hi
      show WordIn _ ((argOf u ⟨true, 0⟩).toNat / 2 + i)
      rw [ea]
      exact wordIn_run (argN vals 0 / 2) _ (by omega) _ i hi
  steps := steps_checked k.plan _ k.pc k.label (Bool.and_eq_true_iff.mp k.stepped).1 fun vals u h hI => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := k.argued h
    have ec : countOf k.plan u = k.rounds vals := by unfold countOf; rw [k.counts.1]; exact h2
    have hU := (Bool.and_eq_true_iff.mp k.stepped).2
    unfold Shape.allUsed at hU
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hU
    have hD : Target.dataHalves = 0x4000 := rfl
    have hW : 2 ^ Target.addrBits = 0x80000 := rfl
    have hp := h3.1
    rw [ec, hW]
    refine ⟨h3.1, fun a ha => ?_⟩
    have mul : ∀ c, 64 * c * k.rounds vals = 64 * (c * k.rounds vals) := fun c => Nat.mul_assoc ..
    have le : ∀ c, c ≤ c * k.rounds vals := fun c => Nat.le_mul_of_pos_right _ hp
    rcases List.mem_cons.mp ha with rfl | ha
    · have ea : (argOf u k.shape.out).toNat = argN vals 0 / 2 := by rw [k.ptrs.1]; exact h1 0 (Nat.zero_le _)
      have el : k.shape.lines (k.rounds vals) = k.shape.outU * k.rounds vals + k.shape.rest := rfl
      have l1 := le k.shape.outU
      obtain ⟨⟨q, hq, hq1⟩, -⟩ := wordIn_run (argN vals 0 / 2) (32 * k.shape.lines (k.rounds vals)) (by omega)
        (fun g => k.el (callEnv vals u.mem) (k.shape.at (k.rounds vals) (g / 32)) (g % 32)) (32 * k.shape.lines (k.rounds vals) - 1) (by omega)
      have hw : q.1 < Target.dataHalves := hI.writes q hq
      show (argOf u k.shape.out).toNat + (1024 + 64 * k.shape.rest + 64 * k.shape.outU * k.rounds vals) < _
      rw [ea, mul]; omega
    · obtain ⟨bf, hm, rfl⟩ := List.mem_map.mp ha
      obtain ⟨b, hb⟩ := List.getElem?_of_mem hm
      have hlt : b < k.nb := (List.getElem?_eq_some_iff.mp hb).1
      have ea : (argOf u bf.ptr).toNat = argN vals (b + 1) / 2 := by rw [k.ptr_of hb]; exact h1 (b + 1) (by omega)
      have l1 := le k.shape.unit
      have hu := hU.2 bf hm
      have el : bf.lines k.shape (k.rounds vals) = if bf.fixed then bf.ahead else k.shape.unit * k.rounds vals + bf.ahead := rfl
      have hr : 0 < bf.lines k.shape (k.rounds vals) → argN vals (b + 1) / 2 + 64 * bf.lines k.shape (k.rounds vals) - 1 < Target.dataHalves :=
        fun h0 => hI.reads _ ⟨b, bf, hb, by omega, by omega⟩
      show (argOf u bf.ptr).toNat + (1024 + 64 * bf.ahead + (if bf.fixed then 0 else 64 * k.shape.unit) * k.rounds vals) < _
      rw [ea]
      cases hf : bf.fixed with
      | true =>
        rw [hf] at el hu
        simp only [if_true, decide_eq_true_eq, Nat.zero_mul] at el hu ⊢
        have := hr (by omega); omega
      | false =>
        rw [hf] at el hu
        simp only [Bool.false_eq_true, if_false, decide_eq_true_eq] at el hu ⊢
        have := hr (by omega); rw [mul]; omega

end LineKernel
end Vspa.Backend
