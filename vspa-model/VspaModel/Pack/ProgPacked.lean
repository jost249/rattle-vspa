/-
The end-to-end theorem for any compiled and packed program (docs/PROOFS.md, link 12).

Here the program is data (`Prg`), and one
check (`Prg.ok`, `Prg.packOk`), evaluated by the kernel, gives every premise about the code: where
each function is, that it is in the fragment the translation proof covers, its stack need, and that
the packing keeps its blocks. So a build can write a file with the program and the certificate, and
Lean accepts it without a proof by hand.

- `Prg.packed`: called from C, the packed program does what `execG` says of the entry function's MIR,
  or ends in the panic of a failed stack check.
- `Prg.packed_returns`: with room on the stack and no function that checks its own frame, it returns.
- `Prg.packed_panics`, `Prg.packed_panic_exit`: without room it goes to the panic, and the panic exit gives C its `sp` and
  its registers back.

What is left to a user: that `execG` runs the MIR to a result on the guarded region (the source's
contract speaks of that), and that the C routines it calls have their effects (`ForeignsOk`).
-/
import VspaModel.Backend.KernelSteps
import VspaModel.Pack.BlockCheck
import VspaModel.Pack.Fall
import VspaModel.Pack.BareLeaf
import VspaModel.Pack.DirectEntry
import VspaModel.Backend.TranslationIndep
import VspaModel.Backend.EntryHomes
import VspaModel.Backend.Tables

variable [Vspa.Backend.Outs]

namespace Vspa.Pack.ProgPacked
open Vspa.Backend Vspa.Backend.Mir Vspa.Pack.BlockRun Vspa.Pack.BlockCheck

/-- A program as the driver links it: the functions in their order, which one C calls, the kinds of
C's arguments. `at_`, `need`, `frames` are the driver's numbers; `Prg.ok` checks them. -/
structure Prg where
  fns : List Fn
  /-- The place of the entry function in `fns`. -/
  ent : Nat
  kinds : List CArg
  /-- The first op of each function. -/
  at_ : List Nat
  /-- The static stack need of each function, in half-words. -/
  need : List Nat
  /-- At least the largest frame with its stack arguments. -/
  frames : Nat
  /-- The functions that check their own frame: those on call cycles, and what they call. -/
  chk : List String := []
  /-- The functions compiled with homes for their locals (docs/REGALLOC.md), each with its allocation. -/
  als : List (String × Alloc) := []
  /-- Some function has stack arrays. Every function is compiled with homes then. -/
  arr : Bool := false
  /-- The entry function is all of the program, and is to be a leaf without stub, frame and stack check (Pack/BareLeaf.lean),
  if `bareOn` finds that it can. -/
  bare : Bool := false
  /-- The entry function is all of the program, and is to be called from C without stub and stack check, C routines and all (Pack/DirectEntry.lean),
  if `directOn` finds that it can. The room on the stack is then a premise of every theorem, and `ok` does not hold. -/
  direct : Bool := false
  /-- The tables that the program reads (Backend/Tables.lean). No theorem says that the image has them, so `ok` and `directOn` hold for none. -/
  tables : List Table := []

/-- The constants the driver writes as immediates in a function with homes. -/
def immFit (op : Binary) (v : Word) : Bool := Nat.blt v.toNat 32768 || op.wideImm || op == .or

omit [Vspa.Backend.Outs] in
theorem placed_append {pre l post : List Op} :
    Placed (pre ++ (l ++ post)).toArray pre.length l := by
  intro i hi
  rw [List.getElem?_toArray, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

namespace Prg
variable (p : Prg)

def byName (xs : List Nat) (n : String) : Nat :=
  match (p.fns.zip xs).find? (fun x => x.1.name == n) with
  | some x => x.2
  | none => 0

def fnAt (n : String) : Nat := p.byName p.at_ n
def needAt (n : String) : Nat := p.byName p.need n
def chkF (n : String) : Bool := p.chk.contains n

def entry : Fn := p.fns.getD p.ent ⟨"", 0, 0, []⟩
/-- The functions that may be called, with their number of parameters. -/
def ar (n : String) : Option Nat := (p.fns.find? (·.name == n)).map (·.params)
def alOf (n : String) : Option Alloc := p.als.lookup n
def entryAl : Alloc := (p.alOf p.entry.name).getD {}
/-- The entry's need, with the arguments the stub puts on the stack. -/
def needE : Nat := p.needAt p.entry.name + 2 * (p.kinds.length - 6)
/-- The registers of C that the stub keeps for the panic exit, each with its word. -/
def kept : List (Nat × Nat) := keptOf p.als
def ovfAt : Nat := (cEntryH p.kept 0 0 p.kinds 0#32 0 0).length
def panicAt : Nat := p.ovfAt - (panicBack p.kept).length
/-- `sp` as the stub leaves it, for the `sp` at the call from C: a line above the words it saved. -/
def spAt (p : Prg) (sp : Word) : Word := homesSp p.kept sp

def stub (lim : Word) : List Op := cEntryH p.kept 0 (p.fnAt p.entry.name) p.kinds lim p.needE p.ovfAt
def code (lim : Word) (ovf : Nat) (f : Fn) : List Op :=
  match p.alOf f.name with
  | none => f.code .soft p.fnAt (p.fnAt f.name) p.panicAt lim ovf (p.chkF f.name)
  | some al => f.codeH al immFit p.fnAt (p.fnAt f.name) p.panicAt lim ovf (p.chkF f.name)

/-- The linked program: `compile`'s output (compared where the certificate is made). -/
def ops (lim : Word) : List Op :=
  p.stub lim ++ (ovfCode p.panicAt ++ p.fns.flatMap (p.code lim p.ovfAt))

/-- Every function starts where `at_` says, one behind the other. -/
def placedOk (lim : Word) : Nat → List Fn → Bool
  | _, [] => true
  | a, f :: r => Nat.beq (p.fnAt f.name) a && placedOk lim (a + (p.code lim p.ovfAt f).length) r

/-- What the translation proof asks of one function. -/
def fnOk (f : Fn) : Bool :=
  (match p.alOf f.name with
    | none => Stmt.okCL p.ar f.locals 0 f.body && Nat.ble f.params f.locals && defAssigned f && !p.arr
    | some al => f.homesOk p.ar p.arr al) &&
  (match p.ar f.name with | some q => Nat.beq f.params q | none => false) &&
  needCheck p.chkF p.needAt f && Nat.ble (f.frame.size + f.maxA) p.frames

/-- **The program is one the proof covers**, whether it is packed with the stub or without. -/
def okP (lim : Word) : Bool :=
  Nat.beq (p.stub lim).length p.ovfAt && p.placedOk lim (p.ovfAt + 6) p.fns && p.fns.all p.fnOk &&
  Nat.blt p.ent p.fns.length && Nat.ble p.entry.params p.kinds.length &&
  (List.range p.kinds.length).all (fun i => (cSlot p.kinds i).1 || Nat.blt (cSlot p.kinds i).2 6) &&
  Nat.blt (p.ops lim).length 4294967296 && Nat.ble p.needE 1073741824 &&
  Nat.ble p.ovfAt 4294967295

/-- **The program is one the proof covers**, packed with the stub, or as a leaf that needs no stack. -/
def ok (lim : Word) : Bool := (!p.direct && p.tables.isEmpty) && p.okP lim

/-- The program without stub, frame and stack check. -/
def bareOps : List Op := bareCode p.entryAl immFit p.fnAt p.entry (p.fnAt p.entry.name) p.panicAt p.kinds

/-- Is `bareOps` what is packed? It has to be as long as `ops`, so that nothing about places depends on this. -/
def bareOn (lim : Word) : Bool :=
  p.bare && (!p.arr && (p.alOf p.entry.name).isSome && Nat.beq p.bareOps.length (p.ops lim).length &&
    p.entry.bareOk p.entryAl immFit p.fnAt (p.fnAt p.entry.name) p.panicAt p.kinds p.bareOps)

/-- Where the function starts in `directOps`: the code ends where `ops` does. -/
def directAt (lim : Word) : Nat := (p.ops lim).length - (directFn p.entryAl immFit p.fnAt p.entry 0 p.panicAt).length

/-- The program without stub and stack check, for an entry that calls C routines only. -/
def directOps (lim : Word) : List Op := directCode p.entryAl immFit p.fnAt p.entry (p.directAt lim) p.panicAt p.kinds

/-- Is `directOps` what is packed? -/
def directOn (lim : Word) : Bool :=
  (p.direct && p.tables.isEmpty) && (!p.bare && !p.arr && (p.alOf p.entry.name).isSome && Nat.beq (p.directOps lim).length (p.ops lim).length &&
    p.entry.directOk p.entryAl (p.directAt lim) p.kinds (p.directOps lim))

/-- What is packed: with homes, a `nop` stands for each jump to the next line (Pack/Fall.lean). Every op keeps its place. A leaf
that needs no stub has its own form. -/
def opsF (lim : Word) : List Op := if p.bareOn lim then Fall.fall 0 p.bareOps else if p.directOn lim then Fall.fall 0 (p.directOps lim) else match p.als with
  | [] => p.ops lim
  | _ :: _ => Fall.fall 0 (p.ops lim)

def blks (cs : Packing) (lim : Word) : List Blk := (mkBlks cs (p.opsF lim)).getD []

/-- **The packing keeps the program's blocks**, and the entry and the panic, if there is one, start blocks. -/
def packOk (cs : Packing) (lim : Word) : Bool :=
  checkCert cs (p.opsF lim) && (isStart (p.blks cs lim) 0 && (p.bareOn lim || p.directOn lim || isStart (p.blks cs lim) p.ovfAt))

/-- How many entries of the hardware return stack the program needs: one if it calls a kernel or `rattle_panic`, none otherwise. The
program's own calls take none, as they link in a register; and neither the kernels nor the images' `rattle_panic` call
anything. C's own return address is on the stack already when the program starts. -/
def returns (p : Prg) (lim : Word) : Nat := if (p.opsF lim).any fun | .jsrExt _ => true | _ => false then 1 else 0

omit [Vspa.Backend.Outs] in
theorem returns_le (p : Prg) (lim : Word) : p.returns lim ≤ 1 := by unfold returns; split <;> decide

omit [Vspa.Backend.Outs] in
theorem ok_P {p : Prg} {lim : Word} (h : p.ok lim = true) : p.okP lim = true := by
  unfold ok at h; rw [Bool.and_eq_true] at h; exact h.2

omit [Vspa.Backend.Outs] in
theorem ok_nd {p : Prg} {lim : Word} (h : p.ok lim = true) : p.directOn lim = false := by
  unfold ok at h; rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h; unfold directOn; rw [h.1.1, Bool.false_and, Bool.false_and]

omit [Vspa.Backend.Outs] in
theorem opsF_length (p : Prg) (lim : Word) : (p.opsF lim).length = (p.ops lim).length := by
  unfold opsF; split
  · next h =>
    simp only [bareOn, Bool.and_eq_true, Nat.beq_eq] at h
    exact (Fall.length_fall _ _).trans h.2.1.2
  split
  · next h =>
    simp only [directOn, Bool.and_eq_true, Nat.beq_eq] at h
    exact (Fall.length_fall _ _).trans h.2.1.2
  · split
    · rfl
    · exact Fall.length_fall _ _

/-- A run of the program's ops is one of what is packed. -/
theorem opsF_steps {R : Nat → Prop} {Q : String → Nat → Prop} {p : Prg} {lim : Word} (hB : p.bareOn lim = false) (hD : p.directOn lim = false) {ks : List (String × (Backend.St → Backend.St))} {s t : Backend.St}
    (h : StepsIn R Q (p.ops lim).toArray ks s t) (ht : t.jump = none) : StepsIn R Q (p.opsF lim).toArray ks s t := by
  unfold opsF; rw [hB, if_neg Bool.false_ne_true, hD, if_neg Bool.false_ne_true]; split
  · exact h
  · exact StepsIn.fall h ht

omit [Vspa.Backend.Outs] in
/-- At every call an entry is free, if `returns` are when C calls. -/
theorem returns_room {p : Prg} {lim : Word} {n : Nat} (h : n + p.returns lim ≤ 16) (i : Nat) (nm : String)
    (hi : (p.opsF lim).toArray[i]? = some (.jsrExt nm)) : n < 16 := by
  have : ((p.opsF lim).any fun | .jsrExt _ => true | _ => false) = true :=
    List.any_eq_true.mpr ⟨_, List.mem_of_getElem? (by simpa using hi), rfl⟩
  unfold returns at h; rw [if_pos this] at h; exact h

variable {p}

omit [Vspa.Backend.Outs] in
theorem placed_codes {prog : Array Op} {lim : Word} : ∀ {fs : List Fn} {a : Nat}, p.placedOk lim a fs = true →
    Placed prog a (fs.flatMap (p.code lim p.ovfAt)) → ∀ f ∈ fs, Placed prog (p.fnAt f.name) (p.code lim p.ovfAt f)
  | [], _, _, _, _, hf => absurd hf List.not_mem_nil
  | g :: r, a, h, hP, f, hf => by
    simp only [placedOk, Bool.and_eq_true, Nat.beq_eq] at h
    rw [List.flatMap_cons] at hP
    rcases List.mem_cons.mp hf with rfl | hf
    · rw [h.1]; exact hP.left
    · exact placed_codes h.2 hP.right f hf

/-- The address of the entry function's frame, for the `sp` at the call from C. Local `i` is at
`slotH (p.frameAt sp) i`. -/
def frameAt (p : Prg) (sp : Word) : Word :=
  p.spAt sp + BitVec.ofNat 32 (2 * (p.kinds.length - 6)) + BitVec.ofNat 32 p.entry.frame.size

/-- `x` is in a stack array of the entry function. -/
def InArr (p : Prg) (sp : Word) (x : Nat) : Prop :=
  p.arr = true ∧ ∃ i, i < p.entry.locals ∧ p.entryAl.arrays.has i = true ∧
    x - x % 2 = slotH (p.frameAt sp) i - slotH (p.frameAt sp) i % 2

omit [Vspa.Backend.Outs] in
theorem mem_of_lookup : ∀ {L : List (String × Alloc)} {n : String} {al : Alloc}, L.lookup n = some al → (n, al) ∈ L
  | [], _, _, h => by simp at h
  | (a, b) :: L, n, al, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hh; cases h; rw [eq_of_beq hh]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- Some address lives halved in an `a` register, or the program calls a C routine. The theorems then have a premise more: the guarded memory and the
stack lie in the data memory (`Small`). -/
def onData (p : Prg) : Bool := (p.als.any fun (_, al) => !al.adrs.isEmpty) || p.fns.any fun g => !(Stmt.foreignsOfL g.body).isEmpty

omit [Vspa.Backend.Outs] in
theorem onData_calls {g : Fn} (hg : g ∈ p.fns) (h : Stmt.foreignsOfL g.body ≠ []) : p.onData = true := by
  refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨g, hg, ?_⟩))
  cases e : Stmt.foreignsOfL g.body with
  | nil => exact absurd e h
  | cons _ _ => rfl

omit [Vspa.Backend.Outs] in
theorem onData_of {al : Alloc} {n : String} (h : p.alOf n = some al) {g : Fn} (hg : g ∈ p.fns) : g.OnData al → p.onData = true
  | .inr h' => onData_calls hg h'
  | .inl ⟨l, x, hx⟩ => by
    refine Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨(n, al), mem_of_lookup h, ?_⟩))
    have := Alloc.inAdrs_has hx
    cases ha : al.adrs with
    | nil => rw [Alloc.inAdrs, ha] at this; rw [List.foldr_nil, LSet.not_has_zero] at this; cases this
    | cons _ _ => show (!al.adrs.isEmpty) = true; rw [ha]; rfl

omit [Vspa.Backend.Outs] in
theorem no_data {Gd : Nat → Bool} {lim : Word} (h : p.onData = false) : p.onData = true → Small Gd lim := fun h' => by rw [h] at h'; cases h'

/-- What the entry function relies on: as every called function, or with its stack arrays. -/
def EntryE (p : Prg) (Gd : Nat → Bool) (lim : Word) : Backend.St → Nat → (Nat → Word) → Prop :=
  if p.arr then CalledH Gd lim p.entryAl true p.entry else Called Gd lim p.entry

/-- **Every function of the program does what `execG` says of it.** `ovf'` is where the functions' own
checks go: `ovfAt`, or anywhere if no function checks. -/
theorem entry_run {lim : Word} (h : p.ok lim = true) (hlow : lim.toNat < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    {ks : List (String × (Backend.St → Backend.St))} (hFk : ForeignsOk ks p.fns) (Gd : Nat → Bool) (hGt : p.onData = true → Small Gd lim) (ovf' : Nat)
    (ho : ovf' = p.ovfAt ∨ p.chk = []) (fuel : Nat) :
    FnRun p.fns (p.ops lim).toArray ks p.chkF p.needAt ovf' Gd lim (p.fnAt p.entry.name) p.entry
      (p.EntryE Gd lim) fuel := by
  replace h := ok_P h; simp only [okP, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, -⟩, h7⟩, -⟩, -⟩ := h
  have hcodes : Placed (p.ops lim).toArray (p.ovfAt + 6) (p.fns.flatMap (p.code lim p.ovfAt)) := by
    have := placed_append (pre := p.stub lim ++ ovfCode p.panicAt) (l := p.fns.flatMap (p.code lim p.ovfAt)) (post := [])
    rw [List.append_nil, List.append_assoc, List.length_append, h1] at this
    exact this
  have hmem : p.entry ∈ p.fns := by
    unfold entry
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h4]
    exact List.getElem_mem h4
  have hf : ∀ g ∈ p.fns, _ := fun g hg => by
    have := h3 g hg
    simp only [fnOk, Bool.and_eq_true, Nat.ble_eq] at this
    exact this
  have har : ∀ g ∈ p.fns, ∀ q, p.ar g.name = some q → g.params = q := fun g hg q hq => by
    obtain ⟨⟨⟨-, h⟩, -⟩, -⟩ := hf g hg
    rw [hq] at h; exact Nat.eq_of_beq_eq_true h
  have hsmall : (p.ops lim).toArray.size < 2 ^ 32 := by rw [List.size_toArray]; exact h7
  have hcode : ∀ g ∈ p.fns, Placed (p.ops lim).toArray (p.fnAt g.name) (p.code lim ovf' g) := fun g hg => by
    have := placed_codes h2 hcodes g hg
    rcases ho with rfl | hn
    · exact this
    · have hc : p.chkF g.name = false := by simp [chkF, hn]
      unfold code at this ⊢
      rw [hc] at this ⊢
      exact this
  have hom : ∀ g ∈ p.fns, ∀ al, p.alOf g.name = some al →
      HomeFn noHid (p.ops lim).toArray ks p.fnAt p.panicAt p.ar lim ovf' p.chkF p.needAt al immFit p.arr g :=
    fun g hg al hal => by
      obtain ⟨⟨⟨a1, -⟩, a4⟩, a5⟩ := hf g hg
      have a0 := hcode g hg
      unfold code at a0
      rw [hal] at a0 a1
      exact ⟨a0, a1, needAt_of_check a4, Nat.le_trans a5 hfr, fun x hx => (hFk g hg x hx).toH _⟩
  have hne : ∀ g ∈ p.fns, p.ar g.name ≠ none := fun g hg hn => by
    obtain ⟨⟨⟨-, h⟩, -⟩, -⟩ := hf g hg
    rw [hn] at h; cases h
  have K : p.arr = false → Linked p.fns (p.ops lim).toArray ks p.fnAt p.panicAt p.ar Gd lim ovf' p.chkF p.needAt := fun hE => by
    have hNA : ∀ g ∈ p.fns, p.ar g.name ≠ none → Stmt.takesAddrL g.body = false := fun g hg _ => by
      cases hal : p.alOf g.name with
      | some al => have K := (homesOk_spec (hom g hg al hal).ok).frag; rw [hE] at K; exact noAddr_of_okH K
      | none =>
        obtain ⟨⟨⟨a1, -⟩, -⟩, -⟩ := hf g hg
        rw [hal] at a1
        simp only [Bool.and_eq_true] at a1
        exact noAddr_of_okC a1.1.1.1
    refine ⟨hsmall, hlow, har, hNA, fun g hg _ => ?_⟩
    cases hal : p.alOf g.name with
    | some al =>
      have H := hom g hg al hal
      rw [hE] at H
      exact Or.inr fun f hFn => home_linked hsmall hlow har hNA g H (fun h => (hGt (onData_of hal hg h)).guard) hFn
    | none =>
      obtain ⟨⟨⟨a1, -⟩, a4⟩, a5⟩ := hf g hg
      have a0 := hcode g hg
      unfold code at a0
      rw [hal] at a0 a1
      simp only [Bool.and_eq_true, Nat.ble_eq] at a1
      exact Or.inl ⟨⟨a0, a1.1.1.1, a1.1.1.2, needAt_of_check a4, Nat.le_trans a5 hfr, hFk g hg, fun h => (hGt (onData_calls hg h)).guard⟩,
        indep_of_defAssigned _ _ _ a1.1.2⟩
  unfold EntryE
  cases hA : p.arr with
  | false =>
    exact (K hA).runs fuel p.entry hmem (hne _ hmem)
  | true =>
    have hals : ∀ g ∈ p.fns, ∃ al, p.alOf g.name = some al := fun g hg => by
      cases hal : p.alOf g.name with
      | some al => exact ⟨al, rfl⟩
      | none =>
        obtain ⟨⟨⟨a1, -⟩, -⟩, -⟩ := hf g hg
        rw [hal, hA] at a1; simp at a1
    have F := home_fam (o := Pan.only ovf') (Gd := Gd) (H := p.onData = true) (fun h => h.elim) (fun h => h.elim) hsmall hlow har fun g hg _ => by
      obtain ⟨al, hal⟩ := hals g hg
      have H := hom g hg al hal
      rw [hA] at H
      exact ⟨al, immFit, H, fun _ h => h.elim, fun h => onData_of hal hg h⟩
    obtain ⟨al, hal⟩ := hals _ hmem
    · have H := hom _ hmem al hal
      rw [hA] at H
      have he : p.entryAl = al := by unfold entryAl; rw [hal]; rfl
      rw [he]
      exact home_run hsmall hlow har (fun f' _ => F f' hGt) p.entry H fun h => (hGt (onData_of hal hmem h)).guard

omit [Vspa.Backend.Outs] in
/-- The entry function's frame is above the stub's stack arguments. -/
theorem arr_above (p : Prg) {lim sp : Word} (hR : Room lim (p.spAt sp) p.needE) (hlow : lim.toNat < 2 ^ 19)
    (hsz : p.entry.frame.size ≤ lim.toNat) (i : Nat) (hi : i < p.entry.locals) :
    (p.spAt sp).toNat + 2 * (p.kinds.length - 6) + 1 < slotH (p.frameAt sp) i := by
  have h1 := hR.1
  have hn : p.needE = p.needAt p.entry.name + 2 * (p.kinds.length - 6) := rfl
  have hs : p.entry.frame.size = 2 * (p.entry.locals + 3) := rfl
  unfold frameAt slotH
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := 2 * (p.kinds.length - 6)) (by omega), Nat.mod_eq_of_lt (a := p.entry.frame.size) (by omega),
    Nat.mod_eq_of_lt (a := (p.spAt sp).toNat + _) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The leaf without a stub, called from C, returns** with what `execG` says of the entry function (`bare_ok`). It has no stack check,
so nothing is asked of the stack. It writes in the guarded region only, at every op. -/
theorem bare_steps {Q : String → Nat → Prop} {lim : Word} (hB : p.bareOn lim = true) (h : p.ok lim = true)
    {ks : List (String × (Backend.St → Backend.St))} {Gd : Nat → Bool} (hGt : p.onData = true → Small Gd lim)
    (s : Backend.St) (hpc : s.pc = 0) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest) (hret : (p.ops lim).length ≤ ret)
    (fuel top : Nat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → s.mem x = m x) (he : ∀ i, i < p.entry.params → e i = cArgValS p.kinds s i)
    (hx : execG Gd p.fns fuel top p.entry.body e m = some (r, e1, m1)) (hr : r = .abort ∨ ∃ v, r = .ret v) :
    ∃ t, StepsIn (fun x => Gd x = true) Q (p.opsF lim).toArray ks s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧ r = .ret (t.g (wr 0)) ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ t.jump = none ∧ t.trap = false ∧ (∀ x, Gd x = true → t.mem x = m1 x) ∧
      ∀ x, Gd x = false → t.mem x = s.mem x := by
  have hF : p.opsF lim = Fall.fall 0 p.bareOps := by unfold opsF; rw [if_pos hB]
  replace h := ok_P h; simp only [okP, Bool.and_eq_true, Nat.blt_eq] at h
  have h7 := h.1.1.2
  have h4 := h.1.1.1.1.1.2
  have hmem : p.entry ∈ p.fns := by
    unfold entry
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h4]
    exact List.getElem_mem h4
  simp only [bareOn, Bool.and_eq_true, Nat.beq_eq] at hB
  obtain ⟨-, ⟨⟨-, b2⟩, b3⟩, b4⟩ := hB
  obtain ⟨al, hal⟩ := Option.isSome_iff_exists.mp b2
  have hea : p.entryAl = al := by unfold entryAl; rw [hal]; rfl
  have hN : ∀ (i : Nat) (op : Op), p.bareOps.toArray[i]? = some op → op.noSp = true := fun i op hi => by
    simp only [Fn.bareOk, Bool.and_eq_true] at b4
    exact List.all_eq_true.mp b4.2 op (List.mem_of_getElem? (by simpa using hi))
  obtain ⟨t, h1, a1, a2, a3, a4, a5, a6, a⟩ := bare_ok (P := p.fns) (ks := ks) (prog := p.bareOps.toArray) (fnAt := p.fnAt) b4
    (by have h : Placed ([] ++ p.bareOps ++ []).toArray 0 p.bareOps := placed_append (pre := []) (l := p.bareOps) (post := [])
        rw [List.nil_append, List.append_nil] at h; exact h) hN (by rw [List.size_toArray, b3]; exact h7)
    (fun h => (hGt (onData_of hal hmem (by rw [← hea]; exact h))).guard) s hpc hq hj ht ret rest hrs (by rw [List.size_toArray, b3]; exact hret)
    fuel top e m r e1 m1 hAg he hx hr
  exact ⟨t, by rw [hF]; exact StepsIn.fall (h1.mono' (fun _ => id) fun _ _ h => h.elim) a6, a1, a2, a3, a4, a5, a6, a⟩

/-- **The entry without a stub, called from C with room for its frame, returns** with what `execG` says of it (`direct_ok`). It writes in the
guarded region and in the free stack only, at every op. -/
theorem direct_steps {lim : Word} (hD : p.directOn lim = true) (h : p.okP lim = true)
    {ks : List (String × (Backend.St → Backend.St))} (hFk : ForeignsOk ks p.fns) {Gd : Nat → Bool} (hGt : p.onData = true → Small Gd lim)
    (s : Backend.St) (hpc : s.pc = 0) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hsb : spMax ≤ s.sp.toNat) (hev : s.sp.toNat % 2 = 0) (hroom : Room lim s.sp p.entry.directSize)
    (hGd : ∀ x, Gd x = true → x < s.sp.toNat ∨ lim.toNat ≤ x)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest)
    (fuel top : Nat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → s.mem x = m x) (he : ∀ i, i < p.entry.params → e i = cArgValS p.kinds s i)
    (hx : execG Gd p.fns fuel top p.entry.body e m = some (r, e1, m1)) (hr : r = .abort ∨ ∃ v, r = .ret v) :
    ∃ t, StepsIn (fun x => x < s.sp.toNat ∨ lim.toNat ≤ x → Gd x = true) noHid (p.opsF lim).toArray ks s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧
      r = .ret (t.g (wr 0)) ∧ (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ t.jump = none ∧ t.trap = false ∧ (∀ x, Gd x = true → t.mem x = m1 x) ∧
      ∀ x, x < s.sp.toNat ∨ lim.toNat ≤ x → Gd x = false → t.mem x = s.mem x := by
  simp only [okP, Bool.and_eq_true, Nat.blt_eq] at h
  have h4 := h.1.1.1.1.1.2
  have h7 := h.1.1.2
  have hmem : p.entry ∈ p.fns := by
    unfold entry
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h4]
    exact List.getElem_mem h4
  have hD' := hD
  simp only [directOn, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hD
  obtain ⟨-, ⟨⟨⟨b1, -⟩, b2⟩, b3⟩, b4⟩ := hD
  have hB : p.bareOn lim = false := by unfold bareOn; rw [b1, Bool.false_and]
  have hF : p.opsF lim = Fall.fall 0 (p.directOps lim) := by unfold opsF; rw [hB, if_neg Bool.false_ne_true, if_pos hD']
  obtain ⟨al, hal⟩ := Option.isSome_iff_exists.mp b2
  have hea : p.entryAl = al := by unfold entryAl; rw [hal]; rfl
  have hN : ∀ (i : Nat) (op : Op), (p.directOps lim).toArray[i]? = some op → op.noPanic = true := fun i op hi => by
    simp only [Fn.directOk, Bool.and_eq_true] at b4
    exact List.all_eq_true.mp b4.2 op (List.mem_of_getElem? (by simpa using hi))
  obtain ⟨t, h1, a1, a2, a3, a4, a5, a6, a⟩ := direct_ok (P := p.fns) (ks := ks) (prog := (p.directOps lim).toArray) (fnAt := p.fnAt) b4
    (by have h : Placed ([] ++ p.directOps lim ++ []).toArray 0 (p.directOps lim) := placed_append (pre := []) (l := p.directOps lim) (post := [])
        rw [List.nil_append, List.append_nil] at h; exact h) hN (by rw [List.size_toArray, b3]; exact h7) (hFk _ hmem)
    (fun h => (hGt (onData_of hal hmem (by rw [← hea]; exact h))).guard) s hpc hq hj ht hsb hev hroom hGd ret rest hrs
    fuel top e m r e1 m1 hAg he hx hr
  exact ⟨t, by rw [hF]; exact StepsIn.fall h1 a6, a1, a2, a3, a4, a5, a6, a⟩

omit [Vspa.Backend.Outs] in
theorem directOn_arr {lim : Word} (hD : p.directOn lim = true) : p.arr = false := by
  simp only [directOn, Bool.and_eq_true, Bool.not_eq_true'] at hD; exact hD.2.1.1.1.2

omit [Vspa.Backend.Outs] in
theorem bareOn_arr {lim : Word} (hB : p.bareOn lim = true) : p.arr = false := by
  simp only [bareOn, Bool.and_eq_true, Bool.not_eq_true'] at hB; exact hB.2.1.1.1

/-- **Called from C, the unpacked program does what `execG` says of the entry function**, or a stack check
fails. -/
theorem runs {lim : Word} (h : p.ok lim = true) (hlow : lim.toNat < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    {ks : List (String × (Backend.St → Backend.St))} (hFk : ForeignsOk ks p.fns) (Gd : Nat → Bool) (hGt : p.onData = true → Small Gd lim) (ovf' : Nat)
    (ho : ovf' = p.ovfAt ∨ p.chk = [])
    (s : Backend.St) (hpc : s.pc = 0) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest) (hsb : spMax ≤ s.sp.toNat)
    (hsp : s.sp.toNat + 73 < 2 ^ 19) (hev : s.sp.toNat % 2 = 0) (hcs : 2 * p.kinds.length ≤ s.sp.toNat)
    (hGd : ∀ x, Gd x = true → x < s.sp.toNat ∨ lim.toNat ≤ x ∨ p.InArr s.sp x)
    (fuel top : Nat) (htop : p.arr = true → top = 2 * (p.frameAt s.sp).toNat) (e : Nat → Word) (m : Nat → Half) (v : Word) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → s.mem x = m x) (he : ∀ i, i < p.entry.params → e i = cArgValS p.kinds s i)
    (hx : execG Gd p.fns fuel top p.entry.body e m = some (.ret v, e1, m1)) :
    (∃ t, Steps (p.ops lim).toArray ks s t ∧ t.pc = p.ovfAt ∧ t.jump = none ∧ t.trap = false ∧ t.Quiet ∧ t.rs = s.rs ∧
      KeptAt p.kept s t ∧ (∀ x, x < s.sp.toNat → t.mem x = s.mem x) ∧ ¬ Room lim (p.spAt s.sp) p.needE) ∨
    OvfRun (p.ops lim).toArray ks ovf' s ∨
    ∃ t, Steps (p.ops lim).toArray ks s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧ t.g (wr 0) = v ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ (∀ x, x < s.sp.toNat → Gd x = false → t.mem x = s.mem x) ∧
      t.jump = none ∧ t.trap = false ∧ ∀ x, Gd x = true → t.mem x = m1 x := by
  have hF := entry_run h hlow hfr hFk Gd hGt ovf' ho fuel
  replace h := ok_P h; simp only [okP, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩, h8⟩, h9⟩ := h
  have hsz : p.entry.frame.size ≤ lim.toNat := by
    have hmem : p.entry ∈ p.fns := by
      unfold entry
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h4]
      exact List.getElem_mem h4
    have := h3 _ hmem
    simp only [fnOk, Bool.and_eq_true, Nat.ble_eq] at this
    omega
  have hstub : Placed (p.ops lim).toArray 0 (p.stub lim) := placed_append (pre := []) (l := p.stub lim)
  have hnE : p.needE = p.needAt p.entry.name + 2 * (p.kinds.length - 6) := rfl
  obtain ⟨he1, he2, -⟩ : _ ≤ (p.spAt s.sp).toNat ∧ (p.spAt s.sp).toNat ≤ _ ∧ _ := homesSp_bounds (keptOf_ok p.als) s.sp (by omega)
  refine entry_homes_ok hF (keptOf_ok p.als) 0 p.ovfAt p.kinds hstub h5
    (fun i hi hf => ?_) (by rw [Nat.zero_add]; exact Nat.lt_of_le_of_lt (Nat.le_of_eq h1) (by omega)) s hpc hq hj ht ret rest hrs hsp (by omega) hev hcs
    hlow hsb top e m v e1 m1 hAg (fun hR x hg => ?_) (fun hR u husp hargs' => ?_) hx
  · rcases h6 i (by simpa using hi) with h | h
    · rw [hf] at h; cases h
    · exact h
  · have hR1 := hR.1
    change (p.spAt s.sp).toNat + _ ≤ _ at hR1
    change _ ∨ (p.spAt s.sp).toNat + _ ≤ _
    rcases hGd x hg with h | h | ⟨-, i, hi, -, h⟩
    · omega
    · omega
    · have := arr_above p hR hlow hsz i hi; omega
  · have h1 := hR.1
    change (p.spAt s.sp).toNat + _ ≤ _ at h1
    change u.sp = p.spAt s.sp + _ at husp
    have hus : u.sp.toNat = (p.spAt s.sp).toNat + 2 * (p.kinds.length - 6) := by
      rw [husp, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 * (p.kinds.length - 6)) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hargs : ArgsAt p.entry u e := fun i hi => by
      rw [he i hi, hargs' i hi]
    unfold EntryE
    split
    · refine ⟨fun x hg => ?_, hargs, fun _ => ?_⟩
      · rcases hGd x hg with h | h | ⟨-, i, hi, h2, h⟩
        · exact .inl (by omega)
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨i, hi, h2, by rw [husp]; exact h⟩)
      · rw [husp]; exact htop ‹_›
    · refine ⟨fun x hg => ?_, hargs⟩
      rcases hGd x hg with h | h | ⟨h, -⟩
      · exact .inl (by omega)
      · exact .inr h
      · exact absurd h ‹_›

omit [Vspa.Backend.Outs] in
theorem packOk_spec {cs : Packing} {lim : Word} (h : p.packOk cs lim = true) :
    check (p.blks cs lim) = true ∧ opsOf (p.blks cs lim) = p.opsF lim ∧
    POk (opsOf (p.blks cs lim)).toArray (pbOf (p.blks cs lim)) (segsOf (p.blks cs lim)) ∧
    isStart (p.blks cs lim) 0 = true ∧ (p.bareOn lim = false → p.directOn lim = false → isStart (p.blks cs lim) p.ovfAt = true) := by
  unfold packOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨bl, h1, h2, h3⟩ := pok_of_cert h.1
  have hb : p.blks cs lim = bl := by unfold blks; rw [h1]; rfl
  have hc : check bl = true := by have := h.1; unfold checkCert at this; rw [h1] at this; exact this
  rw [hb] at h ⊢
  exact ⟨hc, h2, h3, h.2.1, fun hB hD => by have := h.2.2; rw [hB, hD, Bool.false_or, Bool.false_or] at this; exact this⟩

/-- **The packed program, called from C, does what `execG` says of the entry function.** The two checks
are about the program and its packing; the rest is about the call: a stopped machine at the program's
start, an even `sp` in the stack region, return addresses outside the program, `returns` free entries of the return stack, the guarded region `Gd`
away from the free stack, and a run of the MIR that starts from C's arguments and memory. The run ends
at the panic (a failed stack check), or back in C with the result in `g0`, `Gd` as the MIR left it,
and everything else below `sp`, `sp` and `g8`–`g11` unchanged. -/
theorem packed {cs : Packing} {lim : Word} (hok : p.ok lim = true) (hcs : p.packOk cs lim = true)
    (hlow : lim.toNat < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    {ks : List (String × (Backend.St → Backend.St))} (hFk : ForeignsOk ks p.fns) (hks : KsOk ks) (Gd : Nat → Bool) (hGt : p.onData = true → Small Gd lim)
    (s : Backend.St) (hpc : s.pc = 0) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest) (hret : ∀ x ∈ s.rs, (p.ops lim).length ≤ x) (hcalls : s.rs.length + p.returns lim ≤ 16)
    (hsb : spMax ≤ s.sp.toNat) (hsp : s.sp.toNat + 73 < 2 ^ 19) (hev : s.sp.toNat % 2 = 0)
    (hcs2 : 2 * p.kinds.length ≤ s.sp.toNat)
    (hGd : ∀ x, Gd x = true → x < s.sp.toNat ∨ lim.toNat ≤ x ∨ p.InArr s.sp x)
    (fuel top : Nat) (htop : p.arr = true → top = 2 * (p.frameAt s.sp).toNat) (e : Nat → Word) (m : Nat → Half) (v : Word) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → s.mem x = m x) (he : ∀ i, i < p.entry.params → e i = cArgValS p.kinds s i)
    (hx : execG Gd p.fns fuel top p.entry.body e m = some (.ret v, e1, m1)) :
    (∃ t, StepsP (pbOf (p.blks cs lim)) ks s t ∧ t.pc = p.ovfAt ∧ t.jump = none ∧ t.trap = false) ∨
    ∃ t, StepsP (pbOf (p.blks cs lim)) ks s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧ t.g (wr 0) = v ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ (∀ x, x < s.sp.toNat → Gd x = false → t.mem x = s.mem x) ∧
      t.jump = none ∧ t.trap = false ∧ ∀ x, Gd x = true → t.mem x = m1 x := by
  obtain ⟨hck, hop, hPK, h0, h40⟩ := packOk_spec hcs
  have hout : ∀ x, (p.ops lim).length ≤ x → Bd (opsOf (p.blks cs lim)).toArray (segsOf (p.blks cs lim)) x :=
    fun x hx => Or.inl (Array.getElem?_eq_none (by rw [hop, List.size_toArray, opsF_length]; exact hx))
  have hb0 := bd_of_isStart hck h0
  have go : ∀ t, Steps (p.opsF lim).toArray ks s t →
      Bd (opsOf (p.blks cs lim)).toArray (segsOf (p.blks cs lim)) t.pc → t.trap = false →
      StepsP (pbOf (p.blks cs lim)) ks s t := fun t h hb htt =>
    packed_steps (segsOf (p.blks cs lim)) hPK hks (by rw [hop]; exact h) (hpc ▸ hb0) hq hj ht
      (fun x hx => hout x (hret x hx)) (by rw [hop]; exact returns_room hcalls) hb htt
  have hD := ok_nd hok
  cases hB : p.bareOn lim with
  | true =>
    have hr1 := hret ret (by rw [hrs]; simp)
    obtain ⟨t, h, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := bare_steps (Q := noHid) hB hok hGt s hpc hq hj ht ret rest hrs hr1 fuel top e m _ e1 m1 hAg he hx (.inr ⟨v, rfl⟩)
    exact .inr ⟨t, go t h.any (a1 ▸ hout ret hr1) a7, a1, a2, a3, (Mir.Res.ret.inj a4).symm, a5, fun x _ hg => a9 x hg, a6, a7, a8⟩
  | false =>
  have hb40 := bd_of_isStart hck (h40 hB hD)
  have go : ∀ t, Steps (p.ops lim).toArray ks s t →
      Bd (opsOf (p.blks cs lim)).toArray (segsOf (p.blks cs lim)) t.pc → t.jump = none → t.trap = false →
      StepsP (pbOf (p.blks cs lim)) ks s t := fun t h hb htj htt => go t (opsF_steps hB hD h htj) hb htt
  rcases runs hok hlow hfr hFk Gd hGt p.ovfAt (Or.inl rfl) s hpc hq hj ht ret rest hrs hsb hsp hev hcs2 hGd
      fuel top htop e m v e1 m1 hAg he hx with ⟨t, h, h1, h2, h3⟩ | ⟨t, h, h1, h2, h3⟩ | ⟨t, h, h1, h2⟩
  · exact Or.inl ⟨t, go t h (h1 ▸ hb40) h2 h3.1, h1, h2, h3.1⟩
  · exact Or.inl ⟨t, go t h (h1 ▸ hb40) h2 h3, h1, h2, h3⟩
  · exact Or.inr ⟨t, go t h (h1 ▸ hout ret (hret ret (by rw [hrs]; simp))) h2.2.2.2.2.2.1 h2.2.2.2.2.2.2.1, h1, h2⟩

/-- **The packed leaf, called from C, returns.** Unlike in `packed_returns` and `packed_total` nothing is asked of `sp` and the stack limit, all
other memory is as it was, and there is no panic. -/
theorem packed_leaf {cs : Packing} {lim : Word} (hB : p.bareOn lim = true) (hok : p.ok lim = true) (hcs : p.packOk cs lim = true)
    {ks : List (String × (Backend.St → Backend.St))} (hks : KsOk ks) (Gd : Nat → Bool) (hGt : p.onData = true → Small Gd lim)
    (s : Backend.St) (hpc : s.pc = 0) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest) (hret : ∀ x ∈ s.rs, (p.ops lim).length ≤ x) (hcalls : s.rs.length + p.returns lim ≤ 16)
    (fuel top : Nat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → s.mem x = m x) (he : ∀ i, i < p.entry.params → e i = cArgValS p.kinds s i)
    (hx : execG Gd p.fns fuel top p.entry.body e m = some (r, e1, m1)) (hr : r = .abort ∨ ∃ v, r = .ret v) :
    ∃ t, StepsP (pbOf (p.blks cs lim)) ks s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧ r = .ret (t.g (wr 0)) ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ t.jump = none ∧ t.trap = false ∧ (∀ x, Gd x = true → t.mem x = m1 x) ∧
      ∀ x, Gd x = false → t.mem x = s.mem x := by
  obtain ⟨hck, hop, hPK, h0, -⟩ := packOk_spec hcs
  have hout : ∀ x, (p.ops lim).length ≤ x → Bd (opsOf (p.blks cs lim)).toArray (segsOf (p.blks cs lim)) x :=
    fun x hx => Or.inl (Array.getElem?_eq_none (by rw [hop, List.size_toArray, opsF_length]; exact hx))
  have hr1 := hret ret (by rw [hrs]; simp)
  obtain ⟨t, h, a1, a2, a3, a4, a5, a6, a7, a⟩ := bare_steps (Q := noHid) hB hok hGt s hpc hq hj ht ret rest hrs hr1 fuel top e m r e1 m1 hAg he hx hr
  exact ⟨t, packed_steps (segsOf (p.blks cs lim)) hPK hks (by rw [hop]; exact h.any) (hpc ▸ bd_of_isStart hck h0) hq hj ht
    (fun x hx => hout x (hret x hx)) (by rw [hop]; exact returns_room hcalls) (a1 ▸ hout ret hr1) a7, a1, a2, a3, a4, a5, a6, a7, a⟩

/-- **What is packed returns**, with room for the program's need and no function that checks its own frame. -/
theorem steps_returns {lim : Word} (hok : p.ok lim = true) (hchk : p.chk = []) (hlow : lim.toNat < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    {ks : List (String × (Backend.St → Backend.St))} (hFk : ForeignsOk ks p.fns) (Gd : Nat → Bool) (hGt : p.onData = true → Small Gd lim)
    (s : Backend.St) (hpc : s.pc = 0) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest) (hret : (p.ops lim).length ≤ ret)
    (hsb : spMax ≤ s.sp.toNat) (hsp : s.sp.toNat + 73 < 2 ^ 19) (hev : s.sp.toNat % 2 = 0)
    (hcs2 : 2 * p.kinds.length ≤ s.sp.toNat) (hroom : Room lim (p.spAt s.sp) p.needE)
    (hGd : ∀ x, Gd x = true → x < s.sp.toNat ∨ lim.toNat ≤ x ∨ p.InArr s.sp x)
    (fuel top : Nat) (htop : p.arr = true → top = 2 * (p.frameAt s.sp).toNat) (e : Nat → Word) (m : Nat → Half) (v : Word) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → s.mem x = m x) (he : ∀ i, i < p.entry.params → e i = cArgValS p.kinds s i)
    (hx : execG Gd p.fns fuel top p.entry.body e m = some (.ret v, e1, m1)) :
    ∃ t, Steps (p.opsF lim).toArray ks s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧
      t.g (wr 0) = v ∧ (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧
      (∀ x, x < s.sp.toNat → Gd x = false → t.mem x = s.mem x) ∧
      t.jump = none ∧ t.trap = false ∧ ∀ x, Gd x = true → t.mem x = m1 x := by
  have hD := ok_nd hok
  cases hB : p.bareOn lim with
  | true =>
    obtain ⟨t, h, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := bare_steps (Q := noHid) hB hok hGt s hpc hq hj ht ret rest hrs hret fuel top e m _ e1 m1 hAg he hx (.inr ⟨v, rfl⟩)
    exact ⟨t, h.any, a1, a2, a3, (Mir.Res.ret.inj a4).symm, a5, fun x _ hg => a9 x hg, a6, a7, a8⟩
  | false =>
  have hsz : (p.ops lim).toArray.size = (p.ops lim).length := List.size_toArray
  have r := fun o => runs hok hlow hfr hFk Gd hGt o (Or.inr hchk) s hpc hq hj ht ret rest hrs hsb hsp hev hcs2 hGd
      fuel top htop e m v e1 m1 hAg he hx
  suffices key : ∃ t, Steps (p.ops lim).toArray ks s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧
      t.g (wr 0) = v ∧ (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧
      (∀ x, x < s.sp.toNat → Gd x = false → t.mem x = s.mem x) ∧
      t.jump = none ∧ t.trap = false ∧ ∀ x, Gd x = true → t.mem x = m1 x by
    obtain ⟨t, h, a⟩ := key
    exact ⟨t, opsF_steps hB hD h a.2.2.2.2.2.2.1, a⟩
  rcases r (p.ops lim).length with ⟨_, _, _, _, _, _, _, _, _, hn⟩ | ⟨t, h1, p1, _, q1⟩ | h
  · exact absurd hroom hn
  · rcases r ((p.ops lim).length + 1) with ⟨_, _, _, _, _, _, _, _, _, hn⟩ | ⟨u, h2, p2, _, q2⟩ | h
    · exact absurd hroom hn
    · have e := h1.stop_unique h2 q1 q2 (Array.getElem?_eq_none (by omega)) (Array.getElem?_eq_none (by omega))
      rw [e] at p1; omega
    · exact h
  · exact h

/-- `packed_returns` for any effects of the C routines. -/
theorem packed_returnsK {cs : Packing} {lim : Word} (hok : p.ok lim = true) (hcs : p.packOk cs lim = true)
    (hchk : p.chk = []) (hlow : lim.toNat < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    {ks : List (String × (Backend.St → Backend.St))} (hFk : ForeignsOk ks p.fns) (hks : KsOk ks) (Gd : Nat → Bool) (hGt : p.onData = true → Small Gd lim)
    (s : Backend.St) (hpc : s.pc = 0) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest) (hret : ∀ x ∈ s.rs, (p.ops lim).length ≤ x) (hcalls : s.rs.length + p.returns lim ≤ 16)
    (hsb : spMax ≤ s.sp.toNat) (hsp : s.sp.toNat + 73 < 2 ^ 19) (hev : s.sp.toNat % 2 = 0)
    (hcs2 : 2 * p.kinds.length ≤ s.sp.toNat) (hroom : Room lim (p.spAt s.sp) p.needE)
    (hGd : ∀ x, Gd x = true → x < s.sp.toNat ∨ lim.toNat ≤ x ∨ p.InArr s.sp x)
    (fuel top : Nat) (htop : p.arr = true → top = 2 * (p.frameAt s.sp).toNat) (e : Nat → Word) (m : Nat → Half) (v : Word) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → s.mem x = m x) (he : ∀ i, i < p.entry.params → e i = cArgValS p.kinds s i)
    (hx : execG Gd p.fns fuel top p.entry.body e m = some (.ret v, e1, m1)) :
    ∃ t, StepsP (pbOf (p.blks cs lim)) ks s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧
      t.g (wr 0) = v ∧ (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧
      (∀ x, x < s.sp.toNat → Gd x = false → t.mem x = s.mem x) ∧
      t.jump = none ∧ t.trap = false ∧ ∀ x, Gd x = true → t.mem x = m1 x := by
  obtain ⟨hck, hop, hPK, h0, h40⟩ := packOk_spec hcs
  have hszF : (p.opsF lim).toArray.size = (p.ops lim).length := by rw [List.size_toArray, opsF_length]
  obtain ⟨t, h, h1, h2⟩ := steps_returns hok hchk hlow hfr hFk Gd hGt s hpc hq hj ht ret rest hrs (hret ret (by rw [hrs]; simp)) hsb hsp hev hcs2 hroom hGd
    fuel top htop e m v e1 m1 hAg he hx
  exact ⟨t, packed_steps (segsOf (p.blks cs lim)) hPK hks (by rw [hop]; exact h)
    (hpc ▸ bd_of_isStart hck h0) hq hj ht
    (fun x hx => Or.inl (Array.getElem?_eq_none (by rw [hop, hszF]; exact hret x hx)))
    (by rw [hop]; exact returns_room hcalls)
    (Or.inl (Array.getElem?_eq_none (by rw [hop, hszF, h1]; exact hret ret (by rw [hrs]; simp))))
    h2.2.2.2.2.2.2.1, h1, h2⟩

/-- **`packed` without the panic**: with room for the program's need above the rounded `sp`, and no
function that checks its own frame (no recursion), the program returns. -/
theorem packed_returns {cs : Packing} {lim : Word} (hok : p.ok lim = true) (hcs : p.packOk cs lim = true)
    (hchk : p.chk = []) (hlow : lim.toNat < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    (hFk : ForeignsOk knownKernels p.fns) (Gd : Nat → Bool) (hGt : p.onData = true → Small Gd lim)
    (s : Backend.St) (hpc : s.pc = 0) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest) (hret : ∀ x ∈ s.rs, (p.ops lim).length ≤ x) (hcalls : s.rs.length + p.returns lim ≤ 16)
    (hsb : spMax ≤ s.sp.toNat) (hsp : s.sp.toNat + 73 < 2 ^ 19) (hev : s.sp.toNat % 2 = 0)
    (hcs2 : 2 * p.kinds.length ≤ s.sp.toNat) (hroom : Room lim (p.spAt s.sp) p.needE)
    (hGd : ∀ x, Gd x = true → x < s.sp.toNat ∨ lim.toNat ≤ x ∨ p.InArr s.sp x)
    (fuel top : Nat) (htop : p.arr = true → top = 2 * (p.frameAt s.sp).toNat) (e : Nat → Word) (m : Nat → Half) (v : Word) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → s.mem x = m x) (he : ∀ i, i < p.entry.params → e i = cArgValS p.kinds s i)
    (hx : execG Gd p.fns fuel top p.entry.body e m = some (.ret v, e1, m1)) :
    ∃ t, StepsP (pbOf (p.blks cs lim)) knownKernels s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧
      t.g (wr 0) = v ∧ (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧
      (∀ x, x < s.sp.toNat → Gd x = false → t.mem x = s.mem x) ∧
      t.jump = none ∧ t.trap = false ∧ ∀ x, Gd x = true → t.mem x = m1 x :=
  packed_returnsK hok hcs hchk hlow hfr hFk knownKernels_ok Gd hGt s hpc hq hj ht ret rest hrs hret hcalls hsb hsp hev hcs2 hroom hGd fuel top htop e m v e1 m1 hAg he hx

/-- **Without room for the program's need, the packed program goes to the panic**, whatever its MIR does, with C's
memory below `sp` as it was and C's registers in the stub's words. -/
theorem packed_panics {cs : Packing} {lim : Word} (hB : p.bareOn lim = false) (hok : p.ok lim = true) (hcs : p.packOk cs lim = true)
    (hlow : lim.toNat < 2 ^ 19) {ks : List (String × (Backend.St → Backend.St))} (hks : KsOk ks)
    (s : Backend.St) (hpc : s.pc = 0) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hret : ∀ x ∈ s.rs, (p.ops lim).length ≤ x) (hcalls : s.rs.length + p.returns lim ≤ 16)
    (hsp : s.sp.toNat + 73 < 2 ^ 19) (hev : s.sp.toNat % 2 = 0) (hroom : ¬ Room lim (p.spAt s.sp) p.needE) :
    ∃ t, StepsP (pbOf (p.blks cs lim)) ks s t ∧ t.pc = p.ovfAt ∧ t.jump = none ∧ t.trap = false ∧ t.Quiet ∧
      t.rs = s.rs ∧ KeptAt p.kept s t ∧ ∀ x, x < s.sp.toNat → t.mem x = s.mem x := by
  have hD := ok_nd hok
  obtain ⟨hck, hop, hPK, h0, h40⟩ := packOk_spec hcs
  replace hok := ok_P hok; simp only [okP, Bool.and_eq_true, Nat.ble_eq] at hok
  have hstub : Placed (p.ops lim).toArray 0 (p.stub lim) := placed_append (pre := []) (l := p.stub lim)
  obtain ⟨t, hrun, tsp, trs, tq, tj, tt, -, -, tk, tm, -, tn⟩ :=
    entry_checkH _ (keptOf_ok p.als) 0 _ p.kinds lim p.needE p.ovfAt hstub s hpc hq hj ht hsp hev (by omega) hlow
  have hp := tn (by rw [tsp]; exact hroom)
  exact ⟨t, packed_steps (segsOf (p.blks cs lim)) hPK hks (by rw [hop]; exact opsF_steps hB hD (hrun ks (fun _ => True) noHid fun _ _ _ => trivial) tj)
    (hpc ▸ bd_of_isStart hck h0) hq hj ht
    (fun x hx => Or.inl (Array.getElem?_eq_none (by rw [hop, List.size_toArray, opsF_length]; exact hret x hx)))
    (by rw [hop]; exact returns_room hcalls)
    (hp ▸ bd_of_isStart hck (h40 hB hD)) tt, hp, tj, tt, tq, trs, tk, fun x hx => tm x (.inl hx)⟩

/-- **The panic exit returns to C** with `sp` and `g8`–`g11` as C had them at its call `s`: from any state `t` there
in which the stub's words, its `g8` and C's return address are intact, and those of `g9`–`g11` that the stub does not save. -/
theorem packed_panic_exit {cs : Packing} {lim : Word} (hB : p.bareOn lim = false) (hok : p.ok lim = true) (hcs : p.packOk cs lim = true)
    (hst : isStart (p.blks cs lim) p.panicAt = true) {ks : List (String × (Backend.St → Backend.St))} (hks : KsOk ks)
    (s t : Backend.St) (hK : KeptAt p.kept s t) (hsp : s.sp.toNat + 73 < 2 ^ 19)
    (hpc : t.pc = p.panicAt) (hq : t.Quiet) (hj : t.jump = none) (ht : t.trap = false)
    (hg : ∀ j : G, 9 ≤ j.val → (∀ q ∈ p.kept, gk q.1 ≠ j) → t.g j = s.g j)
    (ret : Nat) (rest : List Nat) (hrs : t.rs = ret :: rest) (hret : ∀ x ∈ t.rs, (p.ops lim).length ≤ x) (hcalls : t.rs.length + p.returns lim ≤ 16) :
    ∃ T, StepsP (pbOf (p.blks cs lim)) ks t T ∧ T.pc = ret ∧ T.rs = rest ∧ T.sp = s.sp ∧ T.mem = t.mem ∧
      (∀ j : G, 8 ≤ j.val → T.g j = s.g j) ∧ T.jump = none ∧ T.trap = false := by
  have hD := ok_nd hok
  obtain ⟨hck, hop, hPK, -, -⟩ := packOk_spec hcs
  have hstub : Placed (p.ops lim).toArray 0 (p.stub lim) := placed_append (pre := []) (l := p.stub lim)
  have hPB : Placed (p.ops lim).toArray p.panicAt (panicBack p.kept) :=
    placed_at hstub.right.right.right.right.right (by
      unfold panicAt ovfAt
      simp only [cEntryH, List.length_append, List.length_cons, List.length_nil, callOps, entryHeadH]; omega)
  obtain ⟨T, h, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
    panic_exit_ok (kern := ks) (keptOf_ok p.als) _ hPB s t hK hsp hpc hq hj ht ret rest hrs
  have hout : ∀ x, (p.ops lim).length ≤ x → Bd (opsOf (p.blks cs lim)).toArray (segsOf (p.blks cs lim)) x :=
    fun x hx => Or.inl (Array.getElem?_eq_none (by rw [hop, List.size_toArray, opsF_length]; exact hx))
  refine ⟨T, packed_steps (segsOf (p.blks cs lim)) hPK hks (by rw [hop]; exact opsF_steps hB hD (h (fun _ => True) noHid) a8) (hpc ▸ bd_of_isStart hck hst) hq hj ht
    (fun x hx => hout x (hret x hx)) (by rw [hop]; exact returns_room hcalls) (a1 ▸ hout ret (hret ret (by rw [hrs]; simp))) a9, a1, a2, a3, a4, fun j hj8 => ?_, a8, a9⟩
  by_cases h8 : j = g8
  · rw [h8]; exact a5
  · by_cases hin : ∃ q ∈ p.kept, gk q.1 = j
    · obtain ⟨q, hq1, hq2⟩ := hin; rw [← hq2]; exact a6 q hq1
    · have hn : ∀ q ∈ p.kept, gk q.1 ≠ j := fun q h1 h2 => hin ⟨q, h1, h2⟩
      rw [a7 j h8 hn]
      exact hg j (by
        have : j.val ≠ 8 := fun h => h8 (Fin.ext h)
        omega) hn

end Prg

/-- Every C routine in the list has its proved effect. -/
def FAll (ks : List (String × (Backend.St → Backend.St))) : List Foreign → Prop
  | [] => True
  | g :: r => FOk ks g ∧ FAll ks r

theorem FAll.mem {ks : List (String × (Backend.St → Backend.St))} : ∀ {l : List Foreign}, FAll ks l → ∀ g ∈ l, FOk ks g
  | [], _, _, h => absurd h List.not_mem_nil
  | _ :: _, h, g, hg => by
    rcases List.mem_cons.mp hg with rfl | hg
    · exact h.1
    · exact FAll.mem h.2 g hg

/-- The C routines a program calls, call by call. -/
def foreigns (P : Program) : List Foreign := P.flatMap fun f => Stmt.foreignsOfL f.body

theorem foreigns_of {ks : List (String × (Backend.St → Backend.St))} {P : Program} {l : List Foreign}
    (hl : foreigns P = l) (h : FAll ks l) : ForeignsOk ks P :=
  fun f hf g hg => h.mem g (hl ▸ List.mem_flatMap.mpr ⟨f, hf, hg⟩)

/-- Closes `a = b` with `Eq.refl b`, checked by the kernel only. -/
macro "kernel_rfl" : tactic => `(tactic| run_tac do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_, _, b) := (← g.getType).eq? | throwError "not an equation"
  g.assign (← Lean.Meta.mkEqRefl b))

end Vspa.Pack.ProgPacked
