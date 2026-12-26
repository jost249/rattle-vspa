/-
The end-to-end theorem for a program, from its build (docs/PROOFS.md, link 12). Writes a Lean file with
the program (the driver's MIR of ENTRY and what it calls), the certificate of its packing, the two
checks, and `Prg.packed_returns` for them (`Prg.packed` if a function checks its own frame). If all functions have
homes, `Prg.packed_total` as well, which covers the runs that panic, and `Prg.packed_source`, whose premise is a run of the MIR
before the driver's passes; and the two for the run of the text, its kernels and `rattle_panic` on `Machine/Full.lean`:
`Prg.full_total` and `Prg.full_source`. If no function checks its own frame, `Prg.full_returns` too. Lean has to accept that file: target `prog` of the Makefile runs both.

    lake env lean --run tests/translation/ProgFile.lean MIR_DIR ENTRY KINDS LIMIT OUT.lean [PACKED.sx NAME] [--no-homes] [--no-sched] [--sx=FILE] [--tables=BASE,SIZE] [--unproved] [--place=MESSAGE,SIZE,REPLY [--window=END]] [--elf=IMAGE [--elf-flips]] [--kernels=MODULE:CONST] [--no-stack-check]

KINDS are the C arguments in order, `i` for an integer and `p` for a pointer (`-` for none). LIMIT is the
image's stack limit in half-words. Without PACKED.sx the packer is run here; with it, the certificate is
that of the text the image is linked from, which must be the driver's output for this program.

With `--sx=FILE` the packed text goes to FILE, as the C routine `ENTRY`, to assemble and link.

With `--place`, ENTRY gets its message by the platform calls `vspa_receive` and `vspa_complete` (docs/BACKEND.md):
the message of at most SIZE bytes is at byte address MESSAGE, the reply (`result`, `status`, `answer`) at REPLY. Both have to end at END (0x4000)
or before: the M4 does not see the data memory from there on (docs/STARTUP.md). ENTRY has no arguments (KINDS
is `-`), and the theorem is `Prg.wake_source`, from the wake-up to the `done` (docs/STARTUP.md). With `--sx`, FILE.stub gets the text of the stub,
of `rattle_complete` and of `rattle_panic`.

With `--elf`, IMAGE is a linked file, and nothing is written unless its code is that of the theorem: the text, the kernels, the stub and `rattle_panic`,
encoded here and compared word by word at the addresses of the image (VspaModel/Pack/LinkedImage.lean).
With `--elf-flips`, images with one bit flipped have to be refused.
With `--buffers=SYM:SIZE:ALIGN,...`, one for each `p` of KINDS in order (`-` for one that is not known; sizes in bytes), the image's buffers have to be aligned, long enough and apart.

With `--kernel-premises=KERNEL:CONDITION,...` these conditions of own kernels, which nothing here proves, are premises of the theorems. One that is neither proved nor listed is refused.
With `--kernels`, CONST in the module MODULE is a list of the project's own proved kernels (`List OwnKernel`, docs/OWN_KERNELS.md) that ENTRY may
call beside those proved here. If it calls one, the theorems end at the packed code: there is none on `Machine/Full.lean`. If CONST is a
`List FullKernel`, whose proofs are about the kernels' texts, there are the same theorems as for the kernels proved here.

With `--no-stack-check`, an entry that calls C routines only is compiled without the entry stub and its stack check (Pack/DirectEntry.lean). The
theorems, `prg_direct` and `prg_fullDirect`, then have the room on the stack as a premise. An entry that cannot do without is refused.

Every function gets an allocation (docs/REGALLOC.md) and is compiled with it. With `--no-homes` all locals stay in the frame. The
ops of a block may stand in another order (docs/PACK.md) unless `--no-sched` is given. All passes are on; `RATTLE_FILL=0`, `RATTLE_SIMP=0`,
`RATTLE_IFS=0`, `RATTLE_UNROLL=0`, `RATTLE_STRIDE=0`, `RATTLE_CONST=0`, `RATTLE_ROUNDS=0`, `RATTLE_ADR=0` and `RATTLE_HWLOOP=0` turn one off (without homes these are off unless set to 1). `RATTLE_PARK=0`: a leaf that needs `g9` to `g11` has the entry stub.
`RATTLE_OPT=3` is for speed at the price of bytes: rounds overlap wherever that makes them shorter (`RATTLE_ROUNDS=all`). `RATTLE_SIZE=1` is for small code: loops get no copies, and `fill` is off. `vspa-isel-test`
has them off, so a PACKED.sx from there needs the same switches on both sides.

Not proved, only compared: reading the MIR folder and the packed text.
-/
import VspaModel.Pack.PackOps
import VspaModel.Pack.PackedRun
import VspaModel.Pack.CertOf
import VspaModel.Pack.ProgPacked
import VspaModel.Backend.LoadMir
import VspaModel.Backend.MirShow
import VspaModel.Pack.MakePrg
import VspaModel.Pack.RoundPick
import VspaModel.Pack.Wake
import VspaModel.Pack.EntryKernels
import VspaModel.Pack.PanicReply
import VspaModel.Pack.ProgFull
import VspaModel.Pack.FullTotal
import VspaModel.Pack.FullText
import VspaModel.Pack.LinkedImage
import VspaModel.Backend.CopybitsCall
import VspaModel.Backend.VecCall
import VspaModel.Backend.Fill
import VspaModel.Pack.OwnFull
import VspaModel.Pack.OwnPremises
import Lean
open Vspa Vspa.Backend Vspa.Backend.Mir Vspa.Pack Vspa.Pack.BlockCheck Vspa.Pack.CertOf Vspa.Pack.ProgPacked

/-- The Lean name of a kernel, and of the theorem on its effect (`FOk knownKernels`). -/
def kernelName (f : Foreign) : String × String :=
  let n := if f.sym == sumLo2.sym then "sumLo2" else if f.sym == copy.sym then "copy"
    else if f.sym == copybits.sym then "copybits" else if f.sym == bitrev.sym then "bitrev"
    else if f.sym == vecAdd.sym then "vecAdd" else if f.sym == vecMul.sym then "vecMul"
    else "complete"
  (n, n ++ "_fok")

/-- The constructor of a kernel. -/
def kerName [Own] : Ker → String
  | .own i => s!"own ⟨{i.val}, by decide⟩"
  | .sumLo2 => "sumLo2" | .copy => "copy" | .copybits => "copybits"
  | .bitrev => "bitrev" | .vecAdd => "vecAdd" | .vecMul => "vecMul"

/-- The project's own kernels, read from its compiled module: a `List OwnKernel` or a `List FullKernel`. -/
unsafe def ownKernelsU (mod const : Lean.Name) : IO (List OwnKernel ⊕ List FullKernel) := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := `Init }, { module := mod }] {}
  let some c := env.find? const | throw (IO.userError s!"{mod} has no {const}")
  let list := fun n => Lean.mkApp (.const ``List [.zero]) (.const n [])
  if c.type == list ``OwnKernel then return .inl (← IO.ofExcept (env.evalConst (List OwnKernel) {} const))
  if c.type == list ``FullKernel then return .inr (← IO.ofExcept (env.evalConst (List FullKernel) {} const))
  throw (IO.userError s!"{const} is not a List OwnKernel, nor a List FullKernel")

@[implemented_by ownKernelsU] opaque ownKernels (mod const : Lean.Name) : IO (List OwnKernel ⊕ List FullKernel)

/-- The stack that the entry of `src` needs above its `top`, in bytes, before any pass: what the source's proof asks for (`ImageHas.fits`). -/
def srcNeed (src : Program) (entry : String) : Nat := 2 * needOf src [] (src.length + 1) entry
/-- The premises of `Prg.message_answered` that are about the numbers of this program. -/
def answeredOk (pl : EntryCalls.Place) (src : Program) (p : Prg) : Bool := pl.size % 2 == 0 && srcNeed src p.entry.name ≤ 2 * p.needE

/-- How a condition of an own kernel is settled: by the walk, in `n` steps, with these arguments known, or as a premise. -/
inductive Settled where
  | walk (n : Nat) (known : List (Nat × Word))
  | premise

/-- What the walk needs, if it proves the condition. -/
def walked (src : Program) (entry : String) (kinds : Nat) (sym : String) (F : CallForm) (known : List (Nat × Word)) : Option Nat :=
  [64, 256, 1024, 4096, 16384].find? fun n => walkFn src n sym F entry (argsGiven kinds known)

/-- At a call that the walk finds, the condition fails whatever is not known. -/
def refuted (src : Program) (entry : String) (kinds : Nat) (sym : String) (F : CallForm) (known : List (Nat × Word)) : Bool :=
  match src.find? (·.name == entry) with
  | none => false
  | some fn =>
    let go := fun T => Mir.walk src T 16384 (argsKnown 0 (argsGiven kinds known)) fn.body
    go (fun _ _ => true) && !go fun s ks => !(s == sym && F.fails ks)

/-- The theorems with the conditions of own kernels as premises, each under the name `KERNEL_CONDITION`. `noFull`: none on `Machine/Full.lean`. -/
def premiseFile (settled : List (String × CallCond × Settled)) (syms : List String) (p : Prg) (l : Nat) (filled message noFull closed answered : Bool) : String :=
  let left : List (String × CallCond) := settled.filterMap fun (s, c, h) => match h with | .premise => some (s, c) | _ => none
  let args : List (Nat × Word) := (settled.flatMap fun (_, _, h) => match h with | .walk _ k => k | _ => []).eraseDups
  let argBind := String.join (args.map fun (i, v) => s!"    (prg_arg{i} : cArgValS prg.kinds ?s {i} = {v.toNat}#32)\n")
  let names := left.map (fun (s, c) => s!"{s}_{c.name}")
  let binds := fun (top ss st : String) => String.join (left.map fun (s, c) =>
    s!"    ({s}_{c.name} : AtCalls Gd prgSrc prgSyms {repr s} ({c.form.text}) {top} {ss} e m)\n") ++ argBind.replace "?s" st
  let pass := String.join ((names ++ args.map fun (x : Nat × Word) => s!"prg_arg{x.1}").map (" " ++ ·))
  let proof := fun (walk : Nat → List (Nat × Word) → String) => settled.foldr (fun (s, c, h) t =>
    s!"(And.intro {match h with | .premise => s!"{s}_{c.name}" | .walk n k => walk n k}\n    {t})") "trivial"
  let prs := fun (k : List (Nat × Word)) => s!"[{", ".intercalate (k.map fun (i, v) => s!"({i}, {v.toNat}#32)")}]"
  let entry := repr p.entry.name
  let call := if message then s!"[.call 0 (.fn {entry}) []]" else "(prg.callOf s)"
  let q0 := "(fun c => (putC prgSrc c).asks prgSyms .nothing)"
  let run := fun (top ss : String) => s!"    (hx : execG Gd (prgSrc.asks prgSyms .nothing) fuel {top} {ss} e m = some (r, e1, m1)) =>\n"
  let mem := "(fuel : Nat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res) (e1 : Nat → Word) (m1 : Nat → Half) hAg\n"
  let ax := fun (n : String) => s!"/-- info: 'Vspa.Pack.ProgPacked.Gen.{n}' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n#guard_msgs in #print axioms {n}\n\n"
  let df := fun (n of : String) => s!"set_option linter.defProp false in\n/-- `{of}` with each condition on the calls of own kernels as a premise of its own. -/\ndef {n} := "
  let topB := " (hG : ∀ x, Gd x = true → x < Vspa.Target.dataHalves)"
  let topA := " hG"
  let sTop := "(2 * (prg.spAt s.sp).toNat)"
  let fTop := "(2 * (prg.spAt F.sp).toNat)"
  let bTop := "(2 * (prg.spAt base).toNat)"
  let fSt := s!"(FullRun.scalarOf {(p.ops (BitVec.ofNat 32 l)).length} F)"
  let fCall := s!"(prg.callOf {fSt})"
  let panics := "fun {K : Backend.St → Backend.St} {V : Nat → Prop} {d : Nat} (hC : PanicC K V d)\n    (hpc : ∀ (s : Backend.St) (pc : Nat), K { s with pc := pc } = { K s with pc := pc }) (Gd : Nat → Bool)"
  let base := s!"fun \{base : Word} (hb : spMax ≤ base.toNat) (hbl : base.toNat ≤ ({l}#32).toNat) (hbe : base.toNat % 2 = 0) "
  let bindsM := String.join (left.map fun (s, c) =>
    s!"    ({s}_{c.name} : AtCallsM prgSrc prgPlace prgSyms {repr s} ({c.form.text}) prg.entry.name ?top ?e ?m)\n")
  let bindsM := fun (e m : String) => ((bindsM.replace "?top" bTop).replace "?e" e).replace "?m" m
  let passM := String.join (names.map (" " ++ ·))
  "/-! ## The conditions on the calls of own kernels -/\n\ndef prgSyms : List String := " ++ s!"{repr syms}\n" ++
  "theorem prg_asks : prgSrc.asks prgSyms (OwnKernel.pres prgOwn) = prgSrc := by kernel_rfl\n\n" ++
  "/-- The run that the theorems above start from, from one in which own kernels ask for nothing, and the conditions that nothing here proves. -/\n" ++
  "theorem prg_calls {Gd : Nat → Bool} {top fuel : Nat} " ++ (if message then "" else "{s : Backend.St} ") ++ "{e : Nat → Word} {m : Nat → Half} {r : Mir.Res × (Nat → Word) × (Nat → Half)}\n" ++
  binds "top" call "s" ++
  s!"    (h : execG Gd (prgSrc.asks prgSyms .nothing) fuel top {call} e m = some r) : execG Gd prgSrc fuel top {call} e m = some r :=\n" ++
  "  calls_of (L := prgOwn) prg_asks " ++ proof (fun n k => s!"(atCalls_of_walk (n := {n}) (ks := argsGiven {p.kinds.length} {prs k})\n      " ++
    (if message then "(agree_none _)" else s!"(agree_of (n := {p.kinds.length}) (prs := {prs k}) (val := cArgValS prg.kinds s) " ++ k.foldr (fun (i, _) t => s!"(And.intro prg_arg{i} {t})") "trivial" ++ " rfl)") ++ " (by kernel_true))") ++ " h\n\n" ++
  ax "prg_calls" ++
  (if message then
    df "prg_messageAt" "prg_message" ++ base ++ s!"(Gd : Nat → Bool){topB} hV s hpc hq hj ht hret hcalls hGd\n    " ++ mem ++ binds bTop call "s" ++ run bTop call ++
    s!"  prg_message hb hbl hbe Gd{topA} hV s hpc hq hj ht hret hcalls hGd fuel e m r e1 m1 hAg (prg_calls{pass} hx)\n\n" ++ ax "prg_messageAt" ++
    (if noFull then "" else "section\nattribute [local instance] prgKernels\n\n" ++
      df "prg_fullWakeAt" "prg_fullWake" ++ base ++ s!"(I : Image) (Gd : Nat → Bool){topB} hV hGd F h\n    " ++ mem ++ binds bTop call "s" ++ run bTop call ++
      s!"  prg_fullWake hb hbl hbe I Gd{topA} hV hGd F h fuel e m r e1 m1 hAg (prg_calls{pass} hx)\n\n" ++ ax "prg_fullWakeAt" ++
      (if closed then
        "/-- The same for `Answers`: the premises hold with whatever routine stands for `rattle_complete`. -/\n" ++
        s!"theorem prg_callsM \{base : Word} \{e : Nat → Word} \{m : Nat → Half} \{After : Word → (Nat → Half) → Prop}\n{bindsM "e" "m"}" ++
        s!"    (h : Answers {q0} prg.entry.name prgPlace {bTop} e m After) : Answers (putC prgSrc) prg.entry.name prgPlace {bTop} e m After :=\n" ++
        "  answers_of (L := prgOwn) prg_asks (by decide) " ++ proof (fun n _ => s!"(atCallsM_of_walk (n := {n}) (by kernel_true))") ++ " h\n\n" ++ ax "prg_callsM" ++
        df "prg_closedAt" "prg_closed" ++ base ++ "(I : Image) hroom hout (F : Vspa.Machine.Full.St) h {After : Word → (Nat → Half) → Prop} hAf (e : Nat → Word)\n" ++ bindsM "e" "(Vspa.Machine.Full.halfAt F.m)" ++
        s!"    (hA : Answers {q0} prg.entry.name prgPlace {bTop} e (Vspa.Machine.Full.halfAt F.m) After) =>\n" ++
        s!"  prg_closed hb hbl hbe I hroom hout F h hAf e (prg_callsM (base := base) (e := e) (m := Vspa.Machine.Full.halfAt F.m) (After := After){passM} hA)\n\n" ++ ax "prg_closedAt" else "") ++
      (if answered then
        df "prg_answeredAt" "prg_answered" ++ base ++ "(I : Image) hroom hout {Contract : List Nat → Word → Word → List Nat → Prop}\n" ++
        s!"    (hS : SourceGives {q0} prg.entry.name prgPlace prgNeed Contract) (F : Vspa.Machine.Full.St) h\n" ++ bindsM "(fun _ => 0#32)" "(Vspa.Machine.Full.halfAt F.m)" ++ "    =>\n" ++
        "  Prg.message_answeredAt (Q := putC prgSrc) prg_put prg_ok prg_homed prg_cert prg_callOk (show prg.kinds = [] from rfl) (by decide) (by decide) hb hbl hbe (q := prgPlace) (by decide) prg_foreignsM (.place (by decide) (by decide) prg_stackIn)\n" ++
        "    (prg_carries _" ++ (if filled then " (by decide)" else "") ++ s!") prg_len prg_textL I (name := {repr ("_" ++ p.entry.name)}) rfl rfl (need := prgNeed) (by decide) (by decide) (by decide)\n" ++
        s!"    hroom hout hS F h (fun _ hA => prg_callsM{passM} hA)\n\n" ++ ax "prg_answeredAt" else "") ++ "end\n\n")
  else if p.direct then
    df "prg_directAt" "prg_direct" ++ s!"fun (Gd : Nat → Bool){topB} (s : Backend.St) hpc hq hj ht hsb hev hroom hGd ret rest hrs hret hcalls\n    " ++ mem ++ binds sTop call "s" ++ run sTop call ++
    s!"  prg_direct Gd{topA} s hpc hq hj ht hsb hev hroom hGd ret rest hrs hret hcalls fuel e m r e1 m1 hAg (prg_calls{pass} hx)\n\n" ++ ax "prg_directAt" ++
    (if noFull then "" else "section\nattribute [local instance] prgKernels\n\n" ++
      df "prg_fullDirectAt" "prg_fullDirect" ++ s!"fun (I : Image) (Gd : Nat → Bool){topB} (F : Vspa.Machine.Full.St) h hsb hev hroom hGd\n    " ++ mem ++ binds fTop fCall fSt ++ run fTop fCall ++
      s!"  prg_fullDirect I Gd{topA} F h hsb hev hroom hGd fuel e m r e1 m1 hAg (prg_calls{pass} hx)\n\n" ++ ax "prg_fullDirectAt" ++ "end\n\n")
  else if p.homed then
    df "prg_sourceAt" "prg_source" ++ panics ++ s!"{topB} hd (s : Backend.St) hpc0 hq hj ht hV ret rest hrs hret hcalls hsb hsl hev hcs2 hGd\n    " ++ mem ++ binds sTop call "s" ++ run sTop call ++
    s!"  prg_source hC hpc Gd{topA} hd s hpc0 hq hj ht hV ret rest hrs hret hcalls hsb hsl hev hcs2 hGd fuel e m r e1 m1 hAg (prg_calls{pass} hx)\n\n" ++ ax "prg_sourceAt" ++
    (if noFull then "" else "section\nattribute [local instance] prgKernels\n\n" ++
      df "prg_fullSourceAt" "prg_fullSource" ++ s!"fun (I : Image) (Gd : Nat → Bool){topB} \{x : Nat} (hx2 : x % 2 = 0) (F : Vspa.Machine.Full.St) h hV hsb hsl hev hcs2 hGd\n    " ++ mem ++ binds fTop fCall fSt ++ run fTop fCall ++
      s!"  prg_fullSource I Gd{topA} hx2 F h hV hsb hsl hev hcs2 hGd fuel e m r e1 m1 hAg (prg_calls{pass} hx)\n\n" ++ ax "prg_fullSourceAt" ++ "end\n\n")
  else "")

/-- `src` is the MIR before the driver's passes; `fill`, `simp`, `ifs`, `unroll`, `stride`, `con`, `near`: these passes ran, `small`: with `Limits.small`; `homes`: `Program.init` ran.
The instance has the project's own kernels that are proved on the machine; `ownL` has them too, or those that are not. -/
def progFile [Own] (tables : List Table) (settled : List (String × CallCond × Settled)) (ownAt : Option (String × String)) (ownL : List OwnKernel) (place : Option EntryCalls.Place) (src : Program) (fill simp ifs unroll small stride con near homes : Bool) (rounds : Program → List RoundAt) (p : Prg) (cert : Packing) (l : Nat) (what : String) : String :=
  let blk := fun ((m, t, kc, pl) : Cert) => s!"  ({m}, {t}, {kc}, {pl})"
  let fs := foreigns p.fns
  let kind : CArg → String := fun | .int => ".int" | .ptr => ".ptr"
  let show_ : Program → List String := (·.map MirShow.showFn)
  -- the project's own kernels that the program calls, by their places in the list
  let nth := fun (f : Foreign) => ownL.findIdx? (·.g.sym == f.sym)
  let own := fs.any fun f => (nth f).isSome
  -- no theorem on `Machine/Full.lean`: one of them is only known by its effect
  let noFull := own && (Own.list).isEmpty
  -- a part of the file in which the kernels are those of the project, too
  let withOwn := fun (s : String) => if s.isEmpty || !own then s else "section\nattribute [local instance] prgKernels\n\n" ++ s ++ "end\n\n"
  let fokM := fun (f : Foreign) => match nth f with
    | some i => s!"own_fokM he ⟨{i}, by decide⟩"
    | none => (kernelName f).2 ++ "M he"
  let gName := fun (f : Foreign) => match nth f with
    | some i => s!"(OwnKernel.nth prgOwn {i})"
    | none => "Mir." ++ (kernelName f).1
  let showFn := fun (f : Fn) => fs.foldl (fun t f => if (nth f).isSome then t.replace s!"(.foreign ?{f.sym})" s!"(.foreign {gName f})" else t) (MirShow.showFn f)
  -- a pass that changes nothing is left out
  let filled := fill && show_ src.fill != show_ src
  let top := " (hTop : Gd (2 ^ 31 - 2) = false)"
  let hTop := if filled then top else ""
  -- `InDataMemory`, but for the stack, which the file proves (`prg_stackIn`). The theorems on `Machine/Full.lean` ask for it. Those on the scalar machine
  -- hold without; the file's have it all the same, because the chip has no such memory.
  let topD := " (hG : ∀ x, Gd x = true → x < Vspa.Target.dataHalves)"
  let hD := "⟨hG, prg_stackIn⟩"
  let hGt := "(fun _ => InDataMemory.small " ++ hD ++ ")"
  let topOf := if filled then " (InDataMemory.last " ++ hD ++ ")" else ""
  -- the program before `init`, its text, and that of the proof that the passes up to there keep every run
  let q := if filled then (src.fill, "prgSrc.fill", "(fill_carries Gd hTop prgSrc)") else (src, "prgSrc", "(Carries.refl Gd prgSrc)")
  let pass := fun (on : Bool) (f : Program → Program) (nm thm : String) (q : Program × String × String) =>
    let (mid, t, h) := q
    if on && show_ (f mid) != show_ mid then (f mid, s!"(Program.{nm} {t})", s!"({h}.trans ({thm} Gd _))") else q
  let q := pass simp (·.simp) "simp" "simp_carries" q
  let q := pass (ifs || unroll) (·.flips) "flips" "flips_carries" q
  -- the locals that a function gets for `ifs`, by name
  let room := if ifs then q.1.room else []
  let q := if room.isEmpty then q else (q.1.layBy room, s!"(Program.layBy {repr room} {q.2.1})", s!"({q.2.2}.trans (layBy_carries Gd _ _))")
  let q := pass ifs (·.choose) "choose" "choose_carries" q
  let q := if small then pass unroll (·.unroll .small) "unroll .small" "unroll_carries .small" q
    else pass unroll (·.unroll {}) "unroll {}" "unroll_carries {}" q
  -- the stepped addresses, by name, and the copies they leave
  let ptr : String × Ptr → String := fun (n, P) => s!"({repr n}, ⟨{P.p}, {P.i}, {MirShow.opnd P.b}, {P.k.toNat}#32, {P.d.toNat}#32, {P.wide}⟩)"
  let round := fun (q : Program × String × String) =>
    let (mid, t, h) := q
    let ptrs := if stride then mid.ptrs else []
    let q := if ptrs.isEmpty then q else ((mid.strideBy ptrs).simp, s!"(Program.simp (Program.strideBy [{", ".intercalate (ptrs.map ptr)}] {t}))",
      s!"(({h}.trans (strideBy_carries Gd _ _)).trans (simp_carries Gd _))")
    pass unroll (·.tidy) "tidy" "tidy_carries" q
  let q := round q
  let q := if unroll then pass unroll (·.weave) "weave" "weave_carries" (round q) else q
  let q := pass unroll (·.walks) "walks" "walks_carries" q
  let q := pass unroll (·.indexes) "indexes" "indexes_carries" q
  -- the loops whose rounds overlap: function, counter, pointer
  let loops := if unroll then rounds q.1 else []
  let q := if loops.isEmpty then q else (q.1.roundsBy loops, s!"(Program.roundsBy {repr loops} {q.2.1})", s!"({q.2.2}.trans (roundsBy_carries Gd _ _))")
  -- the constants and addresses in registers, by name
  let one : String × Con → String := fun (n, C) => s!"({repr n}, ⟨{C.t}, {MirShow.opnd C.v}, {C.bin}, {C.elem}⟩)"
  let cons := if con then q.1.conList bigImm 4 else []
  let q := if cons.isEmpty then q else (q.1.conBy cons, s!"(Program.conBy [{", ".intercalate (cons.map one)}] {q.2.1})",
    s!"({q.2.2}.trans (conBy_carries Gd _ _))")
  let q := pass near (·.near) "near" "near_carries" q
  let q := pass unroll (·.signs) "signs" "signs_carries" q
  let q := pass ifs (·.condOps) "condOps" "condOps_carries" q
  let q := pass ifs (·.bits) "bits" "bits_carries" q
  let (mid, q) := pass unroll (·.enters) "enters" "enters_carries" q
  let laid := show_ mid.lay != show_ mid
  -- the layout, with the names it took
  let names := ((mid.zip mid.lay).filter fun (f, g) => f.locals != g.locals).map fun (f, _) => (f.name, f.scalars)
  let q := if laid then (s!"(Program.layBy {repr names} {q.1})", s!"({q.2}.trans (layBy_carries Gd _ _))") else q
  let q := if homes then (s!"{q.1}.init", s!"{q.2}.trans (init_carries Gd _)") else q
  -- the exchanged places, with the numbers written down
  let ord := if homes then orders Fn.allocate mid.lay.init else []
  let q := if ord.isEmpty then q else (s!"(Program.orderBy {repr ord} {q.1})", s!"({q.2}).trans (orderBy_carries Gd _ _)")
  let alloc : String × Alloc → String := fun (n, a) =>
    s!"({repr n}, \{ regs := {a.regs}, dead := {a.dead}, fused := {a.fused}, saves := {a.saves}, arrays := {a.arrays}{if a.adrs.isEmpty then "" else s!", adrs := {a.adrs}"}{if a.hw then ", hw := true" else ""}{if a.free == 0 then "" else s!", free := {a.free}"} })"
  let entryCalls := place.isSome
  let pl := place.getD ⟨0, 0, 0⟩
  let (ks, ksOk) := if entryCalls then ("entryKernels", "entryKernels_ok") else ("knownKernels", "knownKernels_ok")
  let fok := fun (f : Foreign) => let n := (kernelName f)
    if !entryCalls then n.2 else if f.sym == completeSym then "complete_entry" else s!"fok_entry {n.2}"
  let fok := fun (f : Foreign) => if !own then fok f else match nth f with
    | some i => s!"OwnKernel.fok {ks} prg_own {i} (by decide +kernel)"
    | none => s!"OwnKernel.fok_base prg_own ({if f.sym == completeSym then ".inr rfl" else ".inl (by decide +kernel)"}) ({fok f})"
  let noPanic := if own then "(OwnKernel.no_panic prg_own rfl)" else "rfl"
  let (ks, ksOk) := if own then (s!"(OwnKernel.ks prgOwn {ks})", s!"(OwnKernel.ksOk {ksOk} prgOwn)") else (ks, ksOk)
  let thm := if own && p.chk.isEmpty then s!"Prg.packed_returnsK prg_ok prg_cert rfl (by decide) (by decide) prg_foreigns {ksOk}"
    else if own then s!"Prg.packed prg_ok prg_cert (by decide) (by decide) prg_foreigns {ksOk}"
    else if p.chk.isEmpty then "Prg.packed_returns prg_ok prg_cert rfl (by decide) (by decide) prg_foreigns"
    else "Prg.packed prg_ok prg_cert (by decide) (by decide) prg_foreigns knownKernels_ok"
  "/-\nGenerated by tests/translation/ProgFile.lean. Do not edit.\n" ++ what ++ "\n" ++
  (if own && !noFull then
    "\nThis program calls kernels that have proofs of their own (" ++ ", ".intercalate ((fs.filter (nth · |>.isSome)).map (·.sym)).eraseDups ++
    "), on the text of each (`FullKernel`).\n"
  else if own then
    "\nUP TO THE PACKED CODE ONLY. This program calls kernels that have proofs of their own (" ++ ", ".intercalate ((fs.filter (nth · |>.isSome)).map (·.sym)).eraseDups ++
    ").\nThe theorems take each call as one step to the state in which the kernel's own run ends (`OwnKernel.Runs`).\n" ++
    "There is NO theorem on `Machine/Full.lean`: nothing here says that the routine's text does this on the whole-program machine.\n" ++
    String.join ((ownL.filter fun k => fs.any (·.sym == k.g.sym)).flatMap fun k => k.fixed.map fun f =>
      s!"Assumed of the image: {f.sym} is at byte {f.addr}" ++ (if f.words.isEmpty then "" else s!", and its {f.words.length} words are there at the call") ++
      s!" ({k.g.sym}); `--elf` compares the address{if f.words.isEmpty then "" else " and the words as loaded"}.\n")
  else "") ++
  (if own then
    let left : List (String × CallCond) := settled.filterMap fun (s, c, h) => match h with | .premise => some (s, c) | _ => none
    let given : List (Nat × Word) := (settled.flatMap fun (_, _, h) => match h with | .walk _ k => k | _ => []).eraseDups
    (if left.isEmpty then "\nEach condition that an own kernel has on its call is proved at every call.\n"
     else "\nPREMISES. Nothing here proves these conditions on the calls of own kernels. The theorems with `At` at the end of their names have each as a premise:\n" ++
      String.join (left.map fun (s, c) => s!"  {s}_{c.name}: {c.says}\n")) ++
    String.join (given.map fun (i, v) => s!"  prg_arg{i}: C passes the byte address {v.toNat} as argument {i}\n") else "") ++ "-/\n" ++
  "import VspaModel.Pack.ProgPanic\nimport VspaModel.Pack.ProgFull\nimport VspaModel.Pack.FullTotal\n" ++ (if p.direct then "import VspaModel.Pack.DirectProg\n" else "") ++ "import VspaModel.Backend.CopybitsCall\nimport VspaModel.Backend.Order\nimport VspaModel.Backend.Walk\nimport VspaModel.Backend.Enter\nimport VspaModel.Backend.CondOps\nimport VspaModel.Backend.Rounds\nimport VspaModel.Backend.Bits\n" ++
  (if own then "import VspaModel.Pack.OwnFull\nimport VspaModel.Pack.OwnPremises\nimport " ++ (ownAt.map (·.1)).getD "" ++ "\n" else "") ++
  (if entryCalls then "import VspaModel.Pack.Wake\nimport VspaModel.Pack.FullWake\nimport VspaModel.Pack.SourceTwin\nimport VspaModel.Pack.EntryKernels\nimport VspaModel.Pack.PanicReply\n" else "") ++ "\nnamespace Vspa.Pack.ProgPacked.Gen\n" ++
  "open Vspa.Backend Vspa.Backend.Mir Vspa.Pack.BlockRun Vspa.Pack.BlockCheck\n\n" ++
  "attribute [local instance] Vspa.Backend.Own.none\n\n" ++
  (if own then "/-- The project's own kernels" ++ (if noFull then "" else ", each call as one step") ++ ". -/\nabbrev prgOwn : List OwnKernel := _root_." ++ (ownAt.map (·.2)).getD "" ++
    (if noFull then "" else ".map FullKernel.toOwn") ++
    "\n\n/-- Their names are different, and none is taken. -/\ntheorem prg_own : OwnKernel.okFor prgOwn knownNames = true := by kernel_true\n\n" ++
    (if noFull then "" else "/-- The same with their texts. -/\n@[reducible] def prgKernels : Own := ⟨_root_." ++ (ownAt.map (·.2)).getD "" ++ ", by decide +kernel, by decide +kernel⟩\n\n") else "") ++
  "def prg : Prg where\n  fns := [\n" ++
  ",\n".intercalate (p.fns.map fun f => "  { " ++ showFn f ++ " }") ++ "]\n" ++
  s!"  ent := {p.ent}\n  kinds := [{", ".intercalate (p.kinds.map kind)}]\n  at_ := {p.at_}\n" ++
  s!"  need := {p.need}\n  frames := {p.frames}\n  chk := {repr p.chk}\n" ++
  s!"  als := [{", ".intercalate (p.als.map alloc)}]\n  arr := {p.arr}\n{if p.bare then "  bare := true\n" else ""}{if p.direct then "  direct := true\n" else ""}" ++
  (if tables.isEmpty then "" else "  -- not covered by the proof: `prg_ok` fails\n  tables := [" ++
    ", ".intercalate (tables.map fun t => s!"⟨{t.addr}, [{", ".intercalate (t.words.map fun w => s!"{w.toNat}#32")}]⟩") ++ "]\n") ++ "\n" ++
  "def prgCert : List Cert := [\n" ++ ",\n".intercalate (cert.1.map blk) ++ "]\n\n" ++
  "/-- The new order of each block's ops: which of those that are left comes next. -/\ndef prgOrders : Orders := [\n" ++
  ",\n".intercalate (cert.2.map fun ks => s!"  [{", ".intercalate (ks.map fun | some k => s!"some {k}" | none => "none")}]") ++ "]\n\n" ++
  s!"theorem prg_ok : prg.{if p.direct then "okP" else "ok"} {l}#32 = true := by kernel_true\n" ++
  s!"theorem prg_cert : prg.packOk (prgCert, prgOrders) {l}#32 = true := by kernel_true\n" ++
  "/-- The entries of the hardware return stack (16) that have to be free when the program starts. -/\n" ++
  s!"theorem prg_returns : prg.returns {l}#32 = {p.returns (BitVec.ofNat 32 l)} := by kernel_rfl\n" ++
  s!"/-- The stack, and what `rattle_panic` may use behind it, end in the data memory. -/\ntheorem prg_stackIn : ({l}#32).toNat + Prg.stackReserve ≤ Vspa.Target.dataHalves := by decide\n" ++
  (if p.bare then
    s!"/-- A leaf without stub, frame and stack check. -/\ntheorem prg_bare : prg.bareOn {l}#32 = true := by kernel_true\n\nset_option linter.defProp false in\n" ++
    "/-- It returns, and nothing is asked of the stack. -/\n" ++
    "def prg_leaf := fun (Gd : Nat → Bool)" ++ topD ++ s!" =>\n  Prg.packed_leaf prg_bare prg_ok prg_cert {ksOk} Gd {hGt}\n\n" ++
    "/-- info: 'Vspa.Pack.ProgPacked.Gen.prg_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n" ++
    "#guard_msgs in #print axioms prg_leaf\n\n"
  else if p.direct then s!"/-- No stub and no stack check. -/\ntheorem prg_directOn : prg.directOn {l}#32 = true := by kernel_true\n"
  else s!"theorem prg_panic : isStart (prg.blks (prgCert, prgOrders) {l}#32) prg.panicAt = true := by kernel_true\n") ++
  s!"theorem prg_foreigns : ForeignsOk {ks} prg.fns :=\n  foreigns_of (l := [" ++
  ", ".intercalate (fs.map gName) ++ "]) (by kernel_rfl)\n    " ++
  (if fs.isEmpty then "trivial" else "⟨" ++ ", ".intercalate (fs.map fok) ++ ", trivial⟩") ++ "\n\n" ++
  (if entryCalls then "" else (if p.direct then "" else "set_option linter.defProp false in\n" ++
  "def prg_runs := fun (Gd : Nat → Bool)" ++ topD ++ s!" =>\n  {thm} Gd {hGt}\n\n" ++
  "/-- info: 'Vspa.Pack.ProgPacked.Gen.prg_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n" ++
  "#guard_msgs in #print axioms prg_runs\n\n") ++
  -- the same on the whole-program machine, with the kernels' own runs
  withOwn ((if !noFull && (p.chk.isEmpty || p.homed) then
    s!"theorem prg_foreignsM (e : Ker × Backend.St → Backend.St) ({if fs.isEmpty then "_he" else "he"} : ∀ c, CallPreM c → CallOk c.1 c.2 (e c)) :\n" ++
    "    ForeignsOk (ksOf e) prg.fns :=\n  foreigns_of (l := [" ++ ", ".intercalate (fs.map gName) ++
    "]) (by kernel_rfl)\n    " ++ (if fs.isEmpty then "trivial" else "⟨" ++ ", ".intercalate (fs.map fokM) ++ ", trivial⟩") ++ "\n\n" ++
    s!"def prgKers : List Ker := [{", ".intercalate ((FullRun.kersOf (p.ops (BitVec.ofNat 32 l))).map fun k => "." ++ kerName k)}]\n" ++
    "/-- The program as a text of `Machine/Full.lean`. -/\n" ++
    s!"def prgText : Vspa.Machine.Full.Seg := FullRun.textOf (pbOf (prg.blks (prgCert, prgOrders) {l}#32)) {(p.ops (BitVec.ofNat 32 l)).length} prgKers {repr ("_" ++ p.entry.name)}\n" ++
    s!"theorem prg_len : (prg.ops {l}#32).length = {(p.ops (BitVec.ofNat 32 l)).length} := by kernel_rfl\n" else "") ++
  -- `Prg.full_returns`: runs without a panic
  (if !noFull && p.chk.isEmpty then
    s!"theorem prg_text : FullRun.textOk (pbOf (prg.blks (prgCert, prgOrders) {l}#32)) {(p.ops (BitVec.ofNat 32 l)).length} prgKers prgText = true := by kernel_true\n\n" ++
    if p.direct then "" else
    "set_option linter.defProp false in\n/-- The run of the text and its kernels' texts on `Full.step`. -/\n" ++
    "def prg_full := fun (I : Image) (Gd : Nat → Bool)" ++ topD ++ " =>\n" ++
    s!"  Prg.full_returns prg_ok prg_cert rfl (by decide) (by decide) prg_foreignsM Gd {hD} prg_len prg_text I (name := {repr ("_" ++ p.entry.name)}) rfl\n\n" ++
    "/-- info: 'Vspa.Pack.ProgPacked.Gen.prg_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n" ++
    "#guard_msgs in #print axioms prg_full\n\n" ++
    (if p.bare then "set_option linter.defProp false in\n/-- `prg_full` with nothing asked of the stack. -/\n" ++
      "def prg_fullLeaf := fun (I : Image) (Gd : Nat → Bool)" ++ topD ++ " =>\n" ++
      s!"  Prg.full_leaf prg_bare prg_ok prg_cert Gd {hD} prg_len prg_text I (name := {repr ("_" ++ p.entry.name)}) rfl\n\n" ++
      "/-- info: 'Vspa.Pack.ProgPacked.Gen.prg_fullLeaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n" ++
      "#guard_msgs in #print axioms prg_fullLeaf\n\n" else "") else ""))) ++
  "/-- The MIR as Rattle hands it over. -/\ndef prgSrc : Program := [\n" ++
  ",\n".intercalate (src.map fun f => "  { " ++ showFn f ++ " }") ++ "]\n\n" ++
  s!"theorem prg_passes : prg.fns = {q.1} := by kernel_rfl\n" ++
  s!"theorem prg_carries (Gd : Nat → Bool){hTop} : Carries Gd prgSrc prg.fns :=\n  prg_passes ▸ {q.2}\n\n" ++
  (if p.direct then
    "theorem prg_homed : prg.homed = true := by kernel_true\ntheorem prg_callOk : prg.callOk = true := by kernel_true\n\nset_option linter.defProp false in\n" ++
    s!"/-- The packed code, the C routines as effects. **It asks for {p.entry.directSize} half-words between C's `sp` and the limit** (`Room`): nothing checks them at run time. -/\n" ++
    "def prg_direct := fun (Gd : Nat → Bool)" ++ topD ++ s!" =>\n  Prg.packed_direct prg_directOn prg_ok prg_homed prg_cert prg_callOk prg_foreigns {ksOk} Gd {hGt}" ++
    " (prg_carries Gd" ++ topOf ++ ")\n\n" ++
    "/-- info: 'Vspa.Pack.ProgPacked.Gen.prg_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n" ++
    "#guard_msgs in #print axioms prg_direct\n\n" ++
    withOwn (if noFull then "" else "set_option linter.defProp false in\n/-- The run of the text and its kernels' texts on `Full.step`, with the same premise on the stack. -/\n" ++
      "def prg_fullDirect := fun (I : Image) (Gd : Nat → Bool)" ++ topD ++
      s!" =>\n  Prg.full_direct prg_directOn prg_ok prg_homed prg_cert prg_callOk prg_foreignsM Gd {hD}" ++ " (prg_carries Gd" ++ topOf ++
      s!")\n    prg_len prg_text I (name := {repr ("_" ++ p.entry.name)}) rfl\n\n" ++
      "/-- info: 'Vspa.Pack.ProgPacked.Gen.prg_fullDirect' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n" ++
      "#guard_msgs in #print axioms prg_fullDirect\n\n") else "") ++
  (if p.homed && !p.direct then
    s!"theorem prg_homed : prg.homed = true := by kernel_true\n\nset_option linter.defProp false in\n" ++
    "/-- For every `rattle_panic` with the effect `K`, the variables `V` and `d` half-words of stack. -/\n" ++
    "def prg_total := fun {K : Backend.St → Backend.St} {V : Nat → Prop} {d : Nat} (hC : PanicC K V d)\n" ++
    "    (hpc : ∀ (s : Backend.St) (pc : Nat), K { s with pc := pc } = { K s with pc := pc }) (Gd : Nat → Bool)" ++ topD ++ " =>\n" ++
    "  Prg.packed_total prg_ok prg_homed prg_cert (by decide) (by decide) (foreigns_panic prg_foreigns " ++ noPanic ++ " K)\n" ++
    "    (ksOk_panic " ++ ksOk ++ " hC hpc) Gd " ++ hGt ++ " rfl hC\n\n" ++
    "/-- info: 'Vspa.Pack.ProgPacked.Gen.prg_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n" ++
    "#guard_msgs in #print axioms prg_total\n\n" ++
    "theorem prg_callOk : prg.callOk = true := by kernel_true\n\nset_option linter.defProp false in\n" ++
    "/-- `prg_total` with the premise on `prgSrc`. -/\n" ++
    "def prg_source := fun {K : Backend.St → Backend.St} {V : Nat → Prop} {d : Nat} (hC : PanicC K V d)\n" ++
    "    (hpc : ∀ (s : Backend.St) (pc : Nat), K { s with pc := pc } = { K s with pc := pc }) (Gd : Nat → Bool)" ++ topD ++ " =>\n" ++
    "  Prg.packed_source prg_ok prg_homed prg_cert prg_callOk (by decide) (by decide) (foreigns_panic prg_foreigns " ++ noPanic ++ " K)\n" ++
    "    (ksOk_panic " ++ ksOk ++ " hC hpc) Gd " ++ hGt ++ " (prg_carries Gd" ++ topOf ++ ") rfl hC\n\n" ++
    "/-- info: 'Vspa.Pack.ProgPacked.Gen.prg_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n" ++
    "#guard_msgs in #print axioms prg_source\n\n" else "") ++
  withOwn (if p.homed && !entryCalls && !noFull && !p.direct then
    -- both on the whole-program machine, `rattle_panic` a segment of the program
    s!"theorem prg_textP : FullRun.textOkP (pbOf (prg.blks (prgCert, prgOrders) {l}#32)) {(p.ops (BitVec.ofNat 32 l)).length} prgKers prgText = true := by kernel_true\n\n" ++
    "set_option linter.defProp false in\n/-- Every run of the text, its kernels' texts and `rattle_panic` on `Full.step`, `g_panicked` at the half-word `x`. -/\n" ++
    "def prg_fullTotal := fun (I : Image) (Gd : Nat → Bool)" ++ topD ++ " {x : Nat} (hx : x % 2 = 0) =>\n" ++
    s!"  Prg.full_total prg_ok prg_homed prg_cert (by decide) (by decide) prg_foreignsM Gd {hD} prg_len prg_textP I hx (name := {repr ("_" ++ p.entry.name)}) rfl\n\n" ++
    "/-- info: 'Vspa.Pack.ProgPacked.Gen.prg_fullTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n" ++
    "#guard_msgs in #print axioms prg_fullTotal\n\nset_option linter.defProp false in\n" ++
    "/-- `prg_fullTotal` with the premise on `prgSrc`. -/\n" ++
    "def prg_fullSource := fun (I : Image) (Gd : Nat → Bool)" ++ topD ++ " {x : Nat} (hx : x % 2 = 0) =>\n" ++
    "  Prg.full_source prg_ok prg_homed prg_cert prg_callOk (by decide) (by decide) prg_foreignsM Gd " ++ hD ++ " (prg_carries Gd" ++ topOf ++
    s!")\n    prg_len prg_textP I hx (name := {repr ("_" ++ p.entry.name)}) rfl\n\n" ++
    "/-- info: 'Vspa.Pack.ProgPacked.Gen.prg_fullSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n" ++
    "#guard_msgs in #print axioms prg_fullSource\n\n" else "") ++
  (if entryCalls then
    "set_option linter.defProp false in\n" ++
    "/-- From the wake-up to the `done`, with the premise on `prgSrc`; `base` is the start of the stack. -/\n" ++
    "def prg_wake := fun {base : Word} (hb : spMax ≤ base.toNat) (hbl : base.toNat ≤ (" ++ toString l ++ "#32).toNat) (hbe : base.toNat % 2 = 0)\n" ++
    "    {K : Backend.St → Backend.St} {V : Nat → Prop} {d : Nat} (hC : PanicC K V d)\n" ++
    "    (hpc : ∀ (s : Backend.St) (pc : Nat), K { s with pc := pc } = { K s with pc := pc }) (Gd : Nat → Bool)" ++ topD ++ " =>\n" ++
    "  Prg.wake_source prg_ok prg_homed prg_cert prg_callOk (show prg.kinds = [] from rfl) (by decide) (by decide) hb hbl hbe (foreigns_panic prg_foreigns " ++ noPanic ++ " K)\n" ++
    "    (ksOk_panic " ++ ksOk ++ " hC hpc) Gd " ++ hGt ++ " (prg_carries Gd" ++ topOf ++ ") rfl hC\n\n" ++
    "/-- info: 'Vspa.Pack.ProgPacked.Gen.prg_wake' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n" ++
    "#guard_msgs in #print axioms prg_wake\n\n" ++
    s!"def prgPlace : EntryCalls.Place := ⟨{pl.message}, {pl.size}, {pl.reply}⟩\n\nset_option linter.defProp false in\n" ++
    "/-- `prg_wake` with the `rattle_panic` of this entry (`panicReply`). -/\n" ++
    "def prg_message := fun {base : Word} (hb : spMax ≤ base.toNat) (hbl : base.toNat ≤ (" ++ toString l ++ "#32).toNat) (hbe : base.toNat % 2 = 0)\n" ++
    "    (Gd : Nat → Bool)" ++ topD ++ " =>\n" ++
    "  prg_wake hb hbl hbe (panicReply_ok prgPlace) (panicReply_pc prgPlace) Gd" ++ " hG" ++ " (by decide)\n\n" ++
    "/-- info: 'Vspa.Pack.ProgPacked.Gen.prg_message' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n" ++
    "#guard_msgs in #print axioms prg_message\n\n" ++
    withOwn (if noFull then "" else
    -- the same bundle by bundle, every routine of the image running
    "theorem prg_foreignsM (e : Ker × Backend.St → Backend.St) (" ++ (if fs.all (·.sym == completeSym) then "_he" else "he") ++ " : ∀ c, CallPreM c → CallOk c.1 c.2 (e c)) :\n" ++
    "    ForeignsOk (FullRun.auxKs (FullRun.messageAux prgPlace) (ksOf e)) prg.fns :=\n  foreigns_of (l := [" ++ ", ".intercalate (fs.map gName) ++
    "]) (by kernel_rfl)\n    " ++ (if fs.isEmpty then "trivial" else "⟨" ++ ", ".intercalate (fs.map fun f =>
      if f.sym == completeSym then "FullRun.complete_aux prgPlace e" else s!"FullRun.fok_aux (FullRun.messageAux_ok prgPlace) ({fokM f})") ++ ", trivial⟩") ++ "\n\n" ++
    s!"def prgKers : List Ker := [{", ".intercalate ((FullRun.kersOf (p.ops (BitVec.ofNat 32 l))).map fun k => "." ++ kerName k)}]\n" ++
    "/-- The program as a text of `Machine/Full.lean`. -/\n" ++
    s!"def prgText : Vspa.Machine.Full.Seg := FullRun.textOf (pbOf (prg.blks (prgCert, prgOrders) {l}#32)) {(p.ops (BitVec.ofNat 32 l)).length} prgKers {repr ("_" ++ p.entry.name)}\n" ++
    s!"theorem prg_len : (prg.ops {l}#32).length = {(p.ops (BitVec.ofNat 32 l)).length} := by kernel_rfl\n" ++
    s!"theorem prg_textL : FullRun.textOkL (pbOf (prg.blks (prgCert, prgOrders) {l}#32)) {(p.ops (BitVec.ofNat 32 l)).length} prgKers [panicSym, completeSym] prgText = true := by kernel_true\n\n" ++
    "set_option linter.defProp false in\n" ++
    "/-- From the wake-up to the `done` on `Full.step`: the stub, the program, its kernels, `rattle_complete` and `rattle_panic` run (`messageProg`). -/\n" ++
    "def prg_fullWake := fun {base : Word} (hb : spMax ≤ base.toNat) (hbl : base.toNat ≤ (" ++ toString l ++ "#32).toNat) (hbe : base.toNat % 2 = 0)\n" ++
    "    (I : Image) (Gd : Nat → Bool)" ++ topD ++ " =>\n" ++
    "  Prg.wake_full prg_ok prg_homed prg_cert prg_callOk (show prg.kinds = [] from rfl) (by decide) (by decide) hb hbl hbe (q := prgPlace) (by decide) prg_foreignsM Gd " ++ hD ++
    " (prg_carries Gd" ++ topOf ++ s!")\n    prg_len prg_textL I (name := {repr ("_" ++ p.entry.name)}) rfl\n\n" ++
    "/-- info: 'Vspa.Pack.ProgPacked.Gen.prg_fullWake' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n" ++
    "#guard_msgs in #print axioms prg_fullWake\n\n" ++
    -- who writes the reply: the program with a `complete` that stores nothing
    "/-- `prg` with a `complete` that stores nothing. It has the same ops. -/\ndef prgQ : Prg := { prg with fns := quietP prgPlace.ptr prg.fns }\n" ++
    s!"theorem prgQ_ok : prgQ.ok {l}#32 = true := by kernel_true\ntheorem prgQ_homed : prgQ.homed = true := by kernel_true\n" ++
    s!"theorem prgQ_callOk : prgQ.callOk = true := by kernel_true\ntheorem prgQ_ops : prgQ.opsF {l}#32 = prg.opsF {l}#32 := by kernel_rfl\n" ++
    s!"theorem prgQ_passes : prgQ.fns = {q.1.replace "prgSrc" "(quietP prgPlace.ptr prgSrc)"} := by kernel_rfl\n" ++
    s!"theorem prgQ_carries (Gd : Nat → Bool){hTop} : Carries Gd (quietP prgPlace.ptr prgSrc) prgQ.fns :=\n  prgQ_passes ▸ {q.2.replace "prgSrc" "(quietP prgPlace.ptr prgSrc)"}\n\n" ++
    "theorem prgQ_foreignsM (e : Ker × Backend.St → Backend.St) (" ++ (if fs.all (·.sym == completeSym) then "_he" else "he") ++ " : ∀ c, CallPreM c → CallOk c.1 c.2 (e c)) :\n" ++
    "    ForeignsOkH prgPlace.hid (FullRun.auxKs (FullRun.messageAux prgPlace) (ksOf e)) prgQ.fns :=\n  foreigns_ofH (l := [" ++ ", ".intercalate (fs.map fun f =>
      if f.sym == completeSym then "Mir.completeQuiet prgPlace.ptr" else gName f) ++
    "]) (by kernel_rfl)\n    " ++ (if fs.isEmpty then "trivial" else "⟨" ++ ", ".intercalate (fs.map fun f =>
      if f.sym == completeSym then "FullRun.complete_quiet (q := prgPlace) (by decide) e" else s!"(FullRun.fok_aux (FullRun.messageAux_ok prgPlace) ({fokM f})).toH _") ++ ", trivial⟩") ++ "\n\n" ++
    "set_option linter.defProp false in\n" ++
    "/-- Nobody but `rattle_complete` and `rattle_panic` writes outside the stack and `Gq`, so not the reply. -/\n" ++
    "def prg_replyOnly := fun {base : Word} (hb : spMax ≤ base.toNat) (hbl : base.toNat ≤ (" ++ toString l ++ "#32).toNat) (hbe : base.toNat % 2 = 0)\n" ++
    "    (I : Image) (Gd : Nat → Bool)" ++ topD ++ " =>\n" ++
    "  Prg.reply_only prg_cert prgQ_ops prgQ_ok prgQ_homed prgQ_callOk (show prgQ.kinds = [] from rfl) (by decide) (by decide) hb hbl hbe (l := prgPlace) (by decide) prgQ_foreignsM Gd " ++ hD ++
    " (prgQ_carries Gd" ++ topOf ++ ")\n    prg_len prg_textL I\n\n" ++
    "/-- info: 'Vspa.Pack.ProgPacked.Gen.prg_replyOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n" ++
    "#guard_msgs in #print axioms prg_replyOnly\n\n" ++
    -- the end statement, from what the source's proof gives (`Answers`)
    (if p.chk.isEmpty then
    "theorem prg_put : putC prgSrc Mir.complete = prgSrc := by kernel_rfl\ntheorem prg_putQ : putC prgSrc (Mir.completeQuiet prgPlace.ptr) = quietP prgPlace.ptr prgSrc := by kernel_rfl\n\n" ++
    "set_option linter.defProp false in\n" ++
    "/-- What the M4 finds after a message for which the source's proof holds (`Answers`). -/\n" ++
    "def prg_closed := fun {base : Word} (hb : spMax ≤ base.toNat) (hbl : base.toNat ≤ (" ++ toString l ++ "#32).toNat) (hbe : base.toNat % 2 = 0) (I : Image) =>\n" ++
    "  Prg.message_closed (Q := putC prgSrc) prg_put prg_ok prg_homed prg_cert prg_callOk (show prg.kinds = [] from rfl) (by decide) (by decide) hb hbl hbe (q := prgPlace) (by decide) prg_foreignsM (.place (by decide) (by decide) prg_stackIn)\n" ++
    "    (prg_carries _" ++ (if filled then " (by decide)" else "") ++ s!") prg_len prg_textL I (name := {repr ("_" ++ p.entry.name)}) rfl rfl\n\n" ++
    "/-- info: 'Vspa.Pack.ProgPacked.Gen.prg_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n" ++
    "#guard_msgs in #print axioms prg_closed\n\n" ++
    (if place.any (answeredOk · src p) then
    s!"/-- The stack that the source's functions need above the `top` they are called with, in bytes, before any pass. -/\ndef prgNeed : Nat := {srcNeed src p.entry.name}\n\n" ++
    "set_option linter.defProp false in\n" ++
    "/-- From the M4's message to the answer in memory, with what the source's proof says of `prgSrc` (`SourceGives`) as the one premise about the source. -/\n" ++
    "def prg_answered := fun {base : Word} (hb : spMax ≤ base.toNat) (hbl : base.toNat ≤ (" ++ toString l ++ "#32).toNat) (hbe : base.toNat % 2 = 0) (I : Image) =>\n" ++
    "  Prg.message_answered (Q := putC prgSrc) prg_put prg_ok prg_homed prg_cert prg_callOk (show prg.kinds = [] from rfl) (by decide) (by decide) hb hbl hbe (q := prgPlace) (by decide) prg_foreignsM (.place (by decide) (by decide) prg_stackIn)\n" ++
    "    (prg_carries _" ++ (if filled then " (by decide)" else "") ++ s!") prg_len prg_textL I (name := {repr ("_" ++ p.entry.name)}) rfl rfl (need := prgNeed) (by decide) (by decide) (by decide)\n\n" ++
    "/-- info: 'Vspa.Pack.ProgPacked.Gen.prg_answered' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n" ++
    "#guard_msgs in #print axioms prg_answered\n\n" else "") else "")) else "") ++
  (if own then premiseFile settled (ownL.map (·.g.sym)) p l filled entryCalls noFull p.chk.isEmpty
    (p.chk.isEmpty && place.any (answeredOk · src p)) else "") ++
  "end Vspa.Pack.ProgPacked.Gen\n"

/-- The simple statements the proof does not cover. -/
partial def uncovered (p : Prg) (f : Fn) (ss : List Stmt) : List String := ss.flatMap fun
  | .cond _ a b => uncovered p f a ++ uncovered p f b
  | .block b | .loop b => uncovered p f b
  | .exit _ => []
  | s => if Stmt.okC p.ar f.locals 0 s then [] else [(MirShow.stmt "" s).trimAscii.toString]

/-- What of `Prg.fnOk` fails, for the message. -/
def whyNot (p : Prg) (f : Fn) : List String :=
  (match p.alOf f.name with
    | some al => if f.homesOk p.ar p.arr al then [] else ["the allocation, or a statement outside the fragment with homes"]
    | none =>
      (if Stmt.okCL p.ar f.locals 0 f.body then [] else [s!"statements outside the proved fragment: {"; ".intercalate (uncovered p f f.body)}"]) ++
      (if f.params ≤ f.locals then [] else ["more parameters than locals"]) ++
      (if defAssigned f then [] else ["a local that may be read before it is written"])) ++
  (if (p.ar f.name) == some f.params then [] else ["two functions of this name"]) ++
  (if needCheck p.chkF p.needAt f then [] else ["the stack need"])

/-- The texts beside the program that gets a message: the stub, `rattle_complete`, `rattle_panic`. -/
def stubText (entry : String) (pl : EntryCalls.Place) : List String :=
  wakeText entry 0#32 ++ [""] ++ completeText ++ [""] ++ panicText pl

/-- With the project's kernels as the instance, if they are proved on the machine. -/
def run [Own] (args : List String) (ownAt : Option (String × String)) (ownL : List OwnKernel) : IO UInt32 := do
  let place ← match args.findSome? fun a => if a.startsWith "--place=" then some (a.drop 8).toString else none with
    | none => pure none
    | some s => match (s.splitOn ",").map number with
      | [some m, some n, some r] => pure (some (EntryCalls.Place.mk m n r))
      | _ => IO.eprintln "--place=MESSAGE,SIZE,REPLY, in bytes"; return 2
  let window ← match args.findSome? fun a => if a.startsWith "--window=" then some (number (a.drop 9).toString) else none with
    | none => pure 0x4000
    | some (some w) => pure w
    | some none => IO.eprintln "--window=END, in bytes"; return 2
  if let some pl := place then
    if window < pl.message + pl.size || window < pl.reply + 12 then
      IO.eprintln s!"the message or the reply reaches beyond byte {window}, where the M4 does not see it (--window)"; return 2
    if max (pl.message + pl.size) (pl.reply + 12) > 2 * Vspa.Target.dataHalves then
      IO.eprintln s!"the message or the reply reaches beyond the data memory of {2 * Vspa.Target.dataHalves} bytes"; return 2
  let args₀ := args
  let homes := !args.contains "--no-homes"
  let noCheck := args.contains "--no-stack-check"
  let elf := args.findSome? fun a => if a.startsWith "--elf=" then some (a.drop 6).toString else none
  let flips := args.contains "--elf-flips"
  let bufs := args.findSome? fun a => if a.startsWith "--buffers=" then some (a.drop 10).toString else none
  let listed := (args.findSome? fun a => if a.startsWith "--kernel-premises=" then some ((a.drop 18).toString.splitOn ",") else none).getD []
  let sx := args.findSome? fun a => if a.startsWith "--sx=" then some (a.drop 5).toString else none
  let sched := !args.contains "--no-sched"
  let claim := args.findSome? fun a => if a.startsWith "--contracts-proved=" then some (a.drop 19).toString else none
  let args := args.filter fun a => a != "--no-homes" && a != "--sched" && a != "--no-sched" && !a.startsWith "--sx=" && !a.startsWith "--contracts-proved=" && !a.startsWith "--place=" && !a.startsWith "--tables=" && a != "--unproved" && !a.startsWith "--window=" && !a.startsWith "--buffers=" && !a.startsWith "--elf=" && a != "--elf-flips" && !a.startsWith "--kernels=" && !a.startsWith "--kernel-premises=" && a != "--no-stack-check"
  let (dir, entry, kinds, l, out, text) ← match args with
    | [d, e, k, l, o] => pure (d, e, k, l, o, none)
    | [d, e, k, l, o, f, nm] => pure (d, e, k, l, o, some (f, nm))
    | _ => IO.eprintln "arguments: MIR_DIR ENTRY KINDS LIMIT OUT.lean [PACKED.sx NAME]"; return 2
  if ← System.FilePath.pathExists out then IO.FS.removeFile out
  let some l := number l | IO.eprintln "LIMIT is not a number"; return 2
  let ks := if kinds == "-" then [] else kinds.toList
  if !ks.all (fun c => c == 'i' || c == 'p') then IO.eprintln "KINDS: only i and p"; return 2
  let kinds : List CArg := ks.map fun c => if c == 'p' then .ptr else .int
  let small := (← IO.getEnv "RATTLE_SIZE") == some "1"
  let fill := (← IO.getEnv "RATTLE_FILL") != some "0" && !small
  let simp := (← IO.getEnv "RATTLE_SIMP") != some "0"
  let marked ← System.FilePath.pathExists s!"{dir}/specialized"
  let note ← match ← LoadMir.specializedAt dir claim with
    | .error e => IO.eprintln e; return 2
    | .ok n => pure n
  -- these pay only where locals have homes
  let on := fun (v : Option String) => v == some "1" || homes && v != some "0"
  let stride := on (← IO.getEnv "RATTLE_STRIDE")
  let con := on (← IO.getEnv "RATTLE_CONST")
  let ifs := simp && on (← IO.getEnv "RATTLE_IFS")
  let unroll := on (← IO.getEnv "RATTLE_UNROLL")
  let room ← match args₀.findSome? fun a => if a.startsWith "--tables=" then some (((a.drop 9).toString.splitOn ",").map number) else none with
    | none => pure {}
    | some [some b, some n] => pure (Tables.Room.mk b n)
    | some _ => IO.eprintln "--tables=BASE,SIZE, in bytes"; return 2
  let (src, tables) ← match ← LoadMir.loadWith room dir (specialized := marked) (place := place.map (entry, ·)) (own := ownL.map (·.g)) (entry := entry) with
    | .error es => IO.eprintln ("\n".intercalate es); return 1
    | .ok (prog, _, ts) => pure (live prog entry, ts)
  if !tables.isEmpty then
    if room.base + Tables.used room tables > 2 * Vspa.Target.dataHalves then
      IO.eprintln s!"the tables end at byte {room.base + Tables.used room tables}, beyond the data memory of {2 * Vspa.Target.dataHalves}"; return 1
    if !args₀.contains "--unproved" then
      IO.eprintln s!"REFUSED: tables: not covered by the proof. {entry} reads {tables.length} static(s), and no theorem says yet that the memory holds them. UNPROVED=1 goes on without a theorem"; return 1
    IO.println s!"tables: not covered by the proof. {tables.length} static(s) in {Tables.used room tables} bytes from {Tables.hex room.base}; the theorem file is refused by Lean"
  -- what is compiled, before any pass: translated.py asks AnTT's `translate` for each of them
  IO.FS.writeFile (out ++ ".functions") ("".intercalate (src.map (·.name ++ "\n")))
  -- the project's own kernels as their callers see them, for the same check: symbol, arguments (`-`: none), has a result
  IO.FS.writeFile (out ++ ".kernels") ("".intercalate (ownL.map fun k =>
    let kinds := String.join (k.g.kinds.map fun | .ptr => "p" | .int => "i")
    s!"{k.g.sym} {if kinds.isEmpty then "-" else kinds} {if k.g.result then 1 else 0}\n"))
  let prog := if fill then src.fill else src
  -- `makePrg` runs the other two passes (`Program.lay`, `Program.init`, `Program.orderBy`)
  let prog := if simp then prog.simp else prog
  let near := stride && on (← IO.getEnv "RATTLE_ADR")
  let least := speed ifs unroll stride con near prog .small
  let how ← roundsHow
  let rounds := roundsFor (if small then some "0" else how)
  let prog := if small then least else speed ifs unroll stride con near prog (rounds := rounds)
  if !prog.any (·.name == entry) then IO.eprintln s!"no function {entry}"; return 1
  let lim : Word := BitVec.ofNat 32 l
  -- counted loops in hardware
  let hw := homes && on (← IO.getEnv "RATTLE_HWLOOP")
  let p := makePrg prog entry kinds lim homes (hw := hw) (bare := (← IO.getEnv "RATTLE_BARE") != some "0") (park := (← IO.getEnv "RATTLE_PARK") != some "0") (direct := noCheck)
  -- a function without a counted loop has the same code without `hw`: then it is not written, and prog_neg.py finds the ones with
  let p := { p with als := p.als.map fun (n, al) =>
    (n, { al with hw := al.hw && p.fns.any fun f => f.name == n && (p.code lim 0 f).any fun | .setLoop _ => true | _ => false }) }
  let prog := p.fns
  for (n, al) in p.als do
    let f := (prog.find? (·.name == n)).getD p.entry
    let left := (f.scalars ++ List.range f.params).filter fun l => al.home l == .frame
    IO.println s!"{n}: {f.locals} locals, in the frame {left}, saved registers {al.saves.length}"
  let ops := p.opsF lim
  let own := ownL.filter fun k => (foreigns prog).any (·.sym == k.g.sym)
  let mut bad := false
  for f in prog do
    for w in whyNot p f do IO.eprintln s!"{f.name}: not covered by the proof: {w}"; bad := true
  for f in foreigns prog do
    if !([sumLo2.sym, copy.sym, copybits.sym, bitrev.sym, vecAdd.sym, vecMul.sym] ++ (if place.isSome then [completeSym] else []) ++ ownL.map (·.g.sym)).contains f.sym then
      IO.eprintln s!"the C routine {f.sym} has no proved effect (knownKernels)"; bad := true
  if p.entry.params != kinds.length then IO.eprintln s!"{entry} has {p.entry.params} parameters, KINDS has {kinds.length}"; bad := true
  if p.frames > l then IO.eprintln s!"a frame of {p.frames} half-words does not fit below {l}"; bad := true
  if l + Prg.stackReserve > Vspa.Target.dataHalves then
    IO.eprintln s!"the stack ends at half-word {l} and {Prg.stackReserve} more for rattle_panic: beyond the data memory of {Vspa.Target.dataHalves}"; bad := true
  if place.isSome && !(p.homed && kinds.isEmpty) then IO.eprintln s!"{entry}: an entry with a message needs homes and no arguments"; bad := true
  if bad then return 1
  if !homes && !((compile .soft prog entry kinds lim).ops == p.ops lim) then IO.eprintln "Prg.ops is not the driver's output"; return 1
  if noCheck && !p.direct && !p.bare then
    IO.eprintln s!"--no-stack-check: {entry} needs the stub: it calls another Rattle function, may panic, has a stack array or more than six arguments"; return 1
  if noCheck && place.isSome then IO.eprintln "--no-stack-check is for a routine that C calls"; return 1
  if !(if p.direct then p.okP lim else p.ok lim) then IO.eprintln "Prg.ok refuses the program"; return 1
  let get {α} (x : Except String α) : IO α := match x with
    | .error e => throw (IO.userError e) | .ok a => pure a
  let orders ← if sched then get (PackOps.choose entry ops) else pure []
  -- what the text is made from; the theorem is about `Prg.opsF`
  let opsS := if orders.isEmpty then ops else Schedule.apply ops orders
  let certify (ptxt nm : String) : IO (String × Array (List Op) × Packing) := do
    let pos ← get (PackedRun.packedPositions ptxt nm opsS)
    let bs ← get (PackedRun.packedBundles ptxt nm opsS)
    pure (ptxt, bs, (certOf opsS.toArray pos.toArray bs.size, orders))
  -- The packer leaves the line of each op that it moves empty. For eight or more empty lines in a row NXP's preprocessor writes a line mark, and at a line mark the
  -- assembler does not put two ops into one word. The comparison with an image reads the text without that preprocessor. So the text has no empty line.
  let noEmpty (t : String) : String := "\n".intercalate ((t.splitOn "\n").filter fun l => !l.trimAscii.isEmpty) ++ "\n"
  let (ptxt, bs, cert) ← match text with
    | some (f, nm) => certify (← IO.FS.readFile f) nm
    | none => if sched then certify (noEmpty (← get (PackOps.packAs entry ops orders)).text) entry else
      let txt := "\n".intercalate (["    .section .text", ""] ++ programText entry ops) ++ "\n"
      let pack (land : Bool) := do certify (noEmpty (← get (PackOps.packText entry ops txt "x.sx" (land := land)))) entry
      let r ← pack false
      -- the packer may leave a load in flight at a label where nobody reads it soon; the checker wants it landed
      if p.packOk r.2.2 lim then pure r else pack true
  if !p.packOk cert lim then IO.eprintln "the checker refuses the packing of this text"; return 1
  -- the packed program of the theorem is the text, bundle by bundle
  let (diff, _, n) ← get (differs (p.blks cert lim) bs.toList)
  for d in diff do IO.eprintln d
  if !diff.isEmpty then return 1
  -- and the text, as the whole-program machine decodes it, is that program
  let syms := if place.isSome then [panicSym, completeSym] else [panicSym]
  match FullRun.checkText ptxt ((text.map (·.2)).getD entry) ops (pbOf (p.blks cert lim)) (FullRun.kersOf ops) syms with
  | .error e => IO.eprintln e; return 1
  | .ok n => IO.println s!"{n} bundles, decoded for Machine/Full.lean: the program of the theorem"
  -- the project's kernels: the source that will be linked is the text of the proof
  for k in FullRun.kersOf ops do
    if let .own i := k then
      if let .error e := LinkedImage.kerRoutine k (Own.list[i]).source then IO.eprintln e; return 1
  -- what is beside it is the segments of `Prg.wake_full` (any start of the stack does; with `--elf=` it is the image's)
  if let some pl := place then
    if let .error e := LinkedImage.messageOk ("\n".intercalate (stubText entry pl)) entry pl spMax then IO.eprintln e; return 1
    if !pl.ok then IO.eprintln "--place: the message not at a line, or the reply within it"; return 1
  -- the arguments whose value is known: the buffers that C passes
  let mut given : List (Nat × Word) := []
  -- and the linked image has it, word by word
  if let some f := elf then
    let stub := place.map fun pl => ("\n".intercalate (stubText entry pl), pl)
    let kers ← (FullRun.kersOf ops).mapM fun k => do pure (k, ← LinkedImage.kerText k)
    let image ← IO.FS.readBinFile f
    let check := fun im => LinkedImage.check im ptxt ((text.map (·.2)).getD entry) ops l kers stub own
    match check image with
    | .error e => IO.eprintln s!"{f} is not the image of this program: {e}"; return 1
    | .ok (notes, rs) =>
      for n in notes do IO.println n
      match LinkedImage.stackRoom image p l place.isSome with
      | .error e => IO.eprintln s!"{f}: {e}"; return 1
      | .ok n => IO.println n
      if !tables.isEmpty then
        match LinkedImage.tables image room tables l place with
        | .error e => IO.eprintln s!"{f}: {e}"; return 1
        | .ok n => IO.println n
      if let some b := bufs then
        let r := do
          let bs ← LinkedImage.buffersOf b number
          let n := (kinds.filter fun k => match k with | CArg.ptr => true | _ => false).length
          if bs.length != n then throw s!"{bs.length} buffers for {n} pointers"
          LinkedImage.buffers image l bs
        match r with
        | .error e => IO.eprintln s!"{f}: buffers: {e}"; return 1
        | .ok (ns, addrs) =>
          for n in ns do IO.println n
          let ptrs := kinds.zipIdx.filterMap fun (k, i) => match k with | CArg.ptr => some i | _ => none
          given := (ptrs.zip addrs).filterMap fun (i, a) => a.map fun a => (i, BitVec.ofNat 32 a)
      if flips then
        -- one bit in the first, the last and three other words of each routine
        let mut kept := 0
        let mut made := 0
        for (n, a, size) in rs do
          for (i, k) in [0, size / 8 - 1, size / 24, size / 16, size / 12].zipIdx do
            made := made + 1
            let bit := (7 * made + 13 * k) % 64
            if (check (← get (LinkedImage.flip image (a + 8 * i + bit / 8) (bit % 8)))) matches .ok _ then
              IO.println s!"accepted with bit {bit} of word {i} of {n} flipped"; kept := kept + 1
        IO.println s!"{made} images with one bit flipped, {kept} accepted"
        if kept != 0 then return 1
  -- the conditions on the calls of own kernels: proved by the walk, or premises that the caller has listed
  let conds := if own.isEmpty then [] else OwnKernel.allConds ownL
  let mut settled : List (String × CallCond × Settled) := []
  let mut open_ : List String := []
  for (s, c) in conds do
    let name := s!"{s}:{c.name}"
    if c.name.isEmpty || !c.name.all fun x => x.isAlphanum || x == '_' then IO.eprintln s!"{name}: a condition's name has only letters, digits and _"; return 1
    if (conds.filter fun (t, d) => t == s && d.name == c.name).length != 1 then IO.eprintln s!"{name}: two conditions of one name"; return 1
    let by_ := [[], given].findSome? fun k => (walked src entry kinds.length s c.form k).map fun n => Settled.walk n k
    if let some h := by_ then
      settled := settled ++ [(s, c, h)]
      if own.any (·.g.sym == s) then IO.println s!"{name}: proved at every call{match h with | .walk _ (_ :: _) => ", with the buffers that C passes" | _ => ""} ({c.says})"
      if listed.contains name then IO.println s!"{name}: needs no place in KERNEL_PREMISES"
    else if refuted src entry kinds.length s c.form given then
      IO.eprintln s!"{name} does not hold at a call: {c.says}"; return 1
    else
      settled := settled ++ [(s, c, .premise)]
      if listed.contains name then IO.println s!"PREMISE {s}_{c.name}, not proved: {c.says}"
      else IO.eprintln s!"{name} is not proved: {c.says}"; open_ := open_ ++ [name]
  for n in listed do
    if !conds.any fun (s, c) => n == s!"{s}:{c.name}" then IO.eprintln s!"KERNEL_PREMISES: there is no condition {n}"; return 1
  if !open_.isEmpty then
    IO.eprintln s!"Conditions of own kernels are open. ELF= with BUFFERS= settles those on buffers that C passes; what is left can be a premise of the theorem: KERNEL_PREMISES={",".intercalate (listed ++ open_)}"
    return 1
  if let some f := sx then
    IO.FS.writeFile f (s!"// Generated by tests/translation/ProgFile.lean: the program of the theorem in {(out.splitOn "/").getLast!}.\n" ++
      s!"// Stack need: {if p.bare then 0 else if p.direct then p.entry.directSize else p.needE} half-words above the C caller's sp; free entries of the return stack: {p.returns lim}.\n" ++
      (note.map (s!"// {·}\n")).getD "" ++ ptxt)
    -- the data of the tables, empty without; tables_lcf.py makes the linker file from it
    IO.FS.writeFile (f ++ ".tables") (Tables.text room tables)
    if let some pl := place then
      IO.FS.writeFile (f ++ ".stub") ("// Generated by tests/translation/ProgFile.lean: the stub of `Prg.wake_source` (docs/STARTUP.md), `rattle_complete` and `rattle_panic`.\n" ++
        s!"// The message is at byte address {pl.message}, the reply at {pl.reply}. The linker has to keep both free.\n" ++
        "\n".intercalate (stubText entry pl) ++ "\n")
  IO.FS.writeFile out (progFile tables settled ownAt ownL place src fill simp ifs unroll small stride con near homes rounds p cert l s!"Entry {entry}, routine {(text.map (·.2)).getD entry}, stack limit {l} half-words.{(note.map ("\n" ++ ·)).getD ""}")
  if place.isSome then IO.println "from the wake-up to the done, `rattle_panic` included: prg_message (Prg.wake_source)"
  let full := own.isEmpty || !(Own.list).isEmpty
  if !full then IO.println s!"NO theorem on Machine/Full.lean: {", ".intercalate (own.map (·.g.sym))} is proved in another project ({(ownAt.map (·.1)).getD ""}); the theorems end at the packed code, with the call as one step"
  if !own.isEmpty then IO.println "the same theorems with the conditions of own kernels as premises: those with At at the end of their names"
  if full && place.isSome then IO.println "the same bundle by bundle on Machine/Full.lean, with the stub, the kernels and both routines running: prg_fullWake (Prg.wake_full)"
  if full && place.isSome && p.chk.isEmpty then IO.println "what the M4 finds, from the source's proof (Answers): prg_closed (Prg.message_closed)"
  if let some pl := place then
    if full && p.chk.isEmpty then
      if answeredOk pl src p then IO.println "from the M4's message to the answer, from what the source's proof says of the MIR (SourceGives): prg_answered (Prg.message_answered)"
      else IO.println s!"NO prg_answered: the source's functions need {srcNeed src p.entry.name} bytes of stack, the program is checked for {2 * p.needE}, and the message has {pl.size} bytes (an even number is needed)"
  if p.bare then IO.println "it returns with any stack: prg_leaf (Prg.packed_leaf), prg_fullLeaf (Prg.full_leaf, on Machine/Full.lean)"
  if p.direct then IO.println s!"it returns if {p.entry.directSize} half-words are free above C's sp, WHICH NOTHING CHECKS: prg_direct (Prg.packed_direct){if full then ", prg_fullDirect (Prg.full_direct, on Machine/Full.lean)" else ""}"
  let full := full && !p.direct
  if full && place.isNone && p.chk.isEmpty then IO.println "theorem on Machine/Full.lean, with the kernels' own runs: prg_full (Prg.full_returns)"
  if full && place.isNone && p.homed then IO.println "theorems on Machine/Full.lean for every run, a panic included: prg_fullTotal (Prg.full_total), prg_fullSource (Prg.full_source)"
  if full && place.isNone && !p.chk.isEmpty && !p.homed then IO.println (s!"no theorem on Machine/Full.lean ({", ".intercalate p.chk} checks its own frame): prg_runs (Prg.packed), the kernels as effects")
  if p.homed && !p.direct then IO.println "runs that panic, the kernels as effects: prg_total (Prg.packed_total), prg_source (Prg.packed_source)"
  if unroll && !small then
    let n := ((makePrg least entry kinds lim homes (hw := hw) (bare := (← IO.getEnv "RATTLE_BARE") != some "0") (park := (← IO.getEnv "RATTLE_PARK") != some "0")).opsF lim).length
    if n < ops.length then IO.println s!"{entry}: unrolling took it from {n} to {ops.length} ops; RATTLE_SIZE=1 leaves that out"
  IO.println s!"{entry}: {prog.length} functions, {ops.length} ops, {n} bundles, {(orders.filter (!·.isEmpty)).length} blocks in a new order, stack need {if p.bare then 0 else if p.direct then p.entry.directSize else p.needE} half-words{if p.bare then " (a leaf without stub, frame and stack check)" else if p.direct then " (no stub, NO STACK CHECK)" else ""}, {p.returns lim} free entry of the return stack"
  IO.println s!"{entry}: premise hG: all memory that the source may use lies in the data memory ({Vspa.Target.dataHalves} half-words); that the stack does is proved (prg_stackIn)"
  return 0

def main (args : List String) : IO UInt32 := do
  let ownAt ← match args.findSome? fun a => if a.startsWith "--kernels=" then some (a.drop 10).toString else none with
    | none => pure none
    | some s => match s.splitOn ":" with
      | [m, c] => pure (some (m, c))
      | _ => IO.eprintln "--kernels=MODULE:CONST"; return 2
  let refuse := do IO.eprintln "--kernels: two kernels of one name, or a name that is taken"; return 1
  let some (m, c) := ownAt | letI := Own.none; run args none []
  match ← ownKernels m.toName c.toName with
  | .inl L => letI := Own.none; if OwnKernel.okFor L knownNames then run args ownAt L else refuse
  | .inr L => match Own.of? L with
    | some O => letI := O; run args ownAt (L.map FullKernel.toOwn)
    | none => refuse
