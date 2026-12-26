/-
Address registers with `n` bits (docs/MACHINE.md, "Bits of an address").

`Machine/Step.lean` steps an address register over all 32 bits. The chip and the ISS keep fewer of the sum. Here is the machine `stepN n`, on which the step of an
`a` register by a load or a store leaves the low `n` bits, and the theorem that it runs as `step` does as long as every value that a step writes is below `2 ^ n`:
also the last one, behind the end of a buffer, and one below 0, which as a number of 32 bits is not below `2 ^ n`.

`n` is a parameter. The programs are stated with `Target.addrBits`. `stepN_32` says that nothing else differs: with 32 bits it is `step`.
-/
import VspaModel.Machine.Run

namespace Vspa.Machine

/-- The low `n` bits, in an `a` register. A `g` register keeps all 32. -/
def cutN (n : Nat) (r : Reg) (v : Word) : Word := if r.isA then BitVec.ofNat 32 (v.toNat % 2 ^ n) else v

/-- An access without a step: it leaves the register as it is, with all 32 bits (measured, docs/MACHINE.md). -/
def PostMod.rests : PostMod → Bool
  | .units n | .lines n => n == 0
  | .reg .. => false

/-- The address register that an op steps, and the sum. -/
def stepped (c : St) : Instr → Option (Reg × Word)
  | .stV r pm | .ldV r pm | .ldScalar _ r pm | .stW r pm _ => bif pm.rests then none else some (r, postMod c (c.reg r) pm)
  | _ => none

/-- Whether an op steps a register does not depend on the state. -/
theorem stepped_none {i : Instr} (h : (stepped {} i).isNone = true) (c : St) : stepped c i = none := by
  cases i
  case stV r pm => cases hp : pm.rests <;> simp only [stepped, hp, cond_true, cond_false] at h ⊢; cases h
  case ldV r pm => cases hp : pm.rests <;> simp only [stepped, hp, cond_true, cond_false] at h ⊢; cases h
  case ldScalar d r pm => cases hp : pm.rests <;> simp only [stepped, hp, cond_true, cond_false] at h ⊢; cases h
  case stW r pm b => cases hp : pm.rests <;> simp only [stepped, hp, cond_true, cond_false] at h ⊢; cases h
  all_goals rfl

/-- `phaseMem` with a cut step. -/
def phaseMemN (n : Nat) (c : Ctx) (t : St) (i : Instr) : M St := do
  let t ← phaseMem c t i
  match stepped c.s0 i with
  | some (r, v) => pure (t.setReg r (cutN n r v))
  | none => pure t

/-- `dataPath` with `phaseMemN`. -/
def dataPathN (n : Nat) (p : MProg) (pc : Nat) (ins : List Instr) (s0 : St) : M St := do
  let sm ← ins.foldlM (phaseMode ⟨p, pc, s0, s0⟩) s0
  let c : Ctx := ⟨p, pc, s0, sm⟩
  let t ← ins.foldlM (phaseRd c) sm
  let t ← ins.foldlM (phaseAU c) t
  let t ← ins.foldlM (phaseVra c ins) t
  let t ← ins.foldlM (phaseMemN n c) t
  let t ← ins.foldlM (phaseScalar c) t
  let t ← ins.foldlM (phaseNco c ins) t
  -- a step through a port with range 2 set and range 1 at 0, 0 traps the ISS (🧪 2026-12-22,
  -- tests/machine/vspa/vrange.sx); `Rag.step` would ignore range 2, so stop instead
  for q in List.range 5 do
    let r := s0.rag[q]!
    if stepsAt ins q && r.start1 == 0 && r.wrap1 == 0 && !(r.start2 == 0 && r.wrap2 == 0) then
      throw s!"{p.file}:{p.line pc}: step through a port with range 2 set and range 1 at 0, 0 (the ISS traps)"
  if ptrTwice ins then
    throw s!"{p.file}:{p.line pc}: two set.VRAptr of one port in a bundle (the ISS traps)"
  if incrTwice ins || clrIncr ins then
    throw s!"{p.file}:{p.line pc}: two set.VRAincr of one port in a bundle (which one wins depends on the slot), or one beside clr.VRA (ISS and silicon differ)"
  if mvLost ins then
    throw s!"{p.file}:{p.line pc}: mv from g6, g7, a10 or a11 beside set.VRAptr / set.VRAincr 256..383 (ISS and silicon differ: the ISS loses the mv)"
  if vCancel ins then
    throw s!"{p.file}:{p.line pc}: fill / mv.w [rV] beside set.VRAptr of another port (rV's step: ISS and silicon differ)"
  if (vIncr ins).isSome then
    throw s!"{p.file}:{p.line pc}: fill / mv.w [rV] beside set.VRAincr rV (rV's step: ISS and silicon differ)"
  -- 3 bundles after a scalar load rV keeps its pointer on the ISS (🧪 2026-12-22, T17-ld-rvstep), but
  -- not on the chip (✅ one board, 2026-12-22): stop;
  -- a `div` / `mod` 6 or an `mvip` read 1 bundle earlier looks the same in `sload` and stops too
  if fillLd ins && s0.sload.any (·.1 == 0) || writeTwice s0 ins then
    throw s!"{p.file}:{p.line pc}: {if writeTwice s0 ins then "two writes of one register in a bundle (which one wins is not modelled)"
      else "fill / mv.w [rV] beside ld.<mode> 3 bundles after a scalar load (ISS and silicon differ: the ISS loses rV's step)"}"
  return { t with rag := ragUpdate s0.rag ins }

/-- `step` with `dataPathN`. -/
def stepN (n : Nat) (p : MProg) (s : St) : M St := do
  let pc := s.pc
  let some ins := p.code[pc]? | throw s!"pc {pc} outside the program"
  let k := s.k
  -- unsupported instructions stop the run
  if let some (.unsupported u) := ins.find? (fun | .unsupported _ => true | _ => false) then
    throw s!"{p.file}:{p.line pc}: unsupported instruction `{u}`"
  let s0 := landNco (landData s)
  let isFnop := ins.any fun | .fnop => true | _ => false
  let t ← if isFnop then pure s0 else dataPathN n p pc ins s0
  let t := landScalar (if isFnop then [] else ins) t
  -- control: hardware loops (address based, so also through an fnop bundle), rts
  let mut loops0 := t.loops
  if ins.any (fun | .loopBegin => true | _ => false) then
    let fresh := match loops0.head? with
      | some f => f.start != pc
      | none => true
    if fresh then
      let some cnt := t.loopCnt | throw s!"{p.file}:{p.line pc}: loop_begin without a set.loop count"
      let some e := p.loopEnd.lookup pc | throw s!"{p.file}:{p.line pc}: loop_begin without a loop end"
      -- a register count of 0 runs the body 65536 times (🧪 ISS 2026-12-21, MACHINE.md); more
      -- than 65536 stops the ISS, so the run stops too (`loopOver`)
      if loopOver cnt then throw s!"{p.file}:{p.line pc}: set.loop count {cnt} > 65536 (the ISS stops)"
      let cnt := if cnt == 0 then 65536 else cnt
      loops0 := ⟨pc, e, cnt⟩ :: loops0
  let (loops, back) := popLoops pc loops0
  let mut next := back.getD (pc + 1)
  -- jumps: 2 delay slots
  let mut jump := t.jump
  let mut halted := false
  match jump with
  | some (0, tgt) =>
    match tgt with
    | some x => next := x
    | none => halted := true
    jump := none
  | some (n + 1, tgt) => jump := some (n, tgt)
  | none => pure ()
  if !isFnop && ins.any (fun | .rts => true | _ => false) then
    if t.jump.isSome then throw s!"{p.file}:{p.line pc}: rts in a delay slot"
    jump := some (1, none)
  return age { t with pc := next, k := k + 1, loops := loops, jump := jump, halted := halted,
                      vHist := s.vHist.push s.vPrec }

/-- Every address that the bundle's steps write is below `2 ^ n`. -/
def Fits (n : Nat) (c : St) (ins : List Instr) : Prop := ∀ i ∈ ins, ∀ r v, stepped c i = some (r, v) → r.isA = true → v.toNat < 2 ^ n

theorem setReg_twice (t : St) (r : Reg) (v w : Word) : (t.setReg r v).setReg r w = t.setReg r w := by
  unfold St.setReg
  split <;> simp

theorem cutN_fits {n : Nat} {r : Reg} {v : Word} (h : r.isA = true → v.toNat < 2 ^ n) : cutN n r v = v := by
  unfold cutN
  split
  · next e => rw [Nat.mod_eq_of_lt (h e), BitVec.ofNat_toNat]; exact BitVec.setWidth_eq v
  · rfl

theorem phaseMemN_eq {n : Nat} {c : Ctx} {t : St} {i : Instr} (h : ∀ r v, stepped c.s0 i = some (r, v) → r.isA = true → v.toNat < 2 ^ n) :
    phaseMemN n c t i = phaseMem c t i := by
  unfold phaseMemN
  cases i
  case stV r pm =>
    cases hp : pm.rests with
    | true => simp only [stepped, hp, cond_true, bind_pure]
    | false =>
      have h := h r (postMod c.s0 (c.s0.reg r) pm) (by simp only [stepped, hp, cond_false])
      simp only [stepped, hp, cond_false, phaseMem, pure_bind, setReg_twice, cutN_fits h]
  case ldV r pm =>
    cases hp : pm.rests with
    | true => simp only [stepped, hp, cond_true, bind_pure]
    | false =>
      have h := h r (postMod c.s0 (c.s0.reg r) pm) (by simp only [stepped, hp, cond_false])
      simp only [stepped, hp, cond_false, phaseMem, pure_bind, setReg_twice, cutN_fits h]
  case ldScalar d r pm =>
    cases hp : pm.rests with
    | true => simp only [stepped, hp, cond_true, bind_pure]
    | false =>
      have h := h r (postMod c.s0 (c.s0.reg r) pm) (by simp only [stepped, hp, cond_false])
      simp only [stepped, hp, cond_false, phaseMem, pure_bind, setReg_twice, cutN_fits h]
  case stW r pm b =>
    cases hp : pm.rests with
    | true => simp only [stepped, hp, cond_true, bind_pure]
    | false =>
      have h := h r (postMod c.s0 (c.s0.reg r) pm) (by simp only [stepped, hp, cond_false])
      simp only [stepped, hp, cond_false, phaseMem, bind_assoc, pure_bind, setReg_twice, cutN_fits h]
  all_goals simp only [stepped, bind_pure]

theorem foldlM_eq {α β : Type} {f g : β → α → M β} : ∀ (l : List α), (∀ i ∈ l, ∀ t, f t i = g t i) → ∀ t, l.foldlM f t = l.foldlM g t
  | [], _, _ => rfl
  | i :: l, h, t => by
    rw [List.foldlM_cons, List.foldlM_cons, h i (List.mem_cons_self ..) t]
    exact congrArg _ (funext fun u => foldlM_eq l (fun j hj => h j (List.mem_cons_of_mem _ hj)) u)

theorem dataPathN_eq {n : Nat} {p : MProg} {pc : Nat} {ins : List Instr} {s0 : St} (h : Fits n s0 ins) : dataPathN n p pc ins s0 = dataPath p pc ins s0 := by
  unfold dataPathN dataPath
  refine congrArg _ (funext fun sm => ?_)
  dsimp only
  refine congrArg _ (funext fun t1 => congrArg _ (funext fun t2 => congrArg _ (funext fun t3 => ?_)))
  rw [foldlM_eq ins (f := phaseMemN n ⟨p, pc, s0, sm⟩) (g := phaseMem ⟨p, pc, s0, sm⟩) fun i hi t => phaseMemN_eq (h i hi)]

/-- What the ops of a bundle read of the registers: loads that land in this bundle are not seen yet. -/
theorem landed_reg (s : St) (r : Reg) : (landNco (landData s)).reg r = s.reg r := by
  unfold landNco landData; dsimp only; split <;> rfl

theorem stepped_landed (s : St) (i : Instr) : stepped (landNco (landData s)) i = stepped s i := by
  cases i <;> try rfl
  all_goals
    rename_i pm
    simp only [stepped, landed_reg]
    first
      | (cases pm <;> simp only [postMod, landed_reg])
      | (rename_i pm _; cases pm <;> simp only [postMod, landed_reg])

/-- Every address that the next bundle's steps write is below `2 ^ n`. -/
def Fit (n : Nat) (p : MProg) (s : St) : Prop := ∀ ins, p.code[s.pc]? = some ins → Fits n s ins

/-- **A bundle whose steps fit is the same with `n` bits.** -/
theorem stepN_eq {n : Nat} {p : MProg} {s : St} (h : Fit n p s) : stepN n p s = step p s := by
  unfold stepN step
  cases hc : p.code[s.pc]? with
  | none => simp only [hc]
  | some ins =>
    have h' : Fits n (landNco (landData s)) ins := fun i hi r v e => h ins hc i hi r v (stepped_landed s i ▸ e)
    simp only [hc, dataPathN_eq h']
    try rfl

theorem Fit.all (p : MProg) (s : St) : Fit 32 p s := fun _ _ _ _ _ v _ _ => v.isLt

/-- With 32 bits it is the machine of Step.lean. -/
theorem stepN_32 (p : MProg) (s : St) : stepN 32 p s = step p s := stepN_eq (Fit.all p s)

/-- `runFuel` with `stepN`. -/
def runFuelN (n : Nat) (p : MProg) : Nat → St → M St
  | 0, _ => throw "fuel exhausted"
  | k + 1, t =>
    if t.halted then
      match t.fault with
      | none => pure t
      | some m => throw m
    else stepN n p t >>= runFuelN n p k

/-- `t` is a state of the run of `p` from `s`, before the routine has returned. -/
inductive Bundles (p : MProg) (s : St) : St → Prop
  | refl : Bundles p s s
  | tail {t u : St} (h : Bundles p s t) (e : step p t = .ok u) (hu : u.halted = false) : Bundles p s u

/-- **Every step of the run from `s` writes an address below `2 ^ n`.** -/
def StepsFit (n : Nat) (p : MProg) (s : St) : Prop := ∀ X, Bundles p s X → Fit n p X

/-- It is so if a property that holds of `s` and stays over the bundles makes every bundle fit. -/
theorem StepsFit.of {n : Nat} {p : MProg} {s : St} (I : St → Prop) (h0 : I s) (h : ∀ X, I X → Fit n p X ∧ ∀ Y, step p X = .ok Y → Y.halted = true ∨ I Y) :
    StepsFit n p s := fun X hX => by
  suffices I X from (h X this).1
  induction hX with
  | refl => exact h0
  | tail _ e hu ih => exact ((h _ ih).2 _ e).resolve_left (by rw [hu]; exact Bool.noConfusion)

/-- **A run whose steps fit is the same with `n` bits**, whether it returns or stops. -/
theorem runFuelN_eq {n : Nat} {p : MProg} {s : St} (h : StepsFit n p s) (k : Nat) : runFuelN n p k s = runFuel p k s := by
  suffices ∀ k t, (t.halted = true ∨ Bundles p s t) → runFuelN n p k t = runFuel p k t from this k s (.inr .refl)
  intro k
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro t hs
    unfold runFuelN runFuel
    split
    · rfl
    · next hh =>
      have hs := hs.resolve_left hh
      rw [stepN_eq (h t hs)]
      cases he : step p t with
      | error e => rfl
      | ok Y =>
        refine ih Y ?_
        cases hY : Y.halted with
        | true => exact .inl rfl
        | false => exact .inr (.tail hs he hY)

end Vspa.Machine
