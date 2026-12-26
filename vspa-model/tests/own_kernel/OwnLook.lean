/-
An example of a project's own kernel (docs/OWN_KERNELS.md): `own_look(p)` takes the index at `p` and returns that word of a table. Its
precondition speaks of memory: the index is below 4, and the table is in place. The table's address is the linker's.
-/
import VspaModel.Pack.OwnKernel

namespace OwnLook
open Vspa Vspa.Backend Vspa.Backend.Mir

/-- The byte address of the table `_own_tab` in the image. -/
def tabAt : Nat := 0x1000

def tab : List Word := [3#32, 1#32, 4#32, 15#32]

/-- The routine up to its `rts` (own_look.sx). -/
def body : List Op := [
  .ld 0 0 0, .nop, .nop, .nop,
  .alui .sl 0 0 1#32,
  .mvSym 1 "_own_tab" (BitVec.ofNat 32 (tabAt / 2)),
  .alu .add 0 0 1, .nop,
  .toA 1 0,
  .ld 0 1 0, .nop, .nop, .nop]

def look : Mir.Foreign where
  sym := "own_look"
  kinds := [.ptr]
  pre args m := (args.headD 0#32).toNat % 4 = 0 ∧ (readWord m ((args.headD 0#32).toNat / 2)).toNat < 4 ∧
    ∀ i, i < 4 → readWord m (tabAt / 2 + 2 * i) = tab.getD i 0#32
  reads args h := ((args.headD 0#32).toNat / 2 ≤ h ∧ h < (args.headD 0#32).toNat / 2 + 2) ∨ (tabAt / 2 ≤ h ∧ h < tabAt / 2 + 8)
  sem args m := (tab.getD (readWord m ((args.headD 0#32).toNat / 2)).toNat 0#32, [])

theorem same {m m' : Nat → Half} {args : List Word} (hp : (args.headD 0#32).toNat % 4 = 0) (h : ∀ h, look.reads args h → m h = m' h) :
    readWord m ((args.headD 0#32).toNat / 2) = readWord m' ((args.headD 0#32).toNat / 2) ∧
    ∀ i, i < 4 → readWord m (tabAt / 2 + 2 * i) = readWord m' (tabAt / 2 + 2 * i) := by
  have ht : tabAt / 2 = 0x800 := rfl
  constructor
  · exact readWord_congr m m' _ (by omega) (h _ (.inl ⟨by omega, by omega⟩)) (h _ (.inl ⟨by omega, by omega⟩))
  · intro i hi
    exact readWord_congr m m' _ (by omega) (h _ (.inr ⟨by omega, by omega⟩)) (h _ (.inr ⟨by omega, by omega⟩))

theorem look_reads : look.SemReads where
  pre := fun args m m' h ⟨h1, h2, h3⟩ => by
    obtain ⟨e1, e2⟩ := same h1 h
    exact ⟨h1, e1 ▸ h2, fun i hi => (e2 i hi).symm.trans (h3 i hi)⟩
  sem := fun args m m' ⟨h1, _, _⟩ h => by
    show (tab.getD _ _, _) = (tab.getD _ _, _)
    rw [(same h1 h).1]

theorem look_run (u : St) (hq : u.Quiet) (hj : u.jump = none) (p : Word) (h0 : u.a 0 = p >>> 1) (hp : look.pre [p] u.mem) :
    CallEff look [p] u (runOps body u) := by
  obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap, lc⟩ := u
  obtain ⟨rfl, rfl⟩ := hq
  obtain rfl : jump = none := hj
  have h0 : a 0 = p >>> 1 := h0
  obtain ⟨h1, h2, h3⟩ := hp
  have h1 : p.toNat % 4 = 0 := h1
  have h2 : (readWord mem (p.toNat / 2)).toNat < 4 := h2
  have e0 : (a 0).toNat = p.toNat / 2 := by rw [h0]; simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h3 := h3 _ h2
  generalize hx : readWord mem (p.toNat / 2) = x at h2 h3
  have e1 : ((x <<< 1) + 0x800#32).toNat = 0x800 + 2 * x.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; simp; omega
  -- an access uses the address modulo 2^31
  have e2 : p.toNat / 2 % 2147483648 = p.toNat / 2 := by have := p.isLt; omega
  have hv : readWord mem ((x.toNat <<< 1 + 2048) % 2147483648) = tab.getD x.toNat 0#32 := by
    rw [show (x.toNat <<< 1 + 2048) % 2147483648 = 0x800 + 2 * x.toNat by rw [Nat.shiftLeft_eq]; omega]; exact h3
  have hs : look.sem [p] mem = (tab.getD x.toNat 0#32, []) := by
    show (tab.getD (readWord mem (p.toNat / 2)).toNat 0#32, _) = _; rw [hx]
  have run : runOps body ⟨g, a, mem, flags, none, [], pc, none, sp, rs, trap, lc⟩ =
      ⟨upd (upd g 0 (tab.getD x.toNat 0#32)) 1 0x800#32, upd a 1 ((x <<< 1) + 0x800#32), mem, flags, none, [], pc, none, sp, rs, trap, lc⟩ := by
    simp only [body, runOps, step, Backend.exec, age, St.addr, St.write, Alu.latency, Alu.eval]
    simp [e0, e2, hx, tabAt, upd]
    rw [hv]
    funext j
    unfold upd
    by_cases h1 : j = 1
    · simp [h1]
    · by_cases h0 : j = 0 <;> simp [h0, h1]
  rw [run]
  refine ⟨⟨rfl, rfl⟩, rfl, rfl, by rw [hs]; rfl, fun _ => by rw [hs]; rfl, fun j hj => ?_, fun i hi => ?_⟩
  · show upd (upd g 0 _) 1 _ j = g j
    rw [upd_ne _ _ _ _ (by intro h; subst h; exact absurd hj (by decide)), upd_ne _ _ _ _ (by intro h; subst h; exact absurd hj (by decide))]
  · show upd a 1 _ i = a i
    rw [upd_ne _ _ _ _ (by intro h; subst h; exact absurd hi (by decide))]

theorem look_contract (vals : List Word) (u : St) (h : CalledWith look vals u) : ∃ t, t = runOps body u ∧ CallEff look vals u t := by
  obtain ⟨hl, hq, hj, -, hr, hp⟩ := h
  match vals, hl with
  | [p], _ =>
    have hr : ArgRegs [p] [] u := hr
    exact ⟨_, rfl, look_run u hq hj p (hr.1 0 (by simp) 0 rfl) hp⟩

/-- The file of the kernel is `body` in its assembly form, then `rts` with two delay ops. Without this the proof above would speak of a
program that nobody links. -/
theorem look_text : (include_str "own_look.sx") =
    "// own_look(p): the word of _own_tab whose index is at p (OwnLook.lean has the proof).\n    .section .text\n    .global _own_look\n_own_look:\n" ++
      String.join (body.map fun op => "    " ++ op.text (fun _ => "") ++ ";\n") ++ "    rts;\n    nop;\n    nop;\n" := by
  decide +kernel

/-- `look.pre`, condition by condition: `make prog` names those that it cannot prove. -/
def conds : List CallCond := [
  { name := "word", says := "p is a multiple of 4", form := .argMul 0 4 },
  { name := "index", says := "the word at p is below 4"
    form := .other "fun vals m => (readWord m (argN vals 0 / 2)).toNat < 4" fun vals m => (readWord m (argN vals 0 / 2)).toNat < 4 },
  { name := "table", says := "the table _own_tab has its four words"
    form := .other "fun _ m => ∀ i, i < 4 → readWord m (OwnLook.tabAt / 2 + 2 * i) = OwnLook.tab.getD i 0#32" fun _ m => ∀ i, i < 4 → readWord m (tabAt / 2 + 2 * i) = tab.getD i 0#32 }]

theorem covers (vals : List Word) (m : Nat → Half) (h : ∀ c ∈ conds, c.form.holds vals m) : look.pre vals m := by
  unfold conds at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, CallForm.holds, argN] at h
  rw [show vals.getD 0 0#32 = vals.headD 0#32 from by cases vals <;> rfl] at h
  exact h

/-- The list for `make prog KERNELS=OwnLook:OwnLook.kernels`. -/
def kernels : List OwnKernel := [{
  g := look
  Runs := fun u t => t = runOps body u
  reads := look_reads
  det := fun _ _ _ h h' => h.trans h'.symm
  contract := look_contract
  fixed := [{ sym := "_own_tab", addr := tabAt, words := tab }]
  source := include_str "own_look.sx"
  conds := conds
  covers := covers }]

end OwnLook
