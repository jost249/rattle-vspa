/-
An example of a project's own kernel with the theorems on the whole machine (docs/OWN_KERNELS.md): `own_fill(p)` writes 5 into each of the 8 words at `p` and returns 8.
The proof is about the text of own_fill.sx on `Machine/Step.lean`.
-/
import VspaModel.Backend.KernelMachine
import VspaModel.Proofs.OwnText

namespace OwnFill
open Vspa Vspa.Machine Vspa.Proofs Vspa.Backend Vspa.Backend.Mir

def source : String := include_str "own_fill.sx"

/-- The program that the source decodes to. -/
def prog : MProg := text_of% source

/-! ## The contract in the registers -/

/-- What a run leaves. -/
structure Post (s : Machine.St) (B : Nat) (t : Machine.St) : Prop where
  fresh : Fresh { t with halted := false }
  halted : t.halted = true
  fault : t.fault = none
  a : kept [0] 20 t.a = kept [0] 20 s.a
  g : kept [0, 1] 12 t.g = kept [0, 1] 12 s.g
  g0 : t.g[0]! = 8#32
  mode : t.mode = s.mode
  sprec : t.sprec = s.sprec
  kind : t.ops.head?.map (·.kind) = s.ops.head?.map (·.kind)
  mem : t.dmem = (((((((s.dmem.insert (Nat.add B 0) 5#32).insert (Nat.add B 1) 5#32).insert (Nat.add B 2) 5#32).insert (Nat.add B 3) 5#32).insert
    (Nat.add B 4) 5#32).insert (Nat.add B 5) 5#32).insert (Nat.add B 6) 5#32).insert (Nat.add B 7) 5#32

def entry (s : Machine.St) : Machine.St := { freshSt s 0 with vra := lit s.vra 256, vraU := lit s.vraU 512 }

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 100000000 in
theorem fill_run (file : String) (bundles : Array Bundle) (s : Machine.St) (h0 : (s.a[0]!).toNat % 2 = 0) (h1 : (s.a[0]!).toNat + 16 < 2 ^ 32) :
    OkWith (Post s ((s.a[0]!).toNat / 2)) (steps ⟨file, bundles, prog.code, prog.labels, prog.loopEnd⟩ 24 (entry s)) := by
  have h : steps ⟨file, bundles, prog.code, prog.labels, prog.loopEnd⟩ 24 (entry s) =
    steps ⟨file, bundles, prog.code, prog.labels, prog.loopEnd⟩ 24 (entry s) := rfl
  have h0' : Nat.mod (s.a[0]!).toNat 2 = 0 := h0
  have hmod : ∀ c : Word, c.toNat < 16 → Nat.mod (BitVec.toNat (BitVec.add (s.a[0]!) c)) 2 = Nat.mod c.toNat 2 := fun c hc => addr_mod2 _ c h0 (by omega)
  have hdiv : ∀ c : Word, c.toNat < 16 → Nat.mod c.toNat 2 = 0 →
      Nat.div (BitVec.toNat (BitVec.add (s.a[0]!) c)) 2 = Nat.add (Nat.div (s.a[0]!).toNat 2) (Nat.div c.toNat 2) := fun c hc he => addr_div2 _ c h0 (by omega) he
  unfold entry freshSt at h ⊢
  generalize s.a[0]! = A at *
  cases s
  conv at h => rhs; cbv
  simp only [hmod, h0', BitVec.toNat_ofFin, Nat.reduceLT] at h
  conv at h => rhs; cbv
  simp only [hdiv, BitVec.toNat_ofFin, Nat.reduceLT] at h
  refine ⟨_, h, ?_⟩
  clear h
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
    dsimp only
    rename_i ops _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    cases ops <;> simp only [List.map_nil, List.map_cons, List.head?_nil, List.head?_cons, Option.map_none, Option.map_some], rfl⟩

theorem entry_eq {s : Machine.St} (h : Fresh s) : { s with pc := 0 } = entry s := by
  rw [h.eq 0]
  unfold entry
  rw [lit_eq _ _ h.vra_size, lit_eq _ _ h.vraU_size]
  rfl

/-- **The run of the routine**, for any program with this text. -/
theorem fill_spec (p : MProg) (hp : (p.code, p.labels, p.loopEnd) = (prog.code, prog.labels, prog.loopEnd)) (s : Machine.St) (hs : Fresh s)
    (h0 : (s.a[0]!).toNat % 2 = 0) (h1 : (s.a[0]!).toNat + 16 < 2 ^ 32) :
    ∃ t, run p "_own_fill" s = .ok t ∧ Post s ((s.a[0]!).toNat / 2) t := by
  obtain ⟨file, bundles, code, labels, loopEnd⟩ := p
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl, rfl⟩ := hp
  obtain ⟨t, ht, H⟩ := fill_run file bundles s h0 h1
  refine ⟨t, ?_, H⟩
  rw [run_eq _ _ _ 0 (by rfl), entry_eq hs]
  rw [show (10000000 : Nat) = 24 + (9999975 + 1) by omega, runFuel_of_steps ht, runFuel_halted _ _ _ H.halted H.fault]

theorem Post.words {s t : Machine.St} {B : Nat} (H : Post s B t) (w : Nat) : t.memWord w = if B ≤ w ∧ w < B + 8 then 5#32 else s.memWord w := by
  show t.dmem.getD w 0#32 = if _ then _ else s.dmem.getD w 0#32
  rw [H.mem]
  simp only [Std.HashMap.getD_insert, beq_iff_eq, Nat.add_eq]
  repeat' split
  all_goals first | rfl | (exfalso; omega)

def spec : KernelSpec where
  code := prog.code
  labels := prog.labels
  loopEnd := prog.loopEnd
  entry := "_own_fill"
  nA := 1
  nG := 0
  clobA := [0]
  clobG := [0, 1]
  pre v := (v.a 0).toNat % 2 = 0 ∧ (v.a 0).toNat + 16 < 2 ^ 32
  post v w := (∀ i, w.mem i = if (v.a 0).toNat / 2 ≤ i ∧ i < (v.a 0).toNat / 2 + 8 then 5#32 else v.mem i) ∧ w.g 0 = 8#32
  args_ok := by decide
  clob_ok := by decide
  pre_args := fun v w ha _ _ _ h => by rw [← ha 0 (by decide)]; exact h

theorem fill_holds : spec.Holds := fun p hp s hs _ h => by
  obtain ⟨t, ht, H⟩ := fill_spec p hp s hs h.1 h.2
  exact ⟨t, ht, ⟨H.words, H.g0⟩, H.a, H.g, H.fresh.sload, fun h => nomatch h⟩

/-- The routine leaves the arithmetic unit alone, so the next one finds it as this one did. -/
theorem fill_rest : EndsReady spec := fun p hp m t hf ha hpre ht => by
  obtain ⟨t', ht', H⟩ := fill_spec p hp m hf hpre.1 hpre.2
  obtain rfl : t = t' := by injection ht.symm.trans ht'
  refine ⟨H.fresh, ?_, H.mode ▸ ha.mode_size, H.mode ▸ ha.sign1, H.mode ▸ ha.sign2, H.sprec ▸ ha.sprec_size⟩
  have hk := H.kind
  cases hm : t.ops with
  | nil => exact .inl rfl
  | cons o r =>
    refine .inr ⟨o, r, rfl, ?_⟩
    rw [hm] at hk
    rcases ha.ops with h | ⟨o', r', h, hr⟩
    · rw [h] at hk; cases hk
    · rw [h] at hk; exact (Option.some.inj hk).trans hr

/-! ## The meaning for the caller -/

def fill : Mir.Foreign where
  sym := "own_fill"
  kinds := [.ptr]
  pre args _ := (args.headD 0#32).toNat % 4 = 0
  reads _ _ := False
  sem args _ := (8#32, (List.range 8).flatMap fun j => wordWrites ((args.headD 0#32).toNat / 2 + 2 * j) 5#32)

/-- One area: 8 words from `a0` on, whatever the arguments are. -/
def areas : List Walk.Area := [⟨rA 0, false, 8, 0⟩]

def plan : Walk.Plan := plan_of% prog 0

/-- What the arguments say about the register. -/
theorem fill_args {vals : List Word} {u : Backend.St} (h : Argued fill vals u) :
    ∃ y, y % 2 = 0 ∧ y < 2 ^ 31 ∧ (u.a 0).toNat = y ∧ (fill.sem vals u.mem).2 = (List.range 8).flatMap fun j => wordWrites (y + 2 * j) 5#32 := by
  obtain ⟨hl, hr, hp⟩ := h
  match vals, hl with
  | [p], _ =>
    have hr : ArgRegs [p] [] u := hr
    have hp : p.toNat % 4 = 0 := hp
    have ha := congrArg BitVec.toNat (hr.1 0 (by simp) 0 rfl)
    exact ⟨p.toNat / 2, by omega, by omega, ha.trans (toNat_shr1 p), rfl⟩

def kernel : FullKernel where
  g := fill
  spec := spec
  source := source
  sym := by decide
  holds := fill_holds
  rest := fill_rest
  reads := ⟨fun _ _ _ _ h => h, fun _ _ _ _ _ => rfl⟩
  even := fun vals m h p hp => by
    cases vals with
    | nil => cases hp
    | cons q r => obtain rfl : p = q := List.mem_singleton.mp hp
                  have h : p.toNat % 4 = 0 := h
                  omega
  few := by decide
  fits := fun vals u unk h => by
    obtain ⟨y, h1, h2, h3, -⟩ := fill_args h
    show (u.a 0).toNat % 2 = 0 ∧ (u.a 0).toNat + 16 < 2 ^ 32
    omega
  does := fun vals u unk w h hw => by
    obtain ⟨y, h1, h2, h3, h4⟩ := fill_args h
    refine ⟨fun i => (hw.1 i).trans ?_, fun _ => hw.2⟩
    show (if (u.a 0).toNat / 2 ≤ i ∧ i < (u.a 0).toNat / 2 + 8 then _ else readWord u.mem (2 * i)) = _
    rw [h3, h4, applyWrites_words _ _ h1]
    split
    · have e : 2 * i = y + 2 * (i - y / 2) := by omega
      rw [e]; exact (readWord_words u.mem y h1 (fun _ => 5#32) 8 (i - y / 2) (by omega)).symm
    · refine readWord_congr _ _ _ (by omega) ?_ ?_ <;> exact (if_neg (by omega)).symm
  modes := .inl (by decide +kernel)
  conds := [{ name := "word", says := "p is a multiple of 4", form := .argMul 0 4 }]
  covers := fun vals m h => by
    have h := h _ (List.mem_singleton_self _)
    simp only [CallForm.holds, argN] at h
    rw [show vals.getD 0 0#32 = vals.headD 0#32 from by cases vals <;> rfl] at h
    exact h
  stores := stores_checked plan areas 0 (by decide) (by decide +kernel) fun vals u h => by
    obtain ⟨y, h1, h2, h3, h4⟩ := fill_args h
    refine ⟨Nat.one_pos, fun a ha => ?_⟩
    obtain rfl := List.mem_singleton.mp ha
    have e : argOf u (rA 0) = u.a 0 := rfl
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · show (argOf u (rA 0)).toNat % 2 = 0; rw [e, h3]; exact h1
    · show (argOf u (rA 0)).toNat + 2 * (8 + 0 * _) < _; rw [e, h3]; omega
    · show WordIn _ ((argOf u (rA 0)).toNat / 2 + i)
      rw [e, h3, h4]
      exact wordIn_run y 8 h1 _ i (by have : i < 1 * (8 + 0 * 1) := hi; omega)
  steps := steps_checked plan [⟨rA 0, 16, 0⟩] 0 (by decide) (by decide +kernel) fun vals u h hI => by
    obtain ⟨y, h1, h2, h3, h4⟩ := fill_args h
    refine ⟨Nat.one_pos, fun a ha => ?_⟩
    obtain rfl := List.mem_singleton.mp ha
    obtain ⟨⟨q, hq, hq1⟩, -⟩ := wordIn_run y 8 h1 (fun _ => 5#32) 0 (by decide)
    have hw : q.1 < Target.dataHalves := hI.writes q (by rw [h4]; exact hq)
    have hD : Target.dataHalves = 0x4000 := rfl
    show (u.a 0).toNat + (16 + 0 * _) < 0x80000
    omega

/-- The list for `make prog KERNELS=OwnFill:OwnFill.kernels`. -/
def kernels : List FullKernel := [kernel]

def buffer : CallCond := { name := "buffer", says := "p is the buffer at byte 0xf00", form := .argIs 0 0xf00 }

/-- The same kernel for the one buffer at byte 0xf00, as if its text took that address from the linker. -/
def one : FullKernel where
  g := { fill with pre := fun args m => fill.pre args m ∧ argN args 0 = 0xf00 }
  spec := spec
  source := source
  sym := by decide
  holds := fill_holds
  rest := fill_rest
  reads := ⟨fun _ _ _ _ h => h, fun _ _ _ _ _ => rfl⟩
  even := fun vals m h => kernel.even vals m h.1
  few := by decide
  fits := fun vals u unk h => kernel.fits vals u unk ⟨h.len, h.regs, h.pre.1⟩
  does := fun vals u unk w h => kernel.does vals u unk w ⟨h.len, h.regs, h.pre.1⟩
  modes := kernel.modes.imp id fun h p s e vals u h1 h2 h3 h4 => h p s e vals u h1 h2 h3 ⟨h4.len, h4.regs, h4.pre.1⟩
  stores := fun p s e vals u h1 h2 h3 h4 => kernel.stores p s e vals u h1 h2 h3 ⟨h4.len, h4.regs, h4.pre.1⟩
  steps := fun p s e vals u h1 h2 h3 h4 hI => kernel.steps p s e vals u h1 h2 h3 ⟨h4.len, h4.regs, h4.pre.1⟩ ⟨hI.reads, hI.writes⟩
  conds := kernel.conds ++ [buffer]
  covers := fun vals m h => ⟨kernel.covers vals m fun c hc => h c (List.mem_append_left _ hc), h buffer (List.mem_append_right _ (List.mem_singleton_self _))⟩

def ones : List FullKernel := [one]

end OwnFill
#print axioms OwnFill.kernel
