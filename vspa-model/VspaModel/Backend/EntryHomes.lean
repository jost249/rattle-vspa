/-
The C entry stub for a program whose functions keep locals in `g9` to `g11` (docs/REGALLOC.md).

A function that uses one of these registers saves it and restores it at its end. A panic does not come back to
that function: it leaves through the stub's panic exit. So the stub keeps C's values as well, and its panic exit loads
them. The normal exit is that of `cEntryPanic` and costs nothing more.

The words lie behind the push of `g8`, so `g8` is C's `sp + 2` as in `cEntryPanic`, from where the stub reads C's
stack arguments.

- `entry_homes_ok`: the stub, as `entry_fn_ok`; where its own check fails, everything the panic exit needs is in place.
- `panic_exit_ok`: the panic exit returns to C with `sp` and `g8` to `g11` as C had them.
-/
import VspaModel.Backend.EntryProofs
import VspaModel.Backend.HomeFn

variable [Vspa.Backend.Outs]

namespace Vspa.Backend.Mir
open Vspa.Backend

/-! ## The code -/

/-- The half-words for the registers in `kept`: pairs of register (`gk`) and word. -/
def keptSize (kept : List (Nat × Nat)) : Nat := if kept.isEmpty then 0 else 2 * kept.length + 2

/-- The stub's head: `entryHead`, with the registers `kept` saved. -/
def entryHeadH (kept : List (Nat × Nat)) (lim : Word) (need : Nat) : List Op :=
  [Op.addSp 2, .stSp 2 g8, .fromSp g8] ++ (pushSp (keptSize kept) ++ (saveCode kept ++
    [.alui .add 6 g8 (BitVec.ofNat 32 (keptSize kept + 63)), .alui .sr 6 6 6#32, .alui .sl 6 6 6#32, .toSp 6, .nop,
      .alui .add 6 6 (BitVec.ofNat 32 need), .cmpLim 6 limitSym lim 0, .nop]))

/-- The panic exit: `kept` loaded, then as `entryBack`. -/
def panicBackA (kept : List (Nat × Nat)) : List Op :=
  [Op.toSp g8, .nop] ++ (pushSp (keptSize kept) ++ (restoreCode kept ++ (popSp (keptSize kept) ++
    [.ldSp g8 2, .nop, .nop, .nop, .subSp 2])))
def panicBack (kept : List (Nat × Nat)) : List Op := panicBackA kept ++ [.rts, .nop, .nop]

/-- `cEntryPanic` (soft linkage) for a program that uses the registers `kept`. -/
def cEntryH (kept : List (Nat × Nat)) (at_ target : Nat) (ks : List CArg) (lim : Word) (need ovf : Nat) : List Op :=
  let p0 := at_ + (entryHeadH kept lim need).length + 3
  entryHeadH kept lim need ++ ([.jmpc .hi ovf, .nop, .nop] ++ (entryPre ks ++
    (callOps .soft (p0 + (entryPre ks).length) target ++ (entryBack ++ panicBack kept))))

omit [Vspa.Backend.Outs] in
/-- Without such registers it is today's stub. -/
theorem cEntryH_nil (at_ target : Nat) (ks : List CArg) (lim : Word) (need ovf : Nat) :
    cEntryH [] at_ target ks lim need ovf = cEntryPanic .soft at_ target ks lim need ovf := by
  rw [cEntryPanic_eq]
  simp [cEntryH, entryHeadH, entryHead, alignSp, keptSize, saveCode, restoreCode, pushSp, popSp, panicBack, panicBackA,
    entryBack, entryBackA, Nat.add_assoc]

/-! ## The proofs -/

/-- Where the pairs may put their words: each its own, behind `keptSize`. -/
structure KeptOk (kept : List (Nat × Nat)) : Prop where
  low : ∀ p ∈ kept, p.2 < kept.length
  ne : kept.Pairwise fun p q => p.2 ≠ q.2
  few : kept.length ≤ 3
  reg : ∀ p ∈ kept, p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 3

omit [Vspa.Backend.Outs] in
theorem keptSize_le {kept : List (Nat × Nat)} (h : KeptOk kept) : keptSize kept ≤ 8 := by
  have := h.few; unfold keptSize; split <;> omega

omit [Vspa.Backend.Outs] in
theorem keptSize_even (kept : List (Nat × Nat)) : keptSize kept % 2 = 0 := by
  unfold keptSize; split <;> omega

/-- The stub's words for the registers `rs`, one behind the other. -/
def keptFrom : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | j :: r, k => (j, k) :: keptFrom r (k + 1)

/-- The registers of `g9` to `g11` that some function has as a home, each with its word. -/
def keptOf (als : List (String × Alloc)) : List (Nat × Nat) :=
  keptFrom ([1, 2, 3].filter fun j => als.any fun x => !(Nat.beq (x.2.inReg (8 + j)) 0)) 0

omit [Vspa.Backend.Outs] in
theorem keptOf_ok (als : List (String × Alloc)) : KeptOk (keptOf als) := by
  unfold keptOf
  generalize (fun j => als.any fun x => !(Nat.beq (x.2.inReg (8 + j)) 0)) = q
  cases h1 : q 1 <;> cases h2 : q 2 <;> cases h3 : q 3 <;> simp only [List.filter, h1, h2, h3, keptFrom] <;>
    exact ⟨by decide, by decide, by decide, by decide⟩

/-- `sp` as the stub leaves it for the called function: a line above everything it saved. -/
def homesSp (kept : List (Nat × Nat)) (sp : Word) : Word := entrySp (sp + BitVec.ofNat 32 (keptSize kept))

/-- C's values are in the stub's words. -/
def KeptAt (kept : List (Nat × Nat)) (s t : St) : Prop :=
  t.g g8 = s.sp + 2#32 ∧ readWord t.mem s.sp.toNat = s.g g8 ∧
  ∀ p ∈ kept, readWord t.mem (slotH (s.sp + 2#32 + BitVec.ofNat 32 (keptSize kept)) p.2) = s.g (gk p.1)

omit [Vspa.Backend.Outs] in
theorem homesSp_bounds {kept : List (Nat × Nat)} (hk : KeptOk kept) (sp : Word) (h : sp.toNat + 73 < 2 ^ 32) :
    sp.toNat + 2 + keptSize kept ≤ (homesSp kept sp).toNat ∧ (homesSp kept sp).toNat ≤ sp.toNat + 73 ∧
      (homesSp kept sp).toNat % 64 = 0 := by
  have h8 := keptSize_le hk
  have e : (sp + BitVec.ofNat 32 (keptSize kept)).toNat = sp.toNat + keptSize kept := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := keptSize kept) (by omega), Nat.mod_eq_of_lt (by omega)]
  have := entrySp_toNat (sp + BitVec.ofNat 32 (keptSize kept)) (by omega)
  unfold homesSp; omega

omit [Vspa.Backend.Outs] in
theorem gk_ne8 {j : Nat} (h : j = 1 ∨ j = 2 ∨ j = 3) : gk j ≠ g8 := by
  rcases h with rfl | rfl | rfl <;> decide

omit [Vspa.Backend.Outs] in
/-- The head's run: `sp` rounded up behind the saved words, the comparison in the flags. -/
theorem entryHeadH_run {kept : List (Nat × Nat)} (hk : KeptOk kept) (lim : Word) (need : Nat) (s : St) (hq : s.Quiet)
    (hsp : s.sp.toNat + 73 < 2 ^ 19) (hev : s.sp.toNat % 2 = 0) :
    let t := runOps (entryHeadH kept lim need) s
    t.Quiet ∧ t.sp = homesSp kept s.sp ∧ t.rs = s.rs ∧ t.a = s.a ∧ (∀ j : G, j ≠ g8 → j ≠ 6 → t.g j = s.g j) ∧
      KeptAt kept s t ∧ (∀ h, h < s.sp.toNat ∨ s.sp.toNat + 2 + keptSize kept ≤ h → t.mem h = s.mem h) ∧
      t.flags = (homesSp kept s.sp + BitVec.ofNat 32 need, (lim : FlagY)) ∧ t.jump = s.jump ∧ t.trap = s.trap := by
  intro t
  have h8 := keptSize_le hk
  have h82 := keptSize_even kept
  have hsp2 : (s.sp + 2#32).toNat = s.sp.toNat + 2 := sp_add2 s.sp (by omega)
  have hc1 : cutSp (s.sp + 2#32) = s.sp + 2#32 := cutSp_of (by omega)
  let s1 : St := { s with g := upd s.g g8 (s.sp + 2#32), mem := stubMem s, sp := s.sp + 2#32 }
  have e1 : runOps [Op.addSp 2, .stSp 2 g8, .fromSp g8] s = s1 := by
    obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap⟩ := s
    obtain ⟨hp, hf⟩ := hq
    simp only at hp hf; subst hp hf
    simp only at hc1
    simp [runOps, step, Backend.exec, age, St.write, s1, stubMem, hc1]
  have hs2 : (s.sp + 2#32 + BitVec.ofNat 32 (keptSize kept)).toNat = s.sp.toNat + 2 + keptSize kept := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := keptSize kept) (by omega), Nat.mod_eq_of_lt (by omega), hsp2]
  let s2 : St := { s1 with sp := s.sp + 2#32 + BitVec.ofNat 32 (keptSize kept) }
  have e2 : runOps (pushSp (keptSize kept)) s1 = s2 := pushSp_run _ s1 hq (by show (s.sp + 2#32 + _).toNat < _; omega)
  have hslot : ∀ p ∈ kept, slotH s2.sp p.2 = s.sp.toNat + 2 + keptSize kept - 2 * (p.2 + 2) ∧
      2 * (p.2 + 2) ≤ keptSize kept := fun p hp => by
    have h1 := hk.low p hp
    have h2 : keptSize kept = 2 * kept.length + 2 := by
      unfold keptSize; rw [if_neg (by cases kept with | nil => cases hp | cons => simp)]
    refine ⟨?_, by omega⟩
    show (s.sp + 2#32 + BitVec.ofNat 32 (keptSize kept)).toNat - 2 * (p.2 + 2) = _
    rw [hs2]
  have save : ∃ m', runOps (saveCode kept) s2 = { s2 with mem := m' } ∧
      (∀ h, h < s.sp.toNat + 2 ∨ s.sp.toNat + 2 + keptSize kept ≤ h → m' h = s2.mem h) ∧
      ∀ p ∈ kept, readWord m' (slotH s2.sp p.2) = s2.g (gk p.1) := by
    cases hc : kept with
    | nil => exact ⟨s2.mem, rfl, fun _ _ => rfl, fun p hp => (nomatch hp)⟩
    | cons p0 r =>
      rw [← hc]
      obtain ⟨m', a1, a2, a3⟩ := save_ok (n := kept.length) kept s2 hq
        (by show 4 * (kept.length + 2) ≤ 2 * (s.sp + 2#32 + BitVec.ofNat 32 (keptSize kept)).toNat
            have : keptSize kept = 2 * kept.length + 2 := by unfold keptSize; rw [hc]; rfl
            omega) hk.low hk.ne
      refine ⟨m', a1, fun h hh => a2 h fun p hp => ?_, a3⟩
      obtain ⟨b1, b2⟩ := hslot p hp
      rw [b1]; omega
  obtain ⟨m', e3, k1, k2⟩ := save
  have hsum : s.sp + 2#32 + BitVec.ofNat 32 (keptSize kept + 63) = s.sp + BitVec.ofNat 32 (keptSize kept) + 2#32 + 63#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have e4 : t = { s2 with
      mem := m'
      g := upd s2.g 6 (homesSp kept s.sp + BitVec.ofNat 32 need)
      sp := homesSp kept s.sp
      flags := (homesSp kept s.sp + BitVec.ofNat 32 need, lim) } := by
    show runOps (entryHeadH kept lim need) s = _
    unfold entryHeadH
    rw [runOps_append, e1, runOps_append, e2, runOps_append, e3]
    obtain ⟨hp, hf⟩ := hq
    have hh : homesSp kept s.sp = ((s.sp + 2#32 + BitVec.ofNat 32 (keptSize kept + 63)) >>> 6) <<< 6 := by
      rw [hsum]; rfl
    have hc2 : cutSp (((s.sp + 2#32 + BitVec.ofNat 32 (keptSize kept + 63)) >>> 6) <<< 6) =
        ((s.sp + 2#32 + BitVec.ofNat 32 (keptSize kept + 63)) >>> 6) <<< 6 := cutSp_of (by
      rw [← hh]; have := (homesSp_bounds hk s.sp (by omega)).2.1; omega)
    have hg : s2.g g8 = s.sp + 2#32 := Vspa.Backend.upd_eq s.g g8 _
    have hp2 : s2.pending = [] := hp
    have hf2 : s2.flagsP = none := hf
    generalize s2 = q at hg hp2 hf2 ⊢
    rw [hh]
    obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap⟩ := q
    simp only at hg hp2 hf2; subst hp2 hf2
    simp [runOps, step, Backend.exec, age, St.write, Alu.latency, Alu.eval, upd_eq, upd_upd, hg, hc2]
  have hold : ∀ h, h < s.sp.toNat + 2 ∨ s.sp.toNat + 2 + keptSize kept ≤ h → m' h = stubMem s h := k1
  rw [e4]
  refine ⟨hq, rfl, rfl, rfl, fun j h1 h2 => ?_, ⟨?_, ?_, fun p hp => ?_⟩, fun h hh => ?_, rfl, rfl, rfl⟩
  · show upd (upd s.g g8 (s.sp + 2#32)) 6 (homesSp kept s.sp + BitVec.ofNat 32 need) j = _
    rw [upd_ne _ _ _ _ h2, upd_ne _ _ _ _ h1]
  · show upd (upd s.g g8 (s.sp + 2#32)) 6 (homesSp kept s.sp + BitVec.ofNat 32 need) g8 = _
    rw [upd_ne _ _ _ _ (by decide), upd_eq]
  · show readWord m' s.sp.toNat = _
    have : readWord m' s.sp.toNat = readWord (stubMem s) s.sp.toNat :=
      readWord_eqOn _ _ _ (hold _ (.inl (by omega))) (hold _ (.inl (by omega)))
    rw [this, stubMem, show (s.sp + 2#32).toNat - 2 = s.sp.toNat by omega, readWord_writeWord]
  · show readWord m' _ = _
    rw [show slotH (s.sp + 2#32 + BitVec.ofNat 32 (keptSize kept)) p.2 = slotH s2.sp p.2 from rfl, k2 p hp]
    exact upd_ne _ _ _ _ (gk_ne8 (hk.reg p hp))
  · show m' h = _
    rw [hold h (by omega)]
    exact Mir.writeWord_other _ _ _ _ (by rw [hsp2]; omega)

omit [Vspa.Backend.Outs] in
theorem entryHeadH_straight (kept : List (Nat × Nat)) (lim : Word) (need : Nat) :
    ∀ op ∈ entryHeadH kept lim need, op.straight := by
  intro op h
  simp only [entryHeadH, List.mem_append] at h
  rcases h with h | h | h | h
  · simp at h; rcases h with rfl | rfl | rfl <;> rfl
  · unfold pushSp at h; split at h
    · cases h
    · cases List.mem_singleton.mp h; rfl
  · exact saveCode_straight kept op h
  · simp at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [Vspa.Backend.Outs] in
/-- The stub's words, and nothing else, are written on the way. -/
theorem entryHeadH_puts {kept : List (Nat × Nat)} (hk : KeptOk kept) (lim : Word) (need : Nat) (s : St)
    (hsp : s.sp.toNat + 73 < 2 ^ 19) (hev : s.sp.toNat % 2 = 0) {R : Nat → Prop}
    (hR : ∀ h, s.sp.toNat ≤ h → h < s.sp.toNat + 2 + keptSize kept → R h) : Puts R (entryHeadH kept lim need) s := by
  have h8 := keptSize_le hk
  have h82 := keptSize_even kept
  have hsp2 : (s.sp + 2#32).toNat = s.sp.toNat + 2 := sp_add2 s.sp (by omega)
  have st : ∀ (n : Nat) (u : St), (u.sp + BitVec.ofNat 32 n).toNat < 2 ^ 19 → (runOps [.addSp n] u).sp = u.sp + BitVec.ofNat 32 n := fun n u h => by
    show cutSp ((age u).sp + _) = _; rw [(age_fields u).2.1, cutSp_of h]
  obtain ⟨u, hu⟩ : ∃ u, u = runOps [.addSp 2] s := ⟨_, rfl⟩
  have us : u.sp = s.sp + 2#32 := hu ▸ st 2 s (by show (s.sp + 2#32).toNat < _; omega)
  have h1 : Puts R [Op.addSp 2] s := .no rfl
  have h2 : Puts R [Op.stSp 2 g8, .fromSp g8] u := spPuts_mem _ u fun op h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨rfl, rfl, fun _ => ⟨_, _, .inl ⟨rfl, fun h he => hR h (by rw [us, hsp2] at he; omega) (by rw [us, hsp2] at he; omega)⟩⟩⟩
    · exact ⟨rfl, rfl, fun h => nomatch h⟩
  obtain ⟨v, hv⟩ : ∃ v, v = runOps [Op.stSp 2 g8, .fromSp g8] u := ⟨_, rfl⟩
  have vs : v.sp = s.sp + 2#32 := by
    rw [hv]
    exact (step_sp _ _ rfl rfl).trans ((step_sp u _ rfl rfl).trans us)
  obtain ⟨w, hw⟩ : ∃ w, w = runOps (pushSp (keptSize kept)) v := ⟨_, rfl⟩
  have ws : w.sp.toNat = s.sp.toNat + 2 + keptSize kept := by
    have : w.sp = s.sp + 2#32 + BitVec.ofNat 32 (keptSize kept) := by
      rw [hw]; unfold pushSp; split
      · next h => rw [h]; simp [runOps, vs]
      · rw [st _ _ (by rw [vs, BitVec.toNat_add, BitVec.toNat_ofNat]; omega), vs]
    rw [this, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := keptSize kept) (by omega), Nat.mod_eq_of_lt (by omega), hsp2]
  have h3 : Puts R (saveCode kept) w := spPuts_mem _ w fun op h => saveCode_put kept (fun q hq x he => by
    have h1 := hk.low q hq
    have h2 : keptSize kept = 2 * kept.length + 2 := by
      unfold keptSize; rw [if_neg (by cases kept with | nil => cases hq | cons => simp)]
    rw [ws] at he
    exact hR x (by omega) (by omega)) op h
  unfold entryHeadH
  refine (Puts.append (xs := [Op.addSp 2] ++ [.stSp 2 g8, .fromSp g8]) (h1.append (by rw [← hu]; exact h2)) ?_)
  rw [runOps_append, ← hu, ← hv]
  refine Puts.append (.no (by unfold pushSp; split <;> rfl)) ?_
  rw [← hw]
  exact h3.append (.no rfl)

/-- **The stub's check**: on, behind it, exactly when there is room; else at `ovf`, with C's values in the stub's words. -/
theorem entry_checkH (prog : Array Op) {kept : List (Nat × Nat)} (hk : KeptOk kept) (at_ target : Nat) (ks : List CArg)
    (lim : Word) (need ovf : Nat) (hP : Placed prog at_ (cEntryH kept at_ target ks lim need ovf))
    (s : St) (hpc : s.pc = at_) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hsp : s.sp.toNat + 73 < 2 ^ 19) (hev : s.sp.toNat % 2 = 0) (hneed : need ≤ 2 ^ 30) (hl : lim.toNat < 2 ^ 19) :
    ∃ t : St, (∀ (kern : List (String × (St → St))) (R : Nat → Prop) (H : String → Nat → Prop), (∀ h, s.sp.toNat ≤ h → h < s.sp.toNat + 2 + keptSize kept → R h) →
        StepsIn R H prog kern s t) ∧
      t.sp = homesSp kept s.sp ∧ t.rs = s.rs ∧ t.Quiet ∧ t.jump = none ∧ t.trap = false ∧ t.a = s.a ∧
      (∀ j : G, j ≠ g8 → j ≠ 6 → t.g j = s.g j) ∧ KeptAt kept s t ∧
      (∀ h, h < s.sp.toNat ∨ s.sp.toNat + 2 + keptSize kept ≤ h → t.mem h = s.mem h) ∧
      (Room lim t.sp need → t.pc = at_ + (entryHeadH kept lim need).length + 3) ∧ (¬ Room lim t.sp need → t.pc = ovf) := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := entryHeadH_run hk lim need s hq hsp hev
  have hpre := fun (kern : List (String × (St → St))) (R : Nat → Prop) (H : String → Nat → Prop) hR => StepsIn.seg (R := R) (H := H) (ks := kern) hP.left (entryHeadH_straight kept lim need) hpc hj ht
    fun k _ => entryHeadH_puts hk lim need s hsp hev hR k
  generalize runOps (entryHeadH kept lim need) s = X at *
  have hJ := hP.right.left
  generalize (entryHeadH kept lim need).length = n at *
  have hjc := fun f => run_jmpc prog { X with pc := at_ + n } (at_ + n) .hi ovf f rfl
    (by simpa using hJ 0 (by simp)) (by simpa using hJ 1 (by simp)) (by simpa using hJ 2 (by simp)) r1 (r9.trans hj) (r10.trans ht)
  obtain ⟨-, hb, -⟩ := homesSp_bounds hk s.sp (by omega)
  have hhi : Cond.on .hi X.flags.1 X.flags.2 = decide (lim.toNat < (homesSp kept s.sp).toNat + need) := by
    rw [r8]
    have hg6 : (homesSp kept s.sp + BitVec.ofNat 32 need).toNat = (homesSp kept s.sp).toNat + need := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := need) (by omega), Nat.mod_eq_of_lt (by omega)]
    simp [Cond.holds, BitVec.ult, hg6]
  refine ⟨{ X with pc := if Cond.on .hi X.flags.1 X.flags.2 then ovf else at_ + n + 3 }, fun kern R H hR => ?_, r2, r3, r1,
    r9.trans hj, r10.trans ht, r4, r5, r6, r7, fun hr => ?_, fun hr => ?_⟩
  · exact (hpre kern R H hR).trans (.jump3 rfl (by simpa using hJ 0 (by simp)) (by simpa using hJ 1 (by simp)) (by simpa using hJ 2 (by simp)) rfl
      (r9.trans hj) (r10.trans ht) hjc)
  · have h := hr.1
    simp only [r2] at h
    show (if Cond.on .hi X.flags.1 X.flags.2 then ovf else at_ + n + 3) = _
    rw [hhi]; simp; omega
  · have h : lim.toNat < (homesSp kept s.sp).toNat + need := by
      apply Nat.lt_of_not_le; intro hc; exact hr ⟨by simp only [r2]; exact hc, hl⟩
    show (if Cond.on .hi X.flags.1 X.flags.2 then ovf else at_ + n + 3) = _
    rw [hhi]; simp [h]

omit [Vspa.Backend.Outs] in
/-- The memory the called function is entered with below its arguments is C's; its arguments are where it looks. -/
theorem argsH_read (ks : List CArg) (s u : St) (B : Word) (M : Nat → Half) (n : Nat) (hn : n ≤ ks.length)
    (hB : B.toNat % 2 = 0) (hsz : B.toNat + 2 * (ks.length - 6) < 2 ^ 32)
    (husp : u.sp = B + BitVec.ofNat 32 (2 * (ks.length - 6)))
    (hum : u.mem = argWrites ks s B.toNat (ks.length - 6) (List.range (ks.length - 6)) M)
    (hug : ∀ i, i < min ks.length 6 → u.g (wr i) = cArgValS ks s i) :
    ∀ i, i < n → entryArg u i = cArgValS ks s i := by
  intro i hi
  have hs : u.sp.toNat = B.toNat + 2 * (ks.length - 6) := by
    rw [husp, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 * (ks.length - 6)) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  unfold entryArg
  split
  · exact hug i (by omega)
  · have h := (argWrites_read ks s B.toNat (ks.length - 6) hB (List.range (ks.length - 6))
      M List.nodup_range (fun j hj => by simpa using hj)).2 (i - 6) (by simp; omega)
    rw [hum, hs, show B.toNat + 2 * (ks.length - 6) - 2 * (i - 6 + 1) =
      B.toNat + (2 * (ks.length - 6) - 2 * (i - 6 + 1)) by omega]
    refine Eq.trans h ?_
    rw [show 6 + (i - 6) = i by omega]

/-- **The whole stub**, as `entry_fn_ok`. If its own check fails, C's registers are in the stub's words and the return
stack is C's: what `panic_exit_ok` starts from. -/
theorem entry_homes_ok {P : Program} {prog : Array Op}
    {Gd : Nat → Bool} {lim : Word} {ovf : Nat}
    {chk : String → Bool} {need : String → Nat} {kern : List (String × (St → St))}
    {F : Nat} {g : Fn} {E : St → Nat → (Nat → Word) → Prop} {fuel : Nat}
    (hFn : FnRun P prog kern chk need ovf Gd lim F g E fuel)
    {kept : List (Nat × Nat)} (hk : KeptOk kept) (at_ o : Nat) (ks : List CArg)
    (hP : Placed prog at_ (cEntryH kept at_ F ks lim (need g.name + 2 * (ks.length - 6)) o))
    (hpar : g.params ≤ ks.length)
    (hptr : ∀ i, i < ks.length → (cSlot ks i).1 = false → (cSlot ks i).2 < 6)
    (hc4 : at_ + (cEntryH kept at_ F ks lim (need g.name + 2 * (ks.length - 6)) o).length < 2 ^ 32)
    (s : St) (hpc : s.pc = at_) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest)
    (hsp : s.sp.toNat + 73 < 2 ^ 19) (hneed : need g.name + 2 * (ks.length - 6) ≤ 2 ^ 30)
    (hev0 : s.sp.toNat % 2 = 0) (hcs : 2 * ks.length ≤ s.sp.toNat)
    (hl : lim.toNat < 2 ^ 19) (hsb : spMax ≤ s.sp.toNat)
    (top : Nat) (e : Nat → Word) (m : Nat → Half) (v : Word) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ h, Gd h = true → s.mem h = m h)
    (hGd : Room lim (homesSp kept s.sp) (need g.name + 2 * (ks.length - 6)) → ∀ h, Gd h = true →
      h < s.sp.toNat ∨ (homesSp kept s.sp).toNat + 2 * (ks.length - 6) ≤ h)
    (hE : Room lim (homesSp kept s.sp) (need g.name + 2 * (ks.length - 6)) → ∀ u : St,
      u.sp = homesSp kept s.sp + BitVec.ofNat 32 (2 * (ks.length - 6)) →
      (∀ i, i < g.params → entryArg u i = cArgValS ks s i) → E u top e)
    (hx : execG Gd P fuel top g.body e m = some (.ret v, e1, m1)) :
    (∃ t, Steps prog kern s t ∧ t.pc = o ∧ t.jump = none ∧ t.trap = false ∧ t.Quiet ∧ t.rs = s.rs ∧ KeptAt kept s t ∧
      (∀ h, h < s.sp.toNat → t.mem h = s.mem h) ∧
      ¬ Room lim (homesSp kept s.sp) (need g.name + 2 * (ks.length - 6))) ∨
    OvfRun prog kern ovf s ∨
    ∃ t, Steps prog kern s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧
      t.g (wr 0) = v ∧ (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧
      (∀ h, h < s.sp.toNat → Gd h = false → t.mem h = s.mem h) ∧ t.jump = none ∧ t.trap = false ∧
      (∀ h, Gd h = true → t.mem h = m1 h) := by
  obtain ⟨t, hrun, tsp, trs, tq, tj, tt, ta', tg, tk, tm, tr, tn⟩ :=
    entry_checkH prog hk at_ F ks lim _ o hP s hpc hq hj ht hsp hev0 hneed hl
  obtain ⟨b1, b2, b3⟩ := homesSp_bounds hk s.sp (by omega)
  by_cases hR : Room lim t.sp (need g.name + 2 * (ks.length - 6))
  case neg =>
    exact .inl ⟨t, hrun _ _ _ fun _ _ _ => trivial, tn hR, tj, tt, tq, trs, tk, fun h hh => tm h (.inl hh), by rw [← tsp]; exact hR⟩
  right
  have hR' := hR
  rw [tsp] at hR'
  have h0 := hR'.1
  have hG := hGd hR'
  have hL := hP.right.right
  simp only [List.length_append, List.length_cons, List.length_nil, cEntryH, callOps] at hc4
  rcases entry_rest hFn (at_ + (entryHeadH kept lim (need g.name + 2 * (ks.length - 6))).length + 3) ks hL.left hL.right.left
      hL.right.right.left hpar hptr (by omega) s ret rest hrs hev0 hcs hl hsb t (tr hR) tq tj tt (by rw [tsp]; exact b3)
      (by rw [tsp]; omega) tk.1 trs tg ta' (fun h hh => tm h (.inl hh)) tk.2.1 hR top e m v e1 m1
      (fun h hh => by rw [← hAg h hh]; exact tm h ((hG h hh).imp id fun h => by omega)) (by rw [tsp]; exact hG)
      (fun u h1 h2 h3 => hE hR' u (by rw [h1, tsp])
        (argsH_read ks s u t.sp t.mem g.params hpar (by rw [tsp]; omega) (by rw [tsp]; omega) h1 h2 h3)) hx with hO | ⟨T, hT, h⟩
  · exact Or.inl (OvfRun.preS (hrun _ _ _ fun _ _ _ => trivial) hO)
  · exact Or.inr ⟨T, Steps.trans (hrun _ _ _ fun _ _ _ => trivial) hT, h⟩

omit [Vspa.Backend.Outs] in
theorem panicBackA_straight (kept : List (Nat × Nat)) : ∀ op ∈ panicBackA kept, op.straight := by
  intro op h
  simp only [panicBackA, List.mem_append] at h
  rcases h with h | h | h | h | h
  · simp at h; rcases h with rfl | rfl <;> rfl
  · unfold pushSp at h; split at h
    · cases h
    · cases List.mem_singleton.mp h; rfl
  · exact restoreCode_straight kept op h
  · unfold popSp at h; split at h
    · cases h
    · cases List.mem_singleton.mp h; rfl
  · simp at h; rcases h with rfl | rfl | rfl <;> rfl

omit [Vspa.Backend.Outs] in
theorem panicBackA_no (kept : List (Nat × Nat)) : noPut (panicBackA kept) = true :=
  noPut_append.mpr ⟨rfl, noPut_append.mpr ⟨by unfold pushSp; split <;> rfl, noPut_append.mpr ⟨restoreCode_no _,
    noPut_append.mpr ⟨by unfold popSp; split <;> rfl, rfl⟩⟩⟩⟩

omit [Vspa.Backend.Outs] in
theorem exitG8_run (q : St) (hq : q.Quiet) (hb : (q.sp - 2#32).toNat < 2 ^ 19) : runOps [.ldSp g8 2, .nop, .nop, .nop, .subSp 2] q =
    { q with sp := q.sp - 2#32, g := upd q.g g8 (readWord q.mem (q.sp.toNat - 2)) } := by
  obtain ⟨hp, hf⟩ := hq
  obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap⟩ := q
  simp only at hp hf hb; subst hp hf
  simp [runOps, step, Backend.exec, age, St.write, cutSp_of hb]

/-- **The panic exit gives C its registers back**: from any state there that still has the stub's words and its `g8`. -/
theorem panic_exit_ok {prog : Array Op} {kern : List (String × (St → St))} {kept : List (Nat × Nat)} (hk : KeptOk kept)
    (at_ : Nat) (hP : Placed prog at_ (panicBack kept)) (s t : St) (hK : KeptAt kept s t)
    (hsp : s.sp.toNat + 73 < 2 ^ 19)
    (hpc : t.pc = at_) (hq : t.Quiet) (hj : t.jump = none) (ht : t.trap = false)
    (ret : Nat) (rest : List Nat) (hrs : t.rs = ret :: rest) :
    ∃ T, (∀ R H, StepsIn R H prog kern t T) ∧ T.pc = ret ∧ T.rs = rest ∧ T.sp = s.sp ∧ T.mem = t.mem ∧
      T.g g8 = s.g g8 ∧ (∀ p ∈ kept, T.g (gk p.1) = s.g (gk p.1)) ∧
      (∀ j : G, j ≠ g8 → (∀ p ∈ kept, gk p.1 ≠ j) → T.g j = t.g j) ∧ T.jump = none ∧ T.trap = false := by
  obtain ⟨k1, k2, k3⟩ := hK
  have hsp2 : (s.sp + 2#32).toNat = s.sp.toNat + 2 := sp_add2 s.sp (by omega)
  have hc1 : cutSp (s.sp + 2#32) = s.sp + 2#32 := cutSp_of (by omega)
  have h8 := keptSize_le hk
  have hs2 : (s.sp + 2#32 + BitVec.ofNat 32 (keptSize kept)).toNat = s.sp.toNat + 2 + keptSize kept := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := keptSize kept) (by omega), Nat.mod_eq_of_lt (by omega), hsp2]
  let t1 : St := { t with sp := s.sp + 2#32 }
  have e1 : runOps [Op.toSp g8, .nop] t = t1 := by
    obtain ⟨hp, hf⟩ := hq
    obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap⟩ := t
    simp only at hp hf k1; subst hp hf
    simp [runOps, step, Backend.exec, age, t1, k1, hc1]
  let t2 : St := { t1 with sp := s.sp + 2#32 + BitVec.ofNat 32 (keptSize kept) }
  have e2 : runOps (pushSp (keptSize kept)) t1 = t2 := pushSp_run _ t1 hq (by show (s.sp + 2#32 + _).toNat < _; omega)
  obtain ⟨g', e3, r1, r2⟩ := restore_ok kept t2 hq
  let t3 : St := { t1 with g := g' }
  have e4 : runOps (popSp (keptSize kept)) { t2 with g := g' } = t3 := by
    rw [popSp_run _ { t2 with g := g' } hq (by
      show (s.sp + 2#32 + BitVec.ofNat 32 (keptSize kept) - BitVec.ofNat 32 (keptSize kept)).toNat < _
      rw [BitVec.add_sub_cancel]; omega)]
    show { t2 with g := g', sp := s.sp + 2#32 + BitVec.ofNat 32 (keptSize kept) - BitVec.ofNat 32 (keptSize kept) } = t3
    rw [BitVec.add_sub_cancel]
  let W : St := { t with sp := s.sp, g := upd g' g8 (s.g g8) }
  have e5 : runOps [.ldSp g8 2, .nop, .nop, .nop, .subSp 2] t3 = W := by
    have hr : readWord t.mem ((s.sp + 2#32).toNat - 2) = s.g g8 := by
      rw [show (s.sp + 2#32).toNat - 2 = s.sp.toNat by omega]; exact k2
    rw [exitG8_run t3 hq (by show (s.sp + 2#32 - 2#32).toNat < _; rw [BitVec.add_sub_cancel]; omega)]
    show { t with sp := s.sp + 2#32 - 2#32, g := upd g' g8 (readWord t.mem ((s.sp + 2#32).toNat - 2)) } = W
    rw [hr, BitVec.add_sub_cancel]
  have eA : runOps (panicBackA kept) t = W := by
    unfold panicBackA
    rw [runOps_append, e1, runOps_append, e2, runOps_append, e3, runOps_append, e4, e5]
  have hseg := fun R H => StepsIn.seg0 (R := R) (H := H) (ks := kern) hP.left (panicBackA_straight kept) hpc hj ht (panicBackA_no kept)
  rw [eA] at hseg
  have hR := hP.right
  generalize (panicBackA kept).length = n at *
  have hrts := fun f => run_rts prog { W with pc := at_ + n } (at_ + n) ret f rest rfl (by simpa using hR 0 (by simp))
    (by simpa using hR 1 (by simp)) (by simpa using hR 2 (by simp)) hq hj ht hrs
  refine ⟨{ W with pc := ret, rs := rest }, fun R H => (hseg R H).trans (.rts3 rfl (by simpa using hR 0 (by simp))
      (by simpa using hR 1 (by simp)) (by simpa using hR 2 (by simp)) hj ht hrs hrts), rfl, rfl, rfl, rfl, Vspa.Backend.upd_eq g' g8 _,
    fun p hp => ?_, fun j h1 h2 => ?_, hj, ht⟩
  · show upd g' g8 _ _ = _
    rw [upd_ne _ _ _ _ (gk_ne8 (hk.reg p hp))]
    exact r2 s.g k3 p hp
  · show upd g' g8 _ _ = _
    rw [upd_ne _ _ _ _ h1]; exact r1 j h2

end Vspa.Backend.Mir
