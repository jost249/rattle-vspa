/-
A function called from C without a stub and without a stack check, which may call C routines (docs/BACKEND.md).

A function that calls no other Rattle function and cannot panic needs of the entry stub only C's arguments in Rattle's registers. It takes
its frame at C's `sp`, saves the registers it uses of those that C keeps, runs its body and returns with `rts`. C's return address stays on the
hardware return stack throughout, as in C's own code. Nothing checks at run time that the frame fits below the stack limit: the room is a
premise of the theorem, to be shown from the program's stack bound when it is linked.

- `directCode`: this code, with the body's end where the function's end is behind the stub.
- `direct_ok`: from a call with that room the code returns to C with what `execG` says. The frame is a multiple of a line, as C's frames
  are, so a C routine is called with the alignment of `sp` that C gives.
-/
import VspaModel.Pack.BareLeaf

variable [Vspa.Backend.Outs]

namespace Vspa.Backend.Mir
open Vspa.Backend

/-- The frame in half-words: the function's own, up to a line. -/
def Fn.directSize (f : Fn) : Nat := (2 * (f.locals + 3) + 63) / 64 * 64

/-- From the entry `F` on: the frame, the saved registers, the parameters, the body, the registers back, the return to C. -/
def directFn (al : Alloc) (imm : Binary → Word → Bool) (fnAt : String → Nat) (f : Fn) (F panicAt : Nat) : List Op :=
  let pro := Op.addSp f.directSize :: (saveCode al.saves ++ paramsCode al f.frame.size f.params 0)
  let bodyAt := F + pro.length
  let c0 : HCtx := { al, imm, fnAt, retAt := 0, panicAt }
  let n := (Stmt.codeHL c0 bodyAt [] f.body).length
  pro ++ (Stmt.codeHL { c0 with retAt := bodyAt + n } bodyAt [] f.body ++ ((restoreCode al.saves ++ [.subSp f.directSize]) ++ [.rts, .nop, .nop]))

/-- The whole program: up to `F` only C's arguments. -/
def directCode (al : Alloc) (imm : Binary → Word → Bool) (fnAt : String → Nat) (f : Fn) (F panicAt : Nat) (ks : List CArg) : List Op :=
  nops (F - (entryRegs ks).length) ++ (entryRegs ks ++ directFn al imm fnAt f F panicAt)

/-- An op that is not the call of `rattle_panic`. -/
def _root_.Vspa.Backend.Op.noPanic : Op → Bool
  | .jsrExt n => !(n == panicSym)
  | _ => true

/-- **What the driver checks of a function for `directCode`.** -/
def Fn.directOk (al : Alloc) (f : Fn) (F : Nat) (ks : List CArg) (code : List Op) : Bool :=
  f.homesOk (fun _ => none) false al && (Stmt.callsOfL f.body).all (· == (none, 0)) &&
  Nat.ble f.params ks.length && Nat.ble ks.length 6 && Nat.ble f.locals 65536 &&
  Nat.ble (entryRegs ks).length F && code.all Op.noPanic

section
variable {P : Program} {prog : Array Op} {ks : List (String × (St → St))} {fnAt : String → Nat}

/-- `direct_ok` or a run to the place `ov` of a panic, which the function does not have. -/
theorem direct_at {al : Alloc} {imm : Binary → Word → Bool} {f : Fn} {F panicAt : Nat} {kinds : List CArg} {code : List Op} {lim : Word}
    (hc : f.directOk al F kinds code = true) (hP : Placed prog 0 (directCode al imm fnAt f F panicAt kinds))
    (hN : ∀ (i : Nat) (op : Op), prog[i]? = some op → op.noPanic = true) (hsmall : prog.size < 2 ^ 32)
    (hFk : ∀ g ∈ Stmt.foreignsOfL f.body, FOk ks g)
    {Gd : Nat → Bool} (hHalf : f.OnData al → InData Gd) (ov : Nat)
    (s : St) (hpc : s.pc = 0) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hsb : spMax ≤ s.sp.toNat) (hev : s.sp.toNat % 2 = 0) (hroom : Room lim s.sp f.directSize)
    (hGd : ∀ x, Gd x = true → x < s.sp.toNat ∨ lim.toNat ≤ x)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest)
    (fuel top : Nat) (e : Nat → Word) (m : Nat → Half) (r : Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → s.mem x = m x) (he : ∀ i, i < f.params → e i = cArgValS kinds s i)
    (hx : execG Gd P fuel top f.body e m = some (r, e1, m1)) (hr : r = .abort ∨ ∃ v, r = .ret v) :
    OvfRun prog ks ov s ∨ ∃ t, StepsIn (fun x => x < s.sp.toNat ∨ lim.toNat ≤ x → Gd x = true) noHid prog ks s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧
      r = .ret (t.g (wr 0)) ∧ (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ t.jump = none ∧ t.trap = false ∧
      (∀ x, Gd x = true → t.mem x = m1 x) ∧ ∀ x, x < s.sp.toNat ∨ lim.toNat ≤ x → Gd x = false → t.mem x = s.mem x := by
  simp only [Fn.directOk, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c5⟩, c6⟩, c7⟩, c8⟩, -⟩ := hc
  have K := homesOk_spec c1
  obtain ⟨hr1, hl⟩ := hroom
  have hN1 : 2 * (f.locals + 3) ≤ f.directSize := by unfold Fn.directSize; omega
  have hN2 : f.directSize % 2 = 0 := by unfold Fn.directSize; omega
  have h274 : 274 ≤ s.sp.toNat := hsb
  have hsize : f.frame.size = 2 * (f.locals + 3) := rfl
  let N := f.directSize
  let sp := s.sp + BitVec.ofNat 32 N
  have hsp : sp.toNat = s.sp.toNat + f.directSize := by
    show (s.sp + BitVec.ofNat 32 f.directSize).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := f.directSize) (by omega), Nat.mod_eq_of_lt (by omega)]
  have hfits : Fits sp f.locals := ⟨by omega, by omega⟩
  let nF := (nops (F - (entryRegs kinds).length)).length
  have hnF : nF + (entryRegs kinds).length = F := by show (List.replicate _ _).length + _ = _; rw [List.length_replicate]; omega
  -- C's arguments
  have hP1 := hP.left
  have hP2 := hP.right.left
  have hP3 := hP.right.right
  have hP3 : Placed prog F (directFn al imm fnAt f F panicAt) := by
    rw [show 0 + (nops (F - (entryRegs kinds).length)).length + (entryRegs kinds).length = F by rw [Nat.zero_add]; exact hnF] at hP3; exact hP3
  let o : Pan := { ovf := ov, full := True, exit := panicAt, free := fun _ => False, free8 := fun _ h => h.elim, base := s.sp.toNat, hi := lim.toNat }
  have run1 := StepsIn.seg0 (R := o.In Gd) (H := noHid) (ks := ks) hP1 (nops_straight _) hpc hj ht (nops_no _)
  rw [runOps_nops _ _ hq] at run1
  let s1 : St := { s with pc := 0 + (nops (F - (entryRegs kinds).length)).length }
  have q1 : s1.Quiet := hq
  have run2 := StepsIn.seg0 (R := o.In Gd) (H := noHid) (ks := ks) hP2 (entryRegs_straight kinds) (s := s1) rfl hj ht (entryRegs_no kinds)
  have hregs : runOps (entryRegs kinds) s1 = { s1 with g := regsG kinds s1.a (List.range (min kinds.length 6)).reverse s1.g } :=
    regs_run kinds _ (fun i hi => by simp at hi; omega) s1 q1
  rw [hregs] at run2
  let sv := saveCode al.saves ++ paramsCode al f.frame.size f.params 0
  let bodyAt := F + (Op.addSp N :: sv).length
  let c0 : HCtx := { al, imm, fnAt, retAt := 0, panicAt }
  let c : HCtx := { c0 with retAt := bodyAt + (Stmt.codeHL c0 bodyAt [] f.body).length }
  have hlen0 : (Stmt.codeHL c0 bodyAt [] f.body).length = (Stmt.codeHL c bodyAt [] f.body).length :=
    Stmt.codeHL_len c0 c rfl rfl f.body _ _ _ _
  have hPf : Placed prog F ((Op.addSp N :: sv) ++
      (Stmt.codeHL c bodyAt [] f.body ++ ((restoreCode al.saves ++ [.subSp N]) ++ [.rts, .nop, .nop]))) := hP3
  let s2 : St := { s1 with g := regsG kinds s1.a (List.range (min kinds.length 6)).reverse s1.g, pc := F }
  have run2 : StepsIn (o.In Gd) noHid prog ks s1 s2 := by
    have : 0 + (nops (F - (entryRegs kinds).length)).length + (entryRegs kinds).length = F := by rw [Nat.zero_add]; exact hnF
    rw [this] at run2; exact run2
  have hg2 : ∀ j : G, s2.g j = if j.val < min kinds.length 6 then cArgVal kinds s.g s.a j.val else s.g j := fun j =>
    regsG_spec kinds s.a _ (Nat.min_le_right _ _) s.g j
  have hg28 : ∀ j : G, 8 ≤ j.val → s2.g j = s.g j := fun j hj8 => by rw [hg2, if_neg (by omega)]
  -- the saves
  obtain ⟨mS, eS, oS, wS⟩ := save_ok (n := f.locals) al.saves { s2 with sp := sp } hq hfits.le (fun p hp => (K.saves p hp).2.1) K.slots
  simp only at eS oS wS
  have hlo : ∀ h, o.Out h → h < s.sp.toNat ∨ sp.toNat ≤ h := fun h q => q.imp id fun q => by have q2 : lim.toNat ≤ h := q.2; omega
  have hlowS : ∀ h, h < s.sp.toNat ∨ sp.toNat ≤ h → mS h = s.mem h := fun h hh =>
    oS h fun p hp => by have := (K.saves p hp).2.1; simp only [slotH]; omega
  -- the parameters
  have par := params_ok (al := al) K.good (n := f.locals) (np := f.params) (size := f.frame.size) (e := e) K.params K.move K.apart K.apartA K.ring hsize (dir := fun _ => none) (fun _ _ h => nomatch h)
    f.params 0 { s2 with sp := sp, mem := mS } (Nat.zero_add _) hq hfits (by show _ ≤ sp.toNat; omega) (by show sp.toNat < _; omega)
    (fun j hj => absurd hj (Nat.not_lt_zero _))
    (fun j _ h2 h3 _ => by
      have hw : (wr j).val = j := wr_val j (by omega)
      show s2.g (wr j) = _
      rw [hg2, hw, if_pos (by omega), he j h2, cArgValS_lt6 _ _ _ h3])
    (fun j x y _ _ h => by unfold halved at h; split at h <;> simp_all)
    (fun j h1 h2 => by omega)
  have h1 : step s2 (.addSp N) = { s2 with sp := sp } := by
    have hcut : cutSp (s2.sp + BitVec.ofNat 32 N) = sp := cutSp_of (by show sp.toNat < _; omega)
    simp only [step, Backend.exec, age_quiet s2 hq, hcut]
  have hrunE : runOps (Op.addSp N :: sv) s2 = runOps (paramsCode al f.frame.size f.params 0) { s2 with sp := sp, mem := mS } := by
    show runOps sv (step s2 _) = _
    rw [h1]; show runOps (_ ++ _) _ = _; rw [runOps_append, eS]
  have hstE : ∀ op ∈ Op.addSp N :: sv, op.straight := fun op h => by
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · rcases List.mem_append.mp h with h | h
      · exact saveCode_straight _ op h
      · exact paramsCode_straight _ _ _ _ _ op h
  have hrunE' := StepsIn.seg (R := o.In Gd) (H := noHid) (ks := ks) hPf.left hstE (s := s2) rfl hj ht (fun k _ => by
    have hW : ∀ k, 2 ≤ k → k ≤ f.frame.size → ∀ h, h - h % 2 = sp.toNat - k - (sp.toNat - k) % 2 → o.In Gd h :=
      fun k hk1 hk2 h he q w => by have := hlo h w; omega
    cases k with
    | zero => exact .refl _
    | succ k =>
      rw [List.take_succ_cons]
      show SameOut _ s2.mem (runOps _ (step s2 _)).mem
      rw [h1]
      refine spPuts_mem sv { s2 with sp := sp } (fun op h => ?_) k
      rcases List.mem_append.mp h with h | h
      · exact saveCode_put (W := o.In Gd) (sp := sp.toNat) al.saves (fun p hp => hW _ (by omega) (by have := (K.saves p hp).2.1; omega)) op h
      · exact paramsCode_put (W := o.In Gd) (sp := sp.toNat) al _ f.locals (fun i hi => hW _ (by omega) (by omega)) f.params 0 (by have := K.params; omega) op h)
  rw [hrunE] at hrunE'
  simp only at par
  generalize runOps (paramsCode al f.frame.size f.params 0) { s2 with sp := sp, mem := mS } = B at par hrunE'
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := par
  let B' : St := { B with pc := bodyAt }
  have hrunB : StepsIn (o.In Gd) noHid prog ks s B' := (run1.trans run2).trans hrunE'
  have hGdf : ∀ h, Gd h = true → h < s.sp.toNat ∨ sp.toNat ≤ h := fun h hg => (hGd h hg).imp id fun h => by omega
  have hoff : ∀ h i, i < f.locals → h - h % 2 = slotH sp i - slotH sp i % 2 → s.sp.toNat ≤ h ∧ h < sp.toNat := fun h i hi he => by
    simp only [slotH] at he; omega
  have hsave : ∀ p ∈ al.saves, ∀ h, h - h % 2 = slotH sp p.2 - slotH sp p.2 % 2 → Gd h = false ∧
      ∀ i, i < f.locals → al.home i = .frame → h - h % 2 ≠ slotH sp i - slotH sp i % 2 := fun p hp h he => by
    obtain ⟨-, k2, k3, -⟩ := K.saves p hp
    refine ⟨?_, fun i hi hr => ?_⟩
    · cases hg : Gd h with
      | false => rfl
      | true => have := hGdf h hg; have := hoff h p.2 k2 he; omega
    · rw [he]; exact slot_ne sp p.2 i (fun h => k3 (h ▸ hr)) (by omega) (by omega)
  have hFr : FrameAt Gd lim c false f.locals sp top := ⟨hfits, ⟨by omega, hl⟩, by show 274 ≤ _; omega, by omega,
    fun h hg i hi _ he => by have := hGdf h hg; have := hoff h i hi he; omega,
    fun h hg => (hGd h hg).imp (fun h => by omega) id, fun h => Bool.noConfusion h, fun l x h => hHalf (.inl ⟨l, x, h⟩)⟩
  have hBm : ∀ h, Gd h = true → B.mem h = m h := fun h hg => by
    rw [b7 h fun j hj' hr => hFr.apart h hg j hj' hr]
    exact (hlowS h (hGdf h hg)).trans (hAg h hg)
  have hA : AtH Gd c sp (Stmt.liveL c.al.dead [] 0 f.body) e m B' := ⟨b3, b2, b5.jump.trans hj, b5.trap.trans ht, fun i hi => by
      obtain ⟨k1, k2, k3, k4⟩ := K.live i hi
      have := b1 i k1
      show match al.home i with | .frame => _ | .reg r => _ | .adr a => _ | _ => False
      cases hr : al.home i with
      | frame => exact this.2.1 hr
      | reg r => exact this.1 r hr
      | adr x => exact this.2.2 x hr (k4 x hr)
      | dead =>
        have hd : al.dead.has i = true := by
          unfold Alloc.home at hr
          split at hr
          · cases hr
          · split at hr
            · assumption
            · split at hr
              · cases hr
              · split at hr <;> cases hr
        rw [hd] at k2; cases k2
      | fused =>
        unfold Alloc.home at hr
        split at hr
        · cases hr
        · split at hr
          · cases hr
          · rw [k3, if_neg Bool.false_ne_true] at hr; split at hr <;> exact Home.noConfusion hr, hBm⟩
  -- the body
  have hpn : o.full → PanAt o lim c f.locals sp := fun _ =>
    ⟨rfl, fun _ h => h.elim, by show s.sp.toNat ≤ _; omega, Nat.le_refl _, by show _ ≤ lim.toNat; omega, fun h hh i hi _ he => by
      have := hlo h hh; have := hoff h i hi he; omega⟩
  have hcr : CallRoom Gd noHid ks (fun _ => false) (fun _ => 0) lim sp f.body :=
    ⟨fun c a hm => (by cases c2 _ hm; exact ⟨by show sp.toNat + 0 ≤ _; omega, hl⟩), fun g hg => ⟨(hFk g hg).toH _, hHalf (.inr (List.ne_nil_of_mem hg))⟩⟩
  have hbody := homes_ok (P := P) (prog := prog) (ks := ks) (ar := fun _ => none) (chk := fun _ => false) (need := fun _ => 0) (ovf := o) (Gd := Gd) (c := c)
    (sp := sp) (top := top) hpn hFr (fun _ _ h => h.elim) (fun _ _ h => h.elim) K.good K.fused hsmall (fun _ _ _ h => by cases h) fuel (fun _ _ _ _ h => absurd rfl h)
    |>.2 f.body e m r e1 m1 bodyAt [] [] 0 B' hx (fun _ => trivial) K.frag K.body (fun d => by simp only [List.getD_nil]; exact Below.zero _)
    (Below.zero _) hPf.right.left rfl hcr hA
  rcases hbody with hO | ⟨T, rT, AT, KT, pT, vT⟩
  · obtain ⟨t, h1, h2, h3, h4, -⟩ := hO
    refine .inl ⟨t, (hrunB.trans h1).any, h4.elim id fun h => ?_, h2, h3⟩
    exact Bool.noConfusion (hN _ _ (h.2 0 (by simp [ovfCode])))
  obtain ⟨v, rfl⟩ := hr.resolve_left fun h => by subst h; exact vT
  -- the exit
  have hPx := hPf.right.right
  rw [← hlen0] at hPx
  have hpT : T.pc = bodyAt + (Stmt.codeHL c0 bodyAt [] f.body).length := pT
  obtain ⟨gR, eR, oR, wR⟩ := restore_ok al.saves T AT.quiet
  have hTsp : T.sp = sp := AT.sp
  have hsub : T.sp - BitVec.ofNat 32 N = s.sp := by rw [hTsp]; exact BitVec.add_sub_cancel _ _
  have hrunX := StepsIn.seg0 (R := o.In Gd) (H := noHid) (ks := ks) hPx.left (fun op h => by
      rcases List.mem_append.mp h with h | h
      · exact restoreCode_straight _ op h
      · rw [List.mem_singleton.mp h]; rfl) hpT AT.jump AT.trap (noPut_append.mpr ⟨restoreCode_no _, rfl⟩)
  have hX1 : runOps [Op.subSp N] { T with g := gR } = { T with g := gR, sp := s.sp } := by
    show step { T with g := gR } (.subSp N) = _
    have a := age_quiet { T with g := gR } AT.quiet
    have hcut : cutSp s.sp = s.sp := cutSp_of (by omega)
    simp only [step, Backend.exec, a, hsub, hcut]
  rw [runOps_append, eR, hX1] at hrunX
  have hBS : ∀ h, Gd h = false → h < sp.toNat → (∀ i, i < f.locals → al.home i = .frame → h - h % 2 ≠ slotH sp i - slotH sp i % 2) →
      T.mem h = mS h := fun h hg hh hn => (KT.mem h ⟨fun _ => id, .inl hh⟩ hg hn).trans (b7 h hn)
  have hsvW : ∀ p ∈ al.saves, readWord T.mem (slotH T.sp p.2) = s.g (gk p.1) := fun p hp => by
    have k1 := K.saves p hp
    have hw := wS p hp
    rw [hTsp]
    have e8 := gk_val k1.1
    rw [show s.g (gk p.1) = s2.g (gk p.1) from (hg28 _ (by omega)).symm, ← hw]
    have k := fun h he => hsave p hp h he
    have q := fun h he => (hoff h p.2 k1.2.1 he).2
    simp only [readWord]
    rw [hBS _ (k _ (by omega)).1 (q _ (by omega)) (k _ (by omega)).2, hBS _ (k _ (by omega)).1 (q _ (by omega)) (k _ (by omega)).2]
  have hg8 : ∀ j : G, 8 ≤ j.val → gR j = s.g j := fun j hj8 => by
    have hjk : j = gk (j.val - 8) := Fin.ext (by rw [gk_val (by have := j.isLt; omega)]; omega)
    by_cases hin : ∃ p ∈ al.saves, gk p.1 = j
    · obtain ⟨p, hp, rfl⟩ := hin
      exact wR s.g hsvW p hp
    · rw [oR j fun p hp h => hin ⟨p, hp, h⟩]
      have hno : ∀ l, al.home l ≠ .reg j := by
        rcases K.saved (j.val - 8) (by have := j.isLt; omega) with ⟨n, hn⟩ | h
        · exact absurd ⟨_, hn, hjk.symm⟩ hin
        · rw [hjk]; exact h
      rw [KT.g j (.inl hj8) hno]
      show B.g j = _
      rw [b6 j (fun h => by subst h; revert hj8; decide) hno]
      exact hg28 j hj8
  -- the return
  have hP4 := hPx.right.three
  have hTrs : T.rs = ret :: rest := (KT.rs.trans b5.rs).trans hrs
  refine .inr ⟨{ T with g := gR, sp := s.sp, pc := ret, rs := rest }, (hrunB.trans rT).mono (fun x h w => h trivial (w.imp id fun h => ⟨trivial, h⟩)) |>.trans
      ((hrunX.mono (fun x h w => h trivial (w.imp id fun h => ⟨trivial, h⟩))).trans
        (.rts3 rfl hP4.1 hP4.2.1 hP4.2.2 AT.jump AT.trap hTrs fun f' => ?_)), rfl, rfl, rfl, ?_, hg8, AT.jump, AT.trap, AT.agree, fun x hh hg => ?_⟩
  · exact run_rts prog _ _ ret f' rest rfl hP4.1 hP4.2.1 hP4.2.2 AT.quiet AT.jump AT.trap hTrs
  · refine congrArg Res.ret (Eq.symm ((oR _ fun p hp h => ?_).trans vT))
    have := congrArg Fin.val h; rw [gk_val (K.saves p hp).1] at this; have h7 : (wr 0).val = 0 := rfl; omega
  · have hs : ∀ i, i < f.locals → al.home i = .frame → x - x % 2 ≠ slotH sp i - slotH sp i % 2 := fun i hi _ he => by
      have := hoff x i hi he; omega
    exact ((KT.mem x ⟨fun _ => id, hh.imp (fun h => by show x < sp.toNat; omega) fun h => ⟨trivial, h⟩⟩ hg hs).trans (b7 x hs)).trans
      (hlowS x (hh.imp id fun h => by omega))

/-- **The function called from C returns to C**, if its frame fits below the stack limit: the result is in `g0`, the guarded region is as the MIR left it,
and all memory outside the free stack, `sp` and `g8` to `g11` are as they were. No op stores elsewhere. -/
theorem direct_ok {al : Alloc} {imm : Binary → Word → Bool} {f : Fn} {F panicAt : Nat} {kinds : List CArg} {code : List Op} {lim : Word}
    (hc : f.directOk al F kinds code = true) (hP : Placed prog 0 (directCode al imm fnAt f F panicAt kinds))
    (hN : ∀ (i : Nat) (op : Op), prog[i]? = some op → op.noPanic = true) (hsmall : prog.size < 2 ^ 32)
    (hFk : ∀ g ∈ Stmt.foreignsOfL f.body, FOk ks g)
    {Gd : Nat → Bool} (hHalf : f.OnData al → InData Gd)
    (s : St) (hpc : s.pc = 0) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hsb : spMax ≤ s.sp.toNat) (hev : s.sp.toNat % 2 = 0) (hroom : Room lim s.sp f.directSize)
    (hGd : ∀ x, Gd x = true → x < s.sp.toNat ∨ lim.toNat ≤ x)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest)
    (fuel top : Nat) (e : Nat → Word) (m : Nat → Half) (r : Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → s.mem x = m x) (he : ∀ i, i < f.params → e i = cArgValS kinds s i)
    (hx : execG Gd P fuel top f.body e m = some (r, e1, m1)) (hr : r = .abort ∨ ∃ v, r = .ret v) :
    ∃ t, StepsIn (fun x => x < s.sp.toNat ∨ lim.toNat ≤ x → Gd x = true) noHid prog ks s t ∧ t.pc = ret ∧ t.rs = rest ∧ t.sp = s.sp ∧
      r = .ret (t.g (wr 0)) ∧ (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ t.jump = none ∧ t.trap = false ∧
      (∀ x, Gd x = true → t.mem x = m1 x) ∧ ∀ x, x < s.sp.toNat ∨ lim.toNat ≤ x → Gd x = false → t.mem x = s.mem x := by
  have A := fun ov => direct_at (P := P) hc hP hN hsmall hFk hHalf ov s hpc hq hj ht hsb hev hroom hGd ret rest hrs fuel top e m r e1 m1 hAg he hx hr
  have hnone : ∀ x, prog.size ≤ x → prog[x]? = none := fun x h => Array.getElem?_eq_none h
  rcases A prog.size with ⟨t, h1, p1, _, q1⟩ | h
  · rcases A (prog.size + 1) with ⟨u, h2, p2, _, q2⟩ | h
    · have e := h1.stop_unique h2 q1 q2 (hnone _ (by omega)) (hnone _ (by omega))
      rw [e] at p1; omega
    · exact h
  · exact h

end

end Vspa.Backend.Mir
