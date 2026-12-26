/-
Nobody but `rattle_complete` and `rattle_panic` writes the reply (docs/PROOFS.md, "The two calls of the entry").

`Prg.reply_only` is `full_legs` for a program that gets a message, from the wake-up to the `done`. The premise on the program is its MIR's run with a `complete` that stores
nothing (`Mir.completeQuiet`) and a region `Gq` without the reply: the reply is no memory of the program. The routine that is called is the real one; what it writes to the reply is hidden from the MIR (`FOkH`).
`q` is the program with that `complete`; it has the same ops.
-/
import VspaModel.Pack.DataMemory
import VspaModel.Pack.FullWake

variable [Vspa.Backend.Own]

namespace Vspa.Backend
open Mir

/-- `complete` without its stores, for a reply at the byte `r` only. -/
def Mir.completeQuiet (r : Word) : Mir.Foreign :=
  { Mir.complete with sem := fun a m => ((Mir.complete.sem a m).1, []), pre := fun a _ => a.headD 0#32 = r }

/-- What the two routines may write and the MIR does not say: the reply. -/
def EntryCalls.Place.hid (l : EntryCalls.Place) (n : String) (x : Nat) : Prop := (n = completeSym ∨ n = panicSym) ∧ l.reply / 2 ≤ x ∧ x < l.reply / 2 + 6

/-- The reply as a pointer. -/
def EntryCalls.Place.ptr (l : EntryCalls.Place) : Word := BitVec.ofNat 32 l.reply

omit [Vspa.Backend.Own] in
theorem EntryCalls.Place.ptr_half {l : EntryCalls.Place} (h : l.ok = true) : l.ptr.toNat = l.reply ∧ l.reply % 4 = 0 := by
  simp only [EntryCalls.Place.ok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨_, h2⟩, _⟩, _⟩, h5⟩, _⟩ := h
  exact ⟨by unfold EntryCalls.Place.ptr; rw [BitVec.toNat_ofNat]; omega, h2⟩

/-- **The real `complete` does what `completeQuiet` says, but for the reply.** -/
theorem completeQuiet_fok {ks : List (String × (St → St))} (hks : ks.lookup completeSym = some completeEff) {l : EntryCalls.Place} (hl : l.ok = true) :
    FOkH l.hid ks (Mir.completeQuiet l.ptr) := by
  refine ⟨⟨⟨fun _ _ _ _ h => h, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ u _ _ x h => (outAt_taken (name := completeSym) (by decide) (by decide) u x h).elim⟩, fun vals hn s hp _ => ⟨completeEff, hks, ?_⟩⟩
  obtain ⟨e1, e2⟩ := EntryCalls.Place.ptr_half hl
  have hsm : l.reply / 2 + 6 ≤ 2 ^ 31 := by
    have hl := hl
    simp only [EntryCalls.Place.ok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hl; omega
  match vals, hn, hp with
  | [p, request, status, result], _, hp =>
    intro u hu har
    have hp : p = l.ptr := hp
    have har : ArgRegs [p] [request, status, result] u := har
    have h0 : (u.a 0).toNat = l.reply / 2 := by rw [show u.a 0 = p >>> 1 from har.1 0 (by simp) 0 rfl, toNat_shr1, hp, e1]
    rw [kentry_eq u hu.quiet]
    refine ⟨u.mem, fun x hx => ?_, ⟨hu.quiet, hu.sp, hu.keeps.rs, hu.mem, fun h => absurd (show false = true from h) (by decide), fun j hj => hu.g8 j hj,
      fun x hx => hu.a10 x (by omega) (a12_ne_ta x hx)⟩, rfl, rfl⟩
    have hx : ¬ (l.reply / 2 ≤ x ∧ x < l.reply / 2 + 6) := fun h => hx ⟨.inl rfl, h⟩
    show replyAfter u.mem (u.a 0).toNat _ _ _ 3 x = u.mem x
    rw [h0]
    show writeWord (writeWord (writeWord u.mem _ _) _ _) _ _ x = _
    rw [writeWord_other _ _ _ _ (by omega), writeWord_other _ _ _ _ (by omega), writeWord_other _ _ _ _ (by omega)]

mutual
/-- A statement with `completeQuiet` for `complete`. -/
def Mir.Stmt.quiet (r : Word) : Mir.Stmt → Mir.Stmt
  | .call l (.foreign g) args => .call l (.foreign (if g.sym == completeSym then Mir.completeQuiet r else g)) args
  | .cond o a b => .cond o (Mir.Stmt.quietL r a) (Mir.Stmt.quietL r b)
  | .block b => .block (Mir.Stmt.quietL r b)
  | .loop b => .loop (Mir.Stmt.quietL r b)
  | s => s
def Mir.Stmt.quietL (r : Word) : List Mir.Stmt → List Mir.Stmt
  | [] => []
  | s :: t => s.quiet r :: Mir.Stmt.quietL r t
end

/-- A program with `completeQuiet` for `complete`. -/
def quietP (r : Word) (P : Program) : Program := P.map fun f => { f with body := Mir.Stmt.quietL r f.body }

end Vspa.Backend

namespace Vspa.Pack.FullRun
open Vspa.Backend Vspa.Backend.FullStep Vspa.Backend.Mir Vspa.Pack.ScalarSim Vspa.Pack.PackedMachine
open Vspa.Machine.Full (halfAt)

omit [Vspa.Backend.Own] in
/-- `Through.lift` for a run that has not returned yet. -/
theorem Through.lift_open {P : Vspa.Machine.Full.Prog} {V : FSt → Prop} (i pc : Nat) (R : List (Nat × Nat)) (b : Nat) {F F' : FSt} (h : Through P V F F')
    (h0 : F.halted = false) (hb : F.below = R.length + 1 + b) (hh : F'.halted = false) :
    Through P (fun X => ∃ Y, V Y ∧ X = FullRun.lift ((i, pc) :: R) b Y) (FullRun.lift ((i, pc) :: R) b F) (FullRun.lift ((i, pc) :: R) b F') := by
  induction h with
  | refl F => exact .refl _
  | @step F F1 F' v g r ih =>
    obtain ⟨a1, -, a3, -⟩ := step_lift P i pc R b hb h0 g.2.2
    have h1 : F1.halted = false := by
      cases r with
      | refl => exact hh
      | step _ g' _ => exact g'.1
    exact .step ⟨F, v, rfl⟩ ⟨h0, g.2.1, a3 h1⟩ (ih h1 (a1.trans hb) hh)

omit [Vspa.Backend.Own] in
/-- **A run from call to call within a larger run**, as `Through.lift`. -/
theorem Legs.lift {P : Vspa.Machine.Full.Prog} {V : ((Nat → Half) → Prop) → FSt → Prop} {T : Txt} {L : List Aux} {base : List Nat} {R : Nat → Prop} {Q : String → Nat → Prop}
    (i pc : Nat) (S : List (Nat × Nat)) (b : Nat) (hbase : base.length = S.length + 1 + b) {F X : FSt} (h : Legs P V id T L base R Q F X) :
    F.halted = false → F.below = base.length → WinF F → X.halted = true → X.m.loops = [] →
    Legs P (fun W X => ∃ Y, V W Y ∧ X = FullRun.lift ((i, pc) :: S) b Y) (FullRun.lift ((i, pc) :: S) b) T L base R Q (FullRun.lift ((i, pc) :: S) b F) (back i pc S b X) ∧ WinF X := by
  induction h with
  | last h m =>
    intro h1 h2 h3 h4 h5
    obtain ⟨g, w⟩ := h.lift i pc S b h1 (h2.trans hbase) h4 h5 h3
    exact ⟨.last g m, w⟩
  | @call F E B X a ha u j h m e p w d y ag r ih =>
    intro h1 h2 _ h4 h5
    obtain ⟨r', w'⟩ := ih ag.halted ag.below (fun x y w e => by have := ag.flagsP.symm.trans e; cases this) h4 h5
    exact ⟨.call (E := E) (B := B) a ha u j (h.lift_open i pc S b h1 (h2.trans hbase) e.halted) m e p
      ((w.lift_open i pc S b e.halted (e.below.trans hbase) ag.halted).mono fun X ⟨Y, ⟨Z, v, e1⟩, e2⟩ => ⟨Z, v, by rw [e2, e1]; rfl⟩) d y ag r', w'⟩

omit [Vspa.Backend.Own] in
theorem Legs.mono {P : Vspa.Machine.Full.Prog} {V V' : ((Nat → Half) → Prop) → FSt → Prop} {o : FSt → FSt} {T : Txt} {L : List Aux} {base : List Nat} {R : Nat → Prop}
    {Q : String → Nat → Prop} (hV : ∀ W X, V W X → V' W X) {F X : FSt} (h : Legs P V o T L base R Q F X) : Legs P V' o T L base R Q F X := by
  induction h with
  | last h m => exact .last (h.mono (hV _)) m
  | call a ha u j h m e p w d y ag _ ih => exact .call a ha u j (h.mono (hV _)) m e p w d y ag ih

omit [Vspa.Backend.Own] in
/-- **Every state on such a run**: it comes after the end; or it is in a stretch, and memory outside `R` is that of the start `F`, or what the routine left that was called last; or
it is in a routine, entered at `E`. -/
theorem Legs.all {P : Vspa.Machine.Full.Prog} {V : ((Nat → Half) → Prop) → FSt → Prop} {o : FSt → FSt} {T : Txt} {L : List Aux} {base : List Nat} {R : Nat → Prop}
    {Q : String → Nat → Prop} {F X : FSt} (h : Legs P V o T L base R Q F X) : ∀ {Y : FSt}, Reach P F Y → Reach P X Y ∨ V (SameOut R (halfAt F.m)) Y ∨
      ∃ a ∈ L, ∃ E u i, Reach P F (o E) ∧ Entry (T := T) a.sg 0 base E u i ∧ Reach P (o E) Y ∧ (V (SameOut R (a.eff u).mem) Y ∨ ∃ Z, a.way u Z ∧ Y = o Z) := by
  induction h with
  | last h => exact fun r => (h.all r).symm.imp id .inl
  | @call F E B X a ha u j h m e p w d y ag _ ih =>
    intro Y r
    rcases h.all r with v | r
    · exact .inr (.inl v)
    rcases w.all r with ⟨Z, v, eZ⟩ | r'
    · exact .inr (.inr ⟨a, ha, E, u, j, h.reach, e, r, .inr ⟨Z, v.1, eZ⟩⟩)
    rcases ih r' with q | q | ⟨a', ha', E', u', j', q1, q2, q3, q4⟩
    · exact .inl q
    · exact .inr (.inr ⟨a, ha, E, u, j, h.reach, e, r, .inl (d ▸ q)⟩)
    · exact .inr (.inr ⟨a', ha', E', u', j', h.reach.trans (w.reach.trans q1), q2, q3, q4⟩)

theorem complete_quiet {q : EntryCalls.Place} (hq : q.ok = true) (e : Ker × Backend.St → Backend.St) :
    FOkH q.hid (auxKs (messageAux q) (ksOf e)) (Mir.completeQuiet q.ptr) := completeQuiet_fok rfl hq

end Vspa.Pack.FullRun

namespace Vspa.Pack.ProgPacked
open Vspa.Backend Vspa.Backend.Mir Vspa.Backend.FullStep Vspa.Pack.BlockRun Vspa.Pack.BlockCheck Vspa.Pack.PackedMachine Vspa.Pack.ScalarSim
  Vspa.Pack.FullRun Vspa.Pack.MemRun
open Vspa.Machine.Full (halfAt)

/-- `FAll` for `FOkH`. -/
def FAllH (H : String → Nat → Prop) (ks : List (String × (Backend.St → Backend.St))) : List Foreign → Prop
  | [] => True
  | g :: l => FOkH H ks g ∧ FAllH H ks l

/-- `foreigns_of` for `ForeignsOkH`. -/
theorem foreigns_ofH {H : String → Nat → Prop} {ks : List (String × (Backend.St → Backend.St))} {P : Program} {l : List Foreign}
    (hl : foreigns P = l) (h : FAllH H ks l) : ForeignsOkH H ks P := by
  have mem : ∀ {l : List Foreign}, FAllH H ks l → ∀ g ∈ l, FOkH H ks g := by
    intro l; induction l with
    | nil => exact fun _ _ h => nomatch h
    | cons a l ih => exact fun h g hg => (List.mem_cons.mp hg).elim (fun e => e ▸ h.1) (ih h.2 g)
  exact fun f hf g hg => mem h g (hl ▸ List.mem_flatMap.mpr ⟨f, hf, hg⟩)

namespace Prg

/-- **Only `rattle_complete` and `rattle_panic` write the reply**, from the wake-up to the `done`, bundle by bundle (`Legs`). From the wake-up to the first call of one of the two, and from
the return of each to the next call or to the `done`, memory outside the stack and `Gq` stays as it is before every bundle: in the stub, in the program's own text and in the
kernels. With `Gq` a region of the program without the reply (`hV`): before the first call the reply is as the M4 left it, and after a call as the routine left it. -/
theorem reply_only {p q : Prg} {P : Program} {cs : Packing} {lim base : Word} (hcs : p.packOk cs lim = true) (hopF : q.opsF lim = p.opsF lim)
    (hok : q.ok lim = true) (hh : q.homed = true) (hco : q.callOk = true) (hkd : q.kinds = []) (hlow : lim.toNat + 73 < 2 ^ 19) (hfr : q.frames ≤ lim.toNat)
    (hb : spMax ≤ base.toNat) (hbl : base.toNat ≤ lim.toNat) (hbe : base.toNat % 2 = 0) {l : EntryCalls.Place} (hl : l.ok = true)
    (hFk : ∀ e : Ker × Backend.St → Backend.St, (∀ c, CallPreM c → CallOk c.1 c.2 (e c)) → ForeignsOkH l.hid (auxKs (messageAux l) (ksOf e)) q.fns)
    (Gq : Nat → Bool) (hD : InDataMemory Gq lim) (hP : Carries Gq P q.fns) {N : Nat} (hN : (p.ops lim).length = N)
    {kers : List Ker} {sg : Vspa.Machine.Full.Seg} (hT : textOkL (pbOf (p.blks cs lim)) N kers [panicSym, completeSym] sg = true) (I : Image)
    (hV : ∀ x, l.reply / 2 ≤ x → x < l.reply / 2 + 6 → (x < base.toNat ∨ lim.toNat + stackReserve ≤ x) ∧ Gq x = false)
    (hGd : ∀ x, Gq x = true → x < base.toNat ∨ lim.toNat ≤ x ∨ q.InArr base x)
    (F : FSt) (h : Awake (stubAt kers) F)
    (fuel : Nat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gq x = true → halfAt F.m x = m x)
    (hx : execG Gq P fuel (2 * (q.spAt base).toNat) [.call 0 (.fn q.entry.name) []] e m = some (r, e1, m1)) :
    let T := txtOf (pbOf (p.blks cs lim)) N sg I kers ((messageAux l).map (·.sg) ++ [stubSeg base])
    let bs := N :: List.replicate F.below N
    let o := lift [(stubAt kers, 10)] F.below
    ∃ F', F'.asleep = true ∧
      Legs (messageProg sg I kers l base) (fun W X => W (halfAt X.m)) o T (messageAux l) bs (Wr lim base.toNat Gq fun _ => False) l.hid F F' := by
  intro T bs o
  have hGt := fun (_ : q.onData = true) => hD.small
  obtain ⟨hck, hop, hPK, h0, -⟩ := packOk_spec hcs
  have hsz : (opsOf (p.blks cs lim)).toArray.size = N := by rw [hop, List.size_toArray, opsF_length]; exact hN
  have hqN : (q.ops lim).length = N := by rw [← opsF_length, hopF, opsF_length]; exact hN
  obtain ⟨Fc, g1, hc, hw, c1, c2, c3, c4, c5⟩ := stub_ok (stub_at sg I kers l base) (by omega) h
  have hmF : halfAt Fc.m = halfAt F.m := halfAt_mem c3
  have hmS : (scalarOf N Fc).mem = halfAt F.m := by rw [← hmF]; funext x; exact (halfAt_eq (scalarOf_match hc N).regs x).symm
  have hsp : (scalarOf N Fc).sp = base := c2
  have hrs : (scalarOf N Fc).rs = N :: List.replicate (Fc.below - 1) N := by
    show List.replicate Fc.below N = _
    rw [← List.replicate_succ, Nat.sub_add_cancel hc.below]
  have hb1 : Fc.below - 1 = F.below := by rw [c1]; rfl
  have hcall : q.callOf (scalarOf N Fc) = [.call 0 (.fn q.entry.name) []] := by unfold callOf; rw [hkd]; rfl
  obtain ⟨f, ea, r1, e2, m0, m2, he, hm0, hbd, hm2, hr, d1, d2⟩ := body_of_source (ok_P hok) hh hco (by omega) Gq hP (scalarOf N Fc) (by rw [hsp]; exact hbl)
    (by rw [hsp]; exact hGd) fuel e m r e1 m1 (by rw [hmS]; exact hAg) (by rw [hsp, hcall]; exact hx)
  have hT' := (Bool.and_eq_true _ _ ▸ hT : _ ∧ _).1
  have hout : ∀ x, (opsOf (p.blks cs lim)).toArray[x]? = none → (pbOf (p.blks cs lim)).bundle x = none := fun x => pbOf_out hck
  have hNn : ∀ x, N ≤ x → (pbOf (p.blks cs lim)).bundle x = none := fun x hx => hout x (Array.getElem?_eq_none (by omega))
  have hmem : ∀ x ∈ N :: List.replicate (Fc.below - 1) N, x = N := by
    intro x hx; rcases List.mem_cons.mp hx with e | e
    · exact e
    · exact List.eq_of_mem_replicate e
  obtain ⟨a0, w0⟩ := called_at hT' I ((messageAux l).map (·.sg) ++ [stubSeg base]) Fc hc
  have eF : ({ Fc with seg := 0, m := { Fc.m with pc := 0 } } : FSt) = Fc := by
    obtain ⟨m, sg', sp, fl, fp, rs, b, j, g, o, out, hh⟩ := Fc
    have h1 : sg' = 0 := c4
    have h2 : m.pc = 0 := c5
    subst h1
    show (⟨{ m with pc := 0 }, 0, sp, fl, fp, rs, b, j, g, o, out, hh⟩ : FSt) = _
    rw [← h2]
  rw [eF] at a0 w0
  have hker : ∀ a ∈ messageAux l, ∀ k : Ker, k.sym ≠ a.sym := fun a ha => ((messageAux_ok l).ok a ha).ker
  obtain ⟨t, F1, r', f, -⟩ := full_legs (segsOf (p.blks cs lim)) hPK hout (MemRun.memOk_of_check hck) I (textOk_img hT' hNn I _) (messageAux_ok l) (textOkL_linked hT I [stubSeg base])
    (scalarOf N Fc) Fc N (List.replicate (Fc.below - 1) N) 0 a0 w0 (bd_of_isStart hck h0) ⟨rfl, rfl⟩
    (fun x hx => by rw [hmem x hx]; exact .inl (Array.getElem?_eq_none (by omega))) (hNn N (Nat.le_refl _))
    (by have := hc.below; have := hc.depth; simp; omega)
    (fun t => t.rs = List.replicate (Fc.below - 1) N) (fun _ h => h) (R := Wr lim base.toNat Gq fun _ => False) (Q := l.hid)
    (fun k x h => h.1.elim (hker completeAux (by simp [messageAux]) k) (hker (replyAux l) (by simp [messageAux]) k))
    (fun eff heff => by
      have hpv : ∀ x, panicVars l x → l.reply / 2 ≤ x ∧ x < l.reply / 2 + 6 := by
        intro x h1
        unfold panicVars at h1
        have hsm : l.reply / 2 + 6 ≤ 2 ^ 31 := by
          have hl := hl
          simp only [EntryCalls.Place.ok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hl; omega
        have := EntryCalls.Place.ptr_half hl
        have eR : (repAt l).toNat = l.reply / 2 := by
          have := l.ptr.isLt
          unfold repAt; rw [BitVec.toNat_ofNat]; omega
        omega
      have hs := homesSp_bounds (keptOf_ok q.als) base (by omega)
      obtain ⟨t, W', b1, b2, b3, b4, b5, b6, b7, b8⟩ := steps_totalH hok hh (by omega) hfr (hFk eff heff) _ hGt
        (show (auxKs (messageAux l) (ksOf eff)).lookup panicSym = some (panicEff l) from rfl) (panicReply_ok l) (by decide)
        (Vw := fun _ => False) (fun x h => .inr ⟨.inr rfl, hpv x h⟩) (scalarOf N Fc) rfl ⟨rfl, rfl⟩ rfl rfl
        (fun x h => by
          rw [hsp]
          have hs2 : (q.spAt base).toNat ≤ base.toNat + 73 := hs.2.1
          have hres : stackReserve = 256 := rfl
          exact (hV x (hpv x h).1 (hpv x h).2).1.imp id fun h => by omega)
        N _ hrs (Nat.le_of_eq hqN) (by rw [hsp]; exact hb) (by rw [hsp]; exact hbl) (by rw [hsp]; omega) (by rw [hsp]; exact hbe)
        (by rw [hkd]; exact Nat.zero_le _) d1 (Go := Gq) (fun _ => bodyG_of) d2 f _ (fun _ => rfl) ea m0 r1 e2 m2 hm0 he hbd
        (hr.imp id fun ⟨v, q, _⟩ => ⟨v, q⟩)
        (fun n x h => by rw [hsp]; exact ⟨(hV x h.2.1 h.2.2).1.imp id fun h => Nat.le_trans (Nat.le_add_right _ _) h, (hV x h.2.1 h.2.2).2⟩)
      have b1 := b1.mono (Wr.toV (b8.imp (fun h => h.1) fun h => h.1))
      rw [hsp] at b1
      exact ⟨t, by rw [hop, ← hopF]; exact b1,
        ⟨b7, by rw [hop, b2]; exact Array.getElem?_eq_none (by rw [List.size_toArray, opsF_length]; omega)⟩, b3⟩)
  rw [hb1] at r' f
  obtain ⟨g3, hw1⟩ := r'.lift (stubAt kers) 10 [] F.below (by simp; omega) hc.halted (by rw [c1]; simp) hw f.halted f.core.loops
  obtain ⟨F', g4, s1, -, s3, -, -⟩ := done_ok (stub_at sg I kers l base) f hw1 h.below
  let V' : ((Nat → Half) → Prop) → FSt → Prop := fun W X => W (halfAt X.m)
  let R : Nat → Prop := Wr lim base.toNat Gq fun _ => False
  have hV' : ∀ {W W' : (Nat → Half) → Prop} {X}, (∀ m, W m → W' m) → V' W X → V' W' X :=
    fun h v => h _ v
  have z1 := g3.mono (V' := V') fun W X ⟨Y, v, e⟩ => by subst e; exact v.mem
  have s3 : F'.m.dmem = (back (stubAt kers) 10 [] F.below F1).m.dmem := s3
  generalize back (stubAt kers) 10 [] F.below F1 = Z at z1 g4 s3
  have z2 : SameOut R (halfAt Z.m) (halfAt F'.m) := .of_eq (halfAt_mem s3)
  have z3 : Through (messageProg sg I kers l base) (V' (SameOut R (halfAt Z.m))) Z F' := .step (show SameOut R _ _ from .refl _) g4 (.refl _)
  have z4 := Legs.post (V := V') hV' z1 z3 z2
  have z5 : Through (messageProg sg I kers l base) (V' (SameOut R (halfAt F.m))) F (o Fc) := g1.mono fun X h => show SameOut R _ _ from .of_eq (halfAt_mem h.1)
  exact ⟨F', s1, .pre (V := V') hV' z5 (.of_eq hmF) z4⟩

end Prg

end Vspa.Pack.ProgPacked
