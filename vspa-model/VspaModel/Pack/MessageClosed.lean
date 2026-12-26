/-
The end statement for a program that gets a message (docs/PROOFS.md, "The message program, closed").

`Answers` is what the proof about the Rattle source has to give: for **every** routine `c` in the place of `complete` that writes only in a set `C`, the program runs to
its end, and what `c` got is what the contract allows (`After`). `Prg.message_closed` makes of it what the M4 finds when the core sleeps again, and
`Answers.quiet` the premise of `Prg.reply_only`.
-/
import VspaModel.Pack.DataMemory
import VspaModel.Pack.AnswerFirst

variable [Vspa.Backend.Own]

namespace Vspa.Backend
open Mir

namespace EntryCalls.Place

/-- The half-words of the message. -/
def inMsg (q : EntryCalls.Place) (x : Nat) : Bool := decide (q.message / 2 ≤ x ∧ x < q.message / 2 + (q.size + 1) / 2)
/-- The six half-words of the reply. -/
def inRep (q : EntryCalls.Place) (x : Nat) : Bool := decide (q.reply / 2 ≤ x ∧ x < q.reply / 2 + 6)

omit [Vspa.Backend.Own] in
theorem ok_spec {q : EntryCalls.Place} (h : q.ok = true) :
    q.message % 128 = 0 ∧ q.reply % 4 = 0 ∧ 0 < q.size ∧ q.message + q.size ≤ 2 ^ 31 ∧ q.reply + 12 ≤ 2 ^ 31 ∧
      (q.message + q.size ≤ q.reply ∨ q.reply + 12 ≤ q.message) := by
  simp only [EntryCalls.Place.ok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩ := h
  exact ⟨w1, w2, w3, w4, w5, w6⟩

omit [Vspa.Backend.Own] in
theorem apart {q : EntryCalls.Place} (h : q.ok = true) {x : Nat} (hx : q.inMsg x = true) : q.inRep x = false := by
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := ok_spec h
  simp only [inMsg, decide_eq_true_eq] at hx
  simp only [inRep, decide_eq_false_iff_not]
  omega

end EntryCalls.Place

/-- A routine that may stand in the place of `complete`: called in the same way, with the reply `q` at least, reads no memory, answers nothing. -/
structure LikeComplete (q : EntryCalls.Place) (c : Mir.Foreign) : Prop where
  sym : c.sym = completeSym
  kinds : c.kinds = Mir.complete.kinds
  result : c.result = false
  pre : ∀ a m, a.headD 0#32 = q.ptr → Mir.complete.pre a m → c.pre a m
  reads : c.reads = Mir.complete.reads

omit [Vspa.Backend.Own] in
theorem like_complete (q : EntryCalls.Place) : LikeComplete q Mir.complete := ⟨rfl, rfl, rfl, fun _ _ _ h => h, rfl⟩
omit [Vspa.Backend.Own] in
theorem like_quiet (q : EntryCalls.Place) : LikeComplete q (Mir.completeQuiet q.ptr) := ⟨rfl, rfl, rfl, fun _ _ h _ => h, rfl⟩

mutual
/-- A statement with the routine `c` for `complete`. -/
def Mir.Stmt.put (c : Mir.Foreign) : Mir.Stmt → Mir.Stmt
  | .call l (.foreign g) args => .call l (.foreign (if g.sym == completeSym then c else g)) args
  | .cond o a b => .cond o (Mir.Stmt.putL c a) (Mir.Stmt.putL c b)
  | .block b => .block (Mir.Stmt.putL c b)
  | .loop b => .loop (Mir.Stmt.putL c b)
  | s => s
def Mir.Stmt.putL (c : Mir.Foreign) : List Mir.Stmt → List Mir.Stmt
  | [] => []
  | s :: r => s.put c :: Mir.Stmt.putL c r
end

/-- A program with the routine `c` for `complete`. -/
def putC (P : Program) (c : Mir.Foreign) : Program := P.map fun f => { f with body := Mir.Stmt.putL c f.body }

/-- **What the source's proof gives for one message**, the one in `m`. `Q c` is the program with the routine `c` for `complete`; `top` is the stack, in bytes.
For every such `c` that writes in `C` only, and every guard `G` with the message and `C`: the program returns 0, and its last act was the call of `c` with the message's first
word as the request and a status that `After` allows with the message as it then is. -/
def Answers (Q : Mir.Foreign → Program) (name : String) (q : EntryCalls.Place) (top : Nat) (e : Nat → Word) (m : Nat → Half)
    (After : Word → (Nat → Half) → Prop) : Prop :=
  ∀ c : Mir.Foreign, LikeComplete q c → ∀ C : Nat → Bool, (∀ args m' w, args.headD 0#32 = BitVec.ofNat 32 q.reply → w ∈ (c.sem args m').2 → C w.1 = true) →
    (∀ x, C x = true → q.inRep x = true) → ∀ G : Nat → Bool, (∀ x, q.inMsg x = true → G x = true) → (∀ x, C x = true → G x = true) →
    ∃ fuel e1 mm status, After status mm ∧ e1 0 = 0#32 ∧
      execG G (Q c) fuel top [.call 0 (.fn name) []] e m =
        some (.done, e1, applyWrites mm (c.sem [BitVec.ofNat 32 q.reply, readWord m (q.message / 2), status, 0#32] mm).2)

omit [Vspa.Backend.Own] in
/-- What `complete` leaves at the reply. -/
theorem complete_reply {q : EntryCalls.Place} (hq : q.ok = true) (m : Nat → Half) (request status result : Word) :
    let m' := applyWrites m (Mir.complete.sem [BitVec.ofNat 32 q.reply, request, status, result] m).2
    readWord m' (q.reply / 2) = result ∧ readWord m' (q.reply / 2 + 2) = status ∧ readWord m' (q.reply / 2 + 4) = request ∧
      ∀ x, q.inRep x = false → m' x = m x := by
  obtain ⟨-, w2, -, -, w5, -⟩ := EntryCalls.Place.ok_spec hq
  have h : (BitVec.ofNat 32 q.reply).toNat / 2 = q.reply / 2 := by rw [BitVec.toNat_ofNat]; omega
  have e : applyWrites m (Mir.complete.sem [BitVec.ofNat 32 q.reply, request, status, result] m).2 =
      writeWord (writeWord (writeWord m (q.reply / 2) result) (q.reply / 2 + 2) status) (q.reply / 2 + 4) request := by
    have r0 : (q.reply / 2 + 0) % 2 ^ 31 = q.reply / 2 := Nat.mod_eq_of_lt (by omega)
    have r2 : (q.reply / 2 + 2) % 2 ^ 31 = q.reply / 2 + 2 := Nat.mod_eq_of_lt (by omega)
    have r4 : (q.reply / 2 + 4) % 2 ^ 31 = q.reply / 2 + 4 := Nat.mod_eq_of_lt (by omega)
    rw [complete_writes, h]; simp only [replyAfter, r0, r2, r4]
  intro m'
  show readWord m' _ = _ ∧ _
  rw [show m' = _ from e]
  refine ⟨?_, ?_, readWord_writeWord _ _ _, fun x hx => ?_⟩
  · rw [readWord_writeWord_ne _ _ _ _ (by omega), readWord_writeWord_ne _ _ _ _ (by omega), readWord_writeWord]
  · rw [readWord_writeWord_ne _ _ _ _ (by omega), readWord_writeWord]
  · simp only [EntryCalls.Place.inRep, decide_eq_false_iff_not] at hx
    rw [writeWord_other _ _ _ _ (by omega), writeWord_other _ _ _ _ (by omega), writeWord_other _ _ _ _ (by omega)]

omit [Vspa.Backend.Own] in
theorem complete_in {q : EntryCalls.Place} (hq : q.ok = true) (args : List Word) (m : Nat → Half) (w : Nat × Half) (ha : args.headD 0#32 = BitVec.ofNat 32 q.reply)
    (hw : w ∈ (Mir.complete.sem args m).2) : q.inRep w.1 = true := by
  obtain ⟨-, w2, -, -, w5, -⟩ := EntryCalls.Place.ok_spec hq
  have h : (args.headD 0#32).toNat / 2 = q.reply / 2 := by rw [ha, BitVec.toNat_ofNat]; omega
  simp only [Mir.complete, wordWrites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, h] at hw
  simp only [EntryCalls.Place.inRep, decide_eq_true_eq]
  rcases hw with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;> dsimp only <;> omega

omit [Vspa.Backend.Own] in
/-- **The premise of `Prg.reply_only`**: the run with a `complete` that stores nothing, on the message alone. -/
theorem Answers.quiet {Q : Mir.Foreign → Program} {name : String} {q : EntryCalls.Place} {top : Nat} {e : Nat → Word} {m : Nat → Half}
    {After : Word → (Nat → Half) → Prop} (h : Answers Q name q top e m After) :
    ∃ fuel e1 m1, execG q.inMsg (Q (Mir.completeQuiet q.ptr)) fuel top [.call 0 (.fn name) []] e m = some (.done, e1, m1) := by
  obtain ⟨fuel, e1, mm, status, -, -, hx⟩ := h (Mir.completeQuiet q.ptr) (like_quiet q) (fun _ => false) (fun _ _ w _ hw => absurd hw List.not_mem_nil) (fun _ h => by cases h) q.inMsg
    (fun _ h => h) (fun _ h => by cases h)
  exact ⟨fuel, e1, _, hx⟩

omit [Vspa.Backend.Own] in
/-- **The premise of `Prg.wake_full`**: the run with `complete`, on the message and the reply, and what is then at the reply. -/
theorem Answers.told {Q : Mir.Foreign → Program} {name : String} {q : EntryCalls.Place} (hq : q.ok = true) {top : Nat} {e : Nat → Word} {m : Nat → Half}
    {After : Word → (Nat → Half) → Prop} (h : Answers Q name q top e m After) :
    ∃ fuel e1 mm status m1, After status mm ∧ e1 0 = 0#32 ∧
      execG (fun x => q.inMsg x || q.inRep x) (Q Mir.complete) fuel top [.call 0 (.fn name) []] e m = some (.done, e1, m1) ∧
      readWord m1 (q.reply / 2) = 0#32 ∧ readWord m1 (q.reply / 2 + 2) = status ∧ readWord m1 (q.reply / 2 + 4) = readWord m (q.message / 2) ∧
      ∀ x, q.inMsg x = true → m1 x = mm x := by
  obtain ⟨fuel, e1, mm, status, ha, h0, hx⟩ := h Mir.complete (like_complete q) q.inRep (complete_in hq) (fun _ h => h) (fun x => q.inMsg x || q.inRep x)
    (fun _ h => by rw [h]; rfl) (fun _ h => by rw [h, Bool.or_true])
  obtain ⟨a, b, c, d⟩ := complete_reply hq mm (readWord m (q.message / 2)) status 0#32
  exact ⟨fuel, e1, mm, status, _, ha, h0, hx, a, b, c, fun x hm => d x (EntryCalls.Place.apart hq hm)⟩

end Vspa.Backend

namespace Vspa.Pack.ProgPacked
open Vspa.Backend Vspa.Backend.Mir Vspa.Backend.FullStep Vspa.Pack.BlockRun Vspa.Pack.BlockCheck Vspa.Pack.PackedMachine
  Vspa.Pack.FullRun
open Vspa.Machine.Full (halfAt)

/-- For a message and a reply at fixed addresses, by evaluation. -/
theorem InDataMemory.place {q : EntryCalls.Place} {lim : Word} (hm : q.message + q.size ≤ 2 * Target.dataHalves)
    (hr : q.reply + 12 ≤ 2 * Target.dataHalves) (hs : lim.toNat + Prg.stackReserve ≤ Target.dataHalves) :
    InDataMemory (fun x => q.inMsg x || q.inRep x) lim where
  region x h := by
    simp only [EntryCalls.Place.inMsg, EntryCalls.Place.inRep, Bool.or_eq_true, decide_eq_true_eq] at h; omega
  stack := hs

namespace Prg
variable {p : Prg}

/-- **What the M4 finds.** The core is woken with a message in memory, and the source's proof holds for that message (`hA`). Then the core goes to sleep again, with
`result` 0, a `status` that the contract allows for the message as it now is, and the message's first word as `answer`. All other memory outside the stack is as it was, and the core
is ready for the next message.

Premises beside those of `wake_full`: room on the stack for the program's need, no function that checks its own frame, and message and reply outside the stack. `After` may look at the message's half-words only (`hAf`). -/
theorem message_closed {Q : Mir.Foreign → Program} {P : Program} (hQ : Q Mir.complete = P) {cs : Packing} {lim base : Word} (hok : p.ok lim = true) (hh : p.homed = true)
    (hcs : p.packOk cs lim = true) (hco : p.callOk = true) (hkd : p.kinds = []) (hlow : lim.toNat + 73 < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    (hb : spMax ≤ base.toNat) (hbl : base.toNat ≤ lim.toNat) (hbe : base.toNat % 2 = 0) {q : EntryCalls.Place} (hq : q.ok = true)
    (hFk : ∀ e : Ker × Backend.St → Backend.St, (∀ c, CallPreM c → CallOk c.1 c.2 (e c)) → ForeignsOk (auxKs (messageAux q) (ksOf e)) p.fns)
    (hD : InDataMemory (fun x => q.inMsg x || q.inRep x) lim) (hP : Carries (fun x => q.inMsg x || q.inRep x) P p.fns) {N : Nat} (hN : (p.ops lim).length = N)
    {kers : List Ker} {sg : Vspa.Machine.Full.Seg} (hT : textOkL (pbOf (p.blks cs lim)) N kers [panicSym, completeSym] sg = true) (I : Image)
    {name : String} (hn : sg.p.labels.lookup name = some 0)
    (hchk : p.chk = []) (hroom : Room lim (p.spAt base) p.needE)
    (hout : ∀ x, (q.inMsg x || q.inRep x) = true → x < base.toNat ∨ lim.toNat ≤ x)
    (F : FSt) (h : Awake (stubAt kers) F) {After : Word → (Nat → Half) → Prop}
    (hAf : ∀ s m m', (∀ x, q.inMsg x = true → m x = m' x) → After s m → After s m')
    (e : Nat → Word) (hA : Answers Q p.entry.name q (2 * (p.spAt base).toNat) e (halfAt F.m) After) :
    ∃ F' n, (∀ fuel, n ≤ fuel → Vspa.Machine.Full.runFuel (messageProg sg I kers q base) fuel F = .ok F' ∧
        Vspa.Machine.Full.runFuelN Target.addrBits (messageProg sg I kers q base) fuel F = .ok F') ∧
      F'.asleep = true ∧ F'.sp = base ∧ Awake (stubAt kers) (Vspa.Pack.FullRun.wakeUp (stubAt kers) F') ∧
      (∃ status, After status (halfAt F'.m) ∧ readWord (halfAt F'.m) (q.reply / 2) = 0#32 ∧ readWord (halfAt F'.m) (q.reply / 2 + 2) = status ∧
        readWord (halfAt F'.m) (q.reply / 2 + 4) = readWord (halfAt F.m) (q.message / 2)) ∧
      ∀ x, x < base.toNat ∨ lim.toNat + stackReserve ≤ x → q.inMsg x = false → q.inRep x = false → halfAt F'.m x = halfAt F.m x := by
  subst hQ
  obtain ⟨-, w2, -, w4, w5, -⟩ := EntryCalls.Place.ok_spec hq
  have eR : (repAt q).toNat = q.reply / 2 := by unfold repAt; rw [BitVec.toNat_ofNat]; omega
  have hpv : ∀ x, panicVars q x → q.inRep x = true := fun x hx => by
    unfold panicVars at hx; rw [eR] at hx
    simp only [EntryCalls.Place.inRep, decide_eq_true_eq]; omega
  obtain ⟨fuel, e1, mm, status, m1, ha, -, hx, r1, r2, r3, r4⟩ := hA.told hq
  obtain ⟨F', n, h1, h2, h3, -⟩ := wake_ends hok hh hcs hco hkd hlow hfr hb hbl hbe hq hFk (fun x => q.inMsg x || q.inRep x)
    (fun _ => hD.small)
    hP hN hT I hn (fun x hx => (hout x (by rw [hpv x hx, Bool.or_true])).imp id fun h => Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hroom.1) h)
    (fun x hx => (hout x hx).imp id .inl) F h fuel e _ _ e1 m1 (fun _ _ => rfl) hx
  have h3 := h3 rfl hchk hroom
  have rep : ∀ k, k ≤ 4 → k % 2 = 0 → readWord (halfAt F'.m) (q.reply / 2 + k) = readWord m1 (q.reply / 2 + k) := fun k hk he =>
    readWord_congr _ _ _ (by omega)
      (h3 _ (by rw [show q.inRep (q.reply / 2 + k) = true by simp only [EntryCalls.Place.inRep, decide_eq_true_eq]; omega, Bool.or_true]))
      (h3 _ (by rw [show q.inRep (q.reply / 2 + k + 1) = true by simp only [EntryCalls.Place.inRep, decide_eq_true_eq]; omega, Bool.or_true]))
  refine ⟨F', n, h1, h2.asleep, h2.sp, h2.again, ⟨status, hAf _ _ _ (fun x hm => ?_) ha, (rep 0 (by omega) rfl).trans r1, (rep 2 (by omega) rfl).trans r2,
    (rep 4 (by omega) rfl).trans r3⟩, fun x hx hm hr => ?_⟩
  · rw [h3 x (by simp only [hm, Bool.true_or]), r4 x hm]
  · exact h2.mem x hx (by simp only [hm, hr, Bool.or_false]) fun hv => by rw [hpv x hv] at hr; cases hr

end Prg

end Vspa.Pack.ProgPacked
