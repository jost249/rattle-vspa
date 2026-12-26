/-
From the wake-up state to the source's proof (docs/MESSAGE_CLOSED.md and docs/PROOFS.md, "The message program, closed").

The proof about the Rattle source (`TwinMain.main_twin` and `verdict_main_meets` in AnTT) speaks of a run of the MIR from a memory that has the form `ImageHas`.
`SourceGives` is that statement, written down in Lean. It is a premise here: Lean doesn't read AnTT's proofs. `SourceGives.answers` proves the rest, namely that the memory
at the wake-up has that form, so that the premise `Answers` of `Prg.message_closed` holds. `Prg.message_answered` is the end statement with `SourceGives` as its one premise about the source.
-/
import VspaModel.Pack.MessageClosed

namespace Vspa.Backend
open Mir

theorem getD_left {a b : List Nat} {j : Nat} (h : j < a.length) : (a ++ b).getD j 0 = a.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_right {a b : List Nat} {j : Nat} (h : a.length ≤ j) : (a ++ b).getD j 0 = b.getD (j - a.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- `n` half-words from `h` on as bytes, the low byte of each first. -/
def halfBytes (m : Nat → Half) (h n : Nat) : List Nat := (List.range n).flatMap fun i => [(m (h + i)).toNat % 256, (m (h + i)).toNat / 256]

/-- The list `bs` is what the `n` half-words from `h` on hold, as bytes (AnTT: `ImageHas.holds`, `IsSent`). -/
structure HoldsBytes (m : Nat → Half) (h n : Nat) (bs : List Nat) : Prop where
  size : bs.length = 2 * n
  bytes : ∀ b ∈ bs, b < 256
  holds : ∀ i, i < n → (m (h + i)).toNat = bs.getD (2 * i) 0 + 256 * bs.getD (2 * i + 1) 0

theorem halfBytes_succ (m : Nat → Half) (h n : Nat) :
    halfBytes m h (n + 1) = halfBytes m h n ++ [(m (h + n)).toNat % 256, (m (h + n)).toNat / 256] := by
  simp [halfBytes, List.range_succ, List.flatMap_append]

theorem halfBytes_holds (m : Nat → Half) (h n : Nat) : HoldsBytes m h n (halfBytes m h n) := by
  induction n with
  | zero => exact ⟨rfl, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    have hw := (m (h + n)).isLt
    rw [halfBytes_succ]
    refine ⟨by rw [List.length_append, ih.size]; simp only [List.length_cons, List.length_nil]; omega, fun b hb => ?_, fun i hi => ?_⟩
    · rcases List.mem_append.mp hb with hb | hb
      · exact ih.bytes b hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> omega
    · by_cases hin : i < n
      · rw [getD_left (by rw [ih.size]; omega), getD_left (by rw [ih.size]; omega)]
        exact ih.holds i hin
      · obtain rfl : i = n := by omega
        rw [getD_right (by rw [ih.size]; omega), getD_right (by rw [ih.size]; omega), ih.size,
          show 2 * i - 2 * i = 0 by omega, show 2 * i + 1 - 2 * i = 1 by omega]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        omega

/-- There is only one such list. -/
theorem HoldsBytes.eq {m : Nat → Half} {h n : Nat} {a b : List Nat} (ha : HoldsBytes m h n a) (hb : HoldsBytes m h n b) : a = b := by
  refine List.ext_getElem (ha.size.trans hb.size.symm) fun j h1 h2 => ?_
  have la := ha.size; have lb := hb.size
  have e := (ha.holds (j / 2) (by omega)).symm.trans (hb.holds (j / 2) (by omega))
  have at_ : ∀ {l : List Nat}, (∀ b ∈ l, b < 256) → ∀ k, l.getD k 0 < 256 := fun {l} hl k => by
    rw [List.getD_eq_getElem?_getD]
    by_cases hk : k < l.length
    · rw [List.getElem?_eq_getElem hk]; exact hl _ (List.getElem_mem hk)
    · rw [List.getElem?_eq_none (by omega)]; decide
  have a0 := at_ ha.bytes (2 * (j / 2)); have b0 := at_ hb.bytes (2 * (j / 2))
  have g : a.getD j 0 = b.getD j 0 := by
    rcases (by omega : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1) with hj | hj <;> rw [hj] <;> omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at g
  exact g

theorem halfBytes_congr {m m' : Nat → Half} {h n : Nat} (e : ∀ i, i < n → m (h + i) = m' (h + i)) : halfBytes m h n = halfBytes m' h n :=
  (halfBytes_holds m h n).eq ⟨(halfBytes_holds m' h n).size, (halfBytes_holds m' h n).bytes, fun i hi => (congrArg _ (e i hi)).trans ((halfBytes_holds m' h n).holds i hi)⟩

/-- The message as bytes. -/
def EntryCalls.Place.messageOf (q : EntryCalls.Place) (m : Nat → Half) : List Nat := halfBytes m (q.message / 2) (q.size / 2)

theorem EntryCalls.Place.messageOf_congr {q : EntryCalls.Place} {m m' : Nat → Half} (e : ∀ x, q.inMsg x = true → m x = m' x) : q.messageOf m = q.messageOf m' :=
  halfBytes_congr fun i hi => e _ (by simp only [EntryCalls.Place.inMsg, decide_eq_true_eq]; omega)

/-- **The state that the source's proof starts from**, field for field `ImageHas` of `translation/src/TwinMain.antt`: the message `words` at a multiple of 4, whole, and outside of the
part `lo … hi` of the stack that is for the program's functions; the run may touch it. `c` may be called, reads nothing and writes only where the run may. `need` is what the functions
need above `top`, in bytes. AnTT's `small` (memory holds half-words) is the type of `m`. -/
structure ImageHas (words : List Nat) (q : EntryCalls.Place) (need : Nat) (c : Mir.Foreign) (G : Nat → Bool) (top : Nat) (m : Nat → Half) (lo hi : Nat) : Prop where
  whole : q.message % 4 = 0
  ends : q.message + q.size ≤ 4294967296
  message : HoldsBytes m (q.message / 2) (q.size / 2) words
  allowed : ∀ i, i < q.size / 2 → G (q.message / 2 + i) = true
  clear : q.message + q.size ≤ lo ∨ hi ≤ q.message
  above : lo ≤ top + 64
  fits : top + need ≤ hi
  below : hi ≤ 4294967296
  even : top % 4 = 0
  reads : ∀ request status h, ¬ c.reads [BitVec.ofNat 32 q.reply, request, status, 0#32] h
  may : ∀ request status m', c.pre [BitVec.ofNat 32 q.reply, request, status, 0#32] m'
  writes : ∀ request status m', ∀ w ∈ (c.sem [BitVec.ofNat 32 q.reply, request, status, 0#32] m').2, G w.1 = true

/-- **What the source's proof says of the program**, `main_twin` and `verdict_main_meets` in one: from every state of the form `ImageHas` the program ends with 0, its last act is the call of `c`
with the message's first word and a status, and the contract allows this status and the message as it then is. `Q c` is the MIR with the routine `c` for `complete`; `Contract message
request status sent` is `main`'s `ensures 0` of the receive of `message` and the answer `request`, `status`, `sent`. -/
def SourceGives (Q : Mir.Foreign → Program) (name : String) (q : EntryCalls.Place) (need : Nat) (Contract : List Nat → Word → Word → List Nat → Prop) : Prop :=
  ∀ (words : List Nat) (c : Mir.Foreign) (G : Nat → Bool) (top : Nat) (m : Nat → Half) (lo hi : Nat), ImageHas words q need c G top m lo hi → ∀ e : Nat → Word,
    ∃ (fuel : Nat) (status : Word) (after : Nat → Half) (sent : List Nat), HoldsBytes after (q.message / 2) (q.size / 2) sent ∧
      Contract words (readWord m (q.message / 2)) status sent ∧
      execG G (Q c) fuel top [.call 0 (.fn name) []] e m =
        some (.done, setL e 0 0#32, applyWrites after (c.sem [BitVec.ofNat 32 q.reply, readWord m (q.message / 2), status, 0#32] after).2)

/-- **The state at the wake-up has that form**: `top` is `2 * s` for the stack pointer `s` that the stub leaves, and the message lies outside the stack `base … lim`. -/
theorem imageHas_of_wake {q : EntryCalls.Place} (hq : q.ok = true) (hev : q.size % 2 = 0) {need lim base s : Nat} (hs : base ≤ s) (h2 : s % 2 = 0)
    (hn : 0 < need) (hroom : 2 * s + need ≤ 2 * lim) (hlow : lim < 2 ^ 31) (hout : ∀ x, q.inMsg x = true → x < base ∨ lim ≤ x) (m : Nat → Half)
    {c : Mir.Foreign} (hc : LikeComplete q c) {C : Nat → Bool} (hw : ∀ args m' w, args.headD 0#32 = BitVec.ofNat 32 q.reply → w ∈ (c.sem args m').2 → C w.1 = true)
    {G : Nat → Bool} (hG : ∀ x, q.inMsg x = true → G x = true) (hC : ∀ x, C x = true → G x = true) :
    ImageHas (halfBytes m (q.message / 2) (q.size / 2)) q need c G (2 * s) m (2 * s) (2 * lim) := by
  obtain ⟨w1, w2, w3, w4, w5, -⟩ := EntryCalls.Place.ok_spec hq
  have inm : ∀ x, q.message / 2 ≤ x → x < q.message / 2 + q.size / 2 → q.inMsg x = true := fun x a b => by
    simp only [EntryCalls.Place.inMsg, decide_eq_true_eq]; omega
  refine ⟨by omega, by omega, halfBytes_holds _ _ _, fun i hi => hG _ (inm _ (by omega) (by omega)), ?_, by omega, by omega, by omega, by omega,
    fun r t h hr => ?_, fun r t m' => hc.pre _ _ rfl ?_, fun r t m' w hm => hC _ (hw _ _ _ rfl hm)⟩
  · rcases hout (q.message / 2) (inm _ (by omega) (by omega)) with h0 | h0
    · by_cases hb : q.message / 2 + q.size / 2 ≤ base
      · left; omega
      · rcases hout base (inm _ (by omega) (by omega)) with h1 | h1 <;> omega
    · right; omega
  · rw [hc.reads] at hr; exact hr
  · show Mir.complete.pre _ _
    simp only [Mir.complete, List.headD_cons, BitVec.toNat_ofNat]; omega

/-- **The premise of `Prg.message_closed`**, from the source's proof and the place of the stack and of the message. -/
theorem SourceGives.answers {Q : Mir.Foreign → Program} {name : String} {q : EntryCalls.Place} {need : Nat} {Contract : List Nat → Word → Word → List Nat → Prop}
    (h : SourceGives Q name q need Contract) (hq : q.ok = true) (hev : q.size % 2 = 0) {lim base s : Nat} (hs : base ≤ s) (h2 : s % 2 = 0)
    (hn : 0 < need) (hroom : 2 * s + need ≤ 2 * lim) (hlow : lim < 2 ^ 31) (hout : ∀ x, q.inMsg x = true → x < base ∨ lim ≤ x) (m : Nat → Half) (e : Nat → Word) :
    Answers Q name q (2 * s) e m fun status mm =>
      Contract (q.messageOf m) (readWord m (q.message / 2)) status (q.messageOf mm) := by
  intro c hc C hw _ G hG hC
  obtain ⟨fuel, status, after, sent, hs', hk, hx⟩ := h _ c G _ m _ _ (imageHas_of_wake hq hev hs h2 hn hroom hlow hout m hc hw hG hC) e
  exact ⟨fuel, _, after, status, by rw [hs'.eq (halfBytes_holds _ _ _)] at hk; exact hk, by simp only [setL, if_true], hx⟩

end Vspa.Backend

namespace Vspa.Pack.ProgPacked
open Vspa.Backend Vspa.Backend.Mir Vspa.Backend.FullStep Vspa.Pack.BlockRun Vspa.Pack.BlockCheck Vspa.Pack.PackedMachine
  Vspa.Pack.FullRun
open Vspa.Machine.Full (halfAt)

namespace Prg
variable [Vspa.Backend.Own] {p : Prg}

/-- `message_answered` with a source premise that speaks of another program `Q0`, and `hc`, which makes of its answer that of `Q`: own kernels that ask for nothing, and their
conditions (`answers_of`). -/
theorem message_answeredAt {Q0 Q : Mir.Foreign → Program} {P : Program} (hQ : Q Mir.complete = P) {cs : Packing} {lim base : Word} (hok : p.ok lim = true) (hh : p.homed = true)
    (hcs : p.packOk cs lim = true) (hco : p.callOk = true) (hkd : p.kinds = []) (hlow : lim.toNat + 73 < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    (hb : spMax ≤ base.toNat) (hbl : base.toNat ≤ lim.toNat) (hbe : base.toNat % 2 = 0) {q : EntryCalls.Place} (hq : q.ok = true)
    (hFk : ∀ e : Ker × Backend.St → Backend.St, (∀ c, CallPreM c → CallOk c.1 c.2 (e c)) → ForeignsOk (auxKs (messageAux q) (ksOf e)) p.fns)
    (hD : InDataMemory (fun x => q.inMsg x || q.inRep x) lim) (hP : Carries (fun x => q.inMsg x || q.inRep x) P p.fns) {N : Nat} (hN : (p.ops lim).length = N)
    {kers : List Ker} {sg : Vspa.Machine.Full.Seg} (hT : textOkL (pbOf (p.blks cs lim)) N kers [panicSym, completeSym] sg = true) (I : Image)
    {name : String} (hn : sg.p.labels.lookup name = some 0) (hchk : p.chk = [])
    {need : Nat} (hev : q.size % 2 = 0) (h0 : 0 < need) (hneed : need ≤ 2 * p.needE)
    (hroom : Room lim (p.spAt base) p.needE) (hout : ∀ x, (q.inMsg x || q.inRep x) = true → x < base.toNat ∨ lim.toNat ≤ x)
    {Contract : List Nat → Word → Word → List Nat → Prop} (hS : SourceGives Q0 p.entry.name q need Contract)
    (F : FSt) (h : Awake (stubAt kers) F)
    (hc : ∀ After, Answers Q0 p.entry.name q (2 * (p.spAt base).toNat) (fun _ => 0#32) (halfAt F.m) After → Answers Q p.entry.name q (2 * (p.spAt base).toNat) (fun _ => 0#32) (halfAt F.m) After) :
    ∃ F' n, (∀ fuel, n ≤ fuel → Vspa.Machine.Full.runFuel (messageProg sg I kers q base) fuel F = .ok F' ∧
        Vspa.Machine.Full.runFuelN Target.addrBits (messageProg sg I kers q base) fuel F = .ok F') ∧
      F'.asleep = true ∧ F'.sp = base ∧ Awake (stubAt kers) (Vspa.Pack.FullRun.wakeUp (stubAt kers) F') ∧
      Contract (q.messageOf (halfAt F.m)) (readWord (halfAt F.m) (q.message / 2)) (readWord (halfAt F'.m) (q.reply / 2 + 2)) (q.messageOf (halfAt F'.m)) ∧
      readWord (halfAt F'.m) (q.reply / 2) = 0#32 ∧
      readWord (halfAt F'.m) (q.reply / 2 + 4) = readWord (halfAt F.m) (q.message / 2) ∧
      ∀ x, x < base.toNat ∨ lim.toNat + stackReserve ≤ x → q.inMsg x = false → q.inRep x = false → halfAt F'.m x = halfAt F.m x := by
  obtain ⟨b1, -, b3⟩ : base.toNat + 2 + keptSize p.kept ≤ (p.spAt base).toNat ∧ (p.spAt base).toNat ≤ base.toNat + 73 ∧ (p.spAt base).toNat % 64 = 0 := homesSp_bounds (keptOf_ok p.als) base (by omega)
  have hs : base.toNat ≤ (p.spAt base).toNat := by omega
  have h2 : (p.spAt base).toNat % 2 = 0 := by omega
  have hr : 2 * (p.spAt base).toNat + need ≤ 2 * lim.toNat := by have := hroom.1; omega
  have hA := hc _ (hS.answers hq hev hs h2 h0 hr (by omega) (fun x hx => hout x (by rw [hx, Bool.true_or])) (halfAt F.m) (fun _ => 0#32))
  have hAf : ∀ (s : Word) (m m' : Nat → Half), (∀ x, q.inMsg x = true → m x = m' x) →
      Contract (q.messageOf (halfAt F.m)) (readWord (halfAt F.m) (q.message / 2)) s (q.messageOf m) →
      Contract (q.messageOf (halfAt F.m)) (readWord (halfAt F.m) (q.message / 2)) s (q.messageOf m') := fun s m m' he hc => by
    rw [← EntryCalls.Place.messageOf_congr he]; exact hc
  obtain ⟨F', n, a1, a2, a3, a4, ⟨status, c1, c2, c3, c4⟩, a5⟩ := message_closed hQ hok hh hcs hco hkd hlow hfr hb hbl hbe hq hFk hD hP hN hT I hn hchk hroom hout F h
    hAf (fun _ => 0#32) hA
  subst c3
  exact ⟨F', n, a1, a2, a3, a4, c1, c2, c4, a5⟩

/-- **From the M4's message to the answer in memory.** The core is woken with any message in memory. It goes to sleep again, and then `result` is 0, `answer` is the message's first word, and
`status` with the message as it now is are what `main`'s contract allows for the message that was there. All other memory outside the stack is as it was, and the core is ready for the next message.

The one premise about the source is `hS`. `hneed` compares the stack that the source's proof asks for with the one the program is checked for. -/
theorem message_answered {Q : Mir.Foreign → Program} {P : Program} (hQ : Q Mir.complete = P) {cs : Packing} {lim base : Word} (hok : p.ok lim = true) (hh : p.homed = true)
    (hcs : p.packOk cs lim = true) (hco : p.callOk = true) (hkd : p.kinds = []) (hlow : lim.toNat + 73 < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    (hb : spMax ≤ base.toNat) (hbl : base.toNat ≤ lim.toNat) (hbe : base.toNat % 2 = 0) {q : EntryCalls.Place} (hq : q.ok = true)
    (hFk : ∀ e : Ker × Backend.St → Backend.St, (∀ c, CallPreM c → CallOk c.1 c.2 (e c)) → ForeignsOk (auxKs (messageAux q) (ksOf e)) p.fns)
    (hD : InDataMemory (fun x => q.inMsg x || q.inRep x) lim) (hP : Carries (fun x => q.inMsg x || q.inRep x) P p.fns) {N : Nat} (hN : (p.ops lim).length = N)
    {kers : List Ker} {sg : Vspa.Machine.Full.Seg} (hT : textOkL (pbOf (p.blks cs lim)) N kers [panicSym, completeSym] sg = true) (I : Image)
    {name : String} (hn : sg.p.labels.lookup name = some 0) (hchk : p.chk = [])
    {need : Nat} (hev : q.size % 2 = 0) (h0 : 0 < need) (hneed : need ≤ 2 * p.needE)
    (hroom : Room lim (p.spAt base) p.needE) (hout : ∀ x, (q.inMsg x || q.inRep x) = true → x < base.toNat ∨ lim.toNat ≤ x)
    {Contract : List Nat → Word → Word → List Nat → Prop} (hS : SourceGives Q p.entry.name q need Contract)
    (F : FSt) (h : Awake (stubAt kers) F) :
    ∃ F' n, (∀ fuel, n ≤ fuel → Vspa.Machine.Full.runFuel (messageProg sg I kers q base) fuel F = .ok F' ∧
        Vspa.Machine.Full.runFuelN Target.addrBits (messageProg sg I kers q base) fuel F = .ok F') ∧
      F'.asleep = true ∧ F'.sp = base ∧ Awake (stubAt kers) (Vspa.Pack.FullRun.wakeUp (stubAt kers) F') ∧
      Contract (q.messageOf (halfAt F.m)) (readWord (halfAt F.m) (q.message / 2)) (readWord (halfAt F'.m) (q.reply / 2 + 2)) (q.messageOf (halfAt F'.m)) ∧
      readWord (halfAt F'.m) (q.reply / 2) = 0#32 ∧
      readWord (halfAt F'.m) (q.reply / 2 + 4) = readWord (halfAt F.m) (q.message / 2) ∧
      ∀ x, x < base.toNat ∨ lim.toNat + stackReserve ≤ x → q.inMsg x = false → q.inRep x = false → halfAt F'.m x = halfAt F.m x :=
  message_answeredAt hQ hok hh hcs hco hkd hlow hfr hb hbl hbe hq hFk hD hP hN hT I hn hchk hev h0 hneed hroom hout hS F h fun _ h => h

end Prg

end Vspa.Pack.ProgPacked
