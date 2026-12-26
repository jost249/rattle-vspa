/-
Where a packed program writes, at every moment (docs/PROOFS.md, "The two calls of the entry").

`packed_steps` compares the ends of two runs. A program that overwrites a word and puts it back before the end looks right to it, and another
master of the memory may see the wrong word in between. `Safe R prog ks G` is the statement on the way, for the original: `G` holds of every state
of the run, and no op changes memory outside `R`, and no call of `name` memory outside `R` and `Q name` (as in `StepsIn`). `SafeP` is the same for the packed program. `safe_packed`: the first gives the
second. For a kernel there is one state before the call and one behind it, and that its output lies in the region (`HopOk`):
what its machine code stores in between is `ker_stores` (`Pack/KernelOut.lean`).
-/
import VspaModel.Pack.MemOrder

variable [Vspa.Backend.Outs]

namespace Vspa.Pack.MemRun
open Vspa.Backend Vspa.Pack.ScalarSound Vspa.Pack.ScalarSim Vspa.Pack.BlockEnd Vspa.Pack.BlockRun Vspa.Pack.BlockCheck

/-- **A run of the original that writes in `R` only.** `G` holds of every state on it: it is kept by an op and by the hop over a kernel, and
an op changes no memory outside `R`, a call of `name` none outside `R` and `Q name`. A run that stops (outside the program) stays where it is. There is no trap but the one at a kernel's call. -/
structure Safe (R : Nat → Prop) (Q : String → Nat → Prop) (prog : Array Op) (ks : List (String × (Backend.St → Backend.St))) (G : Backend.St → Prop) : Prop where
  okAt : ∀ x, G x → OkAt prog x
  one : ∀ x, G x → x.trap = false → G (oneP (ofArr prog) x) ∧ SameOut R x.mem (oneP (ofArr prog) x).mem
  hop : ∀ x, G x → x.trap = true → ∃ name eff, prog[x.pc - 1]? = some (.jsrExt name) ∧ ks.lookup name = some eff ∧
    G (hopState eff x) ∧ HopOk (fun a => R a ∨ Q name a) (outAt name (runOps [.nop, .nop] { x with trap := false, jump := none })) x.mem (hopState eff x).mem

/-- The packed program is at a call of `name`. -/
def CallAt (pb : PProg) (y : Backend.St) (name : String) : Prop :=
  y.jump = none ∧ ∃ b, pb.bundle y.pc = some b ∧ b.filter notNop = [.jsrExt name]

/-- **The same for the packed program**, whose runs are `StepsP`. It never traps. -/
structure SafeP (R : Nat → Prop) (Q : String → Nat → Prop) (pb : PProg) (ks : List (String × (Backend.St → Backend.St))) (G : Backend.St → Prop) : Prop where
  trap : ∀ y, G y → y.trap = false
  one : ∀ y, G y → (∀ name, ¬ CallAt pb y name) → G (oneP pb y) ∧ SameOut R y.mem (oneP pb y).mem
  call : ∀ y name, G y → CallAt pb y name → y.rs.length < 16 ∧ ∃ eff, ks.lookup name = some eff ∧
    G (hopP pb.next eff y) ∧ HopOk (fun a => R a ∨ Q name a) (outAt name (runOps [.nop, .nop] (age y))) y.mem (hopP pb.next eff y).mem

variable {R : Nat → Prop} {Q : String → Nat → Prop} {prog : Array Op} {pb : PProg}

theorem Safe.iter {ks : List (String × (Backend.St → Backend.St))} {G : Backend.St → Prop} (H : Safe R Q prog ks G) {s : Backend.St} (hs : G s) :
    ∀ k, (∀ i, i < k → (iter (ofArr prog) i s).trap = false) → G (iter (ofArr prog) k s) ∧ SameOut R s.mem (iter (ofArr prog) k s).mem
  | 0, _ => ⟨hs, .refl _⟩
  | k + 1, h => by
    obtain ⟨h1, h2⟩ := H.iter hs k fun i hi => h i (by omega)
    obtain ⟨h3, h4⟩ := H.one _ h1 (h k (by omega))
    rw [iter_succ]
    exact ⟨h3, h2.trans h4⟩

omit [Vspa.Backend.Outs] in
theorem trap_stays (pb : PProg) (s : Backend.St) {k m : Nat} (h : k ≤ m) (hm : (iter pb m s).trap = false) : (iter pb k s).trap = false := by
  cases hh : (iter pb k s).trap with
  | false => rfl
  | true =>
    have := iter_add pb k (m - k) s
    rw [iter_fix (s := iter pb k s) (by simp [oneP, hh]), show k + (m - k) = m by omega] at this
    rw [this, hh] at hm; cases hm

/-! ## Inside a block -/

omit [Vspa.Backend.Outs] in
/-- The states in the delay bundles of a jump. -/
theorem ctl_mid {addr : Nat → Nat} {p : Nat → Nat} {xs : List Op} (hst : ∀ op ∈ xs, straight op = true) (s : Backend.St) (hpc : s.pc = addr 0)
    (hj : s.jump = none) (ht : s.trap = false) (kc : Nat) (hB : ∀ i, i < kc → At pb addr p xs i)
    {c : Op} {b : List Op} (hb : pb.bundle (addr kc) = some b) (hc : b.filter notNop = [c]) (hn : pb.next (addr kc) = addr (kc + 1))
    (hx : (bun p xs kc).filter notNop = []) (h1 : At pb addr p xs (kc + 1)) (tgt : Nat) (rs' : List Nat)
    (h : ctlAfter c (runBuns p xs kc s) s.rs (addr (kc + 3)) = some (tgt, rs')) :
    (∃ j, iter pb (kc + 1) s = setC (runBuns p xs (kc + 1) s) (addr (kc + 1)) j rs' false s.lc) ∧
    ∃ j, iter pb (kc + 2) s = setC (runBuns p xs (kc + 2) s) (addr (kc + 2)) j rs' false s.lc := by
  have h0 := iter_straight hst s hpc hj ht kc hB
  have hage : runBuns p xs (kc + 1) s = age (runBuns p xs kc s) := by
    rw [runBuns_succ, ← stepB_nops, hx]; rfl
  rw [show iter pb (kc + 2) s = oneP pb (iter pb (kc + 1) s) from iter_succ .., iter_succ pb kc, h0, runBuns_succ p xs (kc + 1)]
  rcases oneP_ctl hb hc hn _ _ _ _ _ h with e | ⟨e, -⟩
  · rw [e, ← hage, (oneP_at hst h1 _ _ _).2.1]
    exact ⟨⟨_, rfl⟩, _, rfl⟩
  · rw [e, ← hage, (oneP_at hst h1 _ _ _).1]
    exact ⟨⟨_, rfl⟩, _, rfl⟩

section
variable {a : Nat} (g : Seg prog pb a) (hg : g.Ok)
include hg

omit [Vspa.Backend.Outs] in
/-- What `iter_ctl` and `ctl_mid` ask of the original's jump. -/
theorem orig_ctl {c d1 d2 : Op} (htl : g.tail = .ctl c d1 d2) :
    g.len = g.B.length + 3 ∧ (ofArr prog).bundle (a + g.B.length) = some [c] ∧ [c].filter notNop = [c] ∧
      (bun (fun i => i) g.xs g.B.length).filter notNop = [] := by
  have hops : g.tail.ops = [c, d1, d2] := by rw [htl]; rfl
  have hlen : g.len = g.B.length + 3 := by unfold Seg.len; rw [hops]; simp
  have hctl : isCtl c = true := by have := hg.tailOk; rw [htl] at this; exact this
  refine ⟨hlen, ?_, by cases c <;> first | rfl | simp [isCtl] at hctl, ?_⟩
  · simp only [ofArr]; rw [hg.orig _ (by omega), hops, List.getElem?_append_right (Nat.le_refl _)]; simp
  · rw [bun_id]; unfold Seg.xs; rw [htl]; simp [Tail.data, notNop]

omit [Vspa.Backend.Outs] in
/-- **Memory in the original's block**, for a block that does not call: the ops one after the other. -/
theorem orig_mem (s : Backend.St) (hpc : s.pc = a) (hj : s.jump = none) (ht : s.trap = false)
    (hcall : ∀ name, g.tail ≠ .call name) (hu : (iter (ofArr prog) g.len s).trap = false) (i : Nat) (hi : i ≤ g.xs.length) :
    (iter (ofArr prog) i s).mem = (runOps (g.xs.take i) s).mem := by
  rw [← runBuns_id_take g.xs i hi s]
  have hxl := xs_len g hg
  cases htl : g.tail with
  | call name => exact absurd htl (hcall name)
  | fall => rw [orig_head g hg s hpc hj ht i (by omega) (fun h => absurd (by rw [htl]; rfl) h)]; rfl
  | lp c =>
    have hops : g.tail.ops = [c] := by rw [htl]; rfl
    have hlen : g.len = g.B.length + 1 := by unfold Seg.len; rw [hops]; simp
    have hl : isLp c = true := by have := hg.tailOk; rw [htl] at this; exact this
    by_cases h : i ≤ g.B.length
    · rw [orig_head g hg s hpc hj ht i (by omega) (fun _ => h)]; rfl
    · obtain rfl : i = g.B.length + 1 := by omega
      have hc0 : (ofArr prog).bundle (a + g.B.length) = some [c] := by
        simp only [ofArr]; rw [hg.orig _ (by omega), hops, List.getElem?_append_right (Nat.le_refl _)]; simp
      have hcn : [c].filter notNop = [c] := by cases c <;> first | rfl | simp [isLp] at hl
      rw [iter_lp (addr := (a + ·)) (p := fun i => i) hg.straightO s (by simp [hpc]) hj ht g.B.length
        (fun i hi => orig_at g hg i (by omega) (fun _ => by omega)) hc0
        (by rw [hcn, bun_id]; unfold Seg.xs; rw [htl]; simp [Tail.data, notNop]) (by simp [ofArr]; omega) hl]
      split <;> rfl
  | ctl c d1 d2 =>
    obtain ⟨hlen, hc0, hcn, hx⟩ := orig_ctl g hg htl
    by_cases h : i ≤ g.B.length
    · rw [orig_head g hg s hpc hj ht i (by omega) (fun _ => h)]; rfl
    · cases hca : ctlAfter c (runBuns (fun i => i) g.xs g.B.length s) s.rs (a + (g.B.length + 3)) with
      | none =>
        -- `rts` with an empty return stack would trap
        exfalso
        have hrts : c = .rts ∧ s.rs = [] := by
          have hctl : isCtl c = true := by have := hg.tailOk; rw [htl] at this; exact this
          cases c <;> simp [isCtl] at hctl <;> simp [ctlAfter] at hca
          cases hrs : s.rs with
          | nil => exact ⟨rfl, rfl⟩
          | cons r rest => rw [hrs] at hca; simp at hca
        obtain ⟨rfl, hrs⟩ := hrts
        have := trap_stays (ofArr prog) s (show g.B.length + 1 ≤ g.len by omega) hu
        rw [iter_succ, orig_head g hg s hpc hj ht g.B.length (by omega) (fun _ => Nat.le_refl _), hrs] at this
        simp only [oneP, setC, hc0, Bool.false_eq_true, if_false] at this
        cases this
      | some v =>
        obtain ⟨tgt, rs'⟩ := v
        obtain ⟨⟨j1, m1⟩, j2, m2⟩ := ctl_mid (addr := (a + ·)) hg.straightO s (by simp [hpc]) hj ht g.B.length
          (fun i hi => orig_at g hg i (by omega) (fun _ => by omega)) hc0 hcn (by simp [ofArr]; omega) hx
          (orig_at g hg _ (by omega) (fun _ => by omega)) tgt rs' hca
        obtain ⟨m3, -, -⟩ := iter_ctl (addr := (a + ·)) hg.straightO s (by simp [hpc]) hj ht g.B.length
          (fun i hi => orig_at g hg i (by omega) (fun _ => by omega)) hc0 hcn (by simp [ofArr]; omega) hx
          (orig_at g hg _ (by omega) (fun _ => by omega)) (orig_at g hg _ (by omega) (fun _ => by omega)) tgt rs' hca
        obtain rfl | rfl | rfl : i = g.B.length + 1 ∨ i = g.B.length + 2 ∨ i = g.B.length + 3 := by omega
        · rw [m1]; rfl
        · rw [m2]; rfl
        · rw [m3]; rfl

omit [Vspa.Backend.Outs] in
/-- **Memory in the packed block**, for a block that does not call, and where the run is in it. -/
theorem pack_mem (s : Backend.St) (hpc : s.pc = a) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hcall : ∀ name, g.tail ≠ .call name) (hu : (iter (ofArr prog) g.len s).trap = false) (n : Nat) (hn : n ≤ g.n) :
    (iter pb n s).mem = (runBuns g.pos g.ys n s).mem ∧ (n < g.n → (iter pb n s).pc = g.addr n ∧ (iter pb n s).trap = false) := by
  cases htl : g.tail with
  | call name => exact absurd htl (hcall name)
  | fall => rw [pack_head g hg s hpc hj ht n (by rw [htl]; exact hn)]; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  | lp c =>
    have hbk : g.tail.back = 1 := by rw [htl]; rfl
    have hl : isLp c = true := by have := hg.tailOk; rw [htl] at this; exact this
    have h0 := n_pos g hg
    by_cases h : n + 1 ≤ g.n
    · rw [pack_head g hg s hpc hj ht n (by omega)]; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨-, b, hb, hbc⟩ := hg.lpAt c htl
      have q1 := iter_lp (addr := g.addr) (p := g.pos) hg.straight s (by rw [hpc, addr_zero g hg]) hj ht (g.n - 1)
        (fun i hi => ⟨hg.bundle i (by omega) (by omega), hg.next i (by omega)⟩) hb hbc (hg.next _ (by omega)) hl
      obtain rfl : n = g.n - 1 + 1 := by omega
      refine ⟨?_, fun h => by omega⟩
      rw [q1]; split <;> rfl
  | ctl c d1 d2 =>
    have hbk : g.tail.back = 3 := by rw [htl]; rfl
    obtain ⟨h3, -, -, ⟨b, hb, hbc⟩, hx⟩ := hg.ctlAt c d1 d2 (by rw [htl]; rfl)
    by_cases h : n + 3 ≤ g.n
    · rw [pack_head g hg s hpc hj ht n (by omega)]; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨hlen, hc0, hcn, -⟩ := orig_ctl g hg htl
      have hsame := ctl_same g hg s hq c d1 d2 htl (a + g.len)
      cases hca : ctlAfter c (runBuns (fun i => i) g.xs g.B.length s) s.rs (a + g.len) with
      | none =>
        exfalso
        have hrts : c = .rts ∧ s.rs = [] := by
          have hctl : isCtl c = true := by have := hg.tailOk; rw [htl] at this; exact this
          cases c <;> simp [isCtl] at hctl <;> simp [ctlAfter] at hca
          cases hrs : s.rs with
          | nil => exact ⟨rfl, rfl⟩
          | cons r rest => rw [hrs] at hca; simp at hca
        obtain ⟨rfl, hrs⟩ := hrts
        have := trap_stays (ofArr prog) s (show g.B.length + 1 ≤ g.len by omega) hu
        rw [iter_succ, orig_head g hg s hpc hj ht g.B.length (by omega) (fun _ => Nat.le_refl _), hrs] at this
        simp only [oneP, setC, hc0, Bool.false_eq_true, if_false] at this
        cases this
      | some v =>
        obtain ⟨tgt, rs'⟩ := v
        have hca' : ctlAfter c (runBuns g.pos g.ys (g.n - 3) s) s.rs (g.addr (g.n - 3 + 3)) = some (tgt, rs') := by
          rw [show g.n - 3 + 3 = g.n by omega, addr_n, hsame, hca]
        have hAt : ∀ i, i < g.n → i ≠ g.n - 3 → At pb g.addr g.pos g.ys i := fun i hi hne =>
          ⟨hg.bundle i hi (by omega), hg.next i hi⟩
        obtain ⟨⟨j1, m1⟩, j2, m2⟩ := ctl_mid (addr := g.addr) (p := g.pos) hg.straight s (by rw [hpc, addr_zero g hg]) hj ht (g.n - 3)
          (fun i hi => hAt i (by omega) (by omega)) hb hbc (hg.next _ (by omega)) hx (hAt _ (by omega) (by omega)) tgt rs' hca'
        obtain ⟨m3, -, -⟩ := iter_ctl (addr := g.addr) (p := g.pos) hg.straight s (by rw [hpc, addr_zero g hg]) hj ht (g.n - 3)
          (fun i hi => hAt i (by omega) (by omega)) hb hbc (hg.next _ (by omega)) hx (hAt _ (by omega) (by omega))
          (hAt _ (by omega) (by omega)) tgt rs' hca'
        obtain rfl | rfl | rfl : n = g.n - 3 + 1 ∨ n = g.n - 3 + 2 ∨ n = g.n - 3 + 3 := by omega
        · rw [m1]; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
        · rw [m2]; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
        · refine ⟨?_, fun h => by omega⟩
          rw [m3]; rfl

omit [Vspa.Backend.Outs] in
/-- Only the call's own bundle is a call. -/
theorem not_call {n : Nat} (hn : n < g.n) (h : (∃ name, g.tail = .call name) → n + 3 ≠ g.n) {y : Backend.St} (hy : y.pc = g.addr n)
    (name : String) : ¬ CallAt pb y name := by
  rintro ⟨-, b, hb, hf⟩
  rw [hy] at hb
  have key : ∀ {l : List Op}, l.filter notNop = (bun g.pos g.ys n).filter notNop → l.filter notNop ≠ [.jsrExt name] := by
    intro l h1 h2
    have hm : Op.jsrExt name ∈ (bun g.pos g.ys n).filter notNop := by rw [← h1, h2]; exact List.mem_singleton.mpr rfl
    have := hg.straight _ (mem_bun (List.mem_filter.mp hm).1)
    simp [straight] at this
  by_cases hk : n + g.tail.back = g.n
  · cases htl : g.tail with
    | fall => rw [htl] at hk; simp [Tail.back] at hk; omega
    | call nm => rw [htl] at hk; exact h ⟨nm, htl⟩ hk
    | ctl c d1 d2 =>
      rw [htl] at hk
      have hk : n + 3 = g.n := hk
      obtain ⟨-, -, -, ⟨b', hb', hbc⟩, -⟩ := hg.ctlAt c d1 d2 (by rw [htl]; rfl)
      rw [show g.n - 3 = n by omega, hb] at hb'; cases hb'
      rw [hf] at hbc
      have hctl : isCtl c = true := by have := hg.tailOk; rw [htl] at this; exact this
      injection hbc with e _; subst e; cases hctl
    | lp c =>
      rw [htl] at hk
      have hk : n + 1 = g.n := hk
      obtain ⟨-, b', hb', hbc⟩ := hg.lpAt c htl
      rw [show g.n - 1 = n by omega, hb] at hb'; cases hb'
      rw [hf] at hbc
      have hl : isLp c = true := by have := hg.tailOk; rw [htl] at this; exact this
      have := congrArg List.getLast? hbc
      simp at this
      subst this; cases hl
  · obtain ⟨b', hb', hbc⟩ := hg.bundle n hn hk
    rw [hb] at hb'; cases hb'
    exact key hbc hf

omit [Vspa.Backend.Outs] in
/-- The hop over a kernel's call ends in the same state in both programs (from `seg_call`'s proof). -/
theorem seg_hop (s : Backend.St) (hpc : s.pc = a) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false) (name : String) (htl : g.tail = .call name)
    {φ : Nat → Nat} (hφ : φ (a + g.B.length + 1) = g.addr (g.n - 3)) {eff eff' : Backend.St → Backend.St}
    (hat : ∀ (s : Backend.St) (x : Nat), { eff' { s with pc := φ s.pc } with pc := x } = { eff s with pc := x }) :
    hopP pb.next eff' (iter pb (g.n - 3) s) = hopState eff (iter (ofArr prog) (g.B.length + 1) s) := by
  have hD := pack_data g hg s hq
  have hxl := xs_len g hg
  have hops : g.tail.ops = [.jsrExt name, .nop, .nop] := by rw [htl]; rfl
  have hlen : g.len = g.B.length + 3 := by unfold Seg.len; rw [hops]; simp
  obtain ⟨h3, hlo, hhi, ⟨b, hb, hbc⟩, hx⟩ := hg.ctlAt _ _ _ hops
  have hbk : g.tail.back = 3 := by rw [htl]; rfl
  have hoB := orig_head g hg s hpc hj ht g.B.length (by omega) (fun _ => Nat.le_refl _)
  have hc0 : (ofArr prog).bundle (a + g.B.length) = some [.jsrExt name] := by
    simp only [ofArr]; rw [hg.orig _ (by omega), hops, List.getElem?_append_right (Nat.le_refl _)]; simp
  have h1 : iter (ofArr prog) (g.B.length + 1) s = setC (age (runBuns (fun i => i) g.xs g.B.length s)) (a + g.B.length + 1) none s.rs true s.lc := by
    rw [iter_succ, hoB]
    simp only [oneP, setC, hc0, Bool.false_eq_true, if_false]
    rfl
  have hage : ∀ C : List Op, C.length = g.B.length → ∀ (p : Nat → Nat) k, (∀ j, j < g.B.length → p j ≠ k) →
      ∀ d : Backend.St, stepB d (bun p (C ++ g.tail.data) k) = age d := by
    intro C hC p k hk d
    have : (bun p (C ++ g.tail.data) k).filter notNop = [] := by
      rw [List.filter_eq_nil_iff]
      intro op hop
      obtain ⟨⟨op', j⟩, hz, rfl⟩ := List.mem_map.mp hop
      obtain ⟨hz1, hz2⟩ := List.mem_filter.mp hz
      have hj : g.B.length ≤ j := by
        rcases Nat.lt_or_ge j g.B.length with h | h
        · exact absurd (of_decide_eq_true hz2) (hk j h)
        · exact h
      have h := List.mk_mem_zipIdx_iff_getElem?.mp hz1
      rw [List.getElem?_append_right (by omega), htl] at h
      have h := List.mem_of_getElem? h
      have : op' = .nop := by simpa [Tail.data] using h
      subst this; simp [notNop]
    rw [← stepB_nops, this]; rfl
  have hO3 : age (age (age (runBuns (fun i => i) g.xs g.B.length s))) = runOps g.xs s := by
    rw [← runBuns_id, hxl, hlen, runBuns_succ, runBuns_succ, runBuns_succ,
      show g.xs = g.B ++ g.tail.data from rfl, hage _ rfl _ _ (fun j hj => by omega),
      hage _ rfl _ _ (fun j hj => by omega), hage _ rfl _ _ (fun j hj => by omega)]
  have hP3 : age (age (age (runBuns g.pos g.ys (g.n - 3) s))) = runOps g.xs s := by
    rw [← hD]
    conv => rhs; rw [show g.n = g.n - 3 + 1 + 1 + 1 by omega]
    rw [runBuns_succ, runBuns_succ, runBuns_succ, show g.ys = g.B' ++ g.tail.data by unfold Seg.ys; rw [Tail.like_call hg.tails htl],
      hage _ hg.len' _ _ (fun j hj => by have := hlo j hj; omega),
      hage _ hg.len' _ _ (fun j hj => by have := hlo j hj; omega),
      hage _ hg.len' _ _ (fun j hj => by have := hlo j hj; omega)]
  rw [pack_head g hg s hpc hj ht (g.n - 3) (by omega), h1]
  unfold hopP hopState
  rw [show runOps [.nop, .nop] (age (setC (runBuns g.pos g.ys (g.n - 3) s) (g.addr (g.n - 3)) none s.rs false s.lc)) =
      setC (age (age (age (runBuns g.pos g.ys (g.n - 3) s)))) (g.addr (g.n - 3)) none s.rs false s.lc from rfl, hP3,
    show runOps [.nop, .nop] { setC (age (runBuns (fun i => i) g.xs g.B.length s)) (a + g.B.length + 1) none s.rs true s.lc with trap := false, jump := none } =
      setC (age (age (age (runBuns (fun i => i) g.xs g.B.length s)))) (a + g.B.length + 1) none s.rs false s.lc from rfl, hO3]
  show { eff' _ with pc := pb.next (pb.next (pb.next (g.addr (g.n - 3)))) } = { eff _ with pc := a + g.B.length + 1 + 2 }
  rw [hg.next _ (by omega), hg.next _ (by omega), hg.next _ (by omega),
    show g.n - 3 + 1 + 1 + 1 = g.n by omega, addr_n, ← hφ, show a + g.B.length + 1 + 2 = a + g.len by omega]
  exact hat (setC (runOps g.xs s) (a + g.B.length + 1) none s.rs false s.lc) (a + g.len)

end

/-! ## The program -/

/-- Memory before each bundle of the packed block is memory in the original before some op (`MemOrder`). -/
def MemOk {a : Nat} (g : Seg prog pb a) : Prop :=
  ∀ s : Backend.St, s.Quiet → ∀ n, n ≤ g.n → ∃ i, i ≤ g.xs.length ∧ (runBuns g.pos g.ys n s).mem = (runOps (g.xs.take i) s).mem

/-- A state of the run between two blocks. -/
structure Bdy (segs : (a : Nat) → Option (Seg prog pb a)) (G : Backend.St → Prop) (x : Backend.St) : Prop where
  run : G x
  bd : Bd prog segs x.pc
  quiet : x.Quiet
  jump : x.jump = none
  trap : x.trap = false
  rs : ∀ r ∈ x.rs, Bd prog segs r
  room : ∀ (i : Nat) (n : String), prog[i]? = some (Op.jsrExt n) → x.rs.length < 16

variable {segs : (a : Nat) → Option (Seg prog pb a)} {ks ks' : List (String × (Backend.St → Backend.St))} {G : Backend.St → Prop}

/-- A block that does not call: no trap in the original, and the next block is reached. -/
theorem Bdy.next (hP : POk prog pb segs) (H : Safe R Q prog ks G) {x : Backend.St} (h : Bdy segs G x) {g : Seg prog pb x.pc} (hs : segs x.pc = some g)
    (hcall : ∀ name, g.tail ≠ .call name) : (iter (ofArr prog) g.len x).trap = false ∧
      (∀ k, k ≤ g.len → SameOut R x.mem (iter (ofArr prog) k x).mem) ∧ Bdy segs G (iter pb g.n x) := by
  have hg := hP.ok _ g hs
  rcases seg_run g hg x rfl h.quiet h.jump h.trap hcall with ⟨u, o1, q1, uq, uj, ut, hpcs, htrs, hend⟩ | ⟨c, rest, hops, hc, x1, x2, hhead⟩
  · have hr := fun k (hk : k ≤ g.len) => H.iter h.run k fun i hi => htrs i (by omega)
    refine ⟨by rw [o1]; exact ut, fun k hk => (hr k hk).2, ?_⟩
    have ug : G u := by rw [← o1]; exact (hr _ (Nat.le_refl _)).1
    rw [q1]
    have mk : Bd prog segs u.pc → (∀ r ∈ u.rs, Bd prog segs r) → u.rs.length ≤ x.rs.length → Bdy segs G u := fun h1 h2 h3 =>
      ⟨ug, h1, uq, uj, ut, h2, fun i n hi => Nat.lt_of_le_of_lt h3 (h.room i n hi)⟩
    rcases hend with ⟨-, he, hr'⟩ | ⟨c, d1, d2, htl, hca⟩ | ⟨c, lc', htl, hca, hr'⟩
    · exact mk (by rw [he]; exact hP.fall _ g hs) (by rw [hr']; exact h.rs) (by rw [hr']; exact Nat.le_refl _)
    · have hlen : g.len = g.B.length + 3 := by unfold Seg.len; rw [htl]; simp [Tail.ops]
      have hoB := orig_head g hg x rfl h.jump h.trap g.B.length (by omega) (fun _ => Nat.le_refl _)
      have hp0 : prog[(iter (ofArr prog) g.B.length x).pc]? = some c := by
        rw [hoB]
        show prog[x.pc + g.B.length]? = _
        rw [hg.orig _ (by omega), htl, List.getElem?_append_right (Nat.le_refl _)]; simp [Tail.ops]
      have hok := H.okAt _ (hr g.B.length (by omega)).1 (htrs _ (by omega))
      cases c <;> simp only [ctlAfter, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hca
      case jmp t => exact mk (hca.1 ▸ hP.jump _ g hs _ d1 d2 t htl (Or.inl rfl)) (hca.2 ▸ h.rs) (hca.2 ▸ Nat.le_refl _)
      case jmpc cd t =>
        refine mk ?_ (hca.2 ▸ h.rs) (hca.2 ▸ Nat.le_refl _)
        rw [← hca.1]
        split
        · exact hP.jump _ g hs _ d1 d2 t htl (Or.inr ⟨cd, rfl⟩)
        · exact hP.fall _ g hs
      case jmpR r => exact mk (hca.1 ▸ hP.ret (hok r hp0)) (hca.2 ▸ h.rs) (hca.2 ▸ Nat.le_refl _)
      case rts =>
        have hrs := h.rs
        cases hr : x.rs with
        | nil => rw [hr] at hca; cases hca
        | cons y rest =>
          rw [hr] at hca hrs
          simp only [Option.some.injEq, Prod.mk.injEq] at hca
          exact mk (hca.1 ▸ hrs y (by simp)) (hca.2 ▸ fun z hz => hrs z (by simp [hz])) (by rw [hr, ← hca.2]; exact Nat.le_succ _)
    · refine mk ?_ (by rw [hr']; exact h.rs) (by rw [hr']; exact Nat.le_refl _)
      cases c <;> simp only [lpAfter, reduceCtorEq] at hca
      case setLoop r =>
        split at hca
        · simp only [Option.some.injEq, Prod.mk.injEq] at hca
          rw [← hca.2]; exact hP.fall _ g hs
        · cases hca
      case loopEnd t =>
        split at hca
        · cases hca
        · split at hca <;> simp only [Option.some.injEq, Prod.mk.injEq] at hca <;> rw [← hca.2]
          · exact hP.fall _ g hs
          · exact hP.loop _ g hs t htl
  · exfalso
    obtain ⟨h1, -⟩ := H.iter h.run (g.B.length + 1) fun i hi => (hhead i (by omega)).2
    obtain ⟨name, eff, hn, -⟩ := H.hop _ h1 x1
    have hl : (g.B ++ g.tail.ops).length = g.len := rfl
    rw [x2, show x.pc + g.B.length + 1 - 1 = x.pc + g.B.length by omega,
      hg.orig _ (by rw [← hl, hops]; simp), hops, List.getElem?_append_right (Nat.le_refl _)] at hn
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hn
    exact hc name hn

/-- The states of the packed run: outside the program, or in a block, before its jump over a kernel's call. -/
def On (pb : PProg) (segs : (a : Nat) → Option (Seg prog pb a)) (G : Backend.St → Prop) (y : Backend.St) : Prop :=
  (y.trap = false ∧ pb.bundle y.pc = none) ∨
    ∃ x, Bdy segs G x ∧ ∃ g, segs x.pc = some g ∧ ∃ n, n < g.n ∧ ((∃ name, g.tail = .call name) → n + 3 ≤ g.n) ∧ y = iter pb n x

omit [Vspa.Backend.Outs] in
theorem Bdy.on (hP : POk prog pb segs) (hout : ∀ x, prog[x]? = none → pb.bundle x = none) {x : Backend.St} (h : Bdy segs G x) : On pb segs G x := by
  rcases h.bd with hb | hb
  · exact .inl ⟨h.trap, hout _ hb⟩
  · obtain ⟨g, hs⟩ := Option.isSome_iff_exists.mp hb
    have hg := hP.ok _ g hs
    refine .inr ⟨x, h, g, hs, 0, n_pos g hg, fun ⟨name, hc⟩ => ?_, rfl⟩
    have := (hg.ctlAt _ _ _ (by rw [hc]; rfl)).1
    omega

/-- **If the original writes in `R` only, so does the packed program**, at every bundle. -/
theorem safe_packed (hP : POk prog pb segs) (hout : ∀ x, prog[x]? = none → pb.bundle x = none) (hM : ∀ a g, segs a = some g → MemOk g)
    {φ : Nat → Nat} (hφ : Sites segs φ) (hks : KsAt φ ks ks') (H : Safe R Q prog ks G) : SafeP R Q pb ks' (On pb segs G) := by
  -- the block of a state in it
  have call : ∀ x, Bdy segs G x → ∀ (g : Seg prog pb x.pc), segs x.pc = some g → ∀ name, g.tail = .call name →
      (∀ n, n + 3 ≤ g.n → iter pb n x = setC (runBuns g.pos g.ys n x) (g.addr n) none x.rs false x.lc ∧ SameOut R x.mem (iter pb n x).mem) ∧
      ∃ eff', ks'.lookup name = some eff' ∧ Bdy segs G (hopP pb.next eff' (iter pb (g.n - 3) x)) ∧
        HopOk (fun a => R a ∨ Q name a) (outAt name (runOps [.nop, .nop] (age (iter pb (g.n - 3) x)))) x.mem (hopP pb.next eff' (iter pb (g.n - 3) x)).mem := by
    intro x h g hs name htl
    have hg := hP.ok _ g hs
    have hbk : g.tail.back = 3 := by rw [htl]; rfl
    have hops : g.tail.ops = [.jsrExt name, .nop, .nop] := by rw [htl]; rfl
    have hlen : g.len = g.B.length + 3 := by unfold Seg.len; rw [hops]; simp
    have hxl := xs_len g hg
    have hhead := fun k (hk : k ≤ g.B.length) => orig_head g hg x rfl h.jump h.trap k (by omega) (fun _ => hk)
    have hB := fun k (hk : k ≤ g.B.length) => H.iter h.run k fun i hi => by rw [hhead i (by omega)]; rfl
    refine ⟨fun n hn => ?_, ?_⟩
    · have e := pack_head g hg x rfl h.jump h.trap n (by omega)
      refine ⟨e, ?_⟩
      obtain ⟨i, hi, hm⟩ := hM _ g hs x h.quiet n (by omega)
      have hm' : (iter pb n x).mem = (runBuns g.pos g.ys n x).mem := by rw [e]; rfl
      rw [hm', hm]
      -- the ops from the call on do nothing
      have : (runOps (g.xs.take i) x).mem = (runOps (g.xs.take (min i g.B.length)) x).mem := by
        rcases Nat.le_total i g.B.length with h | h
        · rw [Nat.min_eq_left h]
        · rw [Nat.min_eq_right h]
          unfold Seg.xs
          rw [htl, List.take_append, List.take_of_length_le h, List.take_append_of_le_length (Nat.le_refl _), List.take_length, runOps_app]
          generalize runOps g.B x = z
          have : ∀ k, (runOps ((Tail.call name).data.take k) z).mem = z.mem
            | 0 | 1 | 2 => rfl
            | k + 3 => by simp [Tail.data, runOps]; rfl
          exact this _
      rw [this, ← runBuns_id_take g.xs _ (by omega) x]
      have := (hB (min i g.B.length) (Nat.min_le_right _ _)).2
      rw [hhead _ (Nat.min_le_right _ _)] at this
      exact this
    · have hp0 : prog[x.pc + g.B.length]? = some (.jsrExt name) := by
        rw [hg.orig _ (by omega), hops, List.getElem?_append_right (Nat.le_refl _)]; simp
      have hxt : (iter (ofArr prog) (g.B.length + 1) x).trap = true ∧ (iter (ofArr prog) (g.B.length + 1) x).pc = x.pc + g.B.length + 1 := by
        rw [iter_succ, hhead _ (Nat.le_refl _)]
        simp only [oneP, setC, ofArr, hp0, Option.map_some, Bool.false_eq_true, if_false]
        exact ⟨rfl, rfl⟩
      obtain ⟨g1, o1⟩ := H.iter h.run (g.B.length + 1) fun i hi => by rw [hhead i (by omega)]; rfl
      obtain ⟨name', eff, hn', hk, g2, o2⟩ := H.hop _ g1 hxt.1
      rw [hxt.2, show x.pc + g.B.length + 1 - 1 = x.pc + g.B.length by omega, hp0] at hn'
      simp only [Option.some.injEq, Op.jsrExt.injEq] at hn'
      subst hn'
      -- an effect that ends in a trap: no call stands before its return address
      have hut : (hopState eff (iter (ofArr prog) (g.B.length + 1) x)).trap = false := by
        by_cases hu : (hopState eff (iter (ofArr prog) (g.B.length + 1) x)).trap = true
        · exfalso
          obtain ⟨_, _, hn, -⟩ := H.hop _ g2 hu
          have hp : (hopState eff (iter (ofArr prog) (g.B.length + 1) x)).pc = x.pc + (g.B.length + 2) + 1 := by
            show (iter (ofArr prog) (g.B.length + 1) x).pc + 2 = _
            rw [hxt.2]; omega
          rw [hp, Nat.add_sub_cancel, hg.orig _ (by omega), hops, List.getElem?_append_right (by omega)] at hn
          simp at hn
        · simpa using hu
      obtain ⟨-, -, -, -, c5, c6, c7, c8, crs, -⟩ :=
        seg_call g hg x rfl h.quiet h.jump h.trap (h.room _ _ hp0) name htl (hφ _ g name hs htl) hks hk hut
      obtain ⟨⟨eff', hk', hat⟩, -⟩ := hks name eff hk
      refine ⟨eff', hk', ?_⟩
      -- the registers at the entry are the same too: the hop with an effect that keeps them
      have er := seg_hop g hg x rfl h.quiet h.jump h.trap name htl (hφ _ g name hs htl) (eff := fun s => { s with pc := 0 }) (eff' := fun s => { s with pc := 0 }) fun _ _ => rfl
      have ea := congrArg Backend.St.a er
      have eg := congrArg Backend.St.g er
      have em := congrArg Backend.St.mem er
      rw [seg_hop g hg x rfl h.quiet h.jump h.trap name htl (hφ _ g name hs htl) hat]
      exact ⟨⟨g2, by rw [c8]; exact hP.fall _ g hs, c5, c6, c7, by rw [crs]; exact h.rs, by rw [crs]; exact h.room⟩, ⟨(o1.mono fun _ => .inl).trans o2.same, fun a q => o2.out a (by refine outAt_regs ?_ ?_ ?_ a q; exact ea; exact eg; exact em)⟩⟩
  have plain : ∀ x, Bdy segs G x → ∀ (g : Seg prog pb x.pc), segs x.pc = some g → (∀ name, g.tail ≠ .call name) →
      ∀ n, n ≤ g.n → SameOut R x.mem (iter pb n x).mem ∧ (n < g.n → (iter pb n x).pc = g.addr n ∧ (iter pb n x).trap = false) := by
    intro x h g hs hc n hn
    have hg := hP.ok _ g hs
    obtain ⟨h1, h2, -⟩ := h.next hP H hs hc
    obtain ⟨m1, m2⟩ := pack_mem g hg x rfl h.quiet h.jump h.trap hc h1 n hn
    obtain ⟨i, hi, hm⟩ := hM _ g hs x h.quiet n hn
    rw [m1, hm, ← orig_mem g hg x rfl h.jump h.trap hc h1 i hi]
    exact ⟨h2 i (by rw [xs_len g hg] at hi; exact hi), m2⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro y (⟨h, -⟩ | ⟨x, h, g, hs, n, hn, hc, rfl⟩)
    · exact h
    · by_cases hcall : ∃ name, g.tail = .call name
      · obtain ⟨name, htl⟩ := hcall
        rw [((call x h g hs name htl).1 n (hc ⟨name, htl⟩)).1]; rfl
      · exact ((plain x h g hs (fun name e => hcall ⟨name, e⟩) n (by omega)).2 hn).2
  · rintro y (⟨h, h'⟩ | ⟨x, h, g, hs, n, hn, hc, rfl⟩) hno
    · have e : oneP pb y = y := by simp [oneP, h, h']
      rw [e]; exact ⟨.inl ⟨h, h'⟩, .refl _⟩
    · have hg := hP.ok _ g hs
      rw [← iter_succ]
      by_cases hcall : ∃ name, g.tail = .call name
      · obtain ⟨name, htl⟩ := hcall
        have hn3 := hc ⟨name, htl⟩
        obtain ⟨c1, -⟩ := call x h g hs name htl
        by_cases he : n + 3 = g.n
        · exfalso
          obtain ⟨-, -, -, ⟨b, hb, hbc⟩, -⟩ := hg.ctlAt _ _ _ (by rw [htl]; rfl)
          refine hno name ⟨by rw [(c1 n hn3).1]; rfl, b, ?_, hbc⟩
          rw [(c1 n hn3).1, show n = g.n - 3 by omega]; exact hb
        · exact ⟨.inr ⟨x, h, g, hs, n + 1, by omega, fun _ => by omega, rfl⟩, (c1 n hn3).2.symm.trans (c1 (n + 1) (by omega)).2⟩
      · have hc' : ∀ name, g.tail ≠ .call name := fun name e => hcall ⟨name, e⟩
        refine ⟨?_, (plain x h g hs hc' n (by omega)).1.symm.trans (plain x h g hs hc' (n + 1) (by omega)).1⟩
        by_cases he : n + 1 = g.n
        · rw [he]; exact (h.next hP H hs hc').2.2.on hP hout
        · exact .inr ⟨x, h, g, hs, n + 1, by omega, fun hh => absurd hh hcall, rfl⟩
  · rintro y name (⟨-, h'⟩ | ⟨x, h, g, hs, n, hn, hc, rfl⟩) hat
    · obtain ⟨-, b, hb, -⟩ := hat
      rw [h'] at hb; cases hb
    · have hg := hP.ok _ g hs
      by_cases hcall : ∃ name, g.tail = .call name
      · obtain ⟨nm, htl⟩ := hcall
        have hn3 := hc ⟨nm, htl⟩
        obtain ⟨c1, eff', hk', c2, c3⟩ := call x h g hs nm htl
        by_cases he : n + 3 = g.n
        · obtain rfl : n = g.n - 3 := by omega
          obtain ⟨-, -, -, ⟨b, hb, hbc⟩, -⟩ := hg.ctlAt _ _ _ (by rw [htl]; rfl)
          obtain ⟨-, b', hb', hbc'⟩ := hat
          have e1 := (c1 _ hn3).1
          rw [e1] at hb'
          have hb' : pb.bundle (g.addr (g.n - 3)) = some b' := hb'
          rw [hb] at hb'; cases hb'
          rw [hbc] at hbc'
          simp only [List.cons.injEq, Op.jsrExt.injEq, and_true] at hbc'
          subst hbc'
          refine ⟨?_, eff', hk', c2.on hP hout, ⟨((c1 _ hn3).2.symm.mono fun _ => .inl).trans c3.same, c3.out⟩⟩
          rw [e1]
          refine h.room (x.pc + g.B.length) nm ?_
          have hl : (g.B ++ g.tail.ops).length = g.len := rfl
          rw [hg.orig _ (by rw [← hl, htl]; simp [Tail.ops]), htl, List.getElem?_append_right (Nat.le_refl _)]; simp [Tail.ops]
        · exact absurd hat (not_call g hg hn (fun _ => he) (by rw [(c1 n hn3).1]; rfl) name)
      · have hc' : ∀ name, g.tail ≠ .call name := fun name e => hcall ⟨name, e⟩
        exact absurd hat (not_call g hg hn (fun hh => absurd hh hcall) ((plain x h g hs hc' n (by omega)).2 hn).1 name)

omit [Vspa.Backend.Outs] in
/-- Blocks that the certificate's check accepts have `MemOk`. -/
theorem memOk_of_check {bl : List Blk} (h : check bl = true) (a : Nat) (g : Seg (opsOf bl).toArray (pbOf bl) a) (hg : segsOf bl a = some g) :
    MemOk g := by
  simp only [check, Bool.and_eq_true] at h
  have hck := List.all_eq_true.mp h.1.1
  have hs := locate_spec bl 0 a (Nat.zero_le _) fun b hb => (b.good_of_check (hck b hb)).pos_len
  unfold segsOf at hg
  revert hs hg
  cases locate bl 0 a with
  | none => intro hg; cases hg
  | some v =>
    obtain ⟨a', b⟩ := v
    intro hg hs
    simp only at hg
    split at hg
    · obtain rfl := Option.some.inj hg
      obtain ⟨f, -, -, h3, h4⟩ := b.mem_order (hck b hs.1)
      exact fun s hq n _ => ⟨f n, h3 n, h4 s hq n⟩
    · cases hg

/-- **`safe_packed` for a checked program.** -/
theorem safe_packed_of_check {bl : List Blk} (h : check bl = true) (hout : ∀ x, (opsOf bl).toArray[x]? = none → (pbOf bl).bundle x = none)
    {ks : List (String × (Backend.St → Backend.St))} (hks : KsOk ks) {G : Backend.St → Prop} (H : Safe R Q (opsOf bl).toArray ks G) :
    SafeP R Q (pbOf bl) ks (On (pbOf bl) (segsOf bl) G) := by
  obtain ⟨φ, hφ⟩ := (pok_of_check bl h).sites
  exact safe_packed (pok_of_check bl h) hout (memOk_of_check h) hφ (hks.at φ) H

end Vspa.Pack.MemRun
