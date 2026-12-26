/-
One bundle of a line kernel, continued: writes to the registers, loads and stores (docs/PROOFS.md, "Line kernels").
-/
import VspaModel.Proofs.LineStep

namespace Vspa.Machine.Lines
open Vspa.Proofs
open Vspa.Machine.Walk
open Vspa.Arith.Lane (Prec SignMod wrConv cmadLane zero)

/-! ## `wr` and `ld.normal` -/

/-- Only the VRA and the notes differ. -/
def VraNote (t t' : St) : Prop := ∃ n, VraOnly { t with notes := n } t'

theorem Rel.vraUp {e : Env} {T : Int} {d : D} {t t' : St} (h : Rel e T d t) (k : VraNote t t') (v : List V) (hl : v.length = 16)
    (hv : ∀ i : Nat, i < 16 → VOk e T 16 (v[i]?.getD (.bad ⟨0, 0⟩)) (fun j => t'.vraWord (i / 2) (16 * (i % 2) + j)))
    (hp : ∀ i : Nat, i < 16 → POk e T (v[i]?.getD (.bad ⟨0, 0⟩)) (fun j => t'.vraWord (i / 2) (16 * (i % 2) + j))) :
    Rel e T { d with vra := v } t' ∧ Kept d { d with vra := v } t t' := by
  obtain ⟨n, k1, k2, k3⟩ := k
  have vs : t'.vra.size = 256 := k2.trans h.vs
  have us : t'.vraU.size = 512 := k3.trans h.us
  clear k3
  revert hv hp vs us
  generalize t'.vra = a at k1
  generalize t'.vraU = b at k1
  subst k1
  intro hv hp vs us
  exact ⟨{ h with vs := vs, us := us, vl := hl, vra := hv, part := hp }, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem VOk.np {e : Env} {T : Int} {v : V} {f : Nat → Word} (h : ∀ m x, v ≠ .part m x) : POk e T v f := fun m x hx => absurd hx (h m x)

theorem setReg_get (v : List V) (r : Nat) (x y : V) (hr : r < 8) (hl : v.length = 16) (i : Nat) :
    (setReg v r x y)[i]?.getD (.bad ⟨0, 0⟩) = if i = 2 * r then x else if i = 2 * r + 1 then y else v[i]?.getD (.bad ⟨0, 0⟩) := by
  unfold setReg
  by_cases h : i = 2 * r + 1
  · subst h
    rw [List.getElem?_set_self (by rw [List.length_set]; omega), if_neg (by omega), if_pos rfl]; rfl
  · rw [List.getElem?_set_ne (Ne.symm h)]
    by_cases k : i = 2 * r
    · subst k; rw [List.getElem?_set_self (by omega), if_pos rfl]; rfl
    · rw [List.getElem?_set_ne (Ne.symm k), if_neg k, if_neg h]

/-- A register written, of which only the beginning may be known. -/
theorem Rel.wrP {e : Env} {T : Int} {d : D} {t t' : St} (h : Rel e T d t) (k : VraNote t t') (r : Nat) (hr : r < 8) (x y : V)
    (ho : ∀ r' w, r' < 8 → w < 32 → r' ≠ r → t'.vraWord r' w = t.vraWord r' w) (hx : VOk e T 16 x (fun j => t'.vraWord r (16 * 0 + j)))
    (hy : VOk e T 16 y (fun j => t'.vraWord r (16 * 1 + j))) (px : POk e T x (fun j => t'.vraWord r (16 * 0 + j))) (py : POk e T y (fun j => t'.vraWord r (16 * 1 + j))) : Rel e T { d with vra := setReg d.vra r x y } t' ∧ Kept d { d with vra := setReg d.vra r x y } t t' := by
  refine h.vraUp k _ (by unfold setReg; rw [List.length_set, List.length_set]; exact h.vl) (fun i hi => ?_) fun i hi => ?_
  all_goals rw [setReg_get _ _ _ _ hr h.vl]
  rotate_left
  · by_cases h1 : i = 2 * r
    · rw [if_pos h1, show i / 2 = r by omega, show i % 2 = 0 by omega]; exact px
    · rw [if_neg h1]
      by_cases h2 : i = 2 * r + 1
      · rw [if_pos h2, show i / 2 = r by omega, show i % 2 = 1 by omega]; exact py
      · rw [if_neg h2]
        intro m z hz j hj hm
        dsimp only
        rw [ho _ _ (by omega) (by omega) (by omega)]
        exact h.part i hi m z hz j hj hm
  by_cases h1 : i = 2 * r
  · rw [if_pos h1, show i / 2 = r by omega, show i % 2 = 0 by omega]; exact hx
  · rw [if_neg h1]
    by_cases h2 : i = 2 * r + 1
    · rw [if_pos h2, show i / 2 = r by omega, show i % 2 = 1 by omega]; exact hy
    · rw [if_neg h2]
      intro z hz j hj
      dsimp only
      rw [ho _ _ (by omega) (by omega) (by omega)]
      exact h.vra i hi z hz j hj

/-- No half of which only the beginning is known. -/
def V.whole : V → Bool
  | .part _ _ => false
  | _ => true

theorem whole_ok {e : Env} {T : Int} {v : V} {f : Nat → Word} (h : v.whole = true) : POk e T v f := fun m x hx => by rw [hx] at h; cases h

theorem wrV_whole (m : WrMode) (p : Option Prec) (pc h : Nat) (v : V) : (wrV m p pc h v).whole = true := by cases p <;> cases v <;> rfl

theorem Rel.wr {e : Env} {T : Int} {d : D} {t t' : St} (h : Rel e T d t) (k : VraNote t t') (r : Nat) (hr : r < 8) (x y : V)
    (ho : ∀ r' w, r' < 8 → w < 32 → r' ≠ r → t'.vraWord r' w = t.vraWord r' w) (hx : VOk e T 16 x (fun j => t'.vraWord r (16 * 0 + j)))
    (hy : VOk e T 16 y (fun j => t'.vraWord r (16 * 1 + j))) (px : x.whole = true := by first | rfl | exact wrV_whole _ _ _ _ _) (py : y.whole = true := by first | rfl | exact wrV_whole _ _ _ _ _) :
    Rel e T { d with vra := setReg d.vra r x y } t' ∧ Kept d { d with vra := setReg d.vra r x y } t t' :=
  h.wrP k r hr x y ho hx hy (whole_ok px) (whole_ok py)

theorem bad_ok {e : Env} {T : Int} {n : Nat} {w : Why} {f : Nat → Word} : VOk e T n (.bad w) f := fun _ h => nomatch h

/-- The result that a `wr` finds, with its format. -/
def OpW (e : Env) (T : Int) (p : Prec) (x : Au) (y : OpRes) : Prop := OpOk e T x y ∧ y.vprec = p

theorem wrOps_ok {e : Env} {T : Int} {d : D} {s : St} (h : Rel e T d s) : Pre (OpW e T s.vHist.h6) (OldOk d.old) d.ops s.wrOps := by
  have := Pre.map (Q := OldOk d.old) (g := OpW e T s.vHist.h6) id (fun o : OpRes => { o with vprec := s.vHist.h6 }) (fun x y (k : OpOk e T x y) => ⟨k, rfl⟩)
    (fun k hk a ha o ho => by
      cases k with
      | nil => cases ho
      | cons y k => cases ho; exact hk a ha y rfl) _ _ h.ops
  rwa [List.map_id] at this

theorem h6_of {e : Env} {T : Int} {d : D} {s : St} (h : Rel e T d s) (p : Prec) (hp : d.vh[5]?.getD none = some p) : s.vHist.h6 = p := by
  have := h.vh 5 p hp
  unfold hist at this
  exact Option.some.inj this

theorem VraOnly.note {t t' : St} (h : VraOnly t t') : VraNote t t' := ⟨t.notes, h⟩

theorem doWrHl_some (s : St) (hs : s.vra.size = 256) (ops : List OpRes) (r h pc : Nat) (hr : r < 8) (o : OpRes) (ho : ops.find? (fun o => 4 ≤ o.age) = some o) :
    ∃ t, doWrHl s ops r h pc = .ok t ∧ VraNote s t ∧ (∀ r' w, r' < 8 → w < 32 → r' ≠ r → t.vraWord r' w = s.vraWord r' w) ∧
      (o.vprec = .single → ∀ w, w < 32 → t.vraWord r w = o.v[2 * w]!) ∧
      (o.vprec ≠ .single → ∀ w, w < 32 → t.vraWord r w = if 16 * (h % 2) ≤ w ∧ w < 16 * (h % 2) + 16 then
        mergeHalves (conv o.vprec o.v[2 * (2 * (w - 16 * (h % 2)))]!) (conv o.vprec o.v[2 * (2 * (w - 16 * (h % 2)) + 1)]!) else s.vraWord r w) := by
  have r8 : r = r % 8 := by omega
  have half : o.vprec ≠ .single → ∃ t, doWrHl s ops r h pc = .ok t ∧ t = (List.range (2 * 16)).foldl
      (fun t i => t.setVraHalf r (2 * (16 * (h % 2)) + i) (conv o.vprec o.v[2 * i]!) o.u[2 * i]!) s := by
    intro hp
    refine ⟨_, ?_, rfl⟩
    unfold doWrHl
    rw [ho]
    dsimp only
    rw [show 2 * (16 * (h % 2)) = 32 * (h % 2) by omega]
    cases hq : o.vprec with
    | single => exact absurd hq hp
    | half => rfl
    | halfFixed => rfl
  by_cases hp : o.vprec = .single
  · obtain ⟨a, b⟩ := words_set s hs r (fun i => o.v[2 * i]!) (fun i => o.u[2 * i]!) 32 (Nat.le_refl _)
    refine ⟨_, ?_, a.note, fun r' w hr' hw hn => (b r' w hr' hw).trans (if_neg fun k => hn (k.1.trans r8.symm)), fun _ w hw => (b r w hr hw).trans (if_pos ⟨r8, hw⟩), fun k => absurd hp k⟩
    unfold doWrHl
    rw [ho]
    dsimp only
    rw [hp]; rfl
  · obtain ⟨t, h1, h2⟩ := half hp
    obtain ⟨a, b⟩ := halves_fold s hs r (16 * (h % 2)) (fun i => conv o.vprec o.v[2 * i]!) (fun i => o.u[2 * i]!) 16 (by omega)
    rw [← h2] at a b
    refine ⟨t, h1, a.note, fun r' w hr' hw hn => (b r' w hr' hw).trans (if_neg fun k => hn (k.1.trans r8.symm)), fun k => absurd k hp, fun _ w hw => (b r w hr hw).trans ?_⟩
    by_cases k : 16 * (h % 2) ≤ w ∧ w < 16 * (h % 2) + 16
    · rw [if_pos k, if_pos ⟨r8, k⟩]
    · rw [if_neg k, if_neg fun j => k j.2]

theorem doWr_none (s : St) (hs : s.vra.size = 256) (ops : List OpRes) (md : WrMode) (hw : isWrFft md = false) (r h pc : Nat) (hr : r < 8) (ho : ops.find? (fun o => 4 ≤ o.age) = none) :
    ∃ t, (match md with | .straight => doWr s ops .straight r pc | .hlinecplx => doWrHl s ops r h pc | .fft _ => .ok s) = .ok t ∧ VraNote s t ∧
      ∀ r' w, r' < 8 → w < 32 → r' ≠ r → t.vraWord r' w = s.vraWord r' w := by
  have r8 : r = r % 8 := by omega
  obtain ⟨a, b⟩ := wr_any s hs r (s.notes.push s!"pc {pc}: wr before any AU op (unknown V)")
  refine ⟨_, ?_, ⟨_, a⟩, fun r' w hr' hw hn => b r' w hr' hw fun k => hn (k.trans r8.symm)⟩
  cases md with
  | straight => dsimp only; unfold doWr; rw [ho]; rfl
  | hlinecplx => dsimp only; unfold doWrHl; rw [ho]; rfl
  | fft => cases hw

theorem wr_phase (c : Ctx) (ins : List Instr) (t t' : St) (md : WrMode) (hw : isWrFft md = false) (h : (match md with
      | .straight => doWr t c.s0.wrOps .straight (c.s0.rag[pV]!.ptr / 64 % 8) c.pc
      | .hlinecplx => doWrHl t c.s0.wrOps (c.s0.rag[pV]!.ptr / 64 % 8) (c.s0.rag[pV]!.ptr % 64 / 32) c.pc
      | .fft _ => .ok t) = .ok t') : phaseVra c ins t (.wr md) = .ok t' := by
  cases md <;> first | (cases hw; done) | (unfold phaseVra; dsimp only [lineHalves] at h ⊢; rw [h]; rfl)

theorem fftWord_lt (line : Bool) (n j : Nat) (hn : n ≤ 4) (hj : j < 32) : fftWord line n j < 32 := by
  have : ∀ (n : Fin 5) (j : Fin 32), fftWord true n.val j.val < 32 ∧ fftWord false n.val j.val < 32 := by decide
  obtain ⟨a, b⟩ := this ⟨n, by omega⟩ ⟨j, hj⟩
  cases line
  · exact b
  · exact a

/-! ### `ld.h2l` and `ld.l2h` -/

/-- Half-word `i` of a line that was loaded. -/
def lnHalf (L : Landing) (i : Nat) : BitVec 16 :=
  let w := L.line[i / 2]!
  if i % 2 == 0 then w.setWidth 16 else (w >>> 16).setWidth 16

theorem merge_word (v : Word) : mergeHalves (v.setWidth 16) ((v >>> 16).setWidth 16) = v := by
  unfold mergeHalves
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_setWidth, BitVec.getElem_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 16
  · simp [h, BitVec.getLsbD_eq_getElem hi]
  · rw [show 16 + (i - 16) = i by omega, BitVec.getLsbD_eq_getElem hi]
    simp [h]; omega

theorem lnHalf_pair (L : Landing) (n : Nat) : mergeHalves (lnHalf L (2 * n)) (lnHalf L (2 * n + 1)) = L.line[n]! := by
  unfold lnHalf
  rw [show 2 * n / 2 = n by omega, show (2 * n + 1) / 2 = n by omega, show (2 * n % 2 == 0) = true by rw [beq_iff_eq]; omega, show ((2 * n + 1) % 2 == 0) = false by rw [beq_eq_false_iff_ne]; omega]
  exact merge_word _

def highSt (L : Landing) (r : Nat) (s : St) : St := (List.range (lineHalves - L.off)).foldl (fun t i => t.setVraHalf r i (lnHalf L (i + L.off)) L.lineU[(i + L.off) / 2]!) s
def lowSt (L : Landing) (r : Nat) (s : St) : St := (List.range L.off).foldl (fun t i => t.setVraHalf r (lineHalves - L.off + i) (lnHalf L i) L.lineU[i / 2]!) s

theorem high_word (L : Landing) (k : Nat) (hk : k < 32) (hL : L.off = 2 * k) (r : Nat) (s : St) (hs : s.vra.size = 256) :
    VraOnly s (highSt L r s) ∧ ∀ r' w, r' < 8 → w < 32 → (highSt L r s).vraWord r' w = if r' = r % 8 ∧ w < 32 - k then L.line[w + k]! else s.vraWord r' w := by
  obtain ⟨a, b⟩ := halves_fold s hs r 0 (fun i => lnHalf L (i + L.off)) (fun i => L.lineU[(i + L.off) / 2]!) (32 - k) (by omega)
  have e : highSt L r s = (List.range (2 * (32 - k))).foldl (fun t i => t.setVraHalf r (2 * 0 + i) (lnHalf L (i + L.off)) L.lineU[(i + L.off) / 2]!) s := by
    unfold highSt
    rw [show lineHalves - L.off = 2 * (32 - k) by rw [show lineHalves = 64 from rfl]; omega]
    simp only [Nat.mul_zero, Nat.zero_add]
  rw [e]
  refine ⟨a, fun r' w h1 h2 => (b r' w h1 h2).trans ?_⟩
  by_cases h : r' = r % 8 ∧ w < 32 - k
  · rw [if_pos h, if_pos ⟨h.1, by omega, by omega⟩, hL, show 2 * (w - 0) + 2 * k = 2 * (w + k) by omega, show 2 * (w - 0) + 1 + 2 * k = 2 * (w + k) + 1 by omega]
    exact lnHalf_pair L _
  · rw [if_neg h, if_neg fun j => h ⟨j.1, by omega⟩]

theorem low_word (L : Landing) (k : Nat) (hk : k < 32) (hL : L.off = 2 * k) (r : Nat) (s : St) (hs : s.vra.size = 256) :
    VraOnly s (lowSt L r s) ∧ ∀ r' w, r' < 8 → w < 32 → (lowSt L r s).vraWord r' w = if r' = r % 8 ∧ 32 - k ≤ w then L.line[w + k - 32]! else s.vraWord r' w := by
  obtain ⟨a, b⟩ := halves_fold s hs r (32 - k) (fun i => lnHalf L i) (fun i => L.lineU[i / 2]!) k (by omega)
  have e : lowSt L r s = (List.range (2 * k)).foldl (fun t i => t.setVraHalf r (2 * (32 - k) + i) (lnHalf L i) L.lineU[i / 2]!) s := by
    unfold lowSt
    rw [show lineHalves - L.off = 2 * (32 - k) by rw [show lineHalves = 64 from rfl]; omega, hL]
  rw [e]
  refine ⟨a, fun r' w h1 h2 => (b r' w h1 h2).trans ?_⟩
  by_cases h : r' = r % 8 ∧ 32 - k ≤ w
  · rw [if_pos h, if_pos ⟨h.1, h.2, by omega⟩, show w - (32 - k) = w + k - 32 by omega]
    exact lnHalf_pair L _
  · rw [if_neg h, if_neg fun j => h ⟨j.1, j.2.1⟩]

theorem Ln.half_val {e : Env} {T : Int} {l : Ln} {L : Landing} (h : LineOk e T l L) (q j : Nat) (hq : q < 2) (hj : j < 16) : (l.half q).val e T j = L.line[16 * q + j]! := by
  rw [h.2 _ (by omega)]
  unfold Ln.half
  cases l.fixed <;> rfl

theorem open_ok {e : Env} {T : Int} {d : D} {t : St} {l : Ln} {L : Landing} (h : Rel e T d t) (hL : LineOk e T l L) (r : Nat) :
    Rel e T (openD l (r % 8) d) (highSt L r t) ∧ Kept d (openD l (r % 8) d) t (highSt L r t) := by
  obtain ⟨o1, o2, o3⟩ := hL.1
  obtain ⟨a, b⟩ := high_word L (l.off / 2) (by omega) (by omega) r t h.vs
  have r8 : r % 8 < 8 := Nat.mod_lt _ (by decide)
  have px : ∀ q, q < 2 → POk e T (openV l q) (fun j => (highSt L r t).vraWord (r % 8) (16 * q + j)) := by
    intro q hq m x hx j hj hm
    cases hx
    dsimp only
    rw [b _ _ r8 (by omega), if_pos ⟨rfl, by omega⟩]
    show _ = join _ _ _ _ ((16 * q + j + l.off / 2) % 64)
    rw [Nat.mod_eq_of_lt (by omega)]
    unfold join
    split
    · rw [Ln.half_val hL 0 _ (by decide) (by omega)]; congr 1; omega
    · rw [if_pos (by omega), Ln.half_val hL 1 _ (by decide) (by omega)]; congr 1; omega
  exact h.wrP a.note _ r8 _ _ (fun r' w h1 h2 hn => (b r' w h1 h2).trans (if_neg fun k => hn k.1)) (fun _ h => nomatch h) (fun _ h => nomatch h) (px 0 (by decide)) (px 1 (by decide))

theorem closeV_whole (pc : Nat) (l : Ln) (q : Nat) (v : V) : (closeV pc l q v).whole = true := by
  unfold closeV
  split
  · split <;> rfl
  · rfl

theorem close_ok {e : Env} {T : Int} {d : D} {t : St} {l : Ln} {L : Landing} (h : Rel e T d t) (hL : LineOk e T l L) (pc r : Nat) :
    Rel e T (closeD pc l (r % 8) d) (lowSt L r t) ∧ Kept d (closeD pc l (r % 8) d) t (lowSt L r t) := by
  obtain ⟨o1, o2, o3⟩ := hL.1
  obtain ⟨a, b⟩ := low_word L (l.off / 2) (by omega) (by omega) r t h.vs
  have r8 : r % 8 < 8 := Nat.mod_lt _ (by decide)
  have hx : ∀ q, q < 2 → VOk e T 16 (closeV pc l q ((d.vra[2 * (r % 8) + q]?).getD (.bad ⟨0, 0⟩))) (fun j => (lowSt L r t).vraWord (r % 8) (16 * q + j)) := by
    intro q hq x hx j hj
    unfold closeV at hx
    split at hx
    · rename_i n k x0 x1 q' hv
      split at hx
      · rename_i hc
        obtain ⟨c1, c2, c3⟩ := hc
        subst c2 c3
        cases hx
        have old := h.part (2 * (r % 8) + q') (by omega) _ _ hv j hj
        rw [show (2 * (r % 8) + q') / 2 = r % 8 by omega, show (2 * (r % 8) + q') % 2 = q' by omega] at old
        dsimp only at old ⊢
        rw [b _ _ r8 (by omega)]
        show _ = join _ _ _ _ ((16 * q' + j + l.off / 2) % 64)
        rw [Nat.mod_eq_of_lt (by omega : 16 * q' + j + l.off / 2 < 64)]
        by_cases hw : 32 - l.off / 2 ≤ 16 * q' + j
        · rw [if_pos ⟨rfl, hw⟩]
          unfold join
          rw [if_neg (by omega), if_neg (by omega)]
          split
          · rw [Ln.half_val hL 0 _ (by decide) (by omega)]; congr 1; omega
          · rw [Ln.half_val hL 1 _ (by decide) (by omega)]; congr 1; omega
        · rw [if_neg fun k => hw k.2, old (by omega)]
          show join _ _ _ _ ((16 * q' + j + l.off / 2) % 64) = _
          rw [Nat.mod_eq_of_lt (by omega : 16 * q' + j + l.off / 2 < 64)]
          unfold join
          split
          · rfl
          · rw [if_pos (by omega), if_pos (by omega)]
      · cases hx
    · cases hx
  exact h.wr a.note _ r8 _ _ (fun r' w h1 h2 hn => (b r' w h1 h2).trans (if_neg fun k => hn k.1)) (hx 0 (by decide)) (hx 1 (by decide)) (closeV_whole ..) (closeV_whole ..)

theorem vra_ok {e : Env} {T : Int} (c : Ctx) (ins : List Instr) {d0 d d' : D} {t : St} (i : Instr) (hi : okIns i = true) (h0 : Rel e T d0 c.s0) (h : Rel e T d t)
    (hror : i = .ror → rorClash c.s0 ins = false) (hd : vraD c.pc d0 d i = .ok d') : ∃ t', phaseVra c ins t i = .ok t' ∧ Rel e T d' t' ∧ Kept d d' t t' := by
  cases i
  case ror =>
    cases hd
    refine ⟨t, ?_, h, .rfl⟩
    unfold phaseVra
    try dsimp only
    rw [hror rfl]
    rfl
  case wr md =>
    unfold vraD at hd
    dsimp only at hd
    split at hd
    · cases hd
    rename_i g hg
    have hr := (h0.rag pV g (by decide) hg).1
    have r8 : g.ptr / 64 % 8 < 8 := Nat.mod_lt _ (by decide)
    obtain ⟨f1, f2⟩ := Pre.find (fun o : Au => 4 ≤ o.age) (fun o : OpRes => 4 ≤ o.age) (fun x y k => k.1.1.le) _ _ (wrOps_ok h0)
    have none_ : isWrFft md = false → (hno : c.s0.wrOps.find? (fun o => 4 ≤ o.age) = none) → ∃ t', phaseVra c ins t (.wr md) = .ok t' ∧
        Rel e T { d with vra := setReg d.vra (g.ptr / 64 % 8) (.bad ⟨c.pc, 3⟩) (.bad ⟨c.pc, 3⟩) } t' ∧ Kept d { d with vra := setReg d.vra (g.ptr / 64 % 8) (.bad ⟨c.pc, 3⟩) (.bad ⟨c.pc, 3⟩) } t t' := by
      intro hwf hno
      obtain ⟨t', k1, k2, k3⟩ := doWr_none t h.vs c.s0.wrOps md hwf (g.ptr / 64 % 8) (g.ptr % 64 / 32) c.pc r8 hno
      exact ⟨t', wr_phase c ins t t' md hwf (by rw [hr]; exact k1), h.wr k2 _ r8 _ _ k3 bad_ok bad_ok⟩
    -- a real result, `wr.straight`
    have real_ : ∀ o, c.s0.wrOps.find? (fun o => 4 ≤ o.age) = some o → o.kind = .real → ∃ t', phaseVra c ins t (.wr .straight) = .ok t' ∧ VraNote t t' ∧
        (∀ r' w, r' < 8 → w < 32 → r' ≠ g.ptr / 64 % 8 → t'.vraWord r' w = t.vraWord r' w) ∧ ∀ w, w < 32 → t'.vraWord (g.ptr / 64 % 8) w = wrWordAny o w := by
      intro o ho hk
      obtain ⟨t', k1, k2, k3⟩ := wr_straight t h.vs c.s0.wrOps (g.ptr / 64 % 8) c.pc o ho hk
      refine ⟨t', wr_phase c ins t t' .straight rfl (by rw [hr]; exact k1), k2.note, fun r' w a b n => (k3 r' w a b).trans (if_neg fun k => n (by omega)), fun w b => (k3 _ w r8 b).trans (if_pos (by omega))⟩
    split at hd
    · rename_i hw
      cases md with
      | straight | hlinecplx => cases hw
      | fft n =>
      have hn4 : n ≤ 4 := by simpa [okIns] using hi
      split at hd
      · cases hd
      · cases hd
      · rename_i x f hx hf hp
        obtain ⟨o, o1, o2, o3⟩ := f1 x hx
        split at hd; · cases hd
        rename_i hcx
        have hk : o.kind = .cplx := o2.2.2.2.2 (by simpa using hcx)
        have hvp : o.vprec = .single := o3.trans (h6_of h0 _ hp)
        have hcr : c.s0.cregD 15 = f := h0.fft f hf
        have ph : ∀ t', doWrFft t c.s0.wrOps c.s0.fftLine n (g.ptr / 64 % 8) (g.ptr % 64) c.pc = .ok t' → phaseVra c ins t (.wr (.fft n)) = .ok t' := by
          intro t' h; unfold phaseVra; dsimp only [lineHalves]; rw [hr, h]; rfl
        have g64 : g.ptr % 64 < 64 := Nat.mod_lt _ (by decide)
        have val : ∀ (line : Bool) (q : Nat), q < 2 → ∀ y, wrV (.fft n) (d0.vh[5]?.getD none) c.pc (q + if line then 0 else 2) x.v = .ok y → ∀ j, j < 16 →
            o.v[2 * fftWord line n (16 * q + j)]! = y.val e T j := by
          intro line q hq z hz j hj
          rw [hp] at hz
          unfold wrV at hz
          split at hz <;> try (cases hz; done)
          rename_i p' y hp' hy
          cases hp'
          cases hz
          refine (o2.2.1 y hy _ (by have := fftWord_lt line n (16 * q + j) hn4 (by omega); omega)).trans ?_
          show _ = y.val e T (2 * fftWord _ n (16 * _ + j))
          cases line
          · rw [decide_eq_false (by simp), show (q + if false = true then 0 else 2) % 2 = q by simp; omega]
          · rw [decide_eq_true (by simpa using hq), show (q + if true = true then 0 else 2) % 2 = q by simp; omega]
        split at hd
        · rename_i hl
          cases hd
          have hline : c.s0.fftLine = true := by show (c.s0.cregD 15 / 4 % 2 == 1) = true; rw [hcr, hl]; rfl
          obtain ⟨t', k1, k2, k3, k4⟩ := wr_fft t h.vs c.s0.wrOps true n (g.ptr / 64 % 8) (g.ptr % 64) c.pc r8 g64 o o1 hk (.inl rfl) hvp
          have at_ : ∀ q, q < 2 → VOk e T 16 (wrV (.fft n) (d0.vh[5]?.getD none) c.pc q x.v) (fun j => t'.vraWord (g.ptr / 64 % 8) (16 * q + j)) := fun q hq z hz j hj =>
            (k3 (16 * q + j) (by omega)).trans (val true q hq z hz j hj)
          exact ⟨t', ph t' (by rw [hline]; exact k1), h.wr k2.note _ r8 _ _ (fun r' w a b n => k4 r' w a b fun j _ k => n k.1) (at_ 0 (by decide)) (at_ 1 (by decide))⟩
        · rename_i hl
          split at hd; · cases hd
          rename_i hlow
          cases hd
          have hline : c.s0.fftLine = false := by
            show (c.s0.cregD 15 / 4 % 2 == 1) = false; rw [hcr, beq_eq_false_iff_ne]; exact hl
          have n2 : n < 2 := by simpa [lowFft] using hlow
          obtain ⟨t', k1, k2, k3, k4⟩ := wr_fft t h.vs c.s0.wrOps false n (g.ptr / 64 % 8) (g.ptr % 64) c.pc r8 g64 o o1 hk (.inr n2) hvp
          refine ⟨t', ph t' (by rw [hline]; exact k1), h.vraUp k2.note _ (by rw [List.length_set, List.length_set]; exact h.vl) (fun i hi z hz j hj => ?_) fun i hi m z hz j hj hm => ?_⟩
          rotate_left
          · by_cases i1 : i = 2 * (g.ptr / 64 % 8 / 2 * 2 + 1) + g.ptr % 64 / 32
            · rw [i1, List.getElem?_set_self (by rw [List.length_set, h.vl]; omega)] at hz
              exact absurd hz fun k => by have := wrV_whole (.fft n) (d0.vh[5]?.getD none) c.pc 3 x.v; rw [show wrV _ _ _ _ _ = _ from k] at this; cases this
            · rw [List.getElem?_set_ne (fun k => i1 k.symm)] at hz
              by_cases i0 : i = 2 * (g.ptr / 64 % 8 / 2 * 2) + g.ptr % 64 / 32
              · rw [i0, List.getElem?_set_self (by rw [h.vl]; omega)] at hz
                exact absurd hz fun k => by have := wrV_whole (.fft n) (d0.vh[5]?.getD none) c.pc 2 x.v; rw [show wrV _ _ _ _ _ = _ from k] at this; cases this
              · rw [List.getElem?_set_ne (fun k => i0 k.symm)] at hz
                rw [← h.part i hi m z hz j hj hm]
                refine k4 _ _ (by omega) (by omega) fun j' hj' k => ?_
                unfold fftReg fftAt at k
                simp only [Bool.false_eq_true, if_false] at k
                omega
          have at_ : ∀ q, q < 2 → i = 2 * (g.ptr / 64 % 8 / 2 * 2 + q) + g.ptr % 64 / 32 → wrV (.fft n) (d0.vh[5]?.getD none) c.pc (q + 2) x.v = .ok z →
              t'.vraWord (i / 2) (16 * (i % 2) + j) = z.val e T j := by
            intro q hq hi' hz
            rw [← val false q hq z hz j hj, ← k3 (16 * q + j) (by omega)]
            unfold fftReg fftAt
            simp only [Bool.false_eq_true, if_false]
            congr 1 <;> omega
          by_cases i1 : i = 2 * (g.ptr / 64 % 8 / 2 * 2 + 1) + g.ptr % 64 / 32
          · rw [i1, List.getElem?_set_self (by rw [List.length_set, h.vl]; omega)] at hz
            exact at_ 1 (by decide) i1 hz
          · rw [List.getElem?_set_ne (fun k => i1 k.symm)] at hz
            by_cases i0 : i = 2 * (g.ptr / 64 % 8 / 2 * 2) + g.ptr % 64 / 32
            · rw [i0, List.getElem?_set_self (by rw [h.vl]; omega)] at hz
              exact at_ 0 (by decide) i0 hz
            · rw [List.getElem?_set_ne (fun k => i0 k.symm)] at hz
              rw [← h.vra i hi z hz j hj]
              refine k4 _ _ (by omega) (by omega) fun j' hj' k => ?_
              unfold fftReg fftAt at k
              simp only [Bool.false_eq_true, if_false] at k
              omega
      · cases hd
    rename_i hwf0
    have hwf : isWrFft md = false := by simpa using hwf0
    clear hwf0
    split at hd
    · cases hwf
    · rename_i hf
      obtain ⟨r, r1, r2⟩ := f2 hf
      split at hd
      · rename_i ho
        cases hd
        cases r with
        | nil => exact none_ hwf r2
        | cons o r =>
          cases hold : d0.old with
          | none => rw [hold] at ho; cases ho
          | some a =>
            rw [hold] at ho
            have ha : 4 ≤ a := by simpa using ho
            obtain ⟨o1, o2⟩ := r1 a hold o rfl
            rw [List.find?_cons, decide_eq_true (by omega : 4 ≤ o.age)] at r2
            obtain ⟨t', k1, k2, k3, _⟩ := real_ o r2 o2
            exact ⟨t', k1, h.wr k2 _ r8 _ _ k3 bad_ok bad_ok⟩
      · cases hd
    · rename_i hf
      cases hd
      cases hfo : c.s0.wrOps.find? (fun o => 4 ≤ o.age) with
      | none => exact none_ hwf hfo
      | some o =>
        obtain ⟨t', k1, k2, k3, _⟩ := doWrHl_some t h.vs c.s0.wrOps (g.ptr / 64 % 8) (g.ptr % 64 / 32) c.pc r8 o hfo
        exact ⟨t', wr_phase c ins t t' .hlinecplx rfl (by rw [hr]; exact k1), h.wr k2 _ r8 _ _ k3 bad_ok bad_ok⟩
    · rename_i x hx
      obtain ⟨o, o1, o2, o3⟩ := f1 x hx
      split at hd
      · cases hd
      rename_i hre
      cases hd
      have hk : o.kind = .real := o2.2.2.1 (by simpa using hre)
      obtain ⟨t', k1, k2, k3, k4⟩ := real_ o o1 hk
      have val : ∀ q, q < 2 → VOk e T 16 (wrV .straight (d0.vh[5]?.getD none) c.pc q x.v) (fun j => t'.vraWord (g.ptr / 64 % 8) (16 * q + j)) := by
        intro q hq z hz j hj
        unfold wrV at hz
        split at hz <;> try (cases hz; done)
        rename_i p y hp hy
        cases hz
        dsimp only
        rw [k4 _ (by omega), straight_word o (y.val e T) (o2.2.1 y hy) q j hq hj, o3, h6_of h0 p hp]
        rfl
      exact ⟨t', k1, h.wr k2 _ r8 _ _ k3 (val 0 (by decide)) (val 1 (by decide))⟩
    · rename_i x hx
      obtain ⟨o, o1, o2, o3⟩ := f1 x hx
      obtain ⟨t', k1, k2, k3, k4, k5⟩ := doWrHl_some t h.vs c.s0.wrOps (g.ptr / 64 % 8) (g.ptr % 64 / 32) c.pc r8 o o1
      have k1 := wr_phase c ins t t' .hlinecplx rfl (by rw [hr]; exact k1)
      split at hd
      · rename_i hp
        cases hd
        have ov : o.vprec = .single := o3.trans (h6_of h0 _ hp)
        have val : ∀ q, q < 2 → VOk e T 16 (wrV .hlinecplx (d0.vh[5]?.getD none) c.pc q x.v) (fun j => t'.vraWord (g.ptr / 64 % 8) (16 * q + j)) := by
          intro q hq z hz j hj
          rw [hp] at hz
          unfold wrV at hz
          split at hz <;> try (cases hz; done)
          rename_i p y hp' hy
          cases hp'
          cases hz
          dsimp only
          exact (k4 ov _ (by omega)).trans (o2.2.1 y hy (2 * (16 * q + j)) (by omega))
        exact ⟨t', k1, h.wr k2 _ r8 _ _ k3 (val 0 (by decide)) (val 1 (by decide))⟩
      · rename_i p hns hp
        cases hd
        have ov : o.vprec = p := o3.trans (h6_of h0 _ hp)
        have hns : p ≠ .single := hns
        have h2 : g.ptr % 64 / 32 % 2 = g.ptr % 64 / 32 := by omega
        refine ⟨t', k1, h.vraUp k2 _ (by rw [List.length_set]; exact h.vl) (fun i hi z hz j hj => ?_) fun i hi m z hz j hj hm => ?_⟩
        all_goals have k5 := k5 (by rw [ov]; exact hns)
        all_goals rw [h2] at k5
        rotate_left
        · dsimp only
          by_cases hin : i = 2 * (g.ptr / 64 % 8) + g.ptr % 64 / 32
          · rw [hin, List.getElem?_set_self (by rw [h.vl]; omega)] at hz
            exact absurd hz fun k => by have := wrV_whole .hlinecplx (d0.vh[5]?.getD none) c.pc 0 x.v; rw [show wrV _ _ _ _ _ = _ from k] at this; cases this
          · rw [List.getElem?_set_ne (fun k => hin k.symm)] at hz
            rw [← h.part i hi m z hz j hj hm]
            dsimp only
            by_cases hrr : i / 2 = g.ptr / 64 % 8
            · rw [hrr, k5 _ (by omega), if_neg (by omega)]
            · exact k3 _ _ (by omega) (by omega) hrr
        dsimp only
        by_cases hin : i = 2 * (g.ptr / 64 % 8) + g.ptr % 64 / 32
        · rw [hin, List.getElem?_set_self (by rw [h.vl]; omega)] at hz
          rw [show i / 2 = g.ptr / 64 % 8 by omega, show i % 2 = g.ptr % 64 / 32 by omega, k5 _ (by omega), if_pos (by omega)]
          change wrV .hlinecplx (d0.vh[5]?.getD none) c.pc 0 x.v = .ok z at hz
          rw [hp] at hz
          unfold wrV at hz
          split at hz <;> try (cases hz; done)
          rename_i p' y hp' hy
          cases hp'
          cases hz
          have v1 : ∀ n, n < 64 → o.v[n]! = y.val e T n := o2.2.1 y hy
          rw [show 16 * (g.ptr % 64 / 32) + j - 16 * (g.ptr % 64 / 32) = j by omega, ov, v1 _ (by omega), v1 _ (by omega)]
          show _ = wrVal .hlinecplx p 0 (y.val e T) j
          unfold wrVal
          dsimp only
          rw [if_neg hns]
        · rw [List.getElem?_set_ne (fun k => hin k.symm)] at hz
          rw [← h.vra i hi z hz j hj]
          dsimp only
          by_cases hrr : i / 2 = g.ptr / 64 % 8
          · rw [hrr, k5 _ (by omega), if_neg (by omega)]
          · exact k3 _ _ (by omega) (by omega) hrr
      · cases hd
        exact ⟨t', k1, h.wr k2 _ r8 _ _ k3 bad_ok bad_ok⟩
  case ldR md r =>
    cases md with
    | h2l | l2h | l2h_h2l | h2l_l2h =>
      unfold vraD at hd
      dsimp only at hd
      split at hd; · cases hd
      rename_i l hl
      cases hd
      obtain ⟨L, l1, l2⟩ := h0.dat l hl
      obtain ⟨o1, o2, o3⟩ := l2.1
      have go : ∀ m : LdMode, phaseVra c ins t (.ldR m r) = .ok (commitLd t L m r) := by
        intro m
        unfold phaseVra
        dsimp only
        rw [l1]
        dsimp only
        rw [show (L.off % 2 == 1) = false by rw [beq_eq_false_iff_ne]; omega, Bool.and_false]
        rfl
      first
      | exact ⟨_, go .h2l, open_ok h l2 r⟩
      | exact ⟨_, go .l2h, close_ok h l2 c.pc r⟩
      | (have a := close_ok h l2 c.pc r
         have b := open_ok a.1 l2 ((r + 1) % 8)
         rw [Nat.mod_mod] at b
         exact ⟨_, go .l2h_h2l, b.1, a.2.trans b.2⟩)
      | (have a := open_ok h l2 r
         have b := close_ok a.1 l2 c.pc ((r + 1) % 8)
         rw [Nat.mod_mod] at b
         exact ⟨_, go .h2l_l2h, b.1, a.2.trans b.2⟩)
    | normal =>
      rw [ldR_normal]
      obtain ⟨a, b⟩ := block_word t h.vs r (ldWord c.s0.dataReg) (ldFlag c.s0.dataReg)
      have r8 : r % 8 < 8 := Nat.mod_lt _ (by decide)
      refine ⟨_, rfl, ?_⟩
      have a' : VraNote t { t with vra := blockMap t.vra 32 (r % 8) 32 (ldWord c.s0.dataReg), vraU := blockMap t.vraU 64 (r % 8) 64 (ldFlag c.s0.dataReg), notes := ldNotes t.notes c.s0.dataReg c.pc } :=
        ⟨ldNotes t.notes c.s0.dataReg c.pc, rfl, a.size, a.sizeU⟩
      have ho := fun r' w (h1 : r' < 8) (h2 : w < 32) (hn : r' ≠ r % 8) => (b r' w h1 h2).trans (if_neg hn)
      have hs := fun w (h2 : w < 32) => (b (r % 8) w r8 h2).trans (if_pos rfl)
      unfold vraD at hd
      dsimp only at hd
      split at hd
      · rename_i l hl
        cases hd
        obtain ⟨L, l1, l2⟩ := h0.dat l hl
        have val : ∀ q, q < 2 → VOk e T 16 (.ok (l.half q)) (fun j => ldWord c.s0.dataReg (16 * q + j)) := by
          intro q hq z hz j hj
          cases hz
          dsimp only
          rw [l1]
          show L.line[16 * q + j]! = _
          rw [l2.2 _ (by omega)]
          unfold Ln.half
          cases l.fixed <;> rfl
        refine h.wr a' _ r8 _ _ ho (fun z hz j hj => ?_) (fun z hz j hj => ?_)
        · exact (hs _ (by omega)).trans (val 0 (by decide) z hz j hj)
        · exact (hs _ (by omega)).trans (val 1 (by decide) z hz j hj)
      · cases hd
        exact h.wr a' _ r8 _ _ ho bad_ok bad_ok
  all_goals first | (cases hi; done) | (cases hd; exact ⟨t, rfl, h, .rfl⟩)

/-! ## The buffers -/

/-- Lines of the output. -/
def Shape.lines (sh : Shape) (m : Nat) : Nat := sh.outU * m + sh.rest

/-- The line of the inputs that `want` is about in line `i` of the output: `i`, and for a sum the one behind the last. -/
def Shape.at (sh : Shape) (m i : Nat) : Nat := if sh.sum.isSome then sh.unit * m else i
/-- Lines of an input. -/
def Buf.lines (sh : Shape) (b : Buf) (m : Nat) : Nat := if b.fixed then b.ahead else sh.unit * m + b.ahead

/-- The lines of the inputs at the entry. -/
def lineEnv (E : St) (sh : Shape) : Env := fun b i w => E.memWord ((E.reg (sh.bufs[b]?.getD default).ptr).toNat / 2 + 32 * i + w)

/-- The same, with the sum. -/
def env (E : St) (sh : Shape) : Env := (lineEnv E sh).withSum sh.sum

/-- What the caller promises: the pointers are at the start of a line, the buffers end before the address space does, and an input is apart from the output unless the
kernel may write over it and both start at one address. -/
structure Room (E : St) (sh : Shape) (m : Nat) : Prop where
  out : (E.reg sh.out).toNat % 64 = 0 ∧ (E.reg sh.out).toNat + 64 * sh.lines m ≤ 2 ^ 32
  bufs : ∀ b ∈ sh.bufs, (E.reg b.ptr).toNat % 64 = 0 ∧ (E.reg b.ptr).toNat + 64 * b.lines sh m ≤ 2 ^ 32 ∧
    ((b.over = true ∧ b.fixed = false ∧ E.reg b.ptr = E.reg sh.out) ∨ (E.reg b.ptr).toNat + 64 * b.lines sh m ≤ (E.reg sh.out).toNat ∨
      (E.reg sh.out).toNat + 64 * sh.lines m ≤ (E.reg b.ptr).toNat)

/-- The line that store `n` of all rounds writes. -/
def Shape.spot (sh : Shape) (n : Nat) : Nat := if sh.order.isEmpty then n else sh.outU * (n / sh.outU) + sh.order.getD (n % sh.outU) 0

/-- What the stores need to know of the order. -/
structure SpotOk (sh : Shape) (m : Nat) : Prop where
  lt : ∀ n, n < sh.lines m → sh.spot n < sh.lines m
  inj : ∀ n n', sh.spot n = sh.spot n' → n = n'
  onto : ∀ i, i < sh.lines m → ∃ n, n < sh.lines m ∧ sh.spot n = i
  one : sh.many = false → ∀ n, sh.spot n = n
  int : ∀ (d : Nat) (k : Int) (n : Nat), (n : Int) = (sh.outU * d : Nat) + k → (sh.spot n : Int) = (sh.outU * d : Nat) + sh.spotI k

/-- Word `j` of the wanted line, where `ld b 0` is line `i` of an input. -/
def wantW (e : Env) (sh : Shape) (i j : Nat) : Word :=
  if sh.many then
    let p := (sh.outs[i % sh.outU]?).getD (.nil, .nil)
    let t : Nat := sh.unit * (i / sh.outU)
    if j < 16 then p.1.val e t j else p.2.val e t (j - 16)
  else if j < 16 then sh.want.1.val e i j else sh.want.2.val e i (j - 16)

theorem Shape.outU_many {sh : Shape} (h : sh.many = true) : sh.outU = sh.outs.length ∧ 0 < sh.outU := by
  unfold Shape.many at h
  unfold Shape.outU
  rw [Bool.and_eq_true] at h
  have h1 : sh.sum.isSome = false := by simpa using h.1
  have h2 : sh.outs.isEmpty = false := by simpa using h.2
  rw [h1, h2]
  refine ⟨rfl, ?_⟩
  show 0 < sh.outs.length
  cases ho : sh.outs with
  | nil => rw [ho] at h2; cases h2
  | cons => simp

theorem spot_ok {sh : Shape} (h : sh.okOrder = true) (m : Nat) : SpotOk sh m := by
  cases he : sh.order.isEmpty with
  | true =>
    have e : ∀ n, sh.spot n = n := fun n => by unfold Shape.spot; rw [he]; rfl
    exact ⟨fun n h => by rw [e]; exact h, fun n n' h => by rwa [e, e] at h, fun i h => ⟨i, h, e i⟩, fun _ => e, fun d k n h => by unfold Shape.spotI; rw [e, he]; exact h⟩
  | false =>
    unfold Shape.okOrder at h
    rw [he] at h
    simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, List.contains_iff_mem, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, p1⟩, p2⟩, h4⟩ := h
    obtain ⟨u1, u2⟩ := Shape.outU_many h1
    rw [← u1] at p1 h3 h4
    have e : ∀ n, sh.spot n = sh.outU * (n / sh.outU) + sh.order.getD (n % sh.outU) 0 := fun n => by unfold Shape.spot; rw [he]; rfl
    have hlt : ∀ n, sh.order.getD (n % sh.outU) 0 < sh.outU := fun n => by
      have := Nat.mod_lt n u2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact p1 _ (List.getElem_mem _)
    have hlines : sh.lines m = sh.outU * m := by unfold Shape.lines; rw [h2]; rfl
    have dv : ∀ n, (sh.spot n) / sh.outU = n / sh.outU ∧ (sh.spot n) % sh.outU = sh.order.getD (n % sh.outU) 0 := fun n => by
      rw [e, Nat.mul_add_div u2, Nat.div_eq_of_lt (hlt n), Nat.mul_add_mod, Nat.mod_eq_of_lt (hlt n)]; exact ⟨rfl, rfl⟩
    refine ⟨fun n h => ?_, fun n n' h => ?_, fun i h => ?_, fun h => (by rw [h1] at h; cases h), fun d k n h => ?_⟩
    · rw [hlines] at h ⊢
      rw [Nat.mul_comm] at h ⊢
      rw [← Nat.div_lt_iff_lt_mul u2] at h ⊢
      rw [(dv n).1]; exact h
    · have a := dv n; have b := dv n'
      rw [h] at a
      have a1 : n / sh.outU = n' / sh.outU := a.1.symm.trans b.1
      have a2 := a.2.symm.trans b.2
      have m1 := Nat.mod_lt n u2; have m2 := Nat.mod_lt n' u2
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at a2
      have a3 : n % sh.outU = n' % sh.outU := (List.getElem_inj p2).mp a2
      rw [← Nat.div_add_mod n sh.outU, ← Nat.div_add_mod n' sh.outU, a1, a3]
    · obtain ⟨c, c1, c2⟩ := List.getElem_of_mem (h4 (i % sh.outU) (Nat.mod_lt _ u2))
      have hn : (sh.outU * (i / sh.outU) + c) / sh.outU = i / sh.outU ∧ (sh.outU * (i / sh.outU) + c) % sh.outU = c := by
        have c3 : c < sh.outU := by omega
        rw [Nat.mul_add_div u2, Nat.div_eq_of_lt c3, Nat.mul_add_mod, Nat.mod_eq_of_lt c3]; exact ⟨rfl, rfl⟩
      refine ⟨sh.outU * (i / sh.outU) + c, ?_, ?_⟩
      · rw [hlines] at h ⊢
        rw [Nat.mul_comm] at h ⊢
        rw [← Nat.div_lt_iff_lt_mul u2] at h
        rw [Nat.mul_comm sh.outU, ← Nat.div_lt_iff_lt_mul u2, Nat.mul_comm, hn.1]; exact h
      · rw [e, hn.1, hn.2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem c1]
        show _ + sh.order[c] = _
        rw [c2]; exact Nat.div_add_mod _ _
    · unfold Shape.spotI
      rw [e, he]
      simp only [Bool.false_eq_true, if_false]
      have hU : (0 : Int) < sh.outU := by omega
      have g1 : (n : Int) / sh.outU = d + k / sh.outU := by rw [h, Int.natCast_mul, Int.add_comm, Int.add_mul_ediv_left _ _ (by omega), Int.add_comm]
      have g2 : (n : Int) % sh.outU = k % sh.outU := by rw [h, Int.natCast_mul, Int.add_comm, Int.add_mul_emod_self_left]
      rw [show n % sh.outU = (k % (sh.outU : Int)).toNat by rw [← g2]; omega, Int.natCast_add, Int.natCast_mul, Int.natCast_ediv, g1, Int.mul_add, Int.natCast_mul]
      omega

/-- If the lines are all of one form, a round writes as many as it reads, and none for a sum. -/
theorem Shape.outU_one {sh : Shape} (h : sh.many = false) : sh.outU = if sh.sum.isSome then 0 else sh.unit := by
  unfold Shape.many at h
  unfold Shape.outU
  cases h1 : sh.sum.isSome with
  | true => rfl
  | false =>
    rw [h1] at h
    have h2 : sh.outs.isEmpty = true := by simpa using h
    rw [h2]; rfl

/-- How often the pointers have moved. -/
def rnd (cx : Cx) (m d : Nat) : Nat := if cx.behind then m else d

/-- The first `n` stores are done, and nothing else is written. -/
structure MemOk (E : St) (sh : Shape) (m n : Nat) (M : Std.HashMap Nat Word) : Prop where
  le : n ≤ sh.lines m
  out : ∀ i j, i < n → j < 32 → M.getD ((E.reg sh.out).toNat / 2 + 32 * sh.spot i + j) 0#32 = wantW (env E sh) sh (sh.at m (sh.spot i)) j
  rest : ∀ w, (∀ i, i < n → ¬ ((E.reg sh.out).toNat / 2 + 32 * sh.spot i ≤ w ∧ w < (E.reg sh.out).toNat / 2 + 32 * sh.spot i + 32)) → M.getD w 0#32 = E.dmem.getD w 0#32

/-- The first line of the round, in the output. -/
def first (cx : Cx) (m d : Nat) : Nat := if cx.behind then cx.sh.unit * m else cx.sh.unit * d

/-- The first line of the round, in what is written. -/
def firstO (cx : Cx) (m d : Nat) : Nat := if cx.behind then cx.sh.outU * m else cx.sh.outU * d

theorem first_rnd (cx : Cx) (m d : Nat) : first cx m d = cx.sh.unit * rnd cx m d := by unfold first rnd; split <;> rfl
theorem firstO_rnd (cx : Cx) (m d : Nat) : firstO cx m d = cx.sh.outU * rnd cx m d := by unfold firstO rnd; split <;> rfl

theorem firstO_eq (cx : Cx) (m d : Nat) (h : cx.sh.many = false) : firstO cx m d = if cx.sh.sum.isSome then 0 else first cx m d := by
  rw [firstO_rnd, first_rnd, Shape.outU_one h]
  cases cx.sh.sum.isSome <;> simp

/-- What the check compares a line with is what `wantW` says of it. -/
theorem want_ok (e : Env) (cx : Cx) (m d n : Nat) (k : Int) (hn : (n : Int) = firstO cx m d + k) (hb : cx.sh.sum.isSome = true → cx.behind = true) (j : Nat) :
    (if j < 16 then (cx.sh.wantAt k).1.val e (first cx m d : Nat) j else (cx.sh.wantAt k).2.val e (first cx m d : Nat) (j - 16)) = wantW e cx.sh (cx.sh.at m n) j := by
  unfold Shape.wantAt wantW
  cases hm : cx.sh.many with
  | true =>
    have hs : cx.sh.sum.isSome = false := by unfold Shape.many at hm; rw [Bool.and_eq_true] at hm; simpa using hm.1
    obtain ⟨-, h0⟩ := Shape.outU_many hm
    rw [firstO_rnd] at hn
    have hat : cx.sh.at m n = n := by unfold Shape.at; rw [hs]; rfl
    have hu0 : (cx.sh.outU : Int) ≠ 0 := by omega
    have hn : (n : Int) = k + (cx.sh.outU : Int) * (rnd cx m d : Nat) := by rw [hn, Int.natCast_mul]; omega
    have h1 : ((n % cx.sh.outU : Nat) : Int) = k % cx.sh.outU := by rw [Int.natCast_emod, hn, Int.add_mul_emod_self_left]
    have h2 : ((n / cx.sh.outU : Nat) : Int) = k / cx.sh.outU + (rnd cx m d : Nat) := by rw [Int.natCast_ediv, hn, Int.add_mul_ediv_left _ _ hu0]
    have h3 : ((first cx m d : Nat) : Int) + cx.sh.unit * (k / cx.sh.outU) = ((cx.sh.unit * (n / cx.sh.outU) : Nat) : Int) := by
      rw [Int.natCast_mul, h2, first_rnd, Int.natCast_mul, Int.mul_add]; omega
    simp only [if_true]
    rw [hat, Tm.val_sh, Tm.val_sh, h3, ← h1, Int.toNat_natCast]
  | false =>
    rw [firstO_eq _ _ _ hm] at hn
    simp only [Bool.false_eq_true, if_false]
    have h3 : ((first cx m d : Nat) : Int) + (if cx.sh.sum.isSome then 0 else k) = (cx.sh.at m n : Nat) := by
      unfold Shape.at
      cases hs : cx.sh.sum.isSome with
      | false => rw [hs] at hn; simp only [Bool.false_eq_true, if_false] at hn ⊢; omega
      | true => simp only [if_true]; unfold first; rw [hb hs]; simp
    rw [Tm.val_sh, Tm.val_sh, h3]

theorem findBuf_ok (r : Reg) : ∀ (l : List Buf) (i b : Nat) (bf : Buf), findBuf r l i = some (b, bf) → i ≤ b ∧ l[b - i]? = some bf ∧ bf.ptr = r
  | [], _, _, _, h => by cases h
  | x :: l, i, b, bf, h => by
    unfold findBuf at h
    split at h
    · rename_i hx; cases h; exact ⟨Nat.le_refl _, by rw [Nat.sub_self]; rfl, hx⟩
    · obtain ⟨a, c, d⟩ := findBuf_ok r l (i + 1) b bf h
      exact ⟨by omega, by rw [show b - i = (b - (i + 1)) + 1 by omega, List.getElem?_cons_succ]; exact c, d⟩

/-- The address of the line that `lineOf` names. -/
theorem lineOf_val {E : St} {m dd : Nat} {n : Node} {c : St} (cx : Cx) (hh : Holds E m n dd c) (u : Nat) (l : Lin) (k : Int) (b : Reg)
    (hb : l.base = some b) (hk : lineOf cx n.loop.isSome u l = some k) : l.val E m dd = E.reg b + BitVec.ofInt 32 (64 * ((u * rnd cx m dd : Nat) + k)) := by
  unfold Lin.val
  rw [hb]
  dsimp only
  congr 2
  unfold lineOf at hk
  split at hk
  · cases hk
  rename_i ha
  rw [Bool.or_eq_true, not_or] at ha
  have ha64 : l.a % 64 = 0 := by simpa using ha.1
  obtain ⟨_, hl⟩ := hh.loop.outer
  unfold rnd
  cases hs : n.loop with
  | some q =>
    rw [hs] at hk ha
    simp only [Option.isSome_some, if_true] at hk
    have hbe : cx.behind = false := by simpa using ha.2
    split at hk
    · rename_i hc
      cases hk
      rw [hc.1, hc.2, hbe]
      simp only [Bool.false_eq_true, if_false]; rw [Int.natCast_mul, Int.mul_assoc]; omega
    · cases hk
  | none =>
    rw [hs] at hk hl
    simp only [Option.isSome_none, Bool.false_eq_true, if_false] at hk
    cases hbe : cx.behind with
    | true =>
      rw [hbe] at hk
      simp only [if_true] at hk
      split at hk
      · rename_i hc
        cases hk
        rw [hc.1, hc.2]
        simp only [if_true]; rw [Int.natCast_mul, Int.mul_assoc]; omega
      · cases hk
    | false =>
      rw [hbe] at hk
      simp only [Bool.false_eq_true, if_false] at hk
      split at hk
      · rename_i hc
        cases hk
        rw [hc.1, hc.2, hl.1]
        simp <;> omega
      · cases hk

theorem lineOf_ok {E : St} {m dd : Nat} {n : Node} {c : St} (cx : Cx) (hh : Holds E m n dd c) (u : Nat) (r : Reg) (l : Lin) (k : Int) (b : Reg)
    (hr : getR n.regs r = some l) (hb : l.base = some b) (hk : lineOf cx n.loop.isSome u l = some k) :
    c.reg r = E.reg b + BitVec.ofInt 32 (64 * ((u * rnd cx m dd : Nat) + k)) := (hh.regs r l hr).trans (lineOf_val cx hh u l k b hb hk)

theorem addr_nat (P : Word) (L : Int) (N : Nat) (h0 : 0 ≤ L) (hL : L + 1 ≤ N) (hN : P.toNat + 64 * N ≤ 2 ^ 32) : (P + BitVec.ofInt 32 (64 * L)).toNat = P.toNat + 64 * L.toNat := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [show (64 * (n : Int)) = ((64 * n : Nat) : Int) by omega, BitVec.ofInt_natCast, BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [Int.toNat_natCast]
  omega

/-- The round is one of the `m`. -/
theorem round_lt {E : St} {m dd : Nat} {n : Node} {c : St} (hh : Holds E m n dd c) (h0 : 0 < m) (hc : counts n.loop = true) : dd < m := by
  obtain ⟨_, hl⟩ := hh.loop.outer
  cases hs : n.loop with
  | none => rw [hs] at hl; exact hl.1 ▸ h0
  | some q =>
    obtain ⟨a, b, N⟩ := q
    rw [hs] at hl hc
    cases N with
    | num => cases hc
    | m => exact hl.1

theorem first_le (cx : Cx) (m dd : Nat) (h : dd < m) : if cx.behind then first cx m dd = cx.sh.unit * m else first cx m dd + cx.sh.unit ≤ cx.sh.unit * m := by
  unfold first
  split
  · rfl
  · calc cx.sh.unit * dd + cx.sh.unit = cx.sh.unit * (dd + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ cx.sh.unit * m := Nat.mul_le_mul_left _ h

/-! ## Loads and stores -/

theorem Pre.snoc {α β : Type} {f : α → β → Prop} (x : α) (y : β) (hf : f x y) : ∀ (l : List α) (k : List β), Pre f (· = []) l k → Pre f (· = []) (l ++ [x]) (k ++ [y])
  | [], _, h => by cases h; exact ⟨hf, rfl⟩
  | _ :: l, _ :: k, h => ⟨h.1, Pre.snoc x y hf l k h.2⟩
  | _ :: _, [], h => h.elim

theorem line_get (b : Nat) (ws : Array Word) (us : Array Bool) : ∀ (n : Nat) (t : St), let t' := (List.range n).foldl (putWord b ws us) t
    Vec t t' ∧ ∀ w, t'.dmem.getD w 0#32 = if b ≤ w ∧ w < b + n then ws[w - b]! else t.dmem.getD w 0#32
  | 0, t => ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun w => by rw [if_neg (by omega)]; rfl⟩
  | n + 1, t => by
    obtain ⟨a, c⟩ := line_get b ws us n t
    rw [List.range_succ, List.foldl_append]
    dsimp only [List.foldl_cons, List.foldl_nil] at a c ⊢
    refine ⟨⟨a.1, a.2, a.3, a.4, a.5, a.6, a.7, a.8, a.9, a.10, a.11, a.12, a.13, a.14, a.15⟩, fun w => ?_⟩
    show (Std.HashMap.insert _ (b + n) ws[n]!).getD w 0#32 = _
    rw [Std.HashMap.getD_insert, c w]
    by_cases h : b + n = w
    · subst h; rw [if_pos (by simp), if_pos (by omega), show b + n - b = n by omega]
    · rw [if_neg (by simpa using h)]
      by_cases k : b ≤ w ∧ w < b + n
      · rw [if_pos k, if_pos (by omega)]
      · rw [if_neg k, if_neg (by omega)]

theorem Vec.trans {a b c : St} (h : Vec a b) (k : Vec b c) : Vec a c :=
  ⟨k.1.trans h.1, k.2.trans h.2, k.3.trans h.3, k.4.trans h.4, k.5.trans h.5, k.6.trans h.6, k.7.trans h.7, k.8.trans h.8, k.9.trans h.9, k.10.trans h.10, k.11.trans h.11, k.12.trans h.12, k.13.trans h.13, k.14.trans h.14, k.15.trans h.15⟩

theorem Vec.kept {d : D} {s t : St} (h : Vec s t) (k : t.dmem = s.dmem) : Kept d d s t := ⟨h.rag, k, h.vHist, rfl, rfl, rfl⟩

theorem setReg_dmem (s : St) (r : Reg) (v : Word) : (s.setReg r v).dmem = s.dmem := by unfold St.setReg; split <;> rfl

/-- What the memory phase leaves alone. -/
structure Kept' (d d' : D) (s t : St) : Prop where
  rag : t.rag = s.rag
  vh : t.vHist = s.vHist
  dr : d'.rag = d.rag

theorem mem_ok {E : St} {cx : Cx} {m dd : Nat} {nd : Node} (room : Room E cx.sh m) (spot : SpotOk cx.sh m) (c : Ctx) (h0 : 0 < m) (hc : counts nd.loop = true) (hh : Holds E m nd dd (slim c.s0)) {d0 d d' : D} {t : St}
    (i : Instr) (hi : okIns i = true) (R0 : Rel (env E cx.sh) (first cx m dd) d0 c.s0) (n0 : Nat) (hn0 : (n0 : Int) = firstO cx m dd + d0.done) (M0 : MemOk E cx.sh m n0 c.s0.dmem)
    (h : Rel (env E cx.sh) (first cx m dd) d t) (n : Nat) (hn : (n : Int) = firstO cx m dd + d.done) (M : MemOk E cx.sh m n t.dmem) (hd : memD cx nd d0 d i = .ok d') :
    ∃ t', phaseMem c t i = .ok t' ∧ Rel (env E cx.sh) (first cx m dd) d' t' ∧ Kept' d d' t t' ∧ ∃ n' : Nat, (n' : Int) = firstO cx m dd + d'.done ∧ MemOk E cx.sh m n' t'.dmem := by
  have fl := first_le cx m dd (round_lt hh h0 hc)
  have hT' := first_rnd cx m dd
  have hO := firstO_rnd cx m dd
  have fO : cx.sh.many = false → firstO cx m dd = if cx.sh.sum.isSome then 0 else first cx m dd := firstO_eq cx m dd
  have sp := spot.int (rnd cx m dd) d.done n (by rw [← hO]; exact hn)
  rw [← hO] at sp
  have wk := want_ok (env E cx.sh) cx m dd (cx.sh.spot n) (cx.sh.spotI d.done) sp
  have hrm : rnd cx m dd + (if cx.behind then 0 else 1) ≤ m := by
    have := round_lt hh h0 hc; unfold rnd; split <;> omega
  generalize hT : first cx m dd = T at *
  generalize hF : firstO cx m dd = F at *
  cases i
  case ldV r pm =>
    unfold memD at hd
    dsimp only at hd
    split at hd; · cases hd
    rename_i l hr
    split at hd; · cases hd
    rename_i b bf hbf
    obtain ⟨base, hbase, hfb⟩ := Option.bind_eq_some_iff.mp hbf
    obtain ⟨_, f2, f3⟩ := findBuf_ok base _ 0 b bf hfb
    rw [Nat.sub_zero] at f2
    split at hd; · cases hd
    rename_i kodd
    split at hd; · cases hd
    rename_i k hk
    split at hd; · cases hd
    rename_i k1
    split at hd; · cases hd
    rename_i k2
    split at hd; · cases hd
    rename_i k3
    split at hd; · cases hd
    rename_i kb
    split at hd; · cases hd
    rename_i k4
    cases hd
    have keven : l.a % 2 = 0 := by simpa using kodd
    generalize ho0 : (l.a % 64).toNat = o
    have ho1 : (o : Int) = l.a % 64 := by omega
    have ad := lineOf_val cx hh (cx.per bf.fixed) { l with a := l.a - l.a % 64 } k base hbase hk
    have ar : c.s0.reg r = ({ l with a := l.a - l.a % 64 } : Lin).val E m dd + BitVec.ofNat 32 o := by
      refine (slim_reg c.s0 r).symm.trans ((hh.regs r l hr).trans ?_)
      unfold Lin.val
      dsimp only
      rw [BitVec.add_assoc]
      congr 1
      rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
      congr 1; omega
    have hper : (((cx.per bf.fixed * rnd cx m dd : Nat) : Int)) = if bf.fixed = true then (0 : Int) else (T : Int) := by
      unfold Cx.per; cases bf.fixed <;> simp <;> omega
    rw [hper] at ad
    obtain ⟨b1, b2, b3⟩ := room.bufs bf (List.mem_of_getElem? f2)
    rw [f3] at b1 b2 b3
    have kpos : 0 ≤ k := by cases hf : bf.fixed <;> simp_all
    generalize hL : (if bf.fixed = true then (0 : Int) else (T : Int)) + k = L at ad
    have L0 : 0 ≤ L := by rw [← hL]; split <;> omega
    have L1 : L + 1 ≤ (bf.lines cx.sh m : Nat) := by
      rw [← hL]
      unfold Buf.lines
      unfold Cx.reach at k3
      cases hf : bf.fixed
      · rw [hf] at k3
        simp only [Bool.false_eq_true, if_false, Bool.false_or] at k3 ⊢
        cases hbe : cx.behind <;> rw [hbe] at k3 fl <;> simp only [Bool.false_eq_true, if_false, if_true] at k3 fl <;> omega
      · rw [hf] at k3
        simp only [if_true, Bool.true_or] at k3 ⊢
        omega
    have an := addr_nat (E.reg base) L _ L0 L1 b2
    rw [← ad] at an
    replace an : (c.s0.reg r).toNat = (E.reg base).toNat + 64 * L.toNat + o := by
      rw [ar, BitVec.toNat_add, an, BitVec.toNat_ofNat]; omega
    have read : ∀ j, j < 32 → c.s0.memWord ((c.s0.reg r).toNat / 64 * 32 + j) = env E cx.sh b L.toNat j := by
      intro j hj
      unfold env Env.withSum lineEnv St.memWord
      rw [if_neg kb, f2]
      show _ = E.dmem.getD ((E.reg bf.ptr).toNat / 2 + 32 * L.toNat + j) 0#32
      rw [f3, an, show ((E.reg base).toNat + 64 * L.toNat + o) / 64 * 32 + j = (E.reg base).toNat / 2 + 32 * L.toNat + j by omega]
      refine M0.rest _ fun i hi => ?_
      have hsl := spot.lt i (Nat.lt_of_lt_of_le hi M0.le)
      have ho := room.out.1
      rcases b3 with ⟨o1, o2, o3⟩ | o3 | o3
      · rw [o3]
        rw [o1, o2] at k4
        have k4 : (cx.sh.sum.isSome = false ∧ cx.sh.many = false) ∧ d0.done ≤ k := by simpa using k4
        rw [fO k4.1.2, k4.1.1] at hn0
        simp only [Bool.false_eq_true, if_false] at hn0
        have := k4.2
        rw [spot.one k4.1.2]
        rw [o2] at hL
        simp only [Bool.false_eq_true, if_false] at hL
        omega
      · omega
      · omega
    refine ⟨_, rfl, ?_, ?_, n, hn, ?_⟩
    · refine Rel.vec ?_ (vec_setReg _ _ _)
      refine { h with fly := Pre.snoc _ _ ⟨rfl, ⟨?_, by show o < 64; omega, by show o % 2 = 0; omega⟩, fun j hj => ?_⟩ _ _ h.fly, vra := h.vra, part := h.part }
      · show (c.s0.reg r).toNat % 64 = o; rw [an]; omega
      show ((List.range lineWords).toArray.map fun i => c.s0.memWord ((c.s0.reg r).toNat / lineHalves * lineWords + i))[j]! = _
      refine (arr_get 32 j hj _).trans ?_
      show c.s0.memWord ((c.s0.reg r).toNat / 64 * 32 + j) = env E cx.sh b (if bf.fixed = true then k else (T : Int) + k).toNat j
      rw [read j hj, ← hL]
      cases bf.fixed
      · rfl
      · simp only [if_true, Int.zero_add]
    · have := vec_setReg { t with inflight := t.inflight ++ [({ due := 3, line := (c.s0.memLine (c.s0.reg r).toNat).1, off := (c.s0.reg r).toNat % lineHalves, lineU := (c.s0.memLine (c.s0.reg r).toNat).2 } : Landing)] } r (postMod c.s0 (c.s0.reg r) pm)
      exact ⟨this.rag, this.vHist, rfl⟩
    · rw [setReg_dmem]; exact M
  case stV r pm =>
    unfold memD at hd
    dsimp only at hd
    split at hd; · cases hd
    · cases hd
    rename_i l g hr hg
    split at hd; · cases hd
    rename_i hbase
    split at hd; · cases hd
    rename_i ks
    split at hd; · cases hd
    rename_i k hk
    split at hd; · cases hd
    rename_i k1
    split at hd; · cases hd
    rename_i k2
    split at hd; · cases hd
    rename_i k3
    split at hd
    rotate_left; · cases hd
    rename_i hv
    cases hd
    have hbase : l.base = some cx.sh.out := by simpa using hbase
    have k1 : k = cx.sh.spotI d.done := by simpa using k1
    have ad := lineOf_ok cx hh cx.sh.outU r l k cx.sh.out hr hbase hk
    rw [← hO, slim_reg, k1, ← sp] at ad
    have n2 : cx.sh.spot n + 1 ≤ cx.sh.lines m := by
      unfold Shape.lines
      have hm := Nat.mul_le_mul_left cx.sh.outU hrm
      rw [Nat.mul_add] at hm
      cases hbe : cx.behind <;> rw [hbe] at k2 k3 hm <;>
        simp only [Bool.false_eq_true, if_false, if_true, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not,
          Nat.mul_zero, Nat.mul_one, not_true_eq_false] at k2 k3 hm <;> omega
    have n1 : n + 1 ≤ cx.sh.lines m := by
      obtain ⟨n', a, b⟩ := spot.onto _ n2
      rw [← spot.inj _ _ b]; exact a
    generalize hsn : cx.sh.spot n = N at *
    have an := addr_nat (E.reg cx.sh.out) (N : Int) (cx.sh.lines m) (by omega) (by omega) room.out.2
    rw [← ad, Int.toNat_natCast] at an
    have ho := room.out.1
    have hrag := (R0.rag pSt g (by decide) hg).1
    -- the words
    have ws : ∀ j, j < 32 → c.s0.vraWord (g.ptr % 8) j = wantW (env E cx.sh) cx.sh (cx.sh.at m N) j := by
      intro j hj
      have e1 := R0.reg (g.ptr % 8) _ _ hv.1 hv.2 j hj
      rw [e1, k1]
      exact wk (fun hs => by rw [hs] at ks; simpa using ks) j
    obtain ⟨v1, v2⟩ := line_get ((c.s0.reg r).toNat / lineHalves * lineWords) ((List.range lineWords).toArray.map fun j => c.s0.vraWord (c.s0.rag[pSt]!.ptr % 8) j)
      ((List.range lineWords).toArray.map fun j => c.s0.vraWordU (c.s0.rag[pSt]!.ptr % 8) j) 32 t
    have v3 := vec_setReg (t.setMemLine (c.s0.reg r).toNat ((List.range lineWords).toArray.map fun j => c.s0.vraWord (c.s0.rag[pSt]!.ptr % 8) j)
      ((List.range lineWords).toArray.map fun j => c.s0.vraWordU (c.s0.rag[pSt]!.ptr % 8) j)) r (postMod c.s0 (c.s0.reg r) pm)
    have v4 : Vec t _ := Vec.trans v1 v3
    refine ⟨_, rfl, ?_, ⟨v4.rag, v4.vHist, rfl⟩, n + 1, by dsimp only; omega, ?_⟩
    · have := h.vec v4
      exact { this with vra := this.vra, part := this.part }
    · rw [setReg_dmem]
      have v2 : ∀ w, (t.setMemLine (c.s0.reg r).toNat ((List.range lineWords).toArray.map fun j => c.s0.vraWord (c.s0.rag[pSt]!.ptr % 8) j)
          ((List.range lineWords).toArray.map fun j => c.s0.vraWordU (c.s0.rag[pSt]!.ptr % 8) j)).dmem.getD w 0#32 =
          if (E.reg cx.sh.out).toNat / 2 + 32 * N ≤ w ∧ w < (E.reg cx.sh.out).toNat / 2 + 32 * N + 32 then wantW (env E cx.sh) cx.sh (cx.sh.at m N) (w - ((E.reg cx.sh.out).toNat / 2 + 32 * N)) else t.dmem.getD w 0#32 := by
        intro w
        have ba : (c.s0.reg r).toNat / lineHalves * lineWords = (E.reg cx.sh.out).toNat / 2 + 32 * N := by show (c.s0.reg r).toNat / 64 * 32 = _; omega
        refine (v2 w).trans ?_
        rw [ba]
        split
        · refine (arr_get 32 (w - ((E.reg cx.sh.out).toNat / 2 + 32 * N)) (by omega) _).trans ?_
          rw [hrag]; exact ws _ (by omega)
        · rfl
      refine ⟨n1, fun i j hi hj => ?_, fun w hw => ?_⟩
      · rw [v2]
        by_cases e : i = n
        · subst e; rw [hsn, if_pos (by omega)]; congr 1; omega
        · have : cx.sh.spot i ≠ N := fun h => e (spot.inj _ _ (h.trans hsn.symm))
          rw [if_neg (by omega)]; exact M.out i j (by omega) hj
      · have := hw n (Nat.lt_succ_self n)
        rw [hsn] at this
        rw [v2, if_neg (by omega)]; exact M.rest w fun i hi => hw i (by omega)
  all_goals first | (cases hi; done) | (cases hd; exact ⟨t, rfl, h, ⟨rfl, rfl, rfl⟩, n, hn, M⟩)

end Vspa.Machine.Lines
