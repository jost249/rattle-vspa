/-
Copying a stack array by lines (docs/BACKEND.md): a MIR → MIR pass for `*q := *p` of an array.

`FromRattle` writes such a copy as a loop over the words. Where the number `n` of words is a multiple of 32,
`Fn.copyLines` puts a test in front: do both arrays start at a line, and do they lie apart? Then the proved kernel
`Mir.copybits` (`pf_copybits_sx`) copies the lines, else the old loop runs. The locals that the loop leaves behind get the
same values either way.

`copyLines_exec`: wherever the guarded interpreter `execG` gives a call in the old program a result, it gives the call
in the new one the same result, locals and memory.
-/
import VspaModel.Backend.Fill

namespace Vspa.Backend.Mir

open Vspa.Backend

/-! ## The loop, and what takes its place -/

/-- A copy loop: `n` words from the byte address `x` to `y`, `i` counts, `f`, `t`, `u`, `w` are its temporaries. -/
structure CopyLoop where
  (y x i f t u w n : Nat)

def CopyLoop.body (s : CopyLoop) : List Stmt :=
  [.assign s.f (.binary .isBelow (.loc s.i) (.const (BitVec.ofNat 32 s.n))),
   .cond (.loc s.f) [] [.exit 1],
   .assign s.t (.binary .shiftLeft (.loc s.i) (.const 2#32)),
   .assign s.u (.binary .add (.loc s.x) (.loc s.t)),
   .assign s.w (.load .bits32 (.loc s.u)),
   .assign s.u (.binary .add (.loc s.y) (.loc s.t)),
   .store .bits32 (.loc s.u) (.loc s.w),
   .assign s.i (.binary .add (.loc s.i) (.const 1#32))]

/-- The loop of `body`, if it is one. -/
def copyLoopOf : List Stmt → Option CopyLoop
  | [.loop [.assign f (.binary .isBelow (.loc i) (.const n)), .cond (.loc f1) [] [.exit 1],
      .assign t (.binary .shiftLeft (.loc i1) (.const c2)), .assign u (.binary .add (.loc x) (.loc t1)),
      .assign w (.load .bits32 (.loc u1)), .assign u2 (.binary .add (.loc y) (.loc t2)),
      .store .bits32 (.loc u3) (.loc w1), .assign i2 (.binary .add (.loc i3) (.const c1))]] =>
    if f1 = f ∧ i1 = i ∧ c2 = 2#32 ∧ t1 = t ∧ u1 = u ∧ u2 = u ∧ t2 = t ∧ u3 = u ∧ w1 = w ∧ i2 = i ∧ i3 = i ∧ c1 = 1#32 then
      some ⟨y, x, i, f, t, u, w, n.toNat⟩
    else none
  | _ => none

theorem copyLoopOf_eq {ss : List Stmt} {s : CopyLoop} (h : copyLoopOf ss = some s) : ss = [.loop s.body] := by
  unfold copyLoopOf at h
  split at h
  · split at h
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hc
      simp only [Option.some.injEq] at h
      subst h
      simp [CopyLoop.body]
    · simp at h
  · simp at h

/-- What the pass asks for. -/
def CopyLoop.ok (s : CopyLoop) (F : Facts) : Bool :=
  decide ([s.y, s.x, s.i, s.f, s.t, s.u, s.w].Nodup) && decide ((s.i, Fact.const 0#32) ∈ F) &&
  (decide (s.n % 32 = 0) && decide (32 ≤ s.n) && decide (s.n ≤ 2 ^ 20))

/-- `f` := both addresses start a line, and the arrays lie apart: `x - y` is neither below `4 n` nor above `-4 n`. -/
def CopyLoop.test (s : CopyLoop) : List Stmt :=
  [.assign s.f (.binary .or (.loc s.x) (.loc s.y)),
   .assign s.f (.binary .and (.loc s.f) (.const 127#32)),
   .assign s.u (.binary .subtract (.loc s.x) (.loc s.y)),
   .assign s.u (.binary .subtract (.loc s.u) (.const (BitVec.ofNat 32 (4 * s.n)))),
   .assign s.u (.binary .isBelow (.loc s.u) (.const (BitVec.ofNat 32 (2 ^ 32 - 8 * s.n + 1)))),
   .assign s.f (.binary .isBelow (.loc s.f) (.loc s.u))]

/-- The lines by the kernel, then the loop's temporaries as it leaves them. -/
def CopyLoop.lines (s : CopyLoop) : List Stmt :=
  [.call s.f (.foreign Mir.copybits) [.loc s.y, .loc s.x, .const (BitVec.ofNat 32 (s.n / 32))],
   .assign s.t (.use (.const (BitVec.ofNat 32 (s.n - 1) <<< 2))),
   .assign s.u (.binary .add (.loc s.x) (.loc s.t)),
   .assign s.w (.load .bits32 (.loc s.u)),
   .assign s.u (.binary .add (.loc s.y) (.loc s.t)),
   .assign s.i (.use (.const (BitVec.ofNat 32 s.n))),
   .assign s.f (.use (.const 0#32))]

def CopyLoop.code (s : CopyLoop) : List Stmt :=
  s.test ++ [.cond (.loc s.f) s.lines [.block [.loop s.body]]]

/-- The replacement for `block body`, where the pass takes it. -/
def copyLinesOf (F : Facts) (body : List Stmt) : Option (List Stmt) :=
  match copyLoopOf body with
  | none => none
  | some s => if s.ok F then some s.code else none

/-! ## A pass that replaces blocks -/

mutual
def Stmt.repl (rep : Facts → List Stmt → Option (List Stmt)) (F : Facts) : Stmt → List Stmt
  | .block b => match rep F b with
    | some c => c
    | none => [.block (Stmt.replL rep F b)]
  | .cond o a b => [.cond o (Stmt.replL rep F a) (Stmt.replL rep F b)]
  | .loop b => [.loop (Stmt.replL rep [] b)]
  | s => [s]
def Stmt.replL (rep : Facts → List Stmt → Option (List Stmt)) (F : Facts) : List Stmt → List Stmt
  | [] => []
  | s :: rest => s.repl rep F ++ Stmt.replL rep (s.facts F) rest
end

def Fn.repl (rep : Facts → List Stmt → Option (List Stmt)) (f : Fn) : Fn := f.keep { f with body := Stmt.replL rep [] f.body }

/-- The pass on a program. -/
def Program.copyLines (P : Program) : Program := P.map (Fn.repl copyLinesOf)

/-- What `rep` has to keep: where a replaced block's body has a result, it is `exit 0`, and the new code ends with the
same locals and memory. -/
def RepOk (G : Nat → Bool) (P : Program) (rep : Facts → List Stmt → Option (List Stmt)) : Prop :=
  ∀ F b c, rep F b = some c → ∀ f top e m x, F.Hold e → execG G P f top b e m = some x →
    ∃ e' m', x = (.exit 0, e', m') ∧ Runs G P top c e m (.done, e', m')

theorem repl_exec_map {rep : Facts → List Stmt → Option (List Stmt)} (G : Nat → Bool) (P : Program)
    (hrep : RepOk G P rep) :
    ∀ f F top ss e m r, F.Hold e → execG G P f top ss e m = some r →
      Runs G P top (Stmt.replL rep F ss) e m r := by
  intro f
  induction f with
  | zero => intro F top ss e m r _ h; simp [execG] at h
  | succ f ih =>
  intro F top ss e m r hF h
  have h0 : ∀ e, Facts.Hold [] e := fun e x hx => by simp at hx
  cases ss with
  | nil => simp only [execG] at h; exact .of (f := 1) (by simpa only [Stmt.replL, execG] using h)
  | cons s rest =>
  cases s with
  | assign l rv =>
    simp only [execG] at h
    simp only [Stmt.replL, Stmt.repl, List.singleton_append]
    cases hv : rv.evalG G e m top with
    | none => rw [hv] at h; simp at h
    | some v =>
      rw [hv] at h
      exact .cons (fun f => by simp only [execG, hv]) (ih _ _ _ _ _ _ (facts_assign hF hv) h)
  | store w p v =>
    simp only [execG] at h
    simp only [Stmt.replL, Stmt.repl, List.singleton_append]
    split at h
    · rename_i hs
      have hr := ih _ _ _ _ _ _ hF h
      exact .cons (rest' := Stmt.replL rep F rest) (fun f => by simp only [execG, hs, if_true]; rfl) hr
    · simp at h
  | call l g args =>
    simp only [Stmt.replL, Stmt.repl, List.singleton_append]
    cases g with
    | foreign g =>
      simp only [execG] at h
      split at h
      · rename_i hs
        refine .cons (fun f => by rw [execG_foreign, if_pos hs]) (ih _ _ _ _ _ _ ?_ h)
        unfold Foreign.put
        split
        · exact Facts.drop_hold hF l _
        · exact fun x hx => hF x (List.mem_filter.mp hx).1
      · simp at h
    | fn name =>
      simp only [execG] at h
      cases hf : P.find? (·.name == name) with
      | none => rw [hf] at h; simp at h
      | some fn =>
      rw [hf] at h; simp only at h
      cases hc : called (Stmt.takesAddrL fn.body) G (execG (plus G (fn.arrAt (calleeTop top fn.locals (args.length - 6)))) P f (calleeTop top fn.locals (args.length - 6)) fn.body
          (fun i => if h : i < args.length then args[i].val e else 0#32)) m with
      | none => rw [hc] at h; simp at h
      | some y =>
      rw [hc] at h
      have hc' := called_more hc
      obtain ⟨r1, e1, m1⟩ := y
      cases r1 with
      | ret v => exact .callG hf hc' (ih _ _ _ _ _ _ (Facts.drop_hold hF l v) h)
      | abort => simp only [Option.some.injEq] at h; subst h; exact .callAbort hf hc'
      | done => simp at h
      | exit d => simp at h
  | cond o a b =>
    simp only [execG] at h
    simp only [Stmt.replL, Stmt.repl, List.singleton_append]
    cases hc : execG G P f top (if o.val e ≠ 0#32 then a else b) e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    have hc' := ih F _ _ _ _ _ hF hc
    rw [show Stmt.replL rep F (if o.val e ≠ 0#32 then a else b) =
      if o.val e ≠ 0#32 then Stmt.replL rep F a else Stmt.replL rep F b by split <;> rfl] at hc'
    obtain ⟨fc, hc'⟩ := hc'
    obtain ⟨r1, e1, m1⟩ := y
    cases r1 with
    | done =>
      obtain ⟨fr, hr⟩ := ih [] _ _ _ _ _ (h0 _) h
      refine ⟨fc + fr + 1, fun f' hf1 => ?_⟩
      obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
      simp only [execG, hc' f'' (by omega)]; exact hr f'' (by omega)
    | _ =>
      refine ⟨fc + 1, fun f' hf1 => ?_⟩
      obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
      simp only [execG, hc' f'' (by omega)]; exact h
  | block b =>
    simp only [execG] at h
    simp only [Stmt.replL, Stmt.repl]
    cases hc : execG G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    cases hw : rep F b with
    | some c =>
      obtain ⟨e', m', rfl, hn⟩ := hrep F b c hw f top e m _ hF hc
      exact hn.append (ih [] _ _ _ _ _ (h0 _) h)
    | none =>
    simp only [List.singleton_append]
    have hc' := ih F _ _ _ _ _ hF hc
    obtain ⟨r1, e1, m1⟩ := y
    cases r1 with
    | done => exact .blockDone hc' (ih [] _ _ _ _ _ (h0 _) h)
    | exit d => cases d with
      | zero => exact .block0 hc' (ih [] _ _ _ _ _ (h0 _) h)
      | succ d => simp only [Option.some.injEq] at h; subst h; exact .blockOut hc'
    | _ =>
      obtain ⟨fc, hc'⟩ := hc'
      refine ⟨fc + 1, fun f' hf1 => ?_⟩
      obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
      simp only [execG, hc' f'' (by omega)]; exact h
  | loop b =>
    simp only [execG] at h
    simp only [Stmt.replL, Stmt.repl, List.singleton_append]
    cases hc : execG G P f top b e m with
    | none => rw [hc] at h; simp at h
    | some y =>
    rw [hc] at h
    obtain ⟨fc, hc'⟩ := ih [] _ _ _ _ _ (h0 _) hc
    obtain ⟨r1, e1, m1⟩ := y
    have again : ∀ d, (d = Res.done ∨ d = .exit 0) → execG G P f top (.loop b :: rest) e1 m1 = some r →
        (∀ f, fc ≤ f → execG G P f top (Stmt.replL rep [] b) e m = some (d, e1, m1)) →
        Runs G P top (.loop (Stmt.replL rep [] b) :: Stmt.replL rep [] rest) e m r := by
      intro d hd h hc'
      obtain ⟨fr, hr⟩ := ih [] _ _ _ _ _ (h0 _) h
      simp only [Stmt.replL, Stmt.repl, List.singleton_append] at hr
      refine ⟨fc + fr + 1, fun f' hf1 => ?_⟩
      obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
      rcases hd with rfl | rfl <;> simp only [execG, hc' f'' (by omega)] <;> exact hr f'' (by omega)
    cases r1 with
    | done => exact again _ (.inl rfl) h hc'
    | exit d => cases d with
      | zero => exact again _ (.inr rfl) h hc'
      | succ d =>
        refine ⟨fc + 1, fun f' hf1 => ?_⟩
        obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
        simp only [execG, hc' f'' (by omega)]; exact h
    | _ =>
      refine ⟨fc + 1, fun f' hf1 => ?_⟩
      obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
      simp only [execG, hc' f'' (by omega)]; exact h
  | exit d => exact .of (f := 1) (by simpa only [Stmt.replL, Stmt.repl, List.singleton_append, execG] using h)
  | ret o => exact .of (f := 1) (by simpa only [Stmt.replL, Stmt.repl, List.singleton_append, execG] using h)
  | abort => exact .of (f := 1) (by simpa only [Stmt.replL, Stmt.repl, List.singleton_append, execG] using h)


/-! ## The copied memory -/

theorem wordLoop_lo (x y : BitVec 16) : (x ++ y).extractLsb' 0 16 = y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_append, Nat.shiftRight_zero]
  have hy := y.isLt
  rw [← Nat.shiftLeft_add_eq_or_of_lt hy, Nat.shiftLeft_eq]; omega

theorem wordLoop_hi (x y : BitVec 16) : (x ++ y).extractLsb' 16 16 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_append]
  have hy := y.isLt; have hx := x.isLt
  rw [← Nat.shiftLeft_add_eq_or_of_lt hy, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega

theorem readWord_even (m : Nat → Half) (h : Nat) (he : h % 2 = 0) : readWord m h = m (h + 1) ++ m h := by
  show (m (h - h % 2 + 1) ++ m (h - h % 2) : BitVec (16 + 16)) = m (h + 1) ++ m h
  rw [he, Nat.sub_zero]

theorem load32 (m : Nat → Half) (p : Word) : loadValue m .bits32 p = readWord m (p.toNat / 2) := rfl

/-- `m` with the words `0 … j − 1` from half-word `A` on copied to `B`. -/
def copied (m : Nat → Half) (A B j : Nat) : Nat → Half := fun h =>
  if B ≤ h ∧ h < B + 2 * j then m (A + (h - B)) else m h

theorem copied_zero (m : Nat → Half) (A B : Nat) : copied m A B 0 = m := by
  funext h; unfold copied; rw [if_neg (by omega)]

theorem copied_read {m : Nat → Half} {A B n j g : Nat} (hA : A % 2 = 0) (hd : A + 2 * n ≤ B ∨ B + 2 * n ≤ A) (hj : j ≤ n)
    (hg : g < n) : readWord (copied m A B j) (A + 2 * g) = readWord m (A + 2 * g) := by
  refine readWord_congr _ _ _ (by omega) ?_ ?_ <;> (unfold copied; rw [if_neg (by omega)])

theorem copied_store {m : Nat → Half} {A B n j : Nat} (hA : A % 2 = 0) (hB : B % 2 = 0) (hd : A + 2 * n ≤ B ∨ B + 2 * n ≤ A)
    (hj : j < n) : writeWord (copied m A B j) (B + 2 * j) (readWord (copied m A B j) (A + 2 * j)) = copied m A B (j + 1) := by
  rw [copied_read hA hd (by omega) hj, readWord_even m _ (by omega)]
  funext h
  simp only [writeWord, updMem, show (B + 2 * j) % 2 = 0 by omega, Nat.sub_zero, wordLoop_lo, wordLoop_hi]
  unfold copied
  by_cases h1 : h = B + 2 * j + 1
  · subst h1; rw [if_pos rfl, if_pos (by omega)]; congr 1; omega
  by_cases h2 : h = B + 2 * j
  · subst h2; rw [if_neg h1, if_pos rfl, if_pos (by omega)]; congr 1; omega
  rw [if_neg h1, if_neg h2]
  repeat' split
  all_goals first | rfl | (exfalso; omega)

/-- What the kernel's meaning writes. -/
theorem copied_kernel (m : Nat → Half) (A B n : Nat) (hA : A % 2 = 0) (hB : B % 2 = 0) :
    applyWrites m ((List.range n).flatMap fun g => wordWrites (B + 2 * g) (readWord m (A + 2 * g))) = copied m A B n := by
  rw [applyWrites_words _ _ hB]
  funext h
  unfold copied
  by_cases hh : B ≤ h ∧ h < B + 2 * n
  · rw [if_pos hh, if_pos hh, readWord_even m _ (by omega), wordLoop_lo, wordLoop_hi]
    split
    · congr 1; omega
    · congr 1; omega
  · rw [if_neg hh, if_neg hh]

/-! ## The loop -/

set_option linter.unusedSimpArgs false

section
variable {G : Nat → Bool} {P : Program} {top : Nat} {s : CopyLoop}

/-- The locals after round `j`, in which the word `v` was copied. -/
def CopyLoop.next (s : CopyLoop) (e : Nat → Word) (j : Nat) (v : Word) : Nat → Word := fun l =>
  if l = s.i then BitVec.ofNat 32 (j + 1) else if l = s.f then 1#32 else if l = s.t then BitVec.ofNat 32 j <<< 2
  else if l = s.u then e s.y + BitVec.ofNat 32 j <<< 2 else if l = s.w then v else e l

/-- `e` with other values in the loop's own locals. -/
def CopyLoop.Agree (s : CopyLoop) (e0 e : Nat → Word) : Prop :=
  ∀ l, l ≠ s.i → l ≠ s.f → l ≠ s.t → l ≠ s.u → l ≠ s.w → e l = e0 l

/-- `s.ok`'s first part, as inequalities. -/
structure CopyLoop.Apart (s : CopyLoop) : Prop where
  yx : s.y ≠ s.x
  yi : s.y ≠ s.i
  yf : s.y ≠ s.f
  yt : s.y ≠ s.t
  yu : s.y ≠ s.u
  yw : s.y ≠ s.w
  xi : s.x ≠ s.i
  xf : s.x ≠ s.f
  xt : s.x ≠ s.t
  xu : s.x ≠ s.u
  xw : s.x ≠ s.w
  i_f : s.i ≠ s.f
  it : s.i ≠ s.t
  iu : s.i ≠ s.u
  iw : s.i ≠ s.w
  ft : s.f ≠ s.t
  fu : s.f ≠ s.u
  fw : s.f ≠ s.w
  tu : s.t ≠ s.u
  tw : s.t ≠ s.w
  uw : s.u ≠ s.w

theorem CopyLoop.apart (h : [s.y, s.x, s.i, s.f, s.t, s.u, s.w].Nodup) : s.Apart := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true] at h
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, ⟨b1, b2, b3, b4, b5⟩, ⟨c1, c2, c3, c4⟩, ⟨d1, d2, d3⟩, ⟨e1, e2⟩, f1⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, c1, c2, c3, c4, d1, d2, d3, e1, e2, f1⟩

theorem CopyLoop.next_agree (e : Nat → Word) (j : Nat) (v : Word) : s.Agree e (s.next e j v) := by
  intro l h1 h2 h3 h4 h5; simp only [CopyLoop.next, h1, h2, h3, h4, h5, if_false]

/-- One round, and that it needs both its words in the guard. -/
theorem wordLoop_round (hd : s.Apart) (hn : s.n < 2 ^ 32) (e : Nat → Word) (m : Nat → Half) (j : Nat) (hj : j < s.n)
    (hi : e s.i = BitVec.ofNat 32 j) :
    (wordOk G (elemH (e s.x) j) = true ∧ wordOk G (elemH (e s.y) j) = true →
      execG G P 12 top s.body e m = some (.done, s.next e j (readWord m (elemH (e s.x) j)),
        writeWord m (elemH (e s.y) j) (readWord m (elemH (e s.x) j)))) ∧
    (¬ (wordOk G (elemH (e s.x) j) = true ∧ wordOk G (elemH (e s.y) j) = true) →
      ∀ f, execG G P f top s.body e m = none) := by
  obtain ⟨y, x, i, f, t, u, w, n⟩ := s
  obtain ⟨a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, c1, c2, c3, c4, d1, d2, d3, e1, e2, f1⟩ := hd
  simp only at a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 c1 c2 c3 c4 d1 d2 d3 e1 e2 f1 hi hj hn ⊢
  have hu : (BitVec.ofNat 32 j).ult (BitVec.ofNat 32 n) = true := by
    rw [fillLines_ofNat_ult _ _ (by omega) hn]; simpa using hj
  have hsucc : BitVec.ofNat 32 j + 1#32 = BitVec.ofNat 32 (j + 1) := by simp [BitVec.ofNat_add]
  constructor
  · intro ⟨hx, hy⟩
    have hx' : wordOk G ((e x + BitVec.ofNat 32 j <<< 2).toNat / 2) = true := hx
    have hy' : wordOk G ((e y + BitVec.ofNat 32 j <<< 2).toNat / 2) = true := hy
    simp [execG, CopyLoop.body, Rvalue.evalG, Rvalue.eval, Operand.val, setL, apply, bit, canApplyB, hi, hu, storeOk,
      storeEffect, load32, elemH, hx', hy', hsucc, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, c1, c2, c3, c4, d1, d2, d3, e1, e2, f1,
      Ne.symm c1, Ne.symm c2, Ne.symm c3, Ne.symm c4, Ne.symm d1, Ne.symm d2, Ne.symm d3, Ne.symm e1, Ne.symm e2, Ne.symm f1,
      -BitVec.toNat_add, -BitVec.toNat_shiftLeft]
    funext l
    simp only [CopyLoop.next, setL]
    by_cases h1 : l = i
    · simp [h1]
    by_cases h2 : l = f
    · subst h2; simp [h1, d1, d2, d3]
    by_cases h3 : l = t
    · subst h3; simp [h1, h2, e1, e2]
    by_cases h4 : l = u
    · subst h4; simp [h1, h2, h3]
    by_cases h5 : l = w
    · subst h5; simp [h1, h2, h3, h4]
    simp [h1, h2, h3, h4, h5]
  · intro hG f'
    by_cases hx : wordOk G (elemH (e x) j) = true
    · have hy : wordOk G (elemH (e y) j) = false := by
        cases h : wordOk G (elemH (e y) j) with
        | false => rfl
        | true => exact absurd ⟨hx, h⟩ hG
      have hx' : wordOk G ((e x + BitVec.ofNat 32 j <<< 2).toNat / 2) = true := hx
      have hy' : wordOk G ((e y + BitVec.ofNat 32 j <<< 2).toNat / 2) = false := hy
      rcases f' with _ | _ | _ | _ | _ | _ | _ | f' <;>
        simp [execG, CopyLoop.body, Rvalue.evalG, Rvalue.eval, Operand.val, setL, apply, bit, canApplyB, hi, hu, storeOk,
          hx', hy', a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, c1, c2, c3, c4, d1, d2, d3, e1, e2, f1,
          Ne.symm c1, Ne.symm c2, Ne.symm c3, Ne.symm c4, Ne.symm d1, Ne.symm d2, Ne.symm d3, Ne.symm e1, Ne.symm e2, Ne.symm f1,
          -BitVec.toNat_add, -BitVec.toNat_shiftLeft]
    · have hx' : wordOk G ((e x + BitVec.ofNat 32 j <<< 2).toNat / 2) = false := by
        cases h : wordOk G ((e x + BitVec.ofNat 32 j <<< 2).toNat / 2) with
        | false => rfl
        | true => exact absurd h hx
      rcases f' with _ | _ | _ | _ | _ | f' <;>
        simp [execG, CopyLoop.body, Rvalue.evalG, Rvalue.eval, Operand.val, setL, apply, bit, canApplyB, hi, hu,
          hx', a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, c1, c2, c3, c4, d1, d2, d3, e1, e2, f1,
          Ne.symm c1, Ne.symm c2, Ne.symm c3, Ne.symm c4, Ne.symm d1, Ne.symm d2, Ne.symm d3, Ne.symm e1, Ne.symm e2, Ne.symm f1,
          -BitVec.toNat_add, -BitVec.toNat_shiftLeft]

/-- The test after the last round. -/
theorem wordLoop_end (hn : s.n < 2 ^ 32) (e : Nat → Word) (m : Nat → Half) (hi : e s.i = BitVec.ofNat 32 s.n) :
    execG G P 12 top s.body e m = some (.exit 1, setL e s.f 0#32, m) := by
  have hu : (BitVec.ofNat 32 s.n).ult (BitVec.ofNat 32 s.n) = false := by
    rw [fillLines_ofNat_ult _ _ hn hn]; simp
  simp [execG, CopyLoop.body, Rvalue.evalG, Rvalue.eval, Operand.val, setL, apply, bit, canApplyB, hi, hu]

/-- A run of the loop with a round to go: the round's words are in the guard, and the rest is a run of the loop. -/
theorem wordLoop_unroll (hd : s.Apart) (hn : s.n < 2 ^ 32) {f j : Nat} {e : Nat → Word} {m : Nat → Half}
    {x : Res × (Nat → Word) × (Nat → Half)} (hj : j < s.n) (hi : e s.i = BitVec.ofNat 32 j)
    (h : execG G P f top [.loop s.body] e m = some x) :
    (wordOk G (elemH (e s.x) j) = true ∧ wordOk G (elemH (e s.y) j) = true) ∧ ∃ f', f = f' + 1 ∧
      execG G P f' top [.loop s.body] (s.next e j (readWord m (elemH (e s.x) j)))
        (writeWord m (elemH (e s.y) j) (readWord m (elemH (e s.x) j))) = some x := by
  cases f with
  | zero => simp [execG] at h
  | succ f =>
    have hr := wordLoop_round (G := G) (P := P) (top := top) hd hn e m j hj hi
    by_cases hw : wordOk G (elemH (e s.x) j) = true ∧ wordOk G (elemH (e s.y) j) = true
    · refine ⟨hw, f, rfl, ?_⟩
      have hx := execG_add f _ _ _ _ _ _ (hr.1 hw)
      cases hy : execG G P f top s.body e m with
      | none => simp only [execG, hy] at h; simp at h
      | some y =>
        have hy' := execG_add 12 _ _ _ _ _ _ hy
        rw [show f + 12 = 12 + f by omega, hx] at hy'
        simp only [Option.some.injEq] at hy'
        subst hy'
        rwa [execG_loop_done hy] at h
    · rw [show execG G P (f + 1) top [.loop s.body] e m = none by simp only [execG, hr.2 hw f]] at h
      simp at h

/-- The loop calls nothing, so the program does not matter. -/
theorem wordLoop_prog (hd : s.Apart) (hn : s.n < 2 ^ 32) {P' : Program} : ∀ f j e m x, j ≤ s.n → e s.i = BitVec.ofNat 32 j →
    execG G P f top [.loop s.body] e m = some x → Runs G P' top [.loop s.body] e m x := by
  intro f
  induction f with
  | zero => intro j e m x _ _ h; simp [execG] at h
  | succ f ih =>
    intro j e m x hj hi h
    by_cases hjn : j = s.n
    · subst hjn
      have h1 := execG_add 12 _ _ _ _ _ _ h
      have h2 := execG_loop_exit1 (rest := []) (wordLoop_end (G := G) (P := P) (top := top) hn e m hi)
      have h2 := execG_add f _ _ _ _ _ _ h2
      rw [show f + 1 + 12 = 12 + 1 + f by omega, h2] at h1
      rw [← Option.some.inj h1]
      exact .of (execG_loop_exit1 (wordLoop_end hn e m hi))
    · obtain ⟨hw, f', hf, hr⟩ := wordLoop_unroll hd hn (by omega) hi h
      obtain rfl : f = f' := by omega
      obtain ⟨f0, hr⟩ := ih (j + 1) _ _ x (by omega) (by simp only [CopyLoop.next, if_true]) hr
      have hs := (wordLoop_round (G := G) (P := P') (top := top) hd hn e m j (by omega) hi).1 hw
      refine ⟨f0 + 13, fun g hg => ?_⟩
      obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      have hs' := execG_add (g' - 12) _ _ _ _ _ _ hs
      rw [show 12 + (g' - 12) = g' by omega] at hs'
      rw [execG_loop_done hs']
      exact hr g' (by omega)

/-- The loop does not look at its temporaries: from other values in them the same run. -/
theorem wordLoop_temps (hd : s.Apart) (hn : s.n < 2 ^ 32) (h0 : 0 < s.n) {P' : Program} {f : Nat} {e e2 : Nat → Word}
    {m : Nat → Half} {x : Res × (Nat → Word) × (Nat → Half)} (hi : e s.i = BitVec.ofNat 32 0) (h2 : e2 s.i = e s.i)
    (ha : s.Agree e e2)
    (h : execG G P (f + 1) top [.loop s.body] e m = some x) : Runs G P' top [.loop s.body] e2 m x := by
  obtain ⟨hw, f', hf, hr⟩ := wordLoop_unroll hd hn h0 hi h
  obtain rfl : f = f' := by omega
  have hx2 : e2 s.x = e s.x := ha _ hd.xi hd.xf hd.xt hd.xu hd.xw
  have hy2 : e2 s.y = e s.y := ha _ hd.yi hd.yf hd.yt hd.yu hd.yw
  have hs := (wordLoop_round (G := G) (P := P') (top := top) hd hn e2 m 0 h0 (h2.trans hi)).1 (by rw [hx2, hy2]; exact hw)
  have he : ∀ v, s.next e2 0 v = s.next e 0 v := by
    intro v; funext l
    simp only [CopyLoop.next]
    repeat' split
    all_goals first | rfl | (rw [hy2]) | (exact ha l ‹_› ‹_› ‹_› ‹_› ‹_›)
  rw [hx2, hy2, he] at hs
  obtain ⟨f0, hr⟩ := wordLoop_prog (P' := P') hd hn f 1 _ _ x h0 (by simp only [CopyLoop.next, if_true]) hr
  refine ⟨f0 + 13, fun g hg => ?_⟩
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  have hs' := execG_add (g' - 12) _ _ _ _ _ _ hs
  rw [show 12 + (g' - 12) = g' by omega] at hs'
  rw [execG_loop_done hs']
  exact hr g' (by omega)

/-- A result of the loop is `exit 0`. -/
theorem wordLoop_exit (hd : s.Apart) (hn : s.n < 2 ^ 32) : ∀ f j e m x, j ≤ s.n → e s.i = BitVec.ofNat 32 j →
    execG G P f top [.loop s.body] e m = some x → ∃ e' m', x = (.exit 0, e', m') := by
  intro f
  induction f with
  | zero => intro j e m x _ _ h; simp [execG] at h
  | succ f ih =>
    intro j e m x hj hi h
    by_cases hjn : j = s.n
    · subst hjn
      have h1 := execG_add 12 _ _ _ _ _ _ h
      have h2 := execG_loop_exit1 (rest := []) (wordLoop_end (G := G) (P := P) (top := top) hn e m hi)
      have h2 := execG_add f _ _ _ _ _ _ h2
      rw [show f + 1 + 12 = 12 + 1 + f by omega, h2] at h1
      exact ⟨_, _, (Option.some.inj h1).symm⟩
    · obtain ⟨_, f', hf, hr⟩ := wordLoop_unroll hd hn (by omega) hi h
      obtain rfl : f = f' := by omega
      exact ih (j + 1) _ _ x (by omega) (by simp only [CopyLoop.next, if_true]) hr

/-- What the loop leaves in its own locals. -/
def CopyLoop.After (s : CopyLoop) (X Y w : Word) (e : Nat → Word) : Prop :=
  e s.i = BitVec.ofNat 32 s.n ∧ e s.f = 0#32 ∧ e s.t = BitVec.ofNat 32 (s.n - 1) <<< 2 ∧
    e s.u = Y + BitVec.ofNat 32 (s.n - 1) <<< 2 ∧ e s.w = w

theorem CopyLoop.after_unique {X Y w : Word} {e0 e1 e2 : Nat → Word} (h1 : s.Agree e0 e1) (h2 : s.Agree e0 e2)
    (a1 : s.After X Y w e1) (a2 : s.After X Y w e2) : e1 = e2 := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := a1
  obtain ⟨q1, q2, q3, q4, q5⟩ := a2
  funext l
  by_cases hi : l = s.i
  · rw [hi, p1, q1]
  by_cases hf : l = s.f
  · rw [hf, p2, q2]
  by_cases ht : l = s.t
  · rw [ht, p3, q3]
  by_cases hu : l = s.u
  · rw [hu, p4, q4]
  by_cases hw : l = s.w
  · rw [hw, p5, q5]
  rw [h1 l hi hf ht hu hw, h2 l hi hf ht hu hw]

/-- If the loop has a result, every word it reads or writes is in the guard. -/
theorem wordLoop_needs (hd : s.Apart) (hn : s.n < 2 ^ 32) {X Y : Word} : ∀ f j e m x, e s.x = X → e s.y = Y →
    e s.i = BitVec.ofNat 32 j → execG G P f top [.loop s.body] e m = some x →
    ∀ g, j ≤ g → g < s.n → wordOk G (elemH X g) = true ∧ wordOk G (elemH Y g) = true := by
  intro f
  induction f with
  | zero => intro j e m x _ _ _ h; simp [execG] at h
  | succ f ih =>
    intro j e m x hx hy hi h g h1 h2
    obtain ⟨hw, f', hf, hr⟩ := wordLoop_unroll hd hn (by omega) hi h
    obtain rfl : f = f' := by omega
    by_cases hg : g = j
    · rw [hg, ← hx, ← hy]; exact hw
    have ha := s.next_agree e j (readWord m (elemH (e s.x) j))
    exact ih (j + 1) _ _ x (by rw [ha _ hd.xi hd.xf hd.xt hd.xu hd.xw, hx]) (by rw [ha _ hd.yi hd.yf hd.yt hd.yu hd.yw, hy])
      (by simp only [CopyLoop.next, if_true]) hr g (by omega) h2

/-- What a run of the loop gives where both arrays are even and lie apart. -/
theorem wordLoop_result (hd : s.Apart) (hn : s.n < 2 ^ 32) {X Y : Word} (hX : X.toNat % 4 = 0) (hY : Y.toNat % 4 = 0)
    (hwX : X.toNat + 4 * s.n ≤ 2 ^ 32) (hwY : Y.toNat + 4 * s.n ≤ 2 ^ 32)
    (hap : X.toNat / 2 + 2 * s.n ≤ Y.toNat / 2 ∨ Y.toNat / 2 + 2 * s.n ≤ X.toNat / 2) (m : Nat → Half) (e0 : Nat → Word) :
    ∀ f j e x, j ≤ s.n → 0 < s.n → e s.x = X → e s.y = Y → e s.i = BitVec.ofNat 32 j → s.Agree e0 e →
      (0 < j → e s.t = BitVec.ofNat 32 (j - 1) <<< 2 ∧ e s.u = Y + BitVec.ofNat 32 (j - 1) <<< 2 ∧
        e s.w = readWord m (X.toNat / 2 + 2 * (j - 1))) →
      execG G P f top [.loop s.body] e (copied m (X.toNat / 2) (Y.toNat / 2) j) = some x →
      ∃ e', x = (.exit 0, e', copied m (X.toNat / 2) (Y.toNat / 2) s.n) ∧ s.Agree e0 e' ∧
        s.After X Y (readWord m (X.toNat / 2 + 2 * (s.n - 1))) e' := by
  intro f
  induction f with
  | zero => intro j e x _ _ _ _ _ _ _ h; simp [execG] at h
  | succ f ih =>
    intro j e x hj h0 hx hy hi ha ht h
    by_cases hjn : j = s.n
    · subst hjn
      obtain ⟨t1, t2, t3⟩ := ht h0
      have h1 := execG_add 12 _ _ _ _ _ _ h
      have h2 := execG_loop_exit1 (rest := []) (wordLoop_end (G := G) (P := P) (top := top) hn e
        (copied m (X.toNat / 2) (Y.toNat / 2) s.n) hi)
      have h2 := execG_add f _ _ _ _ _ _ h2
      rw [show f + 1 + 12 = 12 + 1 + f by omega, h2] at h1
      refine ⟨setL e s.f 0#32, (Option.some.inj h1).symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro l a1 a2 a3 a4 a5; simp only [setL, if_neg a2]; exact ha l a1 a2 a3 a4 a5
      · simp only [setL, if_neg hd.i_f]; exact hi
      · simp only [setL, if_true]
      · simp only [setL, if_neg (Ne.symm hd.ft)]; exact t1
      · simp only [setL, if_neg (Ne.symm hd.fu)]; exact t2
      · simp only [setL, if_neg (Ne.symm hd.fw)]; exact t3
    · obtain ⟨hw, f', hf, hr⟩ := wordLoop_unroll hd hn (by omega) hi h
      obtain rfl : f = f' := by omega
      rw [hx, hy, elemH_eq X j (by omega), elemH_eq Y j (by omega),
        copied_store (n := s.n) (by omega) (by omega) hap (by omega),
        copied_read (n := s.n) (by omega) hap (by omega) (by omega)] at hr
      have hag := s.next_agree e j (readWord m (X.toNat / 2 + 2 * j))
      refine ih (j + 1) _ x (by omega) h0 (by rw [hag _ hd.xi hd.xf hd.xt hd.xu hd.xw, hx])
        (by rw [hag _ hd.yi hd.yf hd.yt hd.yu hd.yw, hy]) (by simp only [CopyLoop.next, if_true])
        (fun l a1 a2 a3 a4 a5 => by rw [hag l a1 a2 a3 a4 a5, ha l a1 a2 a3 a4 a5]) (fun _ => ⟨?_, ?_, ?_⟩) hr
      · simp only [CopyLoop.next, if_neg (Ne.symm hd.it), if_neg (Ne.symm hd.ft), if_true, Nat.add_sub_cancel]
      · simp only [CopyLoop.next, if_neg (Ne.symm hd.iu), if_neg (Ne.symm hd.fu), if_neg (Ne.symm hd.tu), if_true,
          Nat.add_sub_cancel, hy]
      · simp only [CopyLoop.next, if_neg (Ne.symm hd.iw), if_neg (Ne.symm hd.fw), if_neg (Ne.symm hd.tw),
          if_neg (Ne.symm hd.uw), if_true, Nat.add_sub_cancel]

/-! ## The test, and the lines -/

/-- What the test computes. -/
def CopyLoop.flag (s : CopyLoop) (X Y : Word) : Word :=
  bit (((X ||| Y) &&& 127#32).ult (bit ((X - Y - BitVec.ofNat 32 (4 * s.n)).ult (BitVec.ofNat 32 (2 ^ 32 - 8 * s.n + 1)))))

theorem or_line (X Y : Word) (h : ((X ||| Y) &&& 127#32) = 0#32) : X.toNat % 128 = 0 ∧ Y.toNat % 128 = 0 := by
  have h := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, BitVec.toNat_or, show (127#32).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.or_mod_two_pow, show (0#32).toNat = 0 from rfl, Nat.or_eq_zero_iff] at h
  exact h

/-- **Where the test holds**, both arrays start a line and lie apart. -/
theorem CopyLoop.flag_ok {X Y : Word} (h32 : 32 ≤ s.n) (hn : s.n ≤ 2 ^ 20) (h : s.flag X Y ≠ 0#32) :
    (X.toNat % 128 = 0 ∧ Y.toNat % 128 = 0) ∧ (X.toNat + 4 * s.n ≤ Y.toNat ∨ Y.toNat + 4 * s.n ≤ X.toNat) := by
  unfold CopyLoop.flag at h
  cases hb : (X - Y - BitVec.ofNat 32 (4 * s.n)).ult (BitVec.ofNat 32 (2 ^ 32 - 8 * s.n + 1)) with
  | false =>
    rw [hb] at h
    have : ∀ a : Word, a.ult (bit false) = false := by intro a; simp [bit, BitVec.ult]
    rw [this] at h; simp [bit] at h
  | true =>
    rw [hb] at h
    have hz : ((X ||| Y) &&& 127#32) = 0#32 := by
      cases hc : ((X ||| Y) &&& 127#32).ult (bit true) with
      | false => rw [hc] at h; simp [bit] at h
      | true =>
        apply BitVec.eq_of_toNat_eq
        have : ((X ||| Y) &&& 127#32).toNat < 1 := by simpa [bit, BitVec.ult] using hc
        show _ = 0; omega
    refine ⟨or_line X Y hz, ?_⟩
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_ofNat] at hb
    have hX := X.isLt; have hY := Y.isLt
    omega

/-- The test runs, and changes only `f` and `u`. -/
theorem wordLoop_test (hd : s.Apart) (e : Nat → Word) (m : Nat → Half) :
    ∃ e', Runs G P top s.test e m (.done, e', m) ∧ e' s.f = s.flag (e s.x) (e s.y) ∧ s.Agree e e' ∧ e' s.i = e s.i := by
  let e' := setL (setL e s.u (bit ((e s.x - e s.y - BitVec.ofNat 32 (4 * s.n)).ult (BitVec.ofNat 32 (2 ^ 32 - 8 * s.n + 1)))))
    s.f (s.flag (e s.x) (e s.y))
  refine ⟨e', .of (f := 7) ?_, by simp only [e', setL, if_true], ?_, ?_⟩
  · have hfu := hd.fu; have hxf := hd.xf; have hyf := hd.yf; have hxu := hd.xu; have hyu := hd.yu
    have huf := Ne.symm hfu
    simp only [CopyLoop.test, execG, Rvalue.evalG, Rvalue.eval, Operand.val, canApplyB, if_true, apply, setL, if_neg hfu,
      if_neg hxf, if_neg hyf, if_neg huf]
    simp only [Option.some.injEq, Prod.mk.injEq, true_and, and_true]
    funext l
    simp only [e', setL, CopyLoop.flag]
    repeat' split
    all_goals rfl
  · intro l _ a2 _ a4 _; simp only [e', setL, if_neg a2, if_neg a4]
  · simp only [e', setL, if_neg hd.i_f, if_neg hd.iu]

/-- The no-wrap argument: `hTop`, the last word of the address space is not in the guard. -/
theorem wordLoop_nowrap (hTop : G (2 ^ 31 - 2) = false) {B : Word} {n : Nat} (hal : B.toNat % 4 = 0)
    (hG : ∀ g, g < n → wordOk G (elemH B g) = true) : B.toNat + 4 * n ≤ 2 ^ 32 := by
  have hlt := B.isLt
  refine Classical.byContradiction fun hc => ?_
  have hg := hG ((2 ^ 32 - 4 - B.toNat) / 4) (by omega)
  rw [elemH_eq _ _ (by omega), show B.toNat / 2 + 2 * ((2 ^ 32 - 4 - B.toNat) / 4) = 2 ^ 31 - 2 by omega, wordOk,
    Bool.and_eq_true] at hg
  rw [show 2 ^ 31 - 2 - (2 ^ 31 - 2) % 2 = 2 ^ 31 - 2 from rfl, hTop] at hg
  simp at hg

theorem wordLoop_half {B : Word} {n : Nat} (hw : B.toNat + 4 * n ≤ 2 ^ 32) (hal : B.toNat % 128 = 0)
    (hG : ∀ g, g < n → wordOk G (elemH B g) = true) (h : Nat) (h1 : B.toNat / 2 ≤ h) (h2 : h < B.toNat / 2 + 2 * n) :
    G h = true := half_of_word hw hal hG h h1 h2

/-- The kernel's call, and the temporaries behind it. -/
theorem wordLoop_lines (hd : s.Apart) (h32 : s.n % 32 = 0) (h0 : 32 ≤ s.n) (hn : s.n ≤ 2 ^ 20) {X Y : Word}
    (hX : X.toNat % 128 = 0) (hY : Y.toNat % 128 = 0) (hwX : X.toNat + 4 * s.n ≤ 2 ^ 32) (hwY : Y.toNat + 4 * s.n ≤ 2 ^ 32)
    (hap : X.toNat + 4 * s.n ≤ Y.toNat ∨ Y.toNat + 4 * s.n ≤ X.toNat)
    (hG : ∀ g, g < s.n → wordOk G (elemH X g) = true ∧ wordOk G (elemH Y g) = true)
    (e : Nat → Word) (m : Nat → Half) (hx : e s.x = X) (hy : e s.y = Y) :
    ∃ e', Runs G P top s.lines e m (.done, e', copied m (X.toNat / 2) (Y.toNat / 2) s.n) ∧ s.Agree e e' ∧
      s.After X Y (readWord m (X.toNat / 2 + 2 * (s.n - 1))) e' := by
  have hN : (BitVec.ofNat 32 (s.n / 32)).toNat = s.n / 32 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsem : (Mir.copybits.sem [Y, X, BitVec.ofNat 32 (s.n / 32)] m).2 =
      (List.range s.n).flatMap fun g => wordWrites (Y.toNat / 2 + 2 * g) (readWord m (X.toNat / 2 + 2 * g)) := by
    show (List.range (32 * (BitVec.ofNat 32 (s.n / 32)).toNat)).flatMap _ = _
    rw [hN, show 32 * (s.n / 32) = s.n by omega]; rfl
  have hcp : applyWrites m (Mir.copybits.sem [Y, X, BitVec.ofNat 32 (s.n / 32)] m).2 =
      copied m (X.toNat / 2) (Y.toNat / 2) s.n := by rw [hsem, copied_kernel _ _ _ _ (by omega) (by omega)]
  have hpre : copybitsPreB [Y, X, BitVec.ofNat 32 (s.n / 32)] := by
    have e1 : (X >>> 1).toNat = X.toNat / 2 := toNat_shr1 X
    have e2 : (Y >>> 1).toNat = Y.toNat / 2 := toNat_shr1 Y
    refine ⟨?_, by show Y.toNat % 2 = 0; omega, by show X.toNat % 2 = 0; omega⟩
    show Vspa.Proofs.CbPre (X >>> 1) (Y >>> 1) (BitVec.ofNat 32 (s.n / 32)).toNat
    rw [hN]
    exact { n_pos := by omega, x_align := by omega, y_align := by omega, x_range := by omega, y_range := by omega,
            disjoint := by omega, n_le := by omega }
  have hGX := wordLoop_half hwX hX fun g hg => (hG g hg).1
  have hGY := wordLoop_half hwY hY fun g hg => (hG g hg).2
  have hall : (Mir.copybits.sem [Y, X, BitVec.ofNat 32 (s.n / 32)] m).2.all (fun w => G w.1) = true := by
    rw [hsem, List.all_eq_true]
    intro z hz
    obtain ⟨g, hg, hz⟩ := List.mem_flatMap.mp hz
    have hg := List.mem_range.mp hg
    simp only [wordWrites, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact hGY _ (by omega) (by omega)
    · exact hGY _ (by omega) (by omega)
  have hrd : ∀ h, Mir.copybits.reads [Y, X, BitVec.ofNat 32 (s.n / 32)] h → G h = true := by
    intro h hr
    have hr : X.toNat / 2 ≤ h ∧ h < X.toNat / 2 + 64 * (BitVec.ofNat 32 (s.n / 32)).toNat := hr
    rw [hN] at hr
    exact hGX _ (by omega) (by omega)
  have hargs : [Operand.loc s.y, .loc s.x, .const (BitVec.ofNat 32 (s.n / 32))].map (·.val e) =
      [Y, X, BitVec.ofNat 32 (s.n / 32)] := by
    show [e s.y, e s.x, _] = _
    rw [hx, hy]; rfl
  -- the word the loop has loaded last
  have hlast : elemH X (s.n - 1) = X.toNat / 2 + 2 * (s.n - 1) := elemH_eq X _ (by omega)
  have hload : (X + BitVec.ofNat 32 (s.n - 1) <<< 2).toNat / 2 = X.toNat / 2 + 2 * (s.n - 1) := hlast
  have hwl : wordOk G ((X + BitVec.ofNat 32 (s.n - 1) <<< 2).toNat / 2) = true := (hG (s.n - 1) (by omega)).1
  rw [hload] at hwl
  let v := readWord m (X.toNat / 2 + 2 * (s.n - 1))
  let e' := setL (setL (setL (setL (setL (setL e s.t (BitVec.ofNat 32 (s.n - 1) <<< 2)) s.u (X + BitVec.ofNat 32 (s.n - 1) <<< 2))
    s.w v) s.u (Y + BitVec.ofNat 32 (s.n - 1) <<< 2)) s.i (BitVec.ofNat 32 s.n)) s.f 0#32
  refine ⟨e', .of (f := 8) ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [CopyLoop.lines, execG_foreign, hargs, if_pos ⟨hall, hpre, hrd⟩, hcp]
    rw [show Mir.copybits.put e s.f _ = e from rfl]
    have hrl : readWord (copied m (X.toNat / 2) (Y.toNat / 2) s.n) (X.toNat / 2 + 2 * (s.n - 1)) = v :=
      copied_read (n := s.n) (by omega) (by omega) (Nat.le_refl _) (by omega)
    simp only [execG, Rvalue.evalG, Rvalue.eval, Operand.val, canApplyB, if_true, apply, setL, if_neg hd.xt, if_neg hd.yt,
      if_neg hd.yu, if_neg hd.yw, if_neg hd.tu, if_neg hd.tw, hx, hy, hwl, load32, hload, hrl]
    rfl
  · intro l a1 a2 a3 a4 a5
    simp only [e', setL, if_neg a1, if_neg a2, if_neg a3, if_neg a4, if_neg a5]
  · simp only [e', setL, if_neg hd.i_f, if_true]
  · simp only [e', setL, if_true]
  · simp only [e', setL, if_neg (Ne.symm hd.ft), if_neg (Ne.symm hd.it), if_neg hd.tu, if_neg hd.tw, if_true]
  · simp only [e', setL, if_neg (Ne.symm hd.fu), if_neg (Ne.symm hd.iu), if_true]
  · simp only [e', setL, if_neg (Ne.symm hd.fw), if_neg (Ne.symm hd.iw), if_neg (Ne.symm hd.uw), if_true, v]

/-- **The replacement** keeps what the loop does. -/
theorem copyLines_ok (hTop : G (2 ^ 31 - 2) = false) : RepOk G P copyLinesOf := by
  intro F b c hc f top e m x hF hx
  unfold copyLinesOf at hc
  split at hc
  · simp at hc
  rename_i s hs
  split at hc
  · rename_i hok
    simp only [Option.some.injEq] at hc
    subst hc
    rw [copyLoopOf_eq hs] at hx
    simp only [CopyLoop.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hnd, hFi⟩, ⟨hn1, hn2⟩, hn3⟩ := hok
    have hd := CopyLoop.apart hnd
    have hn : s.n < 2 ^ 32 := by omega
    have hi : e s.i = BitVec.ofNat 32 0 := hF _ hFi
    obtain ⟨e1, ht, hflag, ha1, hi1⟩ := wordLoop_test (G := G) (P := P) (top := top) hd e m
    have hx1 : e1 s.x = e s.x := ha1 _ hd.xi hd.xf hd.xt hd.xu hd.xw
    have hy1 : e1 s.y = e s.y := ha1 _ hd.yi hd.yf hd.yt hd.yu hd.yw
    -- either branch of the test, as one statement
    have branch : ∀ (e' : Nat → Word) (m' : Nat → Half),
        Runs G P top (if (Operand.loc s.f).val e1 ≠ 0#32 then s.lines else [.block [.loop s.body]]) e1 m
          (.done, e', m') → Runs G P top s.code e m (.done, e', m') := by
      intro e' m' ⟨f0, h⟩
      refine Runs.append ht ⟨f0 + 2, fun g hg => ?_⟩
      obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      obtain ⟨g'', rfl⟩ : ∃ g'', g' = g'' + 1 := ⟨g' - 1, by omega⟩
      have h' := h (g'' + 1) (by omega)
      rw [execG, h']
      simp only [execG]
    by_cases hfl : e1 s.f = 0#32
    · -- the old loop
      have hend : ∃ e' m', x = (.exit 0, e', m') := wordLoop_exit hd hn f 0 e m x (Nat.zero_le _) hi hx
      obtain ⟨e', m', rfl⟩ := hend
      refine ⟨e', m', rfl, branch e' m' ?_⟩
      rw [if_neg (show ¬ (Operand.loc s.f).val e1 ≠ 0#32 from fun h => h hfl)]
      cases f with
      | zero => simp [execG] at hx
      | succ f =>
        have := wordLoop_temps (P' := P) hd hn (by omega) hi hi1 ha1 hx
        exact .block0 this (.of (f := 1) (by simp only [execG]))
    · -- the lines
      rw [hflag] at hfl
      obtain ⟨⟨hX, hY⟩, hap⟩ := CopyLoop.flag_ok hn2 hn3 hfl
      have hG := wordLoop_needs hd hn f 0 e m x rfl rfl hi hx
      have hG : ∀ g, g < s.n → wordOk G (elemH (e s.x) g) = true ∧ wordOk G (elemH (e s.y) g) = true :=
        fun g hg => hG g (Nat.zero_le _) hg
      have hwX := wordLoop_nowrap hTop (by omega) fun g hg => (hG g hg).1
      have hwY := wordLoop_nowrap hTop (by omega) fun g hg => (hG g hg).2
      obtain ⟨e', hxe, haE, hAE⟩ := wordLoop_result hd hn (X := e s.x) (Y := e s.y) (by omega) (by omega) hwX hwY (by omega) m e
        f 0 e x (Nat.zero_le _) (by omega) rfl rfl hi (fun _ _ _ _ _ _ => rfl) (fun h => absurd h (by omega))
        (by rw [copied_zero]; exact hx)
      obtain ⟨e2, hr, ha2, hA2⟩ := wordLoop_lines (G := G) (P := P) (top := top) hd hn1 hn2 hn3 hX hY
        hwX hwY hap hG e1 m hx1 hy1
      have he : e2 = e' := CopyLoop.after_unique (e0 := e)
        (fun l a1 a2 a3 a4 a5 => by rw [ha2 l a1 a2 a3 a4 a5, ha1 l a1 a2 a3 a4 a5]) haE hA2 hAE
      refine ⟨e', _, hxe, branch e' _ ?_⟩
      rw [if_pos (show (Operand.loc s.f).val e1 ≠ 0#32 from by show e1 s.f ≠ 0#32; rw [hflag]; exact hfl), ← he]
      exact hr
  · simp at hc
end

/-- **The pass keeps every run of a call.** Where the guarded interpreter gives a call in the old program a result, it
gives the call in the new one the same result, locals and memory. `hTop`: the last word of the address space is not in
the guard (DMEM is far below it). -/
theorem copyLines_exec (G : Nat → Bool) (hTop : G (2 ^ 31 - 2) = false) (P : Program) (f top l : Nat) (g : Callee)
    (args : List Operand) (e : Nat → Word) (m : Nat → Half) (r : Res × (Nat → Word) × (Nat → Half))
    (h : execG G P f top [.call l g args] e m = some r) :
    ∃ f', execG G P.copyLines f' top [.call l g args] e m = some r := by
  obtain ⟨f0, h'⟩ := prog_pass (F := Fn.repl copyLinesOf) (K := fun G => G (2 ^ 31 - 2) = false) (fun _ => Fn.keep_name _ _)
    (fun _ => Fn.keeps_keep _ _) (fun _ g top h => plus_last h g top) false (by simp) (fun g G top e m x hG _ hx => ⟨x.2.1, Fn.keep_cases
      (C := fun g => Runs G (P.map (Fn.repl copyLinesOf)) top g.body e m x) hx fun _ => by
        obtain ⟨k, hx⟩ := hx
        exact repl_exec_map G _ (copyLines_ok hG) k [] top _ e m x (fun x hx => by simp at hx) (hx k (Nat.le_refl _))⟩) f G top _ e m r hTop (by simp) h
  exact ⟨f0, h' f0 (Nat.le_refl _)⟩

end Vspa.Backend.Mir
