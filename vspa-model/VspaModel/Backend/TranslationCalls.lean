/-
The function and call theorems of `ControlProofs`/`CallProofs` (`ctlFun_soft_ok`,
`callCode_soft_ok`) with the callee's body as any code that runs from the prologue's end to the
epilogue: a `Ctl` there, the driver's `Stmt.codeL` here, whose bodies may call (docs/TRANSLATION.md, layer 3). The proofs are those of the originals, with the body's run taken as a premise.
-/
import VspaModel.Backend.CallProofs
import VspaModel.Backend.Steps

variable [Vspa.Backend.Outs]

namespace Vspa.Backend

/-- What a statement's or a body's run keeps: `Kept` with only the address registers `a12`–`a19`
(the NXP ABI's callee-saved ones). A C call passes its pointers in `a0`… and the routine may change
`a0`–`a11`. -/
structure KeptA (need : Nat) (s t : St) : Prop where
  sp : t.sp = s.sp
  g : ∀ j : G, need ≤ j.val → t.g j = s.g j
  a : ∀ x : A, 12 ≤ x.val → t.a x = s.a x
  quiet : t.Quiet
  jump : t.jump = none
  trap : t.trap = false
  rs : t.rs = s.rs

omit [Vspa.Backend.Outs] in
theorem KeptA.ne_ta (x : A) (hx : 12 ≤ x.val) : x ≠ ta := by
  intro h; subst h; revert hx; decide

omit [Vspa.Backend.Outs] in
theorem Kept.toA {n : Nat} {s t : St} (h : Kept n s t) : KeptA n s t :=
  ⟨h.sp, h.g, fun x hx => h.a x (KeptA.ne_ta x hx), h.quiet, h.jump, h.trap, h.rs⟩

omit [Vspa.Backend.Outs] in
theorem KeptA.trans {n1 n2 : Nat} {s t u : St} (h1 : KeptA n1 s t) (h2 : KeptA n2 t u) :
    KeptA (max n1 n2) s u :=
  ⟨h2.sp.trans h1.sp, fun j hj => (h2.g j (by omega)).trans (h1.g j (by omega)),
    fun x hx => (h2.a x hx).trans (h1.a x hx), h2.quiet, h2.jump, h2.trap, h2.rs.trans h1.rs⟩

omit [Vspa.Backend.Outs] in
theorem KeptA.mono {n1 n2 : Nat} {s t : St} (h : KeptA n1 s t) (hn : n1 ≤ n2) : KeptA n2 s t :=
  ⟨h.sp, fun j hj => h.g j (by omega), h.a, h.quiet, h.jump, h.trap, h.rs⟩

omit [Vspa.Backend.Outs] in
theorem KeptA.pc {n : Nat} {s t : St} (h : KeptA n s t) (p : Nat) : KeptA n s { t with pc := p } :=
  ⟨h.sp, h.g, h.a, h.quiet, h.jump, h.trap, h.rs⟩

/-- **The stack-overflow panic.** The run from `s` reaches `ovf`, the target of a failed entry
check (docs/BACKEND.md), with no jump pending and no trap. The translation theorems say: the
code refines `Mir.exec`, or it reaches `ovf`. (Rattle-level aborts are a different thing:
`Mir.exec` returns `abort` for them, and the theorems exclude those runs.) -/
def OvfRun (prog : Array Op) (ks : List (String × (St → St))) (ovf : Nat) (s : St) : Prop :=
  ∃ t, Steps prog ks s t ∧ t.pc = ovf ∧ t.jump = none ∧ t.trap = false

theorem OvfRun.pre {prog : Array Op} {ks : List (String × (St → St))} {ovf k : Nat} {s u : St}
    (h : ∀ f, run prog (k + f) s = run prog f u) : OvfRun prog ks ovf u → OvfRun prog ks ovf s := by
  rintro ⟨t, hr, hpc, hj, ht⟩
  exact ⟨t, Steps.pre k h hr, hpc, hj, ht⟩

theorem OvfRun.preS {prog : Array Op} {ks : List (String × (St → St))} {ovf : Nat} {s u : St}
    (h : Steps prog ks s u) : OvfRun prog ks ovf u → OvfRun prog ks ovf s := by
  rintro ⟨t, hr, hpc, hj, ht⟩
  exact ⟨t, h.trans hr, hpc, hj, ht⟩

/-- **A function, soft linkage, from its entry**, for any body code: `ctlFun_soft_ok` with the
body's run (from the prologue's end to the epilogue, keeping `Kept need`) as a premise. -/
theorem funGen_soft_ok {ks : List (String × (St → St))} (prog : Array Op) (F ret : Nat) (fr : Frame) (bodyCode : List Op)
    (result : Expr) (need : Nat) (hb : need ≤ 8) (hr : result.need ≤ 8)
    (hleaf : fr.leaf = true → need ≤ 7 ∧ result.need ≤ 7)
    (hF : Placed prog F (prologue .soft fr ++ bodyCode ++ epilogue .soft fr result))
    (s0 : St) (hpc : s0.pc = F) (hq : s0.Quiet) (hok : SpOk (s0.sp + BitVec.ofNat 32 fr.size)) (hs0 : s0.sp.toNat < 2 ^ 19)
    (hj : s0.jump = none) (ht : s0.trap = false)
    (hret : (s0.g linkReg).toNat = ret) (hra : retOk prog ret = true) (Q : (Nat → Half) → Word → Prop) (ovf : Nat)
    (hbody : ∀ P : St, P.pc = F + (prologue .soft fr).length →
      P.sp = s0.sp + BitVec.ofNat 32 fr.size →
      P.mem = entryMem (savesLink .soft fr) s0.mem (s0.sp + BitVec.ofNat 32 fr.size) s0.g
        fr.params → P.Quiet → P.jump = none → P.trap = false →
      OvfRun prog ks ovf P ∨ ∃ T v, Steps prog ks P T ∧
        T.pc = F + (prologue .soft fr).length + bodyCode.length ∧ KeptA need P T ∧
        (fr.leaf = false → readWord T.mem ((s0.sp + BitVec.ofNat 32 fr.size).toNat - linkHalf) =
          readWord (entryMem true s0.mem (s0.sp + BitVec.ofNat 32 fr.size) s0.g fr.params)
            ((s0.sp + BitVec.ofNat 32 fr.size).toNat - linkHalf)) ∧
        result.eval (s0.sp + BitVec.ofNat 32 fr.size) T.mem = some v ∧ Q T.mem v) :
    OvfRun prog ks ovf s0 ∨ ∃ m1 v, Q m1 v ∧ ∃ t, Steps prog ks s0 t ∧
      t.pc = ret ∧ t.rs = s0.rs ∧ t.sp = s0.sp ∧ t.mem = m1 ∧ t.g (wr 0) = v ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s0.g j) ∧ (∀ x : A, 12 ≤ x.val → t.a x = s0.a x) ∧
      t.Quiet ∧ t.jump = none ∧ t.trap = false := by
  let sp' := s0.sp + BitVec.ofNat 32 fr.size
  let pro := prologue .soft fr
  let bodyAt := F + pro.length
  let exAt := bodyAt + bodyCode.length
  let ex := exitOps .soft fr result
  -- placement
  have hF' : Placed prog F ((pro ++ bodyCode) ++ (ex ++ returnOps .soft)) := hF
  have hPp : Placed prog F pro := hF'.left.left
  have hPb : Placed prog bodyAt bodyCode := hF'.left.right
  have hPe : Placed prog exAt ex := by
    have := hF'.right.left
    rwa [List.length_append, ← Nat.add_assoc] at this
  have hPr : Placed prog (exAt + ex.length) (returnOps .soft) := by
    have := hF'.right.right
    rwa [List.length_append, ← Nat.add_assoc] at this
  -- prologue
  have hpro := run_seg prog pro F hPp (prologue_straight .soft fr) s0 hpc hj ht
  have hPeq := prologue_run .soft fr s0 hq sp' rfl hok.2
  let P : St := { runOps pro s0 with pc := F + pro.length }
  have hPsp : P.sp = sp' := by show (runOps pro s0).sp = sp'; rw [hPeq]
  have hPmem : P.mem = entryMem (savesLink .soft fr) s0.mem sp' s0.g fr.params := by
    show (runOps pro s0).mem = _; rw [hPeq]
  have hPg : P.g = s0.g := by show (runOps pro s0).g = _; rw [hPeq]
  have hPa : P.a = s0.a := by show (runOps pro s0).a = _; rw [hPeq]
  have hPrs : P.rs = s0.rs := by show (runOps pro s0).rs = _; rw [hPeq]
  have hqP : P.Quiet := by show (runOps pro s0).Quiet; rw [hPeq]; exact hq
  have hjP : P.jump = none := by show (runOps pro s0).jump = none; rw [hPeq]; exact hj
  have htP : P.trap = false := by show (runOps pro s0).trap = false; rw [hPeq]; exact ht
  -- the body
  rcases hbody P rfl hPsp hPmem hqP hjP htP with hO | ⟨T, v, hrun1, hpcT, hkT, hlink, hres, hQ⟩
  · exact Or.inl (OvfRun.pre hpro hO)
  generalize hmT : T.mem = m1 at hlink hres hQ
  refine Or.inr ⟨m1, v, hQ, ?_⟩
  have hTsp : T.sp = sp' := hkT.sp.trans hPsp
  -- the exit
  have hexr := run_seg prog ex exAt hPe (exitOps_straight .soft fr result (by omega)) T hpcT
    hkT.jump hkT.trap
  obtain ⟨hv0, hg8, haE, hmE, hspE, hqE, hkE, hlE⟩ :=
    exit_ok .soft fr result hr (fun _ h => (hleaf h).2) T hkT.quiet (by rw [hTsp]; exact hok)
      (by rw [hTsp]; show (s0.sp + _ - _).toNat < _; rw [BitVec.add_sub_cancel]; exact hs0) v
      (by rw [hTsp, hmT]; exact hres)
  let E := runOps ex T
  have hE7 : (E.g linkReg).toNat = ret := by
    rw [hlE rfl]
    cases hlf : fr.leaf
    · rw [if_neg (by simp), hmT, hTsp]
      show (readWord m1 ((s0.sp + BitVec.ofNat 32 fr.size).toNat - linkHalf)).toNat = ret
      rw [hlink hlf]
      simp only [entryMem, if_true]
      rw [readWord_writeWord]; exact hret
    · rw [if_pos rfl, hkT.g linkReg (Nat.le_trans (hleaf hlf).1 (Nat.le_refl 7)), hPg]
      exact hret
  have hR0 : prog[exAt + ex.length]? = some (.jmpR linkReg) := by
    simpa [returnOps] using hPr 0 (by simp [returnOps])
  have hR1 : prog[exAt + ex.length + 1]? = some .nop := by
    simpa [returnOps, Nat.add_assoc] using hPr 1 (by simp [returnOps])
  have hR2 : prog[exAt + ex.length + 2]? = some .nop := by
    simpa [returnOps, Nat.add_assoc] using hPr 2 (by simp [returnOps])
  have hretR := fun f => run_jmpR prog { E with pc := exAt + ex.length } (exAt + ex.length) f
    linkReg rfl hR0 hR1 hR2 hqE (by show E.jump = none; rw [hkE.jump]; exact hkT.jump)
    (by show E.trap = false; rw [hkE.trap]; exact hkT.trap)
    (by show retOk prog (E.g linkReg).toNat = true; rw [hE7]; exact hra)
  refine ⟨{ E with pc := ret }, ?_,
    rfl, ?_, ?_, ?_, hv0, fun j hj => ?_, fun x hx => ?_, hqE, ?_, ?_⟩
  · refine Steps.pre pro.length hpro (hrun1.trans (Steps.ofRun (ex.length + 3) fun f => ?_))
    rw [Nat.add_assoc, hexr, Nat.add_comm 3 f, hretR]
    show run prog f { E with pc := (E.g linkReg).toNat } = _
    rw [hE7]
  · show E.rs = s0.rs; rw [hkE.rs, hkT.rs, hPrs]
  · show E.sp = s0.sp; rw [hspE, hTsp]; exact BitVec.add_sub_cancel _ _
  · show E.mem = m1; rw [hmE, hmT]
  · show E.g j = s0.g j
    rw [hg8 j hj, hkT.g j (by omega), hPg]
  · show E.a x = s0.a x; rw [haE x (KeptA.ne_ta x hx), hkT.a x hx, hPa]
  · show E.jump = none; rw [hkE.jump]; exact hkT.jump
  · show E.trap = false; rw [hkE.trap]; exact hkT.trap

/-- **A checked function, soft linkage, from its entry** (`checkedFunction`'s shape, docs/BACKEND.md): the stack check passes when the frame fits below `lim` (`hfit`), changing only `g6` and
the flags, and then `funGen_soft_ok` runs from its end, with `SpOk` for the frame from the
check (`spOk_of_fit`). -/
theorem funGenC_soft_ok' {ks : List (String × (St → St))} (prog : Array Op) (F ret : Nat) (fr : Frame) (bodyCode : List Op)
    (result : Expr) (need : Nat) (hb : need ≤ 8) (hr : result.need ≤ 8)
    (hleaf : fr.leaf = true → need ≤ 7 ∧ result.need ≤ 7) (hpar : fr.params ≤ 6)
    (lim : Word) (ovf : Nat) {extra : Nat}
    (hF : Placed prog F (stackCheck fr lim ovf limitSym extra ++
      (prologue .soft fr ++ bodyCode ++ epilogue .soft fr result)))
    (s0 : St) (hpc : s0.pc = F) (hq : s0.Quiet)
    (hlim : fr.size + extra ≤ lim.toNat ∧ lim.toNat < 2 ^ 19) (hbase : spMax ≤ s0.sp.toNat)
    (hfit : (lim - BitVec.ofNat 32 (fr.size + extra)).ult s0.sp = false)
    (hj : s0.jump = none) (ht : s0.trap = false)
    (hret : (s0.g linkReg).toNat = ret) (hra : retOk prog ret = true) (Q : (Nat → Half) → Word → Prop)
    (hbody : ∀ P : St, P.pc = F + 6 + (prologue .soft fr).length →
      P.sp = s0.sp + BitVec.ofNat 32 fr.size →
      P.mem = entryMem (savesLink .soft fr) s0.mem (s0.sp + BitVec.ofNat 32 fr.size) s0.g
        fr.params → P.Quiet → P.jump = none → P.trap = false →
      OvfRun prog ks ovf P ∨ ∃ T v, Steps prog ks P T ∧
        T.pc = F + 6 + (prologue .soft fr).length + bodyCode.length ∧ KeptA need P T ∧
        (fr.leaf = false → readWord T.mem ((s0.sp + BitVec.ofNat 32 fr.size).toNat - linkHalf) =
          readWord (entryMem true s0.mem (s0.sp + BitVec.ofNat 32 fr.size) s0.g fr.params)
            ((s0.sp + BitVec.ofNat 32 fr.size).toNat - linkHalf)) ∧
        result.eval (s0.sp + BitVec.ofNat 32 fr.size) T.mem = some v ∧ Q T.mem v) :
    OvfRun prog ks ovf s0 ∨ ∃ m1 v, Q m1 v ∧ ∃ t, Steps prog ks s0 t ∧
      t.pc = ret ∧ t.rs = s0.rs ∧ t.sp = s0.sp ∧ t.mem = m1 ∧ t.g (wr 0) = v ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s0.g j) ∧ (∀ x : A, 12 ≤ x.val → t.a x = s0.a x) ∧
      t.Quiet ∧ t.jump = none ∧ t.trap = false := by
  have hchk := check_run prog fr lim ovf F hF.left s0 hpc hq hj ht
  let s3 := checked s0 fr lim ovf F extra
  have h3pc : s3.pc = F + 6 := by simp [s3, checked, hfit]
  have hg3 : ∀ r : G, r ≠ 6 → s3.g r = s0.g r := fun r hr => by simp [s3, checked, upd, hr]
  have hent : ∀ b sp, entryMem b s3.mem sp s3.g fr.params = entryMem b s0.mem sp s0.g fr.params :=
    fun b sp => entryMem_congr b _ _ _ _ _ (fun i hi => hg3 _ (by
      intro e; have := congrArg Fin.val e; rw [wr_val _ (by omega)] at this
      have h6 : ((6 : G) : Nat) = 6 := rfl
      omega)) (hg3 _ (by decide))
  have hF' : Placed prog (F + 6) (prologue .soft fr ++ bodyCode ++ epilogue .soft fr result) := by
    have := hF.right; simpa [stackCheck] using this
  rcases funGen_soft_ok prog (F + 6) ret fr bodyCode result need hb hr hleaf hF' s3 h3pc hq
      (spOk_of_fit_le s0.sp lim fr.size (fr.size + extra) (by omega) hfit hlim.1 hlim.2 hbase)
      (sp_of_fit s0.sp lim _ hfit hlim.1 hlim.2) hj ht
      (by rw [hg3 _ (by decide)]; exact hret) hra Q ovf
      (fun P h1 h2 h3 h4 h5 h6 => by
        rcases hbody P h1 h2 (by rw [h3, hent]; rfl) h4 h5 h6 with hO | ⟨T, v, a1, a2, a3, a4, a5, a6⟩
        · exact Or.inl hO
        exact Or.inr ⟨T, v, a1, a2, a3, fun h => by rw [hent]; exact a4 h, a5, a6⟩) with
    hO | ⟨m1, v, hQ, t, hrun, hpc', hrs, hsp, hm, hv, hg, ha, hqt, hjt, htt⟩
  · exact Or.inl (OvfRun.pre hchk hO)
  refine Or.inr ⟨m1, v, hQ, t, Steps.pre 6 hchk hrun, hpc', hrs, hsp, hm, hv,
    fun j hj' => ?_, ha, hqt, hjt, htt⟩
  rw [hg j hj']
  exact hg3 j (by intro e; subst e; revert hj'; decide)

/-- **A function, soft linkage, from its entry, with or without the entry check** (`ck`): with
it, `funGenC_soft_ok'`; without, `funGen_soft_ok`, the frame's `SpOk` from the room either way. -/
theorem funGenC_soft_ok {ks : List (String × (St → St))} (prog : Array Op) (F ret : Nat) (fr : Frame) (bodyCode : List Op)
    (result : Expr) (need : Nat) (hb : need ≤ 8) (hr : result.need ≤ 8)
    (hleaf : fr.leaf = true → need ≤ 7 ∧ result.need ≤ 7) (hpar : fr.params ≤ 6)
    (lim : Word) (ovf : Nat) (ck : Bool) {extra : Nat}
    (hF : Placed prog F (chkCode ck fr lim ovf extra ++
      (prologue .soft fr ++ bodyCode ++ epilogue .soft fr result)))
    (s0 : St) (hpc : s0.pc = F) (hq : s0.Quiet)
    (hlim : fr.size + extra ≤ lim.toNat ∧ lim.toNat < 2 ^ 19) (hbase : spMax ≤ s0.sp.toNat)
    (hfit : ck = false → (lim - BitVec.ofNat 32 fr.size).ult s0.sp = false)
    (hj : s0.jump = none) (ht : s0.trap = false)
    (hret : (s0.g linkReg).toNat = ret) (hra : retOk prog ret = true) (Q : (Nat → Half) → Word → Prop)
    (hbody : (ck = true → (lim - BitVec.ofNat 32 (fr.size + extra)).ult s0.sp = false) →
      ∀ P : St, P.pc = F + chkLen ck + (prologue .soft fr).length →
      P.sp = s0.sp + BitVec.ofNat 32 fr.size →
      P.mem = entryMem (savesLink .soft fr) s0.mem (s0.sp + BitVec.ofNat 32 fr.size) s0.g
        fr.params → P.Quiet → P.jump = none → P.trap = false →
      OvfRun prog ks ovf P ∨ ∃ T v, Steps prog ks P T ∧
        T.pc = F + chkLen ck + (prologue .soft fr).length + bodyCode.length ∧ KeptA need P T ∧
        (fr.leaf = false → readWord T.mem ((s0.sp + BitVec.ofNat 32 fr.size).toNat - linkHalf) =
          readWord (entryMem true s0.mem (s0.sp + BitVec.ofNat 32 fr.size) s0.g fr.params)
            ((s0.sp + BitVec.ofNat 32 fr.size).toNat - linkHalf)) ∧
        result.eval (s0.sp + BitVec.ofNat 32 fr.size) T.mem = some v ∧ Q T.mem v) :
    OvfRun prog ks ovf s0 ∨ ∃ m1 v, Q m1 v ∧ ∃ t, Steps prog ks s0 t ∧
      t.pc = ret ∧ t.rs = s0.rs ∧ t.sp = s0.sp ∧ t.mem = m1 ∧ t.g (wr 0) = v ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s0.g j) ∧ (∀ x : A, 12 ≤ x.val → t.a x = s0.a x) ∧
      t.Quiet ∧ t.jump = none ∧ t.trap = false := by
  cases ck with
  | true =>
    cases hc : (lim - BitVec.ofNat 32 (fr.size + extra)).ult s0.sp with
    | true =>
      refine Or.inl ⟨checked s0 fr lim ovf F extra,
        Steps.ofRun 6 (check_run prog fr lim ovf F (by simpa [chkCode] using hF.left) s0 hpc hq hj ht), ?_, ?_, ?_⟩
      · simp [checked, hc]
      · simp [checked, hj]
      · simp [checked, ht]
    | false =>
      exact funGenC_soft_ok' prog F ret fr bodyCode result need hb hr hleaf hpar lim ovf hF s0 hpc hq
        hlim hbase hc hj ht hret hra Q (hbody fun _ => hc)
  | false =>
    have hF' : Placed prog F (prologue .soft fr ++ bodyCode ++ epilogue .soft fr result) := by
      simpa [chkCode] using hF
    exact funGen_soft_ok prog F ret fr bodyCode result need hb hr hleaf hF' s0 hpc hq
      (spOk_of_fit s0.sp lim fr.size (hfit rfl) (by omega) hlim.2 hbase)
      (sp_of_fit s0.sp lim _ (hfit rfl) (by omega) hlim.2) hj ht hret hra Q ovf
      (hbody fun h => Bool.noConfusion h)

omit [Vspa.Backend.Outs] in
/-- `passStack` of arguments that need at most 8 registers writes only `g0`–`g7`. -/
theorem passStack_in (n : Nat) (es : List Expr) (hes : ∀ e ∈ es, e.need ≤ 8) (r : G) (hr : 8 ≤ r.val) :
    ∀ (j : Nat), ∀ op ∈ passStack n es j, op.straight ∧ op.dst ≠ some r := by
  induction es with
  | nil => intro j op hop; simp [passStack] at hop
  | cons e es ih =>
    intro j op hop
    simp only [passStack, List.mem_append, List.mem_singleton] at hop
    rcases hop with (h | h) | h
    · have he := hes e List.mem_cons_self
      have hin := into_in e 0 (by omega) op h
      refine ⟨hin.1, fun hd => ?_⟩
      have := (hin.2.2.2.2 r hd).2
      omega
    · subst h; exact ⟨rfl, by simp [Op.dst]⟩
    · exact ih (fun e he => hes e (List.mem_cons_of_mem _ he)) (j + 1) op h

omit [Vspa.Backend.Outs] in
theorem passStack_g (n : Nat) (es : List Expr) (hes : ∀ e ∈ es, e.need ≤ 8) (j : Nat) (s : St)
    (hq : s.Quiet) (r : G) (hr : 8 ≤ r.val) : (runOps (passStack n es j) s).g r = s.g r :=
  runOps_g _ s r (passStack_in n es hes r hr j) (quiet_nopend hq r)

/-- **A Rattle call, soft linkage, of any callee** that keeps the calling convention: `hcallee` says
what the code at `F` does from its entry, with the arguments in place (`S.mem = ms` has the stack
arguments below `S.sp`), and nothing about how it was compiled. -/
theorem callAny_soft_ok {ks : List (String × (St → St))} (prog : Array Op) (at_ F : Nat)
    (args : List Expr) (home : Expr) (hh : home.need ≤ 7)
    (hstk : ∀ e ∈ args.drop 6, e.need ≤ 12)
    (hreg : ∀ i (h : i < (args.take 6).length), i + (args.take 6)[i].need ≤ 8)
    (hstk8 : ∀ e ∈ args.drop 6, e.need ≤ 8) (ovf : Nat)
    (hP : Placed prog at_ (callCode .soft at_ F args home))
    (s : St) (hpc : s.pc = at_) (hq : s.Quiet) (hok : SpOk s.sp)
    (hs1 : (s.sp + BitVec.ofNat 32 (2 * (args.drop 6).length)).toNat < 2 ^ 19)
    (hj : s.jump = none) (ht : s.trap = false)
    (ms : Nat → Half) (vs : List Word) (d : Word) (Q : (Nat → Half) → Word → Prop)
    (hms : stackMem s.sp (args.drop 6).length (args.drop 6) 0 s.mem = some ms)
    (hvs : EvalAll s.sp ms (args.take 6) vs) :
    let n := (args.drop 6).length
    let c := at_ + (passStack n (args.drop 6) 0 ++ passArgs (args.take 6) 0 ++ pushSp (2 * n)).length
    (∀ S : St, S.pc = F → S.Quiet → S.jump = none → S.trap = false →
      S.sp = s.sp + BitVec.ofNat 32 (2 * n) → S.mem = ms → retOk prog (c + 4) = true →
      S.g linkReg = BitVec.ofNat 32 (c + 4) →
      (∀ i, i < vs.length → S.g (wr i) = argRegs vs (BitVec.ofNat 32 (c + 4)) (wr i)) →
      OvfRun prog ks ovf S ∨ ∃ m1 v, Q m1 v ∧ ∃ t, Steps prog ks S t ∧
        t.pc = c + 4 ∧ t.rs = S.rs ∧ t.sp = S.sp ∧ t.mem = m1 ∧ t.g (wr 0) = v ∧
        (∀ j : G, 8 ≤ j.val → t.g j = S.g j) ∧ (∀ x : A, 12 ≤ x.val → t.a x = S.a x) ∧
        t.Quiet ∧ t.jump = none ∧ t.trap = false) →
    (∀ mm, home.eval s.sp mm = some d) →
    OvfRun prog ks ovf s ∨ ∃ m1 v, Q m1 v ∧ ∃ t, Steps prog ks s t ∧
      t.pc = at_ + (callCode .soft at_ F args home).length ∧
      t.mem = storeEffect m1 .bits32 d v ∧ t.sp = s.sp ∧ t.rs = s.rs ∧
      t.Quiet ∧ t.jump = none ∧ t.trap = false ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ (∀ x : A, 12 ≤ x.val → t.a x = s.a x) := by
  intro n c hcallee hhome
  let pass := passStack n (args.drop 6) 0 ++ passArgs (args.take 6) 0 ++ pushSp (2 * n)
  let post := popSp (2 * n) ++ into home 1 ++ selStore .bits32 (wr 1) (wr 0) (wr 2) (wr 3) (wr 4) ta
  have hcode : callCode .soft at_ F args home = pass ++ (callOps .soft c F ++ post) := by
    simp [callCode, pass, post, c, n, List.append_assoc]
  rw [hcode] at hP ⊢
  have hPpass : Placed prog at_ pass := hP.left
  have hPcall : Placed prog c (callOps .soft c F) := hP.right.left
  have hPpost : Placed prog (c + 4) post := by
    have := hP.right.right; simpa [callOps] using this
  -- the arguments
  obtain ⟨hm1, hq1, hsp1, ha1, hk1⟩ := passStack_ok n (args.drop 6) hstk 0 s ms hq hok hms
  have hS1g := passStack_g n (args.drop 6) hstk8 0 s hq
  generalize hS1 : runOps (passStack n (args.drop 6) 0) s = S1 at hm1 hq1 hsp1 ha1 hk1 hS1g
  obtain ⟨hv2, hq2, hm2, hsp2, hk2, hg2, ha2⟩ :=
    passArgs_ok (args.take 6) vs 0 8 (by omega) S1 hq1 s.sp ms hvs hsp1 hok hm1
      (fun i h => by have := hreg i h; omega)
  generalize hS2 : runOps (passArgs (args.take 6) 0) S1 = S2 at hv2 hq2 hm2 hsp2 hk2 hg2 ha2
  have hS3 : runOps pass s = { S2 with sp := S2.sp + BitVec.ofNat 32 (2 * n) } := by
    have h : (S2.sp + BitVec.ofNat 32 (2 * n)).toNat < 2 ^ 19 := by rw [hsp2, hsp1]; exact hs1
    simp only [pass, runOps_append, hS1, hS2, pushSp_run _ S2 hq2 h]
  have hstr : ∀ op ∈ pass, op.straight := by
    intro op hop
    simp only [pass, List.mem_append] at hop
    rcases hop with (h | h) | h
    · exact passStack_straight n _ hstk 0 op h
    · exact passArgs_straight _ 0 (fun i h => by have := hreg i h; omega) op h
    · exact pushSp_straight _ op h
  have hrun1 := run_seg prog pass at_ hPpass hstr s hpc hj ht
  rw [hS3] at hrun1
  let S3 : St := { S2 with sp := S2.sp + BitVec.ofNat 32 (2 * n), pc := at_ + pass.length }
  have hk12 := hk1.trans hk2
  -- the call
  have hcall := callOps_soft_run prog c F hPcall S3 rfl hq2 (by simp [S3, hk12.jump, hj])
    (by simp [S3, hk12.trap, ht])
  let S4 : St := { S3 with g := upd S3.g linkReg (BitVec.ofNat 32 (c + 4)), pc := F }
  have hm4 : S4.mem = ms := by show S2.mem = ms; rw [hm2, hm1]
  have hcg : ∀ i, i < vs.length → S4.g (wr i) = argRegs vs (BitVec.ofNat 32 (c + 4)) (wr i) := by
    intro i hi
    have hi6 : i < 6 := by
      have := hvs.length_eq; have := List.length_take_le 6 args
      omega
    have hne : wr i ≠ linkReg := by
      intro e; have := congrArg Fin.val e; rw [wr_val _ (by omega)] at this
      have h7 : (linkReg : Nat) = 7 := rfl
      omega
    have hlt : i < vs.length := hi
    show upd S2.g linkReg _ (wr i) = _
    simp only [upd, if_neg hne, argRegs]
    rw [show (wr i).val = i from wr_val _ (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt]
    have := hv2 i hlt; simpa using this
  have hl4 : S4.g linkReg = argRegs vs (BitVec.ofNat 32 (c + 4)) linkReg := by
    simp [S4, upd, argRegs]
  have hS4sp : S4.sp = s.sp + BitVec.ofNat 32 (2 * n) := by
    show S2.sp + _ = _; rw [hsp2, hsp1]
  rcases hcallee S4 rfl hq2 (by simp [S4, S3, hk12.jump, hj]) (by simp [S4, S3, hk12.trap, ht])
      hS4sp hm4 (retOk_call hPcall) (by simp [S4, upd]) hcg with
    hO | ⟨m1, v, hQ, T, hrun5, hpc5, hrs5, hsp5, hm5, hv5, hg5, ha5, hq5, hj5, ht5⟩
  · exact Or.inl (OvfRun.pre (k := pass.length + 4) (fun f => by rw [Nat.add_assoc, hrun1, hcall]) hO)
  have hhome := hhome m1
  refine Or.inr ⟨m1, v, hQ, ?_⟩
  -- after the return
  have hpoststr : ∀ op ∈ post, op.straight := by
    intro op hop
    simp only [post, List.mem_append] at hop
    rcases hop with (h | h) | h
    · exact popSp_straight _ op h
    · exact (into_in home 1 (by omega) op h).1
    · exact (selStore_in _ _ _ _ _ _ _ op h).1
  have hrun6 := run_seg prog post (c + 4) hPpost hpoststr T hpc5 hj5 ht5
  have hT6 : runOps (popSp (2 * n)) T = { T with sp := T.sp - BitVec.ofNat 32 (2 * n) } :=
    popSp_run _ _ hq5 (by
      rw [hsp5]; show (S2.sp + _ - _).toNat < _; rw [hsp2, hsp1, BitVec.add_sub_cancel]; exact hok.2)
  let T6 : St := { T with sp := T.sp - BitVec.ofNat 32 (2 * n) }
  have hq6 : T6.Quiet := hq5
  have hsp6 : T6.sp = s.sp := by
    show T.sp - _ = _; rw [hsp5]; show S2.sp + _ - _ = _; rw [hsp2, hsp1]
    exact BitVec.add_sub_cancel _ _
  obtain ⟨pm, pq, psp, pk, pg, pa⟩ := kpost_ok home hh T6 hq6 (by rw [hsp6]; exact hok) d (by rw [hsp6, show T6.mem = m1 from hm5]; exact hhome)
  have hpost : runOps post T = runOps (kpost home) T6 := by
    simp only [post, kpost, runOps_append, hT6, List.append_assoc]
    rfl
  refine ⟨{ runOps post T with pc := c + 4 + post.length }, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun j hj' => ?_, fun x hx => ?_⟩
  · exact Steps.pre (pass.length + 4) (fun f => by rw [Nat.add_assoc, hrun1, hcall])
      (hrun5.trans (Steps.ofRun post.length hrun6))
  · show c + 4 + post.length = at_ + (pass ++ (callOps .soft c F ++ post)).length
    simp [callOps, c, pass]; omega
  · show (runOps post T).mem = _; rw [hpost, pm, hv5.symm.trans ?_]
    · show storeEffect T6.mem .bits32 d (T6.g (wr 0)) = _; rw [show T6.mem = m1 from hm5]
    · rfl
  · show (runOps post T).sp = _; rw [hpost, psp, hsp6]
  · show (runOps post T).rs = _
    rw [hpost, pk.rs]; show T.rs = s.rs; rw [hrs5]; show S2.rs = s.rs; exact hk12.rs
  · show (runOps post T).Quiet; rw [hpost]; exact pq
  · show (runOps post T).jump = none; rw [hpost, pk.jump]; exact hj5
  · show (runOps post T).trap = false; rw [hpost, pk.trap]; exact ht5
  · show (runOps post T).g j = s.g j
    rw [hpost, pg j hj']
    show T.g j = s.g j
    rw [hg5 j hj']
    have hne : j ≠ linkReg := by intro e; rw [e] at hj'; exact absurd hj' (by decide)
    show upd S2.g linkReg _ j = s.g j
    simp only [upd, if_neg hne]
    rw [hg2 j (Or.inr hj'), hS1g j hj']
  · show (runOps post T).a x = s.a x
    rw [hpost, pa x (KeptA.ne_ta x hx)]
    show T.a x = s.a x
    rw [ha5 x hx]
    show S2.a x = s.a x
    rw [ha2 x (KeptA.ne_ta x hx), ha1 x (KeptA.ne_ta x hx)]

/-- **A Rattle call, soft linkage**, for any callee body code: `callCode_soft_ok` with the
callee's body run as a premise. -/
theorem callGen_soft_ok {ks : List (String × (St → St))} (prog : Array Op) (at_ F : Nat) (fr : Frame) (bodyCode : List Op)
    (result : Expr) (args : List Expr) (home : Expr) (need : Nat)
    (hb : need ≤ 8) (hr : result.need ≤ 8) (hh : home.need ≤ 7)
    (hleaf : fr.leaf = true → need ≤ 7 ∧ result.need ≤ 7)
    (hstk : ∀ e ∈ args.drop 6, e.need ≤ 12)
    (hreg : ∀ i (h : i < (args.take 6).length), i + (args.take 6)[i].need ≤ 8)
    (hstk8 : ∀ e ∈ args.drop 6, e.need ≤ 8)
    (lim : Word) (ovf : Nat) (ck : Bool) {extra : Nat}
    (hF : Placed prog F (chkCode ck fr lim ovf extra ++
      (prologue .soft fr ++ bodyCode ++ epilogue .soft fr result)))
    (hP : Placed prog at_ (callCode .soft at_ F args home))
    (s : St) (hpc : s.pc = at_) (hq : s.Quiet) (hok : SpOk s.sp)
    (hs1 : (s.sp + BitVec.ofNat 32 (2 * (args.drop 6).length)).toNat < 2 ^ 19)
    (hlimF : fr.size + extra ≤ lim.toNat ∧ lim.toNat < 2 ^ 19)
    (hbaseF : spMax ≤ (s.sp + BitVec.ofNat 32 (2 * (args.drop 6).length)).toNat)
    (hfitF : ck = false →
      (lim - BitVec.ofNat 32 fr.size).ult (s.sp + BitVec.ofNat 32 (2 * (args.drop 6).length)) = false)
    (hj : s.jump = none) (ht : s.trap = false)
    (ms : Nat → Half) (vs : List Word) (d : Word) (Q : (Nat → Half) → Word → Prop)
    (hms : stackMem s.sp (args.drop 6).length (args.drop 6) 0 s.mem = some ms)
    (hvs : EvalAll s.sp ms (args.take 6) vs) (hpar : fr.params ≤ vs.length)
    (hc4 : at_ + (passStack (args.drop 6).length (args.drop 6) 0 ++ passArgs (args.take 6) 0 ++
      pushSp (2 * (args.drop 6).length)).length + 4 < 2 ^ 32) :
    let n := (args.drop 6).length
    let spF := s.sp + BitVec.ofNat 32 (2 * n) + BitVec.ofNat 32 fr.size
    let c := at_ + (passStack n (args.drop 6) 0 ++ passArgs (args.take 6) 0 ++ pushSp (2 * n)).length
    ((ck = true → (lim - BitVec.ofNat 32 (fr.size + extra)).ult (s.sp + BitVec.ofNat 32 (2 * n)) = false) →
      ∀ P : St, P.pc = F + chkLen ck + (prologue .soft fr).length → P.sp = spF →
      P.mem = entryMem (savesLink .soft fr) ms spF (argRegs vs (BitVec.ofNat 32 (c + 4)))
        fr.params → P.Quiet → P.jump = none → P.trap = false →
      OvfRun prog ks ovf P ∨ ∃ T v, Steps prog ks P T ∧
        T.pc = F + chkLen ck + (prologue .soft fr).length + bodyCode.length ∧ KeptA need P T ∧
        (fr.leaf = false → readWord T.mem (spF.toNat - linkHalf) =
          readWord (entryMem true ms spF (argRegs vs (BitVec.ofNat 32 (c + 4))) fr.params)
            (spF.toNat - linkHalf)) ∧
        result.eval spF T.mem = some v ∧ Q T.mem v) →
    (∀ mm, home.eval s.sp mm = some d) →
    OvfRun prog ks ovf s ∨ ∃ m1 v, Q m1 v ∧ ∃ t, Steps prog ks s t ∧
      t.pc = at_ + (callCode .soft at_ F args home).length ∧
      t.mem = storeEffect m1 .bits32 d v ∧ t.sp = s.sp ∧ t.rs = s.rs ∧
      t.Quiet ∧ t.jump = none ∧ t.trap = false ∧
      (∀ j : G, 8 ≤ j.val → t.g j = s.g j) ∧ (∀ x : A, 12 ≤ x.val → t.a x = s.a x) := by
  intro n spF c hbody hhome
  refine callAny_soft_ok prog at_ F args home hh hstk hreg hstk8 ovf hP s hpc hq hok hs1 hj ht ms vs d Q hms hvs
    (fun S hSpc hSq hSj hSt hSsp hSm hra hSl hSg => ?_) hhome
  have hcg : ∀ i, i < fr.params → S.g (wr i) = argRegs vs (BitVec.ofNat 32 (c + 4)) (wr i) :=
    fun i hi => hSg i (by omega)
  have hl4 : S.g linkReg = argRegs vs (BitVec.ofNat 32 (c + 4)) linkReg := by
    have h0 : ∀ x : Word, argRegs vs x linkReg = x := fun x => by simp [argRegs]
    exact hSl.trans (h0 _).symm
  have hsp4 : S.sp + BitVec.ofNat 32 fr.size = spF := by rw [hSsp]
  have hent : ∀ b, entryMem b S.mem (S.sp + BitVec.ofNat 32 fr.size) S.g fr.params =
      entryMem b ms spF (argRegs vs (BitVec.ofNat 32 (c + 4))) fr.params := fun b => by
    rw [hSm, hsp4, entryMem_congr _ _ _ _ _ _ hcg hl4]
  exact funGenC_soft_ok prog F (c + 4) fr bodyCode result need hb hr hleaf
      (by have := hvs.length_eq; have := List.length_take_le 6 args; omega) lim ovf ck hF S hSpc hSq
      hlimF (by rw [hSsp]; exact hbaseF) (fun hck => by rw [hSsp]; exact hfitF hck)
      hSj hSt (by rw [hSl, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hc4) hra Q
      (fun hck P h1 h2 h3 h4 h5 h6 => by
        rcases hbody (fun h => by rw [← hSsp]; exact hck h)
          P h1 (h2.trans hsp4) (by rw [h3, hent]) h4 h5 h6 with hO | ⟨T, v, a1, a2, a3, a4, a5, a6⟩
        · exact Or.inl hO
        exact Or.inr ⟨T, v, a1, a2, a3, fun h => by rw [hent, hsp4]; exact a4 h,
          by rw [hsp4]; exact a5, a6⟩)

end Vspa.Backend
