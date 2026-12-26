/-
From `Steps` back to `runK` (`KernelRun.lean`): a run over calls of the known kernels that ends
in a state where the machine stops (no trap, no op at its `pc`) is what `runK` computes, for
every large enough fuel and the right number of kernel calls.
-/
import VspaModel.Backend.Steps
import VspaModel.Backend.KernelRun

variable [Vspa.Backend.Outs]

namespace Vspa.Backend

/-- `runK` with the fuel of its first stretch apart (`runK_eq_runK1`). -/
def runK1 (prog : Array Op) (fuel0 fuel : Nat) : Nat → St → St
  | 0, s => run prog fuel0 s
  | n + 1, s =>
    let t := run prog fuel0 s
    if t.trap then
      match prog[t.pc - 1]? with
      | some (.jsrExt name) =>
        match knownKernels.lookup name with
        | some eff => if t.rs.length < 16 then runK prog fuel n (hopState eff t) else t
        | none => t
      | _ => t
    else t

omit [Vspa.Backend.Outs] in
theorem runK_eq_runK1 (prog : Array Op) (fuel n : Nat) (s : St) :
    runK prog fuel n s = runK1 prog fuel fuel n s := by
  cases n <;> rfl

omit [Vspa.Backend.Outs] in
theorem runK1_congr (prog : Array Op) {f0 f0' fuel n : Nat} {s u : St}
    (h : run prog f0 s = run prog f0' u) : runK1 prog f0 fuel n s = runK1 prog f0' fuel n u := by
  cases n <;> simp only [runK1, h]

omit [Vspa.Backend.Outs] in
/-- A trapped state is where `run` stays. -/
theorem run_trapped (prog : Array Op) (s : St) (h : s.trap = true) : ∀ f, run prog f s = s
  | 0 => rfl
  | f + 1 => by simp [run, h]

omit [Vspa.Backend.Outs] in
/-- A state with no trap and no op at its `pc` is where `run` stays. -/
theorem run_stopped (prog : Array Op) (s : St) (ht : s.trap = false) (hn : prog[s.pc]? = none) :
    ∀ f, run prog f s = s
  | 0 => rfl
  | f + 1 => by simp [run, ht, hn]

/-- No `jsr` to the program's own functions (the backend links them in a register). -/
def NoJsr (prog : Array Op) : Prop := ∀ (i t : Nat), prog[i]? ≠ some (Op.jsr t)

omit [Vspa.Backend.Outs] in
/-- Without `jsr` the return stack only shrinks. -/
theorem run_rs {prog : Array Op} (hN : NoJsr prog) : ∀ (f : Nat) (s : St), (run prog f s).rs.length ≤ s.rs.length
  | 0, _ => Nat.le_refl _
  | f + 1, s => by
    rw [run]
    split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_refl _
      · rename_i op ho
        split
        · exact Nat.le_refl _
        · refine Nat.le_trans (run_rs hN f _) ?_
          have hadv : ∀ x : St, (advance x).rs = x.rs := by intro x; unfold advance; split <;> rfl
          have hw : ∀ (x : St) d v l, (x.write d v l).rs = x.rs := by intro x d v l; unfold St.write; split <;> rfl
          have hstep : (step { s with jump := none } op).rs.length ≤ s.rs.length := by
            cases op
            case jsr t => exact absurd ho (hN _ _)
            case rts =>
              simp only [step, exec]
              split
              · rename_i h; have h : s.rs = _ := h; rw [h]; simp
              · exact Nat.le_refl _
            case mvc c d r => simp only [step, exec]; split <;> simp [hw, age]
            case mvci c d v => simp only [step, exec]; split <;> simp [hw, age]
            case aluc c o d x y => simp only [step, exec]; split <;> simp [hw, age]
            case aluci c o d x v => simp only [step, exec]; split <;> simp [hw, age]
            case jmpc c t => simp only [step, exec]; split <;> exact Nat.le_refl _
            case setLoop r => simp only [step, exec]; split <;> exact Nat.le_refl _
            case loopEnd t => simp only [step, exec]; repeat' split
                              all_goals exact Nat.le_refl _
            all_goals simp [step, exec, hw, age]
          rw [hadv]
          split <;> exact hstep

omit [Vspa.Backend.Outs] in
theorem knownKernels_rs {name : String} {eff : St → St} (h : knownKernels.lookup name = some eff) (s : St) : (eff s).rs = s.rs := by
  simp only [knownKernels, List.lookup] at h
  repeat' split at h
  all_goals cases h
  all_goals rfl

/-- **`Steps` is `runK`.** A run over calls of the known kernels to a state where the machine
stops is `runK`'s, for every fuel from some `N` on, with `n` kernel calls, if an entry of the return stack is free at the start. -/
theorem Steps.toRunK {prog : Array Op} (hN : NoJsr prog) {s t : St} (h : Steps prog knownKernels s t)
    (hd : s.rs.length < 16) (ht : t.trap = false) (hn : prog[t.pc]? = none) :
    ∃ n N, ∀ fuel, N ≤ fuel → runK prog fuel n s = t := by
  suffices H : ∃ n N, ∀ f0 fuel, N ≤ f0 → N ≤ fuel → runK1 prog f0 fuel n s = t by
    obtain ⟨n, N, hN⟩ := H
    exact ⟨n, N, fun fuel hf => by rw [runK_eq_runK1]; exact hN fuel fuel hf hf⟩
  induction h with
  | refl s =>
    exact ⟨0, 0, fun f0 _ _ _ => by simp only [runK1]; exact run_stopped prog s ht hn f0⟩
  | @run s' u' _ j hj _ _ ih =>
    have hu : u' = Backend.run prog j s' := (hj 0).symm
    obtain ⟨n, N, hN⟩ := ih (by rw [hu]; exact Nat.lt_of_le_of_lt (run_rs hN j s') hd) ht hn
    refine ⟨n, N + j, fun f0 fuel h0 hf => ?_⟩
    have h1 : Backend.run prog f0 s' = Backend.run prog (f0 - j) u' := by
      have := hj (f0 - j); rwa [show j + (f0 - j) = f0 by omega] at this
    rw [runK1_congr prog h1]
    exact hN _ _ (by omega) (by omega)
  | @hop s _ name eff htr hop hk _ _ ih =>
    obtain ⟨n, N, hN⟩ := ih (by rw [show (hopState eff s).rs = s.rs from knownKernels_rs hk _]; exact hd) ht hn
    refine ⟨n + 1, N, fun f0 fuel h0 hf => ?_⟩
    simp only [runK1, run_trapped prog s htr, htr, if_true, hop, hk, if_pos hd]
    rw [runK_eq_runK1]
    exact hN _ _ hf hf

omit [Vspa.Backend.Outs] in
/-- A run of `runK` that ends untrapped is the run without the check of register jumps. -/
theorem runK_eq_runK0 (prog : Array Op) (fuel : Nat) : ∀ n s,
    (runK prog fuel n s).trap = false → runK prog fuel n s = runK0 prog fuel n s
  | 0, s, h => run_eq_run0 prog fuel s fun h' => by
      have h : (run prog fuel s).trap = false := h
      rw [h'.1] at h; cases h
  | n + 1, s, h => by
    have he : run prog fuel s = run0 prog fuel s := by
      refine run_eq_run0 prog fuel s fun ⟨h1, h2⟩ => ?_
      have hn : prog[(run prog fuel s).pc - 1]? = none := Array.getElem?_eq_none (by omega)
      unfold runK at h
      simp only [h1, if_true, hn] at h
      cases h
    unfold runK at h ⊢
    unfold runK0
    rw [← he]
    dsimp only at h ⊢
    split
    · rename_i htr
      rw [if_pos htr] at h
      split
      · rename_i name hop
        rw [hop] at h
        dsimp only at h
        split
        · rename_i eff hk
          rw [hk] at h
          dsimp only at h ⊢
          split
          · rename_i hr; rw [if_pos hr] at h; exact runK_eq_runK0 prog fuel n _ h
          · rfl
        · rfl
      · rfl
    · rfl

/-- `Steps.toRunK` for the machine without the check. -/
theorem Steps.toRunK0 {prog : Array Op} (hN : NoJsr prog) {s t : St} (h : Steps prog knownKernels s t)
    (hd : s.rs.length < 16) (ht : t.trap = false) (hn : prog[t.pc]? = none) :
    ∃ n N, ∀ fuel, N ≤ fuel → runK0 prog fuel n s = t := by
  obtain ⟨n, N, hN⟩ := h.toRunK hN hd ht hn
  refine ⟨n, N, fun fuel hf => ?_⟩
  have h1 := hN fuel hf
  rw [← runK_eq_runK0 prog fuel n s (by rw [h1]; exact ht)]; exact h1

/-- From a state where the machine stops, a run goes nowhere. -/
theorem Steps.stay {prog : Array Op} {ks : List (String × (St → St))} {s t : St} (h : Steps prog ks s t) (ht : s.trap = false)
    (hn : prog[s.pc]? = none) : t = s := by
  induction h with
  | refl => rfl
  | @run s u t j hj _ _ ih =>
    have e : s = u := by have := hj 0; rwa [run_stopped prog s ht hn] at this
    subst e; exact ih ht hn
  | hop htr _ _ _ _ _ => rw [ht] at htr; cases htr

/-- A run that ends where the machine stops goes through every state of its first stretch. -/
theorem Steps.after {prog : Array Op} {ks : List (String × (St → St))} {s t : St} (h : Steps prog ks s t) (ht : t.trap = false)
    (hn : prog[t.pc]? = none) : ∀ {j : Nat} {u : St}, (∀ f, Backend.run prog (j + f) s = Backend.run prog f u) → Steps prog ks u t := by
  induction h with
  | refl s =>
    intro j u hj
    have e : s = u := by have := hj 0; rwa [run_stopped prog s ht hn] at this
    subst e; exact .refl _
  | @run s v t i hi _ hr ih =>
    intro j u hj
    rcases Nat.le_total j i with h | h
    · refine Steps.run (i - j) (fun f => ?_) hr
      rw [← hj, show j + (i - j + f) = i + f by omega, hi]
    · refine ih ht hn (j := j - i) fun f => ?_
      rw [← hi, show i + (j - i + f) = j + f by omega, hj]
  | @hop s t name eff htr hop hk _ hr _ =>
    intro j u hj
    have e : s = u := by have := hj 0; rwa [run_trapped prog s htr] at this
    subst e; exact Steps.hop htr hop hk hr

/-- A run that ends where the machine stops goes over the call at its start. -/
theorem Steps.afterHop {prog : Array Op} {ks : List (String × (St → St))} {s t : St} (h : Steps prog ks s t) (ht : t.trap = false)
    (htr : s.trap = true) {name : String} {eff : St → St} (hop : prog[s.pc - 1]? = some (.jsrExt name)) (hk : ks.lookup name = some eff) :
    Steps prog ks (hopState eff s) t := by
  induction h with
  | refl => rw [ht] at htr; cases htr
  | @run s u t j hj _ _ ih =>
    have e : s = u := by have := hj 0; rwa [run_trapped prog s htr] at this
    subst e; exact ih ht htr hop
  | @hop s t name' eff' _ hop' hk' _ hr _ =>
    rw [hop] at hop'; cases hop'
    rw [hk] at hk'; cases hk'
    exact hr

/-- A run over the known kernels has one state where it stops. -/
theorem Steps.stop_unique {prog : Array Op} {ks : List (String × (St → St))} {s t u : St} (h1 : Steps prog ks s t)
    (h2 : Steps prog ks s u) (ht : t.trap = false) (hu : u.trap = false)
    (htn : prog[t.pc]? = none) (hun : prog[u.pc]? = none) : t = u := by
  induction h1 with
  | refl s => exact (h2.stay ht htn).symm
  | run j hj _ _ ih => exact ih (h2.after hu hun hj) ht htn
  | hop htr hop hk _ _ ih => exact ih (h2.afterHop hu htr hop hk) ht htn

end Vspa.Backend
