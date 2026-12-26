/-
Where a whole packed program writes, at every bundle (docs/PROOFS.md, "The two calls of the entry").

`steps_totalIn` (`Pack/ProgPanic.lean`) carries the written words through the run of the unpacked program, and `safe_packed` (`Pack/MemRun.lean`)
carries them through the packer. `StepsIn.safe` joins the two, and `packed_mem` is the result. The states inside a kernel are `Vis.ker` (`Pack/FullPanic.lean`).
-/
import VspaModel.Pack.MemRun
import VspaModel.Pack.ProgPanic

variable [Vspa.Backend.Outs]

namespace Vspa.Pack.MemRun
open Vspa.Backend Vspa.Pack.BlockRun

variable {R : Nat → Prop} {Q : String → Nat → Prop} {prog : Array Op} {ks : List (String × (Backend.St → Backend.St))}

omit [Vspa.Backend.Outs] in
/-- A run that stops at a `badJump` before does so later. -/
theorem run_stop (prog : Array Op) : ∀ i d s, (Backend.run prog i s).trap = true → Backend.run prog (i + d) s = Backend.run prog i s
  | 0, d, s, h => by
    have h : s.trap = true := h
    cases d with
    | zero => rfl
    | succ d => rw [Nat.zero_add]; simp [Backend.run, h]
  | i + 1, d, s, h => by
    rw [show i + 1 + d = (i + d) + 1 by omega]
    revert h
    simp only [Backend.run]
    split
    · intro _; rfl
    · split
      · intro _; rfl
      · split
        · intro _; rfl
        · exact run_stop prog i d _

/-- **A run that writes in `R` only and ends outside the program is `Safe`**: `G` is "a state on it". -/
theorem _root_.Vspa.Backend.StepsIn.safe {s t : Backend.St} (h : StepsIn R Q prog ks s t) (ht : t.trap = false) (hp : prog[t.pc]? = none) :
    ∃ G, Safe R Q prog ks G ∧ G s := by
  have fix : oneP (ofArr prog) t = t := by simp [oneP, ht, ofArr, hp]
  suffices ∃ G, Safe R Q prog ks G ∧ G s ∧ (s.trap = true → s.pc ≠ prog.size + 1) from let ⟨G, a, b, _⟩ := this; ⟨G, a, b⟩
  induction h with
  | refl z =>
    refine ⟨fun x => x = z, ⟨?_, ?_, ?_⟩, rfl, by simp [ht]⟩
    · rintro x rfl _ r hr; rw [hp] at hr; cases hr
    · rintro x rfl _; rw [fix]; exact ⟨rfl, .refl _⟩
    · rintro x rfl h; rw [ht] at h; cases h
  | @run s u t j h hm _ ih =>
    obtain ⟨G, H, hu, hb⟩ := ih ht hp fix
    have e : Backend.run prog j s = u := h 0
    have nb : ¬ ((Backend.run prog j s).trap = true ∧ (Backend.run prog j s).pc = prog.size + 1) := by
      rw [e]; rintro ⟨h1, h2⟩; exact hb h1 h2
    have nbi : ∀ i, i ≤ j → ¬ ((Backend.run prog i s).trap = true ∧ (Backend.run prog i s).pc = prog.size + 1) := by
      rintro i hi ⟨h1, h2⟩
      have := run_stop prog i (j - i) s h1
      rw [show i + (j - i) = j by omega] at this
      exact nb (by rw [this]; exact ⟨h1, h2⟩)
    have r : ∀ i, i ≤ j → Backend.run prog i s = iter (ofArr prog) i s := fun i hi => by
      rw [run_eq_run0 prog i s (nbi i hi), run0_eq_iter]
    have uj : iter (ofArr prog) j s = u := by rw [← r j (Nat.le_refl _)]; exact e
    have ok := run_okAt prog j s nb
    refine ⟨fun x => G x ∨ ∃ i, i < j ∧ (iter (ofArr prog) i s).trap = false ∧ x = iter (ofArr prog) i s, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rintro x (hx | ⟨i, hi, -, rfl⟩)
      · exact H.okAt x hx
      · exact ok i hi
    · rintro x (hx | ⟨i, hi, -, rfl⟩) hxt
      · obtain ⟨a, b⟩ := H.one x hx hxt; exact ⟨.inl a, b⟩
      · rw [← iter_succ]
        refine ⟨?_, ?_⟩
        · by_cases hij : i + 1 = j
          · rw [hij, uj]; exact .inl hu
          · by_cases hq : (iter (ofArr prog) (i + 1) s).trap = false
            · exact .inr ⟨i + 1, by omega, hq, rfl⟩
            · have hq : (iter (ofArr prog) (i + 1) s).trap = true := by simpa using hq
              have := iter_add (ofArr prog) (i + 1) (j - (i + 1)) s
              rw [iter_fix (s := iter (ofArr prog) (i + 1) s) (by simp [oneP, hq]), show i + 1 + (j - (i + 1)) = j by omega, uj] at this
              rw [← this]; exact .inl hu
        · have a := hm i (by omega); have b := hm (i + 1) (by omega)
          rw [r i (by omega)] at a; rw [r (i + 1) (by omega)] at b
          exact a.symm.trans b
    · rintro x (hx | ⟨i, hi, hf, rfl⟩) hxt
      · obtain ⟨n, eff, a, b, c, d⟩ := H.hop x hx hxt; exact ⟨n, eff, a, b, .inl c, d⟩
      · rw [hf] at hxt; cases hxt
    · by_cases h0 : j = 0
      · subst h0; exact .inl (by rw [show s = u from uj]; exact hu)
      · by_cases hq : s.trap = false
        · exact .inr ⟨0, by omega, hq, rfl⟩
        · have hq : s.trap = true := by simpa using hq
          have := run_stop prog 0 j s hq
          rw [Nat.zero_add, e] at this
          exact .inl (by rw [this] at hu; exact hu)
    · intro hq hpc; exact nbi 0 (Nat.zero_le _) ⟨hq, hpc⟩
  | @hop s t name eff htr hop hk hm _ ih =>
    obtain ⟨G, H, hu, -⟩ := ih ht hp fix
    refine ⟨fun x => G x ∨ x = s, ⟨?_, ?_, ?_⟩, .inr rfl, fun _ hpc => by rw [hpc] at hop; simp at hop⟩
    · rintro x (hx | rfl)
      · exact H.okAt x hx
      · intro h; rw [htr] at h; cases h
    · rintro x (hx | rfl) hxt
      · obtain ⟨a, b⟩ := H.one x hx hxt; exact ⟨.inl a, b⟩
      · rw [htr] at hxt; cases hxt
    · rintro x (hx | rfl) hxt
      · obtain ⟨n, eff, a, b, c, d⟩ := H.hop x hx hxt; exact ⟨n, eff, a, b, .inl c, d⟩
      · exact ⟨name, eff, hop, hk, .inl hu, hm⟩

end Vspa.Pack.MemRun

namespace Vspa.Pack.ProgPacked
open Vspa.Backend Vspa.Backend.Mir Vspa.Pack.BlockRun Vspa.Pack.BlockCheck
open Vspa.Pack.MemRun

namespace Prg
variable {p : Prg}

/-- **The packed program, called from C, writes at no bundle outside the free stack, `Go` and, after a panic, the variables `V` of
`rattle_panic`.** The premises are those of `packed_totalA`. `S` holds of every state on the way, `s` is one of them, and `SafeP` says that no
bundle and no kernel leads out of `S` or changes a word outside `Wr`. So a word that is overwritten and put back is excluded too. -/
theorem packed_mem {cs : Packing} {lim : Word} (hok : p.ok lim = true) (hh : p.homed = true) (hcs : p.packOk cs lim = true)
    (hlow : lim.toNat < 2 ^ 19) (hfr : p.frames ≤ lim.toNat)
    {ks : List (String × (Backend.St → Backend.St))} (hFk : ForeignsOk ks p.fns) (hks : KsOk ks) (Gd : Nat → Bool) {Go : Nat → Bool} (hGt : p.onData = true → Small Go lim)
    {K : Backend.St → Backend.St} {V : Nat → Prop} {d : Nat} (hK : ks.lookup panicSym = some K) (hC : PanicC K V d) (hd : d + 73 ≤ stackReserve)
    (s : Backend.St) (hpc : s.pc = 0) (hq : s.Quiet) (hj : s.jump = none) (ht : s.trap = false)
    (hV : ∀ x, V x → x < s.sp.toNat ∨ (p.spAt s.sp).toNat ≤ x)
    (ret : Nat) (rest : List Nat) (hrs : s.rs = ret :: rest) (hret : ∀ x ∈ s.rs, (p.ops lim).length ≤ x) (hcalls : s.rs.length + p.returns lim ≤ 16)
    (hsb : spMax ≤ s.sp.toNat) (hsl : s.sp.toNat ≤ lim.toNat) (hsp : s.sp.toNat + 73 < 2 ^ 19) (hev : s.sp.toNat % 2 = 0)
    (hcs2 : 2 * p.kinds.length ≤ s.sp.toNat)
    (hGd : ∀ x, Gd x = true → x < s.sp.toNat ∨ lim.toNat ≤ x ∨ p.InArr s.sp x)
    (hsub : ∀ x, Go x = true → Gd x = true) (hGo : ∀ x, Go x = false → Gd x = true → p.arr = true ∧ p.entry.arrAt (2 * (p.frameAt s.sp).toNat) x = true)
    (fuel top : Nat) (htop : p.arr = true → top = 2 * (p.frameAt s.sp).toNat) (e : Nat → Word) (m : Nat → Half) (r : Mir.Res) (e1 : Nat → Word) (m1 : Nat → Half)
    (hAg : ∀ x, Gd x = true → s.mem x = m x) (he : ∀ i, i < p.entry.params → e i = cArgValS p.kinds s i)
    (hx : execG Gd p.fns fuel top p.entry.body e m = some (r, e1, m1)) (hr : r = .abort ∨ ∃ v, r = .ret v) :
    ∃ W, ((∀ x, ¬ W x) ∨ W = V) ∧ ∃ S, SafeP (Wr lim s.sp.toNat Go W) noHid (pbOf (p.blks cs lim)) ks S ∧ S s := by
  obtain ⟨hck, hop, hPK, h0, -⟩ := packOk_spec hcs
  have hlen : (opsOf (p.blks cs lim)).toArray.size = (p.ops lim).length := by rw [hop, List.size_toArray, opsF_length]
  have hnone : ∀ x, (p.ops lim).length ≤ x → (opsOf (p.blks cs lim)).toArray[x]? = none := fun x hx =>
    Array.getElem?_eq_none (by rw [hlen]; exact hx)
  obtain ⟨t, W, h, a1, -, -, -, a5, a6, a7⟩ := steps_totalIn hok hh hlow hfr hFk Gd hGt hK hC hd s hpc hq hj ht hV ret rest hrs (hret ret (by rw [hrs]; simp)) hsb hsl hsp hev hcs2 hGd hsub hGo fuel top htop e m r e1 m1 hAg he hx hr
  have h' : StepsIn (Wr lim s.sp.toNat Go W) noHid (opsOf (p.blks cs lim)).toArray ks s t := by rw [hop]; exact h
  obtain ⟨G, H, hG⟩ := h'.safe a6 (a1 ▸ hnone ret (hret ret (by rw [hrs]; simp)))
  have hout : ∀ x, (opsOf (p.blks cs lim)).toArray[x]? = none → (pbOf (p.blks cs lim)).bundle x = none := fun x hx => pbOf_out hck hx
  refine ⟨W, a7.imp (fun h => h.1) (fun h => h.1), _, safe_packed_of_check hck hout hks H, Bdy.on hPK hout ⟨hG, hpc ▸ bd_of_isStart hck h0, hq, hj, ht,
    fun x hx => .inl (hnone x (hret x hx)), by rw [hop]; exact returns_room hcalls⟩⟩

end Prg
end Vspa.Pack.ProgPacked
