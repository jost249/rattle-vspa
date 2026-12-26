/-
`pf_mul_sx` once more, now with the check of LineCheck.lean: the description is seven lines, and the proof has nothing in it about bundles (docs/PROOFS.md, "Line kernels").
Compare Mul.lean, MulPro.lean and MulIter.lean, which follow the text by hand; they also say what is known of unknown words, and this does not.
-/
import VspaModel.Proofs.LineLanes
import VspaModel.Proofs.Mul
import VspaModel.Proofs.LineText

namespace Vspa.Machine.Lines.MulText
open Vspa.Proofs Vspa.Proofs.Programs
open Vspa.Arith.Lane (srcConv wrConv zero)


def A (n : Nat) : Reg := ⟨true, n⟩
/-- x0[i] * x1[i], elementwise -/
def value : Tm := .au .rmad (.rd .straight {} 0 .halfFixed 0 (.ld 0 0 0) (.ld 0 0 1) .nil .nil) (.rd .straight {} 1 .halfFixed 0 (.ld 1 0 0) (.ld 1 0 1) .nil .nil)
  (.rd .zeros {} 2 .halfFixed 0 .nil .nil .nil .nil)
def shape : Shape := { out := A 0, bufs := [{ ptr := A 1, ahead := 4 }, { ptr := A 2, ahead := 4 }], clob := [A 0, A 1, A 2], want := (.wr .straight .halfFixed 0 value, .wr .straight .halfFixed 1 value) }
def pc : Nat := 0
def plan : Walk.Plan := line_plan_of% (MProg.mk "" #[] timedomainCode timedomainLabels timedomainLoopEnd) pc
theorem taken : accepts timedomainCode timedomainLoopEnd plan pc shape = true := by decide +kernel
theorem label : timedomainLabels.lookup "_pf_mul_sx" = some pc := by decide +kernel
theorem count : plan.count = some ⟨false, 0⟩ := by decide +kernel

theorem word (e : Env) (i j : Nat) (hj : j < 32) : wantW e shape i j = mulWord (e 0 i j) (e 1 i j) := by
  rw [want_straight e shape .halfFixed (by decide) value rfl i j hj]
  have h : ∀ n, n < 64 → value.val e i n = Vspa.Arith.Lane.rmad (srcConv .halfFixed ((hw (e 0 i) n).setWidth 32)) (srcConv .halfFixed ((hw (e 1 i) n).setWidth 32)) zero := by
    intro n hn
    show Vspa.Arith.Lane.rmad (rdVal _ _ _ _ _ _ n) (rdVal _ _ _ _ _ _ n) (rdVal _ _ _ _ _ _ n) = _
    rw [rd_straight 0 (by decide) _ (by decide) 0 (by decide) _ n hn, rd_straight 1 (by decide) _ (by decide) 0 (by decide) _ n hn, rd_zeros 2 (by decide) _ _ _ n hn,
      hw_congr _ _ (join_ld e i 0 0 _ _) n hn, hw_congr _ _ (join_ld e i 1 0 _ _) n hn]
    rfl
  rw [h _ (by omega), h _ (by omega), hw_even, hw_odd, hw_even, hw_odd]
  rfl

/-- `mul_ready` once more (without its last part, on unknown words). -/
theorem mul_again (p : MProg) (hp : (p.code, p.labels, p.loopEnd) = (timedomainCode, timedomainLabels, timedomainLoopEnd))
    (s : St) (hs : Fresh s) (hau : AuReady s) (hpre : MuPre (s.a[1]!) (s.a[2]!) (s.a[0]!) (s.g[0]!).toNat) :
    ∃ t, run p "_pf_mul_sx" s = .ok t ∧
      (∀ g, g < 32 * (s.g[0]!).toNat → t.memWord ((s.a[0]!).toNat / 2 + g) = mulWord (s.memWord ((s.a[1]!).toNat / 2 + g)) (s.memWord ((s.a[2]!).toNat / 2 + g))) ∧
      (∀ w, (w < (s.a[0]!).toNat / 2 ∨ (s.a[0]!).toNat / 2 + 32 * (s.g[0]!).toNat ≤ w) → t.memWord w = s.memWord w) ∧
      kept [0, 1, 2] 20 t.a = kept [0, 1, 2] 20 s.a ∧ kept [] 12 t.g = kept [] 12 s.g ∧ t.sload = [] ∧ t.halted = true ∧ t.fault = none ∧ AuRest t := by
  obtain ⟨file, bundles, code, labels, le⟩ := p
  cases hp
  have hln : shape.lines (s.g[0]!).toNat = (s.g[0]!).toNat := by show 1 * _ + 0 = _; omega
  have hr : ∀ n, s.reg (A n) = s.a[n]! := fun _ => rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hpre
  obtain ⟨t, t1, t2, t3, t4⟩ := run_lines ⟨file, bundles, timedomainCode, timedomainLabels, timedomainLoopEnd⟩ plan shape "_pf_mul_sx" pc label taken s hs hau (s.g[0]!).toNat ⟨fun r hr => by rw [count] at hr; cases hr; rfl, h1, h10⟩
    ⟨⟨h4, by rw [hln]; show (s.a[0]!).toNat + _ ≤ _; omega⟩, fun b hb => by
      have l4 : Buf.lines shape { ptr := A 1, ahead := 4 } (s.g[0]!).toNat = (s.g[0]!).toNat + 4 ∧ Buf.lines shape { ptr := A 2, ahead := 4 } (s.g[0]!).toNat = (s.g[0]!).toNat + 4 := by
        unfold Buf.lines shape; constructor <;> simp
      rw [hln]
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [l4.1]; simp only [hr, show shape.out = A 0 from rfl]; exact ⟨h2, by omega, .inr (by omega)⟩
      · rcases List.mem_cons.mp hb with rfl | hb
        · rw [l4.2]; simp only [hr, show shape.out = A 0 from rfl]; exact ⟨h3, by omega, .inr (by omega)⟩
        · cases hb⟩ [0, 1, 2] [] (by decide)
  rw [hln] at t2 t3
  refine ⟨t, t1, fun g hg => (t2 g hg).trans ?_, t3, t4⟩
  rw [show shape.at (s.g[0]!).toNat (g / 32) = g / 32 from rfl, word _ _ _ (Nat.mod_lt _ (by decide)), env_word s shape 0 _ rfl, env_word s shape 1 _ rfl]
  have e : ∀ x : Nat, x + 32 * (g / 32) + g % 32 = x + g := fun x => by omega
  rw [e, e]
  rfl
end Vspa.Machine.Lines.MulText
