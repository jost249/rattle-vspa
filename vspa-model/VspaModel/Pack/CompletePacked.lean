/-
`complete`, packed (docs/BACKEND.md): the packer's bundles for the six ops, with the certificate that the
kernel checks, and memory before every bundle. The M4 may look between any two bundles.
-/
import VspaModel.Backend.Complete
import VspaModel.Pack.BlockCheck

namespace Vspa.Pack
open Vspa.Backend Vspa.Pack.BlockRun Vspa.Pack.BlockCheck

/-- The packer's output for `completeCode`: each store in a bundle of its own. -/
def completeCert : List Cert := [(3, true, 3, [0, 1, 2])]

def completeBlks : List Blk := (mkBlks completeCert completeCode).getD []

theorem completeCert_ok : checkCert completeCert completeCode = true := by kernel_true

private theorem bun0 : (pbOf completeBlks).bundle 0 = some [.st 0 0 (wr 2)] := by rfl
private theorem bun1 : (pbOf completeBlks).bundle 1 = some [.st 0 2 (wr 1)] := by rfl
private theorem bun2 : (pbOf completeBlks).bundle 2 = some [.st 0 4 (wr 0)] := by rfl
private theorem bun3 : (pbOf completeBlks).bundle 3 = some [.rts] := by rfl
private theorem bun4 : (pbOf completeBlks).bundle 4 = some [.nop] := by rfl
private theorem bun5 : (pbOf completeBlks).bundle 5 = some [.nop] := by rfl
private theorem nxt0 : (pbOf completeBlks).next 0 = 1 := by rfl
private theorem nxt1 : (pbOf completeBlks).next 1 = 2 := by rfl
private theorem nxt2 : (pbOf completeBlks).next 2 = 3 := by rfl
private theorem nxt3 : (pbOf completeBlks).next 3 = 4 := by rfl
private theorem nxt4 : (pbOf completeBlks).next 4 = 5 := by rfl

/-- **The packed routine bundle by bundle**: before bundle `k` memory has the first `k` of the three stores, in the order `result`,
`status`, `answer` (`answer_last` says what the M4 can conclude), and it ends as the plain one. -/
theorem complete_packed (s : Backend.St) (hq : s.Quiet) (hpc : s.pc = 0) (hj : s.jump = none) (ht : s.trap = false) (ret : Nat)
    (rest : List Nat) (hrs : s.rs = ret :: rest) :
    (∀ k, k ≤ 6 → (iter (pbOf completeBlks) k s).mem =
      replyAfter s.mem (s.a 0).toNat (s.g (wr 0)) (s.g (wr 1)) (s.g (wr 2)) (min k 3)) ∧
    iter (pbOf completeBlks) 6 s = { completeEff s with pc := ret, rs := rest } := by
  obtain ⟨hp, hf⟩ := hq
  obtain ⟨g, a, mem, flags, flagsP, pending, pc, jump, sp, rs, trap⟩ := s
  simp only at hp hf hpc hj ht hrs; subst hp hf hpc hj ht hrs
  constructor
  · intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases this with h | h | h | h | h | h | h <;> subst h <;> simp [iter, oneP, advanceP, ScalarSim.stepB, bun0, bun1, bun2, bun3, bun4, bun5, nxt0, nxt1, nxt2, nxt3, nxt4, exec, age, St.addr, replyAfter]
  · simp [iter, oneP, advanceP, ScalarSim.stepB, bun0, bun1, bun2, bun3, bun4, bun5, nxt0, nxt1, nxt2, nxt3, nxt4, exec, age, St.addr, replyAfter, completeEff]

/-- **What the M4 may conclude**, at any bundle of the packed routine: if it finds its request in `answer`, which was not there at the call, then
`value` and `status` are there, and all other memory, the message above all, is as at the call. So every store that the program made
before the call comes before `answer`. `h` is the half-word address of the reply. -/
theorem complete_told (s : Backend.St) (hq : s.Quiet) (hpc : s.pc = 0) (hj : s.jump = none) (ht : s.trap = false) (ret : Nat) (rest : List Nat)
    (hrs : s.rs = ret :: rest) (h : Nat) (hh : (s.a 0).toNat = h) (he : h % 2 = 0) (hb : h + 6 ≤ 2 ^ 31) (hold : readWord s.mem (h + 4) ≠ s.g (wr 0)) (k : Nat) (hk : k ≤ 6)
    (hnew : readWord (iter (pbOf completeBlks) k s).mem (h + 4) = s.g (wr 0)) :
    readWord (iter (pbOf completeBlks) k s).mem h = s.g (wr 2) ∧ readWord (iter (pbOf completeBlks) k s).mem (h + 2) = s.g (wr 1) ∧
      ∀ x, x < h ∨ h + 6 ≤ x → (iter (pbOf completeBlks) k s).mem x = s.mem x := by
  have hm := (complete_packed s hq hpc hj ht ret rest hrs).1 k hk
  rw [hh] at hm
  rw [hm] at hnew ⊢
  exact answer_last s.mem h he hb _ _ _ _ hold hnew

/-- The routine of `complete_packed` as text. -/
def completeText : List String :=
  ["    .section .text", s!"    .global _{completeSym}", s!"    .type _{completeSym}, @function", s!"_{completeSym}:"] ++
  (List.range 6).flatMap (fun k => (((pbOf completeBlks).bundle k).getD []).map fun op => s!"    {op.text fun _ => ""};") ++
  [s!"    .size _{completeSym}, .-_{completeSym}"]

end Vspa.Pack
