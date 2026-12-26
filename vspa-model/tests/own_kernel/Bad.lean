/- Lists that `make prog` has to refuse (neg.py). -/
import OwnLook

namespace Bad
open Vspa.Backend

def none : List OwnKernel := []

/-- Two kernels of one name. -/
def twice : List OwnKernel := OwnLook.kernels ++ OwnLook.kernels

/-- The same kernel under the name of one that is proved in vspa-model. -/
def taken : List OwnKernel := OwnLook.kernels.map fun k =>
  { k with g := { k.g with sym := "pf_copy_sx" }, reads := ⟨k.reads.pre, k.reads.sem⟩
           contract := fun vals u h => let ⟨t, h1, h2⟩ := k.contract vals u ⟨h.len, h.quiet, h.jump, h.trap, h.regs, h.pre⟩
             ⟨t, h1, ⟨h2.quiet, h2.sp, h2.rs, h2.mem, h2.res, h2.g8, h2.a12⟩⟩ }

/-- Not a list of kernels. -/
def number : Nat := 1

end Bad
