/-
`complete`, the platform call by which a Rattle `main` answers the M4: the routine, its effect, and its meaning in the MIR. The
proofs are in `Complete.lean`, the packed routine is in `Pack/CompletePacked.lean`.
-/
import VspaModel.Backend.Mir

namespace Vspa.Backend
open Mir

/-- What `complete` has done after its first `i` stores, with the reply at half-word `h`. The addresses are those of `St.addr`: bit 31 does not count. -/
def replyAfter (m : Nat → Half) (h : Nat) (request status result : Word) : Nat → (Nat → Half)
  | 0 => m
  | 1 => writeWord m ((h + 0) % 2 ^ 31) result
  | 2 => writeWord (writeWord m ((h + 0) % 2 ^ 31) result) ((h + 2) % 2 ^ 31) status
  | _ + 3 => writeWord (writeWord (writeWord m ((h + 0) % 2 ^ 31) result) ((h + 2) % 2 ^ 31) status) ((h + 4) % 2 ^ 31) request

def completeSym : String := "rattle_complete"

/-- `complete(reply, request, status, result)`: `a0` = reply (half-words), `g0`, `g1`, `g2` the words. -/
def completeCode : List Op := [.st 0 0 (wr 2), .st 0 2 (wr 1), .st 0 4 (wr 0), .rts, .nop, .nop]

/-- Its effect: the three words, nothing else. -/
def completeEff (s : St) : St := { s with mem := replyAfter s.mem (s.a 0).toNat (s.g (wr 0)) (s.g (wr 1)) (s.g (wr 2)) 3 }

/-- The meaning: three words from `reply` (a byte address) on. Reads nothing. -/
def Mir.complete : Mir.Foreign where
  sym := completeSym
  kinds := [.ptr, .int, .int, .int]
  result := false
  pre args _ := (args.headD 0#32).toNat % 4 = 0
  reads _ _ := False
  sem args _ :=
    let h := (args.headD 0#32).toNat / 2
    (0#32, wordWrites ((h + 0) % 2 ^ 31) (args.getD 3 0#32) ++
      (wordWrites ((h + 2) % 2 ^ 31) (args.getD 2 0#32) ++ wordWrites ((h + 4) % 2 ^ 31) (args.getD 1 0#32)))

end Vspa.Backend
