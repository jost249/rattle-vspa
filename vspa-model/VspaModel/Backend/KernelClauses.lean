/-
What the kernels other than `pf_copy_sx` ask of their arguments, in the words of a Rattle clause: byte
addresses and lengths in bytes (docs/PROOFS.md, "What a kernel's clause has to ask"). `pf_copy_sx` has
`copyReq_iff` in `CopyClause.lean`.

Each theorem is an equivalence: the clause's premises are the ones of the proved contract, no more and no
less. The address ranges of the contracts are missing on the left because they hold for every 32-bit address.
-/
import VspaModel.Backend.CopyClause
import VspaModel.Backend.CopybitsCall

namespace Vspa.Backend
open Vspa.Proofs

/-- `pf_sum_lo2_sx(line)`: the line on a word boundary. A `&[u32; 32]` has that by its type. -/
theorem sumLo2Req_iff (line : Word) : line.toNat % 4 = 0 ↔ sumLo2PreB [line] := by
  have h := line.isLt
  show _ ↔ line.toNat % 4 = 0 ∧ line.toNat / 2 + 64 ≤ 2 ^ 32
  omega

/-- The premises of a clause of `pf_bitrev_sx`: `dst` at a multiple of its own size, `src` on a line, apart. -/
structure BitrevReq (dst src : Word) : Prop where
  dst_block : dst.toNat % 4096 = 0
  src_line : src.toNat % 128 = 0
  apart : src.toNat + 4096 ≤ dst.toNat ∨ dst.toNat + 4096 ≤ src.toNat

/-- `bitrevKernel.pre` on the half-word addresses, which are even byte addresses halved. -/
theorem bitrevReq_iff (dst src : Word) :
    BitrevReq dst src ↔ Pre (dst >>> 1) (src >>> 1) ∧ dst.toNat % 2 = 0 ∧ src.toNat % 2 = 0 := by
  have hd := dst.isLt
  have hs := src.isLt
  have ed : (dst >>> 1).toNat = dst.toNat / 2 := toNat_shr1 dst
  have es : (src >>> 1).toNat = src.toNat / 2 := toNat_shr1 src
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, by omega, by omega⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7⟩
    exact ⟨by omega, by omega, by omega⟩

/-- The premises of a clause of `pf_copybits_sx`: as `CopyReq`, but the routine loads no line past the `n`. -/
structure CopybitsReq (y x n : Word) : Prop where
  pos : 0 < n.toNat
  bound : n.toNat ≤ 65536
  x_line : x.toNat % 128 = 0
  y_line : y.toNat % 128 = 0
  apart : x.toNat + 128 * n.toNat ≤ y.toNat ∨ y.toNat + 128 * n.toNat ≤ x.toNat

theorem copybitsReq_iff (y x n : Word) : CopybitsReq y x n ↔ copybitsPreB [y, x, n] := by
  have hx := x.isLt
  have hy := y.isLt
  have ex : (x >>> 1).toNat = x.toNat / 2 := toNat_shr1 x
  have ey : (y >>> 1).toNat = y.toNat / 2 := toNat_shr1 y
  show _ ↔ CbPre (x >>> 1) (y >>> 1) n.toNat ∧ y.toNat % 2 = 0 ∧ x.toNat % 2 = 0
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, by omega, by omega, by omega, by omega, by omega, h2⟩, by omega, by omega⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩
    exact ⟨h1, h7, by omega, by omega, by omega⟩

end Vspa.Backend
