/-
The MIR literals the translation proofs are about, as `FromRattle` makes them for vspa2
(docs/TRANSLATION.md). They are here, apart from the proofs, so that `vspa-isel-test` can
compare them with its own translation without building the proofs (`literals`).
-/
import VspaModel.Backend.Mir

namespace Vspa.Backend.Mir

open Vspa.Backend

/-! ## `copy_half`, `copy_word` -/

/-- `FromRattle`'s translation of `app::kernels::copy_half` (vspa2 MIR, 2026-12-21). -/
def copyHalfFn : Fn where
  name := "copy_half"
  params := 1
  locals := 21
  body := [
    .block [
      .assign 19 (.use (.loc 0)),
      .block [
        .block [
          .assign 4 (.use (.loc 19)),
          .assign 20 (.use (.loc 4)),
          .assign 6 (.use (.const 32768#32)),
          .assign 7 (.use (.loc 20)),
          .assign 8 (.binary .isEqual (.loc 7) (.loc 6)),
          .cond (.loc 8) [] [.exit 0],
          .assign 9 (.use (.const 0#32)),
          .assign 3 (.use (.loc 9)),
          .exit 1],
        .assign 10 (.use (.loc 19)),
        .assign 3 (.use (.loc 10))],
      .assign 1 (.use (.loc 3))],
    .ret (.loc 1)]

/-- `FromRattle`'s translation of `app::kernels::copy_word` (vspa2 MIR, 2026-12-21). -/
def copyWordFn : Fn where
  name := "copy_word"
  params := 1
  locals := 49
  body := [
    .block [
      .assign 34 (.use (.loc 0)),
      .assign 3 (.use (.loc 34)),
      .assign 37 (.use (.loc 3)),
      .assign 5 (.use (.const 65535#32)),
      .assign 6 (.use (.loc 37)),
      .assign 7 (.binary .and (.loc 6) (.loc 5)),
      .assign 36 (.use (.loc 7)),
      .assign 9 (.use (.loc 36)),
      .call 10 (.fn "copy_half") [(.loc 9)],
      .assign 35 (.use (.loc 10)),
      .assign 12 (.use (.loc 34)),
      .assign 40 (.use (.loc 12)),
      .assign 14 (.use (.const 16#32)),
      .assign 15 (.use (.loc 40)),
      .assign 42 (.binary .isBelow (.loc 14) (.const 32#32)),
      .cond (.loc 42) [] [.abort],
      .assign 16 (.binary .shiftRight (.loc 15) (.loc 14)),
      .assign 39 (.use (.loc 16)),
      .assign 18 (.use (.loc 39)),
      .call 19 (.fn "copy_half") [(.loc 18)],
      .assign 38 (.use (.loc 19)),
      .assign 21 (.use (.const 16#32)),
      .assign 22 (.use (.loc 38)),
      .assign 46 (.binary .isBelow (.loc 21) (.const 32#32)),
      .cond (.loc 46) [] [.abort],
      .assign 23 (.binary .shiftLeft (.loc 22) (.loc 21)),
      .assign 24 (.use (.loc 35)),
      .assign 25 (.binary .or (.loc 24) (.loc 23)),
      .assign 1 (.use (.loc 25))],
    .ret (.loc 1)]


/-! ## `sum_lo2_indexed` -/

/-- The loop's round: test `i < 32`, the bounds checks, the load, the overflow checks. -/
def sumRound : List Stmt := [
  .assign 13 (.use (.loc 62)),
  .assign 65 (.use (.loc 13)),
  .assign 15 (.use (.const 32#32)),
  .assign 16 (.use (.loc 65)),
  .assign 17 (.binary .isBelow (.loc 16) (.loc 15)),
  .cond (.loc 17) [] [.exit 0],
  .assign 18 (.use (.loc 62)),
  .assign 67 (.use (.loc 18)),
  .assign 20 (.use (.loc 67)),
  .assign 51 (.use (.loc 59)),
  .assign 70 (.binary .isBelow (.loc 20) (.const 32#32)),
  .cond (.loc 70) [] [.abort],
  .assign 71 (.binary .shiftLeft (.loc 20) (.const 2#32)),
  .assign 71 (.binary .add (.loc 51) (.loc 71)),
  .assign 57 (.use (.loc 71)),
  .assign 21 (.use (.loc 57)),
  .assign 22 (.use (.loc 67)),
  .assign 51 (.use (.loc 59)),
  .assign 72 (.binary .isBelow (.loc 22) (.const 32#32)),
  .cond (.loc 72) [] [.abort],
  .assign 73 (.binary .shiftLeft (.loc 22) (.const 2#32)),
  .assign 73 (.binary .add (.loc 51) (.loc 73)),
  .assign 57 (.use (.loc 73)),
  .assign 23 (.load .bits32 (.loc 57)),
  .assign 69 (.use (.loc 23)),
  .assign 25 (.use (.const 32767#32)),
  .assign 26 (.use (.loc 69)),
  .assign 27 (.binary .and (.loc 26) (.loc 25)),
  .assign 68 (.use (.loc 27)),
  .assign 29 (.use (.loc 68)),
  .assign 30 (.use (.loc 60)),
  .assign 74 (.binary .add (.loc 30) (.loc 29)),
  .assign 75 (.binary .isBelow (.loc 74) (.loc 30)),
  .cond (.loc 75) [.abort] [],
  .assign 31 (.use (.loc 74)),
  .assign 60 (.use (.loc 31)),
  .assign 32 (.use (.const 0#32)),
  .assign 66 (.use (.loc 32)),
  .assign 34 (.use (.const 1#32)),
  .assign 79 (.use (.loc 34)),
  .assign 36 (.use (.loc 79)),
  .assign 37 (.use (.loc 62)),
  .assign 80 (.binary .add (.loc 37) (.loc 36)),
  .assign 81 (.binary .isBelow (.loc 80) (.loc 37)),
  .cond (.loc 81) [.abort] [],
  .assign 38 (.use (.loc 80)),
  .assign 62 (.use (.loc 38)),
  .assign 39 (.use (.const 0#32)),
  .assign 78 (.use (.loc 39)),
  .assign 41 (.use (.const 0#32)),
  .assign 12 (.use (.loc 41)),
  .exit 1]

/-- The loop's body: the round, then the way out when `i < 32` fails. -/
def sumBody : List Stmt := [
  .block ([.block sumRound] ++ [
    .assign 42 (.use (.const 0#32)),
    .assign 11 (.use (.loc 42)),
    .exit 2,
    .assign 12 (.use (.loc 44))])]

/-- Before the loop: `acc = 0`, `i = 0`. -/
def sumPre : List Stmt := [
  .assign 59 (.use (.loc 0)),
  .assign 3 (.use (.const 0#32)),
  .assign 61 (.use (.loc 3)),
  .block [.block [.assign 6 (.use (.loc 61)), .assign 60 (.use (.loc 6)), .exit 1]],
  .assign 7 (.use (.const 0#32)),
  .assign 63 (.use (.loc 7)),
  .block [.block [.assign 10 (.use (.loc 63)), .assign 62 (.use (.loc 10)), .exit 1]]]

/-- After the loop: `acc + acc`, checked. -/
def sumPost : List Stmt := [
  .assign 64 (.use (.loc 11)),
  .assign 46 (.use (.loc 60)),
  .assign 84 (.use (.loc 46)),
  .assign 48 (.use (.loc 60)),
  .assign 49 (.use (.loc 84)),
  .assign 85 (.binary .add (.loc 49) (.loc 48)),
  .assign 86 (.binary .isBelow (.loc 85) (.loc 49)),
  .cond (.loc 86) [.abort] [],
  .assign 50 (.use (.loc 85)),
  .assign 1 (.use (.loc 50))]

/-- `FromRattle`'s translation of `app::kernels::sum_lo2_indexed` (vspa2 MIR, 2026-12-21). -/
def sumLo2Fn : Fn where
  name := "sum_lo2_indexed"
  params := 1
  locals := 89
  body := [.block (sumPre ++ .block [.loop sumBody] :: sumPost), .ret (.loc 1)]

/-! ## Store loops -/

/-- `while i < N { *(base + 4 i) = v; i += 1 }`. -/
def fillBody (i c t a base v : Nat) (N : Word) : List Stmt := [
  .assign c (.binary .isBelow (.loc i) (.const N)),
  .cond (.loc c) [] [.exit 1],
  .assign t (.binary .shiftLeft (.loc i) (.const 2#32)),
  .assign a (.binary .add (.loc base) (.loc t)),
  .store .bits32 (.loc a) (.loc v),
  .assign i (.binary .add (.loc i) (.const 1#32))]

/-- `while i < N { *(dst + 4 i) = *(src + 4 i); i += 1 }`. -/
def copyBody (i c t a x src dst : Nat) (N : Word) : List Stmt := [
  .assign c (.binary .isBelow (.loc i) (.const N)),
  .cond (.loc c) [] [.exit 1],
  .assign t (.binary .shiftLeft (.loc i) (.const 2#32)),
  .assign a (.binary .add (.loc src) (.loc t)),
  .assign x (.load .bits32 (.loc a)),
  .assign a (.binary .add (.loc dst) (.loc t)),
  .store .bits32 (.loc a) (.loc x),
  .assign i (.binary .add (.loc i) (.const 1#32))]

/-! ## `sum_lo2_ab` and its callees -/

/-- `FromRattle`'s translation of `core`'s `u32::wrapping_mul` (vspa2 MIR, 2026-12-21). -/
def wrappingMulFn : Fn where
  name := "wrapping_mul"
  params := 2
  locals := 24
  body := [
    .block [
      .assign 21 (.use (.loc 0)),
      .assign 20 (.use (.loc 1)),
      .assign 5 (.use (.loc 21)),
      .assign 23 (.use (.loc 5)),
      .assign 7 (.use (.loc 20)),
      .assign 22 (.use (.loc 7)),
      .assign 9 (.use (.loc 23)),
      .assign 10 (.use (.loc 22)),
      .assign 11 (.binary .multiply (.loc 9) (.loc 10)),
      .assign 2 (.use (.loc 11))],
    .ret (.loc 2)]

/-- `FromRattle`'s translation of `core`'s `u32::wrapping_add`. -/
def wrappingAddFn : Fn where
  name := "wrapping_add"
  params := 2
  locals := 24
  body := [
    .block [
      .assign 21 (.use (.loc 0)),
      .assign 20 (.use (.loc 1)),
      .assign 5 (.use (.loc 21)),
      .assign 23 (.use (.loc 5)),
      .assign 7 (.use (.loc 20)),
      .assign 22 (.use (.loc 7)),
      .assign 9 (.use (.loc 23)),
      .assign 10 (.use (.loc 22)),
      .assign 11 (.binary .add (.loc 9) (.loc 10)),
      .assign 2 (.use (.loc 11))],
    .ret (.loc 2)]

/-- One round of `while i < 32 { line[i] = a ^ b.wrapping_mul(i); i = i.wrapping_add(1) }`. -/
def abRound : List Stmt := [
  .assign 16 (.use (.loc 145)),
  .assign 148 (.use (.loc 16)),
  .assign 18 (.use (.const 32#32)),
  .assign 19 (.use (.loc 148)),
  .assign 20 (.binary .isBelow (.loc 19) (.loc 18)),
  .cond (.loc 20)
    []
    [
      .exit 0],
  .assign 21 (.use (.loc 74)),
  .assign 152 (.use (.loc 21)),
  .assign 23 (.use (.loc 73)),
  .assign 154 (.use (.loc 23)),
  .assign 25 (.use (.loc 145)),
  .assign 153 (.use (.loc 25)),
  .assign 27 (.use (.loc 154)),
  .assign 28 (.use (.loc 153)),
  .call 29 (.fn "wrapping_mul") [(.loc 27), (.loc 28)],
  .assign 30 (.use (.loc 152)),
  .assign 31 (.binary .xor (.loc 30) (.loc 29)),
  .assign 151 (.use (.loc 31)),
  .assign 33 (.use (.loc 145)),
  .assign 34 (.use (.loc 33)),
  .assign 150 (.use (.loc 34)),
  .assign 36 (.use (.loc 150)),
  .assign 155 (.binary .isBelow (.loc 36) (.const 32#32)),
  .cond (.loc 155)
    []
    [
      .abort],
  .assign 156 (.binary .shiftLeft (.loc 36) (.const 2#32)),
  .assign 156 (.binary .add (.loc 8) (.loc 156)),
  .assign 71 (.use (.loc 156)),
  .assign 37 (.use (.loc 71)),
  .assign 38 (.use (.loc 150)),
  .assign 39 (.use (.loc 151)),
  .assign 40 (.use (.loc 150)),
  .assign 157 (.binary .isBelow (.loc 40) (.const 32#32)),
  .cond (.loc 157)
    []
    [
      .abort],
  .assign 158 (.binary .shiftLeft (.loc 40) (.const 2#32)),
  .assign 158 (.binary .add (.loc 8) (.loc 158)),
  .assign 71 (.use (.loc 158)),
  .store .bits32 (.loc 71) (.loc 39),
  .assign 41 (.use (.const 0#32)),
  .assign 149 (.use (.loc 41)),
  .assign 43 (.use (.loc 145)),
  .assign 162 (.use (.loc 43)),
  .assign 45 (.use (.const 1#32)),
  .assign 161 (.use (.loc 45)),
  .assign 47 (.use (.loc 162)),
  .assign 48 (.use (.loc 161)),
  .call 49 (.fn "wrapping_add") [(.loc 47), (.loc 48)],
  .assign 160 (.use (.loc 49)),
  .assign 51 (.use (.loc 160)),
  .assign 145 (.use (.loc 51)),
  .assign 52 (.use (.const 0#32)),
  .assign 159 (.use (.loc 52)),
  .assign 54 (.use (.const 0#32)),
  .assign 15 (.use (.loc 54)),
  .exit 1]

def abBody : List Stmt := [
  .block ([.block abRound] ++ [
    .assign 55 (.use (.const 0#32)),
    .assign 14 (.use (.loc 55)),
    .exit 2,
    .assign 15 (.use (.loc 57))])]

/-- Up to the zeroing loop of `line` (the temporary `[0u32; 32]` written straight into it,
`FromRattle.fuseTemps`). -/
def abPre : List Stmt := [
  .assign 74 (.use (.loc 0)),
  .assign 73 (.use (.loc 1)),
  .assign 8 (.addrOf 137),
  .assign 8 (.binary .add (.loc 8) (.const 124#32)),
  .assign 8 (.binary .and (.loc 8) (.const 4294967168#32)),
  .assign 5 (.use (.const 0#32)),
  .assign 143 (.use (.loc 8)),
  .assign 142 (.use (.loc 5)),
  .assign 138 (.use (.const 0#32))]

/-- `let mut i = 0`. -/
def abMid : List Stmt := [
  .assign 10 (.use (.const 0#32)),
  .assign 146 (.use (.loc 10)),
  .block [.block [.assign 13 (.use (.loc 146)), .assign 145 (.use (.loc 13)), .exit 1]]]

/-- `sum_lo2_indexed(&line)`. -/
def abPost : List Stmt := [
  .assign 147 (.use (.loc 14)),
  .assign 59 (.use (.loc 8)),
  .assign 164 (.use (.loc 59)),
  .assign 65 (.use (.loc 164)),
  .assign 61 (.use (.loc 65)),
  .assign 163 (.use (.loc 61)),
  .assign 63 (.use (.loc 163)),
  .call 64 (.fn "sum_lo2_indexed") [(.loc 63)],
  .assign 2 (.use (.loc 64))]

/-- `FromRattle`'s translation of `app::sum_lo2_ab` (vspa2 MIR, 2026-12-21; the temporary fused,
2026-12-22). -/
def sumLo2AbFn : Fn where
  name := "sum_lo2_ab"
  params := 2
  locals := 165
  body := [
    .block (abPre ++ [.block [.loop (fillBody 138 139 140 141 143 142 32#32)]]
      ++ abMid ++ [.block [.loop abBody]] ++ abPost),
    .ret (.loc 2)]

/-- The literals by the last segment of their Rattle path. -/
def literals : List (String × Fn) := [("copy_half", copyHalfFn), ("copy_word", copyWordFn),
  ("sum_lo2_indexed", sumLo2Fn), ("sum_lo2_ab", sumLo2AbFn), ("wrapping_mul", wrappingMulFn),
  ("wrapping_add", wrappingAddFn)]

end Vspa.Backend.Mir
