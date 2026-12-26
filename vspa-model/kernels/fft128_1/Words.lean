/- `make words`: the words of the three tables in C are those that Lean has compared with the powers of the root (`table_ok` in FftError.lean). Exits 1 on any difference. -/
import VspaModel.Backend.FftError
open Vspa.Backend.Fft

def words (text name : String) : List Nat :=
  let body := (((text.splitOn (name ++ "[")).getD 1 "").splitOn "{").getD 1 ""
  (((body.splitOn "}").getD 0 "").splitOn "0x").drop 1 |>.map fun s => (s.toList.take 8).foldl (fun n c => 16 * n + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

def main (files : List String) : IO UInt32 := do
  let mut bad := files.length != 3
  for (file, name, lines) in files.zip [("fft64_w", 10), ("fft128_w", 18), ("fft256_w", 34)] do
    let text ← IO.FS.readFile file
    for inv in [false, true] do
      let there := words text (if inv then name ++ "_inverse" else name)
      let here := (List.range (32 * lines)).map fun i => (table inv (i / 32) (i % 32)).toNat
      if there != here then bad := true
      IO.println s!"{name}{if inv then "_inverse" else ""}: {there.length} words, {(there.zip here).countP fun p => p.1 == p.2} of {here.length} are Lean's"
  return if bad then 1 else 0
