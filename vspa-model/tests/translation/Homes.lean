/-
Controls for the allocation check (Backend/Home.lean, docs/REGALLOC.md): small functions with a good or
a broken allocation, and what `Alloc.ok` has to say.

    lake env lean --run tests/translation/Homes.lean      (from vspa-model, after `lake build`)
-/
import VspaModel.Pack.ProgPacked
import VspaModel.Backend.Again
open Vspa.Backend Vspa.Backend.Mir

def fn (p : Nat) (b : List Stmt) (n := 20) : Fn := { name := "t", params := p, locals := n, body := b }
def rg (l : List (Nat × LSet)) : List LSet := (List.range 12).map fun k => (l.lookup k).getD 0
def one := LSet.one
def K (n : Nat) : Callee := .foreign { sym := "k", kinds := List.replicate n .int, sem := fun _ _ => (0, []) }
-- (name, expected, got)
def L : List Stmt := [.assign 1 (.use (.const 0#32)), .loop [.assign 2 (.binary .isBelow (.loc 1) (.loc 0)), .cond (.loc 2) [] [.ret (.loc 3)],
   .assign 3 (.binary .add (.loc 3) (.loc 1)), .assign 1 (.binary .add (.loc 1) (.const 1#32))]]
def L' := Stmt.assign 3 (.use (.const 0#32)) :: L
-- an address in an `a` register: written, then only read by word accesses, which may step it
def pw (v : Nat) (o : Operand) : Stmt := .assign v (.use o)
def ld (v p : Nat) (w := Width.bits32) : Stmt := .assign v (.load w (.loc p))
def stp (p : Nat) (c : BitVec 32 := 4#32) : Stmt := .assign p (.binary .add (.loc p) (.const c))
def ad (l : List (Nat × LSet)) : List LSet := (List.range 10).map fun k => (l.lookup k).getD 0
def A1 : Alloc := { regs := rg [(0, one 0), (1, one 2), (2, one 3)], adrs := ad [(4, one 1)] }
def A2 (q : List (Nat × LSet)) : Alloc := { regs := rg [(0, one 0), (1, one 2), (2, one 3)], adrs := ad q }
def two : List Stmt := [pw 1 (.loc 0), pw 4 (.loc 0), ld 2 1, stp 1, ld 3 4, stp 4, .assign 2 (.binary .add (.loc 2) (.loc 3)), .ret (.loc 2)]
-- a stack array: local 2
def AF : Vspa.Backend.Mir.Fn := fn 1 [.assign 1 (.addrOf 2), .store .bits32 (.loc 1) (.loc 0), .assign 3 (.load .bits32 (.loc 1)), .ret (.loc 3)] 4
def AA (arrays dead : LSet) : Alloc := { regs := rg [(0, one 0), (1, one 1), (2, one 3)], arrays, dead }
-- a leaf without a stub (`Fn.bareOk`)
def bk (al : Alloc) (f : Vspa.Backend.Mir.Fn) (ks : List CArg := [.int]) (F := 90) : Bool :=
  f.bareOk al Vspa.Pack.ProgPacked.immFit (fun _ => F) F 30 ks (bareCode al Vspa.Pack.ProgPacked.immFit (fun _ => F) f F 30 ks)
-- the leaf run with words of C in `g8` to `g11`: the result, and whether C gets them back
def leafRun (al : Alloc) (f : Vspa.Backend.Mir.Fn) (n : Vspa.Word) : Option Vspa.Word :=
  let code := (bareCode al Vspa.Pack.ProgPacked.immFit (fun _ => 90) f 90 30 [.int]).toArray
  let s : St := { g := fun j => if j.val = 0 then n else 0xABCD0000#32 + BitVec.ofNat 32 j.val, a := fun _ => 0x55555555#32, mem := fun _ => 0, rs := [5000] }
  let t := Vspa.Backend.run code 100000 s
  if t.pc = 5000 && !t.trap && t.sp == s.sp && [8, 9, 10, 11].all (fun j : G => t.g j == s.g j) then some (t.g 0) else none
-- three homes that C wants back
def L3 : List Stmt := [.assign 1 (.binary .add (.loc 0) (.const 3#32)), .assign 2 (.binary .multiply (.loc 1) (.loc 0)), .assign 3 (.binary .add (.loc 1) (.loc 2)), .ret (.loc 3)]
def al3 (saves : List (Nat × Nat)) : Alloc := { regs := rg [(0, one 0), (9, one 1), (10, one 2), (11, one 3)], saves }
def bl (r3 : Nat) (saves : List (Nat × Nat) := []) : Alloc := { regs := rg [(0, one 0), (1, one 1), (r3, one 3)], fused := one 2, saves }
-- a leaf with pointers: `a0` and `a1` hold two addresses halved, word `h/2` of the memory is `h`; the sum of what it reads, and whether C gets its registers back
def ptrRun (al : Alloc) (f : Vspa.Backend.Mir.Fn) (ks : List CArg) : Option Vspa.Word :=
  let code := (bareCode al Vspa.Pack.ProgPacked.immFit (fun _ => 90) f 90 30 ks).toArray
  let a0 : A → Vspa.Word := fun x => if x.val = 0 then 100#32 else if x.val = 1 then 200#32 else 0x55555555#32
  let m0 : Nat → Vspa.Half := fun h => if h % 2 = 0 then BitVec.ofNat 16 h else 0
  let s : St := { g := fun j => 0xABCD0000#32 + BitVec.ofNat 32 j.val, a := a0, mem := m0, rs := [5000] }
  let t := Vspa.Backend.run code 100000 s
  if t.pc = 5000 && !t.trap && t.sp == s.sp && [8, 9, 10, 11].all (fun j : G => t.g j == s.g j) then some (t.g 0) else none
def el (v b : Nat) (k : BitVec 32) : Stmt := .assign v (.elem (.loc b) (.const k))
-- 0 and 1 are pointers: word 3 of the first, and word 0 of the second
def LP : List Stmt := [el 2 0 3#32, ld 3 1, .assign 2 (.binary .add (.loc 2) (.loc 3)), .ret (.loc 2)]
def alP (r : Nat) (q : List (Nat × LSet)) (saves : List (Nat × Nat) := []) : Alloc := { regs := rg [(0, one 2), (r, one 3)], adrs := ad q, saves }
-- a comparison for each `if` (`Fn.again`, then `dce`, as in `Program.bits`): how many comparisons there are then, and whether the function still gives the same
def eq3 (v x : Nat) : Stmt := .assign v (.binary .isEqual (.loc x) (.const 3#32))
def iff (c : Nat) (v : BitVec 32) : Stmt := .cond (.loc c) [.assign 1 (.binary .add (.loc 1) (.const v))] []
partial def cmps : List Stmt → Nat
  | [] => 0
  | .assign _ (.binary .isEqual _ _) :: r => cmps r + 1
  | .cond _ a b :: r => cmps a + cmps b + cmps r
  | .block b :: r | .loop b :: r => cmps b + cmps r
  | _ :: r => cmps r
def ag (n : Nat) (b : List Stmt) : Bool :=
  let f := fn 1 (pw 1 (.const 0#32) :: b) 6
  let r := fun (f : Vspa.Backend.Mir.Fn) (x : Vspa.Word) => (exec [] 200 0 f.body (fun i => if i = 0 then x else 0#32) fun _ => 0).bind fun y => match y.1 with | .ret v => some v | _ => none
  let g := (Program.dce 16 [f.again]).getD 0 f
  cmps g.body == n && [0, 1, 2, 3, 4].all fun x => (r f (BitVec.ofNat 32 x)).isSome && r f (BitVec.ofNat 32 x) == r g (BitVec.ofNat 32 x)
def tests : List (String × Bool × Bool) := [
  ("loop, good", true, ({ regs := rg [(0, one 0), (1, one 1), (2, one 3)], fused := one 2 } : Alloc).ok (fn 1 L')),
  ("counter and sum in one register at the loop edge", false, ({ regs := rg [(0, one 0), (1, one 1 ||| one 3)], fused := one 2 } : Alloc).ok (fn 1 L')),
  ("bound and counter in one register", false, ({ regs := rg [(0, one 0 ||| one 1), (2, one 3)], fused := one 2 } : Alloc).ok (fn 1 L')),
  ("uninitialized local", false, ({ regs := rg [(0, one 0), (1, one 1), (2, one 3)], fused := one 2 } : Alloc).ok (fn 1 L)),
  ("scratch register as home", false, ({ regs := rg [(0, one 0), (6, one 1), (2, one 3)], fused := one 2 } : Alloc).ok (fn 1 L')),
  ("g7 as home in a leaf", false, ({ regs := rg [(0, one 0), (7, one 1), (2, one 3)], fused := one 2 } : Alloc).ok (fn 1 L')),
  ("g8 without a save", false, ({ regs := rg [(0, one 0), (8, one 1), (2, one 3)], fused := one 2 } : Alloc).ok (fn 1 L')),
  ("g8 with a save", true, ({ regs := rg [(0, one 0), (8, one 1), (2, one 3)], fused := one 2, saves := [(0, 1)] } : Alloc).ok (fn 1 L')),
  ("save word of a frame local", false, ({ regs := rg [(0, one 0), (8, one 1)], fused := one 2, saves := [(0, 3)] } : Alloc).ok (fn 1 L')),
  ("save word in an array", false, ({ regs := rg [(0, one 0), (8, one 1), (2, one 3)], fused := one 2, saves := [(0, 1)], arrays := one 1 } : Alloc).ok (fn 1 L')),
  ("two saves in one word", false, ({ regs := rg [(0, one 0), (8, one 1), (9, one 3)], fused := one 2, saves := [(0, 1), (1, 1)] } : Alloc).ok (fn 1 L')),
  ("two saves", true, ({ regs := rg [(0, one 0), (8, one 1), (9, one 3)], fused := one 2, saves := [(0, 1), (1, 3)] } : Alloc).ok (fn 1 L')),
  ("frame local in an array", false, ({ regs := rg [(0, one 0), (1, one 1)], fused := one 2, arrays := one 3 } : Alloc).ok (fn 1 L')),
  ("a local with two homes", false, ({ regs := rg [(0, one 0), (1, one 1), (2, one 3), (3, one 3)], fused := one 2 } : Alloc).ok (fn 1 L')),
  ("dead, but read", false, ({ regs := rg [(0, one 0), (1, one 1)], fused := one 2, dead := one 3 } : Alloc).ok (fn 1 L')),
  ("fused, but read again", false, ({ regs := rg [(0, one 0)], fused := one 2 } : Alloc).ok (fn 1 [.assign 2 (.binary .isEqual (.loc 0) (.const 1#32)), .cond (.loc 2) [] [], .ret (.loc 2)])),
  ("fused, no comparison", false, ({ regs := rg [(0, one 0)], fused := one 2 } : Alloc).ok (fn 1 [.assign 2 (.binary .add (.loc 0) (.const 1#32)), .cond (.loc 2) [] [], .ret (.loc 0)])),
  ("fused, cond not right behind", false, ({ regs := rg [(0, one 0)], fused := one 2 } : Alloc).ok (fn 1 [.assign 2 (.binary .isEqual (.loc 0) (.const 1#32)), .assign 0 (.use (.const 0#32)), .cond (.loc 2) [] [], .ret (.loc 0)])),
  ("across a call in g2", false, ({ regs := rg [(0, one 0), (2, one 1), (3, one 4)] } : Alloc).ok (fn 1 [.assign 1 (.use (.loc 0)), .call 4 (K 1) [.loc 0], .ret (.loc 1)])),
  ("across a call in g8", true, ({ regs := rg [(0, one 0), (8, one 1), (3, one 4)], saves := [(0, 1)] } : Alloc).ok (fn 1 [.assign 1 (.use (.loc 0)), .call 4 (K 1) [.loc 0], .ret (.loc 1)])),
  ("arguments swapped", false, ({ regs := rg [(0, one 0), (1, one 1), (3, one 4)] } : Alloc).ok (fn 2 [.call 4 (K 2) [.loc 1, .loc 0], .ret (.loc 4)])),
  ("arguments in place", true, ({ regs := rg [(0, one 0), (1, one 1), (3, one 4)] } : Alloc).ok (fn 2 [.call 4 (K 2) [.loc 0, .loc 1], .ret (.loc 4)])),
  ("copy shares", true, ({ regs := rg [(0, one 0 ||| one 1), (1, one 3)] } : Alloc).ok (fn 1 [.assign 1 (.use (.loc 0)), .assign 3 (.binary .add (.loc 0) (.loc 1)), .ret (.loc 3)])),
  ("copy shares, then one is changed", false, ({ regs := rg [(0, one 0 ||| one 1), (1, one 3)] } : Alloc).ok (fn 1 [.assign 1 (.use (.loc 0)), .assign 0 (.binary .add (.loc 0) (.const 1#32)), .assign 3 (.binary .add (.loc 0) (.loc 1)), .ret (.loc 3)])),
  ("parameter moved onto a later one", false, ({ regs := rg [(1, one 0), (2, one 1)] } : Alloc).ok (fn 2 [.ret (.loc 1)])),
  ("two parameters in one register", false, ({ regs := rg [(0, one 0 ||| one 1)] } : Alloc).ok (fn 2 [.ret (.loc 1)])),
  ("frame word out of reach", false, ({} : Alloc).ok (fn 1 [.assign 136 (.use (.loc 0)), .ret (.loc 136)] 200)),
  ("frame word just in reach", true, ({} : Alloc).ok (fn 1 [.assign 135 (.use (.loc 0)), .ret (.loc 135)] 200)),
  ("exit past the function", false, ({} : Alloc).ok (fn 1 [.exit 0])),
  ("address, loads", true, A1.ok (fn 1 [pw 1 (.loc 0), ld 2 1, stp 1, ld 3 1, stp 1, .ret (.loc 3)])),
  ("address, store", true, A1.ok (fn 1 [pw 1 (.loc 0), .store .bits32 (.loc 1) (.loc 0), stp 1, .ret (.loc 0)])),
  ("address, no step", true, A1.ok (fn 1 [pw 1 (.loc 0), ld 2 1, .ret (.loc 2)])),
  ("address, step by 8", false, A1.ok (fn 1 [pw 1 (.loc 0), ld 2 1, stp 1 8#32, .ret (.loc 2)])),
  ("address, store without a step", true, A1.ok (fn 1 [pw 1 (.loc 0), .store .bits32 (.loc 1) (.loc 0), .ret (.loc 0)])),
  ("address, step of another local", true, A1.ok (fn 1 [pw 1 (.loc 0), ld 2 1, stp 0, .ret (.loc 2)])),
  ("two addresses, no steps", true, (A2 [(4, one 1), (9, one 4)]).ok (fn 1 [pw 1 (.loc 0), pw 4 (.loc 0), ld 2 1, ld 3 4, .ret (.loc 3)])),
  ("address, step of another address", false, (A2 [(4, one 1), (9, one 4)]).ok (fn 1 [pw 1 (.loc 0), pw 4 (.loc 0), ld 2 1, stp 4, ld 3 4, .ret (.loc 3)])),
  ("address, a half without a step", true, A1.ok (fn 1 [pw 1 (.loc 0), ld 2 1 .bits16, .ret (.loc 2)])),
  ("address, step not right behind", false, A1.ok (fn 1 [pw 1 (.loc 0), ld 2 1, pw 3 (.loc 2), stp 1, .ret (.loc 3)])),
  ("address, a half and the step of a word", false, A1.ok (fn 1 [pw 1 (.loc 0), ld 2 1 .bits16, stp 1, .ret (.loc 2)])),
  ("address, a word and the step of a half", false, A1.ok (fn 1 [pw 1 (.loc 0), ld 2 1, stp 1 2#32, .ret (.loc 2)])),
  ("address, a half", true, A1.ok (fn 1 [pw 1 (.loc 0), ld 2 1 .bits16, stp 1 2#32, .ret (.loc 2)])),
  ("address, store of a half", true, A1.ok (fn 1 [pw 1 (.loc 0), .store .bits16 (.loc 1) (.loc 0), stp 1 2#32, .ret (.loc 0)])),
  ("address, a byte", false, A1.ok (fn 1 [pw 1 (.loc 0), ld 2 1 .bits8, .ret (.loc 2)])),
  ("address, a byte and a step", false, A1.ok (fn 1 [pw 1 (.loc 0), ld 2 1 .bits8, stp 1 1#32, .ret (.loc 2)])),
  ("address read as a value", false, A1.ok (fn 1 [pw 1 (.loc 0), ld 2 1, stp 1, .ret (.loc 1)])),
  ("address stored at itself", false, A1.ok (fn 1 [pw 1 (.loc 0), .store .bits32 (.loc 1) (.loc 1), stp 1, .ret (.loc 0)])),
  ("address never written", false, A1.ok (fn 1 [ld 2 1, stp 1, .ret (.loc 2)])),
  ("address across a call", false, A1.ok (fn 1 [pw 1 (.loc 0), .call 3 (K 1) [.loc 0], ld 2 1, stp 1, .ret (.loc 2)])),
  ("a parameter as address", true, ({ A1 with regs := rg [(1, one 2)], adrs := ad [(4, one 0)] } : Alloc).ok (fn 1 [ld 2 0, stp 0, .ret (.loc 2)])),
  ("a parameter as address, read as a value", false, ({ A1 with regs := rg [(1, one 2)], adrs := ad [(4, one 0)] } : Alloc).ok (fn 1 [ld 2 0, .ret (.loc 0)])),
  ("a parameter as address, across a call", false, ({ A1 with regs := rg [(0, one 2), (1, one 3)], adrs := ad [(4, one 0)] } : Alloc).ok (fn 1 [.call 3 (K 0) [], ld 2 0, .ret (.loc 2)])),
  ("two parameters in one address register", false, (alP 1 [(4, one 0 ||| one 1)]).ok (fn 2 LP)),
  ("two parameters as addresses", true, (alP 1 [(4, one 0), (5, one 1)]).ok (fn 2 LP)),
  ("the sixth parameter as address", true, (fn 7 [ld 7 5, .ret (.loc 7)]).homesOk (fun _ => none) false { regs := rg [(0, one 7)], adrs := ad [(4, one 5)] }),
  ("a parameter from the stack as address", false, (fn 7 [ld 7 6, .ret (.loc 7)]).homesOk (fun _ => none) false { regs := rg [(0, one 7)], adrs := ad [(4, one 6)] }),
  ("address in a g register, too", false, ({ A1 with regs := rg [(0, one 0), (1, one 2), (2, one 1)] } : Alloc).ok (fn 1 [pw 1 (.loc 0), ld 2 1, stp 1, .ret (.loc 2)])),
  ("two addresses", true, (A2 [(4, one 1), (9, one 4)]).ok (fn 1 two)),
  ("an address in a0", false, (A2 [(0, one 1), (9, one 4)]).ok (fn 1 two)),
  ("an address in a3", false, (A2 [(4, one 1), (3, one 4)]).ok (fn 1 two)),
  ("two addresses in one register", false, (A2 [(4, one 1 ||| one 4)]).ok (fn 1 two)),
  ("all in the frame", true, ({} : Alloc).ok (fn 1 L')),
  ("a stack array", true, AF.homesOk (fun _ => none) true (AA (one 2) (one 2))),
  ("a stack array that the allocation does not name", false, AF.homesOk (fun _ => none) true (AA 0 (one 2))),
  ("a stack array in a program without them", false, AF.homesOk (fun _ => none) false (AA (one 2) (one 2))),
  ("bare leaf", true, bk (bl 2) (fn 1 L' 4)),
  ("bare leaf, a pointer", true, bk (bl 2) (fn 1 L' 4) [.ptr]),
  ("bare leaf, a home that C wants back", true, bk (bl 9 [(1, 1)]) (fn 1 L' 4)),
  ("bare leaf, a home in g11", true, bk (bl 11 [(3, 1)]) (fn 1 L' 4)),
  ("bare leaf, a local in the frame", false, bk { regs := rg [(0, one 0), (1, one 1)], fused := one 2 } (fn 1 L' 4)),
  ("bare leaf with an abort", false, bk (bl 2) (fn 1 (.cond (.loc 0) [] [.abort] :: L') 4)),
  ("bare leaf with a kernel call", false, bk (bl 2) (fn 1 [.call 3 (K 1) [.loc 0], .ret (.loc 3)] 4)),
  ("bare leaf, fewer arguments than parameters", false, bk (bl 2) (fn 1 L' 4) []),
  ("bare leaf, seven arguments", false, bk (bl 2) (fn 1 L' 4) (List.replicate 7 .int)),
  ("bare leaf, no room before the function", false, bk (bl 2) (fn 1 L' 4) [.ptr] 1),
  ("bare leaf, a home that C wants back, not put away", false, bk (bl 9) (fn 1 L' 4)),
  ("bare leaf, another register put away", false, bk (bl 9 [(2, 1)]) (fn 1 L' 4)),
  ("bare leaf, three homes that C wants back", true, bk (al3 [(1, 0), (2, 1), (3, 2)]) (fn 1 L3 4)),
  ("bare leaf, two of three put away", false, bk (al3 [(1, 0), (2, 1)]) (fn 1 L3 4)),
  ("bare leaf runs, g9 comes back", true, [0, 1, 7, 100].all fun n => leafRun (bl 9 [(1, 1)]) (fn 1 L' 4) (BitVec.ofNat 32 n) == some (BitVec.ofNat 32 (n * (n - 1) / 2))),
  ("bare leaf runs, g9 to g11 come back", true, [0, 1, 7, 100].all fun n => leafRun (al3 [(1, 0), (2, 1), (3, 2)]) (fn 1 L3 4) (BitVec.ofNat 32 n) == some (BitVec.ofNat 32 ((n + 3) * (n + 1)))),
  ("a test for two ifs", true, ag 2 [eq3 2 0, iff 2 5#32, iff 2 9#32, .ret (.loc 1)]),
  ("a test for two ifs, one within another", true, ag 2 [eq3 2 0, .cond (.loc 0) [iff 2 5#32] [], iff 2 9#32, .ret (.loc 1)]),
  ("a test for one if right behind it", true, ag 1 [eq3 2 0, iff 2 5#32, .ret (.loc 1)]),
  ("a test that is also a number", true, ag 1 [eq3 2 0, iff 2 5#32, iff 2 9#32, .assign 1 (.binary .add (.loc 1) (.loc 2)), .ret (.loc 1)]),
  ("a test whose operand changes", true, ag 1 [eq3 2 0, iff 2 5#32, stp 0 1#32, iff 2 9#32, .ret (.loc 1)]),
  ("a test whose operand changes on one side", true, ag 1 [eq3 2 0, .cond (.loc 2) [stp 0 1#32] [], iff 2 9#32, .ret (.loc 1)]),
  ("a test whose operand changes later in the loop", true, ag 1 [eq3 2 0,
    .block [.loop [iff 2 5#32, stp 0 1#32, .assign 3 (.binary .isBelow (.loc 0) (.const 6#32)), .cond (.loc 3) [] [.exit 1]]], .ret (.loc 1)]),
  ("the count sees a comparison too few", false, ag 1 [eq3 2 0, iff 2 5#32, iff 2 9#32, .ret (.loc 1)]),
  ("bare leaf, two pointers in address registers", true, bk (alP 1 [(4, one 0), (5, one 1)]) (fn 2 LP 4) [.ptr, .ptr]),
  ("bare leaf runs, two pointers", true, ptrRun (alP 1 [(4, one 0), (5, one 1)]) (fn 2 LP 4) [.ptr, .ptr] == some 306#32),
  ("bare leaf runs, two pointers crossed", true, ptrRun (alP 1 [(5, one 0), (4, one 1)]) (fn 2 LP 4) [.ptr, .ptr] == some 306#32),
  ("bare leaf runs, a pointer in a g register, one in an address register", true,
    ptrRun { regs := rg [(0, one 0), (1, one 2), (2, one 3)], adrs := ad [(6, one 1)] } (fn 2 LP 4) [.ptr, .ptr] == some 306#32),
  ("bare leaf runs, a pointer as a number", true, ptrRun (alP 1 [(4, one 1), (5, one 2)] |> fun al => { al with regs := rg [(0, one 3), (1, one 4)] })
    (fn 3 [el 3 1 3#32, ld 4 2, .assign 3 (.binary .add (.loc 3) (.loc 4)), .ret (.loc 3)] 5) [.int, .ptr, .ptr] == some 306#32),
  ("bare leaf, pointers, and g9 put away beside a home", true, bk (alP 9 [(6, one 0), (7, one 1)] [(1, 1)]) (fn 2 LP 4) [.ptr, .ptr]),
  ("bare leaf runs, pointers, and g9 comes back", true, ptrRun (alP 9 [(6, one 0), (7, one 1)] [(1, 1)]) (fn 2 LP 4) [.ptr, .ptr] == some 306#32),
  ("a home is not where a register is put away", true, (parksOf (alP 9 [(6, one 0), (7, one 1)] [(1, 1)]) []).all fun p => p.2.val != 6 && p.2.val != 7),
  ("the run sees a register that does not come back", false, (leafRun (bl 9) (fn 1 L' 4) 7#32).isSome),
  ("a register for each: none left", false, (parksOf (al3 [(1, 0)]) ([6, 7, 8, 9, 11].map fun x : A => Op.toA x 0)).length == 1),
  ("one address register twice", false, distinctA [6, 7, 6]),
  ("a jump within the piece", true, Op.inPiece 50 [6] (.jmp 50)),
  ("a jump in front of the piece", false, Op.inPiece 50 [6] (.jmp 49)),
  ("a branch in front of the piece", false, Op.inPiece 50 [6] (.jmpc .eq 49)),
  ("a loop from in front of the piece", false, Op.inPiece 50 [6] (.loopEnd 49)),
  ("a return in the piece", false, Op.inPiece 50 [6] .rts),
  ("a jump to a register", false, Op.inPiece 50 [6] (.jmpR 7)),
  ("a call in the piece", false, Op.inPiece 50 [6] (.jsr 60)),
  ("a write to the register put away", false, Op.inPiece 50 [6] (.toA 6 0)),
  ("a step of the register put away", false, Op.inPiece 50 [6] (.ldPost 0 6 2))]
def main : IO UInt32 := do
  let bad := tests.filter fun (_, w, g) => w != g
  for (n, w, _) in bad do IO.println s!"BAD {n}: expected {w}"
  IO.println s!"homes: {tests.length} controls, {(tests.filter fun (_, w, _) => !w).length} to be refused, {bad.length} bad"
  return if bad.isEmpty then 0 else 1
