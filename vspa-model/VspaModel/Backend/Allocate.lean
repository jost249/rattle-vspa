/-
The allocator (docs/REGALLOC.md): picks a home for each local of a function. Nothing here is
trusted or proved: `Alloc.ok` decides whether the result is good, and `allocate` gives it only then.

1. Locals that are nothing but the word of the `cond` behind their comparison are `fused`, locals
   nobody reads are `dead`.
2. Two locals conflict where one is written while the other is live, unless it is the source of
   that copy. A local that is live across a call may only have `g9` to `g11`. Arguments and parameters
   bar the registers that `Alloc.argsOk` and `Alloc.paramsOk` rule out.
3. The locals take registers in the order of their uses, each use weighted by 8 per loop around it. Among
   the free ones a local takes that of its copies, arguments or parameter. The rest stay in the frame.
-/
import VspaModel.Backend.Home
import VspaModel.Backend.Unroll

namespace Vspa.Backend.Mir

open Vspa.Backend

namespace Allocate

structure Info where
  /-- Conflicts, a set per local. -/
  conf : Array LSet
  /-- Registers a local may not have, a set per local. -/
  bar : Array LSet
  /-- Weighted reads and writes. -/
  reads : Array Nat
  writes : Array Nat
  /-- `(local, local, weight)`: copies. -/
  pairs : Array (Nat × Nat × Nat) := #[]
  /-- `(local, register, weight)`: where a local is wanted. -/
  wants : Array (Nat × Nat × Nat) := #[]

abbrev M := StateM Info

def bits (S : LSet) (n : Nat) : List Nat := (List.range n).filter S.has

def read (w : Nat) : Operand → M Unit
  | .loc i => modify fun s => { s with reads := s.reads.modify i (· + w) }
  | .const _ => pure ()

def write (w n l : Nat) (out same : LSet) : M Unit := do
  modify fun s => { s with writes := s.writes.modify l (· + w) }
  let S := out.del (LSet.one l ||| same)
  modify fun s => { s with conf := s.conf.modify l (· ||| S) }
  for i in bits S n do modify fun s => { s with conf := s.conf.modify i (· ||| LSet.one l) }

def bar (l : Nat) (R : LSet) : M Unit := modify fun s => { s with bar := s.bar.modify l (· ||| R) }

def low (n : Nat) : LSet := 2 ^ n - 1

/-- Arguments: `g0`, `g1`, … in order. -/
def args (w : Nat) (os : List Operand) : M Unit := do
  for (o, i) in os.zipIdx do
    if let .loc l := o then
      bar l (low (min i 6))
      if i < 6 then modify fun s => { s with wants := s.wants.push (l, i, w) }

mutual
partial def stmt (al : Alloc) (n w : Nat) (ex : List LSet) (out : LSet) : Stmt → M Unit
  | .assign l rv => do
    if al.dead.has l then return
    match rv with
    | .use o | .unary _ o | .load _ o => read w o
    | .binary _ a b | .elem a b | .elemH _ a b => read w a; read w b
    | .addrOf _ => pure ()
    if al.fused.has l then return
    if let .use (.loc i) := rv then modify fun s => { s with pairs := s.pairs.push (l, i, w) }
    write w n l out rv.source
  | .store _ p v => do
    if !(match p with | .loc l => al.fused.has l | _ => false) then read w p
    read w v
  | .call l f as => do
    for o in as do read w o
    match f with
    | .fn _ => args w as
    | .foreign g => args w (intArgs g.kinds as)
    for i in bits (if f.writes then out.del (LSet.one l) else out) n do bar i 0xFF
    if f.writes then
      modify fun s => { s with wants := s.wants.push (l, 0, w) }
      if !al.dead.has l then write w n l out 0
  | .cond o a b => do
    if !(match o with | .loc l => al.fused.has l | _ => false) then read w o
    list al n w ex out a; list al n w ex out b
  | .block b => list al n w (out :: ex) out b
  | .loop b => do
    let H := loopHead fun H => Stmt.liveL al.dead (H :: ex) H b
    list al n (8 * w) (H :: ex) H b
  | .ret o => do
    read w o
    if let .loc l := o then modify fun s => { s with wants := s.wants.push (l, 0, w) }
  | .exit _ | .abort => pure ()
partial def list (al : Alloc) (n w : Nat) (ex : List LSet) (out : LSet) : List Stmt → M Unit
  | [] => pure ()
  | s :: r => do stmt al n w ex (Stmt.liveL al.dead ex out r) s; list al n w ex out r
end

/-! ### Fused and dead locals -/

/-- `(good, other)`: locals that some `cond` right behind takes from their comparison, and
locals that are written or read in any other way. -/
partial def scan (ex : List LSet) (out : LSet) : List Stmt → LSet × LSet
  | [] => (0, 0)
  | s :: r =>
    let after := Stmt.liveL 0 ex out r
    let (g, o) := match s, r with
      | .assign l rv, .cond (.loc l') a b :: r' =>
        let after' := Stmt.liveL 0 ex out r'
        let behind := Stmt.liveL 0 ex after' a ||| Stmt.liveL 0 ex after' b
        if l = l' && rv.compares && !behind.has l && !rv.uses.has l then
          let (g1, o1) := scan ex after' a; let (g2, o2) := scan ex after' b; let (g3, o3) := scan ex out r'
          (LSet.one l ||| g1 ||| g2 ||| g3, rv.uses ||| o1 ||| o2 ||| o3)
        else let (g, o) := scan ex out r; (g, LSet.one l ||| rv.uses ||| o)
      | .assign q rv@(.binary .atWord _ _), .store .bits32 (.loc q') v :: r'
      | .assign q rv@(.binary .atHalf _ _), .store .bits16 (.loc q') v :: r' =>
        -- the address of a store by index (`Alloc.idxHd`)
        if q = q' && !(Stmt.liveL 0 ex out r').has q && !rv.uses.has q && !v.uses.has q then
          let (g, o) := scan ex out r'; (LSet.one q ||| g, rv.uses ||| v.uses ||| o)
        else let (g, o) := scan ex out r; (g, LSet.one q ||| rv.uses ||| o)
      | s, r =>
        let (g, o) := scan ex out r
        let (g', o') := match s with
          | .assign l rv => (0, LSet.one l ||| rv.uses)
          | .store _ p v => (0, p.uses ||| v.uses)
          | .call l _ as => (0, LSet.one l ||| usesL as)
          | .cond c a b =>
            let (g1, o1) := scan ex after a; let (g2, o2) := scan ex after b
            (g1 ||| g2, c.uses ||| o1 ||| o2)
          | .block b => scan (after :: ex) after b
          | .loop b =>
            let H := loopHead fun H => Stmt.liveL 0 (H :: ex) H b
            scan (H :: ex) H b
          | .ret c => (0, c.uses)
          | .exit _ | .abort => (0, 0)
        (g ||| g', o ||| o')
    (g, o)

/-- Locals that are read, if the assignments to `dead` ones make no code. -/
partial def used (dead : LSet) : List Stmt → LSet
  | [] => 0
  | s :: r => (match s with
    | .assign l rv => if dead.has l then 0 else rv.uses
    | .store _ p v => p.uses ||| v.uses
    | .call _ _ as => usesL as
    | .cond c a b => c.uses ||| used dead a ||| used dead b
    | .block b | .loop b => used dead b
    | .ret c => c.uses
    | _ => 0) ||| used dead r

partial def written : List Stmt → LSet
  | [] => 0
  | s :: r => (match s with
    | .assign l _ | .call l _ _ => LSet.one l
    | .cond _ a b => written a ||| written b
    | .block b | .loop b => written b
    | _ => 0) ||| written r

/-- Locals that nobody reads, parameters too. -/
def deadOf (b : List Stmt) (n params : Nat) : LSet := Id.run do
  let mut d := 0
  for _ in List.range (n + 1) do
    let d' := (written b ||| low params).del (used d b)
    if d' == d then return d
    d := d'
  return d

/-! ### Addresses in `a` registers -/

/-- Locals that are read other than as the address of a word or half-word, alone or with the step right behind it (`Alloc.postHd`), and those that are read so. -/
partial def adrUses (dead fused : LSet) : List Stmt → LSet × LSet
  | [] => (0, 0)
  | s :: r =>
    let pair : Option (Nat × LSet) := match s, r with
      | .assign l (.load w (.loc p)), .assign q (.binary .add (.loc q') (.const c)) :: _ =>
        if p = q && q' = q && c = w.step && w != .bits8 && l ≠ q && !dead.has l then some (q, 0) else none
      | .assign l (.elemH true (.loc p) (.const i)), .assign q (.binary .add (.loc q') (.const c)) :: _ =>
        if i = 0#32 && p = q && q' = q && c = Width.step .bits16 && l ≠ q && !dead.has l then some (q, 0) else none
      | .store w (.loc p) v, .assign q (.binary .add (.loc q') (.const c)) :: _ =>
        if p = q && q' = q && c = w.step && w != .bits8 then some (q, v.uses) else none
      | _, _ => none
    match pair with
    | some (q, other) => let (o, g) := adrUses dead fused (r.drop 1); (o ||| other, g ||| LSet.one q)
    | none =>
      let (o, g) := adrUses dead fused r
      let (o', g') := match s with
        | .cond c a b => let (o1, g1) := adrUses dead fused a; let (o2, g2) := adrUses dead fused b; (c.uses ||| o1 ||| o2, g1 ||| g2)
        | .block b | .loop b => adrUses dead fused b
        | .assign l (.load .bits32 (.loc p)) | .assign l (.load .bits16 (.loc p)) => if dead.has l then (LSet.one p, 0) else (0, LSet.one p)
        | .assign l (.elem (.loc b) i) | .assign l (.elemH _ (.loc b) i) => if dead.has l then (0, 0) else (i.uses, LSet.one b)
        | .assign l (.binary .atWord (.loc b) i) | .assign l (.binary .atHalf (.loc b) i) => if dead.has l then (0, 0) else if fused.has l then (i.uses, LSet.one b) else (LSet.one b ||| i.uses, 0)
        | .store .bits32 (.loc p) v | .store .bits16 (.loc p) v => (v.uses, LSet.one p)
        | s => (used dead [s], 0)
      (o ||| o', g ||| g')

/-! ### Registers -/

/-- An allocation with at most the registers in `pool`. `turns`: of the registers that are as good, the one with the fewest locals, so that values of
rounds that overlap (Names.lean) stay apart and the schedule can move them. -/
def color (f : Fn) (pool : List Nat) (turns : Bool := false) : Alloc := Id.run do
  let n := f.locals
  let dead := deadOf f.body n f.params
  let (good, other) := scan [] 0 f.body
  let fused := (good.del other).del dead
  -- the words of locals that no statement names: they may belong to stack arrays
  let arrays := (low n).del (written f.body ||| used 0 f.body ||| low f.params)
  let al : Alloc := { dead := dead ||| arrays, fused, arrays }
  let np := min f.params 6
  let start : M Unit := do
    for i in List.range f.params do
      -- parameters stand apart from each other, and off the registers that later ones arrive in
      modify fun s => { s with conf := s.conf.modify i (· ||| (low f.params).del (LSet.one i)) }
      if i < np then
        bar i ((low np).del (low (i + 1)))
        modify fun s => { s with wants := s.wants.push (i, i, 1) }
    list al n 1 [] 0 f.body
  let z := Array.replicate n 0
  let (_, s) := start.run { conf := z, bar := z, reads := z, writes := z }
  -- a read from the frame costs a load and its three empty slots, a write one store
  let cost := fun l => 4 * s.reads[l]! + s.writes[l]!
  let live := (written f.body ||| used dead f.body).del (dead ||| fused)
  let order := ((bits live n).toArray.qsort fun a b => cost a > cost b || (cost a == cost b && a < b)).toList
  -- addresses that nothing else reads, and that no call crosses, parameters from a register too, each in a free one of `a4` to `a9`
  -- (`Alloc.noRing`)
  let (other, stepped) := adrUses dead fused f.body
  let mut adrs : Array LSet := Array.replicate 10 0
  for l in bits (((stepped.del other).del (dead ||| fused)).del ((low f.params).del (low 6))) n do
    if s.bar[l]!.has 7 then continue
    if let some a := [4, 5, 6, 7, 8, 9].find? fun a => (adrs[a]! &&& s.conf[l]!) == 0 then adrs := adrs.modify a (· ||| LSet.one l)
  let halved : LSet := adrs.foldl (· ||| ·) 0
  let order := order.filter fun l => !halved.has l
  let mut regs : Array LSet := Array.replicate 12 0
  let mut home : Array (Option Nat) := Array.replicate n none
  for l in order do
    let mut best : Option (Nat × Int) := none
    for r in pool do
      if s.bar[l]!.has r || (regs[r]! &&& s.conf[l]!) != 0 then continue
      -- a register that has to be saved costs a store and a load
      let mut v : Int := if !turns && r ≥ 8 && regs[r]! == 0 then -5 else 0
      if v + cost l ≤ 0 then continue
      for (a, b, w) in s.pairs do
        if (a == l && home[b]! == some r) || (b == l && home[a]! == some r) then v := v + w
      for (a, r', w) in s.wants do if a == l && r' == r then v := v + w
      if turns then v := 64 * v - (bits regs[r]! n).length
      if best.all (·.2 < v) then best := some (r, v)
    if let some (r, _) := best then
      regs := regs.modify r (· ||| LSet.one l)
      home := home.set! l (some r)
  -- the caller's registers go into words of locals that do not need theirs
  let free := (bits ((low (min n (maxNear + 1))).del arrays) n).filter fun l =>
    home[l]!.isSome || dead.has l || fused.has l || halved.has l
  let kept := (List.range 4).filter fun j => regs[8 + j]! != 0
  return { al with regs := regs.toList, saves := kept.zip free, adrs := if halved == 0 then [] else adrs.toList }

end Allocate

def Stmt.loads : Stmt → Bool
  | .assign _ (.load ..) | .assign _ (.elem ..) | .assign _ (.elemH ..) => true
  | _ => false

mutual
/-- A loop whose rounds load twice: in registers of their own the two can wait together. `y`: right inside a loop. -/
def Stmt.twoLoads : Stmt → Bool
  | .cond _ a b => Stmt.twoLoadsL false a || Stmt.twoLoadsL false b
  | .block b => Stmt.twoLoadsL false b
  | .loop b => Stmt.twoLoadsL true b
  | _ => false
def Stmt.twoLoadsL (y : Bool) : List Stmt → Bool
  | [] => false
  | s :: r => (y && s.loads && r.any Stmt.loads) || s.twoLoads || Stmt.twoLoadsL y r
end

/-- Homes for a function, if some good ones are found. `few`: only these registers, so that the tests
also reach the forms with operands in the frame. `g8` belongs to the entry stub (`Alloc.takes`). -/
def Fn.allocate (f : Fn) (few : Option (List Nat) := none) : Option Alloc :=
  let g7 := if Stmt.callsL f.body then [7] else []
  let pool := [0, 1, 2, 3, 4] ++ g7 ++ [9, 10, 11]
  let pool := match few with | some rs => pool.filter rs.contains | none => pool
  let good := fun (al : Alloc) => if al.ok f then some al else none
  let inRegs := fun (al : Alloc) => (List.range f.locals).all fun l => match al.home l with | .frame => false | _ => true
  -- a leaf without `g9` to `g11` needs no stub (Pack/BareLeaf.lean), which is worth more than registers to choose from
  (if Stmt.wideL f.body || Stmt.twoLoadsL false f.body then
      ((if Stmt.callsL f.body then none else good (Allocate.color f (pool.filter (· < 8)) true)).filter inRegs).orElse fun _ =>
        good (Allocate.color f pool true) else none).orElse fun _ => good (Allocate.color f pool)

end Vspa.Backend.Mir
