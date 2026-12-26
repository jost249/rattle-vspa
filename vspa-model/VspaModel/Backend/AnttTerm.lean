/-
Terms as `antt nf` prints them: constructor applications, `record { f = e; … }`, lists written
`a ∷ b ∷ []` or `[ a, b ]`, pairs `(a, b)` (as `tuple a b`), numerals and string literals. Used to read the MIR that Rattle's
front end (stage0) gives (docs/BACKEND.md). Implicit arguments `{x = e}` are dropped.
-/

namespace Vspa.Backend.Antt

inductive T where
  | app (head : String) (args : List T)
  | num (n : Nat)
  | str (s : String)
  | record (fields : List (String × T))
  | list (xs : List T)
  deriving Repr, Inhabited

partial def T.toString : T → String
  | .app h [] => h
  | .app h as => "(" ++ " ".intercalate (h :: as.map T.toString) ++ ")"
  | .num n => s!"{n}"
  | .str s => s!"\"{s}\""
  | .record fs => "record {" ++ "; ".intercalate (fs.map fun (k, v) => k ++ " = " ++ v.toString) ++ "}"
  | .list xs => "[" ++ ", ".intercalate (xs.map T.toString) ++ "]"

instance : ToString T := ⟨T.toString⟩

inductive Tok where
  | sym (c : Char)   -- ( ) { } [ ] ; , = and ∷ (as '∷')
  | word (s : String)
  | num (n : Nat)
  | str (s : String)
  deriving Repr, BEq, Inhabited

def isDelim (c : Char) : Bool :=
  c == '(' || c == ')' || c == '{' || c == '}' || c == '[' || c == ']' || c == ';' || c == ','

partial def tokenize (s : String) : Except String (Array Tok) := go s.toList #[]
where
  go : List Char → Array Tok → Except String (Array Tok)
    | [], acc => .ok acc
    | c :: cs, acc =>
      if c.isWhitespace then go cs acc
      else if isDelim c || c == '∷' then go cs (acc.push (.sym c))
      else if c == '"' then
        let rec str : List Char → List Char → Except String (String × List Char)
          | [], _ => .error "unterminated string"
          | '\\' :: d :: r, a =>
            let e := if d == 'n' then '\n' else d
            str r (e :: a)
          | '"' :: r, a => .ok (String.ofList a.reverse, r)
          | d :: r, a => str r (d :: a)
        match str cs [] with
        | .ok (t, r) => go r (acc.push (.str t))
        | .error e => .error e
      else
        let w := (c :: cs).takeWhile fun d => !(d.isWhitespace || isDelim d || d == '∷' || d == '"')
        let r := (c :: cs).drop w.length
        let t := String.ofList w
        if t == "=" then go r (acc.push (.sym '='))
        else if w.all Char.isDigit then go r (acc.push (.num t.toNat!))
        else go r (acc.push (.word t))

/-- A recursive-descent parser over the tokens. -/
structure P where
  toks : Array Tok
  pos : Nat

abbrev PM := StateT P (Except String)

def peek : PM (Option Tok) := do let p ← get; return p.toks[p.pos]?
def advance : PM Unit := modify fun p => { p with pos := p.pos + 1 }
def expect (c : Char) : PM Unit := do
  match ← peek with
  | some (.sym d) => if c == d then advance else throw s!"expected {c}, found {d}"
  | t => throw s!"expected {c}, found {repr t}"

def startsAtom : Option Tok → Bool
  | some (.sym '(') | some (.sym '[') | some (.sym '{') => true
  | some (.word _) | some (.num _) | some (.str _) => true
  | _ => false

mutual
partial def expr : PM T := do
  let a ← app
  match ← peek with
  | some (.sym '∷') =>
    advance
    let rest ← expr
    match rest with
    | .list xs => return .list (a :: xs)
    | other => throw s!"∷ onto a non-list: {other}"
  | _ => return a

partial def app : PM T := do
  let h ← atom
  let mut args : Array T := #[]
  repeat
    if startsAtom (← peek) then
      -- an implicit argument `{x = e}` is dropped
      if (← peek) == some (.sym '{') then
        advance; let _ ← fields; expect '}'
      else args := args.push (← atom)
    else break
  match h, args.toList with
  | h, [] => return h
  | .app n [], as => return .app n as
  | other, _ => throw s!"applying a non-constructor: {other}"

partial def fields : PM (List (String × T)) := do
  let mut out : Array (String × T) := #[]
  repeat
    match ← peek with
    | some (.word k) =>
      advance; expect '='
      out := out.push (k, ← expr)
      if (← peek) == some (.sym ';') then advance
    | _ => break
  return out.toList

partial def atom : PM T := do
  match ← peek with
  | some (.num n) => advance; return .num n
  | some (.str s) => advance; return .str s
  | some (.sym '(') =>
    advance
    let e ← expr
    -- a pair `(a, b)` (as in `Impl.methods`) is `tuple a b`
    if (← peek) == some (.sym ',') then
      let mut xs : Array T := #[e]
      repeat
        if (← peek) == some (.sym ',') then advance; xs := xs.push (← expr) else break
      expect ')'
      return .app "tuple" xs.toList
    expect ')'; return e
  | some (.sym '[') =>
    advance
    if (← peek) == some (.sym ']') then advance; return .list []
    let mut xs : Array T := #[← expr]
    repeat
      if (← peek) == some (.sym ',') then advance; xs := xs.push (← expr) else break
    expect ']'
    return .list xs.toList
  | some (.word "record") =>
    advance; expect '{'
    let fs ← fields
    expect '}'
    return .record fs
  | some (.word w) => advance; return .app w []
  | t => throw s!"unexpected {repr t}"
end

def parse (s : String) : Except String T := do
  let toks ← tokenize s
  let (t, p) ← expr.run { toks, pos := 0 }
  if p.pos < toks.size then throw s!"trailing input at token {p.pos}: {repr toks[p.pos]!}"
  return t

/-- The head without a module prefix (`M.add` and `add` both give `add`). -/
def T.name : T → String
  | .app h _ => (h.splitOn ".").getLast!
  | _ => ""

def T.args : T → List T
  | .app _ as => as
  | _ => []

def T.field (t : T) (k : String) : Option T :=
  match t with
  | .record fs => fs.lookup k
  | _ => none

end Vspa.Backend.Antt
