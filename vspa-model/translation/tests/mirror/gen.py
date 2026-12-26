#!/usr/bin/env python3
"""Generates the mirror test of the AnTT twin (src/Mir.antt) against Lean's Mir.exec
(VspaModel/Backend/Mir.lean): the same random programs, locals and memory, written once as
Lean and once as AnTT. Both sides print, for every case, the result tag and word, the locals
0..L-1 and the half-words 0..M-1, as one flat list of numbers after a marker.

    gen.py SEED COUNT OUTDIR   -> OUTDIR/Mirror.lean, OUTDIR/Mirror.antt (module VspaMirror.Mirror)

Words are drawn from edge values (0, 1, 15, 16, 31, 32, 33, 2^15, 2^16-1, 2^31-1, 2^31,
2^32-2, 2^32-1, ...) so that wraparound of add/subtract/multiply/shiftLeft, shift amounts >= 32,
signed shifts and compares, division by zero and the sign extensions are all hit.
Calls take 0 to 3 operands, or 7 to 9 so that the arguments from the 7th on move the callee's frame
top (`calleeTop`'s k); `g7`, `g9` and `h8` (which calls the others) have 7 or more parameters and
return the address of a local, so that frame top shows in the caller's locals.
Foreign calls go to the kernels (`Mir.sumLo2`, `Mir.copy` with n = 0 or 1, and once each in the
kernel part, `Mir.bitrev`) with small pointers, so that their writes show in the
observed half-words; `copy` and `bitrev` have no result (`result = false`), which leaves
the destination local alone.
The precondition part decides each kernel's `pre` (AnTT `K.sum_lo2_pre`, `K.copy_pre`,
`K.bitrev_pre`) on argument lists drawn around the line alignment, the address range and the
disjointness bounds, against Lean's `decide (sumLo2PreB a)`, `decide (copyPreB a)`
and `decide (bitrevPreB a)`; Lean decides `CpPre` and bitrev's `Pre` through an equivalence it checks
(`decidable_of_iff`), and `Mir.sumLo2.pre`, `Mir.copy.pre`, `Mir.bitrev.pre` are those by `rfl`.
The meaning part compares each kernel's meaning whole, result and every write in order, AnTT
`K.<kernel>_k.sem` against Lean's `Mir.<kernel>.sem`, on memories filled by a hash of the
half-word's address: `copy` with n up to 32,
`sum_lo2` and `bitrev`.
The guarded part runs `Told.exec_told` and Lean's `execG` (VspaModel/Backend/TranslationExecG.lean) on random programs with the
same guard, which says what half-words a run may touch. `execG` decides a kernel's precondition classically and does not run, so
the Lean side runs `execC`, the same with a decision for `sumLo2` and `copy`, and proves of every program that it gives what
`execG` gives (`execC_is`). Where both have a result, it is compared whole; where `exec_told` is `stuck`, `execG` must have none
for twice the fuel either. The callee's own words (`own`) are none here, as in `execG`.
The part with bytes that may be read runs `ExecU.exec_u` and Lean's `execU` (VspaModel/Backend/ExecU.lean) from the same guard and the
same set of such bytes, on programs whose functions have arrays in their frame and often read them before they write them. Here a call
does give the callee its own words (`Own.own_of`, Lean's `Fn.arrAt`). The Lean side runs `execD`, which decides what `execU` asks of a
kernel, and is proved equal to it for every program (`execD_is`). A result is compared whole, with the set after the run at the first
bytes. Where `exec_u` is stuck, the AnTT side also says whether `exec_told` has a result there.
"""
import random, sys

L = 12          # locals observed
M = 24          # half-words observed (byte addresses 0..47)
FUEL = 400
GUARDED_FUEL = 100
MARK = 99999999999  # above every word and half-word
EDGE = [0, 1, 2, 3, 15, 16, 17, 31, 32, 33, 63, 64, 127, 128, 255, 256, 0x7FFF, 0x8000, 0xFFFF,
        0x10000, 0x7FFFFFFF, 0x80000000, 0x80000001, 0xFFFFFFFE, 0xFFFFFFFF, 0xDEADBEEF, 0x12345678]
BINARY = ["add", "subtract", "multiply", "divide", "remainder", "and", "or", "xor", "shiftLeft",
          "shiftRight", "shiftRightSigned", "isEqual", "isBelow", "isLess"]
ANTT_BIN = {"add": "add", "subtract": "subtract", "multiply": "multiply", "divide": "divide",
            "remainder": "remainder", "and": "land", "or": "lor", "xor": "lxor",
            "shiftLeft": "shift_left", "shiftRight": "shift_right",
            "shiftRightSigned": "shift_right_signed", "isEqual": "is_equal", "isBelow": "is_below",
            "isLess": "is_less"}
WIDTHS = ["bits8", "bits16", "bits32"]

class Gen:
    def __init__(self, rng):
        self.r = rng
        self.callees = ["g", "h"]

    def args(self):
        # 0 to 3 operands mostly; 7 to 9 sometimes, so that arguments from the 7th on are passed
        # on the stack and move the callee's frame top (`callee_top`'s k)
        r = self.r
        n = r.choice([7, 8, 9]) if r.random() < 0.3 else r.randrange(0, 4)
        return [self.operand() for _ in range(n)]

    def word(self):
        r = self.r
        k = r.random()
        if k < 0.6:
            return r.choice(EDGE)
        if k < 0.8:
            return r.randrange(0, 48)
        return r.randrange(0, 2 ** 32)

    def operand(self):
        if self.r.random() < 0.6:
            return ("loc", self.r.randrange(L))
        return ("const", self.word())

    def address(self):
        if self.r.random() < 0.8:
            return ("const", self.r.randrange(0, 2 * M - 3))
        return ("loc", self.r.randrange(L))

    def rvalue(self):
        k = self.r.random()
        if k < 0.15:
            return ("use", self.operand())
        if k < 0.25:
            return ("unary", self.r.choice(["zeroExtend", "signExtendFrom"]), self.r.choice(WIDTHS), self.operand())
        if k < 0.85:
            return ("binary", self.r.choice(BINARY), self.operand(), self.operand())
        if k < 0.95:
            return ("load", self.r.choice(WIDTHS), self.address())
        return ("addrOf", self.r.randrange(L))

    def stmts(self, depth, n, in_loop, can_call):
        out = []
        for _ in range(n):
            out.append(self.stmt(depth, in_loop, can_call))
        return out

    def stmt(self, depth, in_loop, can_call):
        r = self.r
        k = r.random()
        if k < 0.45 or depth == 0:
            return ("assign", r.randrange(L), self.rvalue())
        if k < 0.55:
            return ("store", r.choice(WIDTHS), self.address(), self.operand())
        if k < 0.58 and can_call:
            return self.fcall()
        if k < 0.62 and can_call:
            return ("call", r.randrange(L), r.choice(self.callees + ["missing"] if r.random() < 0.1 else self.callees),
                    self.args())
        if k < 0.75:
            return ("cond", self.operand(), self.stmts(depth - 1, r.randrange(0, 3), in_loop, can_call),
                    self.stmts(depth - 1, r.randrange(0, 3), in_loop, can_call))
        if k < 0.83:
            return ("block", self.stmts(depth - 1, r.randrange(0, 4), in_loop, can_call))
        if k < 0.87:
            # a loop that leaves after a few rounds most of the time
            body = self.stmts(depth - 1, r.randrange(0, 3), True, can_call)
            body.append(("cond", ("loc", r.randrange(L)), [("exit", 0)], []))
            return ("loop", body)
        if k < 0.93:
            return ("exit", r.randrange(0, 3))
        if k < 0.97:
            return ("ret", self.operand())
        return ("abort",)

    def ptr(self):
        if self.r.random() < 0.85:
            return ("const", 2 * self.r.randrange(0, 24))
        return ("loc", self.r.randrange(L))

    def fcall(self):
        r = self.r
        if r.random() < 0.5:
            return ("fcall", r.randrange(L), "sumLo2", [self.ptr()])
        return ("fcall", r.randrange(L), "copy", [self.ptr(), self.ptr(), ("const", r.randrange(0, 2))])

    def fn(self, name, params, can_call, depth):
        body = self.stmts(depth, self.r.randrange(2, 7), False, can_call)
        body.append(("ret", self.operand()))
        return (name, params, L, body)

    def stack_fn(self, name, params, callees, depth):
        # A callee with 7 or more parameters: it returns the address of one of its locals (unless
        # it leaves earlier), so its frame top, and with it the k of the call that reached it,
        # shows in the caller's locals.
        self.callees = callees
        body = self.stmts(depth, self.r.randrange(1, 5), False, bool(callees))
        body.append(("assign", L - 1, ("addrOf", self.r.randrange(L))))
        body.append(("ret", ("loc", L - 1)))
        return (name, params, L, body)

class Guarded(Gen):
    """Programs for the guarded part: more memory, and kernels at addresses where their preconditions can hold. No called function takes an
    address of its frame: at such a call `execG` asks for more (`Settled`), which no run can decide."""
    def called(self, make):
        rv = self.rvalue
        def plain():
            while (it := rv())[0] == "addrOf":
                pass
            return it
        self.rvalue = plain
        name, params, n, body = make()
        del self.rvalue
        return (name, params, n, [("assign", s[1], ("use", ("loc", s[1]))) if s[0] == "assign" and s[2][0] == "addrOf" else s for s in body])

    def ptr(self):
        if self.r.random() < 0.9:
            return ("const", self.r.choice([0, 4, 128, 4096, 6144]))
        return ("loc", self.r.randrange(L))

    def fcall(self):
        r = self.r
        if r.random() < 0.5:
            return ("fcall", r.randrange(L), "sumLo2", [self.ptr()])
        return ("fcall", r.randrange(L), "copy", [("const", r.choice([0, 128, 4096])), ("const", r.choice([0, 2048, 8192])),
                                                  ("const", r.choice([0, 1, 1, 2]))])

    def rvalue(self):
        rv = super().rvalue()
        if rv[0] == "binary" and rv[1] in ("divide", "remainder"):
            # one in eight by 0, which is stuck
            return ("binary", rv[1], rv[2], ("const", self.r.choice([0, 1, 1, 3, 3, 16, 16, 0xFFFFFFFF])))
        return rv

class Written(Guarded):
    """Programs for the part with bytes that may be read: functions with an array of three words in their frame, which they write before
    they read it, or in part, or not at all, by themselves or through `put`, and which they read by themselves or through `get`."""
    ARRAY = 3
    def reach(self, base, to):
        # local `to` := the address of a byte of the array at local `base`
        return ("assign", to, ("binary", "add", ("loc", base), ("const", self.r.choice([0, 0, 4, 8, 2, 1, 5]))))

    def array_fn(self, name, params, callees, whole):
        r = self.r
        body = [("assign", 9, ("addrOf", L))]
        if r.random() < whole:
            for k in range(self.ARRAY):
                body += [("assign", 10, ("binary", "add", ("loc", 9), ("const", 4 * k))), ("store", "bits32", ("loc", 10), ("loc", r.randrange(3)))]
        for _ in range(r.randrange(1, 5)):
            k = r.random()
            if k < 0.3: body += [self.reach(9, 10), ("store", r.choice(WIDTHS), ("loc", 10), ("loc", r.randrange(3)))]
            elif k < 0.4: body += [self.reach(9, 10), ("call", 8, "put", [("loc", 10), ("loc", r.randrange(3))])]
            elif k < 0.7: body += [self.reach(9, 10), ("assign", r.randrange(3, 8), ("load", r.choice(WIDTHS), ("loc", 10)))]
            elif k < 0.8: body += [self.reach(9, 10), ("call", r.randrange(3, 8), "get", [("loc", 10)])]
            elif k < 0.9 and callees: body += [("call", r.randrange(3, 8), r.choice(callees), [("loc", r.randrange(8)) for _ in range(r.choice([2, 8]))])]
            else: body += [("cond", ("loc", r.randrange(8)), [self.reach(9, 10), ("store", "bits32", ("loc", 10), ("loc", 0))], [])]
        body.append(("ret", ("loc", r.choice([3, 4, 5, 9]))))
        return (name, params, L + self.ARRAY, body)

    def small_fns(self):
        w = self.r.choice(WIDTHS + ["bits32"])
        return [("put", 2, 4, [("store", w, ("loc", 0), ("loc", 1)), ("ret", ("const", 0))]),
                ("get", 1, 4, [("assign", 2, ("load", self.r.choice(WIDTHS), ("loc", 0))), ("ret", ("loc", 2))])]

READABLE = ["all", "all", "b >= 2048", "b >= 2048", "b < 16384", "b % 8 != 5", "b < 30", "none"]
LEAN_READABLE = {"all": "fun _ => true", "b >= 2048": "fun b => 2048 ≤ b", "none": "fun _ => false", "b < 16384": "fun b => b < 16384", "b % 8 != 5": "fun b => b % 8 != 5", "b < 30": "fun b => b < 30"}
ANTT_READABLE = {"all": "λ _. true", "b >= 2048": "λ b. not (ltb b 2048)", "none": "λ _. false", "b < 16384": "λ b. ltb b 16384", "b % 8 != 5": "λ b. not (eqb (b % 8) 5)", "b < 30": "λ b. ltb b 30"}
# Which bytes of the set after a run are observed: the first ones, and those where the arrays of a function that `main` calls lie.
UBYTES = (48, 40, 100)

GUARDS = ["h < 65536", "h < 4096", "h < 2200", "h < 24", "h % 16 != 9", "h != 3"]
LEAN_GUARD = {g: "fun h => " + g for g in GUARDS}
ANTT_GUARD = {"h < 65536": "λ h. ltb h 65536", "h < 4096": "λ h. ltb h 4096", "h < 2200": "λ h. ltb h 2200", "h < 24": "λ h. ltb h 24",
              "h % 16 != 9": "λ h. not (eqb (h % 16) 9)", "h != 3": "λ h. not (eqb h 3)"}

# ---- Lean
def l_op(o):
    return f"(.loc {o[1]})" if o[0] == "loc" else f"(.const {o[1]}#32)"

def l_rv(rv):
    t = rv[0]
    if t == "use": return f"(.use {l_op(rv[1])})"
    if t == "unary": return f"(.unary (.{rv[1]} .{rv[2]}) {l_op(rv[3])})"
    if t == "binary": return f"(.binary .{rv[1]} {l_op(rv[2])} {l_op(rv[3])})"
    if t == "load": return f"(.load .{rv[1]} {l_op(rv[2])})"
    return f"(.addrOf {rv[1]})"

def l_st(s):
    t = s[0]
    if t == "assign": return f".assign {s[1]} {l_rv(s[2])}"
    if t == "store": return f".store .{s[1]} {l_op(s[2])} {l_op(s[3])}"
    if t == "call": return f".call {s[1]} (.fn \"{s[2]}\") [{', '.join(l_op(a) for a in s[3])}]"
    if t == "fcall": return f".call {s[1]} (.foreign Mir.{s[2]}) [{', '.join(l_op(a) for a in s[3])}]"
    if t == "cond": return f".cond {l_op(s[1])} {l_sts(s[2])} {l_sts(s[3])}"
    if t == "block": return f".block {l_sts(s[1])}"
    if t == "loop": return f".loop {l_sts(s[1])}"
    if t == "exit": return f".exit {s[1]}"
    if t == "ret": return f".ret {l_op(s[1])}"
    return ".abort"

def l_sts(ss):
    return "[" + ", ".join("(" + l_st(s) + ")" for s in ss) + "]"

def l_fn(f):
    return f"{{ name := \"{f[0]}\", params := {f[1]}, locals := {f[2]}, body := {l_sts(f[3])} }}"

# The proof that a statement list calls only `sumLo2` and `copy` (`CallsL`), written out: Lean's `simp` takes seconds for each.
def l_call(s, ok="okC_{} _"):
    t = s[0]
    if t == "fcall": return f"({ok.format({'sumLo2': 'sum', 'copy': 'copy'}[s[2]])})"
    if t == "cond": return f"(And.intro {l_calls(s[2], ok)} {l_calls(s[3], ok)})"
    if t in ("block", "loop"): return l_calls(s[1], ok)
    return "trivial"

def l_calls(ss, ok="okC_{} _"):
    out = "trivial"
    for s in reversed(ss):
        out = f"(And.intro {l_call(s, ok)} {out})"
    return out

OK_U = "okU_{}"

def l_all(ps):
    out = "(List.forall_mem_nil _)"
    for p in reversed(ps):
        out = f"(List.forall_mem_cons.2 (And.intro {p} {out}))"
    return out

# ---- AnTT
def a_op(o):
    return f"(V.loc {o[1]})" if o[0] == "loc" else f"(V.const {o[1]})"

A_KERNEL = {"sumLo2": "K.sum_lo2_k", "copy": "K.copy_k", "bitrev": "K.bitrev_k"}

A_UN = {"zeroExtend": "zero_extend", "signExtendFrom": "sign_extend_from"}

def a_rv(rv):
    t = rv[0]
    if t == "use": return f"(V.copy {a_op(rv[1])})"
    if t == "unary": return f"(V.unary (V.{A_UN[rv[1]]} V.{rv[2]}) {a_op(rv[3])})"
    if t == "binary": return f"(V.binary V.{ANTT_BIN[rv[1]]} {a_op(rv[2])} {a_op(rv[3])})"
    if t == "load": return f"(V.load V.{rv[1]} {a_op(rv[2])})"
    return f"(V.addr_of {rv[1]})"

def a_list(xs):
    return "(" + "".join(x + " ∷ " for x in xs) + "[])"

def a_st(s):
    t = s[0]
    if t == "assign": return f"V.assign {s[1]} {a_rv(s[2])}"
    if t == "store": return f"V.store V.{s[1]} {a_op(s[2])} {a_op(s[3])}"
    if t == "call": return f"V.call {s[1]} (V.fn \"{s[2]}\") {a_list([a_op(a) for a in s[3]])}"
    if t == "fcall": return f"V.call {s[1]} (V.foreign {A_KERNEL[s[2]]}) {a_list([a_op(a) for a in s[3]])}"
    if t == "cond": return f"V.cond {a_op(s[1])} {a_sts(s[2])} {a_sts(s[3])}"
    if t == "block": return f"V.block {a_sts(s[1])}"
    if t == "loop": return f"V.loop {a_sts(s[1])}"
    if t == "exit": return f"V.exit {s[1]}"
    if t == "ret": return f"V.ret {a_op(s[1])}"
    return "V.abort"

def a_sts(ss):
    out = "V.snil"
    for s in reversed(ss):
        out = f"(V.scons ({a_st(s)}) {out})"
    return out

def a_fn(f):
    return f"record {{ name = \"{f[0]}\"; params = {f[1]}; locals = {f[2]}; body = {a_sts(f[3])} }}"

# The edge part: every binary operator on every pair of edge words, every unary operator on
# every edge word, and a store then a load of every width at addresses 0..5, each as a two- or
# three-statement program run by exec; the result word (and the half-words 0..3 after a store).
LEAN_EDGE = """def edges : List Nat := [EDGES]
def obsR : Option (Res × (Nat → Word) × (Nat → Half)) → List Nat
  | none => [9, 0]
  | some (r, _, m) => (match r with | .done => [0, 0] | .exit d => [1, d] | .ret v => [2, v.toNat] | .abort => [3, 0])
      ++ (List.range 4).map (fun i => (m i).toNat)
def env (a b : Nat) : Nat → Word := fun i => if i = 1 then BitVec.ofNat 32 a else if i = 2 then BitVec.ofNat 32 b else 0#32
-- `atWord` and `atHalf` are operators of the backend alone: the front end never makes them, and Mir.antt has none.
def binCases : List Nat := (Binary.all.filter fun op => op != .atWord && op != .atHalf).flatMap fun op => edges.flatMap fun a => edges.flatMap fun b =>
  obsR (exec [] 10 0 [.assign 0 (.binary op (.loc 1) (.loc 2)), .ret (.loc 0)] (env a b) (fun _ => 0#16))
def unCases : List Nat := Unary.all.flatMap fun op => edges.flatMap fun a =>
  obsR (exec [] 10 0 [.assign 0 (.unary op (.loc 1)), .ret (.loc 0)] (env a 0) (fun _ => 0#16))
def memCases : List Nat := [Width.bits8, .bits16, .bits32].flatMap fun w => [Width.bits8, .bits16, .bits32].flatMap fun w' =>
  (List.range 6).flatMap fun p => edges.flatMap fun a =>
  obsR (exec [] 10 0 [.store w (.const (BitVec.ofNat 32 p)) (.loc 1), .assign 0 (.load w' (.const (BitVec.ofNat 32 p))), .ret (.loc 0)]
    (env a 0) (fun i => BitVec.ofNat 16 ((i * 40503 + 17) % 65536)))
def edgeCases : List Nat := binCases ++ unCases ++ memCases

"""

ANTT_EDGE = """abbrev edges : List ℕ
edges = EDGES

abbrev concat_map : {A : Type 0} → (A → List ℕ) → List A → List ℕ
concat_map f [] = []
concat_map f (x ∷ xs) = f x ++ concat_map f xs

abbrev obs_r : Option V.Out → List ℕ
obs_r none = 9 ∷ 0 ∷ []
obs_r (some (r, _, m)) = tag r ++ map m (range 4)
  where
    tag : V.Res → List ℕ
    tag V.done = 0 ∷ 0 ∷ []
    tag (V.exits d) = 1 ∷ d ∷ []
    tag (V.returns v) = 2 ∷ v ∷ []
    tag V.aborts = 3 ∷ 0 ∷ []

abbrev env : ℕ → ℕ → V.Locals
env a b i = pick (eqb i 1) a (pick (eqb i 2) b 0)

abbrev binaries : List V.Binary
binaries = V.add ∷ V.subtract ∷ V.multiply ∷ V.divide ∷ V.remainder ∷ V.land ∷ V.lor ∷ V.lxor
    ∷ V.shift_left ∷ V.shift_right ∷ V.shift_right_signed ∷ V.is_equal ∷ V.is_below ∷ V.is_less ∷ []

abbrev unaries : List V.Unary
unaries = V.zero_extend V.bits8 ∷ V.zero_extend V.bits16 ∷ V.zero_extend V.bits32
    ∷ V.sign_extend_from V.bits8 ∷ V.sign_extend_from V.bits16 ∷ V.sign_extend_from V.bits32 ∷ []

abbrev widths : List V.Width
widths = V.bits8 ∷ V.bits16 ∷ V.bits32 ∷ []

abbrev bin_cases : List ℕ
bin_cases = concat_map (λ op. concat_map (λ a. concat_map (λ b.
    obs_r (V.exec [] 10 0 (V.scons (V.assign 0 (V.binary op (V.loc 1) (V.loc 2))) (V.scons (V.ret (V.loc 0)) V.snil))
      (env a b) (λ _. 0))) edges) edges) binaries

abbrev un_cases : List ℕ
un_cases = concat_map (λ op. concat_map (λ a.
    obs_r (V.exec [] 10 0 (V.scons (V.assign 0 (V.unary op (V.loc 1))) (V.scons (V.ret (V.loc 0)) V.snil))
      (env a 0) (λ _. 0))) edges) unaries

abbrev mem_cases : List ℕ
mem_cases = concat_map (λ w. concat_map (λ w'. concat_map (λ p. concat_map (λ a.
    obs_r (V.exec [] 10 0 (V.scons (V.store w (V.const p) (V.loc 1))
        (V.scons (V.assign 0 (V.load w' (V.const p))) (V.scons (V.ret (V.loc 0)) V.snil)))
      (env a 0) (λ i. (i * 40503 + 17) % 65536))) edges) (range 6)) widths) widths

abbrev edge_cases : List ℕ
edge_cases = bin_cases ++ un_cases ++ mem_cases

"""

LEAN_GUARDED = """/-! `execG`, with a decision `ok` for the calls of C routines, so that it runs. -/
def execC (ok : Foreign → List Word → Bool) (G : Nat → Bool) (prog : Program) : Nat → Nat → List Stmt → (Nat → Word) → (Nat → Half) →
    Option (Res × (Nat → Word) × (Nat → Half))
  | 0, _, _, _, _ => none
  | _ + 1, _, [], e, m => some (.done, e, m)
  | f + 1, top, s :: rest, e, m =>
    match s with
    | .assign l rv => match rv.evalG G e m top with
      | some v => execC ok G prog f top rest (setL e l v) m
      | none => none
    | .store w p v =>
      if storeOk G w (p.val e) then execC ok G prog f top rest e (storeEffect m w (p.val e) (v.val e)) else none
    | .call l (.fn name) args => match prog.find? (·.name == name) with
      | none => none
      | some fn =>
        let e0 : Nat → Word := fun i => if h : i < args.length then args[i].val e else 0#32
        match execC ok G prog f (calleeTop top fn.locals (args.length - 6)) fn.body e0 m with
        | some (.ret v, _, m') => execC ok G prog f top rest (setL e l v) m'
        | some (.abort, _, m') => some (.abort, e, m')
        | _ => none
    | .call l (.foreign g) args =>
      if ok g (args.map (·.val e)) && (g.sem (args.map (·.val e)) m).2.all (fun w => G w.1) then
        execC ok G prog f top rest (g.put e l (g.sem (args.map (·.val e)) m).1) (applyWrites m (g.sem (args.map (·.val e)) m).2)
      else none
    | .cond o a b => match execC ok G prog f top (if o.val e ≠ 0#32 then a else b) e m with
      | some (.done, e', m') => execC ok G prog f top rest e' m'
      | r => r
    | .block b => match execC ok G prog f top b e m with
      | some (.done, e', m') | some (.exit 0, e', m') => execC ok G prog f top rest e' m'
      | some (.exit (d + 1), e', m') => some (.exit d, e', m')
      | r => r
    | .loop b => match execC ok G prog f top b e m with
      | some (.done, e', m') | some (.exit 0, e', m') => execC ok G prog f top (.loop b :: rest) e' m'
      | some (.exit (d + 1), e', m') => some (.exit d, e', m')
      | r => r
    | .exit d => some (.exit d, e, m)
    | .ret o => some (.ret (o.val e), e, m)
    | .abort => some (.abort, e, m)

mutual
/-- Every C routine that is called has the property `K`. -/
def CallsS (K : Foreign → Prop) : Stmt → Prop
  | .call _ (.foreign g) _ => K g
  | .cond _ a b => CallsL K a ∧ CallsL K b
  | .block b => CallsL K b
  | .loop b => CallsL K b
  | _ => True
def CallsL (K : Foreign → Prop) : List Stmt → Prop
  | [] => True
  | s :: r => CallsS K s ∧ CallsL K r
end

/-- `ok` decides what `execG` asks at a call of `g`. -/
def Decides (ok : Foreign → List Word → Bool) (G : Nat → Bool) (g : Foreign) : Prop :=
  ∀ a m, ok g a = true ↔ (g.pre a m ∧ ∀ h, g.reads a h → G h = true)

theorem execC_is (ok : Foreign → List Word → Bool) (G : Nat → Bool) (P : Program) (hP : ∀ fn ∈ P, CallsL (Decides ok G) fn.body ∧ Stmt.takesAddrL fn.body = false) :
    ∀ f top ss e m, CallsL (Decides ok G) ss → execC ok G P f top ss e m = execG G P f top ss e m := by
  intro f
  induction f with
  | zero => intros; rfl
  | succ f ih =>
  intro top ss e m hk
  cases ss with
  | nil => rfl
  | cons s rest =>
  have hr : CallsL (Decides ok G) rest := by simp only [CallsL] at hk; exact hk.2
  have hs : CallsS (Decides ok G) s := by simp only [CallsL] at hk; exact hk.1
  have ihr := fun e m => ih top rest e m hr
  cases s with
  | assign l rv => simp only [execC, execG, ihr]; rfl
  | store w p v => simp only [execC, execG, ihr]
  | call l c args =>
    cases c with
    | fn name =>
      simp only [execC, execG, ihr]
      cases hf : P.find? (·.name == name) with
      | none => rfl
      | some fn =>
        obtain ⟨hc, ha⟩ := hP fn (List.mem_of_find?_eq_some hf)
        simp only [ih _ fn.body _ _ hc, execG_plain ha]; rfl
    | foreign g =>
      have hg : Decides ok G g := by simpa only [CallsS] using hs
      rw [execG_foreign]
      simp only [execC, ihr]
      by_cases it : (g.sem (args.map (·.val e)) m).2.all (fun w => G w.1) = true ∧ g.pre (args.map (·.val e)) m ∧
          ∀ h, g.reads (args.map (·.val e)) h → G h = true
      · rw [if_pos it, if_pos (by rw [Bool.and_eq_true]; exact ⟨(hg _ m).2 it.2, it.1⟩)]
      · rw [if_neg it, if_neg (by rw [Bool.and_eq_true]; exact fun h => it ⟨h.2, (hg _ m).1 h.1⟩)]
  | cond o a b =>
    have hab : CallsL (Decides ok G) (if o.val e ≠ 0#32 then a else b) := by
      simp only [CallsS] at hs; split
      · exact hs.1
      · exact hs.2
    simp only [execC, execG, ihr, ih top _ e m hab]; rfl
  | block b =>
    have hb : CallsL (Decides ok G) b := by simpa only [CallsS] using hs
    simp only [execC, execG, ihr, ih top b e m hb]; rfl
  | loop b =>
    have hb : CallsL (Decides ok G) b := by simpa only [CallsS] using hs
    have hl : CallsL (Decides ok G) (.loop b :: rest) := by simp only [CallsL, CallsS]; exact ⟨hb, hr⟩
    simp only [execC, execG, ihr, ih top b e m hb, fun e m => ih top (.loop b :: rest) e m hl]; rfl
  | exit d => rfl
  | ret o => rfl
  | abort => rfl

def inG (G : Nat → Bool) (lo n : Nat) : Bool := (List.range n).all fun j => G (lo + j)
theorem inG_iff (G : Nat → Bool) (lo n : Nat) : inG G lo n = true ↔ ∀ h, lo ≤ h ∧ h < lo + n → G h = true := by
  simp only [inG, List.all_eq_true, List.mem_range]
  constructor
  · intro all h hh; have := all (h - lo) (by omega); rwa [show lo + (h - lo) = h by omega] at this
  · intro all j hj; exact all _ (by omega)

def okC (G : Nat → Bool) (g : Foreign) (a : List Word) : Bool :=
  if g.sym == Mir.sumLo2.sym then decide (sumLo2PreB a) && inG G ((a.headD 0#32).toNat / 2) 64
  else decide (copyPreB a) && inG G ((a.getD 1 0#32).toNat / 2) (64 * (a.getD 2 0#32).toNat)

theorem okC_sum (G : Nat → Bool) : Decides (okC G) G Mir.sumLo2 := by
  intro a _
  simp only [okC, beq_self_eq_true, if_true, Bool.and_eq_true, decide_eq_true_eq, inG_iff]
  exact Iff.rfl
theorem okC_copy (G : Nat → Bool) : Decides (okC G) G Mir.copy := by
  intro a _
  simp only [okC, show (Mir.copy.sym == Mir.sumLo2.sym) = false by decide, Bool.false_eq_true, if_false, Bool.and_eq_true,
    decide_eq_true_eq, inG_iff]
  exact Iff.rfl

/-- Whether `execG` has a result with twice the fuel, for the runs that have none. -/
def later : Option (Res × (Nat → Word) × (Nat → Half)) → List Nat
  | none => [0]
  | some _ => [1]

"""

ANTT_GUARDED = """-- What the kernels read: the table that `not_stuck` of a program with kernels uses.
abbrev kernels : T.Kernels
kernels = H.vspa_kernels

abbrev told_obs : T.Told → List ℕ
told_obs (inl T.out_of_fuel) = 8 ∷ []
told_obs (inl T.stuck) = 9 ∷ []
told_obs (inr o) = obs (some o)

"""

LEAN_WRITTEN = """/-! `execU`, with a decision `ok` for the calls of C routines, so that it runs. -/
def execD (ok : (Nat → Bool) → (Nat → Bool) → Foreign → List Word → Bool) : (Nat → Bool) → (Nat → Bool) → Program → Nat → Nat → List Stmt →
    (Nat → Word) → (Nat → Half) → Option (Res × (Nat → Word) × (Nat → Half) × (Nat → Bool))
  | _, _, _, 0, _, _, _, _ => none
  | _, R, _, _ + 1, _, [], e, m => some (.done, e, m, R)
  | G, R, prog, f + 1, top, s :: rest, e, m =>
    match s with
    | .assign l rv => match (if rv.readOk R e then rv.evalG G e m top else none) with
      | some v => execD ok G R prog f top rest (setL e l v) m
      | none => none
    | .store w p v =>
      if storeOk G w (p.val e) then
        execD ok G (withStore R w (p.val e).toNat) prog f top rest e (storeEffect m w (p.val e) (v.val e))
      else none
    | .call l (.fn name) args => match prog.find? (·.name == name) with
      | none => none
      | some fn =>
        let e0 : Nat → Word := fun i => if h : i < args.length then args[i].val e else 0#32
        let A := fn.arrAt (calleeTop top fn.locals (args.length - 6))
        match execD ok (plus G A) (without G R A) prog f (calleeTop top fn.locals (args.length - 6)) fn.body e0 m with
        | some (.ret v, _, m', R') => execD ok G (inGuard G R') prog f top rest (setL e l v) m'
        | some (.abort, _, m', R') => some (.abort, e, m', inGuard G R')
        | _ => none
    | .call l (.foreign g) args =>
      if ok G R g (args.map (·.val e)) && (g.sem (args.map (·.val e)) m).2.all (fun w => G w.1) then
        execD ok G (withWrites R (g.sem (args.map (·.val e)) m).2) prog f top rest (g.put e l (g.sem (args.map (·.val e)) m).1)
          (applyWrites m (g.sem (args.map (·.val e)) m).2)
      else none
    | .cond o a b => match execD ok G R prog f top (if o.val e ≠ 0#32 then a else b) e m with
      | some (.done, e', m', R') => execD ok G R' prog f top rest e' m'
      | r => r
    | .block b => match execD ok G R prog f top b e m with
      | some (.done, e', m', R') | some (.exit 0, e', m', R') => execD ok G R' prog f top rest e' m'
      | some (.exit (d + 1), e', m', R') => some (.exit d, e', m', R')
      | r => r
    | .loop b => match execD ok G R prog f top b e m with
      | some (.done, e', m', R') | some (.exit 0, e', m', R') => execD ok G R' prog f top (.loop b :: rest) e' m'
      | some (.exit (d + 1), e', m', R') => some (.exit d, e', m', R')
      | r => r
    | .exit d => some (.exit d, e, m, R)
    | .ret o => some (.ret (o.val e), e, m, R)
    | .abort => some (.abort, e, m, R)

/-- `ok` decides what `execU` asks at a call of `g`. -/
def DecidesU (ok : (Nat → Bool) → (Nat → Bool) → Foreign → List Word → Bool) (g : Foreign) : Prop :=
  ∀ G R a m, ok G R g a = true ↔ (g.pre a m ∧ (∀ h, g.reads a h → G h = true ∧ R (2 * h) = true ∧ R (2 * h + 1) = true) ∧ g.SemReads)

theorem execD_is (ok : (Nat → Bool) → (Nat → Bool) → Foreign → List Word → Bool) (P : Program) (hP : ∀ fn ∈ P, CallsL (DecidesU ok) fn.body) :
    ∀ f G R top ss e m, CallsL (DecidesU ok) ss → execD ok G R P f top ss e m = execU G R P f top ss e m := by
  intro f
  induction f with
  | zero => intros; rfl
  | succ f ih =>
  intro G R top ss e m hk
  cases ss with
  | nil => rfl
  | cons s rest =>
  have hr : CallsL (DecidesU ok) rest := by simp only [CallsL] at hk; exact hk.2
  have hs : CallsS (DecidesU ok) s := by simp only [CallsL] at hk; exact hk.1
  have ihr := fun R e m => ih G R top rest e m hr
  cases s with
  | assign l rv => simp only [execD, execU, ihr]; rfl
  | store w p v => simp only [execD, execU, ihr]
  | call l c args =>
    cases c with
    | fn name =>
      simp only [execD, execU, ihr]
      cases hf : P.find? (·.name == name) with
      | none => rfl
      | some fn => simp only [fun G R t e m => ih G R t fn.body e m (hP fn (List.mem_of_find?_eq_some hf))]; rfl
    | foreign g =>
      have hg : DecidesU ok g := by simpa only [CallsS] using hs
      simp only [execD, execU, ihr]
      by_cases it : (g.sem (args.map (·.val e)) m).2.all (fun w => G w.1) = true ∧ g.pre (args.map (·.val e)) m ∧
          (∀ h, g.reads (args.map (·.val e)) h → G h = true ∧ R (2 * h) = true ∧ R (2 * h + 1) = true) ∧ g.SemReads
      · rw [if_pos it, if_pos (by rw [Bool.and_eq_true]; exact ⟨(hg G R _ m).2 it.2, it.1⟩)]
      · rw [if_neg it, if_neg (by rw [Bool.and_eq_true]; exact fun h => it ⟨h.2, (hg G R _ m).1 h.1⟩)]
  | cond o a b =>
    have hab : CallsL (DecidesU ok) (if o.val e ≠ 0#32 then a else b) := by
      simp only [CallsS] at hs; split
      · exact hs.1
      · exact hs.2
    simp only [execD, execU, ihr, ih G R top _ e m hab]; rfl
  | block b =>
    have hb : CallsL (DecidesU ok) b := by simpa only [CallsS] using hs
    simp only [execD, execU, ihr, ih G R top b e m hb]; rfl
  | loop b =>
    have hb : CallsL (DecidesU ok) b := by simpa only [CallsS] using hs
    have hl : CallsL (DecidesU ok) (.loop b :: rest) := by simp only [CallsL, CallsS]; exact ⟨hb, hr⟩
    simp only [execD, execU, ihr, ih G R top b e m hb, fun R e m => ih G R top (.loop b :: rest) e m hl]; rfl
  | exit d => rfl
  | ret o => rfl
  | abort => rfl

def okU (G R : Nat → Bool) (g : Foreign) (a : List Word) : Bool := okC (fun h => G h && (R (2 * h) && R (2 * h + 1))) g a

theorem okU_of {g : Foreign} (hg : ∀ G, Decides (okC G) G g) (hs : g.SemReads) : DecidesU okU g := by
  intro G R a m
  unfold okU
  rw [hg _ a m]
  simp only [Bool.and_eq_true]
  exact ⟨fun h => ⟨h.1, h.2, hs⟩, fun h => ⟨h.1, h.2.1⟩⟩
theorem okU_sum : DecidesU okU Mir.sumLo2 := okU_of okC_sum sumLo2_semReads
theorem okU_copy : DecidesU okU Mir.copy := okU_of okC_copy copy_semReads

/-- As `obs`, and which of the first bytes may be read. -/
def obsU (top : Nat) : Option (Res × (Nat → Word) × (Nat → Half) × (Nat → Bool)) → List Nat
  | none => [9]
  | some (r, e, m, R) => obs (some (r, e, m)) ++ (List.range UBYTES0 ++ (List.range UBYTES2).map (fun b => top + UBYTES1 + b)).map (fun b => if R b then 1 else 0)
def laterU : Option (Res × (Nat → Word) × (Nat → Half) × (Nat → Bool)) → List Nat
  | none => [0]
  | some _ => [1]

"""

ANTT_WRITTEN = """-- A stuck run: with 1 where `exec_told` has a result, so that only a byte that nobody wrote stands in the way.
abbrev u_obs : (top : ℕ) → U.ToldU → T.Told → List ℕ
u_obs _ (inl T.out_of_fuel) _ = 8 ∷ []
u_obs _ (inl T.stuck) (inr _) = 9 ∷ 1 ∷ []
u_obs _ (inl T.stuck) (inl _) = 9 ∷ 0 ∷ []
u_obs top (inr (r, e, m, R)) _ = obs (some (r, e, m)) ++ map (λ b. pick (R b) 1 0) (range UBYTES0 ++ map (λ b. top + UBYTES1 + b) (range UBYTES2))

"""

def pre_args(rng, count):
    """Argument lists for the kernels' preconditions: (kernel, words)."""
    def addr(scale):
        k = rng.random()
        if k < 0.55: return 128 * rng.randrange(0, 64) * scale
        if k < 0.7: return 128 * rng.randrange(0, 64) * scale + rng.choice([2, 4, 64, 126])
        if k < 0.85: return rng.choice([0xFFFFFFFF - 127, 0xFFFFFFFF - 128 * 40, 0xFFFFFF80, 0xFFFF0000, 2 ** 31])
        return rng.randrange(0, 2 ** 32)
    out = []
    for _ in range(count):
        out.append(("sum", [addr(1)]))
        n = rng.choice([0, 1, 2, 5, 31, 32, 33, 65536, 65537, rng.randrange(0, 70000)])
        y = addr(rng.choice([1, 8, 64]))
        x = rng.choice([y + 128 * rng.randrange(0, 50), y - 128 * rng.randrange(0, 50), addr(8)]) % 2 ** 32
        out.append(("copy", [y, x, n]))
        k = rng.random()
        dst = 4096 * rng.randrange(0, 2 ** 20) if k < 0.6 else 2 ** 32 - 4096 * rng.randrange(1, 4) if k < 0.8 else addr(rng.choice([8, 16, 32]))
        src = rng.choice([dst + 4096 * rng.randrange(-2, 3) + 128 * rng.randrange(-2, 3), dst + 4096, dst - 4096, addr(64)]) % 2 ** 32
        out.append(("bitrev", [dst, src]))
    return out

LEAN_PRE = """instance cpPreDec (X Y : Word) (n : Nat) : Decidable (Vspa.Proofs.CpPre X Y n) :=
  decidable_of_iff (0 < n ∧ X.toNat % 64 = 0 ∧ Y.toNat % 64 = 0 ∧ X.toNat + 64 * (n + 6) < 2 ^ 32 ∧
      Y.toNat + 64 * (n + 1) < 2 ^ 32 ∧
      (X.toNat / 2 + 32 * (n + 5) ≤ Y.toNat / 2 ∨ Y.toNat / 2 + 32 * n ≤ X.toNat / 2) ∧ n ≤ 65536)
    ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩,
     fun h => ⟨h.n_pos, h.x_align, h.y_align, h.x_range, h.y_range, h.disjoint, h.n_le⟩⟩
instance brPreDec (A X : Word) : Decidable (Vspa.Proofs.Pre A X) :=
  decidable_of_iff (A.toNat % 2048 = 0 ∧ A.toNat + 2048 + 64 < 2 ^ 32 ∧ X.toNat % 64 = 0 ∧ X.toNat + 64 * 33 < 2 ^ 32 ∧
      (X.toNat / 2 + 1024 ≤ A.toNat / 2 ∨ A.toNat / 2 + 1024 ≤ X.toNat / 2))
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun h => ⟨h.a_align, h.a_range, h.x_align, h.x_range, h.disjoint⟩⟩
instance (a : List Word) : Decidable (bitrevPreB a) := by unfold bitrevPreB; infer_instance
instance (a : List Word) : Decidable (sumLo2PreB a) := by unfold sumLo2PreB; infer_instance
instance (a : List Word) : Decidable (copyPreB a) := by unfold copyPreB; infer_instance
example : Mir.sumLo2.pre = fun a _ => sumLo2PreB a := rfl
example : Mir.copy.pre = fun a _ => copyPreB a := rfl
example : Mir.bitrev.pre = fun a _ => bitrevPreB a := rfl
def b2n (b : Bool) : Nat := if b then 1 else 0
def preCases : List Nat := [PRE]

"""
LEAN_PRE_KIND = {"sum": "sumLo2PreB", "copy": "copyPreB", "bitrev": "bitrevPreB"}
ANTT_PRE_KIND = {"sum": "K.sum_lo2_pre", "copy": "K.copy_pre", "bitrev": "K.bitrev_pre"}

def lean_pre(cases):
    return ", ".join(f"b2n (decide ({LEAN_PRE_KIND[k]} [{', '.join(f'BitVec.ofNat 32 {v}' for v in ws)}]))"
                     for k, ws in cases)

def antt_pre(cases):
    return "".join(f"b2n ({ANTT_PRE_KIND[k]} ({' ∷ '.join(str(v) for v in ws)} ∷ [])) ∷ " for k, ws in cases) + "[]"

def sem_args(rng):
    """(kernel, words, mul, add): a kernel's arguments and the memory i ↦ (i * mul + add) % 65536."""
    out = []
    for k in range(6):
        out.append(("copy", [4736 + 128 * rng.randrange(0, 4), 128 * rng.randrange(0, 4), rng.choice([1, 2, 31, 32, rng.randrange(1, 33)])],
                    rng.choice([2654435761, 40503, 7, 1]), rng.randrange(65536)))
    for k in range(6):
        out.append(("sumLo2", [rng.choice([0, 128, 4 * rng.randrange(0, 1000)])],
                    rng.choice([2654435761, 40503, 7, 1]), rng.randrange(65536)))
    for k in range(2):
        out.append(("bitrev", [8192, 0], rng.choice([2654435761, 40503]), rng.randrange(65536)))
    return out

LEAN_READS = """/-- `count` half-words from `h` on. -/
def readFrom (h count : Nat) : List Nat := (List.range count).map (h + ·)
theorem mem_readFrom {x h count : Nat} : x ∈ readFrom h count ↔ h ≤ x ∧ x < h + count := by
  simp only [readFrom, List.mem_map, List.mem_range]
  exact ⟨fun ⟨j, hj, e⟩ => by omega, fun h' => ⟨x - h, by omega, by omega⟩⟩
def sumList (a : List Word) : List Nat := readFrom ((a.headD 0#32).toNat / 2) 64
def copyList (a : List Word) : List Nat := readFrom ((a.getD 1 0#32).toNat / 2) (64 * (a.getD 2 0#32).toNat)
def bitrevList (a : List Word) : List Nat := readFrom ((a.getD 1 0#32).toNat / 2) 2048
-- These lists are what `execG` asks for.
example (a : List Word) (h : Nat) : Mir.sumLo2.reads a h ↔ h ∈ sumList a := mem_readFrom.symm
example (a : List Word) (h : Nat) : Mir.copy.reads a h ↔ h ∈ copyList a := mem_readFrom.symm
example (a : List Word) (h : Nat) : Mir.bitrev.reads a h ↔ h ∈ bitrevList a := mem_readFrom.symm
def readCases : List Nat := [READS].flatten

"""
LEAN_READS_KIND = {"sum": "sumList", "copy": "copyList", "bitrev": "bitrevList"}
ANTT_READS_KIND = {"sum": "sum_lo2_k", "copy": "copy_k", "bitrev": "bitrev_k"}

def read_args(rng):
    """Argument lists for the half-words that the kernels read, aligned or not."""
    def addr(): return rng.choice([128 * rng.randrange(0, 1000), 4 * rng.randrange(0, 10 ** 6), rng.randrange(0, 2 ** 32)])
    out = []
    for _ in range(4):
        out += [("sum", [addr()]), ("copy", [addr(), addr(), rng.choice([0, 1, 2, 32])]),
                ("bitrev", [addr(), addr()])]
    return out

def lean_reads(cases):
    return ", ".join(f"{LEAN_READS_KIND[k]} [{', '.join(f'BitVec.ofNat 32 {v}' for v in ws)}]" for k, ws in cases)

def antt_reads(cases):
    return " ++ ".join(f"reads_of K.{ANTT_READS_KIND[k]} ({' ∷ '.join(str(v) for v in ws)} ∷ [])" for k, ws in cases)

def own_cases(rng):
    """(function, top): whose half words does the guard give a function for its stack arrays? Bodies that name locals below L only, in a frame
    with more: the locals beyond may be array words. Some take no address; the tops include 0 and the end of the address space."""
    out = []
    for i in range(40):
        g = Gen(rng)
        params, more = rng.randrange(0, L), rng.randrange(0, 12)
        body = g.stmts(2, rng.randrange(1, 4), False, False)
        if rng.random() < 0.8:
            body.append(("assign", rng.randrange(L), ("addrOf", rng.randrange(L + more))))
        out.append((("g", params, L + more, body), rng.choice([0, 4, 8, 20, 1000, 1002, 1073741824, 4294967288, 4294967292, 4294967296, 4294967340])))
    return out

def own_halves(top):
    return max(0, top // 2 - 2 * (L + 14)), 2 * (L + 14) + 8

LEAN_OWN = """def bits (f : Nat → Bool) (lo n : Nat) : List Nat := (List.range n).map fun j => if f (lo + j) then 1 else 0
def ownCases : List Nat := [OWN].flatten

"""

def lean_own(cases):
    return ", ".join(f"bits (Fn.arrAt {l_fn(g)} {top}) {own_halves(top)[0]} {own_halves(top)[1]}" for g, top in cases)

def antt_own(cases):
    return " ++ ".join(f"bits (own_half {a_fn(g)} {top}) {own_halves(top)[0]} {own_halves(top)[1]}" for g, top in cases)

LEAN_SEM = """def semObs (g : Foreign) (args : List Word) (m : Nat → Half) : List Nat :=
  let r := g.sem args m
  [r.1.toNat, r.2.length] ++ r.2.flatMap (fun (a, v) => [a, v.toNat])
def semCases : List Nat := [SEM].flatten

"""

def lean_sem(cases):
    return ", ".join(f"semObs Mir.{k} [{', '.join(f'BitVec.ofNat 32 {v}' for v in ws)}] "
                     f"(fun i => BitVec.ofNat 16 ((i * {mul} + {add}) % 65536))" for k, ws, mul, add in cases)

def antt_sem(cases):
    return " ++ ".join(f"sem_obs {A_KERNEL[k]} ({' ∷ '.join(str(v) for v in ws)} ∷ []) (λ i. (i * {mul} + {add}) % 65536)"
                       for k, ws, mul, add in cases)

def with_bytes(text):
    for i, v in enumerate(UBYTES):
        text = text.replace(f"UBYTES{i}", str(v))
    return text

def main():
    seed, count, outdir = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    rng = random.Random(seed)
    cases = []
    for i in range(count):
        g = Gen(rng)
        prog = [g.fn("g", 2, False, 2), g.fn("h", 3, False, 1),
                g.stack_fn("g7", 7, [], 1), g.stack_fn("g9", 9, [], 1),
                g.stack_fn("h8", 8, ["g", "h", "g7", "g9"], 2)]
        g.callees = ["g", "h", "g7", "g9", "h8"]
        main_fn = g.fn("main", 0, True, 3)
        top = rng.choice([1073741824, 1000, 8, 0])
        mul = rng.choice([2654435761, 40503, 1, 0])
        add = g.word()
        cases.append((prog, main_fn, top, mul, add))
    # the kernel part: `bitrev` once (its writes cover the observed half-words);
    # local 3 holds 7 before and must keep it (`result = false`)
    for body in (
        [("assign", 3, ("use", ("const", 7))), ("fcall", 3, "bitrev", [("const", 0), ("const", 4096)]),
         ("ret", ("loc", 3))],):
        cases.append(([], ("main", 0, L, body), 1073741824, 1, 0))
    pres = pre_args(rng, 150)
    sems = sem_args(rng)
    reads = read_args(random.Random(seed + 1))
    owns = own_cases(random.Random(seed + 2))
    guarded = []
    for i in range(count):
        g = Guarded(rng)
        prog = [g.called(lambda: g.fn("g", 2, False, 2)), g.called(lambda: g.fn("h", 3, False, 1)), g.called(lambda: g.stack_fn("g7", 7, [], 1))]
        g.callees = ["g", "h", "g7", "missing"]
        guarded.append((prog, g.fn("main", 0, True, 3), rng.choice([1073741824, 1000, 0]), rng.choice([40503, 1, 0]), g.word(),
                        rng.choice(GUARDS)))
    written, rng = [], random.Random(seed + 3)
    for i in range(count):
        g = Written(rng)
        whole = rng.choice([0, 0.8, 1])
        prog = g.small_fns() + [g.array_fn("a", 2, [], whole), g.array_fn("a8", 8, ["a"], whole), g.called(lambda: g.fn("g", 2, False, 2))]
        g.callees = ["a", "a", "a8", "g"]
        name, params, n, body = g.fn("main", 0, True, 2)
        # a call of a function with an array for sure, often a second one: its array is new again
        body = [("call", rng.randrange(L), rng.choice(["a", "a8"]), [g.operand() for _ in range(rng.choice([2, 8]))]) for _ in range(rng.choice([1, 2]))] + body
        if rng.random() < 0.4:
            # `copy` writes where nobody wrote (with "b >= 2048"), then a load or a kernel reads there, or beside it
            to, at = rng.choice([0, 128]), rng.choice([0, 2, 5, 120, 128])
            body = [("fcall", 0, "copy", [("const", to), ("const", rng.choice([2048, 8192])), ("const", 1)]),
                    rng.choice([("assign", 1, ("load", rng.choice(WIDTHS), ("const", to + at))), ("fcall", 1, "sumLo2", [("const", to)])])] + body
        written.append((prog, body, rng.choice([1073741824, 1000, 4096]), rng.choice([40503, 1, 0]), g.word(), rng.choice(GUARDS[:3] + GUARDS), rng.choice(READABLE)))
    with open(f"{outdir}/Mirror.lean", "w") as f:
        f.write("import VspaModel.Backend.ExecU\nimport VspaModel.Backend.ForeignCall\nopen Vspa Vspa.Backend Vspa.Backend.Mir\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n")
        f.write("def obs : Option (Res × (Nat → Word) × (Nat → Half)) → List Nat\n"
                "  | none => [9, 0]\n"
                f"  | some (r, e, m) => (match r with | .done => [0, 0] | .exit d => [1, d] | .ret v => [2, v.toNat] | .abort => [3, 0])\n"
                f"      ++ (List.range {L}).map (fun i => (e i).toNat) ++ (List.range {M}).map (fun i => (m i).toNat)\n\n")
        for i, (prog, mf, top, mul, add) in enumerate(cases):
            f.write(f"def prog{i} : Program := [{', '.join(l_fn(x) for x in prog)}]\n")
            f.write(f"def body{i} : List Stmt := {l_sts(mf[3])}\n")
            f.write(f"def case{i} : List Nat := obs (exec prog{i} {FUEL} {top} body{i} "
                    f"(fun i => BitVec.ofNat 32 (i * {mul} + {add})) (fun i => BitVec.ofNat 16 ((i * 40503 + 17) % 65536)))\n\n")
        f.write(LEAN_EDGE.replace("EDGES", ", ".join(map(str, EDGE))))
        f.write(LEAN_PRE.replace("PRE", lean_pre(pres)))
        f.write(LEAN_SEM.replace("SEM", lean_sem(sems)))
        f.write(LEAN_OWN.replace("OWN", lean_own(owns)))
        f.write(LEAN_READS.replace("READS", lean_reads(reads)))
        f.write(LEAN_GUARDED)
        for i, (prog, mf, top, mul, add, guard) in enumerate(guarded):
            run = lambda ex, fuel: (f"{ex} ({LEAN_GUARD[guard]}) gprog{i} {fuel} {top} gbody{i} (fun i => BitVec.ofNat 32 (i * {mul} + {add})) "
                                    f"(fun i => BitVec.ofNat 16 ((i * 40503 + 17) % 65536))")
            f.write(f"def gprog{i} : Program := [{', '.join(l_fn(x) for x in prog)}]\n")
            f.write(f"def gbody{i} : List Stmt := {l_sts(mf[3])}\n")
            f.write(f"def grun{i} (fuel : Nat) := {run(f'execC (okC ({LEAN_GUARD[guard]}))', 'fuel')}\n")
            f.write(f"example (fuel : Nat) : grun{i} fuel = {run('execG', 'fuel')} :=\n"
                    f"  execC_is (okC ({LEAN_GUARD[guard]})) ({LEAN_GUARD[guard]}) gprog{i} {l_all([f'(And.intro (show CallsL _ {l_sts(x[3])} from {l_calls(x[3])}) rfl)' for x in prog])}\n    fuel {top} gbody{i} _ _ {l_calls(mf[3])}\n")
            f.write(f"def gcase{i} : List Nat := match grun{i} {GUARDED_FUEL} with\n  | none => 9 :: later (grun{i} {2 * GUARDED_FUEL})\n  | r => obs r\n\n")
        f.write(with_bytes(LEAN_WRITTEN))
        for i, (prog, body, top, mul, add, guard, readable) in enumerate(written):
            sets = f"({LEAN_GUARD[guard]}) ({LEAN_READABLE[readable]})"
            run = lambda ex: (f"{ex} {sets} uprog{i} fuel {top} ubody{i} (fun i => BitVec.ofNat 32 (i * {mul} + {add})) "
                              f"(fun i => BitVec.ofNat 16 ((i * 40503 + 17) % 65536))")
            f.write(f"def uprog{i} : Program := [{', '.join(l_fn(x) for x in prog)}]\n")
            f.write(f"def ubody{i} : List Stmt := {l_sts(body)}\n")
            f.write(f"def urun{i} (fuel : Nat) := {run('execD okU')}\n")
            f.write(f"example (fuel : Nat) : urun{i} fuel = {run('execU')} :=\n"
                    f"  execD_is okU uprog{i} {l_all([f'(show CallsL _ {l_sts(x[3])} from {l_calls(x[3], OK_U)})' for x in prog])}\n    fuel _ _ {top} ubody{i} _ _ {l_calls(body, OK_U)}\n")
            f.write(f"def ucase{i} : List Nat := match urun{i} {GUARDED_FUEL} with\n  | none => 9 :: laterU (urun{i} {2 * GUARDED_FUEL})\n  | r => obsU {top} r\n\n")
        # in pieces: one `do` or list of all is slow to elaborate
        shown = [f"case{i}" for i in range(len(cases))] + [f"gcase{i}" for i in range(len(guarded))] + [f"ucase{i}" for i in range(len(written))] + ["ownCases", "readCases", "semCases", "preCases", "edgeCases"]
        pieces = [shown[i:i + 20] for i in range(0, len(shown), 20)]
        for i, piece in enumerate(pieces):
            f.write(f"def piece{i} : IO Unit := do\n" + "".join(f"  IO.println (toString ([{MARK}] ++ {name}))\n" for name in piece))
        f.write("def main : IO Unit := do\n" + "".join(f"  piece{i}\n" for i in range(len(pieces))))
    with open(f"{outdir}/Mirror.antt", "w") as f:
        f.write("from Prim.Native.Nat use ℕ, ◌%◌, ◌*◌, ◌+◌, ◌/◌\n"
                "from std.List use List, [], map, ◌++◌, ◌∷◌\n"
                "from std.Option use Option, none, some\nfrom native.Bool use eqb, ltb\nfrom std.Bool use Bool, false, not, true, cond as pick\n"
                "from std.Logic use inl, inr\nuse VspaTranslation.Told as T\n"
                "use VspaTranslation.ExecU as U\nuse VspaTranslation.Mir as V\nuse VspaTranslation.Kernels as K\nuse VspaTranslation.KernelHunts as H\nfrom VspaTranslation.Own use own_half, own_of\n\n")
        f.write("abbrev range : ℕ → List ℕ\nrange n = go n []\n  where\n    go : ℕ → List ℕ → List ℕ\n"
                "    go Prim.Native.Nat.zero acc = acc\n    go (Prim.Native.Nat.suc k) acc = go k (k ∷ acc)\n\n")
        f.write("abbrev obs : Option V.Out → List ℕ\n"
                "obs none = 9 ∷ 0 ∷ []\n"
                f"obs (some (r, e, m)) = tag r ++ map e (range {L}) ++ map m (range {M})\n"
                "  where\n    tag : V.Res → List ℕ\n"
                "    tag V.done = 0 ∷ 0 ∷ []\n    tag (V.exits d) = 1 ∷ d ∷ []\n"
                "    tag (V.returns v) = 2 ∷ v ∷ []\n    tag V.aborts = 3 ∷ 0 ∷ []\n\n")
        names = []
        for i, (prog, mf, top, mul, add) in enumerate(cases):
            f.write(f"abbrev case{i} : List ℕ\ncase{i} = {MARK} ∷ obs (V.exec {a_list([a_fn(x) for x in prog])} {FUEL} {top} {a_sts(mf[3])} "
                    f"(λ i. (i * {mul} + {add}) % 4294967296) (λ i. (i * 40503 + 17) % 65536))\n\n")
            names.append(f"case{i}")
        f.write(ANTT_GUARDED)
        for i, (prog, mf, top, mul, add, guard) in enumerate(guarded):
            f.write(f"abbrev gcase{i} : List ℕ\ngcase{i} = {MARK} ∷ told_obs (T.exec_told kernels (λ _ _ _. false) {a_list([a_fn(x) for x in prog])} "
                    f"({ANTT_GUARD[guard]}) {GUARDED_FUEL} {top} {a_sts(mf[3])} (λ i. (i * {mul} + {add}) % 4294967296) (λ i. (i * 40503 + 17) % 65536))\n\n")
            names.append(f"gcase{i}")
        f.write(with_bytes(ANTT_WRITTEN))
        for i, (prog, body, top, mul, add, guard, readable) in enumerate(written):
            rest = f"{GUARDED_FUEL} {top} {a_sts(body)} (λ i. (i * {mul} + {add}) % 4294967296) (λ i. (i * 40503 + 17) % 65536)"
            f.write(f"abbrev uprog{i} : V.Program\nuprog{i} = {a_list([a_fn(x) for x in prog])}\n\n")
            f.write(f"abbrev ucase{i} : List ℕ\nucase{i} = {MARK} ∷ u_obs {top} (U.exec_u kernels (own_of uprog{i}) uprog{i} ({ANTT_GUARD[guard]}) ({ANTT_READABLE[readable]}) {rest})\n"
                    f"  (T.exec_told kernels (own_of uprog{i}) uprog{i} ({ANTT_GUARD[guard]}) {rest})\n\n")
            names.append(f"ucase{i}")
        f.write(ANTT_EDGE.replace("EDGES", "".join(f"{v} ∷ " for v in EDGE) + "[]"))
        f.write("abbrev b2n : Bool → ℕ\nb2n b = pick b 1 0\n\n")
        f.write("abbrev pre_cases : List ℕ\npre_cases = " + antt_pre(pres) + "\n\n")
        f.write("abbrev pairs : List (ℕ × ℕ) → List ℕ\npairs [] = []\npairs (p ∷ ps) = p.0 ∷ p.1 ∷ pairs ps\n\n"
                "abbrev count : List (ℕ × ℕ) → ℕ\ncount [] = 0\ncount (_ ∷ ps) = count ps + 1\n\n"
                "abbrev sem_obs : V.Foreign → List ℕ → V.Mem → List ℕ\n"
                "sem_obs g args m = (g.sem args m).0 ∷ count (g.sem args m).1 ∷ pairs (g.sem args m).1\n\n")
        f.write("abbrev sem_cases : List ℕ\nsem_cases = " + antt_sem(sems) + "\n\n")
        f.write("abbrev bits : (ℕ → Bool) → (lo n : ℕ) → List ℕ\nbits f lo n = map (λ j. pick (f (lo + j)) 1 0) (range n)\n\n"
                "abbrev own_cases : List ℕ\nown_cases = " + antt_own(owns) + "\n\n")
        f.write("abbrev reads_of : V.Foreign → List ℕ → List ℕ\nreads_of g args = elim (H.vspa_kernels g) [ some reads ↦ reads args | none ↦ 0 ∷ [] ]\n\n"
                "abbrev read_cases : List ℕ\nread_cases = " + antt_reads(reads) + "\n\n")
        f.write("abbrev pub all : List ℕ\nall = " + " ++ ".join(names) + f" ++ {MARK} ∷ own_cases ++ {MARK} ∷ read_cases ++ {MARK} ∷ sem_cases ++ {MARK} ∷ pre_cases ++ {MARK} ∷ edge_cases\n")
    print(f"{count} cases written to {outdir}")

main()
