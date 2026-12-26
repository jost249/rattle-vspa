"""MIR of rattle/symbol_message, changed so that the message's room is not only that: `make prog` has to refuse each. forge.py MIR OUT WHICH"""
import os, re, shutil, sys
mir, out, which = sys.argv[1:]
shutil.copytree(mir, out, dirs_exist_ok=True)
names = [l.split() for l in open(f"{mir}/functions")]
main = f"{out}/{next(n for n, f in names if f == 'app::main')}.mir"
text = open(main).read()
def swap(old, new, f=main):
    s = open(f).read()
    if s.count(old) < 1: sys.exit(f"{which}: {old} is not there")
    open(f, "w").write(s.replace(old, new, 1))
if which == "other-field": swap("(M.address_of (M.field_of (M.deref (M.copy 0) (M.generic 1)) 0 0))", "(M.address_of (M.field_of (M.deref (M.copy 0) (M.generic 1)) 0 1))")
elif which == "a-value-in-the-room": swap("(M.construct (M.generic 4) 0 (M.copy 1 ∷ []))", "(M.construct (M.generic 4) 0 (M.constant (M.int M.u32) 7 ∷ []))")
elif which == "a-second-field-with-bytes": swap("M.const_term 0 ∷", "M.const_term 1 ∷", f"{out}/2.type")
elif which == "a-smaller-receive": swap("M.constant M.usize 7296", "M.constant M.usize 7168")
else: sys.exit("which?")
