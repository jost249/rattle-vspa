"""other.py IN OUT: the copy kernel with one constant changed."""
import sys

text = open(sys.argv[1]).read()
new = text.replace("set.VRAptr rSt, 2;", "set.VRAptr rSt, 3;", 1)
if new == text:
    sys.exit("other.py: the constant is not there")
open(sys.argv[2], "w").write(new)
