"""rename.py FILE SYMBOL: another symbol in a `.foreign` file."""
import re
import sys

path, sym = sys.argv[1:]
text = open(path).read()
new, n = re.subn(r"symbol = [^;]*;", f"symbol = {sym};", text)
if n != 1:
    sys.exit(f"{path}: {n} symbols")
open(path, "w").write(new)
