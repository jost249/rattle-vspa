"""Print `_rattle_stack_limit` of a link map in half-words (the map counts bytes).

Prints nothing on standard output, and fails, unless the map gives exactly one even value."""
import re
import sys

vals = {int(m.group(1), 16) for line in open(sys.argv[1], errors="replace")
        if (m := re.search(r"(0x[0-9a-fA-F]+)\s+_rattle_stack_limit\s*$", line))}
if len(vals) != 1 or min(vals) % 2:
    sys.exit(f"map_limit: no single even _rattle_stack_limit in {sys.argv[1]}: {sorted(vals)}")
print(vals.pop() // 2)
