"""The linker file for a program with tables (docs/BACKEND.md), if the vendor's linker makes the image: a copy of the vendor's file with a region
of its own for them in front of the other data. scripts/vspa_link.py needs no such file (`--tables`).

    python3 -I tables_lcf.py VENDOR.lcf TABLES.sx OUT.lcf

TABLES.sx is what `make prog SX=…` writes beside the program; its first line says where the tables lie. An empty one leaves the file as it is.
The region to shorten is the one that the group of sections `.data` goes to. A file of another shape is refused.
"""
import re
import sys

vendor, tables, out = sys.argv[1:]
text = open(vendor).read()
said = open(tables).read()
if said:
    at = re.match(r"// tables: (0x[0-9a-f]+),(0x[0-9a-f]+)\n", said)
    if not at:
        sys.exit(f"{tables}: the first line does not say where the tables lie")
    # what the tables use, to the end of the line; the other data starts behind it
    base, end = int(at[1], 16), int(at[1], 16) + int(at[2], 16)
    groups = re.findall(r"(?m)^\s*\.data\s*\{[^{}]*\}\s*>\s*(\w+)", text)
    if len(groups) != 1:
        sys.exit(f"{vendor}: {len(groups)} groups .data with a region, not one")
    regions = list(re.finditer(rf"\b{groups[0]}\b([^:;{{}}]*):\s*org\s*=([^,;]+),\s*len\s*=([^;]+);", text))
    sections = list(re.finditer(r"\bSECTIONS\s*\{", text))
    if len(regions) != 1 or len(sections) != 1:
        sys.exit(f"{vendor}: {len(regions)} regions {groups[0]} and {len(sections)} lists of sections, not one of each")
    region, flags, start, size = regions[0], *(g.strip() for g in regions[0].groups())
    new = (f"rattle_tables_r {flags} : org = {base:#x}, len = {end - base:#x};\n"
           f"{groups[0]} {flags} : org = {end:#x}, len = ({start}) + ({size}) - {end:#x};")
    into = sections[0].end()
    text = (text[:region.start()] + new + text[region.end():into] + "\n.rattle_tables { \".rattle_tables\" } > rattle_tables_r;\n" + text[into:])
open(out, "w").write(text)
