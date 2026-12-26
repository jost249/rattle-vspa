"""neg.py OUT MAKE...: `make prog` refuses these lists of own kernels, each for its own reason.
neg.py --image DIR MAKE...: the same for images in which the kernel or its table is not what the contract says."""
import subprocess
import sys

image = sys.argv[1] == "--image"
out, *make = sys.argv[2 if image else 1:]
FILL = "MIR=" + out.rsplit("/", 1)[0] + "/mirW"
DIR = out if image else out.rsplit("/", 1)[0]
ONES = "KERNELS=OwnFill:OwnFill.ones"
MESSAGE = [f"MIR={DIR}/mirM", "ENTRY=main", "KINDS=-", "CONTRACTS=app=nothing, this is a test"]
TWICE = [f"MIR={DIR}/mirW", "ENTRY=twice", "KINDS=p", "CONTRACTS=app=nothing, this is a test"]
CASES = [
    ("no list", [], "has no proved KernelSpec here"),
    ("a list without the kernel", ["KERNELS=Bad:Bad.none"], "has no proved KernelSpec here"),
    ("two kernels of one name", ["KERNELS=Bad:Bad.twice"], "two kernels of one name"),
    ("a name that is taken", ["KERNELS=Bad:Bad.taken"], "a name that is taken"),
    ("no list of kernels", ["KERNELS=Bad:Bad.number"], "is not a List OwnKernel, nor a List FullKernel"),
    ("a kernel whose source is not the text of its proof", ["KERNELS=Refused:Refused.other", FILL], "is not the program of its theorem"),
    ("two kernels of one name, with their texts", ["KERNELS=Refused:Refused.twice", FILL], "two kernels of one name"),
    ("a kernel called with another buffer than its own", [*MESSAGE, "PLACE=0xe80,8320,0x2f80", ONES], "own_fill:buffer does not hold at a call"),
    ("the same, listed as a premise", [*MESSAGE, "PLACE=0xe80,8320,0x2f80", ONES, "KERNEL_PREMISES=own_fill:buffer"], "own_fill:buffer does not hold at a call"),
    ("a condition that is neither proved nor listed", [*TWICE, ONES, "KERNEL_PREMISES=own_fill:word"], "own_fill:buffer is not proved"),
    ("a premise that is no condition", [*TWICE, ONES, "KERNEL_PREMISES=own_fill:word,own_fill:buffer,own_fill:ring"], "there is no condition own_fill:ring"),
    ("no such constant", ["KERNELS=OwnLook:OwnLook.other"], "has no OwnLook.other"),
]
if image:
    TWO = [f"MIR={DIR.rsplit('/', 1)[0]}/two/mir", "ENTRY=two", "KINDS=ppp", "KERNELS=MachLook:MachLook.kernels",
           "KERNEL_PREMISES=own_look:word,own_look:index,own_look:table,own_copy:pre"]
    LOOK = ["KERNELS=OwnLook:OwnLook.kernels", "KERNEL_PREMISES=own_look:word,own_look:index,own_look:table"]
    FILLS = [*TWICE, "KERNELS=OwnFill:OwnFill.kernels", "KERNEL_PREMISES=own_fill:word"]
    NOT = "is not the image of this program: "
    CASES = [
        ("the table at another address", [*LOOK, f"ELF={out}/moved.elf"], "the kernel's contract has it at"),
        ("the table with another word", [*LOOK, f"ELF={out}/words.elf"], "_own_tab: word 3 is"),
        ("own_look with another shift", [*LOOK, f"ELF={out}/other.elf"], NOT + "_own_look"),
        ("two kernels, the table at another address", [*TWO, f"ELF={out}/two_moved.elf"], "the kernel's contract has it at"),
        ("two kernels, the table with another word", [*TWO, f"ELF={out}/two_words.elf"], "_own_tab: word 3 is"),
        ("two kernels, own_look with another register", [*TWO, f"ELF={out}/two_look.elf"], NOT + "_own_look"),
        ("two kernels, own_copy with another constant", [*TWO, f"ELF={out}/two_copy.elf"], NOT + "_own_copy"),
        ("a kernel proved on its text, with a round more", [*FILLS, f"ELF={out}/fill_other.elf"], NOT + "_own_fill"),
        ("C passes another buffer than the kernel's own", [*TWICE, ONES, f"ELF={out}/twice.elf", "BUFFERS=_g_args:32:4"], "own_fill:buffer does not hold at a call"),
        ("a buffer beyond the data memory", [*LOOK, f"ELF={out}/good.elf", "BUFFERS=_own_tab:0x8000:4"], "reaches beyond the data memory"),
        ("one buffer for two pointers", [*TWO, f"ELF={out}/two.elf", "BUFFERS=_g_args:32:4,_g_args:16:4,-"], "overlaps with _g_args"),
    ]
    out += "/neg.lean"
bad = 0
for what, args, reason in CASES:
    r = subprocess.run([*make, *args, f"PROGFILE={out}"], capture_output=True, text=True)
    text = r.stdout + r.stderr
    ok = r.returncode != 0 and reason in text
    print(f"{what}: {'refused' if ok else 'WRONG'}")
    if not ok:
        bad += 1
        print(text[-1500:])
print(f"own kernels: {len(CASES)} to be refused, {bad} bad")
sys.exit(bad != 0)
