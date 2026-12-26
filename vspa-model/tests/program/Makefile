# From a Rattle program to an image and the theorem about it (docs/KERNEL_TO_PROGRAM.md):
#   make PROGRAM=symbol_message BAZEL=bazel ANTT=path of the antt binary          build/symbol_message/image.elf and Image.lean
# PROGRAM is a folder of rattle/ whose `main` gets a message from the M4. With BAZEL, the program or its path, its verdict and //compiler/cli/dump of rattle/ are built
# first. Without it they have to be there, or set AXIOMS and DUMP.
# With UNPROVED=1 it goes on without ANTT and without a verdict, and says so. MIR=folder takes specialized MIR that is there; KERNEL_SX=folder has kernel texts that go
# before ours; LIMIT is the end of the stack in half-words; TABLES=base,size is the room for statics that are read, in bytes (docs/BACKEND.md). 
# LINKER=own takes our assembler and linker, LINKER=nxp those of VSPA_TOOL; without it NXP's if VSPA_TOOL is set.
export LAKE ?= lake
PYTHON    ?= python3
B         ?= build/$(PROGRAM)

image:
	$(if $(PROGRAM),,$(error image needs PROGRAM, a folder of rattle/))
	$(PYTHON) -I build.py $(PROGRAM) $(B) BAZEL=$(BAZEL) MIR=$(MIR) ANTT=$(ANTT) UNPROVED=$(UNPROVED) KERNEL_SX=$(KERNEL_SX) LIMIT=$(or $(LIMIT),0x1e00) TABLES=$(TABLES) LINKER=$(LINKER)

.PHONY: image
