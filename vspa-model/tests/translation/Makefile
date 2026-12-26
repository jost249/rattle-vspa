# The checks that tie the end-to-end theorems to the generated code (docs/PROOFS.md):
#   axioms  the main theorems use the three standard axioms only
#   homes   the check of allocations (Backend/Home.lean) takes the good ones and refuses the broken
#   orders  the check of a new order of a block's ops (Pack/Reorder.lean), good and broken ones
#   prog    the end-to-end theorem for any program of the proved fragment: `make prog MIR=folder
#           ENTRY=frame KINDS=iip LIMIT=0x1e00 [PACKED=cases.sx NAME=bk_1]` (or MAP for LIMIT); locals are in registers
#           unless HOMES=0, ops in their new order unless SCHED=0, SX=f.sx writes the packed text to link; a folder of specialized MIR needs CONTRACTS="crate=proof .."; with
#           ANTT=path of the antt binary it also checks that AnTT's translate gives the same program (translated.py)
#           With CLOSED="script CRATE" it runs that script instead, for a program whose `main` waits for the platform (translation/tests/lines/closed.sh); the script refuses any other MIR
#           With ELF, or with PACKED and MAP, the theorem for an image, it refuses to go on without ANTT unless UNPROVED=1 is set, which skips that check and says so
#           ELF=image.elf also compares the linked code with the texts of the theorem, word by word (tests/image runs it), and
#           BUFFERS=SYM:SIZE:ALIGN,... the buffers that C passes, one for each pointer (tests/crc_message has one)
#   wake    the stub that tests/wake runs on the simulator is the one of `Prg.wake_total`
#   entry   the program and the stub that tests/entry runs on the simulator are those of `Prg.wake_source` for the MIR there, a `main` that gets
#           a message from the M4 (PLACE=MESSAGE,SIZE,REPLY says where, in bytes, below WINDOW, which is 0x4000 if not given); changed versions of it are refused (entry_neg.py);
#           with ANTT also `closed`: the MIR in the theorem is the program that the proof about the Rattle source speaks of (docs/MESSAGE_CLOSED.md)
#   arrays  `make prog` for a program with stack arrays in called functions (mir/arrays), and for one whose arrays
#           get their alignment from a struct and go to a kernel (mir/lines); for one with an `i16` behind a pointer (mir/narrow); for one with bytes, whose functions share names (mir/bytes); for one that takes a part
#           of a slice as an array (mir/chunks); and for one that calls other functions beside a local array, with a word, a struct and an enum as
#           results (mir/helpers)
#   names-neg  in the program with bytes, where functions share names, a call wired to the other function of its name is refused
# They build the proofs first, which needs a machine with enough memory.
LAKE ?= lake
ROOT := ../..
# All the tests import: the library (the packer is not part of VspaModel.Backend) and Backend.Test,
# which is outside it. `lake env lean` builds nothing: it loads whatever .olean is there, stale or not.
TARGETS := VspaModel VspaModel.Backend.Test VspaModel.Backend.LoadMir VspaModel.Pack.CertOf VspaModel.Pack.PackOps

check: axioms homes orders wake entry arrays names-neg text-neg returnstack loops rounds

build:
	cd $(ROOT) && $(LAKE) build $(TARGETS)

wake: build
	cd $(ROOT) && $(LAKE) env lean --run tests/translation/WakeText.lean work $(CURDIR)/wake.gen && \
	  { cmp $(CURDIR)/wake.gen tests/wake/wake.sx; rc=$$?; rm -f $(CURDIR)/wake.gen; exit $$rc; }

ENTRY_PLACE := 0xf00,8320,0x2f80
ENTRY_FILE := $(CURDIR)/EntryTheorem

entry: build
	$(MAKE) prog MIR=$(ROOT)/tests/entry/mir ENTRY=main KINDS=- LIMIT=0x1e00 PLACE=$(ENTRY_PLACE) CONTRACTS="app=tests/target/message" \
	  PROGFILE=$(ENTRY_FILE).lean SX=$(ENTRY_FILE).sx ANTT=
	cmp $(ENTRY_FILE).sx $(ROOT)/tests/entry/main.sx
	cmp $(ENTRY_FILE).sx.stub $(ROOT)/tests/entry/stub.sx
	cd $(ROOT) && python3 -I tests/translation/entry_neg.py $(CURDIR)/$(ROOT)/tests/entry/mir $(ENTRY_PLACE)
	cd $(ROOT) && $(LAKE) env lean tests/translation/SourceForm.lean
	$(if $(ANTT),$(MAKE) closed PROGFILE=$(ENTRY_FILE).lean,@echo "NOT CHECKED: that this program is the one of the source's proof (needs ANTT=path of the antt binary)")

# the program of a theorem file from `make prog ... PLACE=` against the one of the source's proof in AnTT (docs/MESSAGE_CLOSED.md)
closed:
	$(if $(ANTT),,$(error closed needs ANTT, the path of the antt binary))
	cd $(ROOT) && $(LAKE) env translation/tests/message/closed.sh $(abspath $(ANTT)) $(abspath $(ROOT))/.lake/build/lib/lean $(abspath $(PROGFILE))

arrays: build
	$(MAKE) prog MIR=$(CURDIR)/mir/arrays ENTRY=array_calls KINDS=ii LIMIT=0x1e00 PROGFILE=$(CURDIR)/ArrayTheorem.lean
	$(MAKE) prog MIR=$(CURDIR)/mir/lines ENTRY=line_calls KINDS=ii LIMIT=0x1e00 PROGFILE=$(CURDIR)/LineTheorem.lean
	$(MAKE) prog MIR=$(CURDIR)/mir/helpers ENTRY=smooth KINDS=ii LIMIT=0x1e00 PROGFILE=$(CURDIR)/HelperTheorem.lean
	RATTLE_ROOTS=app::tap $(MAKE) prog MIR=$(CURDIR)/mir/narrow ENTRY=tap KINDS=pi LIMIT=0x1e00 PROGFILE=$(CURDIR)/NarrowTheorem.lean
	$(MAKE) prog MIR=$(CURDIR)/mir/bytes ENTRY=byte_calls KINDS=pppi LIMIT=0x1e00 PROGFILE=$(CURDIR)/ByteTheorem.lean
	$(MAKE) prog MIR=$(CURDIR)/mir/chunks ENTRY=row KINDS=pii LIMIT=0x1e00 CONTRACTS="app=nothing, this is a test" PROGFILE=$(CURDIR)/ChunkTheorem.lean

orders: build
	cd $(ROOT) && $(LAKE) env lean --run tests/translation/Orders.lean

axioms: build
	cd $(ROOT) && python3 -I tests/translation/check_axioms.py

loops: build
	cd $(ROOT) && $(LAKE) env lean --run tests/full/Loops.lean

rounds: build
	cd $(ROOT) && $(LAKE) env lean --run tests/full/Rounds.lean

homes: build
	cd $(ROOT) && $(LAKE) env lean --run tests/translation/Homes.lean

LIMIT ?= $(if $(MAP),$(shell python3 -I map_limit.py $(MAP)))

PROGFILE ?= $(CURDIR)/ProgTheorem.lean
# KERNELS=MODULE:CONST: a project's own proved kernels; KERNELS_PATH: where its compiled modules are (docs/OWN_KERNELS.md);
# KERNEL_PREMISES=KERNEL:CONDITION,...: the conditions on their calls that are not proved here and become premises of the theorems
OWNPATH = $(if $(KERNELS_PATH),sh -c 'LEAN_PATH="$$LEAN_PATH:$(abspath $(KERNELS_PATH))" exec "$$@"' sh)

prog: build
	$(if $(and $(MIR),$(ENTRY),$(KINDS),$(LIMIT)),,$(error prog needs MIR, ENTRY, KINDS and MAP or LIMIT))
	$(if $(or $(ELF),$(and $(PACKED),$(MAP))),$(if $(ANTT)$(filter 1,$(UNPROVED)),,$(error REFUSED: this is the theorem for an image, and without ANTT nothing checks that the proof covers its source. Set ANTT=path of the antt binary, or UNPROVED=1 to go on without)))
	cd $(ROOT) && $(LAKE) env $(OWNPATH) lean --run tests/translation/ProgFile.lean $(abspath $(MIR)) $(ENTRY) $(KINDS) $(LIMIT) $(PROGFILE) $(if $(PACKED),$(abspath $(PACKED)) $(NAME)) $(if $(filter 0,$(HOMES)),--no-homes) $(if $(filter 0,$(SCHED)),--no-sched) $(if $(SX),--sx=$(abspath $(SX))) $(if $(TABLES),--tables=$(TABLES)) $(if $(filter 1,$(UNPROVED)),--unproved) $(if $(PLACE),--place=$(PLACE)) $(if $(WINDOW),--window=$(WINDOW)) $(if $(ELF),--elf=$(abspath $(ELF))) $(if $(BUFFERS),$(if $(ELF),--buffers=$(BUFFERS),$(error BUFFERS needs ELF))) $(if $(CONTRACTS),"--contracts-proved=$(CONTRACTS)") $(if $(KERNELS),--kernels=$(KERNELS)) $(if $(KERNEL_PREMISES),--kernel-premises=$(KERNEL_PREMISES)) $(if $(filter 0,$(STACK_CHECK)),--no-stack-check)
	$(if $(filter 1,$(UNPROVED)),if grep -q '^  tables := \[' $(PROGFILE); then echo "tables: not covered by the proof: NO THEOREM about this program"; else cd $(ROOT) && $(LAKE) env $(OWNPATH) lean $(PROGFILE); fi,cd $(ROOT) && $(LAKE) env $(OWNPATH) lean $(PROGFILE))
	$(if $(filter 1,$(UNPROVED)),@echo "UNPROVED=1: NOTHING IS PROVED ABOUT THE RATTLE SOURCE OF THIS PROGRAM. The theorems above speak of the code and of Lean's reading of the MIR; that this reading has the meaning of the source was not checked.",$(if $(ANTT),cd $(ROOT) && $(LAKE) env $(if $(CLOSED),$(CLOSED) $(abspath $(ANTT)) $(abspath $(ROOT))/.lake/build/lib/lean$(if $(KERNELS_PATH),:$(KERNELS_PATH)) $(abspath $(PROGFILE)) $(abspath $(MIR)),python3 -I tests/translation/translated.py $(abspath $(MIR)) $(abspath $(ANTT)) $(PROGFILE).functions),@echo "NOT CHECKED: whether the proof about the translation covers this program. It does not cover every function that compiles, and without it nothing proves that the code does what the Rattle source says. ANTT=path of the antt binary checks it and names the functions that are not covered"))

# tampered programs and certificates have to be refused (same arguments)
prog-neg: prog
	cd $(ROOT) && python3 -I tests/translation/prog_neg.py $(PROGFILE) $(CURDIR)/build-neg $(if $(CASES),"$(CASES)")

# a call wired to the other function of the same Rattle name (`wrapping_add` of `u8` and of `u32`) has to be refused
names-neg:
	$(MAKE) prog-neg MIR=$(CURDIR)/mir/bytes ENTRY=byte_calls KINDS=pppi LIMIT=0x1e00 PROGFILE=$(CURDIR)/ByteTheorem.lean CASES="the other function of its name"

# a changed packed text has to be refused, by ProgFile.lean and by the check that reads a text as Machine/Full.lean does
text-neg: build
	cd $(ROOT) && python3 -I tests/translation/text_neg.py $(CURDIR)/build-neg

# the premise on the hardware return stack at its limit: 15 entries in use return, 16 stop at the kernel call
returnstack: build
	cd $(ROOT) && python3 -I tests/translation/return_stack.py $(CURDIR)/build-neg

.PHONY: text-neg returnstack check build wake entry closed arrays loops rounds axioms homes orders prog prog-neg names-neg
