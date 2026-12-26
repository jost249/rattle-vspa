# An entry function that calls C routines only, without the entry stub and its stack check (`make prog STACK_CHECK=0`, docs/BACKEND.md).
# mir/ is a small program as specialized MIR: `twice` calls the kernel pf_sum_lo2_sx two times.
#   prog  the theorems for it, up to the whole-program machine: accepted by Lean
#   neg   refused: programs that need the stub, and changed versions of the generated file
#   run   both versions, with stub and without, on the simulator, called from C (needs VSPA_TOOL and a simulator (tests/program/simulator.py))
#   image the linked program compared with the texts of the theorem (needs VSPA_TOOL)
# Needs the proofs built: `make -C ../translation build`.
VSPA_TOOL     ?= /opt/VSPA_Tools_vbeta_14_00_781
VSPA_COMPILER := $(VSPA_TOOL)/bin/fsvspacc
export LD_LIBRARY_PATH := $(VSPA_TOOL)/lib:$(VSPA_TOOL)/library$(if $(LD_LIBRARY_PATH),:$(LD_LIBRARY_PATH))
ARCH   := -arch vspa2 -au_count 16 -core_type sp
CFLAGS := $(ARCH) -DVSPA2 -msgstyle gcc -env $(VSPA_TOOL)
TLIB   := $(VSPA_TOOL)/lib/vspa2
LCF    := $(VSPA_TOOL)/etc/LA9310/lcf/la9310_sp.lcf
B      := build
# in half-words: 0x200 bytes below the end of the stack that $(LCF) gives, `__stack + StackSize - 0x200`
LIMIT  := 0x1e00
MAKEP  := $(MAKE) -s -C ../translation prog LIMIT=$(LIMIT)
PROG   := $(MAKEP) MIR=$(CURDIR)/mir ENTRY=twice KINDS=p CONTRACTS="app=none, a test of the backend alone"

all: prog neg

$(B):
	mkdir -p $@
prog: | $(B)
	$(PROG) STACK_CHECK=0 PROGFILE=$(CURDIR)/$(B)/direct.lean SX=$(CURDIR)/$(B)/direct.sx
	grep -q "def prg_fullDirect" $(B)/direct.lean
stub: | $(B)
	$(PROG) PROGFILE=$(CURDIR)/$(B)/stub.lean SX=$(CURDIR)/$(B)/stub.sx

neg: prog
	python3 -I neg.py $(CURDIR)/$(B) $(MAKEP) STACK_CHECK=0

$(B)/kernel.sx: ../machine/vspa/timedomain.sx | $(B)
	cp $< $@
$(B)/%.eln: $(B)/%.sx
	cd $(B) && $(VSPA_COMPILER) $(CFLAGS) -c $*.sx -o $*.eln
$(B)/direct.sx: prog
$(B)/stub.sx: stub
$(B)/call.eln: call.c Makefile | $(B)
	$(VSPA_COMPILER) $(CFLAGS) -O3 -Os -c $< -o $@
$(B)/w.lcf: $(LCF) Makefile | $(B)
	cp $< $@ && echo '_rattle_stack_limit = 2 * $(LIMIT);' >> $@
$(B)/%.elf: $(B)/call.eln $(B)/%.eln $(B)/kernel.eln $(B)/w.lcf
	$(VSPA_COMPILER) $(CFLAGS) -mem $(B)/w.lcf $(TLIB)/startup_au16_sp.eln $(filter %.eln,$^) $(TLIB)/libc_au16_sp.elb $(TLIB)/librt_au16_sp.elb -o $@

run: $(B)/direct.elf $(B)/stub.elf
	python3 run.py $(B)
# the theorem for an image asks for the antt binary (ANTT) or for UNPROVED=1
image: private PROG += $(if $(ANTT),,UNPROVED=1)
image: $(B)/direct.elf
	$(PROG) STACK_CHECK=0 PROGFILE=$(CURDIR)/$(B)/linked.lean ELF=$(CURDIR)/$(B)/direct.elf

.PHONY: all prog stub neg run image
.PRECIOUS: $(B)/%.eln $(B)/%.sx $(B)/%.elf
