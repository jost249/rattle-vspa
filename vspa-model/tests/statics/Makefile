# Statics that a program reads, as tables in the image (docs/BACKEND.md), called from C on the simulator. NOT COVERED BY THE PROOF, so everything here is built with UNPROVED=1.
# mir/ is the MIR of `rattle/milestone_statics` from stage0. Each of its functions is a program of its own.
#   run    the results against run.py's own arithmetic, and the linked images against the texts and the tables
#   neg    refused: without UNPROVED=1, the theorem file, a block that is too small or out of place, a table of another type, one with something else than numbers, a cell, a folder
#          without the static, an image with another word, with the tables at another place, or with the stack over them
# Needs the proofs built: `make -C ../translation build`, VSPA_TOOL and a simulator (tests/program/simulator.py).
VSPA_TOOL     ?= /opt/VSPA_Tools_vbeta_14_00_781
VSPA_COMPILER := $(VSPA_TOOL)/bin/fsvspacc
export LD_LIBRARY_PATH := $(VSPA_TOOL)/lib:$(VSPA_TOOL)/library$(if $(LD_LIBRARY_PATH),:$(LD_LIBRARY_PATH))
CFLAGS := -arch vspa2 -au_count 16 -core_type sp -DVSPA2 -msgstyle gcc -env $(VSPA_TOOL)
TLIB   := $(VSPA_TOOL)/lib/vspa2
LCF    := $(VSPA_TOOL)/etc/LA9310/lcf/la9310_sp.lcf
B      := build
LIMIT  := 0x1e00
PROG    = $(MAKE) -s -C ../translation prog LIMIT=$(LIMIT) KINDS=ii
NAMES  := word filter gain checked passed lines

all: run neg

$(B):
	mkdir -p $@
$(NAMES:%=$(B)/%.sx): $(B)/%.sx: FORCE | $(B)
	$(PROG) MIR=$(CURDIR)/mir ENTRY=$* UNPROVED=1 PROGFILE=$(CURDIR)/$(B)/$*.lean SX=$(CURDIR)/$@ | grep "tables: not covered by the proof"
	cp $@.tables $(B)/$*_tables.sx
$(B)/%_tables.sx: $(B)/%.sx ;
$(B)/%.lcf: $(B)/%.sx
	python3 -I ../translation/tables_lcf.py $(LCF) $<.tables $@ && echo '_rattle_stack_limit = 2 * $(LIMIT);' >> $@
$(B)/%.eln: $(B)/%.sx
	cd $(B) && $(VSPA_COMPILER) $(CFLAGS) -c $*.sx -o $*.eln
$(B)/%_call.eln: call.c | $(B)
	$(VSPA_COMPILER) $(CFLAGS) -O3 -Os -DENTRY=$* -c $< -o $@
$(B)/%.elf: $(B)/%.eln $(B)/%_tables.eln $(B)/%_call.eln $(B)/%.lcf
	$(VSPA_COMPILER) $(CFLAGS) -mem $(B)/$*.lcf $(TLIB)/startup_au16_sp.eln $(filter %.eln,$^) $(TLIB)/libc_au16_sp.elb $(TLIB)/librt_au16_sp.elb -o $@
	$(PROG) MIR=$(CURDIR)/mir ENTRY=$* UNPROVED=1 PROGFILE=$(CURDIR)/$(B)/$*_image.lean ELF=$(CURDIR)/$@ | grep "^tables: [0-9]* at bytes"
# `word` with a stack that ends before the other data, for neg.py: only then nothing else but the tables can lie in a stack that starts too low
$(B)/low.elf: LIMIT := 0x180
$(B)/low.elf: $(B)/word.elf
	$(PROG) MIR=$(CURDIR)/mir ENTRY=word UNPROVED=1 PROGFILE=$(CURDIR)/$(B)/low.lean SX=$(CURDIR)/$(B)/low.sx > $(B)/low.log
	sed 's/^_rattle_stack_limit.*/_rattle_stack_limit = 2 * $(LIMIT);/' $(B)/word.lcf > $(B)/low.lcf
	cd $(B) && $(VSPA_COMPILER) $(CFLAGS) -c low.sx -o low.eln
	$(VSPA_COMPILER) $(CFLAGS) -mem $(B)/low.lcf $(TLIB)/startup_au16_sp.eln $(B)/low.eln $(B)/word_tables.eln $(B)/word_call.eln $(TLIB)/libc_au16_sp.elb $(TLIB)/librt_au16_sp.elb -o $@
run: $(NAMES:%=$(B)/%.elf)
	python3 -I run.py $(B)
neg: $(B)/word.elf $(B)/low.elf
	python3 -I neg.py $(CURDIR)/$(B) $(LCF) $(PROG)

FORCE:
.PHONY: all run neg FORCE
.SECONDARY:
