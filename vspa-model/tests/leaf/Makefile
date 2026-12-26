# Leaves that keep C's registers in address registers instead of a frame (docs/BACKEND.md), called from C on the simulator.
# mir/ is a program with these functions as specialized MIR. keep.sx has words of C in every register that a function has to give back, and looks at them behind the return.
#   park   `copy_lines`, which needs `g9`: no stub, no frame. The Makefile looks for the ops that keep `g9` and bring it back, so a faster `copy_lines` that
#          does without cannot empty this test: then it needs another program
#   stub   the same with RATTLE_PARK=0: the stub and the stack check
#   panic  the same with its checks: it can panic, so it has the stub with and without the switch, op for op. The host reads g_panicked and the memory
#   lost   `park` without the op that brings `g9` back: run.py has to see it
# NOT TESTED here: two or three such registers in one leaf. No program of mir/ needs them.
# Needs the proofs built: `make -C ../translation build`, VSPA_TOOL and a simulator (tests/program/simulator.py).
VSPA_TOOL     ?= /opt/VSPA_Tools_vbeta_14_00_781
VSPA_COMPILER := $(VSPA_TOOL)/bin/fsvspacc
export LD_LIBRARY_PATH := $(VSPA_TOOL)/lib:$(VSPA_TOOL)/library$(if $(LD_LIBRARY_PATH),:$(LD_LIBRARY_PATH))
ARCH   := -arch vspa2 -au_count 16 -core_type sp
CFLAGS := $(ARCH) -DVSPA2 -msgstyle gcc -env $(VSPA_TOOL)
TLIB   := $(VSPA_TOOL)/lib/vspa2
LCF    := $(VSPA_TOOL)/etc/LA9310/lcf/la9310_sp.lcf
B      := build
LIMIT  := 0x1e00
PROOF  := app=rattle/measured/run_yardstick vspa_kernels=rattle/measured/run_yardstick crc_message=rattle/measured/run_yardstick yardstick=rattle/measured/run_yardstick
PROG   := $(MAKE) -s -C ../translation prog LIMIT=$(LIMIT)
OUT     = PROGFILE=$(CURDIR)/$(B)/$*.lean SX=$(CURDIR)/$@
NAMES  := park stub panic lost
PARKS   = grep -q 'mv a[0-9]*, g9;' $@ && grep -q 'mv g9, a[0-9]*;' $@

all: run

$(B):
	mkdir -p $@
$(B)/checked: | $(B)
	rm -rf $@ && cp -r mir $@ && rm $@/specialized
$(B)/park.sx: $(B)/%.sx: FORCE | $(B)
	$(PROG) MIR=$(CURDIR)/mir ENTRY=copy_lines KINDS=pipii CONTRACTS="$(PROOF)" $(OUT)
	grep -q "def prg_fullLeaf" $(B)/$*.lean
	$(PARKS)
$(B)/stub.sx: $(B)/%.sx: FORCE | $(B)
	RATTLE_PARK=0 $(PROG) MIR=$(CURDIR)/mir ENTRY=copy_lines KINDS=pipii CONTRACTS="$(PROOF)" $(OUT)
	! grep -q "def prg_fullLeaf" $(B)/$*.lean
$(B)/panic.sx: $(B)/%.sx: $(B)/checked FORCE
	RATTLE_PARK=0 $(PROG) MIR=$(CURDIR)/$(B)/checked ENTRY=copy_lines KINDS=pipii PROGFILE=$(CURDIR)/$(B)/$*.lean SX=$(CURDIR)/$(B)/panic_off
	$(PROG) MIR=$(CURDIR)/$(B)/checked ENTRY=copy_lines KINDS=pipii $(OUT)
	cmp $(B)/panic_off $@
$(B)/lost.sx: $(B)/park.sx
	sed '/mv g9, a[0-9]*;/s/mv g9, a[0-9]*;/nop;/' $< > $@ && ! cmp -s $< $@
$(B)/keep_%.sx: keep.sx | $(B)
	sed 's/_LEAF/_$*/' $< > $@
$(B)/%.eln: $(B)/%.sx
	cd $(B) && $(VSPA_COMPILER) $(CFLAGS) -c $*.sx -o $*.eln
$(B)/call.eln: call.c | $(B)
	$(VSPA_COMPILER) $(CFLAGS) -O3 -Os -c $< -o $@
$(B)/w.lcf: $(LCF) | $(B)
	cp $< $@ && echo '_rattle_stack_limit = 2 * $(LIMIT);' >> $@
$(NAMES:%=$(B)/%.elf): $(B)/keep_copy_lines.eln
$(NAMES:%=$(B)/%.elf): $(B)/%.elf: $(B)/%.eln $(B)/call.eln $(B)/w.lcf
	$(VSPA_COMPILER) $(CFLAGS) -mem $(B)/w.lcf $(TLIB)/startup_au16_sp.eln $(filter %.eln,$^) $(TLIB)/libc_au16_sp.elb $(TLIB)/librt_au16_sp.elb -o $@
run: $(NAMES:%=$(B)/%.elf)
	python3 -I run.py $(B)

FORCE:
.PHONY: all run FORCE
.SECONDARY:
