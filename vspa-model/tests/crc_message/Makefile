# The second example of docs/FROM_RATTLE.md, `crc32` of rattle/crc_message, from its MIR (../translation/mir/crc) to the simulator.
#   make          the theorem, the image, the theorem for the linked image, and 260 checksums against zlib; an image with one
#                 wrong result has to be reported
#   make cycles   what a call takes, against the same algorithm in C (crc.c). MIR=folder takes other MIR (rattle/measured/check.sh
#                 makes specialized MIR, with CONTRACTS="app=proof crc_message=proof"), C_ELN=file a crc.c compiled by another compiler
# Needs the Lean toolchain, NXP's tools ($VSPA_TOOL) and the simulator (tests/program/simulator.py).
VSPA_TOOL     ?= /opt/VSPA_Tools_vbeta_14_00_781
VSPA_COMPILER := $(VSPA_TOOL)/bin/fsvspacc
CLIB   := $(VSPA_TOOL)/lib:$(VSPA_TOOL)/library$(if $(LD_LIBRARY_PATH),:$(LD_LIBRARY_PATH))
CFLAGS := -arch vspa2 -au_count 16 -core_type sp -DVSPA2 -O3 -Os -opt=noalias_by_type -ansi off -mvcpu -msgstyle gcc \
	-env $(VSPA_TOOL) -isystem $(VSPA_TOOL)/include
CC     := LD_LIBRARY_PATH=$(CLIB) $(VSPA_COMPILER)
TLIB   := $(VSPA_TOOL)/lib/vspa2
LAKE   ?= lake
ROOT   := ../..
B      := $(CURDIR)/build
MIR    ?= $(CURDIR)/../translation/mir/crc
PROG   = $(MAKE) -C ../translation prog MIR=$(abspath $(MIR)) ENTRY=crc32 KINDS=pi CONTRACTS="$(CONTRACTS)"
# The theorem for an image asks for the antt binary (ANTT) or for UNPROVED=1.
IMAGE  = $(PROG) $(if $(ANTT),,UNPROVED=1)
WRONG  := 100

test: image
	$(IMAGE) PROGFILE=$(B)/Linked.lean PACKED=$(B)/crc32.sx NAME=crc32 MAP=$(B)/crc.map ELF=$(B)/crc.elf BUFFERS=_message:256:4
	for b in _message:256:4096 _message:260:4 _message:8192:4 _g_panicked:4:4 __stack:4:4 _nowhere:4:4 _message:256:4,_copy:256:4; do \
	  if $(IMAGE) PROGFILE=$(B)/Neg.lean PACKED=$(B)/crc32.sx NAME=crc32 MAP=$(B)/crc.map ELF=$(B)/crc.elf BUFFERS=$$b > $(B)/neg.log 2>&1; \
	  then echo "$$b: NOT REFUSED"; exit 1; fi; grep "buffers: " $(B)/neg.log || { cat $(B)/neg.log; exit 1; }; done
	python3 -I sim.py $(B)/crc.elf
	$(CC) $(CFLAGS) -DWRONG=$(WRONG) -c main.c -o $(B)/wrong.eln
	$(call link,wrong,wrong)
	python3 -I sim.py $(B)/wrong.elf --wrong $(WRONG)

cycles: image
	python3 -I sim.py $(B)/crc.elf --cycles

link = $(CC) $(CFLAGS) -Xlnk "-Map $(B)/$(1).map" -mem $(B)/fw.lcf $(TLIB)/startup_au16_sp.eln $(B)/$(2).eln $(B)/c.eln $(B)/crc32.eln \
	$(TLIB)/libc_au16_sp.elb $(TLIB)/librt_au16_sp.elb -o $(B)/$(1).elf

# Made anew each time: the MIR and the compiler decide what comes out, and no date says that.
image:
	mkdir -p $(B)
	$(PROG) LIMIT=0x1e00 PROGFILE=$(B)/Prog.lean SX=$(B)/crc32.sx
	cd $(ROOT) && $(LAKE) exe vspa-as -o $(B)/crc32.eln $(B)/crc32.sx
	cp $(VSPA_TOOL)/etc/LA9310/lcf/la9310_sp.lcf $(B)/fw.lcf
	echo '_rattle_stack_limit = __stack + StackSize - 0x200;' >> $(B)/fw.lcf
	$(CC) $(CFLAGS) -c main.c -o $(B)/main.eln
	$(if $(C_ELN),cp $(C_ELN) $(B)/c.eln,$(CC) $(CFLAGS) -c crc.c -o $(B)/c.eln)
	$(call link,crc,main)

clean:
	rm -rf $(CURDIR)/build
.PHONY: test cycles image clean
