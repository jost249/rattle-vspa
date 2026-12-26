# A Rattle `main` that gets a message from the M4 (docs/STARTUP.md, docs/BACKEND.md) on the simulator: only
# generated code, no C. main.sx is the program of the theorem, stub.sx the start and wake-up stub with `rattle_complete` and `rattle_panic`;
# `make -C ../translation entry` makes both from mir/ and compares.
VSPA_TOOL     ?= /opt/VSPA_Tools_vbeta_14_00_781
VSPA_COMPILER := $(VSPA_TOOL)/bin/fsvspacc
export LD_LIBRARY_PATH := $(VSPA_TOOL)/lib:$(VSPA_TOOL)/library$(if $(LD_LIBRARY_PATH),:$(LD_LIBRARY_PATH))
CFLAGS := -arch vspa2 -au_count 16 -core_type sp -DVSPA2 -msgstyle gcc -env $(VSPA_TOOL)
LCF := $(VSPA_TOOL)/etc/LA9310/lcf/la9310_sp.lcf
B := build

test: $(B)/entry.elf $(B)/order.elf $(B)/panic.elf
	python3 run.py $(B)

# A generated file is written again only when its text changes, and compared each time: the date of a copied folder says nothing.
PUT = { cmp -s $@.new $@ || cp $@.new $@; }
FORCE:
$(B)/main.sx: main.sx FORCE | $(B)
	cp $< $@.new && $(PUT)
$(B)/entry.sx: stub.sx FORCE | $(B)
	cp $< $@.new && $(PUT)
# negative control: `answer` first
$(B)/order.sx: stub.sx FORCE | $(B)
	sed '/st \[a0+0\], g2/s/a0+0\], g2/a0+4], g0/; t; /st \[a0+4\], g0/s/a0+4\], g0/a0+0], g2/' $< > $@.new && ! cmp -s $< $@.new && $(PUT)
# the panic path: the stub calls `rattle_panic` in the place of `main`
$(B)/panic.sx: stub.sx FORCE | $(B)
	sed 's/jsr _main;/jsr _rattle_panic;/' $< > $@.new && ! cmp -s $< $@.new && $(PUT)
$(B)/%.eln: $(B)/%.sx
	cd $(B) && $(VSPA_COMPILER) $(CFLAGS) -c $*.sx -o $*.eln
$(B)/w.lcf: $(LCF) | $(B)
	cp $< $@ && echo '_rattle_stack = __stack; _rattle_stack_limit = 0x3c00;' >> $@
$(B)/%.elf: $(B)/%.eln $(B)/main.eln $(B)/w.lcf
	cd $(B) && $(VSPA_COMPILER) $(CFLAGS) -nostartup-files -Xlnk "-Map $*.map" -mem w.lcf $*.eln main.eln -o $*.elf
$(B):
	mkdir -p $@
clean:
	rm -rf $(B)
.PHONY: test clean FORCE
.PRECIOUS: $(B)/%.eln $(B)/%.sx
