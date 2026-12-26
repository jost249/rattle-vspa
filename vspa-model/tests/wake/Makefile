# The start and wake-up stub (docs/STARTUP.md) on the simulator: an image without NXP's startup code, woken again and again, and two
# negative controls. wake.sx is generated; `make -C ../translation wake` compares it with the stub of the theorem.
VSPA_TOOL     ?= /opt/VSPA_Tools_vbeta_14_00_781
VSPA_COMPILER := $(VSPA_TOOL)/bin/fsvspacc
export LD_LIBRARY_PATH := $(VSPA_TOOL)/lib:$(VSPA_TOOL)/library$(if $(LD_LIBRARY_PATH),:$(LD_LIBRARY_PATH))
CFLAGS := -arch vspa2 -au_count 16 -core_type sp -DVSPA2 -O3 -Os -opt=noalias_by_type -ansi off --keep -mvcpu -msgstyle gcc \
    -env $(VSPA_TOOL) -isystem $(VSPA_TOOL)/include
LCF := $(VSPA_TOOL)/etc/LA9310/lcf/la9310_sp.lcf
B := build

test: $(B)/wake.elf $(B)/nosp.elf $(B)/nogo.elf
	python3 run.py $(B)
	python3 sleep.py $(B)
	python3 -I sleep_calls.py $(B)

$(B)/wake.sx: wake.sx | $(B)
	cp $< $@
$(B)/nosp.sx: wake.sx | $(B)
	sed '/mv g0, _rattle_stack/d; s/mv sp, g0/nop/' $< > $@ && ! cmp -s $< $@
$(B)/nogo.sx: wake.sx | $(B)
	sed '/mv g0, 1;/d; /mvip/d' $< > $@ && ! cmp -s $< $@
$(B)/body.c $(B)/work.sx: $(B)/%: % | $(B)
	cp $< $@
$(B)/%.eln: $(B)/%.sx
	cd $(B) && $(VSPA_COMPILER) $(CFLAGS) -c $*.sx -o $*.eln
$(B)/body.eln: $(B)/body.c
	cd $(B) && $(VSPA_COMPILER) $(CFLAGS) -c body.c -o body.eln
$(B)/w.lcf: $(LCF) | $(B)
	cp $< $@ && echo '_rattle_stack = __stack;' >> $@
$(B)/%.elf: $(B)/%.eln $(B)/body.eln $(B)/work.eln $(B)/w.lcf
	cd $(B) && $(VSPA_COMPILER) $(CFLAGS) -nostartup-files -Xlnk "-Map $*.map" -mem w.lcf $*.eln body.eln work.eln \
	    $(VSPA_TOOL)/lib/vspa2/librt_au16_sp.elb -o $*.elf
$(B):
	mkdir -p $@
clean:
	rm -rf $(B)
.PHONY: test clean
.PRECIOUS: $(B)/%.eln $(B)/%.sx
