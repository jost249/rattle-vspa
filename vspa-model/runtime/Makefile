# The backend's runtime library (docs/BACKEND.md 11.17). The linker takes a member only where a
# program names its symbol, so a program that needs none of them stays as it is. A program that
# links the kernel itself (from its own object) keeps that one.
VSPA_TOOL ?= /opt/VSPA_Tools_vbeta_14_00_781
VSPA_AS   ?= ../.lake/build/bin/vspa-as
BUILD     ?= build
export LD_LIBRARY_PATH := $(VSPA_TOOL)/lib:$(VSPA_TOOL)/library$(if $(LD_LIBRARY_PATH),:$(LD_LIBRARY_PATH))

MEMBERS := pf_copy_sx pf_copybits_sx

$(BUILD)/librattle_rt.elb: $(MEMBERS:%=$(BUILD)/rt_%.eln)
	rm -f $@ && $(VSPA_TOOL)/bin/vspa-ar -rc $@ $^

$(BUILD)/rt_%.eln: %.sx
	mkdir -p $(BUILD) && $(VSPA_AS) -o $@ $<
