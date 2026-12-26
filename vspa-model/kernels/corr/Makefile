# Correlation with T complex values (README.md). gen.py writes text and Lean file of a length into build/T; the names are own_corrT, CorrT.
#   make T=24 prove check run    one length; the targets are those of ../kernel.mk
#   make lengths                 the same for all of LENGTHS
T       ?= 16
LENGTHS ?= 8 9 16 24 31 32
LAKE    ?= lake
PYTHON  ?= python3
SEED    ?= 1
ROOT := ../..
B    := build/$(T)
BIN  := $(CURDIR)/$(ROOT)/.lake/build/bin
NAME := corr$(T)
K    := $(B)/$(NAME)

VSPA_TOOL     ?= /opt/VSPA_Tools_vbeta_14_00_781
export LD_LIBRARY_PATH := $(VSPA_TOOL)/lib:$(VSPA_TOOL)/library$(if $(LD_LIBRARY_PATH),:$(LD_LIBRARY_PATH))
CC   := $(VSPA_TOOL)/bin/fsvspacc -arch vspa2 -au_count 16 -core_type sp -DVSPA2 -msgstyle gcc -env $(VSPA_TOOL)
TLIB := $(VSPA_TOOL)/lib/vspa2

# changed texts that have to give wrong words: a value too many, no first value, one window for both halves
BAD := taps start window
EDIT_taps   := s/\(set.VRArange1 rS0, 448\), .*;/\1, $(shell expr 448 + 2 \* $(T));/
EDIT_start  := s/cmad/cmac/
EDIT_window := s/set.VRAptr rS1, 160;/set.VRAptr rS1, 32;/

all: prove check

$(K).sx: gen.py
	mkdir -p $(B) && $(PYTHON) gen.py $(T) $(B)

prove: $(K).sx
	cd $(ROOT) && $(LAKE) build VspaModel.Backend.CorrKernel && $(LAKE) env lean -o $(CURDIR)/$(B)/Corr$(T).olean kernels/corr/$(B)/Corr$(T).lean

check: $(K).sx
	cd $(ROOT) && $(LAKE) build vspa-check
	$(BIN)/vspa-check --strict $(K).sx

$(BAD:%=$(B)/%.sx): $(B)/%.sx: $(K).sx
	sed '$(EDIT_$*)' $< > $@ && ! cmp -s $< $@

$(B)/%.elf: $(B)/%.sx run.c
	cd $(B) && $(CC) -c $*.sx -o $*.eln && $(CC) -O3 -Os -DKERNEL=own_$(NAME) -c ../../run.c -o run.eln
	$(CC) -mem $(VSPA_TOOL)/etc/LA9310/lcf/la9310_sp.lcf $(TLIB)/startup_au16_sp.eln $(B)/run.eln $(B)/$*.eln $(TLIB)/libc_au16_sp.elb $(TLIB)/librt_au16_sp.elb -o $@

run: $(K).elf $(BAD:%=$(B)/%.elf)
	cd $(ROOT) && $(LAKE) build vspa-run
	$(PYTHON) run.py $(K).elf $(BIN)/vspa-run $(K).sx $(SEED) good $(T)
	for t in $(BAD); do echo "$$t"; $(PYTHON) run.py $(B)/$$t.elf $(BIN)/vspa-run $(K).sx $(SEED) bad $(T) || exit 1; done

# Lean has to refuse the changed texts, and the right one as a correlation with a value less
refuse: prove $(BAD:%=$(B)/%.sx)
	cd $(ROOT) && $(PYTHON) kernels/corr/refuse.py $(T) kernels/corr/$(B) $(LAKE) env lean

lengths:
	for t in $(LENGTHS); do $(MAKE) T=$$t prove refuse check run || exit 1; done

.PHONY: all prove refuse check run lengths
CSRC := run.c
DEFS := -DKERNEL=own_$(NAME)
RUN  := run.py
ARGS := $(T)
OWN_GOOD := $(NAME)
TEXT := $(K).sx
include ../own.mk
.NOTPARALLEL:
.SECONDARY:
