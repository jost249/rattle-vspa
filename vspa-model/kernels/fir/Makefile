# Filters with T real taps (README.md). gen.py writes text and Lean file of a length into build/T; the names are own_fir_tapsT, FirTapsT.
#   make T=24 prove check run    one length; the targets are those of ../kernel.mk
#   make lengths                 the same for all of LENGTHS
T       ?= 16
LENGTHS ?= 8 11 16 24 32 33
LAKE    ?= lake
PYTHON  ?= python3
SEED    ?= 1
ROOT := ../..
B    := build/$(T)
BIN  := $(CURDIR)/$(ROOT)/.lake/build/bin
NAME := fir_taps$(T)
K    := $(B)/$(NAME)

VSPA_TOOL     ?= /opt/VSPA_Tools_vbeta_14_00_781
export LD_LIBRARY_PATH := $(VSPA_TOOL)/lib:$(VSPA_TOOL)/library$(if $(LD_LIBRARY_PATH),:$(LD_LIBRARY_PATH))
CC   := $(VSPA_TOOL)/bin/fsvspacc -arch vspa2 -au_count 16 -core_type sp -DVSPA2 -msgstyle gcc -env $(VSPA_TOOL)
TLIB := $(VSPA_TOOL)/lib/vspa2

# changed texts that have to give wrong words: a tap too many, no first tap, one window for both lines
BAD := taps start window
EDIT_taps   := s/\(set.VRArange1 rS0, 448\), .*;/\1, $(shell expr 448 + $(T));/
EDIT_start  := s/rmad;/rmac;/
EDIT_window := s/set.VRAptr rS1, 128;/set.VRAptr rS1, 0;/

all: prove check

$(K).sx: gen.py
	mkdir -p $(B) && $(PYTHON) gen.py $(T) $(B)

prove: $(K).sx
	cd $(ROOT) && $(LAKE) build VspaModel.Backend.FirKernel && $(LAKE) env lean -o $(CURDIR)/$(B)/FirTaps$(T).olean kernels/fir/$(B)/FirTaps$(T).lean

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

# Lean has to refuse the changed texts, and the right one as a filter with a tap less
refuse: prove $(BAD:%=$(B)/%.sx)
	cd $(ROOT) && $(PYTHON) kernels/fir/refuse.py $(T) kernels/fir/$(B) $(LAKE) env lean

# with 16 taps the formula is the one of ../fir16
same:
	$(MAKE) -C ../fir16 prove
	cd $(ROOT) && LEAN_PATH=$$($(LAKE) env printenv LEAN_PATH):$(CURDIR)/../fir16/build lean kernels/fir/Same.lean

lengths: same
	for t in $(LENGTHS); do $(MAKE) T=$$t prove refuse check run || exit 1; done

.PHONY: all prove refuse same check run lengths
CSRC := run.c
DEFS := -DKERNEL=own_$(NAME)
RUN  := run.py
ARGS := $(T)
OWN_GOOD := $(NAME)
TEXT := $(K).sx
include ../own.mk
.NOTPARALLEL:
.SECONDARY:
