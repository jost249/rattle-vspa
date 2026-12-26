# What the kernels have in common. A Makefile sets NAME (NAME.sx), MODULE (MODULE.lean) and BAD, the names of changed texts,
# gives a sed script for each of them as EDIT_<name>, and includes this file.
#   prove  Lean accepts MODULE.lean: the check of the text and the contract. The compiled module is in build/, for KERNELS_PATH
#   check  vspa-check --strict, without a warning
#   run    against the simulator and the Lean machine, and the changed texts, which have to give wrong words (needs VSPA_TOOL and python with numpy)
#   run-own  the same without NXP's tools (own.mk)
LAKE   ?= lake
PYTHON ?= python3
SEED   ?= 1
# The C program of `run` and its flags, the script, and what that gets behind `good` or `bad`
CSRC   ?= run.c
DEFS   ?=
RUN    ?= run.py
ARGS   ?=
# What the Lean file imports
NEEDS  ?= VspaModel.Backend.Formula
ROOT := ../..
B    := build
BIN  := $(CURDIR)/$(ROOT)/.lake/build/bin

VSPA_TOOL     ?= /opt/VSPA_Tools_vbeta_14_00_781
VSPA_COMPILER := $(VSPA_TOOL)/bin/fsvspacc
export LD_LIBRARY_PATH := $(VSPA_TOOL)/lib:$(VSPA_TOOL)/library$(if $(LD_LIBRARY_PATH),:$(LD_LIBRARY_PATH))
ARCH := -arch vspa2 -au_count 16 -core_type sp
CC   := $(VSPA_COMPILER) $(ARCH) -DVSPA2 -msgstyle gcc -env $(VSPA_TOOL)
TLIB := $(VSPA_TOOL)/lib/vspa2

all: prove check

prove:
	mkdir -p $(B)
	cd $(ROOT) && $(LAKE) build $(NEEDS) && $(LAKE) env lean -o $(CURDIR)/$(B)/$(MODULE).olean kernels/$(NAME)/$(MODULE).lean

check:
	cd $(ROOT) && $(LAKE) build vspa-check
	$(BIN)/vspa-check --strict $(NAME).sx

$(B)/%.elf: $(B)/%.sx $(CSRC)
	cd $(B) && $(CC) -c $*.sx -o $*.eln && $(CC) -O3 -Os $(DEFS) -c ../$(CSRC) -o run.eln
	$(CC) -mem $(VSPA_TOOL)/etc/LA9310/lcf/la9310_sp.lcf $(TLIB)/startup_au16_sp.eln $(B)/run.eln $(B)/$*.eln $(TLIB)/libc_au16_sp.elb $(TLIB)/librt_au16_sp.elb -o $@

$(B)/good.sx: $(NAME).sx
	mkdir -p $(B) && cp $< $@
$(BAD:%=$(B)/%.sx): $(B)/%.sx: $(NAME).sx
	mkdir -p $(B) && sed '$(EDIT_$*)' $< > $@ && ! cmp -s $< $@

run: $(patsubst %,$(B)/%.elf,good $(BAD))
	cd $(ROOT) && $(LAKE) build vspa-run
	$(PYTHON) $(RUN) $(B)/good.elf $(BIN)/vspa-run $(NAME).sx $(SEED) good $(ARGS)
	for t in $(BAD); do echo "$$t"; $(PYTHON) $(RUN) $(B)/$$t.elf $(BIN)/vspa-run $(NAME).sx $(SEED) bad $(ARGS) || exit 1; done

.PHONY: all prove check run
OWN_GOOD := good
TEXT := $(NAME).sx
include ../own.mk
.NOTPARALLEL:
.SECONDARY:
