# For the test of one program: PROGRAM, KERNEL and CHANGE (a sed script that changes the kernel's text). The folder has run.py, and mir/ with mir.from, which
# `make take` writes.
#   make           the image and the theorem about it, and messages on the simulator. Then the same with the changed kernel, which has to be refused and to give wrong
#                  words, and with changed MIR (FORGED, by forge.py), which has to be refused
#   make take      writes mir/ anew from the source. After a change of the program: `make` refuses an old mir/ (source.py)
#   make mir       whether mir/ is what the source gives; the new one is in build/anew/mir. Needs the program //compiler/cli/dump of rattle/ and the program's
#                  verdict, as `make take` does: set BAZEL=bazel, or DUMP and AXIOMS
# Without ANTT, the path of the antt binary, the images are made with UNPROVED=1. Needs a simulator (simulator.py here)
# and python with numpy; NXP's tools only if VSPA_TOOL names them.
PYTHON ?= python3
ROOT   := ../..
B      := build
SX     := $(ROOT)/kernels/$(KERNEL)/$(KERNEL).sx
IMAGE  := $(MAKE) -s -C ../program PROGRAM=$(PROGRAM) $(if $(BAZEL),BAZEL=$(BAZEL)) $(if $(ANTT),ANTT=$(abspath $(ANTT)),UNPROVED=1)

# status 77: the simulator can't run this program (simulator.py); that is no pass
SKIP   = || { [ $$? = 77 ] && echo $@ >> $(B)/skipped; }

all: good changed forged
	@if [ -s $(B)/skipped ]; then echo "$(PROGRAM): the images are checked; SKIPPED on the simulator: $$(tr '\n' ' ' < $(B)/skipped)"; else echo "$(PROGRAM): passed"; fi

same:
	@$(PYTHON) -I ../program/source.py $(PROGRAM) mir

good: same
	$(IMAGE) MIR=$(CURDIR)/mir B=$(CURDIR)/$(B)/good
	rm -f $(B)/skipped
	$(PYTHON) run.py $(B)/good/image.elf $$(cat $(B)/good/place) $(SKIP)

changed: good
	mkdir -p $(B)/kernel
	sed '$(CHANGE)' $(SX) > $(B)/kernel/changed.sx && ! cmp -s $(SX) $(B)/kernel/changed.sx
	if $(IMAGE) MIR=$(CURDIR)/mir B=$(CURDIR)/$(B)/changed KERNEL_SX=$(CURDIR)/$(B)/kernel > $(B)/changed.log 2>&1; then echo "NOT REFUSED: the image with the changed kernel"; exit 1; fi
	grep "is not the image of this program: _own_$(KERNEL):" $(B)/changed.log | cut -c1-250 | grep .
	$(PYTHON) run.py $(B)/changed/image.elf $$(cat $(B)/good/place) bad $(SKIP)

forged:
	for w in $(FORGED); do $(PYTHON) forge.py mir $(B)/$$w $$w || exit 1; \
	  if $(IMAGE) MIR=$(CURDIR)/$(B)/$$w B=$(CURDIR)/$(B)/forged > $(B)/$$w.log 2>&1; then echo "NOT REFUSED: $$w"; exit 1; fi; \
	  grep -m1 "^main: .*receive" $(B)/$$w.log | sed "s/^/refused, $$w: /" | cut -c1-200 | grep . || exit 1; done

take:
	$(IMAGE) B=$(CURDIR)/$(B)/anew MIR=
	rm -rf mir && cp -r $(B)/anew/mir mir
	$(PYTHON) -I ../program/source.py $(PROGRAM) mir write

mir:
	$(IMAGE) B=$(CURDIR)/$(B)/anew MIR=
	diff -r mir $(B)/anew/mir && echo "mir/ is what the source gives"

.PHONY: all same good changed forged take mir
