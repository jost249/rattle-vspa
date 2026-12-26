# A program that gets a message, with two tables in its image: rattle/table_message (docs/BACKEND.md). NOT COVERED BY THE PROOF, so only with UNPROVED=1.
# mir/ is the specialized MIR that //compiler/cli/dump gives for it.
#   make       the image and messages on the simulator, and the refusal without UNPROVED=1. Needs VSPA_TOOL, a simulator (tests/program/simulator.py) and python with numpy
PYTHON ?= python3
B      := build
IMAGE  := $(MAKE) -s -C ../program PROGRAM=table_message MIR=$(CURDIR)/mir

all:
	$(IMAGE) UNPROVED=1 B=$(CURDIR)/$(B)
	$(PYTHON) run.py $(B)/image.elf $$(cat $(B)/place)
	if said=$$($(MAKE) -s -C ../translation prog MIR=$(CURDIR)/mir ENTRY=main KINDS=- LIMIT=0x1e00 PLACE=$$(cat $(B)/place) PROGFILE=$(CURDIR)/$(B)/refused.lean KERNELS=LineKernels:LineKernels.kernels KERNELS_PATH=../../kernels/build CONTRACTS="app=none line_kernels=none kernel_dot_conj=none, a test" 2>&1); then echo "NOT REFUSED"; exit 1; else echo "$$said" | grep "REFUSED: tables: not covered by the proof"; fi

.PHONY: all
