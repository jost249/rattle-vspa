# A filter with t real taps, t at run time (README.md). The targets are those of ../kernel.mk; Lean checks the text once for each t, in six files of build/, JOBS at a time (3.5 GB each).
NAME   := fir_any
MODULE := FirAny
JOBS   ?= 2

# changed texts that have to give wrong words: a tap too many, no first tap, one window for both lines
BAD := taps start window
EDIT_taps   := s/add g1, -12;/add g1, -11;/
EDIT_start  := s/rmad;/rmac;/
EDIT_window := s/set.VRAptr rS1, 128;/set.VRAptr rS1, 0;/

all: prove check
prove: runs
include ../kernel.mk

PARTS := 0 1 2 3 4 5
export LEAN_PATH := $(CURDIR)/$(B)

runs: runs.py
	mkdir -p $(B) && $(PYTHON) runs.py $(B)
	cd $(ROOT) && $(LAKE) build VspaModel.Backend.FirCount && $(LAKE) env lean -o $(CURDIR)/$(B)/FirAnyText.olean kernels/$(NAME)/FirAnyText.lean
	cd $(ROOT) && echo $(PARTS) | xargs -n 1 -P $(JOBS) sh -c '$(LAKE) env lean -o $(CURDIR)/$(B)/FirAnyRuns$$0.olean kernels/$(NAME)/$(B)/FirAnyRuns$$0.lean'

# Lean has to refuse the changed texts, and a tap less or more in the formula
refuse: $(BAD:%=$(B)/%.sx)
	cd $(ROOT) && $(LAKE) build VspaModel.Backend.FirCount && $(PYTHON) kernels/$(NAME)/refuse.py kernels/$(NAME)/$(B) $(LAKE) env lean

.PHONY: runs refuse
