# own_fft16 (../fft64/README.md); the targets are in ../kernel.mk. `make text` writes fft16.sx anew
NAME   := fft16
MODULE := Fft16
NEEDS  := VspaModel.Backend.FftKernel
CSRC   := ../fft64/run.c
DEFS   := -DKERNEL=own_fft16
RUN    := ../fft64/run.py
ARGS   := 16
BAD    := start order table
EDIT_start  := s/set.VRAptr rS0, 16;/set.VRAptr rS0, 48;/
EDIT_order  := s/wr.fft3;/wr.fft2;/
EDIT_table  := s/ld.laddr \[a2\]-3;/ld.laddr [a2]-2;/
include ../kernel.mk

text:
	$(PYTHON) ../fft64/gen.py 16 > fft16.sx
.PHONY: text
