# own_fft32 (../fft64/README.md); the targets are in ../kernel.mk. `make text` writes fft32.sx anew
NAME   := fft32
MODULE := Fft32
NEEDS  := VspaModel.Backend.FftKernel
CSRC   := ../fft64/run.c
DEFS   := -DKERNEL=own_fft32
RUN    := ../fft64/run.py
ARGS   := 32
BAD    := switch order table
EDIT_switch := s/set.creg 15, 0xB;/set.creg 15, 0xF;/
EDIT_order  := s/wr.fft3;/wr.fft2;/
EDIT_table  := s/ld.laddr \[a2\]-5;/ld.laddr [a2]-4;/
include ../kernel.mk

text:
	$(PYTHON) ../fft64/gen.py 32 > fft32.sx
.PHONY: text
