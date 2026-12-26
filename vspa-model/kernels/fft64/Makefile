# own_fft64 (README.md); the targets are in ../kernel.mk. `make text` writes fft64.sx and fft64_table.h anew
NAME   := fft64
MODULE := Fft64
NEEDS  := VspaModel.Backend.FftKernel
RUN    := run.py
ARGS   := 64
BAD    := switch order table
EDIT_switch := s/set.creg 15, 0xB;/set.creg 15, 0xF;/
EDIT_order  := s/wr.fft3;/wr.fft2;/
EDIT_table  := s/ld.laddr \[a2\]-9;/ld.laddr [a2]-8;/
include ../kernel.mk

text:
	$(PYTHON) gen.py 64 > fft64.sx
	$(PYTHON) table.py > fft64_table.h
table:
	$(PYTHON) table.py check fft64_table.h
.PHONY: text table
