# own_fft256_2 (../fft128_1/README.md); the targets are in ../kernel.mk. `make text` writes fft256_2.sx anew
NAME   := fft256_2
MODULE := Fft256_2
NEEDS  := VspaModel.Backend.FftKernel
CSRC   := ../fft128_1/run.c
DEFS   := -DKERNEL=own_fft256_2 -DN=256 -DROUNDS=2 -DTABLE=4
RUN    := ../fft128_1/run.py
ARGS   := 256 2
BAD    := order table place
EDIT_order  := s/wr.fft4;/wr.fft3;/
EDIT_table  := s/ld.laddr \[a2\]-1;/ld.laddr [a2]+0;/
EDIT_place  := s/st.laddr \[a0\]+1;/st.laddr [a0]+2;/
include ../kernel.mk

text:
	$(PYTHON) ../fft128_1/gen.py 256 2 > fft256_2.sx
.PHONY: text
