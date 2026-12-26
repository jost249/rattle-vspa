# own_fft128_2 (../fft128_1/README.md); the targets are in ../kernel.mk. `make text` writes fft128_2.sx anew
NAME   := fft128_2
MODULE := Fft128_2
NEEDS  := VspaModel.Backend.FftKernel
CSRC   := ../fft128_1/run.c
DEFS   := -DKERNEL=own_fft128_2 -DN=128 -DROUNDS=2 -DTABLE=6
RUN    := ../fft128_1/run.py
ARGS   := 128 2
BAD    := order table place
EDIT_order  := s/wr.fftn;/wr.fft4;/
EDIT_table  := s/ld.laddr \[a2\]-2;/ld.laddr [a2]-1;/
EDIT_place  := s/st.laddr \[a0\]+1;/st.laddr [a0]+2;/
include ../kernel.mk

text:
	$(PYTHON) ../fft128_1/gen.py 128 2 > fft128_2.sx
.PHONY: text
