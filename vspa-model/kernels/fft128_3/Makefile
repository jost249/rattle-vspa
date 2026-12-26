# own_fft128_3 (../fft128_1/README.md); the targets are in ../kernel.mk. `make text` writes fft128_3.sx anew
NAME   := fft128_3
MODULE := Fft128_3
NEEDS  := VspaModel.Backend.FftKernel
CSRC   := ../fft128_1/run.c
DEFS   := -DKERNEL=own_fft128_3 -DN=128 -DROUNDS=2 -DTABLE=18
RUN    := ../fft128_1/run.py
ARGS   := 128 3
BAD    := order table place
EDIT_order  := s/wr.fftn;/wr.fft4;/
EDIT_table  := s/ld.laddr \[a2\]-6;/ld.laddr [a2]-5;/
EDIT_place  := s/st.laddr \[a0\]+2;/st.laddr [a0]+3;/
include ../kernel.mk

text:
	$(PYTHON) ../fft128_1/gen.py 128 3 > fft128_3.sx
.PHONY: text
