# own_fft256_4 (../fft128_1/README.md); the targets are in ../kernel.mk. `make text` writes fft256_4.sx anew
NAME   := fft256_4
MODULE := Fft256_4
NEEDS  := VspaModel.Backend.FftKernel
CSRC   := ../fft128_1/run.c
DEFS   := -DKERNEL=own_fft256_4 -DN=256 -DROUNDS=1 -DTABLE=34
RUN    := ../fft128_1/run.py
ARGS   := 256 4
BAD    := order table place
EDIT_order  := s/wr.fftn;/wr.fft4;/
EDIT_table  := s/ld.laddr \[a2\]-1;/ld.laddr [a2]+0;/
EDIT_place  := s/st.laddr \[a0\]+4;/st.laddr [a0]+5;/
include ../kernel.mk

text:
	$(PYTHON) ../fft128_1/gen.py 256 4 > fft256_4.sx
.PHONY: text
