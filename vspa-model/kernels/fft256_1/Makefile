# own_fft256_1 (../fft128_1/README.md); the targets are in ../kernel.mk. `make text` writes fft256_1.sx anew
NAME   := fft256_1
MODULE := Fft256_1
NEEDS  := VspaModel.Backend.FftKernel
CSRC   := ../fft128_1/run.c
DEFS   := -DKERNEL=own_fft256_1 -DN=256 -DROUNDS=2 -DTABLE=2
RUN    := ../fft128_1/run.py
ARGS   := 256 1
BAD    := order table place
EDIT_order  := s/wr.fft2;/wr.fft1;/
EDIT_table  := s/ld.laddr \[a2\]-1;/ld.laddr [a2]+0;/
EDIT_place  := s/st.laddr \[a0\]+1;/st.laddr [a0]+2;/
include ../kernel.mk

text:
	$(PYTHON) ../fft128_1/gen.py 256 1 > fft256_1.sx

# all passes in one program, one behind the other
$(B)/chain.elf: ../fft128_1/chain.c $(wildcard ../fft256_*/fft256_*.sx)
	mkdir -p $(B) && for p in 1 2 3 4; do $(CC) -c ../fft256_$$p/fft256_$$p.sx -o $(B)/fft256_$$p.eln || exit 1; done
	$(CC) -O3 -Os -DN=256 -DTABLE=34 -c ../fft128_1/chain.c -o $(B)/chain.eln
	$(CC) -mem $(VSPA_TOOL)/etc/LA9310/lcf/la9310_sp.lcf $(TLIB)/startup_au16_sp.eln $(B)/chain.eln $(B)/fft256_1.eln $(B)/fft256_2.eln $(B)/fft256_3.eln $(B)/fft256_4.eln $(TLIB)/libc_au16_sp.elb $(TLIB)/librt_au16_sp.elb -o $@
chain: $(B)/chain.elf
	$(PYTHON) ../fft128_1/run.py $< - - $(SEED) good 256 0
table:
	$(PYTHON) ../fft128_1/table.py 256 > fft256_table.h
.PHONY: text chain table
