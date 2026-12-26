# own_fft128_1 (README.md); the targets are in ../kernel.mk. `make text` writes fft128_1.sx anew
NAME   := fft128_1
MODULE := Fft128_1
NEEDS  := VspaModel.Backend.FftKernel
CSRC   := run.c
DEFS   := -DKERNEL=own_fft128_1 -DN=128 -DROUNDS=2 -DTABLE=3
RUN    := run.py
ARGS   := 128 1
BAD    := order table place
EDIT_order  := s/wr.fft3;/wr.fft2;/
EDIT_table  := s/ld.laddr \[a2\]-2;/ld.laddr [a2]-1;/
EDIT_place  := s/st.laddr \[a0\]+1;/st.laddr [a0]+2;/
include ../kernel.mk

text:
	$(PYTHON) gen.py 128 1 > fft128_1.sx

# all passes in one program, one behind the other
$(B)/chain.elf: chain.c $(wildcard ../fft128_*/fft128_*.sx)
	mkdir -p $(B) && for p in 1 2 3; do $(CC) -c ../fft128_$$p/fft128_$$p.sx -o $(B)/fft128_$$p.eln || exit 1; done
	$(CC) -O3 -Os -DN=128 -DTABLE=18 -c chain.c -o $(B)/chain.eln
	$(CC) -mem $(VSPA_TOOL)/etc/LA9310/lcf/la9310_sp.lcf $(TLIB)/startup_au16_sp.eln $(B)/chain.eln $(B)/fft128_1.eln $(B)/fft128_2.eln $(B)/fft128_3.eln $(TLIB)/libc_au16_sp.elb $(TLIB)/librt_au16_sp.elb -o $@
chain: $(B)/chain.elf
	$(PYTHON) run.py $< - - $(SEED) good 128 0
table:
	$(PYTHON) table.py 128 > fft128_table.h
# the tables here, in fft64 and in fft256_1 against the one that Lean has checked
words:
	cd $(ROOT) && $(LAKE) build VspaModel.Backend.FftError && $(LAKE) env lean --run kernels/fft128_1/Words.lean kernels/fft64/fft64_table.h kernels/fft128_1/fft128_table.h kernels/fft256_1/fft256_table.h
.PHONY: text chain table words
