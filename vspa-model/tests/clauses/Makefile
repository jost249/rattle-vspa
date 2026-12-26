# Is a kernel's clause in Rattle the one that Lean proves of its machine code (docs/PROOFS.md, "The kernels' two texts")?
#   make -C tests/clauses ANTT=path of the antt binary          compares, and forged crates have to be refused
ROOT  := $(CURDIR)/../..
CRATE ?= $(ROOT)/rattle/c_kernels
NAMES ?= copy_kernel bitrev_kernel sum_lo2_kernel
# the kernels of kernels/ (LineKernels.lean), each in a crate rattle/kernel_NAME
LINES ?= cmul_conj dot_conj fir16 corr32 cmul_conj_sf fft64 fft32 fft16 fft128_1 fft128_2 fft128_3 cmul lag16 add_sf mul_sf sub_abs shuf96 shuf192 shuf192t rows3 mix3
# those of kernels/LongKernels.lean, whose check takes minutes the first time
LONG  ?= fir_any fft256_1 fft256_2 fft256_3 fft256_4
LAKE  ?= lake

check:
	$(if $(ANTT),,$(error check needs ANTT, the antt binary))
	cd $(ROOT) && $(LAKE) build VspaModel.Backend.ClauseText
	cd $(ROOT) && for name in $(NAMES); do \
	  $(LAKE) env python3 -I tests/clauses/clauses.py $(abspath $(CRATE)) $$name $(abspath $(ANTT)) neg || exit 1; done
	$(MAKE) -C $(ROOT)/kernels LAKE=$(LAKE)
	cd $(ROOT) && for name in $(LINES); do $(LAKE) env sh -c 'LEAN_PATH="$$LEAN_PATH:$(ROOT)/kernels/build" exec "$$@"' sh \
	  python3 -I tests/clauses/clauses.py rattle/kernel_$$name $${name}_kernel $(abspath $(ANTT)) neg own=LineKernels:LineKernels.crates || exit 1; done
	$(if $(LONG),$(MAKE) -C $(ROOT)/kernels long LAKE=$(LAKE))
	cd $(ROOT) && for name in $(LONG); do $(LAKE) env sh -c 'LEAN_PATH="$$LEAN_PATH:$(ROOT)/kernels/build" exec "$$@"' sh \
	  python3 -I tests/clauses/clauses.py rattle/kernel_$$name $${name}_kernel $(abspath $(ANTT)) neg own=LongKernels:LongKernels.crates || exit 1; done
	cd $(ROOT) && $(LAKE) env sh -c 'LEAN_PATH="$$LEAN_PATH:$(ROOT)/kernels/build" exec "$$@"' sh \
	  python3 -I tests/clauses/records.py $(abspath $(ANTT)) LineKernels:LineKernels.crates $(LINES)

.PHONY: check
-include fecu.mk
