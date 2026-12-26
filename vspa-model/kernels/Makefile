#   make run-own                  each kernel compared with its reference values, without NXP's tools
# The kernels of this folder for a program: their compiled modules in build/, with LineKernels.lean, which names them for Rattle. Then
#   make -C tests/translation prog … KERNELS=LineKernels:LineKernels.kernels KERNELS_PATH=…/kernels/build
#   make crate NAME=cmul_conj     rattle/kernel_cmul_conj for Rattle's `apply1`, `apply2` or `apply3`: the declaration, from the description
LAKE ?= lake
B    := $(CURDIR)/build
LEANP = $(LAKE) env sh -c 'LEAN_PATH="$$LEAN_PATH:$(B)" exec lean "$$@"' sh
MODULES := cmul_conj/CmulConj dot_conj/DotConj fir16/Fir16 corr32/Corr32 cmul_conj_sf/CmulConjSf fft64/Fft64 cmul/Cmul lag16/Lag16 add_sf/AddSf mul_sf/MulSf sub_abs/SubAbs fft32/Fft32 fft16/Fft16 fft128_1/Fft128_1 fft128_2/Fft128_2 fft128_3/Fft128_3 shuf96/Shuf96 shuf192/Shuf192 shuf192t/Shuf192t mix3/Mix3 rows3/Rows3
# Kernels whose check takes minutes, each with a Makefile of its own for it. They are in LongKernels.lean.
LONG := fir_any/FirAny fft256_1/Fft256_1 fft256_2/Fft256_2 fft256_3/Fft256_3 fft256_4/Fft256_4
# What they import of the library: lean itself takes an old olean without a word.
USED := $(shell sed -n 's/^import \(VspaModel\..*\)/\1/p' $(MODULES:%=%.lean) Interleaver.lean | sort -u)

all:
	mkdir -p $(B)
	cd .. && $(LAKE) build VspaModel.Backend.LineCrate $(USED)
	cd .. && for m in $(MODULES); do $(LEANP) -o $(B)/$${m#*/}.olean kernels/$$m.lean || exit 1; done
	cd .. && $(LEANP) -o $(B)/LineKernels.olean kernels/LineKernels.lean
	cd .. && $(LEANP) -o $(B)/Interleaver.olean kernels/Interleaver.lean

# A kernel of LONG is checked again only if its files or the library have changed.
long: all $(patsubst %,$(B)/%.checked,$(notdir $(LONG)))
	cd .. && $(LEANP) -o $(B)/LongKernels.olean kernels/LongKernels.lean

LIBRARY := ../.lake/build/lib/lean/VspaModel/Backend
$(B)/FirAny.checked: all $(filter-out fir_any/build,$(wildcard fir_any/*))
	cd .. && $(LAKE) build VspaModel.Backend.FirCount
	if ! [ $@ -nt $(LIBRARY)/FirCount.olean ] || ! cat fir_any/*.lean fir_any/*.sx fir_any/*.py | cmp -s - $@; then \
	  $(MAKE) -C fir_any prove && cp fir_any/build/*.olean $(B)/ && cat fir_any/*.lean fir_any/*.sx fir_any/*.py > $@; fi
$(B)/Fft256_%.checked: all
	cd .. && $(LAKE) build VspaModel.Backend.FftKernel
	if ! [ $@ -nt $(LIBRARY)/FftKernel.olean ] || ! cat fft256_$*/*.lean fft256_$*/*.sx | cmp -s - $@; then \
	  $(MAKE) -C fft256_$* prove && cp fft256_$*/build/*.olean $(B)/ && cat fft256_$*/*.lean fft256_$*/*.sx > $@; fi

# The files beside src/lib.rt that change with the name only are copied from kernel_cmul_conj, those of a kernel with a second count from kernel_fir_any, with one input from kernel_shuf96, with three from kernel_mix3. specs/Formula.antt is the kernel's function, printed from its formula. specs/Lib.antt is
# written once, with that function; an author may put another one there and prove `NAME_is`.
CRATE := ../rattle/kernel_$(NAME)
LIST := $(if $(filter $(NAME),$(patsubst %/,%,$(dir $(LONG)))),LongKernels,LineKernels)
crate: $(if $(filter LongKernels,$(LIST)),long,all)
	$(if $(NAME),,$(error crate needs NAME))
	mkdir -p $(CRATE)/src $(CRATE)/proofs $(CRATE)/specs
	cd .. && $(LEANP) --run tests/clauses/Print.lean --crate $(NAME) $(LIST):$(LIST).crates > $(B)/lib.rt
	cd .. && $(LEANP) --run tests/clauses/Print.lean --specs $(NAME) $(LIST):$(LIST).crates > $(B)/Formula.antt
	cp $(B)/lib.rt $(CRATE)/src/lib.rt
	cp $(B)/Formula.antt $(CRATE)/specs/Formula.antt
	$(if $(filter cmul_conj fir_any shuf96 mix3,$(NAME)),,type=$$(sed -n 's/^pub struct \([A-Za-z0-9]*\).*;/\1/p' $(CRATE)/src/lib.rt) && test -n "$$type" && for f in BUILD.bazel proofs/Lib.antt proofs/Kept.antt proofs/Runs.antt; do if grep -q '<const T: u32>' $(CRATE)/src/lib.rt; then from=../rattle/kernel_fir_any; elif grep -q '::Kernel1;' $(CRATE)/src/lib.rt; then from=../rattle/kernel_shuf96; elif grep -q '::Kernel3;' $(CRATE)/src/lib.rt; then from=../rattle/kernel_mix3; else from=../rattle/kernel_cmul_conj; fi; sed 's/cmul_conj\|fir_any\|shuf96\|mix3/$(NAME)/g; s/CmulConj\|FirAny\|Shuf96\|Mix3/'$$type'/g' $$from/$$f > $(CRATE)/$$f || exit 1; done)
	test -e $(CRATE)/specs/Lib.antt || printf '%s\n' 'pub mod Formula' 'pub from Rattle.kernel_$(NAME).specs.Formula use $(NAME), $(NAME)_long' "pub from Rattle.line_kernels.specs use Bytes, $$(grep -om1 'LinesReq[13]\?' $(CRATE)/src/lib.rt), Share, lent_at, words_at" > $(CRATE)/specs/Lib.antt

# Every kernel on fastsim, without NXP's tools (own.mk)
run-own:
	for d in $(patsubst %/Makefile,%,$(wildcard */Makefile)); do $(MAKE) -C $$d run-own || exit 1; done

.PHONY: all long crate run-own
