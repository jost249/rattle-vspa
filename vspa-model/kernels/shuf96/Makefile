# own_shuf96 (README.md); the targets are in ../kernel.mk. `make text` writes the texts of all five kernels anew, `make chain` runs the chains on the simulator against the order of the standard
NAME   := shuf96
MODULE := Shuf96
NEEDS  := VspaModel.Backend.PickKernel
ARGS   := shuf96
BAD    := half order mask
EDIT_half := s/S1r2c_re0/S1r2c_im0/
EDIT_order := s/ld.normal R3/ld.normal R6/
EDIT_mask := s/set.VRAptr rS0, 64;/set.VRAptr rS0, 0;/
include ../kernel.mk

text:
	for n in shuf96 shuf192 shuf192t rows3 mix3; do $(PYTHON) gen.py $$n > ../$$n/$$n.sx || exit 1; done
# The five texts and chain.c in one program; with one shuffle left out the simulator has to find wrong places
FIVE := shuf96 shuf192 shuf192t mix3 rows3
chain:
	mkdir -p $(B) && for n in $(FIVE); do cp ../$$n/$$n.sx $(B)/five_$$n.sx && (cd $(B) && $(CC) -c five_$$n.sx -o five_$$n.eln) || exit 1; done
	for d in chain ONE_LESS; do (cd $(B) && $(CC) -O3 -Os -D$$d -c ../chain.c -o $$d.eln) && \
	  $(CC) -mem $(VSPA_TOOL)/etc/LA9310/lcf/la9310_sp.lcf $(TLIB)/startup_au16_sp.eln $(B)/$$d.eln $(FIVE:%=$(B)/five_%.eln) $(TLIB)/libc_au16_sp.elb $(TLIB)/librt_au16_sp.elb -o $(B)/$$d.elf || exit 1; done
	$(PYTHON) chain.py $(B)/chain.elf $(SEED)
	$(PYTHON) chain.py $(B)/ONE_LESS.elf $(SEED) 2>&1 | grep "^WRONG"
.PHONY: text chain
