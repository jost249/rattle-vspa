# `make run-own`: what `make run` does, without NXP's tools. The kernel's text is assembled by vspa-as and linked by scripts/vspa_link.py with a program that
# start.py writes from the same C file, and the same script runs it on fastsim (or the simulator that VSPA_SIM names) and on the Lean machine: the same inputs,
# the same reference values, and the changed texts have to give wrong words. Needs a C compiler and preprocessor (HOSTCC) and python with numpy.
# Set before the include, beside what kernel.mk explains: OWN_GOOD, the name of the good text in $(B), and TEXT, the text itself.
HOSTCC ?= gcc
OWN    := $(B)/own
OWN_AS := $(BIN)/vspa-as

own-tools:
	cd $(ROOT) && $(LAKE) build vspa-as vspa-run

$(OWN)/run_c.o: $(CSRC) ../start.py | own-tools
	mkdir -p $(OWN)
	CC="$(HOSTCC)" $(PYTHON) -I ../start.py $(CSRC) $(DEFS) > $(OWN)/run_c.sx
	$(OWN_AS) -o $@ $(OWN)/run_c.sx

$(OWN)/%.elf: $(B)/%.sx $(OWN)/run_c.o $(ROOT)/scripts/vspa_link.py | own-tools
	$(OWN_AS) -o $(OWN)/$*.o $<
	$(PYTHON) -I $(ROOT)/scripts/vspa_link.py -o $@ $(OWN)/run_c.o $(OWN)/$*.o

# status 77: the simulator can't run the program, or this computer the simulator. For the good text the test is then skipped, which is no pass. A changed
# text may use a value that nothing wrote, where fastsim stops: the last line names it, and it does not count as one that gives wrong words.
run-own: $(patsubst %,$(OWN)/%.elf,$(OWN_GOOD) $(BAD))
	@one() { s=0; CC="$(HOSTCC)" $(PYTHON) $(RUN) $(OWN)/$$1.elf $(BIN)/vspa-run $(TEXT) $(SEED) $$2 $(ARGS) || s=$$?; }; \
	one $(OWN_GOOD) good; \
	if [ $$s = 77 ]; then echo "$(NAME): SKIPPED on the simulator"; exit 0; elif [ $$s != 0 ]; then exit 1; fi; \
	n=0; not=; for t in $(BAD); do echo "$$t"; one $$t bad; \
	  if [ $$s = 77 ]; then not="$$not $$t"; elif [ $$s != 0 ]; then exit 1; else n=$$((n + 1)); fi; done; \
	if [ $$n = 0 ]; then echo "$(NAME): no changed text gave wrong words"; exit 1; fi; \
	echo "$(NAME): passed; $$n of $(words $(BAD)) changed texts give wrong words$${not:+, the simulator stops in:$$not}"

.PHONY: own-tools run-own
