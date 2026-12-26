# The code in a linked image is the text of the theorem (docs/PROOFS.md, "The linked file"). The images are made with our assembler
# and linker (scripts/vspa_link.py), no NXP tool; `prog … ELF=` encodes the texts itself and compares every word.
#   call   a routine that C calls (mir/lines), which calls a kernel and rattle_panic, behind a start of its own (six words)
#   entry  the program that gets a message (tests/entry), stub included
#   neg    images that have to be refused, each for its own reason (neg.py), and the untouched one, which has to pass
# Needs the proofs built: `make -C ../translation build`.
LAKE   ?= lake
PYTHON ?= python3
ROOT   := ../..
B      := build
T      := tests/image/$(B)
AS     := $(ROOT)/.lake/build/bin/vspa-as
LD     := $(PYTHON) -I $(ROOT)/scripts/vspa_link.py
# in half-words: 0x200 bytes below the end of the stack in the chip's memory, 0x3e00 bytes. The same for tests/entry
LIMIT  := 0x1e00
# a limit behind the start of the stack (half-word 0x1000), too near to it for the routine, which needs 2599
SHORT  := 0x1900
PROG   := cd $(ROOT) && $(LAKE) env lean --run tests/translation/ProgFile.lean
CALL   := tests/translation/mir/lines line_calls ii
PLACE  := $(shell sed -n 's/^ENTRY_PLACE := //p' ../translation/Makefile)
# $(call link,LIMIT,PANICKED,more options). __stack (bytes): below the stub's, as `line_calls` needs more than is left there
link = $(LD) -o $@ -Map $@.map --define _rattle_stack_limit=$$((2 * $(1))) --define _g_panicked=$(2) --define __stack=0x2000 $(3) $(filter %.eln,$^)

all: call entry neg

$(B):
	mkdir -p $@
FORCE:
$(AS): FORCE
	cd $(ROOT) && $(LAKE) build vspa-as
%.eln: %.sx $(AS)
	$(AS) -o $@ $<
$(B)/frame.sx: FORCE | $(B)
	$(PROG) $(CALL) $(LIMIT) $(T)/frame.lean --sx=$(T)/frame.sx
# the same text for a limit that is too near the start of the stack
$(B)/short.sx: FORCE | $(B)
	$(PROG) $(CALL) $(SHORT) $(T)/short.lean --sx=$(T)/short.sx
$(B)/start.sx: | $(B)
	printf '    .section .init, "ax", @progbits\n    .global _start\n_start:\n    jsr _line_calls;\n    nop;\n    nop;\n    done;\n    nop;\n    nop;\n' > $@
$(B)/copy.sx: $(ROOT)/runtime/pf_copy_sx.sx FORCE | $(B)
	cp $< $@
$(B)/copy_other.sx: $(ROOT)/runtime/pf_copy_sx.sx other.py FORCE | $(B)
	$(PYTHON) -I other.py $< $@
$(B)/panic.sx: $(ROOT)/tests/full/vspa/panic.sx FORCE | $(B)
	cp $< $@
$(B)/panic_other.sx: $(ROOT)/tests/full/vspa/panic.sx FORCE | $(B)
	sed 's/st _g_panicked, 1;/st _g_panicked, 2;/' $< > $@ && ! cmp -s $< $@
# loaded data beyond the data memory: a word in the section that the linker puts where --tables says
$(B)/far.sx: | $(B)
	printf '    .section .rattle_tables, "a", @progbits\n    .align 4\n    .word 1\n' > $@

OBJ := $(B)/start.eln $(B)/frame.eln $(B)/copy.eln $(B)/panic.eln
$(B)/call.elf: $(OBJ)
	$(call link,$(LIMIT),0x1000)
$(B)/call_far_panicked.elf: $(OBJ)
	$(call link,$(LIMIT),0x8000)
$(B)/call_far_stack.elf: $(OBJ)
	$(call link,$(LIMIT),0x1000,--define __stack=0x8000)
$(B)/call_far_data.elf: $(OBJ) $(B)/far.eln
	$(call link,$(LIMIT),0x1000,--tables $(FAR))
FAR := 0x8000,0x80
$(B)/call_panic.elf: $(B)/start.eln $(B)/frame.eln $(B)/copy.eln $(B)/panic_other.eln
	$(call link,$(LIMIT),0x1000)
$(B)/call_kernel.elf: $(B)/start.eln $(B)/frame.eln $(B)/copy_other.eln $(B)/panic.eln
	$(call link,$(LIMIT),0x1000)
$(B)/call_short.elf: $(B)/start.eln $(B)/short.eln $(B)/copy.eln $(B)/panic.eln
	$(call link,$(SHORT),0x1000)

call: $(B)/call.elf
	$(PROG) $(CALL) $(LIMIT) $(T)/call.lean $(T)/frame.sx line_calls --elf=$(T)/call.elf --elf-flips
	cd $(ROOT) && $(LAKE) env lean $(T)/call.lean

$(B)/main.sx: ../entry/main.sx FORCE | $(B)
	cp $< $@
$(B)/stub.sx: ../entry/stub.sx FORCE | $(B)
	cp $< $@
$(B)/entry.elf: $(B)/stub.eln $(B)/main.eln
	$(call link,$(LIMIT),0x1000)
entry: $(B)/entry.elf
	$(PROG) tests/entry/mir main - $(LIMIT) $(T)/entry.lean tests/entry/main.sx main --place=$(PLACE) "--contracts-proved=app=tests/target/message" \
	  --elf=$(T)/entry.elf --elf-flips

NEG := $(addprefix $(B)/call,.elf _far_panicked.elf _far_stack.elf _far_data.elf _panic.elf _kernel.elf _short.elf)
neg: $(NEG)
	$(PYTHON) -I neg.py $(LIMIT) $(SHORT)

clean:
	rm -rf $(B)
.PHONY: all call entry neg clean FORCE
