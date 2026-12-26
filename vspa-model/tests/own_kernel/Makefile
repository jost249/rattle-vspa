# A project's own proved kernel (docs/OWN_KERNELS.md): OwnLook.lean stands for the other project. The program is `twice` of
# ../direct with `own_look` in the place of the C kernel that it calls.
#   prog   the theorem for that program: accepted by Lean, and the file says that it ends at the packed code
#   full   the same with `own_fill` (OwnFill.lean), which is proved on its text: with the theorems on the whole machine
#   two    two kernels proved on their texts in one program (two/), one of which reads a table; and a list with one that has no text
#   message  an entry that gets a message and calls own_fill: from the wake-up to the done, and nobody else writes the reply
#   conds  the conditions on a kernel's call: proved where the address is known, premises of the theorems where they are listed
#   refused  what the check of a kernel's stores takes and what it refuses (Refused.lean)
#   neg    refused: no list, a list without the kernel, two kernels of one name, a name that is taken, something that is no list,
#          a source that is not the text of the proof, a condition on the call that fails, that is neither proved nor listed, or that does not exist
#   image  the programs above linked by our linker, with the table: compared with the texts, and images that have to be refused
#   run    own_fill and own_look on the simulator, called from C, and own_fill with a round more, which has to give wrong results (needs VSPA_TOOL and a simulator (tests/program/simulator.py))
# Needs the proofs built: `make -C ../translation build`.
LAKE ?= lake
ROOT := ../..
B    := build
T    := tests/own_kernel/$(B)
SYM  := 111 ∷ 119 ∷ 110 ∷ 95 ∷ 108 ∷ 111 ∷ 111 ∷ 107 ∷ []
PLACE := 0xf00,8320,0x2f80
SYMF := 111 ∷ 119 ∷ 110 ∷ 95 ∷ 102 ∷ 105 ∷ 108 ∷ 108 ∷ []
# what no computation settles for own_look in this program
OPEN := own_look:word,own_look:index,own_look:table
OPENF := own_fill:word
PROG := $(MAKE) -s -C ../translation prog MIR=$(CURDIR)/$(B)/mir ENTRY=twice KINDS=p LIMIT=0x1e00 CONTRACTS="app=nothing, this is a test" KERNELS_PATH=$(CURDIR)/$(B)

VSPA_TOOL     ?= /opt/VSPA_Tools_vbeta_14_00_781
VSPA_COMPILER := $(VSPA_TOOL)/bin/fsvspacc
export LD_LIBRARY_PATH := $(VSPA_TOOL)/lib:$(VSPA_TOOL)/library$(if $(LD_LIBRARY_PATH),:$(LD_LIBRARY_PATH))
ARCH   := -arch vspa2 -au_count 16 -core_type sp
CFLAGS := $(ARCH) -DVSPA2 -msgstyle gcc -env $(VSPA_TOOL)
TLIB   := $(VSPA_TOOL)/lib/vspa2
LCF    := $(VSPA_TOOL)/etc/LA9310/lcf/la9310_sp.lcf

all: prog full two message conds refused neg image

$(B)/%.olean: %.lean own_look.sx own_fill.sx mach_look.sx FORCE
	mkdir -p $(B)
	cd $(ROOT) && $(LAKE) env sh -c 'LEAN_PATH="$$LEAN_PATH:$(CURDIR)/$(B)" exec lean -o $(T)/$*.olean tests/own_kernel/$*.lean'
$(B)/Bad.olean $(B)/MachLook.olean: $(B)/OwnLook.olean
$(B)/Refused.olean: $(B)/OwnFill.olean
FORCE:

# the MIR of ../direct, with the declaration of pf_sum_lo2_sx renamed
mir: FORCE
	rm -rf $(B)/mir && mkdir -p $(B) && cp -r ../direct/mir $(B)/mir
	sed -i 's/pf_sum_lo2_sx/own_look/' $(B)/mir/foreign
	id=$$(sed -n 's/ own_look//p' $(B)/mir/foreign) && python3 -I rename.py $(B)/mir/$$id.foreign "$(SYM)"

prog: $(B)/OwnLook.olean mir
	$(PROG) KERNELS=OwnLook:OwnLook.kernels KERNEL_PREMISES=$(OPEN) PROGFILE=$(CURDIR)/$(B)/Prog.lean SX=$(CURDIR)/$(B)/prog.sx
	grep -q "There is NO theorem on" $(B)/Prog.lean && ! grep -q "prg_full" $(B)/Prog.lean

# the same with own_fill
full: $(B)/OwnFill.olean mirW
	$(PROG) MIR=$(CURDIR)/$(B)/mirW KERNELS=OwnFill:OwnFill.kernels KERNEL_PREMISES=$(OPENF) PROGFILE=$(CURDIR)/$(B)/Fill.lean SX=$(CURDIR)/$(B)/fill.sx
	grep -q "def prg_fullSource" $(B)/Fill.lean

# the entry with a message (tests/entry), its `run` replaced by the kernel: the reply's word is what own_fill returns
mirM: FORCE
	mkdir -p $(B)/mirM && cp ../entry/mir/* $(B)/mirM/ && cp ../direct/mir/$$(sed -n 's/ pf_sum_lo2_sx//p' ../direct/mir/foreign).foreign $(B)/mirM/99.foreign
	python3 -I rename.py $(B)/mirM/99.foreign "$(SYMF)"
	echo '99 own_fill' > $(B)/mirM/foreign
	grep -q 'M.function 3 \[\]' $(B)/mirM/1.mir && sed -i 's/M.function 3 \[\]/M.function 99 []/' $(B)/mirM/1.mir

# without ANTT: `translated.py` doesn't read an entry with a message, as in ../translation (`entry`), and `closed` speaks of that program only
message: $(B)/OwnFill.olean mirM
	$(PROG) MIR=$(CURDIR)/$(B)/mirM ENTRY=main KINDS=- PLACE=$(PLACE) CONTRACTS="app=nothing, this is a test" KERNELS=OwnFill:OwnFill.kernels PROGFILE=$(CURDIR)/$(B)/Message.lean SX=$(CURDIR)/$(B)/message.sx ANTT=
	grep -q "def prg_fullWake" $(B)/Message.lean && grep -q "def prg_replyOnly" $(B)/Message.lean && grep -q "def prg_closed" $(B)/Message.lean

# the conditions of a kernel at its calls: `twice` of ../direct calls own_fill two times with the pointer that C passes
mirW: FORCE
	mkdir -p $(B)/mirW && cp ../direct/mir/* $(B)/mirW/
	sed -i 's/pf_sum_lo2_sx/own_fill/' $(B)/mirW/foreign
	id=$$(sed -n 's/ own_fill//p' $(B)/mirW/foreign) && python3 -I rename.py $(B)/mirW/$$id.foreign "$(SYMF)"
ONES  := KERNELS=OwnFill:OwnFill.ones CONTRACTS="app=nothing, this is a test"
TWICE := MIR=$(CURDIR)/$(B)/mirW ENTRY=twice KINDS=p $(ONES)

# OwnFill.ones is own_fill for the buffer at 0xf00 only: the message is there
conds: $(B)/OwnFill.olean mirM mirW
	$(PROG) MIR=$(CURDIR)/$(B)/mirM ENTRY=main KINDS=- PLACE=$(PLACE) $(ONES) PROGFILE=$(CURDIR)/$(B)/One.lean ANTT=
	grep -q "Each condition that an own kernel has on its call is proved" $(B)/One.lean
	$(PROG) $(TWICE) KERNEL_PREMISES=own_fill:word,own_fill:buffer PROGFILE=$(CURDIR)/$(B)/Twice.lean SX=$(CURDIR)/$(B)/twice.sx
	grep -q "(own_fill_buffer : AtCalls Gd prgSrc prgSyms .own_fill. (fun vals _ => argN vals 0 = 3840)" $(B)/Twice.lean
	$(PROG) $(TWICE) STACK_CHECK=0 KERNEL_PREMISES=own_fill:word,own_fill:buffer PROGFILE=$(CURDIR)/$(B)/TwiceD.lean
	grep -q "def prg_fullDirectAt" $(B)/TwiceD.lean


# two kernels: own_look, which reads the table, and own_copy. two/mir is the specialized MIR of two/main.rt
TWO   := MIR=$(CURDIR)/two/mir ENTRY=two KINDS=ppp
OPENT := $(OPEN),own_copy:pre

two: $(B)/MachLook.olean
	$(PROG) $(TWO) KERNELS=MachLook:MachLook.kernels KERNEL_PREMISES=$(OPENT) PROGFILE=$(CURDIR)/$(B)/Two.lean SX=$(CURDIR)/$(B)/two.sx
	grep -q "def prg_fullSource" $(B)/Two.lean && grep -q "own_look_table" $(B)/Two.lean && ! grep -q "NO theorem" $(B)/Two.lean
	$(PROG) $(TWO) KERNELS=MachLook:MachLook.mixed KERNEL_PREMISES=$(OPENT) PROGFILE=$(CURDIR)/$(B)/Mixed.lean
	grep -q "There is NO theorem on" $(B)/Mixed.lean && ! grep -q "prg_full" $(B)/Mixed.lean

refused: $(B)/OwnFill.olean $(B)/Refused.olean

neg: $(B)/OwnLook.olean $(B)/Bad.olean $(B)/Refused.olean $(B)/MachLook.olean mir mirM mirW
	python3 -I neg.py $(CURDIR)/$(B)/neg.lean $(PROG)

# Images of our assembler and linker (scripts/vspa_link.py), no NXP tool. TAB: where the table lies, the constant `tabAt` of
# OwnLook.lean. _g_args is a buffer that C would pass.
AS := $(ROOT)/.lake/build/bin/vspa-as
LD := python3 -I $(ROOT)/scripts/vspa_link.py
TAB := 0x1000
LINK_OWN = $(LD) -o $@ -Map $@.map --define _rattle_stack_limit=15360 --define _g_panicked=0x1200 --define _g_args=0x1300 \
	$(if $(filter %/tab.o %/tab_other.o,$^),--tables $(TAB)$(COMMA)0x80) $(filter %.o,$^)
COMMA := ,

$(AS): FORCE
	cd $(ROOT) && $(LAKE) build vspa-as
%.o: %.sx $(AS)
	$(AS) -o $@ $<
$(B)/start_%.sx:
	mkdir -p $(B)
	printf '    .section .init, "ax", @progbits\n    .global _start\n_start:\n    jsr _%s;\n    nop;\n    nop;\n    done;\n    nop;\n    nop;\n' $* > $@
$(B)/panic.sx: $(ROOT)/tests/full/vspa/panic.sx FORCE
	cp $< $@
$(B)/copy.sx: $(ROOT)/runtime/pf_copy_sx.sx FORCE
	sed 's/pf_copy_sx/own_copy/g' $< > $@
$(B)/copy_other.sx: $(B)/copy.sx
	sed 's/set.VRAptr rSt, 2;/set.VRAptr rSt, 3;/' $< > $@ && ! cmp -s $< $@
$(B)/look.sx: mach_look.sx FORCE
	cp $< $@
$(B)/look_other.sx: mach_look.sx FORCE
	sed 's/add g0, g0, g0;/add g0, g0, g1;/' $< > $@ && ! cmp -s $< $@
# own_look of OwnLook.lean is another text
$(B)/olook.sx: own_look.sx FORCE
	cp $< $@
$(B)/olook_other.sx: own_look.sx FORCE
	sed 's/sl g0, g0, 1;/sl g0, g0, 2;/' $< > $@ && ! cmp -s $< $@
# the table, in the section that the linker puts where it is told
$(B)/tab.sx: own_tab.sx FORCE
	sed 's/\.section \.owntab, "aw"/.section .rattle_tables, "a"/' $< > $@ && ! cmp -s $< $@
$(B)/tab_other.sx: $(B)/tab.sx
	sed 's/\.word 15/.word 14/' $< > $@ && ! cmp -s $< $@
# own_fill, and one with a round more
$(B)/ofill.sx: own_fill.sx FORCE
	cp $< $@
$(B)/ofill_other.sx: own_fill.sx FORCE
	sed 's/set.loop 8, 2;/set.loop 9, 2;/' $< > $@ && ! cmp -s $< $@

# `twice` with own_look (prog.sx, of `prog`), `two` (two.sx, of `two`), `twice` with own_fill (twice.sx, of `conds`, and
# fill.sx, of `full`)
ONE := $(B)/start_twice.o $(B)/prog.o $(B)/panic.o
BOTH := $(B)/start_two.o $(B)/two.o $(B)/panic.o
$(B)/good.elf: $(ONE) $(B)/olook.o $(B)/tab.o
	$(LINK_OWN)
$(B)/moved.elf: TAB := 0x1040
$(B)/moved.elf: $(ONE) $(B)/olook.o $(B)/tab.o
	$(LINK_OWN)
$(B)/words.elf: $(ONE) $(B)/olook.o $(B)/tab_other.o
	$(LINK_OWN)
$(B)/other.elf: $(ONE) $(B)/olook_other.o $(B)/tab.o
	$(LINK_OWN)
$(B)/two.elf: $(BOTH) $(B)/look.o $(B)/copy.o $(B)/tab.o
	$(LINK_OWN)
$(B)/two_moved.elf: TAB := 0x1040
$(B)/two_moved.elf: $(BOTH) $(B)/look.o $(B)/copy.o $(B)/tab.o
	$(LINK_OWN)
$(B)/two_words.elf: $(BOTH) $(B)/look.o $(B)/copy.o $(B)/tab_other.o
	$(LINK_OWN)
$(B)/two_look.elf: $(BOTH) $(B)/look_other.o $(B)/copy.o $(B)/tab.o
	$(LINK_OWN)
$(B)/two_copy.elf: $(BOTH) $(B)/look.o $(B)/copy_other.o $(B)/tab.o
	$(LINK_OWN)
$(B)/twice.elf: $(B)/start_twice.o $(B)/twice.o $(B)/panic.o $(B)/ofill.o
	$(LINK_OWN)
$(B)/fill.elf: $(B)/start_twice.o $(B)/fill.o $(B)/panic.o $(B)/ofill.o
	$(LINK_OWN)
$(B)/fill_other.elf: $(B)/start_twice.o $(B)/fill.o $(B)/panic.o $(B)/ofill_other.o
	$(LINK_OWN)
ELFS := $(addprefix $(B)/,good.elf moved.elf words.elf other.elf two.elf two_moved.elf two_words.elf two_look.elf two_copy.elf twice.elf fill.elf fill_other.elf)

# the texts come from the targets before; the theorem for an image asks for the antt binary (ANTT) or for UNPROVED=1
image: prog full two conds
	$(MAKE) images
ONE_LOOK := KERNELS=OwnLook:OwnLook.kernels KERNEL_PREMISES=$(OPEN)
images: private PROG += $(if $(ANTT),,UNPROVED=1)
images: $(ELFS)
	$(PROG) $(ONE_LOOK) PROGFILE=$(CURDIR)/$(B)/Linked.lean ELF=$(CURDIR)/$(B)/good.elf
	$(PROG) $(ONE_LOOK) PROGFILE=$(CURDIR)/$(B)/Linked.lean ELF=$(CURDIR)/$(B)/good.elf BUFFERS=_g_args:32:4
	$(PROG) $(ONE_LOOK) PROGFILE=$(CURDIR)/$(B)/Linked.lean ELF=$(CURDIR)/$(B)/good.elf BUFFERS=_own_tab:16:4 > $(B)/size.log
	grep "NOT CHECKED that _own_tab has 16 bytes" $(B)/size.log
	$(PROG) $(TWO) KERNELS=MachLook:MachLook.kernels KERNEL_PREMISES=$(OPENT) PROGFILE=$(CURDIR)/$(B)/LinkedT.lean ELF=$(CURDIR)/$(B)/two.elf
	$(PROG) $(TWICE) KERNELS=OwnFill:OwnFill.kernels PROGFILE=$(CURDIR)/$(B)/LinkedW.lean ELF=$(CURDIR)/$(B)/twice.elf BUFFERS=_g_args:32:4
	grep -q "(prg_arg0 : cArgValS prg.kinds" $(B)/LinkedW.lean
	$(PROG) $(TWICE) KERNELS=OwnFill:OwnFill.kernels KERNEL_PREMISES=$(OPENF) PROGFILE=$(CURDIR)/$(B)/LinkedF.lean ELF=$(CURDIR)/$(B)/fill.elf
	python3 -I neg.py --image $(CURDIR)/$(B) $(PROG)

# The run on the ISS: NXP's compiler and linker (VSPA_TOOL).
# The linker's file with a place of its own for the table: TAB (bytes).
$(B)/%.lcf: FORCE
	mkdir -p $(B)
	echo '// tables: $(TAB),0x100' > $@.tables
	python3 -I ../translation/tables_lcf.py $(LCF) $@.tables $@
	sed -i 's/"\.rattle_tables"/.owntab/' $@
	echo '_rattle_stack_limit = 2 * 0x1e00;' >> $@
$(B)/good.lcf: TAB := 0x1000

$(B)/%.eln: $(B)/%.sx
	cd $(B) && $(VSPA_COMPILER) $(CFLAGS) -c $*.sx -o $*.eln
$(B)/tlook.sx: mach_look.sx FORCE
	cp $< $@
# the table, as own_tab.sx has it
$(B)/ntab.sx: own_tab.sx FORCE
	cp $< $@
LINK = $(VSPA_COMPILER) $(ARCH) -DVSPA2 -msgstyle gcc -env $(VSPA_TOOL) -mem $(filter %.lcf,$^) $(TLIB)/startup_au16_sp.eln $(filter %.eln,$^) \
	$(TLIB)/libc_au16_sp.elb $(TLIB)/librt_au16_sp.elb -o $@

$(B)/run.eln: run.c FORCE
	mkdir -p $(B)
	$(VSPA_COMPILER) $(CFLAGS) -O3 -Os -c $< -o $@
$(B)/run.elf: $(B)/run.eln $(B)/ofill.eln $(B)/tlook.eln $(B)/ntab.eln $(B)/good.lcf
	$(LINK)
$(B)/run_other.elf: $(B)/run.eln $(B)/ofill_other.eln $(B)/tlook.eln $(B)/ntab.eln $(B)/good.lcf
	$(LINK)
run: $(B)/run.elf $(B)/run_other.elf
	python3 run.py $^

.PHONY: all mir mirM mirW conds prog full two message refused image images run neg FORCE
.PRECIOUS: $(B)/%.eln $(B)/%.sx $(B)/%.lcf $(B)/%.o
