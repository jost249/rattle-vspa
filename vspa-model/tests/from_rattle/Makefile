# The commands of docs/FROM_RATTLE.md, run from the page's own text (page.py), so that the page stays true.
#
#   make           every step whose tools are here; a missing tool is named and its steps are skipped.
#                  Without `antt` ($ANTT) the MIR in mir/ is taken in the place of steps 1 and 2, and the image's theorem is made with UNPROVED=1.
#   make strict    the same, and a skipped step is a failure
#   make short     from mir/ on: the Lean steps, the link and the simulator
#   make update    all steps, and the MIR of step 2 goes to mir/
#   make text      only: does the page have the files and steps this test knows
#   make clean     removes what a run left (rattle/my, rattle/my_kernels, work)
all:
	python3 -I page.py
strict short update text clean:
	python3 -I page.py --$@
.PHONY: all strict short update text clean
