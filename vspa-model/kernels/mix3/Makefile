# own_mix3 (../shuf96/README.md); the targets are in ../kernel.mk
NAME   := mix3
MODULE := Mix3
NEEDS  := VspaModel.Backend.PickKernel
CSRC   := ../shuf96/run.c
DEFS   := -DKERNEL=own_mix3 -DTHREE
RUN    := ../shuf96/run.py
ARGS   := mix3
BAD    := mask input
EDIT_mask := s/S0chs, S0straight/S0straight/
EDIT_input := s/ld.normal R4/ld.normal R3/
include ../kernel.mk
