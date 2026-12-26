# own_shuf192 (../shuf96/README.md); the targets are in ../kernel.mk
NAME   := shuf192
MODULE := Shuf192
NEEDS  := VspaModel.Backend.PickKernel
CSRC   := ../shuf96/run.c
DEFS   := -DKERNEL=own_shuf192
RUN    := ../shuf96/run.py
ARGS   := shuf192
BAD    := half order
EDIT_half := s/S1r2c_re0/S1r2c_im0/
EDIT_order := s/ld.normal R0/ld.normal R1/
include ../kernel.mk
