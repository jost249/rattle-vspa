# own_shuf192t (../shuf96/README.md); the targets are in ../kernel.mk
NAME   := shuf192t
MODULE := Shuf192t
NEEDS  := VspaModel.Backend.PickKernel
CSRC   := ../shuf96/run.c
DEFS   := -DKERNEL=own_shuf192t
RUN    := ../shuf96/run.py
ARGS   := shuf192t
BAD    := half twist
EDIT_half := s/S1r2c_re0/S1r2c_im0/
EDIT_twist := s/add a2, 104;/add a2, 88;/
include ../kernel.mk
