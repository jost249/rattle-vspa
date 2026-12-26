# own_rows3 (../shuf96/README.md); the targets are in ../kernel.mk
NAME   := rows3
MODULE := Rows3
NEEDS  := VspaModel.Backend.PickKernel
CSRC   := ../shuf96/run.c
DEFS   := -DKERNEL=own_rows3
RUN    := ../shuf96/run.py
ARGS   := rows3
BAD    := start mask
EDIT_start := s/add a2, 112;/add a2, 48;/
EDIT_mask := s/set.VRAincr rS0, 64;/set.VRAincr rS0, 0;/
include ../kernel.mk
