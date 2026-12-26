# A Rattle program that calls a line kernel (docs/KERNEL_TO_PROGRAM.md): rattle/fir_message, 512 samples from the M4, filtered with 16 taps by kernels/fir16.
# tests/program/check.mk has the targets.
PROGRAM := fir_message
KERNEL  := fir16
# from the second line on the sums go on from the line before
CHANGE  := /set.loop 4, 1;/{n;s/rmad/rmac/;}
include ../program/check.mk
