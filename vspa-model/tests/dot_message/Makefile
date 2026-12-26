# A Rattle program that calls a line kernel (docs/KERNEL_TO_PROGRAM.md): rattle/dot_message, the sum of conj(a[i]) * b[i] over 512 values from the M4, by kernels/dot_conj.
# tests/program/check.mk has the targets.
PROGRAM := dot_message
KERNEL  := dot_conj
# the sums of the lower half of a line, twice
CHANGE  := s/rS0, 0, 96;/rS0, 0, 32;/
include ../program/check.mk
