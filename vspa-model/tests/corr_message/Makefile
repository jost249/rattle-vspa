# A Rattle program that calls a line kernel (docs/KERNEL_TO_PROGRAM.md): rattle/corr_message, how well a sequence of 32 complex values fits at each of 512 places, by
# kernels/corr32. tests/program/check.mk has the targets.
PROGRAM := corr_message
KERNEL  := corr32
# one window for both halves of a line
CHANGE  := s/set.VRAptr rS1, 160;/set.VRAptr rS1, 32;/
include ../program/check.mk
