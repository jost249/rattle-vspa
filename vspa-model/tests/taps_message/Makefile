# A Rattle program that calls a line kernel with a second count (docs/KERNEL_TO_PROGRAM.md): rattle/taps_message, 512 samples from the M4, filtered with 25 taps by
# kernels/fir_any. tests/program/check.mk has the targets.
PROGRAM := taps_message
KERNEL  := fir_any
# a tap too many
CHANGE  := s/add g1, -12;/add g1, -11;/
include ../program/check.mk
