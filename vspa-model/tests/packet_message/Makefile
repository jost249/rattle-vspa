# A Rattle program over three line kernels (docs/KERNEL_TO_PROGRAM.md): rattle/packet_message, where a packet begins. kernels/lag16 and then kernels/fir16 give how much the samples
# repeat after 16, and kernels/cmul_conj and then kernels/fir16 their energy. tests/program/check.mk has the targets.
PROGRAM := packet_message
KERNEL  := lag16
# without the conjugate
CHANGE  := s/S0conj, S0hlinecplx/S0hlinecplx/
include ../program/check.mk
