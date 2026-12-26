# A Rattle program with two line kernels (docs/FFT.md): rattle/ofdm_message, four OFDM symbols from the M4, transformed by kernels/fft64 and multiplied with a reference by
# kernels/cmul_conj_sf. tests/program/check.mk has the targets.
PROGRAM := ofdm_message
KERNEL  := fft64
# two lines of the spectrum exchanged
CHANGE  := s/set.VRAptr rSt, 1;/set.VRAptr rSt, 2;/
include ../program/check.mk
