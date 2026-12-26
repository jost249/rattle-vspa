# A Rattle program over the Fourier transform of 128 samples (docs/FFT.md): rattle/spectrum_message, one call of `fft128`, which runs kernels/fft128_1 to fft128_3 one behind the other.
# tests/program/check.mk has the targets.
PROGRAM := spectrum_message
KERNEL  := fft128_2
# the second pass puts its results in the order of another stage
CHANGE  := s/wr.fftn;/wr.fft4;/
include ../program/check.mk
