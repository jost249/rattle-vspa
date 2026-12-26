# own_lag16 (README.md); the targets are in kernel.mk
NAME   := lag16
MODULE := Lag16
BAD    := plain lag half loop store
EDIT_plain := s/S0conj, S0hlinecplx/S0hlinecplx/
EDIT_lag   := s/rS1, 96; set/rS1, 64; set/
EDIT_half  := s/rS0, 0, 32;/rS0, 0, 0;/
EDIT_loop  := s/st.laddr [[]a0]+1; cmad;/st.laddr [a0]+1;/
EDIT_store := s/set.VRAptr rSt, 2/set.VRAptr rSt, 1/
include ../kernel.mk
