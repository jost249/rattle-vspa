# own_cmul (README.md); the targets are in kernel.mk
NAME   := cmul
MODULE := Cmul
BAD    := conj half loop store
EDIT_conj := s/S0hlinecplx/S0conj, S0hlinecplx/
EDIT_half  := s/rS0, 0, 32;/rS0, 0, 0;/
EDIT_loop  := s/a2]+1; ld.normal R1; cmad;$$/a2]+1; ld.normal R1;/
EDIT_store := s/set.VRAptr rSt, 2/set.VRAptr rSt, 1/
include ../kernel.mk
