# own_cmul_conj (README.md); the targets are in kernel.mk
NAME   := cmul_conj
MODULE := CmulConj
BAD    := plain half loop store
EDIT_plain := s/S0conj, S0hlinecplx/S0hlinecplx/
EDIT_half  := s/rS0, 0, 32;/rS0, 0, 0;/
EDIT_loop  := s/a2]+1; ld.normal R1; cmad;$$/a2]+1; ld.normal R1;/
EDIT_store := s/set.VRAptr rSt, 2/set.VRAptr rSt, 1/
include ../kernel.mk
