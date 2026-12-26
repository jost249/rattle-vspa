# own_cmul_conj_sf (README.md); the targets are in kernel.mk
NAME   := cmul_conj_sf
MODULE := CmulConjSf
BAD    := plain half loop store
EDIT_plain := s/S0conj, S0hlinecplx/S0hlinecplx/
EDIT_half  := s/rV, 32;/rV, 0;/
EDIT_loop  := s/ld.normal R1; cmad; loop_end/ld.normal R1; loop_end/
EDIT_store := s/st.laddr \[a0\]+1; ld.normal R1; cmad;/st.laddr [a0]+1; cmad; ld.normal R0;/
include ../kernel.mk
