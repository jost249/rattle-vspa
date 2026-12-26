# own_dot_conj (README.md); the targets are in kernel.mk
NAME   := dot_conj
MODULE := DotConj
BAD    := plain range loop clear
EDIT_plain := s/S0conj, S0hlinecplx/S0hlinecplx/
EDIT_range := s/rS0, 0, 96;/rS0, 0, 32;/
EDIT_loop  := s/ld.normal R1; rd S0; rd S1; cmac;$$/ld.normal R1; rd S0; rd S1;/
EDIT_clear := s/rd S0; clr.au;$$/rd S0;/
include ../kernel.mk
