# own_fir16 (README.md); the targets are in kernel.mk
NAME   := fir16
MODULE := Fir16
BAD    := turn taps start window
EDIT_turn   := s/^\(    rd S0; rd S1; ror; rmac; loop_begin; loop_end;\)$$/    rd S0; rd S1; rmac; loop_begin; loop_end;/
EDIT_taps   := s/set.loop 4, 1;/set.loop 3, 1;/
EDIT_start  := s/ror; rmad;$$/ror; rmac;/
EDIT_window := s/ld.normal R0; rmac;/rmac;/
include ../kernel.mk
