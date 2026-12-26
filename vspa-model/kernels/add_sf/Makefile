# own_add_sf (README.md); the targets are in kernel.mk
NAME   := add_sf
MODULE := AddSf
BAD    := prec one loop store
EDIT_prec := s/set.prec single, single, single, single, single/set.prec half_fixed, single, single, single, single/
EDIT_one := s/rS2, 192/rS2, 64/
EDIT_loop := s/wr.straight; loop_end;/loop_end;/
EDIT_store := s/rSt, 4/rSt, 3/
include ../kernel.mk
