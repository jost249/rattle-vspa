# own_mul_sf (README.md); the targets are in kernel.mk
NAME   := mul_sf
MODULE := MulSf
BAD    := prec one loop store
EDIT_prec := s/set.prec single, single, single, single, single/set.prec half_fixed, single, single, single, single/
EDIT_one := s/rS1, 192/rS1, 64/
EDIT_loop := s/wr.straight; loop_end;/loop_end;/
EDIT_store := s/rSt, 4/rSt, 3/
include ../kernel.mk
