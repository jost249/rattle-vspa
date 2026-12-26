# own_sub_abs (README.md); the targets are in kernel.mk
NAME   := sub_abs
MODULE := SubAbs
BAD    := abs sign swap loop store
EDIT_abs := s/S0chs, S0abs/S0chs, S0straight/
EDIT_sign := s/S0chs, S0abs/S0abs/
EDIT_swap := s/rS2, 64/rS2, 0/
EDIT_loop := s/wr.straight; loop_end;/loop_end;/
EDIT_store := s/rSt, 2/rSt, 1/
include ../kernel.mk
