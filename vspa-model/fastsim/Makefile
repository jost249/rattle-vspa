# SPDX-License-Identifier: Apache-2.0
#   make check       without any NXP tool: whether translation and run work on this machine (bench/own.py), and the message
#                    programs of ../tests whose images are there. Two or three minutes
PYTHON ?= python3

check:
	@$(PYTHON) -I bench/own.py || { [ $$? = 77 ] && echo "nothing was tested here"; }

.PHONY: check
