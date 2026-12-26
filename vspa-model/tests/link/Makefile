# Our linker (scripts/vspa_link.py): each field that it fills, and what it has to refuse. With VSPA_TOOL also a comparison with NXP's link, here and for each
# folder of IMAGES, one that tests/program made with NXP's tools.
LAKE   ?= lake
PYTHON ?= python3

all:
	cd ../.. && $(LAKE) build vspa-as
	$(PYTHON) -I check.py ../../.lake/build/bin/vspa-as build $(abspath $(IMAGES))

.PHONY: all
