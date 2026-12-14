.PHONY: all check pdf lean

all: check pdf lean

check:
	python3 scripts/reproduce.py check

pdf:
	python3 scripts/reproduce.py pdf

lean:
	lake build
	lake env lean scripts/Audit.lean
