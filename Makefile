PUBLISH ?= math-publish
.PHONY: all paper verify hexagon arxiv release plan clean

all: paper verify

paper hexagon:
	$(PUBLISH) build hexagon

verify:
	$(PUBLISH) verify

arxiv:
	$(PUBLISH) build arxiv

release:
	$(PUBLISH) release

plan:
	$(PUBLISH) hexagon plan

clean:
	rm -rf build

.PHONY: cache check
cache:
	cd lean && lake exe cache get $$(awk '/^(public )?import Mathlib\./ {print $$NF}' Paper/*.lean | sort -u)

check:
	python3 -c 'import sys; sys.exit(0 if __debug__ else "Enable assertions")'
	python3 paper/anc/first_hit.py
	python3 paper/anc/identities.py
	python3 paper/anc/check_sieve_harmonics.py

verify release: check
