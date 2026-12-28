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
	bash lean/cache.sh

check:
	python3 -c 'import sys; sys.exit(0 if __debug__ else "Enable assertions")'
	python3 paper/anc/first_hit.py
	python3 paper/anc/identities.py
	python3 paper/anc/check_sieve_harmonics.py
	python3 paper/anc/profile.py
	python3 paper/anc/products.py
	python3 paper/anc/coprime.py
	python3 paper/anc/charlier.py
	python3 paper/anc/records.py
	python3 paper/anc/families.py
	python3 paper/anc/amplify.py

verify release: check
