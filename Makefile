PUBLISH ?= math-publish
READERS ?= nate-publish
.PHONY: all paper readers verify hexagon arxiv release plan clean

all: paper verify

paper hexagon:
	$(PUBLISH) build hexagon

readers:
	$(READERS) check
	$(READERS) build
	$(READERS) verify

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
	python3 paper/anc/families.py
	python3 paper/anc/amplify.py

verify release: check

.PHONY: palomar
palomar:
	$(PUBLISH) palomar check
