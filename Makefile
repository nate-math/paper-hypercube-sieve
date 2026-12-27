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
