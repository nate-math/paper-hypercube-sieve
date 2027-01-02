# The hypercube sieve for systems of congruences

**Nathan M. Nichols** · Working manuscript

For each modulus at most $Y$, forbid any set of residue classes. Let $p$ be the periodic proportion hit, and let $p_I$ be the proportion hit on any $X$ consecutive integers. Put $2\le Y\le X$, $\rho=\log X/\log Y$. If each modulus has at most $r$ distinct prime factors and $H_r=\sum_{j\le r}1/j$, the manuscript proves

$$|p_I-p|\ll p\exp(-0.148\rho)\qquad(\rho\ge C H_r^2).$$

The error is relative to the hits and additive for the survivors. There is a [sharper exponent](paper/sections/encoding.tex) at each fixed rank. For moduli divisible by at most two distinct primes we can use 0.215. The paper gives the precise range of simultaneous savings of all fixed powers of $Y$. For bounded $r$, the worst absolute error tends to zero exactly when $Y=X^{o(1)}$. Sufficiency for unrestricted moduli at this last scale remains open. We show that it would suffice to [rule out discrepancy arbitrarily close to one at a single fixed power](paper/sections/amplification.tex). Such a gap would already yield a relative hit error of order $1/\rho$.

The hypothesis on $r$ can also be replaced by a bound on the [VC dimension](paper/sections/families.tex) of the prime-power divisibility patterns. This covers products of arbitrarily long consecutive prime blocks, and extends to groups of tests whose weighted overlap is controlled.

The [examples](paper/sections/applications.tex) cover sparse residue sets, weighted tests and graphs on primes. The [prime construction](paper/sections/sharpness.tex) shows that simultaneous bounds $O_A(Y^{-A})$ for every fixed $A>0$ hold exactly when $\log Y=o(\sqrt{\log X})$.

[Article](paper/main.tex) · [References](paper/references.bib) · [Lean](lean/Paper.lean) · [Claim inventory](publication.toml) · [Reproduction](verification/README.md) · [Literature](verification/literature.md) · [Contributions](provenance/README.md) · [Changes](CHANGELOG.md)

Lean checks the interval theorem and its fixed-power corollary, from residue sets to the exponential rate. [Sieve.lean](lean/Paper/Sieve.lean) states the bounds for arbitrary integer starts and common periods. The [range theorem](lean/Paper/Range.lean) and the [bounded-rank criterion](lean/Paper/Subpower.lean) are also proved. The [single-power reduction](lean/Paper/SinglePower.lean) includes the equivalence with relative hit error of order $1/\rho$. The VC-dimension extension, the cutoff obstruction and the applications have written proofs. See the inventory for the precise scope of each check.

## Related research

The [research repository](https://github.com/nate-math/proj-hypercube-sieve/tree/main/notes/extensions) preserves the earlier sections on Boolean formulas and first-hit laws, coprime tests and sparse residue trees, together with their proofs, checks and references. The paper and both source packages build independently of that repository.

## Reading editions

[publications.toml](publications.toml) declares [paper/main.tex](paper/main.tex)
as the publication `main`. Keep that ID when moving or retitling the paper.
The separate [publication.toml](publication.toml) records claims, proof
coverage and the contents of the submission archives.

With pdfLaTeX, BibTeX and the TeX packages listed below, install
`nate-publish` 0.2.0 from the publisher directory of `math-publish`
(requires repository access). The reader build needs no Lean installation.

```sh
uv tool install --python 3.12 'git+https://github.com/nate-math/math-publish.git@9bedc68807ddbfaeaa7d83b61af568738a3233f6#subdirectory=publisher'
make readers
```

This runs `nate-publish check`, `build` and `verify`. Open
`build/publications/main/paper.html` offline, or use `paper.pdf` and
`paper.epub` in the same directory. The checks cover internal links, offline
resources, EPUB navigation and the digests in `build/publications/manifest.json`.
The build is local. The hosted library accepts uploads from private
repositories only.

## Build

Install GNU Make, Python 3.12, BibTeX, pdfLaTeX (including AMS, mathtools, microtype and hyperref), elan and the [pinned math-publish CLI](https://github.com/nate-math/math-publish/tree/b546c74b86f5f82751de8fd8f434410faedb6d56).

```sh
uv tool install --python 3.13 'git+https://github.com/nate-math/math-publish.git@b546c74b86f5f82751de8fd8f434410faedb6d56'
make cache
make paper
make verify
make arxiv
make hexagon
```

Edit the TeX directly. `make check` runs the computations. `make verify` also builds and audits the declared Lean proofs. `make release` checks a clean revision and builds both local archives. The arXiv archive contains the print sources and licensing files. The Hexagon archive includes the scripts and the pinned Lean project under `anc/lean/`. Extract it into an empty directory and follow the [rebuild instructions](verification/README.md). No command above submits the paper.

The self-hosted Actions jobs run only in private repositories. There,
pull requests and pushes to `main` check the source list and claim metadata,
compile the PDF and run the arithmetic checks.
A push to `main` also runs Lean if it changes files under `lean/`, Python or
shell scripts under `verification/`, or the Lean settings, formal
declarations, proof status or assumptions in `publication.toml`. Edits to the
abstract or manuscript alone skip Lean.
To run Lean on any branch, select **Actions → Check publications → Run workflow**
and choose the branch.

## Palomar

[Challenge.lean](lean/Challenge.lean) states three results using only
Mathlib and Lean. [Solution.lean](lean/Solution.lean) imports the proofs
from this repository. The [Comparator configuration](lean/comparator.json)
selects the following declarations.

| Declaration | Scope |
| --- | --- |
| [HypercubeSieve.sieve148](lean/Paper/Sieve.lean) | Interval bound with exponent 0.148 |
| [ProgressionSieve.intervalRange](lean/Paper/Range.lean) | Exact range for all fixed powers, including the prime-only case |
| [ProgressionSieve.Scales.vanishing_rank](lean/Paper/Subpower.lean) | Vanishing discrepancy at each fixed positive rank |

Run `make palomar` at a clean commit for local file checks and the exact
GitHub URL, SHA and paths. Run `math-publish palomar check --compare` to
also invoke Lake Comparator on a machine with Bubblewrap support. The
three deliberate proof holes in the Challenge serve as statements for
comparison. Both comparison modules stay out of the Hexagon archive.

Review [formalization.yaml](lean/formalization.yaml), especially the scope,
credits and automation. Once the chosen commit is public, use the
[Palomar form](https://submit.palomar-registry.org/) with project `lean`
and configuration `lean/comparator.json`. Verification makes the repository
and revision public on Palomar. Retain the private status link and decide
whether to register after review. Record the versioned link in the
changelog and `hexagon.formalizations` only after registration.

## Licensing

[NOTICE.md](NOTICE.md) covers the manuscript, LaTeX sources, original
figures and PDF under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). Lean proofs,
scripts and build tooling use [Apache 2.0](LICENSE).
Third-party material keeps its original terms. See [CITATION.cff](CITATION.cff)
for citation details.

Both source archives include the notice and the manuscript license under
`anc/`. The Hexagon archive also includes the software license when it
contains code. Review the terms and the author declarations before submission.
