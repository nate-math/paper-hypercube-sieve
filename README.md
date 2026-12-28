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

## Build

Install GNU Make, Python 3.12, BibTeX, pdfLaTeX (including AMS, mathtools, microtype and hyperref), elan and the [pinned math-publish CLI](https://github.com/nate-math/math-publish/tree/766b25fa612d4014d3ab5006a0fbf5a35bd5c2c7).

```sh
uv tool install --python 3.13 'git+https://github.com/nate-math/math-publish.git@766b25fa612d4014d3ab5006a0fbf5a35bd5c2c7'
make cache
make paper
make verify
make arxiv
make hexagon
```

Edit the TeX directly. `make check` runs the computations. `make verify` also builds and audits the declared Lean proofs. `make release` checks a clean revision and builds both local archives. The arXiv archive contains the print sources and licensing files. The Hexagon archive includes the scripts and the pinned Lean project under `anc/lean/`. Extract it into an empty directory and follow the [rebuild instructions](verification/README.md). No command above submits the paper.

Pull requests and pushes to `main` check the source list and claim metadata
and compile the PDF. They also run the arithmetic checks.
A push to `main` also runs Lean if it changes files under `lean/`, Python or
shell scripts under `verification/`, or the Lean settings, formal
declarations, proof status or assumptions in `publication.toml`. Edits to the
abstract or manuscript alone skip Lean.
To run Lean on any branch, select **Actions → Check publications → Run workflow**
and choose the branch.

## Licensing

[LICENSE.md](LICENSE.md) covers the manuscript, LaTeX sources, original
figures and PDF under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). Lean proofs,
scripts and build tooling use [Apache 2.0](LICENSES/Apache-2.0.txt).
Third-party material keeps its original terms. See [CITATION.cff](CITATION.cff)
for citation details.

Both source archives include the notice and the manuscript license under
`anc/`. The Hexagon archive also includes the software license when it
contains code. Review the terms and the author declarations before submission.
