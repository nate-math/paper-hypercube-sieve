# The hypercube sieve for systems of congruences

**Nathan M. Nichols** · Working manuscript

For each modulus at most $Y$, forbid any set of residue classes. Let $p$ be the periodic proportion hit, and let $p_I$ be the proportion hit on any $X$ consecutive integers. Put $2\le Y\le X$, $\rho=\log X/\log Y$. If each modulus has at most $r$ distinct prime factors and $H_r=\sum_{j\le r}1/j$, the manuscript proves

$$|p_I-p|\ll p\exp(-0.148\rho)\qquad(\rho\ge C H_r^2).$$

The error is relative to the hits and additive for the survivors. There is a [sharper exponent](paper/sections/encoding.tex) at each fixed rank. For moduli divisible by at most two distinct primes we can use 0.215. The paper gives the precise range of simultaneous savings of all fixed powers of $Y$. For bounded $r$, the worst absolute error tends to zero exactly when $Y=X^{o(1)}$. Sufficiency for unrestricted moduli at this last scale remains open. We show that it would suffice to [rule out discrepancy arbitrarily close to one at a single fixed power](paper/sections/amplification.tex). Such a gap would already yield a relative hit error of order $1/\rho$.

The hypothesis on $r$ can also be replaced by a bound on the [VC dimension](paper/sections/families.tex) of the prime-power divisibility patterns. This covers products of arbitrarily long consecutive prime blocks, and extends to groups of tests whose weighted overlap is controlled.

The same method gives explicit polynomial sandwiches for width-$w$ DNF formulas. For fixed relative error, $O(w\log^2(2w))$-wise uniformity suffices regardless of the number of terms. The result extends to the [distribution of the first accepting test](paper/sections/first-law.tex) in an ordered list. See also [bounded independence](paper/sections/products.tex).

For [coprime tests](paper/sections/coprime.tex), including every system of prime powers after grouping, the paper proves every rate below the logarithm of the golden ratio. Under limited independence the worst absolute error is of order $\varphi^{-k}$ up to absolute constants. At prescribed product survival probability $F$ the worst relative error vanishes exactly when $(k+2\log F)/k^{1/3}$ tends to infinity. The best rate on integer intervals remains open.

For [sparse residue trees](paper/sections/records.tex) a separate argument controls the full joint distribution of marked residues without limiting the number of prime factors. It covers all Boolean functions of the divisibility data of finitely many translates. The paper gives upper and lower bounds on total variation and distinguishes the arithmetic law from the abstract problem of matching marginals. For [decreasing events](paper/sections/decreasing.tex) the rate holds even in relative error under a small-prime depth condition. This includes the individual first-hit and survival probabilities for any ordered list of divisors through $Y$.

[Article](paper/main.tex) · [References](paper/references.bib) · [Lean](lean/Paper.lean) · [Claim inventory](publication.toml) · [Reproduction](verification/README.md) · [Literature](verification/literature.md) · [Contributions](provenance/README.md) · [Changes](CHANGELOG.md)

Lean checks the interval theorem and its fixed-power corollary, from residue sets to the exponential rate. [Sieve.lean](lean/Paper/Sieve.lean) states the bounds for arbitrary integer starts and common periods. The [range theorem](lean/Paper/Range.lean) and the [bounded-rank criterion](lean/Paper/Subpower.lean) are also proved. The new proofs construct the arithmetic estimates and obstructing prime systems directly. The [DNF](lean/Paper/DNF.lean) and [general finite-product](lean/Paper/Independence.lean) results, including the [parity obstruction](lean/Paper/Blocks.lean), are verified in Lean. The [no-success probability](lean/Paper/NoSuccess.lean) has a verified golden-ratio upper bound on finite probability spaces. The sharper [coprime](lean/Paper/Coprime.lean) and [rare-survivor](lean/Paper/RareSieve.lean) interval estimates are also verified. Lean verifies the [single-power reduction](lean/Paper/SinglePower.lean), including the equivalence with a uniform relative hit error of order $1/\rho$. The inventory lists independent formal results and finite checks separately.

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

## Licensing

[LICENSE.md](LICENSE.md) covers the manuscript, LaTeX sources, original
figures and PDF under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). Lean proofs,
scripts and build tooling use [Apache 2.0](LICENSES/Apache-2.0.txt).
Third-party material keeps its original terms. See [CITATION.cff](CITATION.cff)
for citation details.

Both source archives include the notice and the manuscript license under
`anc/`. The Hexagon archive also includes the software license when it
contains code. Review the terms and the author declarations before submission.
